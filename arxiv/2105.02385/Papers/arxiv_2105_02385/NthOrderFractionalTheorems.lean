module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyue Han, "A Gladyshev theorem for
   trifractional Brownian motion and $n$-th order fractional Brownian motion", arXiv:2105.02385,
   https://arxiv.org/abs/2105.02385, DOI: https://doi.org/10.1214/21-ecp422. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Process.NthFractionalBrownian
public import Papers.arxiv_2105_02385.Defs
public import Papers.arxiv_2105_02385.GaussianLpConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Limit Theorems for the Weighted Quadratic Variation of $n$-th Order Fractional Brownian Motion

Formalization of the structure-function identity, unit-step increment variance asymptotic, dyadic
variance sum bound, Gladyshev critical-exponent theorem, critical `L^p` convergence theorem, and
joint non-vacuity witnesses for $n$-th order fractional Brownian motion (`arXiv:2105.02385`).

## Main declarations

* `Papers.arxiv_2105_02385.nfbm_scale_cov`,
  `Papers.arxiv_2105_02385.IsNthOrderFractionalBrownianMotion.scale`: `H`-self-similarity.
* `Papers.arxiv_2105_02385.nfbm_structure_eq`: structure function Eq. (2.2).
* `Papers.arxiv_2105_02385.nfbm_structure_asymp`: unit-step variance asymptotic `t^{2H - 2}`.
* `Papers.arxiv_2105_02385.nfbm_sum_diag_incrCov_le`: dyadic sum bound Eq. (3.15).
* `Papers.arxiv_2105_02385.nfbm_thm_subcritical`, `nfbm_thm_supercritical`, `nfbm_thm`:
  Theorem 2.2 (Eq. (2.3), Eq. (2.4), exponent `γ = 1`).
* `Papers.arxiv_2105_02385.thm_nfbm_ip`: Theorem 2.5 (`L^p` convergence).
* `Papers.arxiv_2105_02385.nthOrderFractional_exists_thm_and_ip`,
  `Papers.arxiv_2105_02385.nthOrderFractional_concrete_witness`: joint non-vacuity witnesses.

## Source correspondence

`TriGladysehv_210504.tex` (`arXiv:2105.02385`):
Eq. (2.2) (`nfbm_structure_eq`), Eq. (3.15) (`nfbm_sum_diag_incrCov_le`),
Theorem 2.2 (`nfbm_thm_subcritical`, `nfbm_thm_supercritical`, `nfbm_thm`), and
Theorem 2.5 (`thm_nfbm_ip`).

## Formalization Notes

None (all results hold under the Section 1 centered Gaussian and covariance definition without
sample-path continuity).
-/

namespace Papers.arxiv_2105_02385

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

section ScalingAndStructure

/-- Rescaling a process with covariance `nfbmCov H m` by `0 < (T : ℝ)` and `(T : ℝ) ^ (-H)`
preserves `nfbmCov H m` via `H`-self-similarity. -/
theorem nfbm_scale_cov
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {m : ℕ} (hm : 1 ≤ m) (hH : (m : ℝ) - 1 < H)
    {B : ℝ≥0 → Ω → ℝ} (hB_cov : ∀ s t : ℝ≥0, cov[B s, B t; P] = nfbmCov H m s t)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) (s t : ℝ≥0) :
    cov[fun ω ↦ (T : ℝ) ^ (-H) * B (T * s) ω,
        fun ω ↦ (T : ℝ) ^ (-H) * B (T * t) ω; P] = nfbmCov H m s t := by
  rw [covariance_const_mul_left, covariance_const_mul_right, hB_cov (T * s) (T * t),
    nfbmCov_smul hm hH T s t, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hT, ← Real.rpow_add hT,
    show -H + -H + 2 * H = 0 by ring, Real.rpow_zero, one_mul]

/-- Self-similar rescaling of an `m`-th order fractional Brownian motion: for `1 ≤ m`,
`(m : ℝ) - 1 < H`, and `0 < (T : ℝ)`, `fun t ω ↦ (T : ℝ) ^ (-H) * B (T * t) ω` is again an
`m`-th order fractional Brownian motion with Hurst parameter `H`. -/
theorem IsNthOrderFractionalBrownianMotion.scale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {m : ℕ} (hm : 1 ≤ m) (hH : (m : ℝ) - 1 < H)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsNthOrderFractionalBrownianMotion H m B P)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) :
    IsNthOrderFractionalBrownianMotion H m (fun t ω ↦ (T : ℝ) ^ (-H) * B (T * t) ω) P where
  isGaussianProcess := isGaussianProcess_scale hB.isGaussianProcess ((T : ℝ) ^ (-H)) T
  integral_eval t := by rw [integral_const_mul, hB.integral_eval (T * t), mul_zero]
  covariance_eval s t := nfbm_scale_cov hm hH hB.covariance_eval hT s t
  ae_continuous := by
    filter_upwards [hB.ae_continuous] with ω hω
    exact continuous_const.mul (hω.comp (continuous_const.mul continuous_id))

private lemma two_mul_pos_of_one_le {m : ℕ} (hm : 1 ≤ m) {H : ℝ} (hH : (m : ℝ) - 1 < H) :
    0 < 2 * H := by have : (1 : ℝ) ≤ m := by { exact_mod_cast hm }; linarith

private lemma two_mul_sub_nat_pos_of_lt {m j : ℕ} (hm : 1 ≤ m) {H : ℝ}
    (hH : (m : ℝ) - 1 < H) (hj : j < m) : 0 < 2 * H - (j : ℝ) := by
  have : (j : ℝ) + 1 ≤ m := by exact_mod_cast (hj : j + 1 ≤ m)
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

private lemma nnreal_pow_mul_rpow_sub {m j : ℕ} (hm : 1 ≤ m) {H : ℝ}
    (hH : (m : ℝ) - 1 < H) (hj : j < m) (x : ℝ≥0) :
    (x : ℝ) ^ j * (x : ℝ) ^ (2 * H - j) = (x : ℝ) ^ (2 * H) := by
  rcases eq_or_lt_of_le x.coe_nonneg with hx0 | hx_pos
  · have h2H : 2 * H ≠ 0 := (two_mul_pos_of_one_le hm hH).ne'
    rw [show (x : ℝ) = 0 from hx0.symm]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [Real.zero_rpow h2H]
    · simp [hj0, Real.zero_rpow h2H]
  · rw [← Real.rpow_natCast (x : ℝ) j, ← Real.rpow_add hx_pos, add_sub_cancel]

/-- Exact formula Eq. (2.2) for the structure function
`\psi_{B_{H,m}}(s, t) = \mathbb{E}[(B_{H,m}(t) - B_{H,m}(s))^2]`. -/
theorem nfbm_structure_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {m : ℕ} (hm : 1 ≤ m) (hH : (m : ℝ) - 1 < H)
    {B : ℝ≥0 → Ω → ℝ}
    (hB_gp : IsGaussianProcess B P) (hB_mean : ∀ t : ℝ≥0, ∫ ω, B t ω ∂P = 0)
    (hB_cov : ∀ s t : ℝ≥0, cov[B s, B t; P] = nfbmCov H m s t) (s t : ℝ≥0) :
    ∫ ω, (B t ω - B s ω) ^ 2 ∂P =
      (-1 : ℝ) ^ m * nfbmConst H *
        (∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * Ring.choose (2 * H) j *
          ((t : ℝ) ^ j * (s : ℝ) ^ (2 * H - j) + (s : ℝ) ^ j * (t : ℝ) ^ (2 * H - j) -
            (t : ℝ) ^ (2 * H) - (s : ℝ) ^ (2 * H)) - |(t : ℝ) - (s : ℝ)| ^ (2 * H)) := by
  rw [integral_sub_sq_of_cov hB_gp hB_mean hB_cov s t]
  have h2H : 2 * H ≠ 0 := (two_mul_pos_of_one_le hm hH).ne'
  set c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * Ring.choose (2 * H) j
  have hdiag (x : ℝ≥0) : nfbmCov H m x x =
      (-1 : ℝ) ^ m * nfbmConst H * ∑ j ∈ Finset.range m, c j * (-(x : ℝ) ^ (2 * H)) := by
    rw [nfbmCov_apply, sub_self, abs_zero, Real.zero_rpow h2H, zero_sub]
    have hsum : (∑ j ∈ Finset.range m, c j * ((x : ℝ) ^ j * (x : ℝ) ^ (2 * H - j) +
        (x : ℝ) ^ j * (x : ℝ) ^ (2 * H - j))) =
        2 * ∑ j ∈ Finset.range m, c j * (x : ℝ) ^ (2 * H) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [nnreal_pow_mul_rpow_sub hm hH (Finset.mem_range.mp hj) x]; ring
    rw [hsum, Finset.sum_congr rfl (fun j _ ↦ show c j * (-(x : ℝ) ^ (2 * H)) =
      -(c j * (x : ℝ) ^ (2 * H)) from by ring), Finset.sum_neg_distrib]; ring
  rw [hdiag t, hdiag s, nfbmCov_apply H m s t]
  have hsum_add : (∑ j ∈ Finset.range m, c j * (-(t : ℝ) ^ (2 * H))) +
      (∑ j ∈ Finset.range m, c j * (-(s : ℝ) ^ (2 * H))) + ∑ j ∈ Finset.range m,
        c j * ((t : ℝ) ^ j * (s : ℝ) ^ (2 * H - j) + (s : ℝ) ^ j * (t : ℝ) ^ (2 * H - j)) =
      ∑ j ∈ Finset.range m, c j * ((t : ℝ) ^ j * (s : ℝ) ^ (2 * H - j) +
        (s : ℝ) ^ j * (t : ℝ) ^ (2 * H - j) - (t : ℝ) ^ (2 * H) - (s : ℝ) ^ (2 * H)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hsum_add]; ring

end ScalingAndStructure

section IntegralIncrementAndAsymptotic

private lemma integral_mul_sq_le_integral_sq_local {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P) := by
  set a := ∫ ω, f ω ^ 2 ∂P; set b := ∫ ω, f ω * g ω ∂P; set c := ∫ ω, g ω ^ 2 ∂P
  have hq (t : ℝ) : 0 ≤ a + 2 * b * t + c * t ^ 2 := by
    have h1 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
    have h2 : Integrable (fun ω ↦ 2 * t * (f ω * g ω)) P := (hf.integrable_mul hg).const_mul _
    have h3 : Integrable (fun ω ↦ t ^ 2 * g ω ^ 2) P := hg.integrable_sq.const_mul _
    have hid : ∫ ω, (f ω + t * g ω) ^ 2 ∂P = a + 2 * b * t + c * t ^ 2 := by
      calc ∫ ω, (f ω + t * g ω) ^ 2 ∂P
          = ∫ ω, ((f ω ^ 2 + 2 * t * (f ω * g ω)) + t ^ 2 * g ω ^ 2) ∂P := by congr 1 with ω; ring
        _ = (∫ ω, (f ω ^ 2 + 2 * t * (f ω * g ω)) ∂P) + ∫ ω, t ^ 2 * g ω ^ 2 ∂P :=
            integral_add (h1.add h2) h3
        _ = a + 2 * b * t + c * t ^ 2 := by
            rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
            dsimp only [a, b, c]; ring
    exact hid ▸ integral_nonneg fun _ ↦ sq_nonneg _
  have hc_nonneg : 0 ≤ c := integral_nonneg fun _ ↦ sq_nonneg (g _)
  rcases eq_or_lt_of_le hc_nonneg with hc0 | hcpos
  · have hb : b = 0 := by
      by_contra hne
      have h1 := hq (-(a + 1) / (2 * b))
      have h2 : a + 2 * b * (-(a + 1) / (2 * b)) + c * (-(a + 1) / (2 * b)) ^ 2 = -1 := by
        rw [← hc0]; field_simp [hne]; ring
      linarith
    change b ^ 2 ≤ a * c; rw [hb, ← hc0]; norm_num
  · have h1 := hq (-b / c)
    have h2 : a + 2 * b * (-b / c) + c * (-b / c) ^ 2 = a - b ^ 2 / c := by
      field_simp [hcpos.ne']; ring
    change b ^ 2 ≤ a * c; exact (div_le_iff₀ hcpos).mp (by linarith)

private lemma continuous_nfbmCov_uncurry_local {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH : (n : ℝ) - 1 < H) :
    Continuous (Function.uncurry fun u v : ℝ ↦
      nfbmCov H n (Real.toNNReal u) (Real.toNNReal v)) := by
  have h2H : 0 < 2 * H := two_mul_pos_of_one_le hn hH
  have hco1 : Continuous (fun p : ℝ × ℝ ↦ (Real.toNNReal p.1 : ℝ)) :=
    (NNReal.continuous_coe.comp continuous_real_toNNReal).comp continuous_fst
  have hco2 : Continuous (fun p : ℝ × ℝ ↦ (Real.toNNReal p.2 : ℝ)) :=
    (NNReal.continuous_coe.comp continuous_real_toNNReal).comp continuous_snd
  simp only [Function.uncurry_def, nfbmCov_apply]
  refine continuous_const.mul (((hco2.sub hco1).abs.rpow_const fun _ ↦ Or.inr h2H.le).sub ?_)
  refine continuous_finsetSum _ fun j hj ↦ ?_
  have hexp : 0 < 2 * H - (j : ℝ) := two_mul_sub_nat_pos_of_lt hn hH (Finset.mem_range.mp hj)
  exact continuous_const.mul (((hco2.pow j).mul (hco1.rpow_const fun _ ↦ Or.inr hexp.le)).add
    ((hco1.pow j).mul (hco2.rpow_const fun _ ↦ Or.inr hexp.le)))

private lemma intervalIntegrable_inner_of_continuous {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) (hcd : c ≤ d) :
    IntervalIntegrable (fun u ↦ ∫ v in c..d, F u v) volume a b := by
  have h_on : IntegrableOn (Function.uncurry F) (uIoc a b ×ˢ Ioc c d) :=
    (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h_on
  rw [intervalIntegrable_iff]
  exact h_on.integral_prod_left.congr
    (ae_of_all _ fun u ↦ (intervalIntegral.integral_of_le hcd).symm)

private lemma nfbmCov_sub_sq_eq_integral {m' : ℕ} (hm' : 1 ≤ m') {H : ℝ}
    (hH0 : (m' : ℝ) < H) (hH1 : H < (m' : ℝ) + 1) (a b : ℝ≥0) :
    nfbmCov H (m' + 1) b b + nfbmCov H (m' + 1) a a - 2 * nfbmCov H (m' + 1) a b =
      ∫ u in (a : ℝ)..(b : ℝ), ∫ v in (a : ℝ)..(b : ℝ),
        nfbmCov (H - 1) m' (Real.toNNReal u) (Real.toNNReal v) := by
  let G : ℝ → ℝ → ℝ := fun u v ↦ nfbmCov (H - 1) m' (Real.toNNReal u) (Real.toNNReal v)
  have hG_cont : Continuous (Function.uncurry G) :=
    continuous_nfbmCov_uncurry_local hm' (by linarith)
  have h_split_v (u : ℝ) : (∫ v in (0 : ℝ)..(b : ℝ), G u v) - ∫ v in (0 : ℝ)..(a : ℝ), G u v =
      ∫ v in (a : ℝ)..(b : ℝ), G u v := intervalIntegral.integral_interval_sub_left
    ((hG_cont.comp (continuous_const.prodMk continuous_id) : Continuous (G u)).intervalIntegrable
      _ _)
    ((hG_cont.comp (continuous_const.prodMk continuous_id) : Continuous (G u)).intervalIntegrable
      _ _)
  have hi_0b := intervalIntegrable_inner_of_continuous hG_cont 0 a 0 b b.coe_nonneg
  have hi_abb := intervalIntegrable_inner_of_continuous hG_cont a b 0 b b.coe_nonneg
  have hi_aba := intervalIntegrable_inner_of_continuous hG_cont a b 0 a a.coe_nonneg
  have h_swap : ∫ u in (0 : ℝ)..(a : ℝ), ∫ v in (a : ℝ)..(b : ℝ), G u v =
      ∫ u in (a : ℝ)..(b : ℝ), ∫ v in (0 : ℝ)..(a : ℝ), G u v := by
    have h_on : IntegrableOn G.uncurry (uIoc 0 (a : ℝ) ×ˢ uIoc (a : ℝ) (b : ℝ)) :=
      (hG_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap h_on]
    exact intervalIntegral.integral_congr fun _ _ ↦
      intervalIntegral.integral_congr fun _ _ ↦ nfbmCov_symm _ _ _ _
  have h1 : nfbmCov H (m' + 1) b b - nfbmCov H (m' + 1) a b =
      ∫ u in (a : ℝ)..(b : ℝ), ∫ v in (0 : ℝ)..(b : ℝ), G u v := by
    rw [nfbmCov_succ_eq_integral hm' hH0 hH1 b b, nfbmCov_succ_eq_integral hm' hH0 hH1 a b,
      ← intervalIntegral.integral_add_adjacent_intervals hi_0b hi_abb]; ring
  have h2 : nfbmCov H (m' + 1) a b - nfbmCov H (m' + 1) a a =
      ∫ u in (a : ℝ)..(b : ℝ), ∫ v in (0 : ℝ)..(a : ℝ), G u v := by
    rw [nfbmCov_succ_eq_integral hm' hH0 hH1 a b, nfbmCov_succ_eq_integral hm' hH0 hH1 a a,
      ← intervalIntegral.integral_sub hi_0b
        (intervalIntegrable_inner_of_continuous hG_cont 0 a 0 a a.coe_nonneg)]
    simp_rw [h_split_v, h_swap]
  calc nfbmCov H (m' + 1) b b + nfbmCov H (m' + 1) a a - 2 * nfbmCov H (m' + 1) a b
      = (nfbmCov H (m' + 1) b b - nfbmCov H (m' + 1) a b) -
          (nfbmCov H (m' + 1) a b - nfbmCov H (m' + 1) a a) := by ring
    _ = ∫ u in (a : ℝ)..(b : ℝ),
          ((∫ v in (0 : ℝ)..(b : ℝ), G u v) - ∫ v in (0 : ℝ)..(a : ℝ), G u v) := by
        rw [h1, h2, intervalIntegral.integral_sub hi_abb hi_aba]
    _ = ∫ u in (a : ℝ)..(b : ℝ), ∫ v in (a : ℝ)..(b : ℝ), G u v := by simp_rw [h_split_v]

private lemma nfbmCov_sub_sq_cauchySchwarz {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) - 1 < H) (hH1 : H < n) (u v t : ℝ≥0) :
    (nfbmCov H n u v - nfbmCov H n u t) ^ 2 ≤
      nfbmCov H n u u * (nfbmCov H n v v + nfbmCov H n t t - 2 * nfbmCov H n v t) := by
  obtain ⟨Ω, _, _, P, _, X, hX, _, _⟩ :=
    exists_contDiff_isNthOrderFractionalBrownianMotion n hn hH0 hH1
  have hP := hX.isProbabilityMeasure
  let f : Ω → ℝ := X u; let g : Ω → ℝ := fun ω ↦ X v ω - X t ω
  have hfg : ∫ ω, f ω * g ω ∂P = nfbmCov H n u v - nfbmCov H n u t := by
    have hm (y : ℝ≥0) : Integrable (fun ω ↦ X u ω * X y ω) P :=
      (hX.memLp_two_eval u).integrable_mul (hX.memLp_two_eval y)
    have hcov (y : ℝ≥0) : ∫ ω, X u ω * X y ω ∂P = nfbmCov H n u y := by
      rw [← hX.covariance_eval u y, covariance_eq_sub (hX.memLp_two_eval u) (hX.memLp_two_eval y),
        hX.integral_eval u, hX.integral_eval y, mul_zero, sub_zero]; rfl
    rw [show (fun ω ↦ f ω * g ω) = fun ω ↦ X u ω * X v ω - X u ω * X t ω by
      ext ω; simp only [f, g]; ring, integral_sub (hm v) (hm t), hcov v, hcov t]
  have hf2 : ∫ ω, f ω ^ 2 ∂P = nfbmCov H n u u := by
    rw [← hX.covariance_eval u u, covariance_self (hX.aemeasurable u),
      variance_of_integral_eq_zero (hX.aemeasurable u) (hX.integral_eval u)]
  have hg2 : ∫ ω, g ω ^ 2 ∂P = nfbmCov H n v v + nfbmCov H n t t - 2 * nfbmCov H n v t := by
    simpa only [g, nfbmCov_symm H n t v] using hX.integral_sub_sq t v
  rw [← hfg, ← hf2, ← hg2]
  exact integral_mul_sq_le_integral_sq_local (hX.memLp_two_eval u)
    ((hX.memLp_two_eval v).sub (hX.memLp_two_eval t))

private lemma nfbmCov_sq_le {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH0 : (n : ℝ) - 1 < H)
    (hH1 : H < n) (u v : ℝ≥0) : nfbmCov H n u v ^ 2 ≤ nfbmCov H n u u * nfbmCov H n v v := by
  simpa [nfbmCov_zero_right hn hH0, nfbmCov_zero_left hn hH0] using
    nfbmCov_sub_sq_cauchySchwarz hn hH0 hH1 u v 0

private lemma nfbmCov_self_nonneg {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) - 1 < H) (hH1 : H < n) (t : ℝ≥0) : 0 ≤ nfbmCov H n t t := by
  rcases eq_or_lt_of_le t.coe_nonneg with ht0 | ht_pos
  · obtain rfl : t = 0 := NNReal.coe_injective ht0.symm; rw [nfbmCov_zero_left hn hH0]
  · exact (nfbmCov_self_pos hn hH0 hH1 (NNReal.coe_pos.mp ht_pos)).le

private lemma nfbmCov_incr_nonneg {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) - 1 < H) (hH1 : H < n) (s t : ℝ≥0) :
    0 ≤ nfbmCov H n s s + nfbmCov H n t t - 2 * nfbmCov H n s t := by
  obtain ⟨Ω, _, _, P, _, X, hX, _, _⟩ :=
    exists_contDiff_isNthOrderFractionalBrownianMotion n hn hH0 hH1
  rw [add_comm (nfbmCov H n s s), ← hX.integral_sub_sq s t]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma nfbm_sub_params {m : ℕ} (hm : 2 ≤ m) {H : ℝ}
    (hH0 : (m : ℝ) - 1 < H) (hH1 : H < m) :
    1 ≤ m - 1 ∧ ((m - 1 : ℕ) : ℝ) - 1 < H - 1 ∧ H - 1 < ((m - 1 : ℕ) : ℝ) ∧
      ((m - 1 : ℕ) : ℝ) < H ∧ H < ((m - 1 : ℕ) : ℝ) + 1 := by
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  exact ⟨by omega, by rw [hcast]; linarith, by rw [hcast]; linarith,
    by rw [hcast]; linarith, by rw [hcast]; linarith⟩

private lemma nfbmCov_sub_one_diag_eq {m : ℕ} (hm : 2 ≤ m) {H : ℝ}
    (hH0 : (m : ℝ) - 1 < H) {x : ℝ} (hx : 0 ≤ x) :
    nfbmCov (H - 1) (m - 1) (Real.toNNReal x) (Real.toNNReal x) =
      (nfbmConst (H - 1) * Ring.choose (2 * H - 3) (m - 2)) * x ^ (2 * H - 2) := by
  have hm' : 1 ≤ m - 1 := by omega
  have hH0' : ((m - 1 : ℕ) : ℝ) - 1 < H - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; linarith
  rw [nfbmCov_self hm' hH0' (Real.toNNReal x), Real.coe_toNNReal x hx,
    show 2 * (H - 1) - 1 = 2 * H - 3 by ring, show m - 1 - 1 = m - 2 by omega,
    show 2 * (H - 1) = 2 * H - 2 by ring]

private lemma nfbmCov_sub_one_const_pos {m : ℕ} (hm : 2 ≤ m) {H : ℝ}
    (hH0 : (m : ℝ) - 1 < H) (hH1 : H < m) :
    0 < nfbmConst (H - 1) * Ring.choose (2 * H - 3) (m - 2) := by
  obtain ⟨hm', hH0', hH1', _, _⟩ := nfbm_sub_params hm hH0 hH1
  have hpos := nfbmCov_self_pos (H := H - 1) hm' hH0' hH1' (t := 1) zero_lt_one
  rwa [← Real.toNNReal_one, nfbmCov_sub_one_diag_eq hm hH0 zero_le_one, Real.one_rpow,
    mul_one] at hpos

private lemma nfbmCov_double_integral_le_of_diag_le {n : ℕ} (hn : 1 ≤ n) {H : ℝ}
    (hH0 : (n : ℝ) - 1 < H) (hH1 : H < n) {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hdiag : ∀ w ∈ Icc a b, nfbmCov H n (Real.toNNReal w) (Real.toNNReal w) ≤ M) :
    ∫ u in a..b, ∫ v in a..b, nfbmCov H n (Real.toNNReal u) (Real.toNNReal v) ≤
      (b - a) ^ 2 * M := by
  let G : ℝ → ℝ → ℝ := fun u v ↦ nfbmCov H n (Real.toNNReal u) (Real.toNNReal v)
  have hG_cont : Continuous (Function.uncurry G) := continuous_nfbmCov_uncurry_local hn hH0
  have h_in (u : ℝ) (hu : u ∈ Icc a b) : ∫ v in a..b, G u v ≤ (b - a) * M := by
    have hle : ∀ v ∈ Icc a b, G u v ≤ M := fun v hv ↦ by
      have hsq : G u v ^ 2 ≤ M ^ 2 := (nfbmCov_sq_le hn hH0 hH1 _ _).trans <|
        (mul_le_mul (hdiag u hu) (hdiag v hv) (nfbmCov_self_nonneg hn hH0 hH1 _) hM).trans_eq
          (sq M).symm
      exact (abs_le_of_sq_le_sq' hsq hM).2
    have hi : IntervalIntegrable (G u) volume a b :=
      (hG_cont.comp (continuous_const.prodMk continuous_id) : Continuous (G u)).intervalIntegrable
        a b
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab hi (intervalIntegrable_const (μ := volume)) hle
  have hm := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_inner_of_continuous hG_cont a b a b hab)
    (intervalIntegrable_const (μ := volume)) h_in
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith [hm, show (b - a) * ((b - a) * M) = (b - a) ^ 2 * M by ring]

private lemma exists_nfbmCov_incr_bound {m : ℕ} (hm : 2 ≤ m) {H : ℝ}
    (hH0 : (m : ℝ) - 1 < H) (hH1 : H < m) :
    ∃ (K r : ℝ), 0 ≤ K ∧ r < 2 * H - 2 ∧
      ∀ t : ℝ, 1 ≤ t → ∀ x ∈ Icc (t - 1) t,
        nfbmCov (H - 1) (m - 1) (Real.toNNReal x) (Real.toNNReal x) +
          nfbmCov (H - 1) (m - 1) (Real.toNNReal t) (Real.toNNReal t) -
          2 * nfbmCov (H - 1) (m - 1) (Real.toNNReal x) (Real.toNNReal t) ≤ K * t ^ r := by
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rcases eq_or_lt_of_le hm with rfl | hm3
  · have hH0' : 1 < H := by norm_num at hH0; exact hH0
    have hH1' : H < 2 := by norm_num at hH1; exact hH1
    have hC : 0 ≤ nfbmConst (H - 1) :=
      (nfbmConst_pos_of_Ioo (n := 1) le_rfl (by norm_num; linarith) (by norm_num; linarith)).le
    refine ⟨nfbmConst (H - 1), 0, hC, by linarith, fun t ht x hx ↦ ?_⟩
    have hx0 : 0 ≤ x := by linarith [hx.1, ht]
    have hid : nfbmCov (H - 1) 1 (Real.toNNReal x) (Real.toNNReal x) +
        nfbmCov (H - 1) 1 (Real.toNNReal t) (Real.toNNReal t) -
        2 * nfbmCov (H - 1) 1 (Real.toNNReal x) (Real.toNNReal t) =
        nfbmConst (H - 1) * |t - x| ^ (2 * (H - 1)) := by
      simp only [nfbmCov_one_apply, fbmCov_apply, Real.coe_toNNReal x hx0,
        Real.coe_toNNReal t (by linarith : 0 ≤ t), sub_self, abs_zero,
        Real.zero_rpow (by linarith : 2 * (H - 1) ≠ 0)]; ring
    have hdiff : |t - x| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1]
    change nfbmCov (H - 1) 1 (Real.toNNReal x) (Real.toNNReal x) +
      nfbmCov (H - 1) 1 (Real.toNNReal t) (Real.toNNReal t) -
      2 * nfbmCov (H - 1) 1 (Real.toNNReal x) (Real.toNNReal t) ≤ nfbmConst (H - 1) * t ^ (0 : ℝ)
    rw [hid, Real.rpow_zero, mul_one]
    exact mul_le_of_le_one_right hC (Real.rpow_le_one (abs_nonneg _) hdiff (by linarith))
  · obtain ⟨hm'', hH0'', hH1'', hH0s, hH1s⟩ := nfbm_sub_params (H := H - 1)
      (by omega : 2 ≤ m - 1)
      (by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; linarith)
      (by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; linarith)
    rw [show m - 1 - 1 = m - 2 by omega] at hm'' hH0'' hH1'' hH0s hH1s
    rw [show H - 1 - 1 = H - 2 by ring] at hH0'' hH1''
    let L'' := nfbmConst (H - 2) * Ring.choose (2 * (H - 2) - 1) (m - 2 - 1)
    have hL'' : 0 < L'' := by
      have hp := nfbmCov_self_pos hm'' hH0'' hH1'' (t := 1) zero_lt_one
      rwa [nfbmCov_self hm'' hH0'' 1, NNReal.coe_one, Real.one_rpow, mul_one] at hp
    refine ⟨L'', 2 * H - 4, hL''.le, by linarith, fun t ht x hx ↦ ?_⟩
    have hx0 : 0 ≤ x := by linarith [hx.1, ht]
    have ht0 : 0 ≤ t := by linarith
    have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    rw [show m - 1 = (m - 2) + 1 by omega, add_comm (nfbmCov _ _ (Real.toNNReal x) _),
      nfbmCov_sub_sq_eq_integral hm'' hH0s hH1s (Real.toNNReal x) (Real.toNNReal t),
      Real.coe_toNNReal x hx0, Real.coe_toNNReal t ht0, show H - 1 - 1 = H - 2 by ring]
    have hdiag (w : ℝ) (hw : w ∈ Icc x t) :
        nfbmCov (H - 2) (m - 2) (Real.toNNReal w) (Real.toNNReal w) ≤ L'' * t ^ (2 * H - 4) := by
      have hw0 : 0 ≤ w := hx0.trans hw.1
      rw [nfbmCov_self hm'' hH0'' (Real.toNNReal w), Real.coe_toNNReal w hw0]
      change L'' * w ^ (2 * (H - 2)) ≤ L'' * t ^ (2 * H - 4)
      rw [show 2 * (H - 2) = 2 * H - 4 by ring]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hw0 hw.2 (by linarith : 0 ≤ 2 * H - 4)) hL''.le
    have h_int := nfbmCov_double_integral_le_of_diag_le hm'' hH0'' hH1'' hx.2
      (mul_nonneg hL''.le (Real.rpow_nonneg ht0 _)) hdiag
    have hsq1 : (t - x) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ t - x := sub_nonneg.mpr hx.2; have h2 : t - x ≤ 1 := by linarith [hx.1]
      nlinarith
    exact h_int.trans (mul_le_of_le_one_left (mul_nonneg hL''.le (Real.rpow_nonneg ht0 _)) hsq1)

/-- Asymptotic formula for the unit-step structure function `\psi_{B_{H,m}}(t, t - 1)` as
`t → ∞`: `\psi_{B_{H,m}}(t, t - 1) / t ^ (2 * H - 2) → C_{H - 1}^{m - 1} \binom{2H - 3}{m - 2}`. -/
theorem nfbm_structure_asymp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {m : ℕ} (hm : 2 ≤ m) (hH0 : (m : ℝ) - 1 < H) (hH1 : H < m)
    {B : ℝ≥0 → Ω → ℝ}
    (hB_gp : IsGaussianProcess B P) (hB_mean : ∀ t : ℝ≥0, ∫ ω, B t ω ∂P = 0)
    (hB_cov : ∀ s t : ℝ≥0, cov[B s, B t; P] = nfbmCov H m s t) :
    Tendsto (fun t : ℝ ↦
      (∫ ω, (B (Real.toNNReal t) ω - B (Real.toNNReal (t - 1)) ω) ^ 2 ∂P) / t ^ (2 * H - 2))
      atTop (𝓝 (nfbmConst (H - 1) * Ring.choose (2 * H - 3) (m - 2))) := by
  obtain ⟨hm', hH0', hH1', hH0s, hH1s⟩ := nfbm_sub_params hm hH0 hH1
  let L := nfbmConst (H - 1) * Ring.choose (2 * H - 3) (m - 2)
  have hL_pos : 0 < L := nfbmCov_sub_one_const_pos hm hH0 hH1
  let G : ℝ → ℝ → ℝ := fun u v ↦ nfbmCov (H - 1) (m - 1) (Real.toNNReal u) (Real.toNNReal v)
  have hG_cont : Continuous (Function.uncurry G) := continuous_nfbmCov_uncurry_local hm' hH0'
  obtain ⟨K, r, hK, hr_lt, h_incr⟩ := exists_nfbmCov_incr_bound hm hH0 hH1
  let q : ℝ := (r - (2 * H - 2)) / 2
  have h_err_lim : Tendsto (fun t : ℝ ↦ (2 * √(L * K)) * t ^ q) atTop (𝓝 0) := by
    have hq_neg : q < 0 := by dsimp only [q]; linarith
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (neg_pos.mpr hq_neg)).const_mul (2 * √(L * K))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h_err_lim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht_pos : 0 < t := by linarith
  have hm_two : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow_pos : 0 < t ^ (2 * H - 2) := Real.rpow_pos_of_pos ht_pos _
  have h_int_eq : ∫ ω, (B (Real.toNNReal t) ω - B (Real.toNNReal (t - 1)) ω) ^ 2 ∂P =
      ∫ u in (t - 1)..t, ∫ v in (t - 1)..t, G u v := by
    rw [integral_sub_sq_of_cov hB_gp hB_mean hB_cov (Real.toNNReal (t - 1)) (Real.toNNReal t),
      show m = m - 1 + 1 by omega, nfbmCov_sub_sq_eq_integral hm' hH0s hH1s,
      Real.coe_toNNReal (t - 1) (by linarith), Real.coe_toNNReal t ht_pos.le]
  have h_const_int : ∫ u in (t - 1)..t, ∫ v in (t - 1)..t, G t t = L * t ^ (2 * H - 2) := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      nfbmCov_sub_one_diag_eq hm hH0 ht_pos.le
  have h_diff_int : (∫ ω, (B (Real.toNNReal t) ω - B (Real.toNNReal (t - 1)) ω) ^ 2 ∂P) -
      L * t ^ (2 * H - 2) = ∫ u in (t - 1)..t, ∫ v in (t - 1)..t, (G u v - G t t) := by
    rw [h_int_eq, ← h_const_int, ← intervalIntegral.integral_sub
      (intervalIntegrable_inner_of_continuous hG_cont (t - 1) t (t - 1) t (by linarith))
      intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun u _ ↦ (intervalIntegral.integral_sub
      ((hG_cont.comp (continuous_const.prodMk continuous_id) : Continuous (G u)).intervalIntegrable
        _ _)
      intervalIntegrable_const).symm
  have h_cs_bd (x y : ℝ) (hx : x ∈ Icc (t - 1) t) (hy : y ∈ Icc (t - 1) t) :
      |G x y - G x t| ≤ √(L * K) * t ^ ((2 * H - 2 + r) / 2) := by
    have hx0 : 0 ≤ x := by linarith [hx.1, ht]
    have hGxx : G x x ≤ L * t ^ (2 * H - 2) := by
      dsimp only [G]; rw [nfbmCov_sub_one_diag_eq hm hH0 hx0]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0 hx.2 (by linarith)) hL_pos.le
    have hsq : (G x y - G x t) ^ 2 ≤ (L * K) * (t ^ (2 * H - 2) * t ^ r) :=
      (nfbmCov_sub_sq_cauchySchwarz hm' hH0' hH1' (Real.toNNReal x) (Real.toNNReal y)
        (Real.toNNReal t)).trans <| (mul_le_mul hGxx (h_incr t ht y hy)
          (nfbmCov_incr_nonneg hm' hH0' hH1' _ _) (mul_nonneg hL_pos.le hpow_pos.le)).trans_eq
        (by ring)
    have hrpow : √(t ^ (2 * H - 2) * t ^ r) = t ^ ((2 * H - 2 + r) / 2) := by
      rw [← Real.rpow_add ht_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; congr 1; ring
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (mul_nonneg hL_pos.le hK), hrpow] at hrt
  have h_pt_bd : ∀ u ∈ Icc (t - 1) t, ∀ v ∈ Icc (t - 1) t,
      |G u v - G t t| ≤ 2 * √(L * K) * t ^ ((2 * H - 2 + r) / 2) := fun u hu v hv ↦ by
    have h1 := h_cs_bd u v hu hv
    have h2 : |G u t - G t t| ≤ √(L * K) * t ^ ((2 * H - 2 + r) / 2) := by
      simpa only [G, nfbmCov_symm] using h_cs_bd t u ⟨by linarith, le_rfl⟩ hu
    exact (abs_sub_le (G u v) (G u t) (G t t)).trans (by linarith)
  have h_abs_int : |∫ u in (t - 1)..t, ∫ v in (t - 1)..t, (G u v - G t t)| ≤
      2 * √(L * K) * t ^ ((2 * H - 2 + r) / 2) := by
    have h_in (u : ℝ) (hu : u ∈ Icc (t - 1) t) :
        |∫ v in (t - 1)..t, (G u v - G t t)| ≤ 2 * √(L * K) * t ^ ((2 * H - 2 + r) / 2) := by
      have hi : IntervalIntegrable (fun v ↦ |G u v - G t t|) volume (t - 1) t :=
        (continuous_abs.comp ((hG_cont.comp (continuous_const.prodMk continuous_id) :
          Continuous (G u)).sub (continuous_const (y := G t t)))).intervalIntegrable (t - 1) t
      have hm := intervalIntegral.integral_mono_on (by linarith : t - 1 ≤ t) hi
        (intervalIntegrable_const (μ := volume)) (fun v hv ↦ h_pt_bd u hu v hv)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, one_mul] at hm
      exact (intervalIntegral.abs_integral_le_integral_abs (by linarith : t - 1 ≤ t)).trans hm
    have hG_sub_cont : Continuous (Function.uncurry fun u v ↦ G u v - G t t) :=
      hG_cont.sub continuous_const
    have hi_out := (intervalIntegrable_inner_of_continuous hG_sub_cont
      (t - 1) t (t - 1) t (by linarith)).abs
    have hm_out := intervalIntegral.integral_mono_on (by linarith : t - 1 ≤ t) hi_out
      (intervalIntegrable_const (μ := volume)) h_in
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, one_mul] at hm_out
    exact (intervalIntegral.abs_integral_le_integral_abs (by linarith : t - 1 ≤ t)).trans hm_out
  rw [Real.norm_eq_abs, show
    (∫ ω, (B (Real.toNNReal t) ω - B (Real.toNNReal (t - 1)) ω) ^ 2 ∂P) / t ^ (2 * H - 2) - L =
      ((∫ ω, (B (Real.toNNReal t) ω - B (Real.toNNReal (t - 1)) ω) ^ 2 ∂P) -
        L * t ^ (2 * H - 2)) / t ^ (2 * H - 2) by field_simp [hpow_pos.ne'],
    abs_div, abs_of_pos hpow_pos, h_diff_int]
  exact (div_le_div_of_nonneg_right h_abs_int hpow_pos.le).trans_eq <| by
    rw [mul_div_assoc, ← Real.rpow_sub ht_pos]; congr 2; dsimp only [q]; ring

end IntegralIncrementAndAsymptotic

section MainTheorems

/-- Uniform `O(2^{-n})` upper bound (Eq. (3.15)) on the sum of diagonal dyadic increment
covariances of an `m`-th order fractional Brownian motion for `m ≥ 2`. -/
theorem nfbm_sum_diag_incrCov_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {m : ℕ} (hm : 2 ≤ m) (hH0 : (m : ℝ) - 1 < H) (hH1 : H < m)
    {B : ℝ≥0 → Ω → ℝ}
    (hB_gp : IsGaussianProcess B P) (hB_mean : ∀ t : ℝ≥0, ∫ ω, B t ω ∂P = 0)
    (hB_cov : ∀ s t : ℝ≥0, cov[B s, B t; P] = nfbmCov H m s t) (n : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov B P n n k k ≤
      (nfbmConst (H - 1) * Ring.choose (2 * H - 3) (m - 2)) * (2 : ℝ) ^ (-(n : ℝ)) := by
  have hP := hB_gp.isProbabilityMeasure
  obtain ⟨hm', hH0', hH1', hH0s, hH1s⟩ := nfbm_sub_params hm hH0 hH1
  let C₀ := nfbmConst (H - 1) * Ring.choose (2 * H - 3) (m - 2)
  have hC₀ : 0 < C₀ := nfbmCov_sub_one_const_pos hm hH0 hH1
  have hm_two : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcell (k : ℕ) (hk : k ∈ Finset.Icc (1 : ℕ) (2 ^ n)) :
      incrCov B P n n k k ≤ C₀ * (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) := by
    have hk_mem := Finset.mem_Icc.mp hk
    let a : ℝ≥0 := ((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n; let b : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n
    have hab : (a : ℝ) ≤ (b : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) (by positivity)
    have hb1 : (b : ℝ) ≤ 1 := by
      change (k : ℝ) / (2 : ℝ) ^ n ≤ 1; rw [div_le_one h2n_pos]; exact_mod_cast hk_mem.2
    have hwidth : (b : ℝ) - (a : ℝ) = (2 : ℝ) ^ (-(n : ℝ)) := by
      change (k : ℝ) / (2 : ℝ) ^ n - ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ))
      rw [Nat.cast_sub hk_mem.1, Nat.cast_one, sub_div, sub_sub_cancel, one_div,
        ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg (by norm_num)]
    have h_eq : incrCov B P n n k k = ∫ u in (a : ℝ)..(b : ℝ), ∫ v in (a : ℝ)..(b : ℝ),
        nfbmCov (H - 1) (m - 1) (Real.toNNReal u) (Real.toNNReal v) := by
      rw [incrCov_apply]
      have hsq : ∫ ω, (B b ω - B a ω) * (B b ω - B a ω) ∂P = ∫ ω, (B b ω - B a ω) ^ 2 ∂P := by
        congr 1 with ω; ring
      change ∫ ω, (B b ω - B a ω) * (B b ω - B a ω) ∂P = _
      rw [hsq, integral_sub_sq_of_cov hB_gp hB_mean hB_cov a b]
      conv_lhs => rw [show m = m - 1 + 1 by omega]
      exact nfbmCov_sub_sq_eq_integral hm' hH0s hH1s a b
    have hdiag (w : ℝ) (hw : w ∈ Icc (a : ℝ) (b : ℝ)) :
        nfbmCov (H - 1) (m - 1) (Real.toNNReal w) (Real.toNNReal w) ≤ C₀ := by
      have hw0 : 0 ≤ w := a.coe_nonneg.trans hw.1
      rw [nfbmCov_sub_one_diag_eq hm hH0 hw0]
      exact mul_le_of_le_one_right hC₀.le (Real.rpow_le_one hw0 (hw.2.trans hb1) (by linarith))
    have hbd := nfbmCov_double_integral_le_of_diag_le hm' hH0' hH1' hab hC₀.le hdiag
    rw [hwidth] at hbd; rw [h_eq]; linarith
  calc ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov B P n n k k
      ≤ ∑ _k ∈ Finset.Icc (1 : ℕ) (2 ^ n), C₀ * (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) :=
        Finset.sum_le_sum hcell
    _ = C₀ * (2 : ℝ) ^ (-(n : ℝ)) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ))) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; push_cast; ring
    _ = C₀ * (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num), add_neg_cancel,
          Real.rpow_zero, mul_one]

private lemma weightedQuadraticVar_eq_scale {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) (H α : ℝ) (n : ℕ) (ω : Ω) :
    weightedQuadraticVar B T α n ω = (T : ℝ) ^ (2 * H) *
      weightedQuadraticVar (fun t ω ↦ (T : ℝ) ^ (-H) * B (T * t) ω) 1 α n ω := by
  rw [congrFun (weightedQuadraticVar_add_scale B T α n) ω]; simp only [weightedQuadraticVar_apply,
    mul_one]
  have hpow : (T : ℝ) ^ (2 * H) * ((T : ℝ) ^ (-H)) ^ 2 = 1 := by
    rw [sq, ← mul_assoc, ← Real.rpow_add hT, ← Real.rpow_add hT,
      show 2 * H + -H + -H = 0 by ring, Real.rpow_zero]
  have hterm (x y : ℝ) : (x - y) ^ 2 =
      (T : ℝ) ^ (2 * H) * ((T : ℝ) ^ (-H) * x - (T : ℝ) ^ (-H) * y) ^ 2 := by
    calc (x - y) ^ 2
        = ((T : ℝ) ^ (2 * H) * ((T : ℝ) ^ (-H)) ^ 2) * (x - y) ^ 2 := by rw [hpow, one_mul]
      _ = _ := by ring
  rw [mul_left_comm ((T : ℝ) ^ (2 * H))]; congr 1
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hterm _ _

private lemma nfbm_thm_subcritical_one {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {m : ℕ} (hm : 2 ≤ m) (hH0 : (m : ℝ) - 1 < H) (hH1 : H < m)
    {B : ℝ≥0 → Ω → ℝ}
    (hB_gp : IsGaussianProcess B P) (hB_mean : ∀ t : ℝ≥0, ∫ ω, B t ω ∂P = 0)
    (hB_cov : ∀ s t : ℝ≥0, cov[B s, B t; P] = nfbmCov H m s t) {α : ℝ} (hα : α < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar B 1 α n ω) atTop (𝓝 0) := by
  have hP := hB_gp.isProbabilityMeasure
  let C₀ := nfbmConst (H - 1) * Ring.choose (2 * H - 3) (m - 2)
  have hr_lt : (2 : ℝ) ^ (α - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr_pos : 0 < (2 : ℝ) ^ (α - 1) := by positivity
  have hMean : Tendsto (fun n ↦ ∫ ω, weightedQuadraticVar B 1 α n ω ∂P) atTop (𝓝 0) := by
    have hbd (n : ℕ) : ∫ ω, weightedQuadraticVar B 1 α n ω ∂P ≤ C₀ * ((2 : ℝ) ^ (α - 1)) ^ n := by
      rw [integral_weightedQuadraticVar_one hB_gp α n]
      have hpow : (2 : ℝ) ^ (α * (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ)) = ((2 : ℝ) ^ (α - 1)) ^ n := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (α - 1)) n,
          ← Real.rpow_mul (by norm_num)]; congr 1; ring
      exact (mul_le_mul_of_nonneg_left (nfbm_sum_diag_incrCov_le hm hH0 hH1 hB_gp hB_mean hB_cov n)
        (by positivity)).trans_eq (by rw [← hpow]; ring)
    exact squeeze_zero (fun n ↦ integral_nonneg fun ω ↦ weightedQuadraticVar_nonneg B 1 α n ω) hbd
      (by simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul C₀)
  have hVar : Summable (fun n ↦ Var[weightedQuadraticVar B 1 α n; P]) := by
    have hbd (n : ℕ) :
        Var[weightedQuadraticVar B 1 α n; P] ≤ 2 * C₀ ^ 2 * (((2 : ℝ) ^ (α - 1)) ^ 2) ^ n := by
      rw [variance_weightedQuadraticVar_one hB_gp hB_mean α n]
      have hsum_sq : ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ n), ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
          incrCov B P n n j k ^ 2 ≤
          (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov B P n n k k) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
          incrCov_sq_le (fun t ↦ (hB_gp.hasGaussianLaw_eval t).memLp_two) n n j k
      have hsq_le := pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ incrCov_self_nonneg B P n k)
        (nfbm_sum_diag_incrCov_le hm hH0 hH1 hB_gp hB_mean hB_cov n) 2
      have hpow : (2 : ℝ) ^ (2 * α * (n : ℝ)) * ((2 : ℝ) ^ (-(n : ℝ))) ^ 2 =
          (((2 : ℝ) ^ (α - 1)) ^ 2) ^ n := by
        rw [sq ((2 : ℝ) ^ (-(n : ℝ))), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_natCast (((2 : ℝ) ^ (α - 1)) ^ 2) n, sq ((2 : ℝ) ^ (α - 1)),
          ← Real.rpow_add (by norm_num), ← Real.rpow_mul (by norm_num)]; congr 1; ring
      exact (mul_le_mul_of_nonneg_left (hsum_sq.trans hsq_le) (by positivity)).trans_eq
        (by rw [mul_pow, ← hpow]; ring)
    exact Summable.of_nonneg_of_le (fun n ↦ variance_nonneg _ _) hbd
      ((summable_geometric_of_lt_one (sq_nonneg _)
        (by simpa using pow_lt_one₀ hr_pos.le hr_lt two_ne_zero)).mul_left (2 * C₀ ^ 2))
  exact tendsto_zero_ae_of_tendsto_integral_of_summable_variance
    (fun n ↦ memLp_weightedQuadraticVar hB_gp 1 α n) hMean hVar

/-- Subcritical part (Eq. (2.3)) of Theorem 2.2: for `m ≥ 2`,
`H ∈ (m - 1, m)`, `T > 0`, and `α < 1`, the weighted quadratic variation of `B_{H,m}` on `[0, T]`
converges `P`-almost surely to `0`. -/
theorem nfbm_thm_subcritical {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {m : ℕ} (hm : 2 ≤ m) (hH0 : (m : ℝ) - 1 < H) (hH1 : H < m)
    {B : ℝ≥0 → Ω → ℝ}
    (hB_gp : IsGaussianProcess B P) (hB_mean : ∀ t : ℝ≥0, ∫ ω, B t ω ∂P = 0)
    (hB_cov : ∀ s t : ℝ≥0, cov[B s, B t; P] = nfbmCov H m s t)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) :
    ∀ α : ℝ, α < 1 →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar B T α n ω) atTop (𝓝 0) := by
  intro α hα
  have hm1 : 1 ≤ m := by omega
  filter_upwards [nfbm_thm_subcritical_one hm hH0 hH1
    (isGaussianProcess_scale hB_gp ((T : ℝ) ^ (-H)) T)
    (fun t ↦ by rw [integral_const_mul, hB_mean (T * t), mul_zero])
    (nfbm_scale_cov hm1 hH0 hB_cov hT) hα] with ω hω
  simp_rw [weightedQuadraticVar_eq_scale B hT H α _ ω]
  simpa [mul_zero] using hω.const_mul ((T : ℝ) ^ (2 * H))

/-- Supercritical part (Eq. (2.4)) of Theorem 2.2: for `m ≥ 3`,
`H ∈ (m - 1, m)`, `T > 0`, and `α > 1`, the weighted quadratic variation of `B_{H,m}` on `[0, T]`
diverges `P`-almost surely to `+∞`. -/
theorem nfbm_thm_supercritical {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {m : ℕ} (hm : 3 ≤ m) (hH0 : (m : ℝ) - 1 < H) (hH1 : H < m)
    {B : ℝ≥0 → Ω → ℝ}
    (hB_gp : IsGaussianProcess B P) (hB_mean : ∀ t : ℝ≥0, ∫ ω, B t ω ∂P = 0)
    (hB_cov : ∀ s t : ℝ≥0, cov[B s, B t; P] = nfbmCov H m s t)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) :
    ∀ α : ℝ, 1 < α →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar B T α n ω) atTop atTop := by
  intro α hα; have hm1 : 1 ≤ m := by omega
  let B_scaled : ℝ≥0 → Ω → ℝ := fun t ω ↦ (T : ℝ) ^ (-H) * B (T * t) ω
  have hB_scaled_gp := isGaussianProcess_scale hB_gp ((T : ℝ) ^ (-H)) T
  have hB_scaled_mean : ∀ t : ℝ≥0, ∫ ω, ((T : ℝ) ^ (-H) * B (T * t) ω) ∂P = 0 :=
    fun t ↦ by rw [integral_const_mul, hB_mean (T * t), mul_zero]
  have hB_scaled_cov := nfbm_scale_cov hm1 hH0 hB_cov hT
  obtain ⟨Ω', _, _, P', hP', B', hB', _, _⟩ :=
    exists_contDiff_isNthOrderFractionalBrownianMotion m hm1 hH0 hH1
  have hVar1 : 0 < Var[B' 1; P'] := by
    rw [← covariance_self (hB'.aemeasurable 1), hB'.covariance_eval 1 1]
    exact nfbmCov_self_pos hm1 hH0 hH1 zero_lt_one
  have hNonconst : ∀ᵐ ω ∂P',
      ¬ (∀ s ∈ Icc (0 : ℝ≥0) 1, ∀ t ∈ Icc (0 : ℝ≥0) 1, B' s ω = B' t ω) := by
    filter_upwards [hB'.eval_zero_ae_eq_zero hm1 hH0,
      ae_ne_zero_of_hasGaussianLaw_of_variance_pos
        (hB'.isGaussianProcess.hasGaussianLaw_eval 1) hVar1] with ω h0 h1 hconst
    exact h1 (h0 ▸ (hconst 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).symm)
  have hB'_div := tendsto_atTop_ae_of_contDiffOn_Ioi_two hB'.ae_continuous
    (hB'.ae_contDiffOn_Ioi_two hm hH0 hH1) hNonconst hα
  have hdiv := tendsto_atTop_ae_weightedQuadraticVar_of_cov_eq
    hB_scaled_gp hB_scaled_mean hB_scaled_cov
    hB'.isGaussianProcess hB'.integral_eval hB'.covariance_eval hB'_div
  filter_upwards [hdiv] with ω hω
  simp_rw [weightedQuadraticVar_eq_scale B hT H α _ ω]
  exact hω.const_mul_atTop (Real.rpow_pos_of_pos hT _)

/-- **Theorem 2.2**: for `m ≥ 3`, `H ∈ (m - 1, m)`, and `T > 0`, every centered Gaussian process
`B` under `P` with covariance `nfbmCov H m` has critical exponent `γ = 1` on `[0, T]`. -/
theorem nfbm_thm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {m : ℕ} (hm : 3 ≤ m) (hH0 : (m : ℝ) - 1 < H) (hH1 : H < m)
    {B : ℝ≥0 → Ω → ℝ}
    (hB_gp : IsGaussianProcess B P) (hB_mean : ∀ t : ℝ≥0, ∫ ω, B t ω ∂P = 0)
    (hB_cov : ∀ s t : ℝ≥0, cov[B s, B t; P] = nfbmCov H m s t)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) : HasCriticalExponentOn B P T 1 := by
  rw [hasCriticalExponentOn_iff]
  exact ⟨nfbm_thm_subcritical (by omega) hH0 hH1 hB_gp hB_mean hB_cov hT,
    nfbm_thm_supercritical hm hH0 hH1 hB_gp hB_mean hB_cov hT⟩

/-- **Theorem 2.5**: for `m ≥ 2`, `H ∈ (m - 1, m)`, and `T > 0`, the critical
(`α = 1`) weighted quadratic variation of `B_{H,m}` on `[0, T]` converges in `L^p(P)` for every
`p ∈ (1, ∞)` to a non-constant random variable `Y` with `0 < Var[Y; P]`. -/
theorem thm_nfbm_ip {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} {m : ℕ} (hm : 2 ≤ m) (hH0 : (m : ℝ) - 1 < H) (hH1 : H < m)
    {B : ℝ≥0 → Ω → ℝ}
    (hB_gp : IsGaussianProcess B P) (hB_mean : ∀ t : ℝ≥0, ∫ ω, B t ω ∂P = 0)
    (hB_cov : ∀ s t : ℝ≥0, cov[B s, B t; P] = nfbmCov H m s t)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) :
    ∃ Y : Ω → ℝ, AEMeasurable Y P ∧ 0 < Var[Y; P] ∧ (∀ c : ℝ, ¬ (Y =ᵐ[P] fun _ ↦ c)) ∧
      ∀ p : ℝ, 1 < p → MemLp Y (ENNReal.ofReal p) P ∧
        Tendsto (fun n ↦ eLpNorm (weightedQuadraticVar B T 1 n - Y) (ENNReal.ofReal p) P)
          atTop (𝓝 0) := by
  have hm1 : 1 ≤ m := by omega
  let B_scaled : ℝ≥0 → Ω → ℝ := fun t ω ↦ (T : ℝ) ^ (-H) * B (T * t) ω
  have hB_scaled_gp := isGaussianProcess_scale hB_gp ((T : ℝ) ^ (-H)) T
  have hB_scaled_mean : ∀ t : ℝ≥0, ∫ ω, ((T : ℝ) ^ (-H) * B (T * t) ω) ∂P = 0 :=
    fun t ↦ by rw [integral_const_mul, hB_mean (T * t), mul_zero]
  have hB_scaled_cov := nfbm_scale_cov hm1 hH0 hB_cov hT
  let M : ℝ := nfbmConst (H - 1) * Ring.choose (2 * H - 3) (m - 2)
  have hBdd : ∃ M' : ℝ, ∀ n : ℕ,
      (2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov B_scaled P n n k k ≤ M' :=
    ⟨M, fun n ↦ (mul_le_mul_of_nonneg_left
      (nfbm_sum_diag_incrCov_le hm hH0 hH1 hB_scaled_gp hB_scaled_mean hB_scaled_cov n)
      (by positivity)).trans_eq (by rw [mul_left_comm, ← Real.rpow_add (by norm_num),
        add_neg_cancel, Real.rpow_zero, mul_one])⟩
  have hPos : 0 < incrCov B_scaled P 0 0 1 1 := by
    rw [incrCov_apply]; simp only [pow_zero, div_one, Nat.sub_self, Nat.cast_zero, Nat.cast_one]
    have hsq : ∫ ω, (B_scaled 1 ω - B_scaled 0 ω) * (B_scaled 1 ω - B_scaled 0 ω) ∂P =
        ∫ ω, (B_scaled 1 ω - B_scaled 0 ω) ^ 2 ∂P := by congr 1 with ω; ring
    rw [hsq, integral_sub_sq_of_cov hB_scaled_gp hB_scaled_mean hB_scaled_cov 0 1]
    simp only [nfbmCov_zero_left hm1 hH0, add_zero, mul_zero, sub_zero]
    exact nfbmCov_self_pos hm1 hH0 hH1 zero_lt_one
  obtain ⟨Y₀, hY₀_ae, hY₀_var, hY₀_nc, hY₀_lp⟩ :=
    prop_lp_convergence_of_var_zero_one_pos hB_scaled_gp hB_scaled_mean hBdd hPos
  let c : ℝ := (T : ℝ) ^ (2 * H); have hc_pos : 0 < c := Real.rpow_pos_of_pos hT _
  refine ⟨fun ω ↦ c * Y₀ ω, hY₀_ae.const_mul c, ?_, ?_, fun p hp ↦ ?_⟩
  · rw [variance_const_mul]; exact mul_pos (sq_pos_of_pos hc_pos) hY₀_var
  · intro c' hc'; refine hY₀_nc (c' / c) ?_
    filter_upwards [hc'] with ω hω; exact eq_div_of_mul_eq hc_pos.ne' (by linarith)
  · obtain ⟨hmem, hlim⟩ := hY₀_lp p hp; refine ⟨hmem.const_mul c, ?_⟩
    have hsub (n : ℕ) : weightedQuadraticVar B T 1 n - (fun ω ↦ c * Y₀ ω) =
        c • (weightedQuadraticVar B_scaled 1 1 n - Y₀) := by
      ext ω; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [weightedQuadraticVar_eq_scale B hT H 1 n ω]; ring
    simp_rw [hsub, eLpNorm_const_smul]
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr eNorm_ne_top)

end MainTheorems

section NonVacuity

/-- Joint non-vacuity witness for `m ≥ 3`, `(m : ℝ) - 1 < H < m`, and `0 < (T : ℝ)`:
instantiates `exists_contDiff_isNthOrderFractionalBrownianMotion` together with non-degenerate
variance `0 < Var[B T; P]`, `nfbm_thm_subcritical`, `nfbm_thm`, and `thm_nfbm_ip`. -/
theorem nthOrderFractional_exists_thm_and_ip
    (m : ℕ) (hm : 3 ≤ m) {H : ℝ} (hH0 : (m : ℝ) - 1 < H) (hH1 : H < m)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (B : ℝ≥0 → Ω → ℝ),
      IsNthOrderFractionalBrownianMotion H m B P ∧ (∀ ω, Continuous (B · ω)) ∧
      (∀ ω, ContDiffOn ℝ ((m - 1 : ℕ) : WithTop ℕ∞)
        (fun t : ℝ ↦ B (Real.toNNReal t) ω) (Ioi 0)) ∧ 0 < Var[B T; P] ∧
      (∀ α : ℝ, α < 1 →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar B T α n ω) atTop (𝓝 0)) ∧
      HasCriticalExponentOn B P T 1 ∧
      (∃ Y : Ω → ℝ, AEMeasurable Y P ∧ 0 < Var[Y; P] ∧ (∀ c : ℝ, ¬ (Y =ᵐ[P] fun _ ↦ c)) ∧
        ∀ p : ℝ, 1 < p → MemLp Y (ENNReal.ofReal p) P ∧
          Tendsto (fun n ↦ eLpNorm (weightedQuadraticVar B T 1 n - Y) (ENNReal.ofReal p) P)
            atTop (𝓝 0)) := by
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨Ω, hNontriv, mΩ, P, hP, B, hB, hB_cont, hB_cd⟩ :=
    exists_contDiff_isNthOrderFractionalBrownianMotion m hm1 hH0 hH1
  have hVar : 0 < Var[B T; P] := by
    rw [← covariance_self (hB.aemeasurable T), hB.covariance_eval T T]
    exact nfbmCov_self_pos hm1 hH0 hH1 (NNReal.coe_pos.mp hT)
  exact ⟨Ω, hNontriv, mΩ, P, hP, B, hB, hB_cont, hB_cd, hVar,
    nfbm_thm_subcritical hm2 hH0 hH1 hB.isGaussianProcess hB.integral_eval hB.covariance_eval hT,
    nfbm_thm hm hH0 hH1 hB.isGaussianProcess hB.integral_eval hB.covariance_eval hT,
    thm_nfbm_ip hm2 hH0 hH1 hB.isGaussianProcess hB.integral_eval hB.covariance_eval hT⟩

/-- Unconditional concrete intended-domain witness instantiating both the `m = 2` regime
(`H = 3 / 2`, `T = 1`) and the `m = 3` regime (`H = 5 / 2`, `T = 1`). -/
theorem nthOrderFractional_concrete_witness :
    (∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (B : ℝ≥0 → Ω → ℝ),
      IsNthOrderFractionalBrownianMotion (3 / 2) 2 B P ∧ 0 < Var[B 1; P] ∧
      (∀ α : ℝ, α < 1 →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar B 1 α n ω) atTop (𝓝 0)) ∧
      (∃ Y : Ω → ℝ, AEMeasurable Y P ∧ 0 < Var[Y; P] ∧ (∀ c : ℝ, ¬ (Y =ᵐ[P] fun _ ↦ c)) ∧
        ∀ p : ℝ, 1 < p → MemLp Y (ENNReal.ofReal p) P ∧
          Tendsto (fun n ↦ eLpNorm (weightedQuadraticVar B 1 1 n - Y) (ENNReal.ofReal p) P)
            atTop (𝓝 0))) ∧
    (∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (B : ℝ≥0 → Ω → ℝ),
      IsNthOrderFractionalBrownianMotion (5 / 2) 3 B P ∧ 0 < Var[B 1; P] ∧
      HasCriticalExponentOn B P 1 1 ∧
      (∃ Y : Ω → ℝ, AEMeasurable Y P ∧ 0 < Var[Y; P] ∧ (∀ c : ℝ, ¬ (Y =ᵐ[P] fun _ ↦ c)) ∧
        ∀ p : ℝ, 1 < p → MemLp Y (ENNReal.ofReal p) P ∧
          Tendsto (fun n ↦ eLpNorm (weightedQuadraticVar B 1 1 n - Y) (ENNReal.ofReal p) P)
            atTop (𝓝 0))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Ω, hNontriv, mΩ, P, hP, B, hB, _, _⟩ :=
      exists_contDiff_isNthOrderFractionalBrownianMotion 2 (by omega)
        (H := 3 / 2) (by norm_num) (by norm_num)
    have hVar : 0 < Var[B 1; P] := by
      rw [← covariance_self (hB.aemeasurable 1), hB.covariance_eval 1 1]
      exact nfbmCov_self_pos (by omega) (by norm_num) (by norm_num) zero_lt_one
    exact ⟨Ω, hNontriv, mΩ, P, hP, B, hB, hVar,
      nfbm_thm_subcritical le_rfl (by norm_num) (by norm_num)
        hB.isGaussianProcess hB.integral_eval hB.covariance_eval (T := 1) (by norm_num),
      thm_nfbm_ip le_rfl (by norm_num) (by norm_num)
        hB.isGaussianProcess hB.integral_eval hB.covariance_eval (T := 1) (by norm_num)⟩
  · obtain ⟨Ω, hNontriv, mΩ, P, hP, B, hB, _, _, hVar, _, hCrit, hIp⟩ :=
      nthOrderFractional_exists_thm_and_ip 3 le_rfl (H := 5 / 2) (by norm_num) (by norm_num)
        (T := 1) (by norm_num)
    exact ⟨Ω, hNontriv, mΩ, P, hP, B, hB, hVar, hCrit, hIp⟩

end NonVacuity

end

end

end Papers.arxiv_2105_02385
