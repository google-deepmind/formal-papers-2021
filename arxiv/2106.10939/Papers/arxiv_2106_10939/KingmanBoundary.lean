module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Huillet, Martin Möhle, "Asymptotic
   genealogies for a class of generalized Wright-Fisher models", arXiv:2106.10939,
   https://arxiv.org/abs/2106.10939. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.Coalescent.DomainOfAttraction
public import Papers.arxiv_2106_10939.KingmanRegime

import PaperLib.Probability.Moments.BinghamDoney
import PaperLib.Probability.Moments.LaplaceMoments
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Kingman Boundary Case: $\alpha = 2$ (Theorem 1(ii))

This module formalizes the $\alpha = 2$ boundary Kingman regime (Theorem 1(ii)) of Thierry Huillet
and Martin Möhle, *Asymptotic genealogies for a class of generalized Wright–Fisher models*
(`arXiv:2106.10939v2`), proving unconditional Kingman attraction and the $m_2(N)/(\mu^2 N)$
coalescence-probability asymptotic alongside the divergence characterization
$\mathbb{E}[X^2] = \infty \iff \ell^*(\infty) = \infty$.

## Main declarations

All declarations below belong to namespace `Papers.arxiv_2106_10939`:

* `IsIIDPosSeq.not_integrable_sq_iff_tendsto_logIntegralStar_atTop`,
  `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_two`,
  `IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_two_divergent`,
  `IsIIDPosSeq.tendsto_modelPhi_three_div_coalescenceProb_of_hasRegularTail_two`,
  `IsIIDPosSeq.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_two`,
  `IsIIDPosSeq.inContinuousDomainOfAttraction_kingman_of_hasRegularTail_two`,
  `IsIIDPosSeq.theorem1_part_ii_divergent`,
  `IsIIDPosSeq.theorem1_part_ii_unconditional_kingman`.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 2 (`\label{results}`,
  lines 427–432, 460–461) and Section 4 (`\label{proofs}`, lines 1062–1174).

## Formalization notes

Theorem 1(ii) (`\label{main}` (ii), lines 427–432) asserts $c_N \sim 2 \ell^*(N) / (\mu^2 N)$
assuming only $\mathbb{P}(X > x) \sim x^{-2} \ell(x)$, which fails when $\mathbb{E}[X^2] < \infty$
(equivalently $\ell^*(\infty) < \infty$); see `KingmanCounterexample.lean` and `README.md`.
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal NNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-! ### 1. Moment-Truncation and Laplace-Scale Helpers -/

section BoundaryHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma locallyIntegrableOn_div_id {ℓ : ℝ → ℝ}
    (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) :
    LocallyIntegrableOn (fun t : ℝ ↦ ℓ t / t) (Ici 1) volume := by
  rw [show (fun t : ℝ ↦ ℓ t / t) = fun t ↦ t⁻¹ * ℓ t from funext fun _ ↦ by ring]
  exact hloc.continuousOn_mul (continuousOn_inv₀.mono fun _ (h : 1 ≤ _) ↦
    (zero_lt_one.trans_le h).ne') isClosed_Ici.isLocallyClosed

/-- Interval integrability of $2 t \, \nu((t, \infty))$ on bounded intervals. -/
lemma intervalIntegrable_two_mul_tail (ν : Measure ℝ) [IsProbabilityMeasure ν] (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ 2 * t * ν.real (Ioi t)) volume a b :=
  (Antitone.intervalIntegrable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)).continuousOn_mul
    (continuous_const.mul continuous_id).continuousOn

private lemma measurable_laplaceX [SFinite μ] (hX : IsIIDPosSeq μ X) :
    Measurable (laplaceX μ X) := by
  simpa only [laplaceX_def] using ((measurable_fst.neg.mul
    ((hX.measurable 0).comp measurable_snd)).exp).stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_laplace_moment (ν : Measure ℝ) [SFinite ν] (k : ℕ) :
    Measurable (fun u : ℝ ↦ ∫ x, x ^ k * Real.exp (-u * x) ∂ν) :=
  (((measurable_snd.pow_const k).mul
    (measurable_fst.neg.mul measurable_snd).exp).stronglyMeasurable).integral_prod_right.measurable

private lemma integral_id_mul_exp_neg_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-c * t) = 1 / c ^ 2 := by
  have h1 : EqOn (fun t : ℝ ↦ t * Real.exp (-c * t))
      (fun t ↦ t ^ ((2 : ℝ) - 1) * Real.exp (-(c * t))) (Ioi 0) :=
    fun t _ ↦ by dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hc,
    Real.Gamma_two, mul_one, Real.rpow_two, div_pow, one_pow]

private lemma integrable_Iic_sq {ν : Measure ℝ} [IsFiniteMeasure ν] (hneg : ν (Iio 0) = 0)
    (B : ℝ) : Integrable (fun x : ℝ ↦ x ^ 2) (ν.restrict (Iic B)) :=
  Integrable.of_bound (continuous_pow 2).aestronglyMeasurable ((max B 0) ^ 2)
    ((ae_restrict_mem measurableSet_Iic).mp ((ae_restrict_of_ae (ae_iff.mpr (by
      rwa [show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext; simp]))).mono fun x hx0 hxB ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg x)]
      exact pow_le_pow_left₀ hx0 (hxB.trans (le_max_left B 0)) 2))

/-- Second-moment integrability from uniform truncation bounds on $(-\infty, n]$. -/
lemma integrable_sq_of_bound_Iic {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hneg : ν (Iio 0) = 0) {B : ℝ} (hB : ∀ n : ℕ, ∫ x in Iic (n : ℝ), x ^ 2 ∂ν ≤ B) :
    Integrable (fun x : ℝ ↦ x ^ 2) ν := by
  refine ⟨(continuous_pow 2).aestronglyMeasurable, ?_⟩
  have hsup : (fun x : ℝ ↦ ⨆ n : ℕ, (Iic (n : ℝ)).indicator (fun y : ℝ ↦ ‖y ^ 2‖ₑ) x) =
      fun x : ℝ ↦ ‖x ^ 2‖ₑ := funext fun x ↦ let ⟨n, hn⟩ := exists_nat_ge x
    le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self _ _ x)
      (le_iSup_of_le n (by rw [Set.indicator_of_mem (mem_Iic.mpr hn)]))
  rw [HasFiniteIntegral, ← hsup, lintegral_iSup
    (fun _ ↦ (continuous_pow 2).measurable.eNorm.indicator measurableSet_Iic)
    (fun _ _ h x ↦ Set.indicator_le_indicator_of_subset (Iic_subset_Iic.mpr (Nat.cast_le.mpr h))
      (fun _ ↦ zero_le) x)]
  refine lt_of_le_of_lt (b := ENNReal.ofReal B) (iSup_le fun n ↦ ?_) ENNReal.ofReal_lt_top
  have hnn : ∀ᵐ x ∂ν.restrict (Iic (n : ℝ)), 0 ≤ x ^ 2 := Eventually.of_forall fun _ ↦ sq_nonneg _
  rw [lintegral_indicator measurableSet_Iic, lintegral_congr_ae (hnn.mono fun _ _ ↦
    Real.eNorm_eq_ofReal (sq_nonneg _)), ← ofReal_integral_eq_lintegral_ofReal
    (integrable_Iic_sq hneg n) hnn]
  exact ENNReal.ofReal_le_ofReal (hB n)

private lemma tendsto_partialSum_sub_one_div_ae (hX : IsIIDPosSeq μ X)
    (hint : Integrable (X 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ partialSum X (N - 1) ω / (N : ℝ)) atTop (𝓝 (meanX μ X)) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / (N : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hratio : Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) :=
    h1.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ by
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only; rw [Nat.cast_sub hN, Nat.cast_one]; field_simp [hN0])
  filter_upwards [ProbabilityTheory.strong_law_ae X hint (fun _ _ hij ↦ hX.iIndep.indepFun hij)
    hX.ident] with ω hω
  have hmul := (hω.comp (tendsto_sub_atTop_nat 1)).mul hratio; rw [← meanX_def, mul_one] at hmul
  refine hmul.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun N hN ↦ ?_)
  dsimp only [Function.comp_apply]; rw [partialSum_apply, smul_eq_mul, inv_mul_eq_div,
    div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (by omega : N - 1 ≠ 0))]

private lemma tendsto_prob_sum_Ico_one_le_zero [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    (hint : Integrable (X 0) μ) {c : ℝ} (hc : c < meanX μ X) :
    Tendsto (fun N : ℕ ↦ μ.real {ω | ∑ i ∈ Finset.Ico 1 N, X i ω ≤ c * (N : ℝ)}) atTop (𝓝 0) := by
  let A : ℕ → Set Ω := fun N ↦ {ω | partialSum X (N - 1) ω ≤ c * (N : ℝ)}
  have hA : ∀ N, MeasurableSet (A N) :=
    fun N ↦ measurableSet_le (hX.measurable_partialSum (N - 1)) measurable_const
  have hF : Tendsto (fun N : ℕ ↦ ∫ ω, (A N).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (measurable_one.indicator (hA N)).aestronglyMeasurable) (integrable_const 1)
      (fun N ↦ Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ A N <;> simp [h]) ?_
    filter_upwards [tendsto_partialSum_sub_one_div_ae hX hint] with ω hω
    exact tendsto_const_nhds.congr' (((eventually_ge_atTop (1 : ℕ)).and
      (hω.eventually (Ioi_mem_nhds hc))).mono fun N ⟨hN, hgt⟩ ↦ by
        dsimp only
        rw [Set.indicator_of_notMem (not_le.mpr ((lt_div_iff₀ (Nat.cast_pos.mpr hN)).mp hgt))])
  refine hF.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ ?_)
  have hid := hX.identDistrib_sum_Ico 1 (N - 1); rw [Nat.add_sub_cancel' hN] at hid
  have hmap := congrArg (fun ν : Measure ℝ ↦ ν.real (Iic (c * (N : ℝ)))) hid.map_eq
  rw [Measure.real_def, Measure.map_apply (Finset.measurable_sum _ fun i _ ↦ hX.measurable i)
    measurableSet_Iic, Measure.real_def,
    Measure.map_apply (hX.measurable_partialSum (N - 1)) measurableSet_Iic] at hmap
  rw [integral_indicator (hA N), setIntegral_const, smul_eq_mul, mul_one]; exact hmap.symm

private lemma tendsto_laplaceX_div_pow_sub_one [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    (hint : Integrable (X 0) μ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ ↦ (laplaceX μ X (t / (N : ℝ))) ^ (N - 1)) atTop
      (𝓝 (Real.exp (-(t * meanX μ X)))) := by
  rcases ht.eq_or_lt with rfl | ht_pos; · simp
  let g : ℕ → Ω → ℝ := fun N ω ↦ (N : ℝ) * (Real.exp (-(t / (N : ℝ)) * X 0 ω) - 1)
  have hslope : Tendsto (fun N : ℕ ↦ (N : ℝ) * (laplaceX μ X (t / (N : ℝ)) - 1))
      atTop (𝓝 (-(t * meanX μ X))) := by
    rw [show -(t * meanX μ X) = ∫ ω, -(t * X 0 ω) ∂μ by
      rw [integral_neg, integral_const_mul, meanX_def]]
    refine (tendsto_integral_filter_of_dominated_convergence (F := g) (fun ω ↦ t * ‖X 0 ω‖)
      (Eventually.of_forall fun N ↦ (((((hX.measurable 0).const_mul
        (-(t / (N : ℝ)))).exp).sub measurable_const).const_mul (N : ℝ)).aestronglyMeasurable)
      ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ (hX.nonneg_ae_all 0).mono fun ω hω ↦ by
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hexp1 : Real.exp (-(t / (N : ℝ)) * X 0 ω) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg ht_pos.le hNpos.le)) hω)
        have hadd1 := Real.add_one_le_exp (-(t / (N : ℝ)) * X 0 ω); dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hNpos.le,
          abs_of_nonpos (sub_nonpos.mpr hexp1), neg_sub, Real.norm_of_nonneg hω]
        have hm := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(t / (N : ℝ)) * X 0 ω) ≤
          (t / (N : ℝ)) * X 0 ω by linarith) hNpos.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hNpos.ne'] at hm)
      (hint.norm.const_mul t) (Eventually.of_forall fun ω ↦ ?_)).congr'
      ((eventually_ge_atTop (1 : ℕ)).mono fun N _ ↦ by
        dsimp only [g]; rw [integral_const_mul, integral_sub (hX.integrable_exp_neg_mul
          (div_nonneg ht_pos.le (Nat.cast_nonneg N)) 0) (integrable_const 1),
          integral_const, probReal_univ, one_smul, ← laplaceX_apply])
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * X 0 ω)) (-(X 0 ω)) 0 := by
      simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul, neg_mul] using
        ((hasDerivAt_neg (0 : ℝ)).mul_const (X 0 ω)).exp
    have htN : Tendsto (fun N : ℕ ↦ t / (N : ℝ)) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
        (eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ (div_pos ht_pos (Nat.cast_pos.mpr hN)).ne'⟩
    have hcs := ((hasDerivAt_iff_tendsto_slope.mp hd).comp htN).const_mul t; rw [mul_neg] at hcs
    refine hcs.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ ?_)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply, g]; rw [slope_def_field]
    simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero]; field_simp [ht_pos.ne', hN0]
  have hpowN := Real.tendsto_one_add_pow_exp_of_tendsto hslope; simp only [add_sub_cancel] at hpowN
  have hbase : Tendsto (fun N : ℕ ↦ laplaceX μ X (t / (N : ℝ))) atTop (𝓝 1) := by
    have hsub := (hslope.div_atTop tendsto_natCast_atTop_atTop).congr'
      ((eventually_ge_atTop (1 : ℕ)).mono fun N _ ↦
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)))
    simpa only [zero_add, sub_add_cancel] using hsub.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hdiv := hpowN.div hbase one_ne_zero; rw [div_one] at hdiv
  refine hdiv.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ ?_)
  have hpos := (hX.laplaceX_pos (div_nonneg ht_pos.le (Nat.cast_nonneg N))).ne'
  dsimp only [Pi.div_apply]; rw [← mul_div_cancel_right₀ (laplaceX μ X (t / (N : ℝ)) ^ (N - 1))
    hpos, ← pow_succ, Nat.sub_add_cancel hN]

end BoundaryHelpers

/-! ### 2. Theorem 1(ii): Boundary Case $\alpha = 2$ (`\label{main}` (ii)) -/

section Theorem1PartII

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

private lemma integrableOn_Ioi_laplace_moment [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ ((k : ℝ) - 1) * (laplaceX μ X u) ^ (N - 1) *
      (∫ x, x ^ k * Real.exp (-u * x) ∂(lawX μ X))) (Ioi 0) volume := by
  let ν := lawX μ X; have hprob_ν := hX.isProbabilityMeasure_lawX
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨(((measurable_id.pow_const _).mul ((measurable_laplaceX hX).pow_const _)).mul
    (measurable_laplace_moment ν k)).aestronglyMeasurable, ?_⟩
  let F : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ ((k : ℝ) - 1) * (q.2 ^ k * Real.exp (-q.1 * q.2))
  have hF_m : Measurable F := (measurable_fst.pow_const _).mul
    ((measurable_snd.pow_const k).mul (measurable_fst.neg.mul measurable_snd).exp)
  have h_le : ∫⁻ u in Ioi (0 : ℝ), ‖u ^ ((k : ℝ) - 1) * (laplaceX μ X u) ^ (N - 1) *
      (∫ x, x ^ k * Real.exp (-u * x) ∂ν)‖ₑ ≤
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (F (u, x)) ∂ν := by
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun u (hu : 0 < u) ↦ ?_)
    have hψ := (hX.laplaceX_pos hu.le).le
    have hg : 0 ≤ ∫ x, x ^ k * Real.exp (-u * x) ∂ν := integral_nonneg_of_ae
      ((lawX_pos_ae hX).mono fun x hx ↦ mul_nonneg (pow_nonneg hx.le k) (Real.exp_pos _).le)
    have hle1 : u ^ ((k : ℝ) - 1) * (laplaceX μ X u) ^ (N - 1) *
        (∫ x, x ^ k * Real.exp (-u * x) ∂ν) ≤
        u ^ ((k : ℝ) - 1) * ∫ x, x ^ k * Real.exp (-u * x) ∂ν := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_one₀ hψ (hX.laplaceX_le_one hu.le)) (Real.rpow_nonneg hu.le _)) hg
    rw [Real.eNorm_eq_ofReal (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _)
      (pow_nonneg hψ _)) hg)]
    refine (ENNReal.ofReal_le_ofReal hle1).trans_eq ?_
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((integrable_pow_mul_exp_neg_mul_of_pos hX.lawX_Iio_zero hu k).const_mul _)
      ((lawX_pos_ae hX).mono fun x hx ↦ mul_nonneg (Real.rpow_nonneg hu.le _)
        (mul_nonneg (pow_nonneg hx.le k) (Real.exp_pos _).le))]
  have hrow : ∀ᵐ x ∂ν, (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (F (u, x))) =
      ENNReal.ofReal (Real.Gamma k) := by
    filter_upwards [lawX_pos_ae hX] with x hx
    have hFrw : ∀ u : ℝ, F (u, x) = x ^ k * (u ^ ((k : ℝ) - 1) * Real.exp (-(x * u))) :=
      fun u ↦ by dsimp only [F]; rw [show -(x * u) = -u * x by ring]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal (IntegrableOn.congr_fun
        ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hk_pos hx).const_mul (x ^ k))
        (fun u _ ↦ (hFrw u).symm) measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦ mul_nonneg
        (Real.rpow_nonneg hu.le _) (mul_nonneg (pow_nonneg hx.le k) (Real.exp_pos _).le)),
      setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ hFrw u), integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hk_pos hx, one_div, Real.inv_rpow hx.le,
      Real.rpow_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_pos hx k).ne', one_mul]
  rw [HasFiniteIntegral]
  refine (h_le.trans_eq (((lintegral_prod (μ := volume.restrict (Ioi (0 : ℝ))) (ν := ν) _
    hF_m.ennreal_ofReal.aemeasurable).symm.trans (lintegral_prod_symm
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := ν) _ hF_m.ennreal_ofReal.aemeasurable)).trans
    (lintegral_congr_ae hrow))).trans_lt (by
      rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)

/-- **Divergence characterization at $\alpha = 2$**: under `HasRegularTail μ X 2 ℓ` (with
$\ell$ locally integrable on $[1, \infty)$), $\mathbb{E}[X_0^2] = \infty$ iff
$\ell^*(x) = \int_1^x (\ell(t) / t)\,\mathrm{d}t \to \infty$. -/
theorem IsIIDPosSeq.not_integrable_sq_iff_tendsto_logIntegralStar_atTop [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 2 ℓ)
    (hloc : LocallyIntegrableOn ℓ (Ici 1) volume) :
    ¬ Integrable (fun ω ↦ (X 0 ω) ^ 2) μ ↔ Tendsto (logIntegralStar ℓ) atTop atTop := by
  let ν := lawX μ X; have hprob_ν := hX.isProbabilityMeasure_lawX
  let m₂ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, 2 * t * ν.real (Ioi t)
  let I : ℝ → ℝ := fun x ↦ ∫ t in Iic x, t ^ 2 ∂ν
  have hcore := isEquivalent_integral_sq_mul_exp_of_tail_rpow_neg_two hX.lawX_Iio_zero
    ht.measurable ht.slowlyVarying (ht.lawX_tail_equiv hX)
  have hm₂_sv : IsSlowlyVarying m₂ := hcore.1
  have hlim_ratio : Tendsto (fun t : ℝ ↦ (2 * t * ν.real (Ioi t)) / (2 * (ℓ t / t)))
      atTop (𝓝 1) :=
    ((isEquivalent_iff_tendsto_one ((eventually_gt_atTop (0 : ℝ)).mono fun t ht0 ↦
      mul_ne_zero (Real.rpow_pos_of_pos ht0 (-2 : ℝ)).ne' (ht.pos t ht0).ne')).mp
      (ht.lawX_tail_equiv hX)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht0 ↦ by
        have hℓ0 := (ht.pos t ht0).ne'; dsimp only [Pi.div_apply, ν]
        rw [div_eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos ht0 (-2 : ℝ)).ne' hℓ0)
          (mul_ne_zero two_ne_zero (div_ne_zero hℓ0 ht0.ne')),
          show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
        field_simp [ht0.ne', hℓ0])
  have hm₂_iff_star : Tendsto m₂ atTop atTop ↔ Tendsto (logIntegralStar ℓ) atTop atTop := by
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((hlim_ratio.eventually
      (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) one_lt_two)).and (eventually_ge_atTop (1 : ℝ)))
    have hT₁1 : 1 ≤ T₁ := (hT₁ T₁ le_rfl).2; have hloc_div := locallyIntegrableOn_div_id hloc
    have hint_ℓ : ∀ {a b : ℝ}, 1 ≤ a → 1 ≤ b → IntervalIntegrable (fun t ↦ ℓ t / t) volume a b :=
      fun {a b} ha hb ↦ intervalIntegrable_iff.mpr ((hloc_div.integrableOn_compact_subset
        (fun _ (ht_u : _ ∈ uIcc a b) ↦ (le_min ha hb).trans ht_u.1) isCompact_uIcc).mono_set
        uIoc_subset_uIcc)
    have hcomp : ∀ x ≥ T₁, logIntegralStar ℓ x - logIntegralStar ℓ T₁ ≤ m₂ x - m₂ T₁ ∧
        m₂ x - m₂ T₁ ≤ 4 * (logIntegralStar ℓ x - logIntegralStar ℓ T₁) := fun x hx ↦ by
      have hm_sub : m₂ x - m₂ T₁ = ∫ t in T₁..x, 2 * t * ν.real (Ioi t) := by
        dsimp only [m₂]; linarith [intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_two_mul_tail ν 0 T₁) (intervalIntegrable_two_mul_tail ν T₁ x)]
      have hs_sub : logIntegralStar ℓ x - logIntegralStar ℓ T₁ = ∫ t in T₁..x, ℓ t / t := by
        simp only [logIntegralStar_apply]
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hint_ℓ le_rfl hT₁1) (hint_ℓ hT₁1 (hT₁1.trans hx))]
      rw [hm_sub, hs_sub, ← intervalIntegral.integral_const_mul]
      refine ⟨intervalIntegral.integral_mono_on hx (hint_ℓ hT₁1 (hT₁1.trans hx))
          (intervalIntegrable_two_mul_tail ν T₁ x) fun t ht_i ↦ ?_,
          intervalIntegral.integral_mono_on hx (intervalIntegrable_two_mul_tail ν T₁ x)
          ((hint_ℓ hT₁1 (hT₁1.trans hx)).const_mul 4) fun t ht_i ↦ ?_⟩ <;>
        · obtain ⟨h_mem, ht1⟩ := hT₁ t ht_i.1
          have hden : 0 < 2 * (ℓ t / t) := mul_pos two_pos
            (div_pos (ht.pos t (zero_lt_one.trans_le ht1)) (zero_lt_one.trans_le ht1))
          first
          | linarith [(lt_div_iff₀ hden).mp h_mem.1]
          | linarith [(div_lt_iff₀ hden).mp h_mem.2]
    constructor
    · intro hm; rw [tendsto_atTop_atTop]; intro B
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hm (4 * (B - logIntegralStar ℓ T₁) + m₂ T₁)
      exact ⟨max T₁ M, fun x hx ↦ by
        have h2 := (hcomp x ((le_max_left T₁ M).trans hx)).2
        have h3 := hM x ((le_max_right T₁ M).trans hx); linarith⟩
    · intro hs; rw [tendsto_atTop_atTop]; intro B
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hs (B - m₂ T₁ + logIntegralStar ℓ T₁)
      exact ⟨max T₁ M, fun x hx ↦ by
        have h1 := (hcomp x ((le_max_left T₁ M).trans hx)).1
        have h3 := hM x ((le_max_right T₁ M).trans hx); linarith⟩
  have hI_iff_m₂ : ¬ Integrable (fun ω ↦ (X 0 ω) ^ 2) μ ↔ Tendsto m₂ atTop atTop := by
    have hI_mono : Monotone I := fun a b hab ↦ setIntegral_mono_set
      (integrable_Iic_sq hX.lawX_Iio_zero b) (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Iic_subset_Iic.mpr hab))
    have hI_div_m := (isEquivalent_iff_tendsto_one hm₂_sv.eventually_ne_zero).mp hcore.2.2.1
    have hm_div_I := (isEquivalent_iff_tendsto_one ((hm₂_sv.1.and (hI_div_m.eventually
      (lt_mem_nhds zero_lt_one))).mono fun _ ⟨hmx, hIx⟩ ↦
        ((div_pos_iff_of_pos_right hmx).mp hIx).ne')).mp hcore.2.2.1.symm
    constructor
    · intro hnot; rw [integrable_sq_lawX_iff hX] at hnot
      have hI_top : Tendsto I atTop atTop := by
        by_contra hntop; rw [tendsto_atTop_atTop] at hntop; push Not at hntop
        obtain ⟨B, hB⟩ := hntop
        exact hnot (integrable_sq_of_bound_Iic hX.lawX_Iio_zero fun n ↦
          let ⟨m, hm, hmB⟩ := hB (n : ℝ); (hI_mono hm).trans hmB.le)
      exact (Filter.Tendsto.pos_mul_atTop zero_lt_one hm_div_I hI_top).congr'
        ((hI_top.eventually (eventually_gt_atTop (0 : ℝ))).mono fun _ hIx ↦
          div_mul_cancel₀ _ hIx.ne')
    · intro hm_top hsq_int; rw [integrable_sq_lawX_iff hX] at hsq_int
      have hI_top := (Filter.Tendsto.pos_mul_atTop zero_lt_one hI_div_m hm_top).congr'
        (hm₂_sv.eventually_ne_zero.mono fun _ hmx ↦ div_mul_cancel₀ _ hmx)
      obtain ⟨x, hx⟩ := (hI_top.eventually (eventually_gt_atTop (∫ t : ℝ, t ^ 2 ∂ν))).exists
      linarith [setIntegral_le_integral (s := Iic x) hsq_int
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact hI_iff_m₂.trans hm₂_iff_star

private lemma tendsto_integral_psi2_mul_exp_div_m2 [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 2 ℓ) {c : ℝ} (hc : 0 < c) :
    let ν := lawX μ X
    let m₂ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, 2 * t * ν.real (Ioi t)
    let ψ'' : ℝ → ℝ := fun u ↦ ∫ x, x ^ 2 * Real.exp (-u * x) ∂ν
    Tendsto (fun N : ℕ ↦ (∫ t in Ioi (0 : ℝ), ψ'' (t / (N : ℝ)) * (t * Real.exp (-c * t))) /
        m₂ (N : ℝ)) atTop (𝓝 (1 / c ^ 2)) := by
  intro ν m₂ ψ''; have hprob_ν := hX.isProbabilityMeasure_lawX; have hneg := hX.lawX_Iio_zero
  have hpos_ν : ν (Ioi 0) ≠ 0 := by rw [hX.lawX_Ioi_zero]; exact one_ne_zero
  have hcore := isEquivalent_integral_sq_mul_exp_of_tail_rpow_neg_two hneg ht.measurable
    ht.slowlyVarying (ht.lawX_tail_equiv hX)
  have hm₂_sv : IsSlowlyVarying m₂ := hcore.1
  have hψ''_eq : ψ'' ~[𝓝[>] (0 : ℝ)] (fun u ↦ m₂ u⁻¹) := hcore.2.2.2
  have hψ''_sv0 := (isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp hm₂_sv).of_isEquivalent hψ''_eq
  let g : ℝ → ℝ := fun t ↦ t * Real.exp (-c * t)
  have hg_int : ∫ t in Ioi (0 : ℝ), g t = 1 / c ^ 2 := integral_id_mul_exp_neg_Ioi hc
  have hg_pos : 0 < ∫ t in Ioi (0 : ℝ), g t := by rw [hg_int]; positivity
  have hlow : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * g t) (Ioc 0 1) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      (((measurable_id.pow_const _).mul (measurable_id.mul
        (measurable_id.const_mul (-c)).exp)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht_int ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_int.1.le _)
          (mul_nonneg ht_int.1.le (Real.exp_pos _).le)),
          show t ^ (-(1 / 2 : ℝ)) * g t = t ^ (1 / 2 : ℝ) * Real.exp (-c * t) by
            dsimp only [g]; rw [← mul_assoc]; nth_rw 2 [← Real.rpow_one t]
            rw [← Real.rpow_add ht_int.1]; norm_num]
        simpa using mul_le_mul (Real.rpow_le_one ht_int.1.le ht_int.2 (by norm_num))
          (Real.exp_le_one_iff.mpr (by nlinarith [ht_int.1])) (Real.exp_pos _).le zero_le_one)
  have hhigh : IntegrableOn (fun t : ℝ ↦ t ^ (1 : ℝ) * g t) (Ioi 1) volume :=
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (3 : ℝ)) (by norm_num) hc).mono_set
      (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t _ ↦ by
        dsimp only [g]; rw [Real.rpow_one, show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, neg_mul]; ring) measurableSet_Ioi
  have hkar := (hψ''_sv0.isEquivalent_integral_mul (measurable_laplace_moment ν 2)
    (fun x₁ hx₁ ↦ ⟨ψ'' x₁, by
      rintro _ ⟨u, hu, rfl⟩; dsimp only
      rw [abs_of_pos (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν (hx₁.trans_le hu) 2)]
      exact antitoneOn_integral_pow_mul_exp_neg_mul hneg 2 hx₁ (hx₁.trans_le hu) hu⟩)
    (fun _ ht0 ↦ mul_nonneg ht0.le (Real.exp_pos _).le) hg_pos zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one hlow hhigh).2
  have hinvN : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hkar_N : Tendsto (fun N : ℕ ↦ (∫ t in Ioi (0 : ℝ), ψ'' ((N : ℝ)⁻¹ * t) * g t) /
      ψ'' (N : ℝ)⁻¹) atTop (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
    have h1 := ((isEquivalent_iff_tendsto_one (hψ''_sv0.eventually_ne_zero.mono fun _ hx ↦
      mul_ne_zero hx hg_pos.ne')).mp hkar).const_mul (∫ t in Ioi (0 : ℝ), g t); rw [mul_one] at h1
    exact (h1.comp hinvN).congr' ((eventually_ge_atTop (1 : ℕ)).mono fun _ _ ↦ by
      dsimp only [Function.comp_apply, Pi.div_apply]
      rw [mul_div_assoc', mul_comm (∫ t in Ioi (0 : ℝ), g t), mul_div_mul_right _ _ hg_pos.ne'])
  have hψ_m2 : Tendsto (fun N : ℕ ↦ ψ'' (N : ℝ)⁻¹ / m₂ (N : ℝ)) atTop (𝓝 1) :=
    (((isEquivalent_iff_tendsto_one (tendsto_inv_nhdsGT_zero.eventually
      hm₂_sv.eventually_ne_zero)).mp hψ''_eq).comp hinvN).congr
      fun _ ↦ by simp only [Function.comp_apply, Pi.div_apply, inv_inv]
  have hprod := hkar_N.mul hψ_m2; rw [mul_one, hg_int] at hprod
  refine hprod.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ ?_)
  dsimp only [Pi.div_apply]; rw [show (fun t : ℝ ↦ ψ'' ((N : ℝ)⁻¹ * t) * g t) =
      fun t ↦ ψ'' (t / (N : ℝ)) * (t * Real.exp (-c * t)) from
    funext fun _ ↦ by dsimp only [g]; rw [inv_mul_eq_div],
    div_mul_div_cancel₀ (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν
      (inv_pos.mpr (Nat.cast_pos.mpr hN)) 2).ne']

private lemma bound_set_simplicialWeight_sq [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {N : ℕ} (hN : 1 ≤ N) {S : Set ℝ} (hS : MeasurableSet S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hSy : ∀ y ∈ S, c₀ * (N : ℝ) ≤ y) :
    let ν := lawX μ X; let ψ'' : ℝ → ℝ := fun u ↦ ∫ x, x ^ 2 * Real.exp (-u * x) ∂ν
    (N : ℝ) ^ 2 * (∫ ω in {ω | ∑ i ∈ Finset.Ico 1 N, X i ω ∈ S},
        (simplicialWeight X N ⟨0, hN⟩ ω) ^ 2 ∂μ) ≤
      μ.real {ω | ∑ i ∈ Finset.Ico 1 N, X i ω ∈ S} *
        ∫ t in Ioi (0 : ℝ), ψ'' (t / (N : ℝ)) * (t * Real.exp (-c₀ * t)) := by
  intro ν ψ''; have hprob_ν := hX.isProbabilityMeasure_lawX; have hneg := hX.lawX_Iio_zero
  have hpos_ν : ν (Ioi 0) ≠ 0 := by rw [hX.lawX_Ioi_zero]; exact one_ne_zero
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let R : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.Ico 1 N, X i ω; let E : Set Ω := {ω | R ω ∈ S}
  have hR_m : Measurable R := Finset.measurable_sum _ fun i _ ↦ hX.measurable i
  have hE : MeasurableSet E := hR_m hS
  have hR_nn : ∀ᵐ ω ∂μ, 0 ≤ R ω := ((eventually_all_finset (Finset.Ico 1 N)).mpr
    fun i _ ↦ hX.nonneg_ae_all i).mono fun _ h ↦ Finset.sum_nonneg h
  have hS_split : ∀ ω, partialSum X N ω = X 0 ω + R ω := fun ω ↦ by
    have h1 := partialSum_add X 1 (N - 1) ω; rwa [Nat.add_sub_cancel' hN, partialSum_one] at h1
  let F : ℝ × Ω → ℝ := fun q ↦ q.1 * ((X 0 q.2) ^ 2 * Real.exp (-q.1 * X 0 q.2)) *
    (S.indicator (fun _ ↦ (1 : ℝ)) (R q.2) * Real.exp (-q.1 * R q.2))
  have hF_m : Measurable F := (measurable_fst.mul (((hX.measurable 0).comp
    measurable_snd).pow_const 2 |>.mul (measurable_fst.neg.mul ((hX.measurable 0).comp
    measurable_snd)).exp)).mul (((measurable_one.indicator hS).comp (hR_m.comp
    measurable_snd)).mul (measurable_fst.neg.mul (hR_m.comp measurable_snd)).exp)
  have hF_rw : ∀ (u : ℝ) (ω : Ω), F (u, ω) = S.indicator (fun _ ↦ (1 : ℝ)) (R ω) * (X 0 ω) ^ 2 *
      (u ^ ((2 : ℝ) - 1) * Real.exp (-(partialSum X N ω * u))) := fun u ω ↦ by
    dsimp only [F]; rw [hS_split ω, show -((X 0 ω + R ω) * u) = -u * X 0 ω + -u * R ω by ring,
      Real.exp_add, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; ring
  have hrow : ∀ᵐ ω ∂μ, IntegrableOn (fun u : ℝ ↦ F (u, ω)) (Ioi 0) volume ∧
      (∀ u ∈ Ioi (0 : ℝ), 0 ≤ F (u, ω)) ∧
      E.indicator (fun ω ↦ (simplicialWeight X N ⟨0, hN⟩ ω) ^ 2) ω =
        ∫ u in Ioi (0 : ℝ), F (u, ω) ∧
      E.indicator (fun ω ↦ (simplicialWeight X N ⟨0, hN⟩ ω) ^ 2) ω ≤ 1 := by
    filter_upwards [hX.pos_ae, hR_nn] with ω hX0 hR0
    have hSpos : 0 < partialSum X N ω := by rw [hS_split ω]; linarith
    refine ⟨IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ))
        two_pos hSpos).const_mul (S.indicator (fun _ ↦ (1 : ℝ)) (R ω) * (X 0 ω) ^ 2))
        (fun u _ ↦ (hF_rw u ω).symm) measurableSet_Ioi,
      fun u (hu : u ∈ Ioi (0 : ℝ)) ↦ by
        rw [hF_rw u ω]
        exact mul_nonneg (mul_nonneg (Set.indicator_apply_nonneg fun _ ↦ zero_le_one)
          (sq_nonneg _)) (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le),
      ?_, ?_⟩
    · have hind : E.indicator (fun ω ↦ (simplicialWeight X N ⟨0, hN⟩ ω) ^ 2) ω =
          S.indicator (fun _ ↦ (1 : ℝ)) (R ω) * (X 0 ω) ^ 2 *
            (1 / partialSum X N ω) ^ (2 : ℝ) := by
        dsimp only [E]; by_cases hm : R ω ∈ S
        · rw [Set.indicator_of_mem (s := {ω | R ω ∈ S}) hm, Set.indicator_of_mem hm, one_mul,
            simplicialWeight_apply, one_div, Real.rpow_two, div_pow, inv_pow, ← div_eq_mul_inv]
        · rw [Set.indicator_of_notMem (s := {ω | R ω ∈ S}) hm, Set.indicator_of_notMem hm,
            zero_mul, zero_mul]
      rw [hind, show (1 / partialSum X N ω) ^ (2 : ℝ) =
          ∫ u in Ioi (0 : ℝ), u ^ ((2 : ℝ) - 1) * Real.exp (-(partialSum X N ω * u)) by
          rw [Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hSpos, Real.Gamma_two, mul_one],
        ← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (hF_rw u ω).symm
    · by_cases hm : ω ∈ E
      · rw [Set.indicator_of_mem hm, simplicialWeight_apply]
        exact pow_le_one₀ (div_nonneg hX0.le hSpos.le)
          ((div_le_one hSpos).mpr (by rw [hS_split ω]; linarith))
      · rw [Set.indicator_of_notMem hm]; exact zero_le_one
  have hF_int : Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
    ⟨hF_m.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_prod_symm _ hF_m.eNorm.aemeasurable]
      refine lt_of_le_of_lt (lintegral_mono_ae (hrow.mono fun ω ⟨hi, hnn, heq, hle⟩ ↦ ?_))
        (by rw [lintegral_one, measure_univ]; exact ENNReal.one_lt_top)
      have hnn_ae : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ F (u, ω) :=
        (ae_restrict_mem measurableSet_Ioi).mono hnn
      rw [lintegral_congr_ae (hnn_ae.mono fun _ h ↦ Real.eNorm_eq_ofReal h),
        ← ofReal_integral_eq_lintegral_ofReal hi hnn_ae, ← heq]
      exact ENNReal.ofReal_le_one.mpr hle⟩
  have hset : ∫ ω in E, (simplicialWeight X N ⟨0, hN⟩ ω) ^ 2 ∂μ =
      ∫ u in Ioi (0 : ℝ), u * ψ'' u * ∫ ω in E, Real.exp (-u * R ω) ∂μ := by
    rw [← integral_indicator hE, integral_congr_ae (hrow.mono fun _ h ↦ h.2.2.1),
      (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hind : IndepFun (X 0) R μ := by
      simpa only [R, Nat.add_sub_cancel' hN] using hX.indepFun_zero_sum_Ico (N - 1)
    have hint_ind := hind.integral_fun_comp_mul_comp (f := fun x : ℝ ↦ x ^ 2 * Real.exp (-u * x))
      (g := fun y : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) y * Real.exp (-u * y))
      (hX.measurable 0).aemeasurable hR_m.aemeasurable (by fun_prop) (by fun_prop)
    rw [show (fun ω ↦ F (u, ω)) = fun ω ↦ u * (((X 0 ω) ^ 2 * Real.exp (-u * X 0 ω)) *
        (S.indicator (fun _ ↦ (1 : ℝ)) (R ω) * Real.exp (-u * R ω))) from funext fun ω ↦ by
        dsimp only [F]; ring, integral_const_mul, hint_ind, mul_assoc, integral_comp_X_zero hX
        (g := fun x : ℝ ↦ x ^ 2 * Real.exp (-u * x)) (by fun_prop), ← integral_indicator hE]
    congr 2; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [E]; by_cases hm : R ω ∈ S <;> simp [hm]
  have hint_upsi2 : IntegrableOn (fun u : ℝ ↦ u * ψ'' u) (Ioi 0) volume :=
    (integrableOn_Ioi_laplace_moment hX (k := 2) (by norm_num) 1).congr_fun (fun u _ ↦ by
      dsimp only [ψ'', ν]; rw [Nat.sub_self, pow_zero, mul_one,
        show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, Real.rpow_one]) measurableSet_Ioi
  have hm_exp : Measurable (fun u : ℝ ↦ ∫ ω in E, Real.exp (-u * R ω) ∂μ) := by
    have hs : StronglyMeasurable (Function.uncurry fun (u : ℝ) (ω : Ω) ↦
        E.indicator (fun ω ↦ Real.exp (-u * R ω)) ω) :=
      (((measurable_fst.neg.mul (hR_m.comp measurable_snd)).exp).indicator
        (measurable_snd hE)).stronglyMeasurable
    simpa only [integral_indicator hE] using hs.integral_prod_right.measurable
  have hint_exp : ∀ u > (0 : ℝ), IntegrableOn (fun ω ↦ Real.exp (-u * R ω)) E μ := fun u hu ↦
    (Integrable.of_bound ((hR_m.const_mul (-u)).exp).aestronglyMeasurable 1
      (hR_nn.mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hω))).integrableOn
  have hle_psi : ∀ {g : ℝ → ℝ}, Measurable g → (∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u ∧ g u ≤ 1) →
      IntegrableOn (fun u ↦ u * ψ'' u * g u) (Ioi 0) volume := fun {g} hm hb ↦
    hint_upsi2.mono' ((measurable_id.mul (measurable_laplace_moment ν 2)).mul
      hm).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦ by
        have huψ := mul_nonneg hu.le (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν hu 2).le
        rw [Real.norm_of_nonneg (mul_nonneg huψ (hb u hu).1)]
        exact mul_le_of_le_one_right huψ (hb u hu).2)
  have hE1 : μ.real E ≤ 1 := (measureReal_mono (μ := μ) (subset_univ E)).trans probReal_univ.le
  have hmono_u : ∫ u in Ioi (0 : ℝ), u * ψ'' u * ∫ ω in E, Real.exp (-u * R ω) ∂μ ≤
      ∫ u in Ioi (0 : ℝ), u * ψ'' u * (μ.real E * Real.exp (-u * (c₀ * (N : ℝ)))) :=
    setIntegral_mono_on (hle_psi hm_exp fun u hu ↦
      ⟨setIntegral_nonneg hE fun _ _ ↦ (Real.exp_pos _).le,
        (setIntegral_mono_ae_restrict (hint_exp u hu)
          (integrableOn_const (hs := measure_ne_top _ _))
          (ae_restrict_of_ae (hR_nn.mono fun _ hω ↦ Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hω)))).trans_eq
          (by rw [setIntegral_const, smul_eq_mul, mul_one]) |>.trans hE1⟩)
      (hle_psi (measurable_const.mul ((measurable_id.neg.mul measurable_const).exp))
        fun u (hu : 0 < u) ↦ ⟨mul_nonneg measureReal_nonneg (Real.exp_pos _).le,
          (mul_le_mul hE1 (Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hc₀ hNpos]))
            (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)⟩)
      measurableSet_Ioi fun u (hu : 0 < u) ↦ mul_le_mul_of_nonneg_left (by
        simpa only [setIntegral_const, smul_eq_mul, mul_comm (μ.real E)] using setIntegral_mono_on
          (hint_exp u hu) (integrableOn_const (hs := measure_ne_top _ _)) hE fun ω (hω : R ω ∈ S) ↦
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hSy (R ω) hω) (neg_nonpos.mpr hu.le)))
        (mul_nonneg hu.le (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν hu 2).le)
  have hcov := integral_comp_mul_left_Ioi'
    (g := fun u : ℝ ↦ u * ψ'' u * Real.exp (-u * (c₀ * (N : ℝ)))) 0 (inv_pos.mpr hNpos)
  rw [mul_zero, smul_eq_mul] at hcov
  have hrhs : ∫ u in Ioi (0 : ℝ), u * ψ'' u * (μ.real E * Real.exp (-u * (c₀ * (N : ℝ)))) =
      (μ.real E * (N : ℝ)⁻¹ ^ 2) *
        ∫ t in Ioi (0 : ℝ), ψ'' (t / (N : ℝ)) * (t * Real.exp (-c₀ * t)) := by
    rw [show (fun u ↦ u * ψ'' u * (μ.real E * Real.exp (-u * (c₀ * (N : ℝ))))) =
        fun u ↦ μ.real E * (u * ψ'' u * Real.exp (-u * (c₀ * (N : ℝ)))) from
      funext fun _ ↦ by ring, integral_const_mul, ← hcov, sq, mul_assoc, mul_assoc]
    congr 2; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [show -((N : ℝ)⁻¹ * t) * (c₀ * (N : ℝ)) = -c₀ * t by field_simp [hNpos.ne'],
      inv_mul_eq_div]; ring
  refine (mul_le_mul_of_nonneg_left (hset ▸ hmono_u) (sq_nonneg (N : ℝ))).trans_eq ?_
  rw [hrhs, ← mul_assoc]; congr 1; dsimp only [E, R]; field_simp [hNpos.ne']

/-- **Theorem 1(ii) (unconditional $m_2$ asymptotic for $c_N$)**: for `HasRegularTail μ X 2 ℓ`,
$c_N \sim m_2(N) / (\mu^2 N)$ as $N \to \infty$. -/
theorem IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_two
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 2 ℓ) :
    (fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
      (fun N : ℕ ↦ (∫ t in (0 : ℝ)..(N : ℝ), 2 * t * (lawX μ X).real (Ioi t)) /
        (meanX μ X ^ 2 * (N : ℝ))) := by
  let ν := lawX μ X; have hprob_ν := hX.isProbabilityMeasure_lawX; have hneg := hX.lawX_Iio_zero
  have hpos_ν : ν (Ioi 0) ≠ 0 := by rw [hX.lawX_Ioi_zero]; exact one_ne_zero
  let m₂ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, 2 * t * ν.real (Ioi t)
  let ψ'' : ℝ → ℝ := fun u ↦ ∫ x, x ^ 2 * Real.exp (-u * x) ∂ν
  have ⟨hint1, hμ_pos⟩ := integrable_of_hasRegularTail_gt_one hX ht one_lt_two
  let μ_X : ℝ := meanX μ X
  have hcore := isEquivalent_integral_sq_mul_exp_of_tail_rpow_neg_two hneg ht.measurable
    ht.slowlyVarying (ht.lawX_tail_equiv hX)
  have hm₂_sv : IsSlowlyVarying m₂ := hcore.1
  have hψ''_eq : ψ'' ~[𝓝[>] (0 : ℝ)] (fun u ↦ m₂ u⁻¹) := hcore.2.2.2
  have hm_pos_ev : ∀ᶠ N : ℕ in atTop, 0 < m₂ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually hm₂_sv.1
  have hlim_ratio : Tendsto (fun N : ℕ ↦ (N : ℝ) * modelCoalescenceProb μ X N / m₂ (N : ℝ))
      atTop (𝓝 (1 / μ_X ^ 2)) := by
    have hlow : ∀ b < 1 / μ_X ^ 2, ∀ᶠ N : ℕ in atTop,
        b < (N : ℝ) * modelCoalescenceProb μ X N / m₂ (N : ℝ) := by
      intro b hb; rcases le_or_gt b 0 with hb0 | hb0
      · exact ((eventually_ge_atTop (1 : ℕ)).and hm_pos_ev).mono fun N ⟨hN, hm⟩ ↦ hb0.trans_lt
          (div_pos (mul_pos (Nat.cast_pos.mpr hN) (modelCoalescenceProb_pos hX hN)) hm)
      let F : ℕ → ℝ → ℝ := fun N t ↦
        t * (ψ'' (t / (N : ℝ)) / m₂ (N : ℝ)) * (laplaceX μ X (t / (N : ℝ))) ^ (N - 1)
      have h_meas_F : ∀ N : ℕ, Measurable (fun t : ℝ ↦ ENNReal.ofReal (F N t)) := fun N ↦
        ((measurable_id.mul (((measurable_laplace_moment ν 2).comp
          (measurable_id.div_const _)).div_const _)).mul (((measurable_laplaceX hX).comp
          (measurable_id.div_const _)).pow_const _)).ennreal_ofReal
      have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-μ_X * t)) ≤
          liminf (fun N ↦ ENNReal.ofReal (F N t)) atTop := fun t (ht0 : 0 < t) ↦ by
        have hψ_ratio : Tendsto (fun N : ℕ ↦ ψ'' (t / (N : ℝ)) / m₂ (N : ℝ)) atTop (𝓝 1) := by
          have h1 := (isEquivalent_iff_tendsto_one
            (tendsto_inv_nhdsGT_zero.eventually hm₂_sv.eventually_ne_zero)).mp hψ''_eq
          have htn : Tendsto (fun N : ℕ ↦ t / (N : ℝ)) atTop (𝓝[>] (0 : ℝ)) :=
            tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
              (eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ div_pos ht0 (Nat.cast_pos.mpr hN)⟩
          have hm_ne := ((tendsto_id.const_mul_atTop (inv_pos.mpr ht0)).comp
            tendsto_natCast_atTop_atTop).eventually hm₂_sv.eventually_ne_zero
          have hprod := (h1.comp htn).mul
            ((hm₂_sv.tendsto_div (inv_pos.mpr ht0)).comp tendsto_natCast_atTop_atTop)
          rw [one_mul] at hprod
          refine hprod.congr' (((eventually_ge_atTop (1 : ℕ)).and hm_ne).mono fun N ⟨hN, hne⟩ ↦ by
            have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            dsimp only [Function.comp_apply, Pi.div_apply, id_eq] at hne ⊢
            rw [show (t / (N : ℝ))⁻¹ = t⁻¹ * (N : ℝ) by field_simp [ht0.ne', hN0],
              div_mul_div_cancel₀ hne])
        have h1 := ((tendsto_const_nhds (x := t)).mul hψ_ratio).mul
          (tendsto_laplaceX_div_pow_sub_one hX hint1 ht0.le)
        rw [mul_one, show -(t * meanX μ X) = -μ_X * t by dsimp only [μ_X]; ring] at h1
        exact (ENNReal.tendsto_ofReal h1).liminf_eq.ge
      have h_lhs_le : ENNReal.ofReal (1 / μ_X ^ 2) ≤
          ∫⁻ t in Ioi (0 : ℝ), liminf (fun N ↦ ENNReal.ofReal (F N t)) atTop := by
        rw [← integral_id_mul_exp_neg_Ioi hμ_pos, ofReal_integral_eq_lintegral_ofReal
          ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi two_pos hμ_pos).congr_fun (fun t _ ↦ by
            dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul])
            measurableSet_Ioi)
          ((ae_restrict_mem measurableSet_Ioi).mono
            fun _ ht0 ↦ mul_nonneg ht0.le (Real.exp_pos _).le)]
        exact setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hpt)
      have h_rhs_eq : ∀ᶠ N : ℕ in atTop, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (F N t) =
          ENNReal.ofReal ((N : ℝ) * modelCoalescenceProb μ X N / m₂ (N : ℝ)) := by
        filter_upwards [eventually_ge_atTop (1 : ℕ), hm_pos_ev] with N hN hmpos
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hcN_lap : modelCoalescenceProb μ X N =
            (N : ℝ) * ∫ u in Ioi (0 : ℝ), u * ψ'' u * (laplaceX μ X u) ^ (N - 1) := by
          have h1 := hX.modelPhi_eq_integral_laplace (j := 1) le_rfl hN (k := ![2])
            (fun _ ↦ by norm_num)
          simp only [← modelCoalescenceProb_eq_modelPhi, Nat.descFactorial_one, Fin.sum_univ_one,
            Matrix.cons_val_zero, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
            Real.Gamma_two, div_one, Fin.prod_univ_one] at h1
          rw [h1]; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          rw [integral_comp_X_zero hX (g := fun x : ℝ ↦ x ^ 2 * Real.exp (-u * x)) (by fun_prop)]
          ring
        have hint_orig : IntegrableOn (fun u : ℝ ↦ u * ψ'' u * (laplaceX μ X u) ^ (N - 1))
            (Ioi 0) volume :=
          (integrableOn_Ioi_laplace_moment hX (k := 2) (by norm_num) N).congr_fun
            (fun u _ ↦ by dsimp only [ψ'', ν]; rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num,
              Real.rpow_one]; ring) measurableSet_Ioi
        have hint_F : IntegrableOn (F N) (Ioi 0) volume := IntegrableOn.congr_fun
          (((integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ u * ψ'' u *
            (laplaceX μ X u) ^ (N - 1)) 0 (inv_pos.mpr hNpos)).mpr
            (by simpa only [mul_zero] using hint_orig)).const_mul
            ((N : ℝ) ^ 2 / m₂ (N : ℝ) * (N : ℝ)⁻¹))
          (fun t _ ↦ by dsimp only [F]; rw [inv_mul_eq_div]; field_simp [hNpos.ne'])
          measurableSet_Ioi
        have hF_eq : ∫ t in Ioi (0 : ℝ), F N t =
            (N : ℝ) * modelCoalescenceProb μ X N / m₂ (N : ℝ) := by
          have hcov := integral_comp_mul_left_Ioi'
            (g := fun u : ℝ ↦ u * ψ'' u * (laplaceX μ X u) ^ (N - 1)) 0 (inv_pos.mpr hNpos)
          rw [mul_zero, smul_eq_mul] at hcov
          rw [hcN_lap, show (N : ℝ) * ((N : ℝ) * ∫ u in Ioi (0 : ℝ),
              u * ψ'' u * (laplaceX μ X u) ^ (N - 1)) / m₂ (N : ℝ) = ((N : ℝ) ^ 2 / m₂ (N : ℝ)) *
              ∫ u in Ioi (0 : ℝ), u * ψ'' u * (laplaceX μ X u) ^ (N - 1) by ring,
            ← hcov, ← mul_assoc, ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            dsimp only [F]; rw [inv_mul_eq_div]; field_simp [hNpos.ne']
        rw [← hF_eq, ofReal_integral_eq_lintegral_ofReal hint_F
          ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht0 : 0 < t) ↦ mul_nonneg (mul_nonneg
            ht0.le (div_nonneg (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν
              (div_pos ht0 hNpos) 2).le hmpos.le))
            (pow_nonneg (hX.laplaceX_pos (div_pos ht0 hNpos).le).le _))]
      have hlim_ge : ENNReal.ofReal (1 / μ_X ^ 2) ≤ liminf (fun N : ℕ ↦
          ENNReal.ofReal ((N : ℝ) * modelCoalescenceProb μ X N / m₂ (N : ℝ))) atTop :=
        (h_lhs_le.trans (lintegral_liminf_le h_meas_F)).trans_eq (liminf_congr h_rhs_eq)
      exact (eventually_lt_of_lt_liminf
        (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hb) hlim_ge)).mono
        fun N hN ↦ (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb0.le).mp hN
    have hhigh : ∀ c > 1 / μ_X ^ 2, ∀ᶠ N : ℕ in atTop,
        (N : ℝ) * modelCoalescenceProb μ X N / m₂ (N : ℝ) < c := by
      intro c hc
      have hcont : ContinuousAt (fun l : ℝ ↦ 1 / l ^ 2) μ_X :=
        continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos hμ_pos).ne'
      obtain ⟨lam, hlam_c, hlam_lt⟩ := ((hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds hc) |>.and (Ioo_mem_nhdsLT hμ_pos)).exists
      let a : ℝ := lam / 2; have ha_pos : 0 < a := half_pos hlam_lt.1
      have ha_lt_lam : a < lam := half_lt_self hlam_lt.1
      have ha_mean : ENNReal.ofReal a < ennrealMean μ X := by
        rw [hX.ennrealMean_eq_ofReal_meanX hint1]
        exact (ENNReal.ofReal_lt_ofReal_iff hμ_pos).mpr (ha_lt_lam.trans hlam_lt.2)
      obtain ⟨N₀, q, hq0, hq1, hdec⟩ := hX.exists_prob_sum_Ico_one_le_pow ha_pos ha_mean
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hm_pos_ev
      have hm_mono : MonotoneOn m₂ (Ici 0) := fun x hx y _ hxy ↦ by
        dsimp only [m₂]
        exact (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy fun t ht_i ↦
          mul_nonneg (mul_nonneg zero_le_two (hx.trans ht_i.1)) measureReal_nonneg)).trans_eq
          (intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_two_mul_tail ν 0 x) (intervalIntegrable_two_mul_tail ν x y))
      have hterm1_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * q ^ N / m₂ (N : ℝ)) atTop (𝓝 0) :=
        squeeze_zero' ((eventually_ge_atTop N₁).mono fun N hN ↦
            div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hq0.le _)) (hN₁ N hN).le)
          ((eventually_ge_atTop N₁).mono fun N hN ↦ div_le_div_of_nonneg_left
            (mul_nonneg (sq_nonneg _) (pow_nonneg hq0.le _)) (hN₁ N₁ le_rfl)
            (hm_mono (Nat.cast_nonneg N₁) (Nat.cast_nonneg N) (Nat.cast_le.mpr hN)))
          (by simpa only [zero_div] using
            (tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0.le hq1).div_const (m₂ (N₁ : ℝ)))
      have hterm2_lim : Tendsto (fun N : ℕ ↦ μ.real {ω | ∑ i ∈ Finset.Ico 1 N, X i ω ≤ lam * N} *
          ((∫ t in Ioi (0 : ℝ), ψ'' (t / N) * (t * Real.exp (-a * t))) / m₂ N)) atTop (𝓝 0) := by
        simpa only [zero_mul] using (tendsto_prob_sum_Ico_one_le_zero hX hint1 hlam_lt.2).mul
          (tendsto_integral_psi2_mul_exp_div_m2 hX ht ha_pos)
      have hsum_lim := (hterm1_lim.add hterm2_lim).add
        (tendsto_integral_psi2_mul_exp_div_m2 hX ht hlam_lt.1); rw [zero_add, zero_add] at hsum_lim
      filter_upwards [eventually_ge_atTop (max 1 (max (N₀ + 1) N₁)),
        hsum_lim.eventually (Iio_mem_nhds hlam_c)] with N hN hlt
      have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN
      have hN0_lt : N₀ < N := by
        have := (le_max_left (N₀ + 1) N₁).trans ((le_max_right 1 _).trans hN); omega
      have hmpos : 0 < m₂ (N : ℝ) :=
        hN₁ N ((le_max_right (N₀ + 1) N₁).trans ((le_max_right 1 _).trans hN))
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      let R : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.Ico 1 N, X i ω
      have hR_m : Measurable R := Finset.measurable_sum _ fun i _ ↦ hX.measurable i
      have hint_W2 := integrable_simplicialWeight_pow hX hN1 2
      let A₁ : Set Ω := {ω | R ω ∈ Iic (a * (N : ℝ))}
      let A₂ : Set Ω := {ω | R ω ∈ Ioc (a * (N : ℝ)) (lam * (N : ℝ))}
      let A₃ : Set Ω := {ω | R ω ∈ Ioi (lam * (N : ℝ))}
      let S₁ : ℝ := ∫ ω in A₁, (simplicialWeight X N ⟨0, hN1⟩ ω) ^ 2 ∂μ
      let S₂ : ℝ := ∫ ω in A₂, (simplicialWeight X N ⟨0, hN1⟩ ω) ^ 2 ∂μ
      let S₃ : ℝ := ∫ ω in A₃, (simplicialWeight X N ⟨0, hN1⟩ ω) ^ 2 ∂μ
      have hA₁ : MeasurableSet A₁ := hR_m measurableSet_Iic
      have hA₃ : MeasurableSet A₃ := hR_m measurableSet_Ioi
      have hdisj : Disjoint A₂ A₃ := Set.disjoint_left.mpr fun _ h2 h3 ↦ not_lt_of_ge h2.2 h3
      have hsplit_W2 : ∫ ω, (simplicialWeight X N ⟨0, hN1⟩ ω) ^ 2 ∂μ = S₁ + S₂ + S₃ := by
        have hcomp : A₁ᶜ = A₂ ∪ A₃ := by
          ext ω; constructor
          · exact fun hω ↦ (le_or_gt (R ω) (lam * (N : ℝ))).elim
              (fun hle ↦ Or.inl ⟨not_le.mp hω, hle⟩) Or.inr
          · exact fun h ↦ h.elim (fun h2 ↦ not_le.mpr h2.1)
              (fun h3 ↦ not_le.mpr ((mul_lt_mul_of_pos_right ha_lt_lam hNpos).trans h3))
        dsimp only [S₁, S₂, S₃]; rw [← integral_add_compl hA₁ hint_W2, hcomp,
          setIntegral_union hdisj hA₃ hint_W2.integrableOn hint_W2.integrableOn, add_assoc]
      have hpart1 : (N : ℝ) ^ 2 / m₂ (N : ℝ) * S₁ ≤ (N : ℝ) ^ 2 * q ^ N / m₂ (N : ℝ) :=
        (mul_le_mul_of_nonneg_left ((setIntegral_simplicialWeight_pow_le hX hN1 2 A₁).trans
          (hdec N hN0_lt)) (div_nonneg (sq_nonneg _) hmpos.le)).trans_eq (by ring)
      have hI_nn : ∀ {c₀ : ℝ}, 0 ≤ ∫ t in Ioi (0 : ℝ), ψ'' (t / N) * (t * Real.exp (-c₀ * t)) :=
        fun {c₀} ↦ setIntegral_nonneg measurableSet_Ioi fun t (ht0 : 0 < t) ↦ mul_nonneg
          (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν (div_pos ht0 hNpos) 2).le
          (mul_nonneg ht0.le (Real.exp_pos _).le)
      have hpart2 : (N : ℝ) ^ 2 / m₂ (N : ℝ) * S₂ ≤ μ.real {ω | R ω ≤ lam * (N : ℝ)} *
          ((∫ t in Ioi (0 : ℝ), ψ'' (t / (N : ℝ)) * (t * Real.exp (-a * t))) / m₂ (N : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left ((bound_set_simplicialWeight_sq hX hN1
          (S := Ioc (a * N) (lam * N)) measurableSet_Ioc ha_pos fun _ h ↦ h.1.le).trans
          (mul_le_mul_of_nonneg_right (measureReal_mono
            (show A₂ ⊆ {ω | R ω ≤ lam * (N : ℝ)} from fun _ hω ↦ hω.2)) hI_nn))
          (inv_nonneg.mpr hmpos.le)
        dsimp only [S₂, A₂, R, ψ'', ν] at hmul ⊢; simp_rw [inv_mul_eq_div] at hmul
        rwa [div_mul_eq_mul_div, mul_div_assoc']
      have hpart3 : (N : ℝ) ^ 2 / m₂ (N : ℝ) * S₃ ≤
          (∫ t in Ioi (0 : ℝ), ψ'' (t / (N : ℝ)) * (t * Real.exp (-lam * t))) / m₂ (N : ℝ) := by
        have h1 := ((bound_set_simplicialWeight_sq hX hN1 (S := Ioi (lam * (N : ℝ)))
          measurableSet_Ioi hlam_lt.1 fun _ (h : lam * (N : ℝ) < _) ↦ h.le).trans
          (mul_le_mul_of_nonneg_right ((measureReal_mono (subset_univ _)).trans probReal_univ.le)
            hI_nn)).trans_eq (one_mul _)
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h1 hmpos.le
      rw [modelCoalescenceProb_eq_mul_integral_sq μ X hN1, hsplit_W2,
        show (N : ℝ) * ((N : ℝ) * (S₁ + S₂ + S₃)) / m₂ (N : ℝ) = (N : ℝ) ^ 2 / m₂ (N : ℝ) * S₁ +
          (N : ℝ) ^ 2 / m₂ (N : ℝ) * S₂ + (N : ℝ) ^ 2 / m₂ (N : ℝ) * S₃ by ring]; linarith
    exact tendsto_order.mpr ⟨hlow, hhigh⟩
  refine isEquivalent_of_tendsto_one ?_
  have hmul := hlim_ratio.mul_const (μ_X ^ 2)
  rw [one_div_mul_cancel (sq_pos_of_pos hμ_pos).ne'] at hmul
  refine hmul.congr' ((eventually_ge_atTop (1 : ℕ)).and hm_pos_ev |>.mono fun N ⟨hN, hmpos⟩ ↦ ?_)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Pi.div_apply, m₂, μ_X, ν] at hmpos ⊢
  field_simp [hN0, hμ_pos.ne', hmpos.ne']

/-- **Theorem 1(ii) (exact $\ell^*(N)$ asymptotic under divergence)**: under
`HasRegularTail μ X 2 ℓ`, `LocallyIntegrableOn ℓ (Ici 1) volume`, and
$\ell^*(x) \to \infty$ (equivalently $\mathbb{E}[X_0^2] = \infty$),
$c_N \sim 2 \ell^*(N) / (\mu^2 N)$ as $N \to \infty$. -/
theorem IsIIDPosSeq.isEquivalent_modelCoalescenceProb_of_hasRegularTail_two_divergent
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 2 ℓ) (hloc : LocallyIntegrableOn ℓ (Ici 1) volume)
    (hdiv : Tendsto (logIntegralStar ℓ) atTop atTop) :
    (fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
      (fun N : ℕ ↦ 2 * logIntegralStar ℓ (N : ℝ) / (meanX μ X ^ 2 * (N : ℝ))) := by
  let ν := lawX μ X; have hprob_ν := hX.isProbabilityMeasure_lawX
  have hm₂_star := (isEquivalent_integral_two_mul_tail_of_divergent ht.slowlyVarying
    (locallyIntegrableOn_div_id hloc) (hdiv.congr fun x ↦ logIntegralStar_apply ℓ x)
    (ht.lawX_tail_equiv hX)).comp_tendsto tendsto_natCast_atTop_atTop
  exact (hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_two ht).trans
    ((hm₂_star.div (IsEquivalent.refl (l := atTop)
      (u := fun N : ℕ ↦ meanX μ X ^ 2 * (N : ℝ)))).congr_right (Eventually.of_forall fun _ ↦ by
        simp only [Function.comp_def, Pi.div_apply, logIntegralStar_apply]))

/-- **Theorem 1(ii) (unconditional Kingman triple-merger ratio)**: for every
`HasRegularTail μ X 2 ℓ`, $\Phi_1^{(N)}(3) / c_N \to 0$ as $N \to \infty$. -/
theorem IsIIDPosSeq.tendsto_modelPhi_three_div_coalescenceProb_of_hasRegularTail_two
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 2 ℓ) :
    Tendsto (fun N : ℕ ↦ modelPhi μ X N 1 ![3] / modelCoalescenceProb μ X N) atTop (𝓝 0) := by
  let ν := lawX μ X; have hprob_ν := hX.isProbabilityMeasure_lawX; have hneg := hX.lawX_Iio_zero
  have hpos_ν : ν (Ioi 0) ≠ 0 := by rw [hX.lawX_Ioi_zero]; exact one_ne_zero
  let m₂ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, 2 * t * ν.real (Ioi t)
  let ψ'' : ℝ → ℝ := fun u ↦ ∫ x, x ^ 2 * Real.exp (-u * x) ∂ν
  let g₃ : ℝ → ℝ := fun u ↦ ∫ x, x ^ 3 * Real.exp (-u * x) ∂ν
  have hcore := isEquivalent_integral_sq_mul_exp_of_tail_rpow_neg_two hneg ht.measurable
    ht.slowlyVarying (ht.lawX_tail_equiv hX)
  have hψ''_eq : ψ'' ~[𝓝[>] (0 : ℝ)] (fun u ↦ m₂ u⁻¹) := hcore.2.2.2
  have hL₀ : IsSlowlyVaryingAtZero (fun u ↦ m₂ u⁻¹) :=
    isSlowlyVarying_iff_isSlowlyVaryingAtZero_inv.mp hcore.1
  have hm_ratio : Tendsto (fun u : ℝ ↦ u * g₃ u / ψ'' u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmdt := tendsto_monotoneDensityZero_Ioi (ℓ := fun u ↦ m₂ u⁻¹) (g := g₃) (G := ψ'')
      zero_lt_one le_rfl hL₀
      (Or.inr ((antitoneOn_integral_pow_mul_exp_neg_mul hneg 3).mono Ioo_subset_Ioi_self))
      (fun u hu ↦ by
        by_contra hnot
        exact (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν hu 2).ne'
          ((integral_pow_mul_exp_neg_mul_eq_integral_Ioi hneg hu (k := 2)
            (Or.inl (by norm_num))).trans (integral_undef hnot)))
      (fun u hu ↦ integral_pow_mul_exp_neg_mul_eq_integral_Ioi hneg hu (k := 2)
        (Or.inl (by norm_num)))
      (hψ''_eq.trans (EventuallyEq.isEquivalent (eventually_mem_nhdsWithin.mono fun _ _ ↦ by simp)))
    have hprod := hmdt.mul ((isEquivalent_iff_tendsto_one (eventually_mem_nhdsWithin.mono fun u hu ↦
      (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν hu 2).ne')).mp hψ''_eq.symm)
    rw [zero_mul] at hprod
    refine hprod.congr'
      ((eventually_mem_nhdsWithin.and hL₀.eventually_ne_zero).mono fun u ⟨_, hLu⟩ ↦ ?_)
    dsimp only [Pi.div_apply, Pi.mul_apply, ψ'', ν]; rw [zero_add, Real.rpow_one]; field_simp [hLu]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hm_ratio ε hε
  have h_point : ∀ u ∈ Ioo (0 : ℝ) δ, u * g₃ u ≤ ε * ψ'' u := fun u hu ↦ by
    have hdist := hδ_bound hu.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg hu.1.le
      (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν hu.1 3).le)
      (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν hu.1 2).le)] at hdist
    exact ((div_lt_iff₀ (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν hu.1 2)).mp hdist).le
  let A : ℕ → ℕ → ℝ := fun k N ↦ (Real.Gamma k)⁻¹ *
    ∫ u in Ioo (0 : ℝ) δ, u ^ ((k : ℝ) - 1) * (laplaceX μ X u) ^ (N - 1) *
      (∫ x, x ^ k * Real.exp (-u * x) ∂ν)
  have hphi_k : ∀ k : ℕ, 1 ≤ k →
      (fun N : ℕ ↦ modelPhi μ X N 1 ![k]) ~[atTop] (fun N : ℕ ↦ (N : ℝ) * A k N) := fun k hk ↦ by
    refine (hX.isEquivalent_modelPhi_Ioo (j := 1) le_rfl (k := ![k])
      (fun i ↦ by fin_cases i; exact hk) hδ).congr_right (Eventually.of_forall fun N ↦ ?_)
    simp only [Nat.descFactorial_one, Fin.sum_univ_one, Matrix.cons_val_zero, Fin.prod_univ_one]
    dsimp only [A]; rw [div_eq_mul_inv, mul_assoc]; congr 2
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [integral_comp_X_zero hX (g := fun x : ℝ ↦ x ^ k * Real.exp (-u * x)) (by fun_prop)]
  have hint_k : ∀ (k : ℕ), 1 ≤ k → ∀ N : ℕ, IntegrableOn (fun u : ℝ ↦ u ^ ((k : ℝ) - 1) *
      (laplaceX μ X u) ^ (N - 1) * (∫ x, x ^ k * Real.exp (-u * x) ∂ν)) (Ioo 0 δ) volume :=
    fun k hk N ↦ (integrableOn_Ioi_laplace_moment hX hk N).mono_set Ioo_subset_Ioi_self
  have hA_pos : ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, 0 < A k N := fun k hk N ↦
    mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hk)))
      ((setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioo).mono
        fun u (hu : u ∈ Ioo 0 δ) ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _)
          (pow_nonneg (hX.laplaceX_pos hu.1.le).le _))
          (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν hu.1 k).le) (hint_k k hk N)).mpr (by
        rw [inter_eq_right.mpr fun u (hu : u ∈ Ioo 0 δ) ↦ mul_ne_zero (mul_ne_zero
          (Real.rpow_pos_of_pos hu.1 _).ne' (pow_pos (hX.laplaceX_pos hu.1.le) _).ne')
          (integral_pow_mul_exp_neg_mul_pos hneg hpos_ν hu.1 k).ne',
          Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr hδ))
  have hA3_le : ∀ N : ℕ, A 3 N ≤ (ε / 2) * A 2 N := fun N ↦ by
    have hmono := setIntegral_mono_on (hint_k 3 (by norm_num) N)
      ((hint_k 2 (by norm_num) N).const_mul ε) measurableSet_Ioo fun u (hu : u ∈ Ioo 0 δ) ↦ by
        rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num, Real.rpow_two,
          show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, Real.rpow_one, sq]
        have hm := mul_le_mul_of_nonneg_left (h_point u hu)
          (mul_nonneg hu.1.le (pow_nonneg (hX.laplaceX_pos hu.1.le).le (N - 1)))
        rwa [show (u * (laplaceX μ X u) ^ (N - 1)) * (u * g₃ u) =
            u * u * (laplaceX μ X u) ^ (N - 1) * g₃ u by ring,
          show (u * (laplaceX μ X u) ^ (N - 1)) * (ε * ψ'' u) =
            ε * (u * (laplaceX μ X u) ^ (N - 1) * ψ'' u) by ring] at hm
    rw [integral_const_mul] at hmono
    have hΓ3 : Real.Gamma (3 : ℕ) = 2 := by
      rw [Nat.cast_ofNat, show (3 : ℝ) = 2 + 1 by norm_num,
        Real.Gamma_add_one two_ne_zero, Real.Gamma_two]; norm_num
    dsimp only [A]
    rw [hΓ3, show Real.Gamma (2 : ℕ) = 1 by norm_num [Real.Gamma_two], inv_one, one_mul]
    exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (by ring)
  have hrat_lim : Tendsto (fun N : ℕ ↦
      (modelPhi μ X N 1 ![3] / modelCoalescenceProb μ X N) / (A 3 N / A 2 N)) atTop (𝓝 1) :=
    ((isEquivalent_iff_tendsto_one ((eventually_ge_atTop (1 : ℕ)).mono fun N _ ↦
      div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hA_pos 3 (by norm_num) N).ne')
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hA_pos 2 (by norm_num) N).ne'))).mp
      ((hphi_k 3 (by norm_num)).div ((hphi_k 2 (by norm_num)).congr_left
        (Eventually.of_forall fun N ↦ (modelCoalescenceProb_eq_modelPhi μ X N).symm)))).congr'
      ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ by
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [Pi.div_apply]
        field_simp [hN0, (hA_pos 3 (by norm_num) N).ne', (hA_pos 2 (by norm_num) N).ne'])
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((hrat_lim.eventually
    (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))).and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨hrat_lt, hN1⟩ := hN₀ N hN
  have hnn : 0 ≤ modelPhi μ X N 1 ![3] / modelCoalescenceProb μ X N :=
    div_nonneg ((isCoalescentProbFamily_modelPhi hX hN1).nonneg 1 ![3]
      (fun i ↦ by fin_cases i; norm_num)) (modelCoalescenceProb_pos hX hN1).le
  have hbound : modelPhi μ X N 1 ![3] / modelCoalescenceProb μ X N < (3 / 2) * (ε / 2) :=
    ((div_lt_iff₀ (div_pos (hA_pos 3 (by norm_num) N) (hA_pos 2 (by norm_num) N))).mp
      hrat_lt).trans_le (mul_le_mul_of_nonneg_left ((div_le_iff₀
        (hA_pos 2 (by norm_num) N)).mpr (hA3_le N)) (by norm_num))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

/-- **Theorem 1(ii) ($c_N \to 0$)**: for every `HasRegularTail μ X 2 ℓ`, $c_N \to 0$ as
$N \to \infty$. -/
theorem IsIIDPosSeq.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_two
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 2 ℓ) :
    Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) := by
  let ν := lawX μ X; have hprob_ν := hX.isProbabilityMeasure_lawX
  let m₂ : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, 2 * t * ν.real (Ioi t)
  have hm₂_sv : IsSlowlyVarying m₂ := (isEquivalent_integral_sq_mul_exp_of_tail_rpow_neg_two
    hX.lawX_Iio_zero ht.measurable ht.slowlyVarying (ht.lawX_tail_equiv hX)).1
  have hm₂_aux : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-1 : ℝ) * m₂ (N : ℝ) / meanX μ X ^ 2)
      atTop (𝓝 0) := by
    simpa only [zero_div, Function.comp_def] using (((hm₂_sv.tendsto_rpow_neg_mul_nhds_zero
      (intervalIntegral.continuous_primitive (fun _ _ ↦ intervalIntegrable_two_mul_tail ν _ _)
        0).measurable zero_lt_one).comp tendsto_natCast_atTop_atTop).div_const
      (meanX μ X ^ 2))
  have hm₂_div : Tendsto (fun N : ℕ ↦ m₂ (N : ℝ) / (meanX μ X ^ 2 * (N : ℝ))) atTop (𝓝 0) :=
    hm₂_aux.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ by
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Function.comp_apply]; rw [Real.rpow_neg_one]; field_simp [hN0])
  have ⟨_, hμ_pos⟩ := integrable_of_hasRegularTail_gt_one hX ht one_lt_two
  have hne : ∀ᶠ N : ℕ in atTop, m₂ (N : ℝ) / (meanX μ X ^ 2 * (N : ℝ)) ≠ 0 :=
    ((eventually_ge_atTop (1 : ℕ)).and (tendsto_natCast_atTop_atTop.eventually hm₂_sv.1)).mono
      fun N ⟨hN, hm⟩ ↦ div_ne_zero hm.ne'
        (mul_ne_zero (sq_pos_of_pos hμ_pos).ne' (Nat.cast_ne_zero.mpr (by omega)))
  have hmul := ((isEquivalent_iff_tendsto_one hne).mp
    (hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_two ht)).mul hm₂_div
  rw [one_mul] at hmul
  exact hmul.congr' (hne.mono fun _ h ↦ div_mul_cancel₀ _ h)

/-- **Theorem 1(ii) (unconditional Kingman domain of attraction)**: for every
`HasRegularTail μ X 2 ℓ`, the model lies in the continuous-time domain of attraction of Kingman's
coalescent along time scales $c_{N + 1}$. -/
theorem IsIIDPosSeq.inContinuousDomainOfAttraction_kingman_of_hasRegularTail_two
    [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ}
    (ht : HasRegularTail μ X 2 ℓ) :
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
      (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw :=
  inContinuousDomainOfAttraction_kingman_of_ratio hX
    (hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_two ht)
    (hX.tendsto_modelPhi_three_div_coalescenceProb_of_hasRegularTail_two ht)

/-- **Theorem 1(ii) (sharp divergent form)**: under `HasRegularTail μ X 2 ℓ`,
`LocallyIntegrableOn ℓ (Ici 1) volume`, and $\ell^*(x) \to \infty$ (equivalently
$\mathbb{E}[X_0^2] = \infty$), the model lies in the domain of attraction of Kingman's coalescent,
$c_N \sim 2\ell^*(N)/(\mu^2 N)$, and $c_N \to 0$. -/
theorem IsIIDPosSeq.theorem1_part_ii_divergent [IsProbabilityMeasure μ] (hX : IsIIDPosSeq μ X)
    {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 2 ℓ) (hloc : LocallyIntegrableOn ℓ (Ici 1) volume)
    (hdiv : Tendsto (logIntegralStar ℓ) atTop atTop) :
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
        (fun N : ℕ ↦ 2 * logIntegralStar ℓ (N : ℝ) / (meanX μ X ^ 2 * (N : ℝ)))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) :=
  ⟨hX.inContinuousDomainOfAttraction_kingman_of_hasRegularTail_two ht,
    hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_two_divergent ht hloc hdiv,
    hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_two ht⟩

/-- **Theorem 1(ii) (unconditional Kingman form)**: for every `HasRegularTail μ X 2 ℓ`,
regardless of whether $\mathbb{E}[X_0^2] < \infty$ or $\mathbb{E}[X_0^2] = \infty$, the model
lies in the domain of attraction of Kingman's coalescent,
$c_N \sim m_2(N) / (\mu^2 N)$, and $c_N \to 0$. -/
theorem IsIIDPosSeq.theorem1_part_ii_unconditional_kingman [IsProbabilityMeasure μ]
    (hX : IsIIDPosSeq μ X) {ℓ : ℝ → ℝ} (ht : HasRegularTail μ X 2 ℓ) :
    InContinuousDomainOfAttraction (fun N ↦ modelPhi μ X (N + 1))
        (fun N ↦ modelCoalescenceProb μ X (N + 1)) kingmanCoalescentLaw ∧
      ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
        (fun N : ℕ ↦ (∫ t in (0 : ℝ)..(N : ℝ), 2 * t * (lawX μ X).real (Ioi t)) /
          (meanX μ X ^ 2 * (N : ℝ)))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) :=
  ⟨hX.inContinuousDomainOfAttraction_kingman_of_hasRegularTail_two ht,
    hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_two ht,
    hX.tendsto_modelCoalescenceProb_zero_of_hasRegularTail_two ht⟩

end Theorem1PartII


end Papers.arxiv_2106_10939
