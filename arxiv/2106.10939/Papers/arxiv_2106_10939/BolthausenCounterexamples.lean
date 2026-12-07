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

public import Papers.arxiv_2106_10939.BolthausenRegime

import PaperLib.Probability.Moments.BinghamDoney
import PaperLib.Probability.Moments.LaplaceMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Boundary Counterexamples for Theorem 1(iv) and Section 4 Remark

This module formalizes the two boundary counterexamples for the $\alpha = 1$ regime and Section 4
Remark of Thierry Huillet and Martin Möhle, *Asymptotic genealogies for a class of generalized
Wright–Fisher models* (`arXiv:2106.10939v2`).

## Main declarations

All declarations below belong to namespace `Papers.arxiv_2106_10939`:

* `exists_counterexample_theorem1_iv_finite_mean`:
  $\mathbb{P}(X > x) = x^{-1}(1 + \log x)^{-2}$ ($x \ge 1$) has $\mathbb{E}[X_0] = 2$,
  $\ell^*(\infty) = 1$, and $c_N / (\ell(a_N)/\ell^*(a_N)) \to 1/2 \ne 1$.
* `exists_counterexample_section4_remark`:
  Pareto$(1, 1/2)$ violates the $\alpha \in (0, 1)$ typo in the Section 4 Remark.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 2 (lines 443–447)
  and Section 4 (lines 1425–1438).

## Formalization notes

See `Papers/arxiv_2106_10939/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-! ### 4. Boundary Counterexamples (Finite-Mean α = 1 and Section 4 Remark at α = 1/2) -/

section Counterexamples

/-- **Counterexample to unrepaired Theorem 1(iv) (`\label{main}`(iv))**: when
$\mathbb{P}(X > x) = x^{-1} (1 + \log x)^{-2}$ for $x \ge 1$ ($1$ for $x < 1$), we have
`HasRegularTail μ X 1 ℓ` with $\ell(x) = (1 + \log x)^{-2}$ ($x \ge 1$), $\mathbb{E}[X_0] = 2$,
$\ell^*(x) \to 1$, and $a_N = \max(1, N)$ satisfies $\ell^*(a_N) \sim a_N / N$, yet
$c_N / (\ell(a_N) / \ell^*(a_N)) \to 1/2 \ne 1$, so neither
$c_N \sim \ell(a_N) / \ell^*(a_N)$ nor $c_N \sim N \ell(a_N) / a_N$ holds. -/
theorem exists_counterexample_theorem1_iv_finite_mean :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → ℝ) (ℓ : ℝ → ℝ) (a : ℕ → ℝ),
      IsIIDPosSeq μ X ∧ HasRegularTail μ X 1 ℓ ∧ LocallyIntegrableOn ℓ (Ici 1) volume ∧
      Integrable (X 0) μ ∧ meanX μ X = 2 ∧ Tendsto (logIntegralStar ℓ) atTop (𝓝 1) ∧
      (∀ N : ℕ, 0 < a N) ∧ Tendsto a atTop atTop ∧
      ((fun N : ℕ ↦ logIntegralStar ℓ (a N)) ~[atTop] (fun N ↦ a N / (N : ℝ))) ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N /
        (ℓ (a N) / logIntegralStar ℓ (a N))) atTop (𝓝 (1 / 2)) ∧
      ¬ ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
          (fun N ↦ ℓ (a N) / logIntegralStar ℓ (a N))) ∧
      ¬ ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
          (fun N ↦ (N : ℝ) * ℓ (a N) / a N)) := by
  let ℓ : ℝ → ℝ := fun x ↦ if 1 ≤ x then (1 + Real.log x) ^ (-2 : ℝ) else 1
  let G : ℝ → ℝ := fun x ↦ x ^ (-1 : ℝ) * (1 + Real.log x) ^ (-2 : ℝ)
  let g : ℝ → ℝ := fun x ↦
    x ^ (-2 : ℝ) * (1 + Real.log x) ^ (-2 : ℝ) + 2 * x ^ (-2 : ℝ) * (1 + Real.log x) ^ (-3 : ℝ)
  let f : ℝ → ℝ := fun x ↦ if 1 ≤ x then g x else 0
  have hlog : ∀ {x : ℝ}, 1 ≤ x → 1 ≤ 1 + Real.log x := fun hx ↦ by
    linarith [Real.log_one ▸ Real.log_le_log zero_lt_one hx]
  have hℓ_pos : ∀ x : ℝ, 0 < ℓ x := fun x ↦ by
    dsimp [ℓ]; split_ifs with h
    exacts [Real.rpow_pos_of_pos (zero_lt_one.trans_le (hlog h)) _, zero_lt_one]
  have hℓ_meas : Measurable ℓ := Measurable.ite measurableSet_Ici
    ((measurable_const.add Real.measurable_log).pow_const _) measurable_const
  have hℓ_cont : ContinuousOn ℓ (Ici 1) :=
    ((continuousOn_const.add (continuousOn_id.log fun x (hx : 1 ≤ x) ↦
      (zero_lt_one.trans_le hx).ne')).rpow_const (p := (-2 : ℝ)) fun x (hx : 1 ≤ x) ↦
      Or.inl (zero_lt_one.trans_le (hlog hx)).ne').congr fun x (hx : 1 ≤ x) ↦ by
        dsimp [ℓ]; simp only [hx, ↓reduceIte]
  have hℓ_loc : LocallyIntegrableOn ℓ (Ici 1) volume :=
    hℓ_cont.locallyIntegrableOn measurableSet_Ici
  have hℓ_sv : IsSlowlyVarying ℓ := ⟨Eventually.of_forall hℓ_pos, fun c hc ↦ by
    have htop := tendsto_const_nhds (x := (1 : ℝ)) |>.add_atTop Real.tendsto_log_atTop
    have hdiv0 : Tendsto (fun x : ℝ ↦ 1 + Real.log c / (1 + Real.log x)) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop htop)
    have hbase : Tendsto (fun x : ℝ ↦ (1 + Real.log (c * x)) / (1 + Real.log x)) atTop (𝓝 1) :=
      hdiv0.congr'
        (((eventually_gt_atTop (0 : ℝ)).and (htop.eventually (eventually_ne_atTop 0))).mono
          fun x ⟨hx0, hlx⟩ ↦ by
            dsimp only
            rw [Real.log_mul hc.ne' hx0.ne',
              show 1 + (Real.log c + Real.log x) = (1 + Real.log x) + Real.log c by ring,
              add_div, div_self hlx])
    have hp : Tendsto (fun x : ℝ ↦ ((1 + Real.log (c * x)) / (1 + Real.log x)) ^ (-2 : ℝ))
        atTop (𝓝 1) := by
      simpa only [Real.one_rpow] using hbase.rpow_const (p := (-2 : ℝ)) (Or.inl one_ne_zero)
    refine hp.congr' ((eventually_ge_atTop (max 1 c⁻¹)).mono fun x hx ↦ ?_)
    have hx1 := (le_max_left 1 c⁻¹).trans hx
    have hcx1 : 1 ≤ c * x := by
      have := (le_max_right 1 c⁻¹).trans hx; rw [← one_div, div_le_iff₀ hc] at this; linarith
    dsimp [ℓ]; simp only [hcx1, hx1, ↓reduceIte]
    exact Real.div_rpow (zero_lt_one.trans_le (hlog hcx1)).le
      (zero_lt_one.trans_le (hlog hx1)).le (-2)⟩
  have hf_meas : Measurable f := Measurable.ite measurableSet_Ici (((measurable_id.pow_const
    (-2 : ℝ)).mul ((measurable_const.add Real.measurable_log).pow_const (-2 : ℝ))).add
    (((measurable_const.mul (measurable_id.pow_const (-2 : ℝ))).mul ((measurable_const.add
    Real.measurable_log).pow_const (-3 : ℝ))))) measurable_const
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    dsimp [f, g]; split_ifs with hx
    · have := zero_lt_one.trans_le hx; have := zero_lt_one.trans_le (hlog hx); positivity
    · rfl
  have hG_lim : Tendsto G atTop (𝓝 0) :=
    squeeze_zero' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ mul_nonneg
      (Real.rpow_nonneg (zero_lt_one.trans_le hx).le _) (Real.rpow_nonneg
      (zero_lt_one.trans_le (hlog hx)).le _)) ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
        have h1 : (1 + Real.log x) ^ (-2 : ℝ) ≤ 1 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg
            (zero_lt_one.trans_le (hlog hx)).le, Real.rpow_natCast]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ (hlog hx))
        simpa only [G, mul_one] using
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (zero_lt_one.trans_le hx).le _))
      (tendsto_rpow_neg_atTop zero_lt_one)
  have hderiv_G : ∀ t ∈ Ici (1 : ℝ), HasDerivAt (fun s : ℝ ↦ -G s) (g t) t := fun t ht ↦ by
    have ht0 := zero_lt_one.trans_le ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (-1 : ℝ)) (-1 * t ^ (-2 : ℝ)) t := by
      simpa only [show (-1 : ℝ) - 1 = -2 by norm_num] using
        Real.hasDerivAt_rpow_const (x := t) (p := (-1 : ℝ)) (Or.inl ht0.ne')
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 + Real.log s) ^ (-2 : ℝ))
        (t⁻¹ * (-2) * (1 + Real.log t) ^ (-3 : ℝ)) t := by
      simpa only [show (-2 : ℝ) - 1 = -3 by norm_num, zero_add] using
        (((Real.hasDerivAt_log ht0.ne').const_add (1 : ℝ)).rpow_const (Or.inl
          (zero_lt_one.trans_le (hlog ht)).ne') :
          HasDerivAt (fun s : ℝ ↦ (1 + Real.log s) ^ (-2 : ℝ)) _ t)
    convert (hd1.mul hd2).neg using 1
    dsimp [g]; rw [← show t ^ (-1 : ℝ) * t⁻¹ = t ^ (-2 : ℝ) by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num]; ring
  have hint_f_Ioi : ∀ b ≥ (1 : ℝ), IntegrableOn f (Ioi b) volume ∧ ∫ t in Ioi b, f t = G b :=
    fun b hb ↦ by
      have hG_neg : Tendsto (fun s : ℝ ↦ -G s) atTop (𝓝 0) := by simpa using hG_lim.neg
      have hnn_g : ∀ t ∈ Ioi b, 0 ≤ g t := fun t ht ↦ by simpa [f, hb.trans ht.le] using hf_nn t
      have hcongr : EqOn f g (Ioi b) := fun t (ht : b < t) ↦ by dsimp [f]; simp [hb.trans ht.le]
      refine ⟨(integrableOn_Ioi_deriv_of_nonneg' (fun t ht ↦ hderiv_G t (hb.trans ht))
        hnn_g hG_neg).congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_Ioi_of_hasDerivAt_of_nonneg'
        (fun t ht ↦ hderiv_G t (hb.trans ht)) hnn_g hG_neg, zero_sub, neg_neg]
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hν_Iic1 : ν (Iic 1) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero_iff measurableSet_Iic hf_meas.ennreal_ofReal]
    refine ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 : ℝ)))
    simp only [Set.mem_ofPred_eq, not_imp] at hx; by_contra hne; apply hx.2
    dsimp [f]; simp only [(lt_of_le_of_ne hx.1 hne).not_ge, ↓reduceIte, ENNReal.ofReal_zero]
  have hν_Ioi : ∀ x ≥ (1 : ℝ), ν (Ioi x) = ENNReal.ofReal (G x) := fun x hx ↦ by
    rw [withDensity_apply _ measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal
      (hint_f_Ioi x hx).1 (Eventually.of_forall hf_nn), (hint_f_Ioi x hx).2]
  have hprob_ν : IsProbabilityMeasure ν := ⟨by
    rw [← Iic_union_Ioi (a := (1 : ℝ)), measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      hν_Iic1, hν_Ioi 1 le_rfl, show G 1 = 1 by simp [G], zero_add, ENNReal.ofReal_one]⟩
  have hν_tail : ∀ x ≥ (1 : ℝ), ν.real (Ioi x) = G x := fun x hx ↦ by
    rw [Measure.real_def, hν_Ioi x hx, ENNReal.toReal_ofReal (mul_nonneg
      (Real.rpow_nonneg (zero_lt_one.trans_le hx).le _)
      (Real.rpow_nonneg (zero_lt_one.trans_le (hlog hx)).le _))]
  let μ := canonicalIIDMeasure ν; let X := canonicalIIDSeq
  have hX := isIIDPosSeq_canonicalIID (ae_iff.mpr (by
    rw [show {x : ℝ | ¬ 0 < x} = Iic 0 by ext x; simp]
    exact measure_mono_null (Iic_subset_Iic.mpr zero_le_one) hν_Iic1))
  have hlaw := lawX_canonicalIID ν
  have ht : HasRegularTail μ X 1 ℓ := ⟨hℓ_meas, fun x _ ↦ hℓ_pos x, hℓ_sv,
    EventuallyEq.isEquivalent ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
      have heq : μ.real {ω | x < X 0 ω} = ν.real (Ioi x) := by
        conv_rhs => rw [← hlaw, lawX_def, Measure.real_def,
          Measure.map_apply (hX.measurable 0) measurableSet_Ioi]
        rfl
      dsimp only; rw [heq, hν_tail x hx]; dsimp [G, ℓ]; simp only [hx, ↓reduceIte])⟩
  have hdH : ∀ t ∈ Ici (1 : ℝ), HasDerivAt (fun s : ℝ ↦ -(1 + Real.log s) ^ (-1 : ℝ)) (G t) t :=
    fun t ht1 ↦ by
      convert (((Real.hasDerivAt_log (zero_lt_one.trans_le ht1).ne').const_add (1 : ℝ)).rpow_const
        (Or.inl (zero_lt_one.trans_le (hlog ht1)).ne') :
        HasDerivAt (fun s : ℝ ↦ (1 + Real.log s) ^ (-1 : ℝ)) _ t).neg using 1
      dsimp [G]; rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg_one]; ring
  have hH_lim : Tendsto (fun s : ℝ ↦ -(1 + Real.log s) ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop zero_lt_one).comp
      (tendsto_const_nhds.add_atTop Real.tendsto_log_atTop)).neg
  have hG_int : IntegrableOn G (Ioi 1) volume ∧ ∫ t in Ioi (1 : ℝ), G t = 1 := by
    have hnn : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ G t := fun t (ht1 : 1 < t) ↦ mul_nonneg
      (Real.rpow_nonneg (zero_lt_one.trans ht1).le _)
      (Real.rpow_nonneg (zero_lt_one.trans_le (hlog ht1.le)).le _)
    exact ⟨integrableOn_Ioi_deriv_of_nonneg' hdH hnn hH_lim, by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hdH hnn hH_lim]; simp⟩
  have hstar_lim : Tendsto (logIntegralStar ℓ) atTop (𝓝 1) := by
    have hadd : Tendsto (fun s : ℝ ↦ (1 : ℝ) + -(1 + Real.log s) ^ (-1 : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hH_lim
    refine hadd.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    have hcongr : EqOn (fun t ↦ ℓ t / t) G (uIcc 1 x) := fun t ht_u ↦ by
      have ht1 := (uIcc_of_le hx ▸ ht_u).1
      dsimp [ℓ, G]; simp only [ht1, ↓reduceIte, Real.rpow_neg_one, div_eq_inv_mul]
    rw [logIntegralStar_apply, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht_u ↦ hdH t (uIcc_of_le hx ▸ ht_u).1)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
          (hG_int.1.mono_set Ioc_subset_Ioi_self))]
    simp only [Real.log_one, add_zero, Real.one_rpow]; ring
  have hν_tail01 : ∀ t ∈ Ioc (0 : ℝ) 1, ν.real (Ioi t) = 1 := fun t ht01 ↦ by
    rw [Measure.real_def, ← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
      measure_mono_null (Iic_subset_Iic.mpr ht01.2) hν_Iic1, measure_univ, tsub_zero,
      ENNReal.toReal_one]
  have hprod_int : IntegrableOn (fun t ↦ (1 : ℝ) * ν.real (Ioi t)) (Ioi 0) volume :=
    (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).congr_fun
        (fun t ht01 ↦ by rw [hν_tail01 t ht01, mul_one]) measurableSet_Ioc).union
        (hG_int.1.congr_fun (fun t (ht1 : 1 < t) ↦ by rw [hν_tail t ht1.le, one_mul])
          measurableSet_Ioi)
  have hmean_ν := integral_eq_integral_deriv_mul_measureReal_Ioi (f := id) (f' := fun _ ↦ 1)
    (measure_mono_null (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr zero_le_one)) hν_Iic1)
    (fun _ _ ↦ by simp) (fun _ _ ↦ intervalIntegrable_const) hprod_int
  have hint_X : Integrable (X 0) μ := by
    change Integrable (id ∘ X 0) μ
    rw [← integrable_map_measure measurable_id.aestronglyMeasurable (hX.measurable 0).aemeasurable,
      ← lawX_def, hlaw]; exact hmean_ν.1
  have hmean_eq : meanX μ X = 2 := by
    rw [meanX_def]; change ∫ ω, id (X 0 ω) ∂μ = 2
    rw [← integral_map (hX.measurable 0).aemeasurable measurable_id.aestronglyMeasurable,
      ← lawX_def, hlaw, hmean_ν.2, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hprod_int.mono_set Ioc_subset_Ioi_self) (hprod_int.mono_set (Ioi_subset_Ioi zero_le_one)),
      setIntegral_congr_fun measurableSet_Ioc (fun t ht01 ↦ by rw [hν_tail01 t ht01, mul_one]),
      setIntegral_congr_fun measurableSet_Ioi (fun t (ht1 : 1 < t) ↦ by
        rw [one_mul, hν_tail t ht1.le]),
      setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, hG_int.2]; norm_num
  let a : ℕ → ℝ := fun N ↦ max 1 (N : ℝ)
  have ha_pos : ∀ N : ℕ, 0 < a N := fun N ↦ zero_lt_one.trans_le (le_max_left 1 _)
  have ha_top : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun N ↦ le_max_right 1 _) tendsto_natCast_atTop_atTop
  have ha_ev : ∀ᶠ N : ℕ in atTop, a N = (N : ℝ) :=
    (eventually_ge_atTop 1).mono fun N hN ↦ max_eq_right (by exact_mod_cast hN)
  have hc_div2 : Tendsto (fun N : ℕ ↦
      modelCoalescenceProb μ X N / (ℓ (N : ℝ) / 2) / 2) atTop (𝓝 (1 / 2)) := by
    simpa only [Pi.div_apply, one_div] using ((isEquivalent_iff_tendsto_one
      ((eventually_ge_atTop (1 : ℕ)).mono fun N _ ↦
        div_ne_zero (hℓ_pos (N : ℝ)).ne' two_ne_zero)).mp
      ((hX.isEquivalent_modelCoalescenceProb_of_hasRegularTail_one_integrable ht
        hint_X).congr_right (Eventually.of_forall fun _ ↦ by rw [hmean_eq]))).div_const 2
  have hc_half : Tendsto (fun N : ℕ ↦
      modelCoalescenceProb μ X N / (ℓ (a N) / logIntegralStar ℓ (a N))) atTop (𝓝 (1 / 2)) := by
    have hmul : Tendsto (fun N : ℕ ↦ (modelCoalescenceProb μ X N / (ℓ (N : ℝ) / 2) / 2) *
        logIntegralStar ℓ (a N)) atTop (𝓝 (1 / 2)) := by
      simpa only [mul_one, Function.comp_apply] using hc_div2.mul (hstar_lim.comp ha_top)
    refine hmul.congr' ((eventually_ge_atTop 1).and ha_ev |>.mono fun N ⟨_, haN⟩ ↦ ?_)
    simp only [haN]; field_simp [(hℓ_pos (N : ℝ)).ne']
  have hnot_star : ¬ ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
      (fun N ↦ ℓ (a N) / logIntegralStar ℓ (a N))) := fun heq ↦ by
    have h1 := (isEquivalent_iff_tendsto_one ((eventually_ge_atTop (2 : ℕ)).mono fun N hN ↦ by
      have hN1 : (1 : ℝ) < a N := by
        dsimp [a]; rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ N))]; exact_mod_cast hN
      exact div_ne_zero (hℓ_pos _).ne'
        (logIntegralStar_pos (fun x _ ↦ hℓ_pos x) hℓ_loc hN1).ne')).mp heq
    have hne : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique h1 hc_half; norm_num at hne
  have hnot_div : ¬ ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
      (fun N ↦ (N : ℝ) * ℓ (a N) / a N)) := fun heq ↦ by
    have h1 := (isEquivalent_iff_tendsto_one ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦
      div_ne_zero (mul_ne_zero (Nat.cast_pos.mpr hN).ne' (hℓ_pos _).ne') (ha_pos N).ne')).mp heq
    have h2 : Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N / ((N : ℝ) * ℓ (a N) / a N))
        atTop (𝓝 (1 / 2)) := hc_div2.congr' ((eventually_ge_atTop 1).and ha_ev |>.mono
      fun N ⟨hN, haN⟩ ↦ by simp only [haN]; field_simp [(Nat.cast_pos.mpr hN).ne',
        (hℓ_pos (N : ℝ)).ne'])
    have hne : (1 : ℝ) = 1 / 2 := tendsto_nhds_unique h1 h2; norm_num at hne
  exact ⟨ℕ → ℝ, inferInstance, μ, inferInstance, X, ℓ, a, hX, ht, hℓ_loc, hint_X, hmean_eq,
    hstar_lim, ha_pos, ha_top, isEquivalent_of_tendsto_one ((hstar_lim.comp ha_top).congr'
      ((eventually_ge_atTop 1).and ha_ev |>.mono fun N ⟨hN, haN⟩ ↦ by
        dsimp [Function.comp_apply]; rw [haN, div_self (Nat.cast_pos.mpr hN).ne', div_one])),
    hc_half, hnot_star, hnot_div⟩

private lemma integral_rpow_neg_half_mul_exp_neg_mul_sqrt {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * Real.exp (-c * √t)) (Ioi 0) volume ∧
    ∫ t in Ioi (0 : ℝ), t ^ (-1 / 2 : ℝ) * Real.exp (-c * √t) = 2 / c := by
  let g : ℝ → ℝ := fun t ↦ -(2 / c) * Real.exp (-c * √t)
  have hcont : ContinuousWithinAt g (Ici 0) 0 :=
    (continuous_const.mul (Real.continuous_sqrt.const_mul (-c)).rexp).continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt g (t ^ (-1 / 2 : ℝ) * Real.exp (-c * √t)) t := fun t (ht : 0 < t) ↦ by
    convert (((Real.hasDerivAt_sqrt ht.ne').const_mul (-c)).exp).const_mul (-(2 / c)) using 1
    rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg ht.le]
    field_simp [hc.ne', (Real.rpow_pos_of_pos ht (1 / 2)).ne']
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t ^ (-1 / 2 : ℝ) * Real.exp (-c * √t) := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  have hlim : Tendsto g atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -c * √t) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop hc)).congr fun t ↦ by
          dsimp [Function.comp_apply]; rw [Real.sqrt_eq_rpow]; ring
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp harg).const_mul (-(2 / c))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn hlim]; dsimp [g]; simp [Real.sqrt_zero]

private lemma pareto_half_tail_setup :
    let ν := paretoMeasure 1 (1 / 2)
    let μ := canonicalIIDMeasure ν
    let X := canonicalIIDSeq
    let ℓ : ℝ → ℝ := fun _ ↦ 1
    IsIIDPosSeq μ X ∧ HasRegularTail μ X (1 / 2) ℓ := by
  intro ν μ X ℓ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  have hX := isIIDPosSeq_canonicalIID ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 (1 / 2)).mono
    fun _ hx ↦ zero_lt_one.trans_le hx)
  refine ⟨hX, measurable_const, fun _ _ ↦ zero_lt_one, isSlowlyVarying_const zero_lt_one,
    EventuallyEq.isEquivalent ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_)⟩
  have heq : μ.real {ω | x < X 0 ω} = ν.real (Ioi x) := by
    conv_rhs => rw [← lawX_canonicalIID ν, lawX_def, Measure.real_def,
      Measure.map_apply (hX.measurable 0) measurableSet_Ioi]
    rfl
  have hc := ProbabilityTheory.cdf_eq_real ν x
  rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num) x] at hc
  simp only [not_lt.mpr hx, ↓reduceIte, one_div x, Real.inv_rpow (zero_lt_one.trans_le hx).le] at hc
  dsimp only; rw [heq, show Ioi x = (Iic x)ᶜ by ext y; simp, measureReal_compl measurableSet_Iic,
    probReal_univ, ← hc, Real.rpow_neg (zero_lt_one.trans_le hx).le]; dsimp [ℓ]; ring

private lemma pareto_half_modelPhi_limit {k : ℕ} (hk : 2 ≤ k) :
    let ν := paretoMeasure 1 (1 / 2)
    let μ := canonicalIIDMeasure ν
    let X := canonicalIIDSeq
    Tendsto (fun N : ℕ ↦ modelPhi μ X N 1 ![k]) atTop
      (𝓝 (Real.Gamma ((k : ℝ) - 1 / 2) / (Real.Gamma (k : ℝ) * Real.Gamma (1 / 2)))) := by
  intro ν μ X
  have : IsProbabilityMeasure ν := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  obtain ⟨hX, ht⟩ := pareto_half_tail_setup
  have : IsProbabilityMeasure (lawX μ X) := hX.isProbabilityMeasure_lawX
  have hlaw := lawX_canonicalIID ν
  let c₀ : ℝ := Real.Gamma (1 / 2); have hc₀ : 0 < c₀ := Real.Gamma_pos_of_pos (by norm_num)
  have hk_gt : (1 / 2 : ℝ) < (k : ℝ) := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  have h1sub_eq : (fun u : ℝ ↦ 1 - laplaceX μ X u) ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ c₀ * u ^ (1 / 2 : ℝ)) :=
    ((isEquivalent_one_sub_laplace_of_tail_rpow hX.lawX_Iio_zero (by norm_num : (1 / 2 : ℝ) < 1)
      measurable_const (isSlowlyVarying_const zero_lt_one) (ht.lawX_tail_equiv hX)).congr_left
      (Eventually.of_forall fun _ ↦ by rw [hX.laplaceX_eq_integral_lawX])).congr_right
      (Eventually.of_forall fun _ ↦ by
        dsimp [c₀]; rw [mul_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num])
  let φ : ℝ → ℝ := fun u ↦ ∫ x, x ^ k * Real.exp (-u * x) ∂ν
  have hφ_eq : φ ~[𝓝[>] (0 : ℝ)]
      (fun u ↦ (1 / 2) * Real.Gamma ((k : ℝ) - 1 / 2) * u ^ (1 / 2 - (k : ℝ))) :=
    ((isEquivalent_integral_pow_mul_exp_of_tail_rpow hX.lawX_Iio_zero (α := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) measurable_const (isSlowlyVarying_const zero_lt_one)
      (ht.lawX_tail_equiv hX) (by omega : 1 ≤ k)).congr_left
      (Eventually.of_forall fun _ ↦ by dsimp [φ]; rw [← hlaw])).congr_right
      (Eventually.of_forall fun _ ↦ by dsimp; rw [mul_one])
  have h1sub_lim1 := (isEquivalent_iff_tendsto_one (eventually_mem_nhdsWithin.mono
    fun u (hu : 0 < u) ↦ mul_ne_zero hc₀.ne' (Real.rpow_pos_of_pos hu _).ne')).mp h1sub_eq
  have hφ_lim1 := (isEquivalent_iff_tendsto_one (eventually_mem_nhdsWithin.mono
    fun u (hu : 0 < u) ↦ mul_ne_zero (mul_ne_zero (by norm_num)
      (Real.Gamma_pos_of_pos (sub_pos.mpr hk_gt)).ne') (Real.rpow_pos_of_pos hu _).ne')).mp hφ_eq
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp <|
    (h1sub_lim1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (hφ_lim1.eventually (Iio_mem_nhds one_lt_two))
  have hmodel := hX.isEquivalent_modelPhi_Ioo (j := 1) le_rfl (k := ![k])
    (fun i ↦ by fin_cases i; simpa using (by omega : 1 ≤ k)) hδ_pos
  let s : ℕ → ℝ := fun N ↦ (c₀ * ((max 1 N : ℕ) : ℝ)) ^ (-2 : ℝ)
  have hs_pos : ∀ N : ℕ, 0 < s N := fun N ↦
    Real.rpow_pos_of_pos (mul_pos hc₀ (Nat.cast_pos.mpr (by omega))) _
  have hs_lim : Tendsto s atTop (𝓝 0) := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc₀)).congr'
    ((eventually_ge_atTop 1).mono fun N hN ↦ by simp only [s, Function.comp_apply, max_eq_right hN])
  have hs_inv : ∀ {N : ℕ}, 1 ≤ N → c₀ * (N : ℝ) * (s N) ^ (1 / 2 : ℝ) = 1 := fun {N} hN ↦ by
    have hcn := mul_pos hc₀ (Nat.cast_pos.mpr hN)
    dsimp [s]; rw [max_eq_right hN, ← Real.rpow_mul hcn.le]; norm_num
    rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hcn.ne'
  let fN : ℕ → ℝ → ℝ := fun N t ↦ (Ioo (0 : ℝ) (δ / s N)).indicator (fun t ↦
    t ^ ((k : ℝ) - 1) * ((N : ℝ) * (s N) ^ (k : ℝ) * φ (s N * t)) *
      (laplaceX μ X (s N * t)) ^ (N - 1)) t
  have hcov : ∀ {N : ℕ}, 1 ≤ N →
      ((Nat.descFactorial N 1 : ℝ) / Real.Gamma (∑ i : Fin 1, (![k] i : ℝ))) *
        ∫ u in Ioo (0 : ℝ) δ, u ^ ((∑ i : Fin 1, (![k] i : ℝ)) - 1) * (laplaceX μ X u) ^ (N - 1) *
          ∏ i : Fin 1, ∫ ω, (X 0 ω) ^ (![k] i) * Real.exp (-u * X 0 ω) ∂μ =
      (1 / Real.Gamma (k : ℝ)) * ∫ t in Ioi (0 : ℝ), fN N t := fun {N} _ ↦ by
    rw [integral_Ioo_laplace_change_scale hX (hs_pos N) N 1 ![k], Nat.descFactorial_one,
      Fin.sum_univ_one, Matrix.cons_val_zero]
    rw [show (N : ℝ) / Real.Gamma (k : ℝ) * ((s N) ^ (k : ℝ) *
        ∫ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) (δ / s N)).indicator (fun t ↦
          t ^ ((k : ℝ) - 1) * (laplaceX μ X (s N * t)) ^ (N - 1) *
          ∏ i : Fin 1, ∫ x, x ^ ![k] i * Real.exp (-(s N * t) * x) ∂lawX μ X) t) =
        (1 / Real.Gamma (k : ℝ)) * ((N : ℝ) * (s N) ^ (k : ℝ) *
        ∫ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) (δ / s N)).indicator (fun t ↦
          t ^ ((k : ℝ) - 1) * (laplaceX μ X (s N * t)) ^ (N - 1) *
          ∏ i : Fin 1, ∫ x, x ^ ![k] i * Real.exp (-(s N * t) * x) ∂lawX μ X) t) by ring,
      ← integral_const_mul]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [fN, φ]; simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
    rw [show lawX μ X = ν from hlaw]
    by_cases hm : t ∈ Ioo (0 : ℝ) (δ / s N)
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]; ring
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
  have hΓ_pos : 0 < Real.Gamma ((k : ℝ) - 1 / 2) := Real.Gamma_pos_of_pos (sub_pos.mpr hk_gt)
  let M₀ : ℝ := Real.Gamma ((k : ℝ) - 1 / 2) / c₀
  let bound : ℝ → ℝ := fun t ↦ M₀ * (t ^ (-1 / 2 : ℝ) * Real.exp (-(1 / 4) * √t))
  have hm_φ : Measurable φ := (((measurable_snd.pow_const k).mul
    ((measurable_fst.neg.mul
      measurable_snd).exp)).stronglyMeasurable).integral_prod_right.measurable
  have hm_fN : ∀ N : ℕ, AEStronglyMeasurable (fN N) (volume.restrict (Ioi 0)) := fun N ↦
    (((measurable_id.pow_const ((k : ℝ) - 1)).mul
      ((hm_φ.comp (measurable_id.const_mul (s N))).const_mul ((N : ℝ) * (s N) ^ (k : ℝ)))).mul
      (((measurable_laplaceX hX).comp (measurable_id.const_mul (s N))).pow_const
        (N - 1))).indicator measurableSet_Ioo |>.aestronglyMeasurable
  have hDCT : Tendsto (fun N : ℕ ↦ ∫ t in Ioi (0 : ℝ), fN N t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), (M₀ / 2) * (t ^ (-1 / 2 : ℝ) * Real.exp (-√t)))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall hm_fN) ?_
      ((integral_rpow_neg_half_mul_exp_neg_mul_sqrt (by norm_num : (0 : ℝ) < 1 / 4)).1.const_mul M₀)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht0 : 0 < t) ↦ ?_)
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hN1 : 1 ≤ N := by omega
      have hsN := hs_pos N
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
      by_cases hm : t ∈ Ioo (0 : ℝ) (δ / s N)
      · obtain ⟨hlow_psi, hup_phi⟩ := hδ_prop ⟨mul_pos hsN ht0, (lt_div_iff₀' hsN).mp hm.2⟩
        have hst_pos := mul_pos hsN ht0
        have hφ_nn : 0 ≤ φ (s N * t) := integral_nonneg_of_ae
          ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 (1 / 2)).mono fun x hx ↦
            mul_nonneg (pow_nonneg (zero_lt_one.trans_le hx).le _) (Real.exp_pos _).le)
        dsimp [fN]; rw [Set.indicator_of_mem hm, abs_of_nonneg (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg ht0.le _) (mul_nonneg (by positivity) hφ_nn))
          (pow_nonneg (hX.laplaceX_pos hst_pos.le).le _))]
        have hφ_le : (N : ℝ) * (s N) ^ (k : ℝ) * φ (s N * t) ≤ M₀ * t ^ (1 / 2 - (k : ℝ)) := by
          have h1 := (div_lt_iff₀ (mul_pos (mul_pos (by norm_num) hΓ_pos)
            (Real.rpow_pos_of_pos hst_pos _))).mp hup_phi
          have hNs : (N : ℝ) * (s N) ^ (1 / 2 : ℝ) = c₀⁻¹ := by
            have h1' := hs_inv hN1; field_simp [hc₀.ne'] at h1' ⊢; linarith
          calc (N : ℝ) * (s N) ^ (k : ℝ) * φ (s N * t)
              ≤ (N : ℝ) * (s N) ^ (k : ℝ) *
                  (Real.Gamma ((k : ℝ) - 1 / 2) * (s N * t) ^ (1 / 2 - (k : ℝ))) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = Real.Gamma ((k : ℝ) - 1 / 2) *
                  ((N : ℝ) * ((s N) ^ (k : ℝ) * (s N) ^ (1 / 2 - (k : ℝ)))) *
                  t ^ (1 / 2 - (k : ℝ)) := by rw [Real.mul_rpow hsN.le ht0.le]; ring
            _ = M₀ * t ^ (1 / 2 - (k : ℝ)) := by
                rw [← Real.rpow_add hsN, show (k : ℝ) + (1 / 2 - (k : ℝ)) = 1 / 2 by ring, hNs]
                dsimp [M₀]; ring
        have hpsi_le : (laplaceX μ X (s N * t)) ^ (N - 1) ≤ Real.exp (-(1 / 4) * √t) := by
          have h1 := (lt_div_iff₀ (mul_pos hc₀ (Real.rpow_pos_of_pos hst_pos _))).mp hlow_psi
          have h2 : (N : ℝ) / 2 ≤ ((N - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hN1, Nat.cast_one]; linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
          have hexp_1 : (1 / 4 : ℝ) * √t ≤ ((N - 1 : ℕ) : ℝ) * (1 - laplaceX μ X (s N * t)) :=
            calc (1 / 4 : ℝ) * √t
                = ((N : ℝ) / 2) * ((1 / 2) * (c₀ * (s N * t) ^ (1 / 2 : ℝ))) := by
                  rw [Real.mul_rpow hsN.le ht0.le, Real.sqrt_eq_rpow,
                    show (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) = (1 / 4 : ℝ) * (c₀ * (N : ℝ) *
                      (s N) ^ (1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) by rw [hs_inv hN1, mul_one]]; ring
              _ ≤ ((N - 1 : ℕ) : ℝ) * ((1 / 2) * (c₀ * (s N * t) ^ (1 / 2 : ℝ))) :=
                  mul_le_mul_of_nonneg_right h2 (by positivity)
              _ ≤ ((N - 1 : ℕ) : ℝ) * (1 - laplaceX μ X (s N * t)) :=
                  mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
          simpa only [neg_mul] using laplaceX_pow_le_exp hX hst_pos.le (N - 1) hexp_1
        calc t ^ ((k : ℝ) - 1) * ((N : ℝ) * (s N) ^ (k : ℝ) * φ (s N * t)) *
              (laplaceX μ X (s N * t)) ^ (N - 1)
            ≤ t ^ ((k : ℝ) - 1) * (M₀ * t ^ (1 / 2 - (k : ℝ))) * Real.exp (-(1 / 4) * √t) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hφ_le (Real.rpow_nonneg ht0.le _)) hpsi_le
                (pow_nonneg (hX.laplaceX_pos hst_pos.le).le _) (by positivity)
          _ = bound t := by
              dsimp [bound]
              rw [show t ^ ((k : ℝ) - 1) * (M₀ * t ^ (1 / 2 - (k : ℝ))) = M₀ * t ^ (-1 / 2 : ℝ) by
                rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; ring]; ring
      · dsimp [fN]; rw [Set.indicator_of_notMem hm, abs_zero]; dsimp [bound]; positivity
    · have hst_nhds : Tendsto (fun N : ℕ ↦ s N * t) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_mul] using hs_lim.mul_const t,
          Eventually.of_forall fun N ↦ mul_pos (hs_pos N) ht0⟩
      have hφ_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) * (s N) ^ (k : ℝ) * φ (s N * t)) atTop
          (𝓝 ((M₀ / 2) * t ^ (1 / 2 - (k : ℝ)))) := by
        have h1 := (hφ_lim1.comp hst_nhds).const_mul ((M₀ / 2) * t ^ (1 / 2 - (k : ℝ)))
        rw [mul_one] at h1
        refine h1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
        have hsN := hs_pos N
        have hpow_st : (s N * t) ^ (1 / 2 - (k : ℝ)) =
            (s N) ^ (1 / 2 : ℝ) / (s N) ^ k * t ^ (1 / 2 - (k : ℝ)) := by
          rw [Real.mul_rpow hsN.le ht0.le, Real.rpow_sub hsN, Real.rpow_natCast]
        dsimp [M₀]; rw [hpow_st]
        generalize hG : Real.Gamma ((k : ℝ) - 1 / 2) = G
        have hG_ne : G ≠ 0 := hG ▸ hΓ_pos.ne'; have h12 := hs_inv hN
        field_simp [hc₀.ne', hG_ne, (Real.rpow_pos_of_pos hsN (1 / 2)).ne',
          (Real.rpow_pos_of_pos ht0 (1 / 2 - (k : ℝ))).ne', pow_ne_zero k hsN.ne']
        rw [Real.rpow_natCast]
        calc φ (s N * t) * (s N) ^ k
            = φ (s N * t) * (s N) ^ k * (c₀ * (N : ℝ) * (s N) ^ (1 / 2 : ℝ)) := by
              rw [h12, mul_one]
          _ = _ := by ring
      have hN_sub : Tendsto (fun N : ℕ ↦ ((N - 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).congr'
          ((eventually_ge_atTop 1).mono fun N hN ↦ by
            rw [Nat.cast_sub hN, Nat.cast_one, sub_div, div_self (Nat.cast_pos.mpr hN).ne'])
      have hmul_lim : Tendsto (fun N : ℕ ↦
          ((N - 1 : ℕ) : ℝ) * (1 - laplaceX μ X (s N * t))) atTop (𝓝 √t) := by
        have h1 := (hN_sub.mul (h1sub_lim1.comp hst_nhds)).mul_const √t
        rw [one_mul, one_mul] at h1
        refine h1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
        have hsN := hs_pos N
        dsimp only [Function.comp_apply, Pi.div_apply]
        rw [Real.mul_rpow hsN.le ht0.le, Real.sqrt_eq_rpow]
        field_simp [(Nat.cast_pos.mpr hN).ne', hc₀.ne', (Real.rpow_pos_of_pos hsN (1 / 2)).ne',
          (Real.rpow_pos_of_pos ht0 (1 / 2)).ne']
        calc ((N - 1 : ℕ) : ℝ) * (1 - laplaceX μ X (s N * t))
            = ((N - 1 : ℕ) : ℝ) * (1 - laplaceX μ X (s N * t)) *
                (c₀ * (N : ℝ) * (s N) ^ (1 / 2 : ℝ)) := by rw [hs_inv hN, mul_one]
          _ = _ := by ring
      have hpow_lim := tendsto_pow_sub_of_mul_one_sub_tendsto
        (fun N ↦ hX.laplaceX_pos (mul_pos (hs_pos N) ht0).le)
        (fun N ↦ (hX.strictAntiOn_laplaceX le_rfl (mul_pos (hs_pos N) ht0).le
          (mul_pos (hs_pos N) ht0)).trans_eq (laplaceX_zero μ X)) hmul_lim
      have hprod := ((tendsto_const_nhds (x := t ^ ((k : ℝ) - 1))).mul hφ_lim).mul hpow_lim
      rw [show t ^ ((k : ℝ) - 1) * ((M₀ / 2) * t ^ (1 / 2 - (k : ℝ))) * Real.exp (-√t) =
          (M₀ / 2) * (t ^ (-1 / 2 : ℝ) * Real.exp (-√t)) by
        rw [mul_left_comm, show t ^ ((k : ℝ) - 1) * t ^ (1 / 2 - (k : ℝ)) = t ^ (-1 / 2 : ℝ) by
          rw [← Real.rpow_add ht0]; congr 1; ring]; ring] at hprod
      refine hprod.congr' ((hs_lim.eventually (Iio_mem_nhds (div_pos hδ_pos ht0))).mono
        fun N (hN : s N < δ / t) ↦ ?_)
      dsimp [fN]; rw [Set.indicator_of_mem (⟨ht0, (lt_div_iff₀ (hs_pos N)).mpr
        (by rw [mul_comm]; exact (lt_div_iff₀ ht0).mp hN)⟩ : t ∈ Ioo (0 : ℝ) (δ / s N))]
  have hval : ∫ t in Ioi (0 : ℝ), (M₀ / 2) * (t ^ (-1 / 2 : ℝ) * Real.exp (-√t)) = M₀ := by
    rw [integral_const_mul, setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [show -√t = -1 * √t by ring], (integral_rpow_neg_half_mul_exp_neg_mul_sqrt zero_lt_one).2]
    ring
  have hlim_rhs : Tendsto (fun N : ℕ ↦ (1 / Real.Gamma (k : ℝ)) * ∫ t in Ioi (0 : ℝ), fN N t)
      atTop (𝓝 (Real.Gamma ((k : ℝ) - 1 / 2) / (Real.Gamma (k : ℝ) * Real.Gamma (1 / 2)))) := by
    have h1 := hDCT.const_mul (1 / Real.Gamma (k : ℝ)); rw [hval] at h1
    convert h1 using 2; dsimp [M₀, c₀]; ring
  exact (hmodel.congr_right ((eventually_ge_atTop 1).mono fun N hN ↦ hcov hN)).symm.tendsto_nhds
    hlim_rhs

/-- **Counterexample to the printed Section 4 Remark (`main.tex:1425–1438`)**: the Remark
erroneously states $\alpha \in (0, 1)$ instead of $\alpha = 1$ (with $\mathbb{E}[X_0] = \infty$).
For the Pareto$(1, 1/2)$ distribution (`paretoMeasure 1 (1 / 2)`), `HasRegularTail μ X (1 / 2) ℓ`
holds with $\ell \equiv 1$, yet $c_N \to 1 / 2 \ne 0$, $\Phi_1^{(N)}(3) \to 3 / 8$, and
$\Phi_1^{(N)}(3) \not\sim (\Gamma(1)\Gamma(2)/\Gamma(3))\,c_N^1$ (ratio tends to $3/2 \ne 1$). -/
theorem exists_counterexample_section4_remark :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → ℝ) (ℓ : ℝ → ℝ),
      IsIIDPosSeq μ X ∧ HasRegularTail μ X (1 / 2) ℓ ∧
      Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 (1 / 2)) ∧
      ¬ Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ modelPhi μ X N 1 ![3]) atTop (𝓝 (3 / 8)) ∧
      ¬ ((fun N : ℕ ↦ modelPhi μ X N 1 ![3]) ~[atTop]
        (fun N ↦ (Real.Gamma 1 * Real.Gamma ((3 : ℝ) - 1) / Real.Gamma 3) *
          (modelCoalescenceProb μ X N) ^ 1)) := by
  let ν := paretoMeasure 1 (1 / 2)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  let μ := canonicalIIDMeasure ν; let X := canonicalIIDSeq; let ℓ : ℝ → ℝ := fun _ ↦ 1
  obtain ⟨hX, ht⟩ := pareto_half_tail_setup
  have hΓhalf := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have hΓ3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, Real.Gamma_two, mul_one]
  have hc_lim : Tendsto (fun N : ℕ ↦ modelCoalescenceProb μ X N) atTop (𝓝 (1 / 2)) := by
    have h2 := pareto_half_modelPhi_limit (k := 2) le_rfl
    have hG32 : Real.Gamma ((2 : ℕ) - 1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      simpa only [show ((2 : ℕ) : ℝ) - 1 / 2 = 1 / 2 + 1 by norm_num] using
        Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [show Real.Gamma ((2 : ℕ) - 1 / 2 : ℝ) / (Real.Gamma (2 : ℕ) * Real.Gamma (1 / 2)) = 1 / 2 by
      rw [hG32, Nat.cast_ofNat, Real.Gamma_two, one_mul]; field_simp [hΓhalf]] at h2
    exact h2.congr fun N ↦ (modelCoalescenceProb_eq_modelPhi μ X N).symm
  have h3_lim : Tendsto (fun N : ℕ ↦ modelPhi μ X N 1 ![3]) atTop (𝓝 (3 / 8)) := by
    have h3 := pareto_half_modelPhi_limit (k := 3) (by norm_num)
    have hG52 : Real.Gamma ((3 : ℕ) - 1 / 2 : ℝ) = (3 / 4 : ℝ) * Real.Gamma (1 / 2) := by
      rw [show ((3 : ℕ) : ℝ) - 1 / 2 = 3 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]; ring
    rwa [show Real.Gamma ((3 : ℕ) - 1 / 2 : ℝ) /
        (Real.Gamma (3 : ℕ) * Real.Gamma (1 / 2)) = 3 / 8 by
      rw [hG52, Nat.cast_ofNat, hΓ3]; field_simp [hΓhalf]; norm_num] at h3
  refine ⟨ℕ → ℝ, inferInstance, μ, inferInstance, X, ℓ, hX, ht, hc_lim,
    fun h0 ↦ by have hne : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique hc_lim h0; norm_num at hne,
    h3_lim, fun heq ↦ ?_⟩
  have hcoef : Real.Gamma 1 * Real.Gamma ((3 : ℝ) - 1) / Real.Gamma 3 = 1 / 2 := by
    rw [Real.Gamma_one, show (3 : ℝ) - 1 = 2 by norm_num, Real.Gamma_two, hΓ3]; norm_num
  have hrhs : Tendsto (fun N ↦ (Real.Gamma 1 * Real.Gamma ((3 : ℝ) - 1) / Real.Gamma 3) *
      (modelCoalescenceProb μ X N) ^ 1) atTop (𝓝 (1 / 4)) := by
    simpa only [hcoef, pow_one, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] using
      hc_lim.const_mul (1 / 2 : ℝ)
  have hne : (3 / 8 : ℝ) = 1 / 4 := tendsto_nhds_unique h3_lim (heq.symm.tendsto_nhds hrhs)
  norm_num at hne

end Counterexamples

end Papers.arxiv_2106_10939
