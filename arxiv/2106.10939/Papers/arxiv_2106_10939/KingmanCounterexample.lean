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

public import Papers.arxiv_2106_10939.KingmanBoundary

import PaperLib.Probability.Moments.LaplaceMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Counterexample to Unrepaired Theorem 1(ii) at $\alpha = 2$ with Finite Second Moment

This module constructs the explicit counterexample showing that at $\alpha = 2$ with
$\mathbb{E}[X^2] < \infty$ (so $\ell^*(\infty) < \infty$), the formula
$c_N \sim 2\ell^*(N)/(\mu^2 N)$ of Theorem 1(ii) (`main.tex:427-432`) fails.

## Main declarations

* `Papers.arxiv_2106_10939.exists_counterexample_theorem1_ii_finite_second_moment`.

## Source correspondence

* `main.tex` (`arXiv:2106.10939v2`), Section 2, Theorem 1(ii),
  lines 427–432.

## Formalization notes

Documents the counterexample $\mathbb{P}(X > x) = x^{-2}(1 + \log x)^{-2}$ ($x \ge 1$); see
`Papers/arxiv_2106_10939/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2106_10939

open scoped ENNReal NNReal Topology Asymptotics
open MeasureTheory ProbabilityTheory Filter Set Asymptotics

section Counterexample

open MeasureTheory Filter

/-- **Counterexample to unrepaired Theorem 1(ii) (`\label{main}` (ii))**: when
$\mathbb{P}(X > x) = x^{-2} (1 + \log x)^{-2}$ for $x \ge 1$ ($1$ for $x < 1$), we have
`HasRegularTail μ X 2 ℓ` with $\ell(x) = (1 + \log x)^{-2}$ ($x \ge 1$), $\ell^*(x) \to 1$,
$\mathbb{E}[X^2] = 3 < \infty$, and $c_N \sim 3 / (\mu^2 N)$, so
$c_N \not\sim 2 \ell^*(N) / (\mu^2 N)$. -/
theorem exists_counterexample_theorem1_ii_finite_second_moment :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → ℝ) (ℓ : ℝ → ℝ),
      IsIIDPosSeq μ X ∧
      HasRegularTail μ X 2 ℓ ∧
      LocallyIntegrableOn ℓ (Ici 1) volume ∧
      Integrable (fun ω ↦ (X 0 ω) ^ 2) μ ∧
      secondMomentX μ X = 3 ∧
      Tendsto (logIntegralStar ℓ) atTop (𝓝 1) ∧
      ¬ ((fun N : ℕ ↦ modelCoalescenceProb μ X N) ~[atTop]
          (fun N : ℕ ↦ 2 * logIntegralStar ℓ (N : ℝ) / (meanX μ X ^ 2 * (N : ℝ)))) := by
  let ℓ : ℝ → ℝ := fun x ↦ if 1 ≤ x then (1 + Real.log x) ^ (-2 : ℝ) else 1
  let G : ℝ → ℝ := fun x ↦ x ^ (-2 : ℝ) * (1 + Real.log x) ^ (-2 : ℝ)
  let g : ℝ → ℝ := fun x ↦
    2 * x ^ (-3 : ℝ) * (1 + Real.log x) ^ (-2 : ℝ) +
      2 * x ^ (-3 : ℝ) * (1 + Real.log x) ^ (-3 : ℝ)
  let f : ℝ → ℝ := fun x ↦ if 1 ≤ x then g x else 0
  have hlog_ge : ∀ {x : ℝ}, 1 ≤ x → 1 ≤ 1 + Real.log x :=
    fun hx ↦ by linarith [Real.log_one ▸ Real.log_le_log zero_lt_one hx]
  have hℓ_pos : ∀ x : ℝ, 0 < ℓ x := fun x ↦ by
    dsimp only [ℓ]; split_ifs with h
    exacts [Real.rpow_pos_of_pos (zero_lt_one.trans_le (hlog_ge h)) _, zero_lt_one]
  have hℓ_meas : Measurable ℓ := Measurable.ite measurableSet_Ici
    ((measurable_const.add Real.measurable_log).pow_const _) measurable_const
  have hlp : ∀ p : ℝ, ContinuousOn (fun x : ℝ ↦ (1 + Real.log x) ^ p) (Ici 1) := fun p ↦
    (continuousOn_const.add (continuousOn_id.log fun _ (hx : 1 ≤ _) ↦
      (zero_lt_one.trans_le hx).ne')).rpow_const fun _ hx ↦
      Or.inl (zero_lt_one.trans_le (hlog_ge hx)).ne'
  have hg_cont : ContinuousOn g (Ici 1) :=
    have hxp : ∀ p : ℝ, ContinuousOn (fun x : ℝ ↦ x ^ p) (Ici 1) := fun p ↦
      continuousOn_id.rpow_const fun _ (hx : 1 ≤ _) ↦ Or.inl (zero_lt_one.trans_le hx).ne'
    ((continuousOn_const.mul (hxp _)).mul (hlp _)).add
      ((continuousOn_const.mul (hxp _)).mul (hlp _))
  have hℓ_loc : LocallyIntegrableOn ℓ (Ici 1) volume := ((hlp (-2)).congr fun x (hx : 1 ≤ x) ↦ by
    dsimp only [ℓ]; simp only [hx, ↓reduceIte]).locallyIntegrableOn measurableSet_Ici
  have hlog1_top : Tendsto (fun x : ℝ ↦ 1 + Real.log x) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one) Real.tendsto_log_atTop
  have hℓ_sv : IsSlowlyVarying ℓ := ⟨Eventually.of_forall hℓ_pos, fun c hc ↦ by
    have hdiv0 : Tendsto (fun x : ℝ ↦ 1 + Real.log c / (1 + Real.log x)) atTop (𝓝 1) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog1_top)
    have hbase : Tendsto (fun x : ℝ ↦ (1 + Real.log (c * x)) / (1 + Real.log x)) atTop (𝓝 1) :=
      hdiv0.congr' (((eventually_gt_atTop (0 : ℝ)).and
        (hlog1_top.eventually (eventually_ne_atTop 0))).mono fun x ⟨hx0, hlx⟩ ↦ by
          dsimp only; rw [Real.log_mul hc.ne' hx0.ne',
            show 1 + (Real.log c + Real.log x) = (1 + Real.log x) + Real.log c by ring,
            add_div, div_self hlx])
    have hrpow := hbase.rpow_const (p := (-2 : ℝ)) (Or.inl one_ne_zero); rw [Real.one_rpow] at hrpow
    refine hrpow.congr' ((eventually_ge_atTop (max 1 c⁻¹)).mono fun x hx ↦ ?_)
    have hx1 : 1 ≤ x := (le_max_left 1 c⁻¹).trans hx
    have hcx1 : 1 ≤ c * x :=
      mul_comm x c ▸ (inv_le_iff_one_le_mul₀ hc).mp ((le_max_right 1 c⁻¹).trans hx)
    dsimp only [ℓ]; simp only [hcx1, hx1, ↓reduceIte]
    exact Real.div_rpow (zero_lt_one.trans_le (hlog_ge hcx1)).le
      (zero_lt_one.trans_le (hlog_ge hx1)).le (-2)⟩
  have hf_meas : Measurable f := Measurable.ite measurableSet_Ici
    (((measurable_const.mul (measurable_id.pow_const _)).mul ((measurable_const.add
      Real.measurable_log).pow_const _)).add ((measurable_const.mul (measurable_id.pow_const _)).mul
      ((measurable_const.add Real.measurable_log).pow_const _))) measurable_const
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    dsimp only [f, g]; split_ifs with hx
    · have := zero_lt_one.trans_le hx; have := zero_lt_one.trans_le (hlog_ge hx); positivity
    · exact le_rfl
  have hderiv_G : ∀ t ∈ Ici (1 : ℝ), HasDerivAt (fun s : ℝ ↦ -G s) (g t) t := fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (-2 : ℝ)) ((-2) * t ^ (-3 : ℝ)) t := by
      simpa only [show (-2 : ℝ) - 1 = -3 by norm_num, one_mul] using
        Real.hasDerivAt_rpow_const (x := t) (p := (-2 : ℝ)) (Or.inl ht0.ne')
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 + Real.log s) ^ (-2 : ℝ))
        ((-2) * (1 + Real.log t) ^ (-3 : ℝ) * t⁻¹) t := by
      simpa only [show (-2 : ℝ) - 1 = -3 by norm_num, zero_add, mul_comm, mul_assoc] using
        (((Real.hasDerivAt_log ht0.ne').const_add (1 : ℝ)).rpow_const
          (Or.inl (zero_lt_one.trans_le (hlog_ge ht)).ne') :
          HasDerivAt (fun s : ℝ ↦ (1 + Real.log s) ^ (-2 : ℝ)) _ t)
    have ht3 : t ^ (-3 : ℝ) = t ^ (-2 : ℝ) * t⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
    convert (hd1.mul hd2).neg using 1; dsimp only [g]; rw [ht3]; ring
  have hf_cont : ContinuousOn f (Ici 1) := hg_cont.congr fun t (ht : 1 ≤ t) ↦ by
    dsimp only [f]; simp only [ht, ↓reduceIte]
  have hint_f_Ioi : ∀ a ≥ (1 : ℝ), IntegrableOn f (Ioi a) volume ∧ ∫ t in Ioi a, f t = G a :=
    fun a ha ↦ by
    have hsub : ∀ b ≥ a, ∫ t in a..b, f t = G a - G b := fun b hb ↦ by
      rw [intervalIntegral.integral_congr (g := g) fun t ht_u ↦ by
          rw [uIcc_of_le hb] at ht_u; dsimp only [f]; simp only [ha.trans ht_u.1, ↓reduceIte],
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht_u ↦ hderiv_G t (by rw [uIcc_of_le hb] at ht_u; exact ha.trans ht_u.1))
          (hg_cont.mono fun t ht_u ↦ by
            rw [uIcc_of_le hb] at ht_u; exact ha.trans ht_u.1).intervalIntegrable]; ring
    have hint_on : IntegrableOn f (Ioi a) volume :=
      integrableOn_Ioi_of_intervalIntegral_norm_bounded (I := G a) (a := a)
        (b := id) (l := atTop) (fun b ↦ if hab : a ≤ b then
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp ((hf_cont.mono fun t ht_u ↦ by
            rw [uIcc_of_le hab] at ht_u; exact ha.trans ht_u.1).intervalIntegrable)
          else by rw [id_eq, Ioc_eq_empty_of_le (not_le.mp hab).le]; exact integrableOn_empty)
        tendsto_id ((eventually_ge_atTop a).mono fun b hb ↦ by
          rw [intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (hf_nn t),
            id_eq, hsub b hb]
          have : 0 ≤ G b := mul_nonneg (Real.rpow_nonneg (by linarith) _)
            (Real.rpow_nonneg (by linarith [hlog_ge (ha.trans hb)]) _); linarith)
    have hG_zero : Tendsto G atTop (𝓝 0) := squeeze_zero'
      ((eventually_ge_atTop (1 : ℝ)).mono fun b hb ↦ mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (by linarith [hlog_ge hb]) _))
      ((eventually_ge_atTop (1 : ℝ)).mono fun b hb ↦ by
        have h1 : (1 + Real.log b) ^ (-2 : ℝ) ≤ 1 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith [hlog_ge hb]),
            Real.rpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (hlog_ge hb))
        simpa only [G, mul_one] using mul_le_mul_of_nonneg_left h1
          (Real.rpow_nonneg (by linarith) _)) (tendsto_rpow_neg_atTop two_pos)
    exact ⟨hint_on, tendsto_nhds_unique ((intervalIntegral_tendsto_integral_Ioi a hint_on
      tendsto_id).congr' ((eventually_ge_atTop a).mono hsub))
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hG_zero)⟩
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hν_Iic1 : ν (Iic 1) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero_iff measurableSet_Iic hf_meas.ennreal_ofReal]
    refine ae_iff.mpr (measure_mono_null (t := {1}) (fun x hx ↦ ?_) Real.volume_singleton)
    simp only [mem_ofPred_eq, not_imp] at hx; rw [mem_singleton_iff]; by_contra hne; apply hx.2
    dsimp only [f]; simp only [(lt_of_le_of_ne hx.1 hne).not_ge, ↓reduceIte, ENNReal.ofReal_zero]
  have hν_Ioi : ∀ x ≥ (1 : ℝ), ν (Ioi x) = ENNReal.ofReal (G x) := fun x hx ↦ by
    rw [withDensity_apply _ measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal
      (hint_f_Ioi x hx).1 (Eventually.of_forall hf_nn), (hint_f_Ioi x hx).2]
  have hprob_ν : IsProbabilityMeasure ν := ⟨by
    rw [← Iic_union_Ioi (a := (1 : ℝ)), measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      hν_Iic1, hν_Ioi 1 le_rfl, show G 1 = 1 by simp [G], zero_add, ENNReal.ofReal_one]⟩
  have hν_tail : ∀ x ≥ (1 : ℝ), ν.real (Ioi x) = G x := fun x hx ↦ by
    rw [Measure.real_def, hν_Ioi x hx, ENNReal.toReal_ofReal (mul_nonneg
      (Real.rpow_nonneg (zero_lt_one.trans_le hx).le _)
      (Real.rpow_nonneg (zero_lt_one.trans_le (hlog_ge hx)).le _))]
  have hν_pos : ∀ᵐ x ∂ν, 0 < x := by
    rw [ae_iff, show {x : ℝ | ¬ 0 < x} = Iic 0 by ext x; simp]
    exact measure_mono_null (Iic_subset_Iic.mpr zero_le_one) hν_Iic1
  let Ω := ℕ → ℝ; let μ := canonicalIIDMeasure ν; let X := canonicalIIDSeq
  have hX := isIIDPosSeq_canonicalIID hν_pos; have hlaw := lawX_canonicalIID ν
  have ht : HasRegularTail μ X 2 ℓ := ⟨hℓ_meas, fun x _ ↦ hℓ_pos x, hℓ_sv,
    EventuallyEq.isEquivalent ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
      have heq : μ.real {ω | x < X 0 ω} = ν.real (Ioi x) := by
        rw [← hlaw, lawX_def, Measure.real_def, Measure.real_def,
          Measure.map_apply (hX.measurable 0) measurableSet_Ioi]; rfl
      dsimp only; rw [heq, hν_tail x hx]; dsimp only [G, ℓ]; simp only [hx, ↓reduceIte])⟩
  have hstar_eq : ∀ x ≥ (1 : ℝ), logIntegralStar ℓ x = 1 - (1 + Real.log x) ^ (-1 : ℝ) :=
    fun x hx ↦ by
    have hl_div : ContinuousOn (fun t : ℝ ↦ ℓ t / t) (Ici 1) :=
      ((hlp (-2)).div continuousOn_id fun _ (ht1 : 1 ≤ _) ↦
        (zero_lt_one.trans_le ht1).ne').congr fun _ (ht1 : 1 ≤ _) ↦ by
          dsimp only [ℓ, Pi.div_apply, id_eq]; simp only [ht1, ↓reduceIte]
    have hdH : ∀ t ∈ uIcc (1 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ -(1 + Real.log s) ^ (-1 : ℝ)) (ℓ t / t) t := fun t ht_u ↦ by
      rw [uIcc_of_le hx] at ht_u
      convert (((Real.hasDerivAt_log (zero_lt_one.trans_le ht_u.1).ne').const_add
        (1 : ℝ)).rpow_const (Or.inl (zero_lt_one.trans_le (hlog_ge ht_u.1)).ne') :
        HasDerivAt (fun s : ℝ ↦ (1 + Real.log s) ^ (-1 : ℝ)) _ t).neg using 1
      dsimp only [ℓ]
      simp only [ht_u.1, ↓reduceIte, show (-1 : ℝ) - 1 = -2 by norm_num, div_eq_mul_inv]; ring
    rw [logIntegralStar_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hdH
      ((hl_div.mono fun _ ht_u ↦ (uIcc_of_le hx ▸ ht_u).1).intervalIntegrable)]; simp; ring
  have hstar_aux : Tendsto (fun x : ℝ ↦ 1 - (1 + Real.log x) ^ (-1 : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_rpow_neg_atTop zero_lt_one).comp hlog1_top)
  have hstar_lim : Tendsto (logIntegralStar ℓ) atTop (𝓝 1) :=
    hstar_aux.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ (hstar_eq x hx).symm)
  have hneg_ν : ν (Iio 0) = 0 :=
    measure_mono_null (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr zero_le_one)) hν_Iic1
  have hIic_formula : ∀ T ≥ (1 : ℝ), ∫ x in Iic T, x ^ 2 ∂ν =
      1 + 2 * (1 - (1 + Real.log T) ^ (-1 : ℝ)) - (1 + Real.log T) ^ (-2 : ℝ) := fun T hT ↦ by
    have hint_m := intervalIntegrable_two_mul_tail ν
    have h01 : ∫ t in (0 : ℝ)..1, 2 * t * ν.real (Ioi t) = 1 := by
      rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ 2 * t) fun t ht_mem ↦ by
          rw [uIcc_of_le zero_le_one] at ht_mem
          have hν1 : ν.real (Ioi t) = 1 := by
            rw [Measure.real_def, ← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
              measure_mono_null (Iic_subset_Iic.mpr ht_mem.2) hν_Iic1, measure_univ, tsub_zero,
              ENNReal.toReal_one]
          rw [hν1, mul_one], intervalIntegral.integral_const_mul, integral_id]; norm_num
    have h1T : ∫ t in (1 : ℝ)..T, 2 * t * ν.real (Ioi t) = 2 * logIntegralStar ℓ T := by
      rw [logIntegralStar_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht_mem ↦ ?_
      rw [uIcc_of_le hT] at ht_mem; have ht0 : 0 < t := zero_lt_one.trans_le ht_mem.1
      rw [hν_tail t ht_mem.1]; dsimp only [G, ℓ]
      simp only [ht_mem.1, ↓reduceIte, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg ht0.le, Real.rpow_natCast]; field_simp [ht0.ne']
    have hT2 : T ^ 2 * ν.real (Ioi T) = (1 + Real.log T) ^ (-2 : ℝ) := by
      rw [hν_tail T hT]; dsimp only [G]; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (zero_lt_one.trans_le hT).le, Real.rpow_natCast,
        ← mul_assoc, mul_inv_cancel₀ (pow_pos (zero_lt_one.trans_le hT) 2).ne', one_mul]
    rw [setIntegral_Iic_sq_eq hneg_ν (zero_le_one.trans hT),
      ← intervalIntegral.integral_add_adjacent_intervals (hint_m 0 1) (hint_m 1 T),
      h01, h1T, hstar_eq T hT, hT2]
  have hsq_ν : Integrable (fun x : ℝ ↦ x ^ 2) ν :=
    integrable_sq_of_bound_Iic hneg_ν (B := 3) fun n ↦ by
      by_cases hn1 : 1 ≤ n
      · rw [hIic_formula n (by exact_mod_cast hn1)]
        have := Real.rpow_nonneg (by positivity : 0 ≤ 1 + Real.log (n : ℝ)) (-1 : ℝ)
        have := Real.rpow_nonneg (by positivity : 0 ≤ 1 + Real.log (n : ℝ)) (-2 : ℝ); linarith
      · rw [show n = 0 by omega, Nat.cast_zero, Measure.restrict_eq_zero.mpr
          (measure_mono_null (Iic_subset_Iic.mpr zero_le_one) hν_Iic1), integral_zero_measure]
        norm_num
  have hsq : Integrable (fun ω ↦ (X 0 ω) ^ 2) μ :=
    (integrable_sq_lawX_iff hX).mpr (by rw [hlaw]; exact hsq_ν)
  have hm2_eq : secondMomentX μ X = 3 := by
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫ x in Iic (n : ℝ), x ^ 2 ∂ν) atTop (𝓝 (∫ x, x ^ 2 ∂ν)) :=
      (tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ x ^ 2)
        (fun n ↦ ((continuous_pow 2).measurable.indicator measurableSet_Iic).aestronglyMeasurable)
        hsq_ν (fun n ↦ Eventually.of_forall fun x ↦ by
          by_cases hm : x ≤ (n : ℝ)
          · rw [Set.indicator_of_mem (mem_Iic.mpr hm), Real.norm_of_nonneg (sq_nonneg _)]
          · rw [Set.indicator_of_notMem hm, norm_zero]; exact sq_nonneg _)
        (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈x⌉₊).mono
          fun n hn ↦ by dsimp only; rw [Set.indicator_of_mem (mem_Iic.mpr ((Nat.le_ceil x).trans
            (Nat.cast_le.mpr hn)))]))).congr fun n ↦ integral_indicator measurableSet_Iic
    have hlim3_aux : Tendsto (fun n : ℕ ↦
        1 + 2 * (1 - (1 + Real.log (n : ℝ)) ^ (-1 : ℝ)) - (1 + Real.log (n : ℝ)) ^ (-2 : ℝ))
        atTop (𝓝 3) := by
      simpa only [Function.comp_def, sub_zero, mul_one,
          show (1 : ℝ) + 2 = 3 by norm_num] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add (((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_rpow_neg_atTop zero_lt_one).comp (hlog1_top.comp
            tendsto_natCast_atTop_atTop))).const_mul 2)).sub ((tendsto_rpow_neg_atTop two_pos).comp
          (hlog1_top.comp tendsto_natCast_atTop_atTop))
    have hlim3 : Tendsto (fun n : ℕ ↦ ∫ x in Iic (n : ℝ), x ^ 2 ∂ν) atTop (𝓝 3) :=
      hlim3_aux.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦
        (hIic_formula n (by exact_mod_cast hn)).symm)
    rw [secondMomentX_def, integral_comp_X_zero hX (continuous_pow 2).measurable, hlaw,
      tendsto_nhds_unique hlim_int hlim3]
  refine ⟨Ω, inferInstance, μ, inferInstance, X, ℓ, hX, ht, hℓ_loc, hsq, hm2_eq, hstar_lim, ?_⟩
  intro heq
  have hμ_pos := hX.meanX_pos (hX.integrable_of_integrable_sq hsq)
  have h_ncN := hX.tendsto_mul_modelCoalescenceProb_of_integrable_sq hsq; rw [hm2_eq] at h_ncN
  have h_den : Tendsto (fun N : ℕ ↦ 2 * logIntegralStar ℓ (N : ℝ) / meanX μ X ^ 2) atTop
      (𝓝 (2 / meanX μ X ^ 2)) := by
    simpa only [mul_one, Function.comp_def] using
      ((hstar_lim.comp tendsto_natCast_atTop_atTop).const_mul 2).div_const (meanX μ X ^ 2)
  have h_rat1 := (isEquivalent_iff_tendsto_one ((eventually_ge_atTop (2 : ℕ)).mono fun N hN ↦
    div_ne_zero (mul_pos two_pos (logIntegralStar_pos (fun x _ ↦ hℓ_pos x) hℓ_loc
      (by exact_mod_cast (by omega : 1 < N)))).ne'
      (mul_ne_zero (sq_pos_of_pos hμ_pos).ne' (Nat.cast_ne_zero.mpr (by omega))))).mp heq
  have hdiv := h_ncN.div h_den (div_pos two_pos (sq_pos_of_pos hμ_pos)).ne'
  rw [div_div_div_cancel_right₀ (sq_pos_of_pos hμ_pos).ne'] at hdiv
  have h_rat32 : Tendsto ((fun N : ℕ ↦ modelCoalescenceProb μ X N) /
      fun N : ℕ ↦ 2 * logIntegralStar ℓ (N : ℝ) / (meanX μ X ^ 2 * (N : ℝ)))
      atTop (𝓝 (3 / 2)) :=
    hdiv.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun N hN ↦ by
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Pi.div_apply, μ, X]; field_simp [hN0, hμ_pos.ne'])
  have h132 : (1 : ℝ) = 3 / 2 := tendsto_nhds_unique h_rat1 h_rat32; norm_num at h132

end Counterexample


end Papers.arxiv_2106_10939
