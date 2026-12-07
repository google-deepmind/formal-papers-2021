module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06355.StationaryTFactorSzego

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Stationary Stochastic Signals, Repaired Corollary 4, and Refutations for `arXiv:2104.06355v1`

This module completes Section 4.2 (stationary Gaussian signals in white noise) of M. V. Burnashev,
*"On Minimax Detection of Gaussian Stochastic Sequences and Gaussian Stationary Signals"*
(`arXiv:2104.06355v1`):

* **Bound-free Szegő KL convergence and Assumptions III--VI**:
  `tendsto_two_mul_klDivOne_one_add_realToeplitzSymbol`,
  `assumptionIII_singleton_realToeplitzSymbol`, `assumptionIV_realToeplitzSymbol_of_bounds`,
  `assumptionV_singleton`, `assumptionVI_of_nonneg`, and
  `assumptionIII_of_assumptionV_totallyBounded`.
* **Repaired `repairedStationaryClass` (Eq. (97)) and convexity (Remark 4)**:
  `repairedStationaryClass` with lower bound `c ≤ stationaryFFactor fS fK` and
  `convex_repairedStationaryClass` via concavity of `Real.log` on `(0, ∞)`.
* **Unconditional Repaired Corollary 4 (Eq. (98))**:
  `repaired_corollary_4_totallyBounded`, `repaired_corollary_4_finite`, and
  `repaired_corollary_4_singleton`, proving `SignalLRTRateClass` and `SignalMinimaxRateClass`
  without Toeplitz commutativity or pointwise upper/lower spectral bounds via
  `repaired_corollary_2` and `StationaryTFactorSzego`.
* **Refutations**:
  * `corollary_4_literal_le_refuted`: `f_S ≡ 2, f_K ≡ 1/2` satisfies literal Eq. (97)
    (`stationaryFFactor < 0`), `AssumptionV`, and `AssumptionVI` yet breaks
    `SignalMinimaxRateClass` and `SignalLRTRateClass`.
  * `stationary_literal_sublevel_not_convex`: even piecewise-constant symbols on `[-π, π]` show
    non-convexity of literal `stationaryFFactor f_S f_K ≤ 0`.
  * `assumptionV_to_assumptionIII_uniform_refuted`: `f_n(ω) = 2 + cos(max n 1 * ω)` satisfies
    `AssumptionV` with limit `∫ klScalarDiv (3 + cos ω) dω`, yet `T_n(f_n) = 2 I_n` has
    `n⁻¹ · 2 D(I_n || I_n + T_n(f_n)) = klScalarDiv 3 ≠ (2π)⁻¹ ∫ klScalarDiv (3 + cos ω) dω`.

## Source correspondence

* `main.tex`, Section 4.2 (Eqs. (93)–(98), `main.tex:1400-1509`, Corollary 4, Remark 4).

## Formalization Notes

* Eqs. (93), (94), (96), and (103) omit `(2π)⁻¹` spectral normalization (Eq. (94) also omits `dω`;
  `main.tex:1405` prints `[\pi, \pi]`).
* Literal Eq. (97) reverses the sign (`f(S_n, K_n) ≤ o(1)` instead of `≥ -o(1)`), yielding
  a non-convex spectral set and invalidating literal Corollary 4 even on commuting diagonal
  Toeplitz covariances.
* Uniform `AssumptionV` over arbitrary `n`-dependent spectral densities does not imply
  `AssumptionIII` (`f_n(ω) = 2 + cos(nω)` gives `T_n(f_n) = 2 I_n`), whereas fixed, finite, or
  `L¹`-totally-bounded spectral families satisfy Repaired Corollary 4 unconditionally without
  commutativity or boundedness assumptions.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

/-! ### 1. Szegő KL convergence and Assumptions III--VI for Toeplitz symbols -/

private lemma klScalarDiv_pos_st {c : ℝ} (hc : 0 < c) (hne : c ≠ 1) : 0 < klScalarDiv c :=
  lt_of_le_of_ne (klScalarDiv_nonneg hc) (fun h ↦ hne ((klScalarDiv_eq_zero_iff hc).mp h.symm))

private lemma klScalarDiv_mono_ge_one {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    klScalarDiv x ≤ klScalarDiv y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have hl := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
  rw [Real.log_div hx0.ne' hy0.ne'] at hl
  have hdiff_sub : 1 - x / y = (y - x) / y := by field_simp [hy0.ne']
  have hinv_diff : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp [hx0.ne', hy0.ne']
  have hcmp : (y - x) / (x * y) ≤ (y - x) / y :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy0 (le_mul_of_one_le_left hy0.le hx)
  rw [klScalarDiv_def, klScalarDiv_def]
  linarith

private lemma continuousOn_klScalarDiv_Icc {a b : ℝ} (ha : 0 < a) :
    ContinuousOn klScalarDiv (Set.Icc a b) := by
  intro x hx
  have hx0 : x ≠ 0 := (ha.trans_le hx.1).ne'
  rw [show klScalarDiv = fun t : ℝ ↦ Real.log t + t⁻¹ - 1 from funext klScalarDiv_def]
  exact (((Real.continuousAt_log hx0).add (continuousAt_inv₀ hx0)).sub
    continuousAt_const).continuousWithinAt

private lemma integrableOn_klScalarDiv_one_add {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hf_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f ω) :
    IntegrableOn (fun ω ↦ klScalarDiv (f ω + 1)) (Set.Icc (-Real.pi) Real.pi) volume := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ klScalarDiv (f ω + 1))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
    have hfn : (fun ω ↦ klScalarDiv (f ω + 1)) =
        fun ω ↦ Real.log (f ω + 1) + (f ω + 1)⁻¹ - 1 :=
      funext fun ω ↦ klScalarDiv_def _
    have hf1 : AEMeasurable (fun ω ↦ f ω + 1) (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      hf.aemeasurable.add aemeasurable_const
    rw [hfn]
    exact AEMeasurable.aestronglyMeasurable
      (((Real.measurable_log.comp_aemeasurable hf1).add hf1.inv).sub aemeasurable_const)
  refine hf.mono' hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
  have hf0 := hf_nn ω hω
  have hpos : 0 < f ω + 1 := by linarith
  have hnn : 0 ≤ klScalarDiv (f ω + 1) := klScalarDiv_nonneg hpos
  have hlog : Real.log (f ω + 1) ≤ f ω := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hinv : (f ω + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hle : klScalarDiv (f ω + 1) ≤ f ω := by
    rw [klScalarDiv_def]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

private lemma integral_klScalarDiv_one_add_pos_of_posDef {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hf_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f ω)
    (hpos1 : (Matrix.realToeplitzSymbol 1 f).PosDef) :
    0 < ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f ω + 1) := by
  let x : Fin 1 → ℝ := fun _ ↦ 1
  have hx0 : x ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hquad : 0 < (Matrix.realToeplitzSymbol 1 f) 0 0 := by
    have hp := ((Matrix.posDef_iff_dotProduct_mulVec).mp hpos1).2 hx0
    simpa [x, Matrix.mulVec, dotProduct] using hp
  have hmat00 : (Matrix.realToeplitzSymbol 1 f) 0 0 =
      (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, f ω := by
    rw [Matrix.realToeplitzSymbol_apply]
    simp only [Fin.val_zero, Nat.cast_zero, sub_self, zero_mul, Real.cos_zero, mul_one,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hmat00] at hquad
  have hf_int_pos : 0 < ∫ ω in Set.Icc (-Real.pi) Real.pi, f ω :=
    pos_of_mul_pos_right hquad (inv_nonneg.mpr Real.two_pi_pos.le)
  have hkl_int := integrableOn_klScalarDiv_one_add hf hf_nn
  have hkl_nn : 0 ≤ ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f ω + 1) :=
    setIntegral_nonneg measurableSet_Icc fun ω hω ↦ klScalarDiv_nonneg (by linarith [hf_nn ω hω])
  refine lt_of_le_of_ne hkl_nn fun hzero ↦ ?_
  have hae_kl : ∀ᵐ ω ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      klScalarDiv (f ω + 1) = 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hkl_int).mp hzero.symm
    exact ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦
      klScalarDiv_nonneg (by linarith [hf_nn ω hω])
  have hae_f : ∀ᵐ ω ∂(volume.restrict (Set.Icc (-Real.pi) Real.pi)), f ω = 0 := by
    filter_upwards [hae_kl, ae_restrict_mem measurableSet_Icc] with ω hkl_ω hω
    have hpos : 0 < f ω + 1 := by linarith [hf_nn ω hω]
    linarith [(klScalarDiv_eq_zero_iff hpos).mp hkl_ω]
  have hf_zero : ∫ ω in Set.Icc (-Real.pi) Real.pi, f ω = 0 := by
    rw [integral_congr_ae hae_f]; simp
  linarith

private theorem tendsto_two_mul_klDivOne_one_add_realToeplitzSymbol_of_bounds {f : ℝ → ℝ} {M : ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (heven : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f (-ω) = f ω)
    (hbnd : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f ω ∈ Set.Icc 0 M) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n f)))
      atTop (𝓝 ((2 * Real.pi)⁻¹ *
        ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f ω + 1))) := by
  let f1 : ℝ → ℝ := fun ω ↦ 1 + f ω
  have hf1_int : IntegrableOn f1 (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add hf
  have heven1 : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f1 (-ω) = f1 ω := fun ω hω ↦ by
    dsimp only [f1]; rw [heven ω hω]
  have hbnd1 : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f1 ω ∈ Set.Icc 1 (1 + M) :=
    fun ω hω ↦ ⟨by linarith [(hbnd ω hω).1], by linarith [(hbnd ω hω).2]⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have h1M : (1 : ℝ) ≤ 1 + M := (hbnd1 0 h0).1.trans (hbnd1 0 h0).2
  have havg := tendsto_avg_eigenvalues_realToeplitzSymbol h1M hf1_int heven1 hbnd1
    (continuousOn_klScalarDiv_Icc one_pos)
  have hlim_eq :
      (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f1 ω) =
        (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f ω + 1) := by
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ by dsimp only [f1]; rw [add_comm]
  rw [hlim_eq] at havg
  refine havg.congr fun n ↦ ?_
  have h1f_eq : 1 + Matrix.realToeplitzSymbol n f = Matrix.realToeplitzSymbol n f1 :=
    realToeplitzSymbol_one_add n hf
  have hpd := posDef_realToeplitzSymbol_of_bounds one_pos hf1_int hbnd1 (n := n)
  have hkl : 2 * klDivOne (1 + Matrix.realToeplitzSymbol n f) =
      ∑ i : Fin n, klScalarDiv (hpd.1.eigenvalues i) := by
    rw [h1f_eq, klDivOne_eq_sum_eigenvalues hpd]
    ring
  rw [hkl]

/-- Bound-free Szegő convergence of normalized `2 * klDivOne (1 + T_n(f))` for any nonnegative
even integrable symbol `f : ℝ → ℝ` on `[-π, π]`. -/
theorem tendsto_two_mul_klDivOne_one_add_realToeplitzSymbol {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (heven : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f (-ω) = f ω)
    (hf_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f ω) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n f)))
      atTop (𝓝 ((2 * Real.pi)⁻¹ *
        ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f ω + 1))) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let ft : ℕ → ℝ → ℝ := fun M ω ↦ min (f ω) (M : ℝ)
  have hft_int (M : ℕ) : IntegrableOn (ft M) (Set.Icc (-Real.pi) Real.pi) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
    refine Integrable.of_bound
      (AEMeasurable.aestronglyMeasurable (hf.aemeasurable.min aemeasurable_const)) (M : ℝ) ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf_nn ω hω) (Nat.cast_nonneg M))]
    exact min_le_right _ _
  have hft_even (M : ℕ) : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, ft M (-ω) = ft M ω :=
    fun ω hω ↦ by dsimp only [ft]; rw [heven ω hω]
  have hft_bnd (M : ℕ) : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, ft M ω ∈ Set.Icc 0 (M : ℝ) :=
    fun ω hω ↦ ⟨le_min (hf_nn ω hω) (Nat.cast_nonneg M), min_le_right _ _⟩
  have hlim_M : Tendsto (fun M : ℕ ↦ Real.pi⁻¹ *
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |f ω - ft M ω|) atTop (𝓝 0) := by
    simpa using (tendsto_integral_sub_min_nat hf hf_nn).const_mul Real.pi⁻¹
  obtain ⟨M, hM_lt⟩ := eventually_atTop.mp
    (hlim_M.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_two_mul_klDivOne_one_add_realToeplitzSymbol_of_bounds (hft_int M) (hft_even M)
      (hft_bnd M)) (ε / 3) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 := abs_two_mul_klDivOne_realToeplitzSymbol_sub_le n hf hf_nn (hft_int M)
    fun ω hω ↦ (hft_bnd M ω hω).1
  have h2 := hN n hn
  rw [Real.dist_eq] at h2
  have h3_raw := abs_integral_klScalarDiv_sub_le (hft_int M) (fun ω hω ↦ (hft_bnd M ω hω).1)
    (integrableOn_klScalarDiv_one_add (hft_int M) fun ω hω ↦ (hft_bnd M ω hω).1)
    hf hf_nn (integrableOn_klScalarDiv_one_add hf hf_nn)
  have habs_sym : ∫ ω in Set.Icc (-Real.pi) Real.pi, |ft M ω - f ω| =
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |f ω - ft M ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ abs_sub_comm _ _
  rw [habs_sym] at h3_raw
  have h3 : |(2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (ft M ω + 1)) -
      (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f ω + 1))| < ε / 3 := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have hmul := mul_le_mul_of_nonneg_left h3_raw (inv_pos.mpr Real.two_pi_pos).le
    have hpi_le : (2 * Real.pi)⁻¹ * ((1 / 4 : ℝ) *
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |f ω - ft M ω|) ≤
        Real.pi⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f ω - ft M ω| := by
      have hint_nn : 0 ≤ ∫ ω in Set.Icc (-Real.pi) Real.pi, |f ω - ft M ω| :=
        integral_nonneg fun _ ↦ abs_nonneg _
      have hc_le : (2 * Real.pi)⁻¹ * (1 / 4 : ℝ) ≤ Real.pi⁻¹ := by
        rw [show (2 * Real.pi)⁻¹ * (1 / 4 : ℝ) = Real.pi⁻¹ * (1 / 8 : ℝ) by ring]
        exact mul_le_of_le_one_right (inv_nonneg.mpr Real.pi_pos.le) (by norm_num)
      linarith [mul_le_mul_of_nonneg_right hc_le hint_nn,
        show (2 * Real.pi)⁻¹ * ((1 / 4 : ℝ) *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |f ω - ft M ω|) =
          (2 * Real.pi)⁻¹ * (1 / 4 : ℝ) *
            ∫ ω in Set.Icc (-Real.pi) Real.pi, |f ω - ft M ω| by ring]
    have hM_lt' := hM_lt M le_rfl
    linarith
  have htri1 := abs_sub_le
    ((n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n f)))
    ((n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n (ft M))))
    ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f ω + 1))
  have htri2 := abs_sub_le
    ((n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n (ft M))))
    ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (ft M ω + 1))
    ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f ω + 1))
  have hM_lt' := hM_lt M le_rfl
  linarith [htri1, htri2, h1, hM_lt', h2, h3]

/-- For any nonnegative even integrable symbol `f` with positive-definite Toeplitz matrices,
`{T_n(f)}` satisfies `AssumptionIII` with limit `(2π)⁻¹ * ∫_{-π}^π klScalarDiv (f ω + 1) dω`. -/
theorem assumptionIII_singleton_realToeplitzSymbol {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (heven : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f (-ω) = f ω)
    (hf_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f ω)
    (hpos_mat : ∀ n, (Matrix.realToeplitzSymbol n f).PosDef) :
    AssumptionIII (fun (_ : Unit) n ↦ Matrix.realToeplitzSymbol n f)
      (fun _ ↦ (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f ω + 1)) := by
  have hL_pos : 0 < (2 * Real.pi)⁻¹ *
      ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f ω + 1) :=
    mul_pos (inv_pos.mpr Real.two_pi_pos)
      (integral_klScalarDiv_one_add_pos_of_posDef hf hf_nn (hpos_mat 1))
  have hlim := tendsto_two_mul_klDivOne_one_add_realToeplitzSymbol hf heven hf_nn
  rw [assumptionIII_def, assumptionI_iff]
  refine ⟨fun _ n ↦ hpos_mat n, fun _ ↦ hL_pos,
    fun _ n ↦ posDef_one_add_of_posSemidef (hpos_mat n).posSemidef, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨N, fun n hn _ hpd ↦ ?_⟩
  have hkl : ∑ i : Fin n, klScalarDiv (hpd.1.eigenvalues i) =
      2 * klDivOne (1 + Matrix.realToeplitzSymbol n f) := by
    rw [klDivOne_eq_sum_eigenvalues hpd]; ring
  rw [hkl]
  simpa [Real.dist_eq] using hN n hn

/-- `AssumptionIV` holds automatically for any family of Toeplitz symbol matrices whose
generating Toeplitz matrices are positive definite. -/
theorem assumptionIV_realToeplitzSymbol_of_bounds {𝒦 : ℕ → Set (ℝ → ℝ)}
    (hpos : ∀ n, ∀ f ∈ 𝒦 n, (Matrix.realToeplitzSymbol n f).PosDef) :
    AssumptionIV (fun n ↦ Matrix.realToeplitzSymbol n '' 𝒦 n) :=
  assumptionIV_of_posSemidef fun n _ ⟨f, hf, hEq⟩ ↦ hEq ▸ hpos n f hf

/-- `AssumptionV` holds for any singleton family `{f}` of nonnegative integrable symbols
with `0 < ∫_{-π}^π klScalarDiv (f ω + 1) dω`. -/
theorem assumptionV_singleton {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hf_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f ω)
    (hL_pos : 0 < ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f ω + 1)) :
    AssumptionV (fun (_ : Unit) (_ : ℕ) ↦ f)
      (fun _ ↦ ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f ω + 1)) := by
  have hhint := integrableOn_klScalarDiv_one_add hf hf_nn
  rw [assumptionV_def]
  refine ⟨fun _ ↦ hL_pos, fun _ _ ↦ hhint, fun ε hε ↦ ⟨0, fun _ _ _ ↦ ?_⟩⟩
  simpa [sub_self, abs_zero] using hε

/-- `AssumptionVI` (Eq. (94)) holds automatically for any family of nonnegative integrable
symbols on `[-π, π]` (with `δ = 1` and `C = 2π`). -/
theorem assumptionVI_of_nonneg {𝒦 : ℕ → Set (ℝ → ℝ)}
    (hf_int : ∀ n, ∀ f ∈ 𝒦 n, IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hf_nn : ∀ n, ∀ f ∈ 𝒦 n, ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f ω) :
    AssumptionVI 𝒦 := by
  rw [assumptionVI_def]
  refine ⟨(1 : ℝ), one_pos, 2 * Real.pi, by positivity, 0, fun n _ f hf ↦ ?_⟩
  have hint : IntegrableOn (fun ω ↦ |f ω / (f ω + 1)| ^ ((1 : ℝ) + (1 : ℝ)))
      (Set.Icc (-Real.pi) Real.pi) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
    have hmeas : AEStronglyMeasurable (fun ω ↦ |f ω / (f ω + 1)| ^ ((1 : ℝ) + (1 : ℝ)))
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := by
      have hae := (hf_int n f hf).aemeasurable
      exact ((continuous_abs.measurable.comp_aemeasurable
        (hae.div (hae.add aemeasurable_const))).pow_const
          ((1 : ℝ) + (1 : ℝ))).aestronglyMeasurable
    refine Integrable.of_bound hmeas 1 ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
    have hf0 := hf_nn n f hf ω hω
    have hden : 0 < f ω + 1 := by linarith
    have hle1 : |f ω / (f ω + 1)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hf0 hden.le), div_le_one hden]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) hle1 (by norm_num)
  have hc_int : ∫ _ω in Set.Icc (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  refine ⟨hint, (setIntegral_mono_on hint (integrableOn_const (C := (1 : ℝ))
    (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun ω hω ↦ ?_).trans_eq hc_int⟩
  have hf0 := hf_nn n f hf ω hω
  have hden : 0 < f ω + 1 := by linarith
  have hle1 : |f ω / (f ω + 1)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hf0 hden.le), div_le_one hden]; linarith
  exact Real.rpow_le_one (abs_nonneg _) hle1 (by norm_num)

/-- For any `Θ`-indexed family `f θ n` of nonnegative integrable symbols whose Toeplitz matrices
are positive definite and whose symbols form a uniformly `L¹`-totally-bounded family approximated by
nonnegative even densities, `AssumptionV f L` implies
`AssumptionIII (fun θ n ↦ Matrix.realToeplitzSymbol n (f θ n)) (fun θ ↦ (2 * Real.pi)⁻¹ * L θ)`. -/
theorem assumptionIII_of_assumptionV_totallyBounded {Θ : Type*}
    {f : Θ → ℕ → ℝ → ℝ} {L : Θ → ℝ}
    (hf_int : ∀ θ n, IntegrableOn (f θ n) (Set.Icc (-Real.pi) Real.pi) volume)
    (hf_nn : ∀ θ n, ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f θ n ω)
    (hpos_mat : ∀ θ n, (Matrix.realToeplitzSymbol n (f θ n)).PosDef)
    (htot : ∀ η > 0, ∃ F : Finset (ℝ → ℝ),
      (∀ g ∈ F, IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume ∧
        (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, g (-ω) = g ω) ∧
        (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ g ω)) ∧
      ∀ θ n, ∃ g ∈ F, ∫ ω in Set.Icc (-Real.pi) Real.pi, |f θ n ω - g ω| < η)
    (hV : AssumptionV f L) :
    AssumptionIII (fun θ n ↦ Matrix.realToeplitzSymbol n (f θ n))
      (fun θ ↦ (2 * Real.pi)⁻¹ * L θ) := by
  rw [assumptionV_def] at hV
  rcases hV with ⟨hL_pos, hkl_int, hV_unif⟩
  rw [assumptionIII_def, assumptionI_iff]
  refine ⟨hpos_mat, fun θ ↦ mul_pos (inv_pos.mpr Real.two_pi_pos) (hL_pos θ),
    fun θ n ↦ posDef_one_add_of_posSemidef (hpos_mat θ n).posSemidef, ?_⟩
  intro ε hε
  obtain ⟨F, hF_prop, hF_cov⟩ := htot (Real.pi * ε / 4) (by positivity)
  have hF_unif : ∀ (F' : Finset (ℝ → ℝ)),
      (∀ g ∈ F', IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume ∧
        (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, g (-ω) = g ω) ∧
        (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ g ω)) →
      ∃ N_F : ℕ, ∀ g ∈ F', ∀ n ≥ N_F,
        |(n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n g)) -
          (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (g ω + 1)| <
          ε / 4 := by
    classical
    intro F' hF'
    induction F' using Finset.induction_on with
    | empty => exact ⟨0, fun g hg ↦ False.elim (Finset.notMem_empty g hg)⟩
    | @insert g F' hg_notmem ih =>
      obtain ⟨N_rest, hN_rest⟩ := ih fun g' hg' ↦ hF' g' (Finset.mem_insert_of_mem hg')
      obtain ⟨hg_int, hg_even, hg_nn⟩ := hF' g (Finset.mem_insert_self g F')
      obtain ⟨N_g, hN_g⟩ := Metric.tendsto_atTop.mp
        (tendsto_two_mul_klDivOne_one_add_realToeplitzSymbol hg_int hg_even hg_nn)
        (ε / 4) (by linarith)
      refine ⟨max N_g N_rest, fun g' hg' n hn ↦ ?_⟩
      rcases Finset.mem_insert.mp hg' with rfl | hg'_in
      · simpa [Real.dist_eq] using hN_g n (le_trans (le_max_left _ _) hn)
      · exact hN_rest g' hg'_in n (le_trans (le_max_right _ _) hn)
  obtain ⟨N_F, hN_F⟩ := hF_unif F hF_prop
  obtain ⟨N_V, hN_V⟩ := hV_unif (2 * Real.pi * (ε / 4)) (by positivity)
  refine ⟨max N_F N_V, fun n hn θ hpd ↦ ?_⟩
  have hkl_sum : ∑ i : Fin n, klScalarDiv (hpd.1.eigenvalues i) =
      2 * klDivOne (1 + Matrix.realToeplitzSymbol n (f θ n)) := by
    rw [klDivOne_eq_sum_eigenvalues hpd]; ring
  rw [hkl_sum]
  obtain ⟨g, hgF, hfg_L1⟩ := hF_cov θ n
  obtain ⟨hg_int, _, hg_nn⟩ := hF_prop g hgF
  have h1 := abs_two_mul_klDivOne_realToeplitzSymbol_sub_le n (hf_int θ n) (hf_nn θ n)
    hg_int hg_nn
  have h1' : |(n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n (f θ n))) -
      (n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n g))| < ε / 4 := by
    have hm := mul_lt_mul_of_pos_left hfg_L1 (inv_pos.mpr Real.pi_pos)
    rw [show Real.pi⁻¹ * (Real.pi * ε / 4) = ε / 4 by field_simp [Real.pi_pos.ne']] at hm
    exact h1.trans_lt hm
  have h2 := hN_F g hgF n (le_trans (le_max_left _ _) hn)
  have h3_raw := abs_integral_klScalarDiv_sub_le (hf_int θ n) (hf_nn θ n) (hkl_int θ n)
    hg_int hg_nn (integrableOn_klScalarDiv_one_add hg_int hg_nn)
  have h3 : |(2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (g ω + 1)) -
      (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f θ n ω + 1))| ≤
      ε / 4 := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos), abs_sub_comm]
    have hmul := mul_le_mul_of_nonneg_left h3_raw (inv_pos.mpr Real.two_pi_pos).le
    have hm2 : (2 * Real.pi)⁻¹ * ((1 / 4 : ℝ) *
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |f θ n ω - g ω|) ≤ ε / 4 := by
      have hm := mul_le_mul_of_nonneg_left hfg_L1.le
        (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * (1 / 4 : ℝ))
      have hstep : (2 * Real.pi)⁻¹ * (1 / 4 : ℝ) * (Real.pi * ε / 4) ≤ ε / 4 := by
        have hpi : (2 * Real.pi)⁻¹ * (1 / 4 : ℝ) * (Real.pi * ε / 4) = ε / 32 := by
          field_simp [Real.pi_pos.ne']; ring
        linarith
      linarith
    linarith
  have h4_raw := hN_V n (le_trans (le_max_right _ _) hn) θ
  have h4 : |(2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f θ n ω + 1)) -
      (2 * Real.pi)⁻¹ * L θ| < ε / 4 := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have hm := mul_lt_mul_of_pos_left h4_raw (inv_pos.mpr Real.two_pi_pos)
    rwa [show (2 * Real.pi)⁻¹ * (2 * Real.pi * (ε / 4)) = ε / 4 by
      field_simp [Real.two_pi_pos.ne']] at hm
  have htri := abs_sub_le ((n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n (f θ n))))
    ((n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n g))) ((2 * Real.pi)⁻¹ * L θ)
  have htri2 := abs_sub_le ((n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n g)))
    ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (g ω + 1))
    ((2 * Real.pi)⁻¹ * L θ)
  have htri3 := abs_sub_le
    ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (g ω + 1))
    ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f θ n ω + 1))
    ((2 * Real.pi)⁻¹ * L θ)
  linarith

/-! ### 2. Repaired stationary compatibility class and convexity (`Remark 4`) -/

/-- Repaired stationary spectral compatibility class (Eq. (97) with `≥ c` in place of `≤`):
nonnegative even integrable densities on `[-π, π]` satisfying `c ≤ stationaryFFactor fS fK`.
Setting `c = 0` gives the core Zhang--Poor condition of Remark 4 (Eq. (103)). -/
def repairedStationaryClass (fS : ℝ → ℝ) (c : ℝ) : Set (ℝ → ℝ) :=
  { fK | IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume ∧
    (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK (-ω) = fK ω) ∧
    (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fK ω) ∧
    c ≤ stationaryFFactor fS fK }

theorem repairedStationaryClass_def (fS : ℝ → ℝ) (c : ℝ) :
    repairedStationaryClass fS c =
      { fK | IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume ∧
        (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK (-ω) = fK ω) ∧
        (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fK ω) ∧
        c ≤ stationaryFFactor fS fK } := by rfl

theorem mem_repairedStationaryClass_self {fS : ℝ → ℝ} {c : ℝ}
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS (-ω) = fS ω)
    (hfS_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS ω)
    (hc : c ≤ 0) :
    fS ∈ repairedStationaryClass fS c := by
  refine ⟨hfS, hevenS, hfS_nn, ?_⟩
  have hzero : stationaryFFactor fS fS = 0 := by
    rw [stationaryFFactor_def]; simp
  linarith

/-- **Convexity of `repairedStationaryClass` (`Remark 4`)**: for any nonnegative integrable symbol
`f_S`, `repairedStationaryClass fS c` is convex by concavity of `Real.log` on `(0, ∞)`. -/
theorem convex_repairedStationaryClass {fS : ℝ → ℝ} {c : ℝ}
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hfS_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS ω) :
    Convex ℝ (repairedStationaryClass fS c) := by
  intro f₁ ⟨hf₁, heven₁, hf₁_nn, hst₁⟩ f₂ ⟨hf₂, heven₂, hf₂_nn, hst₂⟩ a b ha hb hab
  let f : ℝ → ℝ := a • f₁ + b • f₂
  have hf_int : IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume :=
    (hf₁.smul a).add (hf₂.smul b)
  have heven_f : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f (-ω) = f ω := fun ω hω ↦ by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heven₁ ω hω, heven₂ ω hω]
  have hf_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f ω := fun ω hω ↦ by
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hf₁_nn ω hω)) (mul_nonneg hb (hf₂_nn ω hω))
  have hint₁ := integrableOn_log_stationary_arg hfS hfS_nn hf₁ hf₁_nn
  have hint₂ := integrableOn_log_stationary_arg hfS hfS_nn hf₂ hf₂_nn
  have hint_f := integrableOn_log_stationary_arg hfS hfS_nn hf_int hf_nn
  have hpt : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi,
      a * Real.log (1 + fS ω * (f₁ ω - fS ω) / (1 + fS ω) ^ 2) +
        b * Real.log (1 + fS ω * (f₂ ω - fS ω) / (1 + fS ω) ^ 2) ≤
      Real.log (1 + fS ω * (f ω - fS ω) / (1 + fS ω) ^ 2) := by
    intro ω hω
    have hS0 : 0 ≤ fS ω := hfS_nn ω hω
    have h1S : 1 + fS ω ≠ 0 := by linarith
    have harg_pos (v : ℝ) (hv : 0 ≤ v) : 0 < 1 + fS ω * (v - fS ω) / (1 + fS ω) ^ 2 := by
      have hid : 1 + fS ω * (v - fS ω) / (1 + fS ω) ^ 2 =
          (1 + 2 * fS ω + fS ω * v) / (1 + fS ω) ^ 2 := by field_simp [h1S]; ring
      rw [hid]; positivity
    have hx₁ : 0 < 1 + fS ω * (f₁ ω - fS ω) / (1 + fS ω) ^ 2 := harg_pos (f₁ ω) (hf₁_nn ω hω)
    have hx₂ : 0 < 1 + fS ω * (f₂ ω - fS ω) / (1 + fS ω) ^ 2 := harg_pos (f₂ ω) (hf₂_nn ω hω)
    have hconv := strictConcaveOn_log_Ioi.concaveOn.2 hx₁ hx₂ ha hb hab
    have hlin : a * (1 + fS ω * (f₁ ω - fS ω) / (1 + fS ω) ^ 2) +
        b * (1 + fS ω * (f₂ ω - fS ω) / (1 + fS ω) ^ 2) =
        1 + fS ω * (f ω - fS ω) / (1 + fS ω) ^ 2 := by
      have hf_pt : f ω = a * f₁ ω + b * f₂ ω := rfl
      rw [hf_pt]
      calc a * (1 + fS ω * (f₁ ω - fS ω) / (1 + fS ω) ^ 2) +
            b * (1 + fS ω * (f₂ ω - fS ω) / (1 + fS ω) ^ 2)
          = (a + b) + fS ω * ((a * f₁ ω + b * f₂ ω) - (a + b) * fS ω) / (1 + fS ω) ^ 2 := by
            ring
        _ = 1 + fS ω * (a * f₁ ω + b * f₂ ω - fS ω) / (1 + fS ω) ^ 2 := by rw [hab, one_mul]
    simpa only [smul_eq_mul, hlin] using hconv
  have hmono := setIntegral_mono_on ((hint₁.smul a).add (hint₂.smul b)) hint_f
    measurableSet_Icc hpt
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmono
  have hlhs_eq :
      ∫ ω in Set.Icc (-Real.pi) Real.pi,
        (a * Real.log (1 + fS ω * (f₁ ω - fS ω) / (1 + fS ω) ^ 2) +
          b * Real.log (1 + fS ω * (f₂ ω - fS ω) / (1 + fS ω) ^ 2)) =
      a * stationaryFFactor fS f₁ + b * stationaryFFactor fS f₂ := by
    have hsum :
        ∫ ω in Set.Icc (-Real.pi) Real.pi,
          (a * Real.log (1 + fS ω * (f₁ ω - fS ω) / (1 + fS ω) ^ 2) +
            b * Real.log (1 + fS ω * (f₂ ω - fS ω) / (1 + fS ω) ^ 2)) =
        (∫ ω in Set.Icc (-Real.pi) Real.pi,
            a * Real.log (1 + fS ω * (f₁ ω - fS ω) / (1 + fS ω) ^ 2)) +
          (∫ ω in Set.Icc (-Real.pi) Real.pi,
            b * Real.log (1 + fS ω * (f₂ ω - fS ω) / (1 + fS ω) ^ 2)) :=
      integral_add (hint₁.const_mul a) (hint₂.const_mul b)
    rw [hsum, integral_const_mul, integral_const_mul, ← stationaryFFactor_def,
      ← stationaryFFactor_def]
  rw [hlhs_eq, ← stationaryFFactor_def] at hmono
  refine ⟨hf_int, heven_f, hf_nn, ?_⟩
  calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    _ ≤ a * stationaryFFactor fS f₁ + b * stationaryFFactor fS f₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hst₁ ha) (mul_le_mul_of_nonneg_left hst₂ hb)
    _ ≤ stationaryFFactor fS f := hmono

/-! ### 3. Unconditional Repaired Corollary 4 (Eq. (98)) -/

/-- **Unconditional Repaired Corollary 4 (totally bounded spectral families)**:
Without assuming Toeplitz commutativity or upper/positive-lower spectral bounds, if `fS` is a
nonnegative even integrable density with positive-definite Toeplitz matrices, `𝒦 n` consists of
nonnegative integrable densities containing `fS` with positive-definite Toeplitz matrices,
uniform `L¹`-total-boundedness by nonnegative even densities, and
`stationaryFFactor fS fK ≥ -o(1)` uniformly over `fK ∈ 𝒦 n`, then `𝒮 n = T_n '' 𝒦 n` satisfies
both `SignalLRTRateClass` and `SignalMinimaxRateClass` (with `AssumptionIII` on `{T_n(fS)}`,
`AssumptionIV` on `𝒮`, and `AssumptionVI` on `𝒦`). -/
theorem repaired_corollary_4_totallyBounded {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {fS : ℝ → ℝ}
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS (-ω) = fS ω)
    (hfS_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS ω)
    {𝒦 : ℕ → Set (ℝ → ℝ)}
    (hmem : ∀ n, fS ∈ 𝒦 n)
    (hfK_int : ∀ n, ∀ f ∈ 𝒦 n, IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hfK_nn : ∀ n, ∀ f ∈ 𝒦 n, ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f ω)
    (hpos_mat : ∀ n, ∀ f ∈ 𝒦 n, (Matrix.realToeplitzSymbol n f).PosDef)
    (htot : ∀ η > 0, ∃ F : Finset (ℝ → ℝ),
      (∀ g ∈ F, IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume ∧
        (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, g (-ω) = g ω) ∧
        (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ g ω)) ∧
      ∀ n, ∀ f ∈ 𝒦 n, ∃ g ∈ F, ∫ ω in Set.Icc (-Real.pi) Real.pi, |f ω - g ω| < η)
    (hstat : ∀ δ > 0, ∀ᶠ n in atTop, ∀ fK ∈ 𝒦 n, -δ ≤ stationaryFFactor fS fK) :
    let S : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦ Matrix.realToeplitzSymbol n fS
    let 𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) := fun n ↦ Matrix.realToeplitzSymbol n '' 𝒦 n
    AssumptionVI 𝒦 ∧
    AssumptionIV 𝒮 ∧
    SignalLRTRateClass α S 𝒮
      (fun n ↦ acceptRegion (1 + S n) (klDivOne (1 + S n) - mu0 α (1 + S n))) ∧
    SignalMinimaxRateClass α S 𝒮 := by
  intro S 𝒮
  have hIII := assumptionIII_singleton_realToeplitzSymbol hfS hevenS hfS_nn
    fun n ↦ hpos_mat n fS (hmem n)
  have hIV : AssumptionIV 𝒮 := assumptionIV_realToeplitzSymbol_of_bounds hpos_mat
  have hVI : AssumptionVI 𝒦 := assumptionVI_of_nonneg hfK_int hfK_nn
  have hmem_S : ∀ n, S n ∈ 𝒮 n := fun n ↦ ⟨fS, hmem n, rfl⟩
  have hpos_S : ∀ n, ∀ V ∈ 𝒮 n, V.PosDef := fun n _ ⟨f, hf, hEq⟩ ↦ hEq ▸ hpos_mat n f hf
  have ht : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒮 n,
      Real.exp (-(δ * (n : ℝ))) ≤ tFactor (S n) V := by
    intro δ hδ
    obtain ⟨F, hF_prop, hF_cov⟩ := htot (Real.pi * δ) (by positivity)
    have hF_unif : ∀ (F' : Finset (ℝ → ℝ)),
        (∀ g ∈ F', IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume ∧
          (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, g (-ω) = g ω) ∧
          (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ g ω)) →
        ∃ N_F : ℕ, ∀ g ∈ F', ∀ n ≥ N_F,
          |(n : ℝ)⁻¹ * Real.log (tFactor (S n) (Matrix.realToeplitzSymbol n g)) -
            (2 * Real.pi)⁻¹ * stationaryFFactor fS g| < δ / 4 := by
      classical
      intro F' hF'
      induction F' using Finset.induction_on with
      | empty => exact ⟨0, fun g hg ↦ False.elim (Finset.notMem_empty g hg)⟩
      | @insert g F' hg_notmem ih =>
        obtain ⟨N_rest, hN_rest⟩ := ih fun g' hg' ↦ hF' g' (Finset.mem_insert_of_mem hg')
        obtain ⟨hg_int, hg_even, hg_nn⟩ := hF' g (Finset.mem_insert_self g F')
        obtain ⟨N_g, hN_g⟩ := Metric.tendsto_atTop.mp
          (tendsto_log_tFactor_realToeplitzSymbol_div_n hfS hevenS hfS_nn
            hg_int hg_even hg_nn) (δ / 4) (by linarith)
        refine ⟨max N_g N_rest, fun g' hg' n hn ↦ ?_⟩
        rcases Finset.mem_insert.mp hg' with rfl | hg'_in
        · simpa [Real.dist_eq, S] using hN_g n (le_trans (le_max_left _ _) hn)
        · exact hN_rest g' hg'_in n (le_trans (le_max_right _ _) hn)
    obtain ⟨N_F, hN_F⟩ := hF_unif F hF_prop
    obtain ⟨N_st, hN_st⟩ := eventually_atTop.mp (hstat (2 * Real.pi * (δ / 4)) (by positivity))
    refine eventually_atTop.mpr ⟨max (max N_F N_st) 1, fun n hn _ ⟨fK, hfK_mem, hEq⟩ ↦ ?_⟩
    subst hEq
    have hn_F : N_F ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_st : N_st ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    obtain ⟨g, hgF, hfg_L1⟩ := hF_cov n fK hfK_mem
    obtain ⟨hg_int, _, hg_nn⟩ := hF_prop g hgF
    have h_t_lip := abs_log_tFactor_realToeplitzSymbol_sub_le_right n hfS hfS_nn
      (hfK_int n fK hfK_mem) (hfK_nn n fK hfK_mem) hg_int hg_nn
    have h_t_close : |(n : ℝ)⁻¹ * Real.log (tFactor (S n) (Matrix.realToeplitzSymbol n fK)) -
        (n : ℝ)⁻¹ * Real.log (tFactor (S n) (Matrix.realToeplitzSymbol n g))| < δ / 4 := by
      have hm := mul_lt_mul_of_pos_left hfg_L1 (inv_pos.mpr (by positivity : (0 : ℝ) < 4 * Real.pi))
      rw [show (4 * Real.pi)⁻¹ * (Real.pi * δ) = δ / 4 by field_simp [Real.pi_pos.ne']] at hm
      exact h_t_lip.trans_lt hm
    have h_st_lip := abs_stationaryFFactor_sub_le hfS hfS_nn
      (hfK_int n fK hfK_mem) (hfK_nn n fK hfK_mem) hg_int hg_nn
    have h_st_close : |(2 * Real.pi)⁻¹ * stationaryFFactor fS fK -
        (2 * Real.pi)⁻¹ * stationaryFFactor fS g| < δ / 4 := by
      have hm := mul_lt_mul_of_pos_left hfg_L1 (inv_pos.mpr (by positivity : (0 : ℝ) < 4 * Real.pi))
      rw [show (4 * Real.pi)⁻¹ * (Real.pi * δ) = δ / 4 by field_simp [Real.pi_pos.ne']] at hm
      exact h_st_lip.trans_lt hm
    have h_F_close := hN_F g hgF n hn_F
    have h_stat_lb := hN_st n hn_st fK hfK_mem
    have h_stat_scaled : -(δ / 4) ≤ (2 * Real.pi)⁻¹ * stationaryFFactor fS fK := by
      have hm := mul_le_mul_of_nonneg_left h_stat_lb (inv_pos.mpr Real.two_pi_pos).le
      rwa [mul_neg, show (2 * Real.pi)⁻¹ * (2 * Real.pi * (δ / 4)) = δ / 4 by
        field_simp [Real.two_pi_pos.ne']] at hm
    have h_log_ge : -δ ≤ (n : ℝ)⁻¹ * Real.log (tFactor (S n) (Matrix.realToeplitzSymbol n fK)) := by
      linarith [(abs_lt.mp h_t_close).1, (abs_lt.mp h_F_close).1, (abs_lt.mp h_st_close).2]
    have h_mul := mul_le_mul_of_nonneg_left h_log_ge hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul, mul_neg, mul_comm (n : ℝ) δ] at h_mul
    have ht_pos : 0 < tFactor (S n) (Matrix.realToeplitzSymbol n fK) :=
      tFactor_pos (hpos_mat n fS (hmem n)).posSemidef (hpos_mat n fK hfK_mem).posSemidef
    simpa only [Real.exp_log ht_pos] using Real.exp_le_exp.mpr h_mul
  obtain ⟨hLRT, hMM⟩ := repaired_corollary_2 hα0 hα1 hIII hmem_S hpos_S ht
  exact ⟨hVI, hIV, hLRT, hMM⟩

/-- **Unconditional Repaired Corollary 4 for finite spectral families**: any finite collection
`F : Finset (ℝ → ℝ)` of nonnegative even integrable densities containing `fS` with positive-definite
Toeplitz matrices and `stationaryFFactor fS fK ≥ 0` satisfies `SignalLRTRateClass` and
`SignalMinimaxRateClass` unconditionally. -/
theorem repaired_corollary_4_finite {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {fS : ℝ → ℝ}
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS (-ω) = fS ω)
    (hfS_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS ω)
    {F : Finset (ℝ → ℝ)} (hfS_mem : fS ∈ F)
    (hF : ∀ g ∈ F, IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume ∧
      (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, g (-ω) = g ω) ∧
      (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ g ω) ∧
      (∀ n, (Matrix.realToeplitzSymbol n g).PosDef) ∧
      0 ≤ stationaryFFactor fS g) :
    let S : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦ Matrix.realToeplitzSymbol n fS
    let 𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) :=
      fun n ↦ Matrix.realToeplitzSymbol n '' (F : Set (ℝ → ℝ))
    SignalLRTRateClass α S 𝒮
      (fun n ↦ acceptRegion (1 + S n) (klDivOne (1 + S n) - mu0 α (1 + S n))) ∧
    SignalMinimaxRateClass α S 𝒮 := by
  have hres := repaired_corollary_4_totallyBounded hα0 hα1 hfS hevenS hfS_nn
    (𝒦 := fun _ ↦ (F : Set (ℝ → ℝ)))
    (fun _ ↦ hfS_mem) (fun _ g hg ↦ (hF g hg).1)
    (fun _ g hg ↦ (hF g hg).2.2.1)
    (fun n g hg ↦ (hF g hg).2.2.2.1 n)
    (fun η hη ↦ ⟨F, fun g hg ↦ ⟨(hF g hg).1, (hF g hg).2.1, (hF g hg).2.2.1⟩,
      fun _ f hf ↦ ⟨f, hf, by simp [hη]⟩⟩)
    (fun δ hδ ↦ Eventually.of_forall fun _ g hg ↦ (by linarith [(hF g hg).2.2.2.2]))
  exact ⟨hres.2.2.1, hres.2.2.2⟩

/-- **Unconditional Repaired Corollary 4 for a single competitor `fK`** (Eq. (103)):
whenever `0 ≤ stationaryFFactor fS fK` (for nonnegative even integrable densities `fS, fK` with
positive-definite Toeplitz matrices), `{fS, fK}` achieves `SignalLRTRateClass` and
`SignalMinimaxRateClass` unconditionally. -/
theorem repaired_corollary_4_singleton {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {fS fK : ℝ → ℝ}
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS (-ω) = fS ω)
    (hfS_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS ω)
    (hposS : ∀ n, (Matrix.realToeplitzSymbol n fS).PosDef)
    (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK (-ω) = fK ω)
    (hfK_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fK ω)
    (hposK : ∀ n, (Matrix.realToeplitzSymbol n fK).PosDef)
    (hstat : 0 ≤ stationaryFFactor fS fK) :
    let S : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦ Matrix.realToeplitzSymbol n fS
    let 𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) :=
      fun n ↦ {Matrix.realToeplitzSymbol n fS, Matrix.realToeplitzSymbol n fK}
    SignalLRTRateClass α S 𝒮
      (fun n ↦ acceptRegion (1 + S n) (klDivOne (1 + S n) - mu0 α (1 + S n))) ∧
    SignalMinimaxRateClass α S 𝒮 := by
  classical
  let F : Finset (ℝ → ℝ) := {fS, fK}
  have hF_set : (F : Set (ℝ → ℝ)) = {fS, fK} := by ext g; simp [F]
  have hF_prop : ∀ g ∈ F, IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume ∧
      (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, g (-ω) = g ω) ∧
      (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ g ω) ∧
      (∀ n, (Matrix.realToeplitzSymbol n g).PosDef) ∧
      0 ≤ stationaryFFactor fS g := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · refine ⟨hfS, hevenS, hfS_nn, hposS, ?_⟩
      rw [stationaryFFactor_def]; simp
    · rcases Finset.mem_singleton.mp hg' with rfl
      exact ⟨hfK, hevenK, hfK_nn, hposK, hstat⟩
  have hres := repaired_corollary_4_finite hα0 hα1 hfS hevenS hfS_nn
    (Finset.mem_insert_self fS {fK}) hF_prop
  have h𝒮_eq : (fun n ↦ Matrix.realToeplitzSymbol n '' (F : Set (ℝ → ℝ))) =
      fun n ↦ {Matrix.realToeplitzSymbol n fS, Matrix.realToeplitzSymbol n fK} :=
    funext fun n ↦ by rw [hF_set, Set.image_pair]
  rw [h𝒮_eq] at hres
  exact hres

/-! ### 4. Refutations of literal Corollary 4, non-convexity, and uniform `AssumptionV` -/

/-- **Refutation of literal Corollary 4 (Eqs. (97)–(98) with `≤ o(1)`)**:
constant spectral densities `f_S ≡ 2` and `f_K ≡ 1/2` generate commuting Toeplitz matrices
`2 I_n` and `(1/2) I_n`, satisfy `AssumptionV` and `AssumptionVI`, and satisfy
`stationaryFFactor f_S f_K = 2π ln(2/3) < 0` (hence `≤ 0 ≤ o(1)`), yet violate both
`SignalMinimaxRateClass` and `SignalLRTRateClass`. -/
theorem corollary_4_literal_le_refuted {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let fS : ℝ → ℝ := fun _ ↦ 2
    let fK : ℝ → ℝ := fun _ ↦ 1 / 2
    let S : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦ Matrix.realToeplitzSymbol n fS
    let V : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦ Matrix.realToeplitzSymbol n fK
    AssumptionV (fun (_ : Unit) (_ : ℕ) ↦ fS) (fun _ ↦ 2 * Real.pi * klScalarDiv 3) ∧
    AssumptionV (fun (_ : Unit) (_ : ℕ) ↦ fK) (fun _ ↦ 2 * Real.pi * klScalarDiv (3 / 2)) ∧
    AssumptionVI (fun _ ↦ {fS, fK}) ∧
    (∀ n, S n = (2 : ℝ) • 1 ∧ V n = (1 / 2 : ℝ) • 1 ∧ Commute (S n) (V n)) ∧
    stationaryFFactor fS fK = 2 * Real.pi * Real.log (2 / 3) ∧
    stationaryFFactor fS fK < 0 ∧
    (∀ n, tFactor (S n) (V n) = (2 / 3 : ℝ) ^ n ∧ tFactor (S n) (V n) ≤ 1) ∧
    ¬ SignalMinimaxRateClass α S (fun n ↦ {S n, V n}) ∧
    (∀ D, ¬ SignalLRTRateClass α S (fun n ↦ {S n, V n}) D) := by
  intro fS fK S V
  have hS_const (n : ℕ) : S n = (2 : ℝ) • 1 := Matrix.realToeplitzSymbol_const n 2
  have hV_const (n : ℕ) : V n = (1 / 2 : ℝ) • 1 := Matrix.realToeplitzSymbol_const n (1 / 2)
  have hfS_int : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hfK_int : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hicc_c (c : ℝ) : ∫ _ω in Set.Icc (-Real.pi) Real.pi, c = 2 * Real.pi * c := by
    rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hVS_eq : ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (fS ω + 1) =
      2 * Real.pi * klScalarDiv 3 := by
    have hfun : (fun ω ↦ klScalarDiv (fS ω + 1)) = fun _ ↦ klScalarDiv 3 := by
      ext _; dsimp [fS]; norm_num
    rw [hfun, hicc_c]
  have hVK_eq : ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (fK ω + 1) =
      2 * Real.pi * klScalarDiv (3 / 2) := by
    have hfun : (fun ω ↦ klScalarDiv (fK ω + 1)) = fun _ ↦ klScalarDiv (3 / 2) := by
      ext _; dsimp [fK]; norm_num
    rw [hfun, hicc_c]
  have hVS := assumptionV_singleton (f := fS) hfS_int (fun _ _ ↦ by norm_num [fS])
    (by rw [hVS_eq]; exact mul_pos Real.two_pi_pos (klScalarDiv_pos_st (by norm_num) (by norm_num)))
  have hVK := assumptionV_singleton (f := fK) hfK_int (fun _ _ ↦ by norm_num [fK])
    (by rw [hVK_eq]; exact mul_pos Real.two_pi_pos (klScalarDiv_pos_st (by norm_num) (by norm_num)))
  rw [hVS_eq] at hVS
  rw [hVK_eq] at hVK
  have hVI : AssumptionVI (fun _ ↦ {fS, fK}) :=
    assumptionVI_of_nonneg (fun _ g hg ↦ by rcases hg with rfl | rfl <;> assumption)
      fun _ g hg _ _ ↦ by rcases hg with rfl | rfl <;> norm_num [fS, fK]
  have hstat_eq : stationaryFFactor fS fK = 2 * Real.pi * Real.log (2 / 3) := by
    rw [stationaryFFactor_def]
    have hfun : (fun ω ↦ Real.log (1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2)) =
        fun _ ↦ Real.log (2 / 3) := by
      ext _; dsimp [fS, fK]; norm_num
    rw [hfun, hicc_c]
  have hstat_neg : stationaryFFactor fS fK < 0 := by
    rw [hstat_eq]
    exact mul_neg_of_pos_of_neg Real.two_pi_pos (Real.log_neg (by norm_num) (by norm_num))
  obtain ⟨_, _, _, _, hcomm, _, ht, hnot_mm, hnot_lrt⟩ :=
    corollary_2_and_3_literal_le_refuted hα0 hα1
  have hS_eq_fun : S = fun _ ↦ (2 : ℝ) • 1 := funext hS_const
  have hV_eq_fun : V = fun _ ↦ (1 / 2 : ℝ) • 1 := funext hV_const
  rw [← hS_eq_fun, ← hV_eq_fun] at hcomm ht hnot_mm hnot_lrt
  exact ⟨hVS, hVK, hVI, fun n ↦ ⟨hS_const n, hV_const n, (hcomm n).2.2⟩,
    hstat_eq, hstat_neg, ht, hnot_mm, hnot_lrt⟩

private lemma setIntegral_piecewise_abs_le_half_pi (c₁ c₂ : ℝ) :
    ∫ ω in Set.Icc (-Real.pi) Real.pi, (if |ω| ≤ Real.pi / 2 then c₁ else c₂) =
      Real.pi * c₁ + Real.pi * c₂ := by
  let s₁ : Set ℝ := Set.Icc (-Real.pi / 2) (Real.pi / 2)
  let s₂ : Set ℝ := Set.Icc (-Real.pi) Real.pi \ s₁
  have hs₁_sub : s₁ ⊆ Set.Icc (-Real.pi) Real.pi := fun ω hω ↦
    ⟨by linarith [hω.1, Real.pi_pos], by linarith [hω.2, Real.pi_pos]⟩
  have hfun_eq : Set.EqOn (fun ω ↦ if |ω| ≤ Real.pi / 2 then c₁ else c₂)
      (fun ω ↦ s₁.indicator (fun _ ↦ c₁) ω + s₂.indicator (fun _ ↦ c₂) ω)
      (Set.Icc (-Real.pi) Real.pi) := by
    intro ω hω
    by_cases hmem : ω ∈ s₁
    · have habs : |ω| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hnot : ω ∉ s₂ := fun h ↦ h.2 hmem
      simp [habs, hmem, hnot]
    · have hnot_abs : ¬ |ω| ≤ Real.pi / 2 := fun habs ↦
        hmem ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
      have hmem₂ : ω ∈ s₂ := ⟨hω, hmem⟩
      simp [hnot_abs, hmem, hmem₂]
  have hint₁ : IntegrableOn (s₁.indicator fun _ ↦ c₁) (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc
  have hint₂ : IntegrableOn (s₂.indicator fun _ ↦ c₂) (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator
      (measurableSet_Icc.diff measurableSet_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc hfun_eq, integral_add hint₁ hint₂,
    setIntegral_indicator measurableSet_Icc,
    setIntegral_indicator (measurableSet_Icc.diff measurableSet_Icc),
    Set.inter_eq_right.mpr hs₁_sub, Set.inter_eq_right.mpr Set.sdiff_subset,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have hvol1 : volume.real s₁ = Real.pi := by
    rw [MeasureTheory.measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hvol_tot : volume.real (Set.Icc (-Real.pi) Real.pi) = 2 * Real.pi := by
    rw [MeasureTheory.measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hvol2 : volume.real s₂ = Real.pi := by
    dsimp only [s₂]
    rw [MeasureTheory.measureReal_sdiff hs₁_sub measurableSet_Icc measure_Icc_lt_top.ne,
      hvol_tot, hvol1]
    ring
  rw [hvol1, hvol2]

/-- **Non-convexity of the literal stationary sublevel set `{stationaryFFactor ≤ 0}`**:
with `f_S ≡ 2`, the even bounded spectral densities `f₁(ω) = (if |ω| ≤ π/2 then 1/2 else 4)` and
`f₂(ω) = (if |ω| ≤ π/2 then 4 else 1/2)` both satisfy `stationaryFFactor f_S f_i = π ln(26/27) < 0`,
while their midpoint `f_mid ≡ 9/4` has `stationaryFFactor f_S f_mid = 2π ln(19/18) > 0`. -/
theorem stationary_literal_sublevel_not_convex :
    let fS : ℝ → ℝ := fun _ ↦ 2
    let f₁ : ℝ → ℝ := fun ω ↦ if |ω| ≤ Real.pi / 2 then (1 / 2 : ℝ) else 4
    let f₂ : ℝ → ℝ := fun ω ↦ if |ω| ≤ Real.pi / 2 then (4 : ℝ) else 1 / 2
    let fmid : ℝ → ℝ := (1 / 2 : ℝ) • f₁ + (1 / 2 : ℝ) • f₂
    IntegrableOn f₁ (Set.Icc (-Real.pi) Real.pi) volume ∧
    IntegrableOn f₂ (Set.Icc (-Real.pi) Real.pi) volume ∧
    (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f₁ (-ω) = f₁ ω ∧ f₂ (-ω) = f₂ ω) ∧
    (∀ ω ∈ Set.Icc (-Real.pi) Real.pi,
      f₁ ω ∈ Set.Icc (1 / 2 : ℝ) 4 ∧ f₂ ω ∈ Set.Icc (1 / 2 : ℝ) 4) ∧
    stationaryFFactor fS f₁ = Real.pi * Real.log (26 / 27) ∧
    stationaryFFactor fS f₁ < 0 ∧
    stationaryFFactor fS f₂ = Real.pi * Real.log (26 / 27) ∧
    stationaryFFactor fS f₂ < 0 ∧
    (∀ ω, fmid ω = 9 / 4) ∧
    stationaryFFactor fS fmid = 2 * Real.pi * Real.log (19 / 18) ∧
    0 < stationaryFFactor fS fmid ∧
    ¬ Convex ℝ { fK | IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume ∧
      (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK (-ω) = fK ω) ∧
      (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK ω ∈ Set.Icc (1 / 2 : ℝ) 4) ∧
      stationaryFFactor fS fK ≤ 0 } := by
  intro fS f₁ f₂ fmid
  have hmeas_abs : MeasurableSet { ω : ℝ | |ω| ≤ Real.pi / 2 } :=
    continuous_abs.measurable measurableSet_Iic
  have hf₁_int : IntegrableOn f₁ (Set.Icc (-Real.pi) Real.pi) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
    have hm : AEStronglyMeasurable f₁ (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      (Measurable.ite hmeas_abs measurable_const measurable_const).aestronglyMeasurable
    refine Integrable.of_bound hm 4 (ae_restrict_of_forall_mem measurableSet_Icc fun ω _ ↦ ?_)
    dsimp [f₁]; split_ifs <;> norm_num
  have hf₂_int : IntegrableOn f₂ (Set.Icc (-Real.pi) Real.pi) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
    have hm : AEStronglyMeasurable f₂ (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      (Measurable.ite hmeas_abs measurable_const measurable_const).aestronglyMeasurable
    refine Integrable.of_bound hm 4 (ae_restrict_of_forall_mem measurableSet_Icc fun ω _ ↦ ?_)
    dsimp [f₂]; split_ifs <;> norm_num
  have heven : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f₁ (-ω) = f₁ ω ∧ f₂ (-ω) = f₂ ω := fun ω _ ↦ by
    simp [f₁, f₂, abs_neg]
  have hbnd : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi,
      f₁ ω ∈ Set.Icc (1 / 2 : ℝ) 4 ∧ f₂ ω ∈ Set.Icc (1 / 2 : ℝ) 4 := fun ω _ ↦ by
    dsimp [f₁, f₂]; split_ifs <;> norm_num
  have hst₁ : stationaryFFactor fS f₁ = Real.pi * Real.log (26 / 27) := by
    rw [stationaryFFactor_def]
    have heq : (fun ω ↦ Real.log (1 + fS ω * (f₁ ω - fS ω) / (1 + fS ω) ^ 2)) =
        fun ω ↦ if |ω| ≤ Real.pi / 2 then Real.log (2 / 3) else Real.log (13 / 9) := by
      ext ω; dsimp [fS, f₁]; split_ifs <;> norm_num
    rw [heq, setIntegral_piecewise_abs_le_half_pi, ← mul_add,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hst₂ : stationaryFFactor fS f₂ = Real.pi * Real.log (26 / 27) := by
    rw [stationaryFFactor_def]
    have heq : (fun ω ↦ Real.log (1 + fS ω * (f₂ ω - fS ω) / (1 + fS ω) ^ 2)) =
        fun ω ↦ if |ω| ≤ Real.pi / 2 then Real.log (13 / 9) else Real.log (2 / 3) := by
      ext ω; dsimp [fS, f₂]; split_ifs <;> norm_num
    rw [heq, setIntegral_piecewise_abs_le_half_pi, ← mul_add,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hneg26 : Real.pi * Real.log (26 / 27) < 0 :=
    mul_neg_of_pos_of_neg Real.pi_pos (Real.log_neg (by norm_num) (by norm_num))
  have hfmid_eq : ∀ ω, fmid ω = 9 / 4 := fun ω ↦ by
    dsimp [fmid, f₁, f₂]; split_ifs <;> norm_num
  have hst_mid : stationaryFFactor fS fmid = 2 * Real.pi * Real.log (19 / 18) := by
    rw [stationaryFFactor_def]
    have heq : (fun ω ↦ Real.log (1 + fS ω * (fmid ω - fS ω) / (1 + fS ω) ^ 2)) =
        fun _ ↦ Real.log (19 / 18) := by
      ext ω; rw [hfmid_eq ω]; dsimp [fS]; norm_num
    rw [heq, setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hpos_mid : 0 < stationaryFFactor fS fmid := by
    rw [hst_mid]
    exact mul_pos Real.two_pi_pos (Real.log_pos (by norm_num))
  have hnot_conv : ¬ Convex ℝ { fK | IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume ∧
      (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK (-ω) = fK ω) ∧
      (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK ω ∈ Set.Icc (1 / 2 : ℝ) 4) ∧
      stationaryFFactor fS fK ≤ 0 } := by
    intro hconv
    have hmem := hconv
      ⟨hf₁_int, fun ω hω ↦ (heven ω hω).1, fun ω hω ↦ (hbnd ω hω).1,
        hst₁.symm ▸ hneg26.le⟩
      ⟨hf₂_int, fun ω hω ↦ (heven ω hω).2, fun ω hω ↦ (hbnd ω hω).2,
        hst₂.symm ▸ hneg26.le⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    linarith [hmem.2.2.2]
  exact ⟨hf₁_int, hf₂_int, heven, hbnd, hst₁, hst₁.symm ▸ hneg26, hst₂, hst₂.symm ▸ hneg26,
    hfmid_eq, hst_mid, hpos_mid, hnot_conv⟩

private lemma integral_periodic_nat_mul {h : ℝ → ℝ} (hp : Function.Periodic h (2 * Real.pi))
    (hc : Continuous h) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω in Set.Icc (-Real.pi) Real.pi, h ((k : ℝ) * ω) =
      ∫ θ in Set.Icc (-Real.pi) Real.pi, h θ := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomp := intervalIntegral.integral_comp_mul_left (a := -Real.pi) (b := Real.pi) h hk_ne
  rw [show (k : ℝ) * -Real.pi = -(k : ℝ) * Real.pi by ring] at hcomp
  rw [hcomp]
  let pts : ℕ → ℝ := fun m ↦ -(k : ℝ) * Real.pi + (m : ℝ) * (2 * Real.pi)
  have hpts0 : pts 0 = -(k : ℝ) * Real.pi := by simp [pts]
  have hptsk : pts k = (k : ℝ) * Real.pi := by simp [pts]; ring
  have hint_all : ∀ a b, IntervalIntegrable h volume a b := fun a b ↦ hc.intervalIntegrable a b
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (μ := volume) (n := k)
    (f := h) fun m _ ↦ hint_all _ _
  rw [hpts0, hptsk] at hsum
  have hterm (m : ℕ) :
      ∫ u in pts m..pts (m + 1), h u = ∫ θ in -Real.pi..Real.pi, h θ := by
    have hshift := intervalIntegral.integral_comp_add_right h ((m : ℝ) * (2 * Real.pi))
      (a := -(k : ℝ) * Real.pi) (b := -(k : ℝ) * Real.pi + 2 * Real.pi)
    have h1 : pts m = -(k : ℝ) * Real.pi + (m : ℝ) * (2 * Real.pi) := rfl
    have h2 : pts (m + 1) = -(k : ℝ) * Real.pi + 2 * Real.pi + (m : ℝ) * (2 * Real.pi) := by
      simp only [pts, Nat.cast_add, Nat.cast_one]; ring
    have hper_eq : (fun x ↦ h (x + (m : ℝ) * (2 * Real.pi))) = h := funext fun x ↦ by
      simpa [nsmul_eq_mul] using hp.nat_mul m x
    rw [h1, h2, ← hshift, hper_eq]
    rw [hp.intervalIntegral_add_eq (-(k : ℝ) * Real.pi) (-Real.pi),
      show -Real.pi + 2 * Real.pi = Real.pi by ring]
  rw [← hsum]
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul]
  field_simp [hk_ne]

private lemma continuous_klScalarDiv_three_add_cos :
    Continuous fun ω ↦ klScalarDiv (3 + Real.cos ω) := by
  have hfn : (fun ω ↦ klScalarDiv (3 + Real.cos ω)) =
      fun ω ↦ Real.log (3 + Real.cos ω) + (3 + Real.cos ω)⁻¹ - 1 :=
    funext fun ω ↦ klScalarDiv_def _
  rw [hfn]
  have hc : Continuous fun ω ↦ 3 + Real.cos ω := continuous_const.add Real.continuous_cos
  exact ((hc.log fun ω ↦ by linarith [Real.neg_one_le_cos ω]).add
    (hc.inv₀ fun ω ↦ by linarith [Real.neg_one_le_cos ω])).sub continuous_const

private lemma integral_klScalarDiv_three_add_cos_lt :
    ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (3 + Real.cos ω) <
      2 * Real.pi * klScalarDiv 3 := by
  let g : ℝ → ℝ := fun t ↦ klScalarDiv (3 + t) - klScalarDiv 3 - (2 / 9 : ℝ) * t
  have hg_deriv {t : ℝ} (ht : -1 ≤ t) :
      HasDerivAt g (-t * (3 + 2 * t) / (9 * (3 + t) ^ 2)) t := by
    have h3t : 3 + t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun s ↦ Real.log (3 + s)) (3 + t)⁻¹ t := by
      simpa using ((hasDerivAt_id' t).const_add (3 : ℝ)).log h3t
    have h2 : HasDerivAt (fun s : ℝ ↦ (3 + s)⁻¹) (-1 / (3 + t) ^ 2) t := by
      convert ((hasDerivAt_id' t).const_add (3 : ℝ)).inv h3t using 1
    have hlin : HasDerivAt (fun s : ℝ ↦ klScalarDiv 3 + (2 / 9 : ℝ) * s) (2 / 9 : ℝ) t := by
      simpa using (((hasDerivAt_id' t).const_mul (2 / 9 : ℝ)).const_add (klScalarDiv 3))
    have hkl : (fun s ↦ klScalarDiv (3 + s) - klScalarDiv 3 - (2 / 9 : ℝ) * s) =
        fun s ↦ (Real.log (3 + s) + (3 + s)⁻¹ - 1) - (klScalarDiv 3 + (2 / 9 : ℝ) * s) := by
      ext s; rw [klScalarDiv_def]; ring
    rw [show g = fun s ↦ klScalarDiv (3 + s) - klScalarDiv 3 - (2 / 9 : ℝ) * s from rfl, hkl]
    convert ((h1.add h2).sub_const 1).sub hlin using 1
    field_simp [h3t]; ring
  have hg_cont : ContinuousOn g (Set.Icc (-1) 1) := fun t ht ↦
    (hg_deriv ht.1).continuousAt.continuousWithinAt
  have hmono_neg : StrictMonoOn g (Set.Icc (-1) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 0)
      (hg_cont.mono (Set.Icc_subset_Icc_right (by norm_num))) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv ht.1.le).deriv]
    have hden : 0 < 9 * (3 + t) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith [ht.1]))
    exact div_pos (mul_pos (by linarith [ht.2]) (by linarith [ht.1])) hden
  have hanti_pos : StrictAntiOn g (Set.Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (hg_cont.mono (Set.Icc_subset_Icc_left (by norm_num))) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv (by linarith [ht.1])).deriv]
    have hden : 0 < 9 * (3 + t) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith [ht.1]))
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [ht.1]) (by linarith [ht.1]))
      hden
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_le_zero : ∀ t ∈ Set.Icc (-1 : ℝ) 1, g t ≤ 0 := by
    intro t ht
    rcases le_total t 0 with hneg | hpos
    · rcases eq_or_lt_of_le hneg with rfl | hlt
      · exact hg_zero.le
      · exact (hmono_neg ⟨ht.1, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt).le.trans hg_zero.le
    · rcases eq_or_lt_of_le hpos with rfl | hgt
      · exact hg_zero.le
      · exact (hanti_pos ⟨le_rfl, by norm_num⟩ ⟨hgt.le, ht.2⟩ hgt).le.trans hg_zero.le
  have hg_lt_zero : ∀ {t : ℝ}, t ∈ Set.Icc (-1 : ℝ) 1 → t ≠ 0 → g t < 0 := by
    intro t ht hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hmono_neg ⟨ht.1, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt).trans_eq hg_zero
    · exact (hanti_pos ⟨le_rfl, by norm_num⟩ ⟨hgt.le, ht.2⟩ hgt).trans_eq hg_zero
  let h : ℝ → ℝ := fun ω ↦ -g (Real.cos ω)
  have hh_cont : Continuous h := by
    have hfn : h = fun ω ↦
        -(klScalarDiv (3 + Real.cos ω) - klScalarDiv 3 - (2 / 9 : ℝ) * Real.cos ω) := rfl
    rw [hfn]
    exact ((continuous_klScalarDiv_three_add_cos.sub continuous_const).sub
      (continuous_const.mul Real.continuous_cos)).neg
  have hh_nn (ω : ℝ) : 0 ≤ h ω := by
    dsimp only [h]
    exact neg_nonneg.mpr (hg_le_zero _ ⟨Real.neg_one_le_cos ω, Real.cos_le_one ω⟩)
  have hh_pos : ∀ ω ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), 0 < h ω := by
    intro ω hω
    have hcos_pos : 0 < Real.cos ω := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hω.1, Real.pi_pos], by linarith [hω.2, Real.pi_pos]⟩
    exact neg_pos.mpr (hg_lt_zero ⟨Real.neg_one_le_cos ω, Real.cos_le_one ω⟩ hcos_pos.ne')
  have h0_pi4 : 0 < ∫ ω in (0 : ℝ)..(Real.pi / 4), h ω :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hh_cont.intervalIntegrable _ _) hh_pos
      (by linarith [Real.pi_pos])
  have hneg_0 : 0 ≤ ∫ ω in (-Real.pi)..(0 : ℝ), h ω :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun ω _ ↦ hh_nn ω
  have hpi4_pi : 0 ≤ ∫ ω in (Real.pi / 4)..Real.pi, h ω :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun ω _ ↦ hh_nn ω
  have htot_neg : ∫ ω in Set.Icc (-Real.pi) Real.pi, g (Real.cos ω) < 0 := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hh_cont.intervalIntegrable (-Real.pi) 0) (hh_cont.intervalIntegrable 0 (Real.pi / 4))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hh_cont.intervalIntegrable (-Real.pi) (Real.pi / 4))
      (hh_cont.intervalIntegrable (Real.pi / 4) Real.pi)
    have htot_pos : 0 < ∫ ω in (-Real.pi)..Real.pi, h ω := by linarith
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc] at htot_pos
    simpa [h, integral_neg] using htot_pos
  have hcos_int : ∫ ω in Set.Icc (-Real.pi) Real.pi, (2 / 9 : ℝ) * Real.cos ω = 0 := by
    rw [integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
      integral_cos, Real.sin_pi, Real.sin_neg, Real.sin_pi]
    ring
  have hkl_int : IntegrableOn (fun ω ↦ klScalarDiv (3 + Real.cos ω))
      (Set.Icc (-Real.pi) Real.pi) volume :=
    continuous_klScalarDiv_three_add_cos.continuousOn.integrableOn_compact isCompact_Icc
  have hc_int : IntegrableOn (fun _ : ℝ ↦ klScalarDiv 3) (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hcos_int' : IntegrableOn (fun ω ↦ (2 / 9 : ℝ) * Real.cos ω)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    ((continuous_const.mul Real.continuous_cos).continuousOn).integrableOn_compact isCompact_Icc
  have hcalc : ∫ ω in Set.Icc (-Real.pi) Real.pi, g (Real.cos ω) =
      (∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (3 + Real.cos ω)) -
        2 * Real.pi * klScalarDiv 3 := by
    have h1 : ∫ ω in Set.Icc (-Real.pi) Real.pi, g (Real.cos ω) =
        (∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (3 + Real.cos ω) - klScalarDiv 3) -
          ∫ ω in Set.Icc (-Real.pi) Real.pi, (2 / 9 : ℝ) * Real.cos ω :=
      integral_sub (hkl_int.sub hc_int) hcos_int'
    have h2 : ∫ ω in Set.Icc (-Real.pi) Real.pi,
          (klScalarDiv (3 + Real.cos ω) - klScalarDiv 3) =
        (∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (3 + Real.cos ω)) -
          ∫ _ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv 3 :=
      integral_sub hkl_int hc_int
    rw [h1, h2, hcos_int, sub_zero, setIntegral_const, smul_eq_mul,
      MeasureTheory.measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  linarith

/-- **Refutation of uniform `AssumptionV → AssumptionIII` for arbitrary `n`-dependent
spectra**: `f_n(ω) = 2 + cos(max n 1 * ω)` generates `T_n(f_n) = 2 I_n` for all `n` (via
`Matrix.realToeplitzSymbol_comp_nat_mul_eq_zero`), so `AssumptionV` holds with limit
`L_V = ∫_{-π}^π klScalarDiv (3 + cos ω) dω < 2π klScalarDiv 3`, while
`AssumptionIII` holds only with `klScalarDiv 3 ≠ (2π)⁻¹ L_V`. -/
theorem assumptionV_to_assumptionIII_uniform_refuted :
    let f : ℕ → ℝ → ℝ := fun n ω ↦ 2 + Real.cos (((max n 1 : ℕ) : ℝ) * ω)
    let L_V : ℝ := ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (3 + Real.cos ω)
    (∀ n, IntegrableOn (f n) (Set.Icc (-Real.pi) Real.pi) volume) ∧
    (∀ n, ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f n (-ω) = f n ω) ∧
    (∀ n, ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f n ω ∈ Set.Icc (1 : ℝ) 3) ∧
    AssumptionV (fun (_ : Unit) n ↦ f n) (fun _ ↦ L_V) ∧
    AssumptionVI (fun n ↦ {f n}) ∧
    (∀ n, Matrix.realToeplitzSymbol n (f n) = (2 : ℝ) • 1) ∧
    AssumptionIII (fun (_ : Unit) n ↦ Matrix.realToeplitzSymbol n (f n)) (fun _ ↦ klScalarDiv 3) ∧
    AssumptionIV (fun n ↦ {Matrix.realToeplitzSymbol n (f n)}) ∧
    L_V < 2 * Real.pi * klScalarDiv 3 ∧
    ¬ AssumptionIII (fun (_ : Unit) n ↦ Matrix.realToeplitzSymbol n (f n))
        (fun _ ↦ (2 * Real.pi)⁻¹ * L_V) := by
  intro f L_V
  have hf_cont (n : ℕ) : Continuous (f n) := by dsimp [f]; fun_prop
  have hf_int (n : ℕ) : IntegrableOn (f n) (Set.Icc (-Real.pi) Real.pi) volume :=
    (hf_cont n).continuousOn.integrableOn_compact isCompact_Icc
  have heven (n : ℕ) : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f n (-ω) = f n ω := fun ω _ ↦ by
    simp [f, mul_neg, Real.cos_neg]
  have hbnd (n : ℕ) : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f n ω ∈ Set.Icc (1 : ℝ) 3 := fun ω _ ↦
    ⟨by linarith [Real.neg_one_le_cos (((max n 1 : ℕ) : ℝ) * ω)],
     by linarith [Real.cos_le_one (((max n 1 : ℕ) : ℝ) * ω)]⟩
  have hT_eq (n : ℕ) : Matrix.realToeplitzSymbol n (f n) = (2 : ℝ) • 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · ext i; exact i.elim0
    · have hmax : max n 1 = n := max_eq_left hn
      have hsplit : f n = (fun _ ↦ (2 : ℝ)) + fun ω ↦ Real.cos ((n : ℝ) * ω) := by
        ext ω; dsimp [f]; rw [hmax]
      have hcos_zero : Matrix.realToeplitzSymbol n (fun ω ↦ Real.cos ((n : ℝ) * ω)) = 0 :=
        Matrix.realToeplitzSymbol_comp_nat_mul_eq_zero n Real.cos_periodic
          (Real.continuous_cos.intervalIntegrable (-Real.pi) Real.pi)
          (by rw [integral_cos, Real.sin_pi, Real.sin_neg, Real.sin_pi]; ring)
      have hcos_int : IntervalIntegrable (fun ω ↦ Real.cos ((n : ℝ) * ω))
          volume (-Real.pi) Real.pi :=
        (by fun_prop : Continuous fun ω ↦ Real.cos ((n : ℝ) * ω)).intervalIntegrable _ _
      rw [hsplit, Matrix.realToeplitzSymbol_add n intervalIntegrable_const hcos_int,
        Matrix.realToeplitzSymbol_const, hcos_zero, add_zero]
  have h_int_eq (n : ℕ) :
      ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f n ω + 1) = L_V := by
    have hper : Function.Periodic (fun θ : ℝ ↦ klScalarDiv (3 + Real.cos θ)) (2 * Real.pi) :=
      fun θ ↦ by dsimp only; rw [Real.cos_periodic θ]
    have hinv := integral_periodic_nat_mul hper continuous_klScalarDiv_three_add_cos
      (k := max n 1) (le_max_right n 1)
    have hadd : (fun ω ↦ klScalarDiv (f n ω + 1)) =
        fun ω ↦ klScalarDiv (3 + Real.cos (((max n 1 : ℕ) : ℝ) * ω)) := by
      ext ω; dsimp [f]
      rw [show 2 + Real.cos (((max n 1 : ℕ) : ℝ) * ω) + 1 =
        3 + Real.cos (((max n 1 : ℕ) : ℝ) * ω) by ring]
    rw [hadd]
    exact hinv
  have hL_V_pos : 0 < L_V := by
    have h0 :
        ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f 0 ω + 1) = L_V := h_int_eq 0
    have hkl2 : 0 < klScalarDiv 2 := klScalarDiv_pos_st (by norm_num) (by norm_num)
    have hmono := setIntegral_mono_on (integrableOn_const (C := klScalarDiv 2)
      (hs := measure_Icc_lt_top.ne))
      (integrableOn_klScalarDiv_one_add (hf_int 0) fun ω hω ↦ by linarith [(hbnd 0 ω hω).1])
      measurableSet_Icc fun ω hω ↦
        klScalarDiv_mono_ge_one (by norm_num) (by linarith [(hbnd 0 ω hω).1])
    have hc_int : ∫ _ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv 2 =
        2 * Real.pi * klScalarDiv 2 := by
      rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    rw [hc_int, h0] at hmono
    exact lt_of_lt_of_le (mul_pos Real.two_pi_pos hkl2) hmono
  have hV : AssumptionV (fun (_ : Unit) n ↦ f n) (fun _ ↦ L_V) := by
    rw [assumptionV_def]
    refine ⟨fun _ ↦ hL_V_pos, fun _ n ↦ ?_, fun ε hε ↦ ⟨0, fun _ _ _ ↦ ?_⟩⟩
    · exact integrableOn_klScalarDiv_one_add (hf_int n) fun ω hω ↦ by linarith [(hbnd n ω hω).1]
    · rw [h_int_eq _, sub_self, abs_zero]; exact hε
  have hVI : AssumptionVI (fun n ↦ {f n}) :=
    assumptionVI_of_nonneg (fun n g hg ↦ (Set.mem_singleton_iff.mp hg) ▸ hf_int n)
      fun n g hg ω hω ↦ by rw [Set.mem_singleton_iff.mp hg]; linarith [(hbnd n ω hω).1]
  have hIII_good :
      AssumptionIII (fun (_ : Unit) n ↦ Matrix.realToeplitzSymbol n (f n))
        (fun _ ↦ klScalarDiv 3) := by
    have hconst := assumptionIII_singleton_realToeplitzSymbol (f := fun _ ↦ (2 : ℝ))
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num)
      (fun n ↦ by rw [Matrix.realToeplitzSymbol_const]; exact Matrix.PosDef.one.smul (by norm_num))
    have hL_eq : (2 * Real.pi)⁻¹ *
        ∫ _ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv ((2 : ℝ) + 1) = klScalarDiv 3 := by
      rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      have h3 : (2 : ℝ) + 1 = 3 := by norm_num
      rw [h3]; field_simp [Real.two_pi_pos.ne']; ring
    rw [hL_eq] at hconst
    simpa only [Matrix.realToeplitzSymbol_const, hT_eq] using hconst
  have hIV : AssumptionIV (fun n ↦ {Matrix.realToeplitzSymbol n (f n)}) :=
    assumptionIV_of_posSemidef fun n S hS ↦ by
      rw [Set.mem_singleton_iff.mp hS, hT_eq n]; exact Matrix.PosDef.one.smul (by norm_num)
  have hlt := integral_klScalarDiv_three_add_cos_lt
  have hnot_III :
      ¬ AssumptionIII (fun (_ : Unit) n ↦ Matrix.realToeplitzSymbol n (f n))
          (fun _ ↦ (2 * Real.pi)⁻¹ * L_V) := by
    intro hIII_bad
    have h1 := ((assumptionI_iff _ _).mp ((assumptionIII_def _ _).mp hIII_good).2).2.2
    have h2 := ((assumptionI_iff _ _).mp ((assumptionIII_def _ _).mp hIII_bad).2).2.2
    have hdiff_lt : (2 * Real.pi)⁻¹ * L_V < klScalarDiv 3 := by
      rw [← show (2 * Real.pi)⁻¹ * (2 * Real.pi * klScalarDiv 3) = klScalarDiv 3 by
        field_simp [Real.two_pi_pos.ne']]
      exact mul_lt_mul_of_pos_left hlt (inv_pos.mpr Real.two_pi_pos)
    let δ : ℝ := (klScalarDiv 3 - (2 * Real.pi)⁻¹ * L_V) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hdiff_lt)
    have hδ_eq : 2 * δ = klScalarDiv 3 - (2 * Real.pi)⁻¹ * L_V := by dsimp [δ]; ring
    obtain ⟨N1, hN1⟩ := h1 δ hδ
    obtain ⟨N2, hN2⟩ := h2 δ hδ
    let n := max N1 N2
    have hpd : (1 + Matrix.realToeplitzSymbol n (f n)).PosDef := by
      rw [hT_eq n]
      exact Matrix.PosDef.one.add_posSemidef (Matrix.PosDef.one.smul (by norm_num)).posSemidef
    have ha := hN1 n (le_max_left _ _) () hpd
    have hb := hN2 n (le_max_right _ _) () hpd
    linarith [(abs_lt.mp ha).1, (abs_lt.mp hb).2, hδ_eq]
  exact ⟨hf_int, heven, hbnd, hV, hVI, hT_eq, hIII_good, hIV, hlt, hnot_III⟩

end Papers.arxiv_2104_06355

end
