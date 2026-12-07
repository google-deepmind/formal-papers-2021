module

public import PaperLib.Probability.Kernel.Mixture
public import TauCeti.Probability.Distributions.Nakagami.Basic

/-!
# Two-Component Nakagami-m Mixture and EM Parameter Updates

Formalizes Section III-A (`Lopez_Martinez_WCL2021-0814.tex`, `arXiv:2103.13525v2`): the
two-component Nakagami-`m` mixture PDF/measure approximation (compiled Eq. (9),
`Lopez_Martinez_WCL2021-0814.tex:197-200`) and the Expectation-Maximization (EM) parameter update
iteration (compiled Eqs. (10)–(11), `Lopez_Martinez_WCL2021-0814.tex:203-211`, and Algorithm 1,
`Lopez_Martinez_WCL2021-0814.tex:219-244`).

## Main declarations

* `Papers.arxiv_2103_13525.nakagamiTermPDF`,
  `Papers.arxiv_2103_13525.nakagamiMixturePDF`: algebraic Nakagami-`m` density expression and
  two-component mixture PDF (compiled Eq. (9)), proved equal to
  `TauCeti.Probability.nakagamiPDFReal` and `ProbabilityTheory.mixtureDensity`.
* `Papers.arxiv_2103_13525.nakagamiMixtureMeasure`: canonical mixture probability measure on `ℝ`
  built from `ProbabilityTheory.mixtureMeasure` and `TauCeti.Probability.nakagamiMeasure`, with
  `NullSingletonClass` and explicit `cdf` representation.
* `Papers.arxiv_2103_13525.emResponsibility`, `Papers.arxiv_2103_13525.emWeightUpdate`,
  `Papers.arxiv_2103_13525.emScaleUpdate`, `Papers.arxiv_2103_13525.emDelta`,
  `Papers.arxiv_2103_13525.emShapeUpdate`, `Papers.arxiv_2103_13525.emStep`,
  `Papers.arxiv_2103_13525.emIterate`, `Papers.arxiv_2103_13525.emRelTolStop`:
  E-step and M-step update maps (compiled Eqs. (10)–(11) and Algorithm 1), Greenwood–Durand
  quadratic and reciprocal identities (`emShapeUpdate_spec`, `emShapeUpdate_inv_eq`),
  one-step simplex/positivity invariance (`emStep_weights_simplex`, `emStep_weights_pos`,
  `emStep_scale_pos`, `emStep_shape_pos`), weighted Jensen nonnegativity of `Δ_i`, and
  multi-step invariant preservation (`emIterate_zero`, `emIterate_succ`,
  `emIterate_pos_invariants`).

## Source correspondence

* Section III-A (`Lopez_Martinez_WCL2021-0814.tex:193-244`): compiled Eq. `(9)` (lines 197–200),
  compiled Eq. `(10)` (lines 203–206), compiled Eq. `(11)` (lines 208–211), and Algorithm 1
  (lines 219–244).

## Source discrepancies

* Compiled Eq. `(10)` (`Lopez_Martinez_WCL2021-0814.tex:204`) and Algorithm 1 line 230 write
  `φ_l(h_j; m_i, Ω_i)` in the denominator rather than `φ_l(h_j; m_l, Ω_l)`, and Algorithm 1 omits
  the iteration index `k` on `ω_l`. `emResponsibility` uses the standard Bayesian posterior
  denominator `φ_l(h_j; m_l, Ω_l)` (see `Errata.lean` for counterexamples to the literal text).
* Compiled Eq. `(11)` (`Lopez_Martinez_WCL2021-0814.tex:210`) writes `log(x_j^2)` for `log(h_j^2)`
  and leaves `Ω_i` unindexed inside `Δ_i^k`; Algorithm 1 line 233 evaluates `Δ_i^k` at `Ω_i^k`
  rather than `Ω_i^{k+1}`, writes `∑_l τ_{1l}^k` rather than `∑_l τ_{il}^k` in the denominator
  of `Δ_i^k`, iterates `j < t` instead of `j ≤ t`, and writes the stopping inequality `< ε` as
  the `while`-loop continuation guard instead of its negation.
-/

public section

noncomputable section

open Real MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2103_13525

/-! ### Two-Component Nakagami-m Mixture PDF and Measure (Compiled Eq. (9)) -/

section NakagamiMixture

/-- Algebraic single-component Nakagami-`m` density expression
`m^m * r^(2m) * exp(-m * r^2 / Ω) / (2⁻¹ * Γ(m) * Ω^m * r)`. -/
@[nolint defsWithUnderscore]
def nakagamiTermPDF (m Ω r : ℝ) : ℝ :=
  m ^ m * r ^ (2 * m) * Real.exp (-(m * r ^ 2 / Ω)) / (2⁻¹ * Real.Gamma m * Ω ^ m * r)

/-- Definitional unfolding of `nakagamiTermPDF`. -/
theorem nakagamiTermPDF_def (m Ω r : ℝ) :
    nakagamiTermPDF m Ω r =
      m ^ m * r ^ (2 * m) * Real.exp (-(m * r ^ 2 / Ω)) / (2⁻¹ * Real.Gamma m * Ω ^ m * r) :=
  nakagamiTermPDF.eq_def m Ω r

/-- For positive parameters `m, Ω, r > 0`, `nakagamiTermPDF m Ω r` agrees with
`TauCeti.Probability.nakagamiPDFReal m Ω r`. -/
theorem nakagamiTermPDF_eq_nakagamiPDFReal {m Ω r : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (hr : 0 < r) :
    nakagamiTermPDF m Ω r = nakagamiPDFReal m Ω r := by
  rw [nakagamiTermPDF_def, nakagamiPDFReal_of_pos hm hΩ hr]
  have hpow_div : (m / Ω) ^ m = m ^ m / Ω ^ m := Real.div_rpow hm.le hΩ.le m
  have hr_pow : r ^ (2 * m - 1) = r ^ (2 * m) / r := by
    rw [Real.rpow_sub hr, Real.rpow_one]
  have hgamma_ne : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hΩm_ne : Ω ^ m ≠ 0 := (Real.rpow_pos_of_pos hΩ m).ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hexp : Real.exp (-(m * r ^ 2 / Ω)) = Real.exp (-(m / Ω * r ^ 2)) := by
    congr 1
    ring
  rw [hpow_div, hr_pow, hexp]
  field_simp

/-- Two-component Nakagami-`m` mixture density
`f_h(r) = ∑_{i=0}^1 ω_i * nakagamiTermPDF (m_i) (Ω_i) r`. -/
@[nolint defsWithUnderscore]
def nakagamiMixturePDF (ω m Ω : Fin 2 → ℝ) (r : ℝ) : ℝ :=
  ∑ i : Fin 2, ω i * nakagamiTermPDF (m i) (Ω i) r

/-- Definitional unfolding of `nakagamiMixturePDF`. -/
theorem nakagamiMixturePDF_def (ω m Ω : Fin 2 → ℝ) (r : ℝ) :
    nakagamiMixturePDF ω m Ω r = ∑ i : Fin 2, ω i * nakagamiTermPDF (m i) (Ω i) r :=
  nakagamiMixturePDF.eq_def ω m Ω r

/-- For positive parameters and `r > 0`, `nakagamiMixturePDF` agrees with
`ProbabilityTheory.mixtureDensity ω (fun i ↦ nakagamiPDFReal (m i) (Ω i)) r`. -/
theorem nakagamiMixturePDF_eq_mixtureDensity {ω m Ω : Fin 2 → ℝ}
    (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i) {r : ℝ} (hr : 0 < r) :
    nakagamiMixturePDF ω m Ω r =
      mixtureDensity ω (fun i ↦ nakagamiPDFReal (m i) (Ω i)) r := by
  rw [nakagamiMixturePDF_def, mixtureDensity_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nakagamiTermPDF_eq_nakagamiPDFReal (hm i) (hΩ i) hr]

/-- Canonical two-component Nakagami-`m` mixture measure on `ℝ`. -/
@[nolint defsWithUnderscore]
def nakagamiMixtureMeasure (ω m Ω : Fin 2 → ℝ) : Measure ℝ :=
  mixtureMeasure ω (fun i ↦ nakagamiMeasure (m i) (Ω i))

/-- Definitional unfolding of `nakagamiMixtureMeasure`. -/
theorem nakagamiMixtureMeasure_def (ω m Ω : Fin 2 → ℝ) :
    nakagamiMixtureMeasure ω m Ω = mixtureMeasure ω (fun i ↦ nakagamiMeasure (m i) (Ω i)) :=
  nakagamiMixtureMeasure.eq_def ω m Ω

/-- For simplex weights and positive shape/spread parameters, `nakagamiMixtureMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_nakagamiMixtureMeasure {ω m Ω : Fin 2 → ℝ}
    (hω₀ : ∀ i, 0 ≤ ω i) (hω₁ : ∑ i, ω i = 1) (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i) :
    IsProbabilityMeasure (nakagamiMixtureMeasure ω m Ω) := by
  have hprob : ∀ i, IsProbabilityMeasure (nakagamiMeasure (m i) (Ω i)) := fun i ↦
    isProbabilityMeasure_nakagamiMeasure (hm i) (hΩ i)
  rw [nakagamiMixtureMeasure_def]
  exact isProbabilityMeasure_mixtureMeasure hω₀ hω₁ _

private lemma nakagamiMeasure_absolutelyContinuous (m Ω : ℝ) :
    nakagamiMeasure m Ω ≪ volume := by
  rw [nakagamiMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous volume (nakagamiPDF m Ω)

private lemma nullSingletonClass_nakagamiMeasure (m Ω : ℝ) :
    NullSingletonClass (nakagamiMeasure m Ω) := by
  refine ⟨fun x ↦ ?_⟩
  exact nakagamiMeasure_absolutelyContinuous m Ω (by simp)

/-- The two-component Nakagami-`m` mixture measure is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_nakagamiMixtureMeasure (ω m Ω : Fin 2 → ℝ) :
    NullSingletonClass (nakagamiMixtureMeasure ω m Ω) := by
  refine ⟨fun x ↦ ?_⟩
  have hsingle : ∀ i, nakagamiMeasure (m i) (Ω i) {x} = 0 := fun i ↦
    (nullSingletonClass_nakagamiMeasure (m i) (Ω i)).measure_singleton x
  simp [nakagamiMixtureMeasure_def, mixtureMeasure_apply, hsingle]

/-- Lebesgue density representation of `nakagamiMixtureMeasure`: its density is `ENNReal.ofReal`
of `nakagamiMixturePDF` almost everywhere on `(0, ∞)` (and `0` on `(-∞, 0]`). -/
theorem nakagamiMixtureMeasure_eq_withDensity {ω m Ω : Fin 2 → ℝ} (hω₀ : ∀ i, 0 ≤ ω i) :
    nakagamiMixtureMeasure ω m Ω =
      volume.withDensity
        (fun r ↦ ENNReal.ofReal (mixtureDensity ω (fun i ↦ nakagamiPDFReal (m i) (Ω i)) r)) := by
  ext s hs
  rw [nakagamiMixtureMeasure_def, mixtureMeasure_apply, withDensity_apply _ hs]
  have hterm : ∀ i : Fin 2,
      ENNReal.ofReal (ω i) * nakagamiMeasure (m i) (Ω i) s =
        ∫⁻ r in s, ENNReal.ofReal (ω i * nakagamiPDFReal (m i) (Ω i) r) := by
    intro i
    rw [nakagamiMeasure_eq_withDensity, withDensity_apply _ hs,
      ← lintegral_const_mul _ (measurable_nakagamiPDF (m i) (Ω i))]
    refine setLIntegral_congr_fun hs (fun r _ ↦ ?_)
    rw [nakagamiPDF_eq_ofReal, ← ENNReal.ofReal_mul (hω₀ i)]
  rw [Fin.sum_univ_two, hterm 0, hterm 1, ← lintegral_add_left]
  · refine setLIntegral_congr_fun hs (fun r _ ↦ ?_)
    rw [mixtureDensity_apply, Fin.sum_univ_two, ENNReal.ofReal_add]
    · exact mul_nonneg (hω₀ 0) (nakagamiPDFReal_nonneg (m 0) (Ω 0) r)
    · exact mul_nonneg (hω₀ 1) (nakagamiPDFReal_nonneg (m 1) (Ω 1) r)
  · exact (measurable_const.mul (measurable_nakagamiPDFReal (m 0) (Ω 0))).ennreal_ofReal

/-- For simplex weights and positive component parameters, `nakagamiMixturePDF` integrates to `1`
over `(0, ∞)`. -/
theorem integral_nakagamiMixturePDF_Ioi_eq_one {ω m Ω : Fin 2 → ℝ}
    (hω₁ : ∑ i, ω i = 1) (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i) :
    ∫ r in Set.Ioi (0 : ℝ), nakagamiMixturePDF ω m Ω r = 1 := by
  have hcomp : ∀ i : Fin 2, Integrable (nakagamiPDFReal (m i) (Ω i)) volume := fun i ↦
    integrable_of_integral_eq_one (integral_nakagamiPDFReal (hm i) (hΩ i))
  have hcongr : Set.EqOn (nakagamiMixturePDF ω m Ω)
      (mixtureDensity ω (fun i ↦ nakagamiPDFReal (m i) (Ω i))) (Set.Ioi 0) :=
    fun r hr ↦ nakagamiMixturePDF_eq_mixtureDensity hm hΩ hr
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hzero : ∫ r in (Set.Ioi (0 : ℝ))ᶜ,
      mixtureDensity ω (fun i ↦ nakagamiPDFReal (m i) (Ω i)) r = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    have hr' : r ≤ 0 := not_lt.mp hr
    simp [mixtureDensity_apply, nakagamiPDFReal_of_nonpos hr']
  have hint : Integrable (mixtureDensity ω (fun i ↦ nakagamiPDFReal (m i) (Ω i))) volume := by
    simp_rw [mixtureDensity_def, Fin.sum_univ_two]
    exact ((hcomp 0).const_mul (ω 0)).add ((hcomp 1).const_mul (ω 1))
  have htot :
      ∫ r, mixtureDensity ω (fun i ↦ nakagamiPDFReal (m i) (Ω i)) r =
        (∫ r in Set.Ioi (0 : ℝ), mixtureDensity ω (fun i ↦ nakagamiPDFReal (m i) (Ω i)) r) +
          ∫ r in (Set.Ioi (0 : ℝ))ᶜ,
            mixtureDensity ω (fun i ↦ nakagamiPDFReal (m i) (Ω i)) r :=
    (integral_add_compl measurableSet_Ioi hint).symm
  have hfull : ∫ r, mixtureDensity ω (fun i ↦ nakagamiPDFReal (m i) (Ω i)) r = 1 := by
    simp_rw [mixtureDensity_def, Fin.sum_univ_two]
    rw [integral_add ((hcomp 0).const_mul (ω 0)) ((hcomp 1).const_mul (ω 1)),
      integral_const_mul, integral_const_mul, integral_nakagamiPDFReal (hm 0) (hΩ 0),
      integral_nakagamiPDFReal (hm 1) (hΩ 1), mul_one, mul_one]
    simpa [Fin.sum_univ_two] using hω₁
  linarith

/-- Negative half-line has zero mass under `nakagamiMixtureMeasure`. -/
theorem nakagamiMixtureMeasure_Iio_zero (ω m Ω : Fin 2 → ℝ) :
    nakagamiMixtureMeasure ω m Ω (Set.Iio 0) = 0 := by
  have hsub : ∀ i : Fin 2, nakagamiMeasure (m i) (Ω i) (Set.Iio 0) = 0 := by
    intro i
    rw [nakagamiMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iio]
    have hzero : Set.EqOn (nakagamiPDF (m i) (Ω i)) 0 (Set.Iio 0) :=
      fun r hr ↦ nakagamiPDF_of_nonpos hr.le
    rw [setLIntegral_congr_fun measurableSet_Iio hzero]
    simp
  simp [nakagamiMixtureMeasure_def, mixtureMeasure_apply, hsub]

/-- Exact CDF of `nakagamiMixtureMeasure` in terms of `TauCeti.regularizedGamma`. -/
theorem cdf_nakagamiMixtureMeasure_eq {ω m Ω : Fin 2 → ℝ}
    (hω₀ : ∀ i, 0 ≤ ω i) (hω₁ : ∑ i, ω i = 1) (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i)
    (x : ℝ) :
    cdf (nakagamiMixtureMeasure ω m Ω) x =
      if x < 0 then 0 else
        ∑ i : Fin 2, ω i * TauCeti.regularizedGamma (m i) (m i / Ω i * x ^ 2) := by
  have hprob_mix := isProbabilityMeasure_nakagamiMixtureMeasure hω₀ hω₁ hm hΩ
  have hprob_comp : ∀ i, IsProbabilityMeasure (nakagamiMeasure (m i) (Ω i)) := fun i ↦
    isProbabilityMeasure_nakagamiMeasure (hm i) (hΩ i)
  rw [cdf_eq_real, Measure.real, nakagamiMixtureMeasure_def, mixtureMeasure_apply]
  have hfin : ∀ i : Fin 2, nakagamiMeasure (m i) (Ω i) (Set.Iic x) ≠ ⊤ :=
    fun i ↦ measure_ne_top _ _
  rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)]
  have hterms :
      ∑ i : Fin 2, (ENNReal.ofReal (ω i) * nakagamiMeasure (m i) (Ω i) (Set.Iic x)).toReal =
        ∑ i : Fin 2, ω i * cdf (nakagamiMeasure (m i) (Ω i)) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hω₀ i), ← Measure.real, ← cdf_eq_real]
  rw [hterms]
  by_cases hx : x < 0
  · simp [hx, cdf_nakagamiMeasure_eq (hm _) (hΩ _)]
  · simp [hx, cdf_nakagamiMeasure_eq (hm _) (hΩ _)]

end NakagamiMixture

/-! ### Expectation-Maximization (EM) Parameter Updates (Compiled Eqs. (10)–(11) & Algorithm 1) -/

section EMUpdates

/-- Bayesian E-step posterior membership responsibility `τ_{ij}` (compiled Eq. `(10)` and
Algorithm 1, `Lopez_Martinez_WCL2021-0814.tex:203-206,230`, using component parameters `(m_l, Ω_l)`
in the denominator) of mixture component `i` for sample `h j`, returning `0` if the mixture density
denominator vanishes. -/
@[nolint defsWithUnderscore]
def emResponsibility {t : ℕ} (ω m Ω : Fin 2 → ℝ) (h : Fin t → ℝ) (i : Fin 2) (j : Fin t) : ℝ :=
  ω i * nakagamiPDFReal (m i) (Ω i) (h j) /
    ∑ l : Fin 2, ω l * nakagamiPDFReal (m l) (Ω l) (h j)

/-- Definitional unfolding of `emResponsibility`. -/
theorem emResponsibility_def {t : ℕ} (ω m Ω : Fin 2 → ℝ) (h : Fin t → ℝ) (i : Fin 2)
    (j : Fin t) :
    emResponsibility ω m Ω h i j =
      ω i * nakagamiPDFReal (m i) (Ω i) (h j) /
        ∑ l : Fin 2, ω l * nakagamiPDFReal (m l) (Ω l) (h j) :=
  emResponsibility.eq_def ω m Ω h i j

/-- For positive parameters and sample `h j > 0`, `emResponsibility` equals the ratio formed from
`nakagamiTermPDF`. -/
theorem emResponsibility_eq_termPDF {t : ℕ} {ω m Ω : Fin 2 → ℝ}
    (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i) {h : Fin t → ℝ} (j : Fin t) (hj : 0 < h j)
    (i : Fin 2) :
    emResponsibility ω m Ω h i j =
      ω i * nakagamiTermPDF (m i) (Ω i) (h j) /
        ∑ l : Fin 2, ω l * nakagamiTermPDF (m l) (Ω l) (h j) := by
  rw [emResponsibility_def, nakagamiTermPDF_eq_nakagamiPDFReal (hm i) (hΩ i) hj]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [nakagamiTermPDF_eq_nakagamiPDFReal (hm l) (hΩ l) hj]

/-- E-step responsibilities are nonnegative when mixture weights are nonnegative. -/
theorem emResponsibility_nonneg {t : ℕ} {ω m Ω : Fin 2 → ℝ} (hω : ∀ i, 0 ≤ ω i)
    (h : Fin t → ℝ) (i : Fin 2) (j : Fin t) :
    0 ≤ emResponsibility ω m Ω h i j := by
  rw [emResponsibility_def]
  refine div_nonneg (mul_nonneg (hω i) (nakagamiPDFReal_nonneg (m i) (Ω i) (h j))) ?_
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hω l) (nakagamiPDFReal_nonneg (m l) (Ω l) (h j))

/-- E-step responsibilities sum to `1` for every positive sample when weights lie on the simplex
and shape/spread parameters are positive. -/
theorem emResponsibility_sum_eq_one {t : ℕ} {ω m Ω : Fin 2 → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hω_sum : ∑ i, ω i = 1) (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i)
    {h : Fin t → ℝ} (j : Fin t) (hj : 0 < h j) :
    ∑ i : Fin 2, emResponsibility ω m Ω h i j = 1 := by
  have hden_pos : 0 < ∑ l : Fin 2, ω l * nakagamiPDFReal (m l) (Ω l) (h j) := by
    have hex : ∃ i : Fin 2, 0 < ω i := by
      by_contra hno
      push Not at hno
      have h0 : ∑ i : Fin 2, ω i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hno i) (hω i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have hterm_pos : 0 < ω i₀ * nakagamiPDFReal (m i₀) (Ω i₀) (h j) :=
      mul_pos hi₀ ((nakagamiPDFReal_pos_iff (hm i₀) (hΩ i₀)).mpr hj)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun l _ ↦ mul_nonneg (hω l) (nakagamiPDFReal_nonneg _ _ _))
        (Finset.mem_univ i₀))
  simp_rw [emResponsibility_def, ← Finset.sum_div]
  exact div_self hden_pos.ne'

/-- M-step mixture weight update `(1 / t) ∑_{j} τ_{ij}` averaging responsibilities across `t`
samples. -/
@[nolint defsWithUnderscore]
def emWeightUpdate {t : ℕ} (τ : Fin 2 → Fin t → ℝ) (i : Fin 2) : ℝ :=
  (∑ j : Fin t, τ i j) / t

/-- Definitional unfolding of `emWeightUpdate`. -/
theorem emWeightUpdate_def {t : ℕ} (τ : Fin 2 → Fin t → ℝ) (i : Fin 2) :
    emWeightUpdate τ i = (∑ j : Fin t, τ i j) / t :=
  emWeightUpdate.eq_def τ i

/-- M-step weights are nonnegative when responsibilities are nonnegative. -/
theorem emWeightUpdate_nonneg {t : ℕ} {τ : Fin 2 → Fin t → ℝ}
    (hτ : ∀ i j, 0 ≤ τ i j) (i : Fin 2) :
    0 ≤ emWeightUpdate τ i := by
  rw [emWeightUpdate_def]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ hτ i j) (Nat.cast_nonneg t)

/-- M-step weights sum to `1` for `t > 0` whenever responsibilities sum to `1` per sample. -/
theorem emWeightUpdate_sum_eq_one {t : ℕ} (ht : 0 < t) {τ : Fin 2 → Fin t → ℝ}
    (hsum : ∀ j, ∑ i : Fin 2, τ i j = 1) :
    ∑ i : Fin 2, emWeightUpdate τ i = 1 := by
  simp_rw [emWeightUpdate_def, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr ht.ne')

/-- M-step responsibility-weighted second-moment update `(∑_j τ_{ij} h_j^2) / (∑_j τ_{ij})`. -/
@[nolint defsWithUnderscore]
def emScaleUpdate {t : ℕ} (τ : Fin 2 → Fin t → ℝ) (h : Fin t → ℝ) (i : Fin 2) : ℝ :=
  (∑ j : Fin t, τ i j * h j ^ 2) / ∑ j : Fin t, τ i j

/-- Definitional unfolding of `emScaleUpdate`. -/
theorem emScaleUpdate_def {t : ℕ} (τ : Fin 2 → Fin t → ℝ) (h : Fin t → ℝ) (i : Fin 2) :
    emScaleUpdate τ h i = (∑ j : Fin t, τ i j * h j ^ 2) / ∑ j : Fin t, τ i j :=
  emScaleUpdate.eq_def τ h i

/-- M-step mean-power update is strictly positive for positive samples and nonzero responsibility
mass. -/
theorem emScaleUpdate_pos {t : ℕ} {τ : Fin 2 → Fin t → ℝ} {i : Fin 2}
    (hτ : ∀ j, 0 ≤ τ i j) (hτ_sum : 0 < ∑ j : Fin t, τ i j)
    {h : Fin t → ℝ} (hh : ∀ j, 0 < h j) :
    0 < emScaleUpdate τ h i := by
  rw [emScaleUpdate_def]
  refine div_pos ?_ hτ_sum
  have hex : ∃ j : Fin t, 0 < τ i j := by
    by_contra hno
    push Not at hno
    have h0 : ∑ j : Fin t, τ i j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hno j) (hτ j)
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  have hterm : 0 < τ i j₀ * h j₀ ^ 2 := mul_pos hj₀ (sq_pos_of_pos (hh j₀))
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hτ j) (sq_nonneg (h j))) (Finset.mem_univ j₀))

/-- Responsibility-weighted log-moment gap
`(∑_j τ_{ij} (log Ω_next - log (h_j^2))) / (∑_j τ_{ij})` for component `i`. -/
@[nolint defsWithUnderscore]
def emDelta {t : ℕ} (τ : Fin 2 → Fin t → ℝ) (Ω_next : ℝ) (h : Fin t → ℝ) (i : Fin 2) : ℝ :=
  (∑ j : Fin t, τ i j * (Real.log Ω_next - Real.log (h j ^ 2))) / ∑ j : Fin t, τ i j

/-- Definitional unfolding of `emDelta`. -/
theorem emDelta_def {t : ℕ} (τ : Fin 2 → Fin t → ℝ) (Ω_next : ℝ) (h : Fin t → ℝ) (i : Fin 2) :
    emDelta τ Ω_next h i =
      (∑ j : Fin t, τ i j * (Real.log Ω_next - Real.log (h j ^ 2))) / ∑ j : Fin t, τ i j :=
  emDelta.eq_def τ Ω_next h i

/-- Weighted Jensen inequality for `log`: when `Ω_next = emScaleUpdate τ h i` and all samples are
nonzero, `0 ≤ emDelta τ Ω_next h i`. -/
theorem emDelta_nonneg {t : ℕ} {τ : Fin 2 → Fin t → ℝ} {i : Fin 2}
    (hτ : ∀ j, 0 ≤ τ i j) (hτ_sum : 0 < ∑ j : Fin t, τ i j)
    {h : Fin t → ℝ} (hh : ∀ j, 0 < h j) :
    0 ≤ emDelta τ (emScaleUpdate τ h i) h i := by
  let Ω' := emScaleUpdate τ h i
  have hΩ' : 0 < Ω' := emScaleUpdate_pos hτ hτ_sum hh
  have hbound : ∀ j : Fin t,
      τ i j * (Real.log (h j ^ 2) - Real.log Ω') ≤ τ i j * (h j ^ 2 / Ω' - 1) := by
    intro j
    have hlog : Real.log (h j ^ 2) - Real.log Ω' ≤ h j ^ 2 / Ω' - 1 := by
      rw [← Real.log_div (sq_pos_of_pos (hh j)).ne' hΩ'.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos (hh j)) hΩ')
    exact mul_le_mul_of_nonneg_left hlog (hτ j)
  have hsum_le :
      ∑ j : Fin t, τ i j * (Real.log (h j ^ 2) - Real.log Ω') ≤
        ∑ j : Fin t, τ i j * (h j ^ 2 / Ω' - 1) :=
    Finset.sum_le_sum fun j _ ↦ hbound j
  have hrhs_zero : ∑ j : Fin t, τ i j * (h j ^ 2 / Ω' - 1) = 0 := by
    have hsplit :
        ∑ j : Fin t, τ i j * (h j ^ 2 / Ω' - 1) =
          (∑ j : Fin t, τ i j * h j ^ 2) / Ω' - ∑ j : Fin t, τ i j := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_div_assoc', ← Finset.sum_div]
    rw [hsplit]
    have hdiv : (∑ j : Fin t, τ i j * h j ^ 2) / Ω' = ∑ j : Fin t, τ i j := by
      refine (div_eq_iff hΩ'.ne').mpr ?_
      rw [mul_comm, show Ω' = emScaleUpdate τ h i from rfl, emScaleUpdate_def,
        div_mul_cancel₀ _ hτ_sum.ne']
    linarith
  have hneg : 0 ≤ ∑ j : Fin t, τ i j * (Real.log Ω' - Real.log (h j ^ 2)) := by
    have : ∑ j : Fin t, τ i j * (Real.log Ω' - Real.log (h j ^ 2)) =
        -(∑ j : Fin t, τ i j * (Real.log (h j ^ 2) - Real.log Ω')) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  rw [emDelta_def]
  exact div_nonneg hneg hτ_sum.le

/-- Strict positivity of `emDelta`: if two positive-responsibility samples have distinct squared
magnitudes `h j₀ ^ 2 ≠ h j₁ ^ 2`, then `0 < emDelta τ (emScaleUpdate τ h i) h i`. -/
theorem emDelta_pos_of_exists_ne {t : ℕ} {τ : Fin 2 → Fin t → ℝ} {i : Fin 2}
    (hτ : ∀ j, 0 ≤ τ i j) (hτ_sum : 0 < ∑ j : Fin t, τ i j)
    {h : Fin t → ℝ} (hh : ∀ j, 0 < h j)
    (hne : ∃ j₀ j₁ : Fin t, 0 < τ i j₀ ∧ 0 < τ i j₁ ∧ h j₀ ^ 2 ≠ h j₁ ^ 2) :
    0 < emDelta τ (emScaleUpdate τ h i) h i := by
  let Ω' := emScaleUpdate τ h i
  have hΩ' : 0 < Ω' := emScaleUpdate_pos hτ hτ_sum hh
  obtain ⟨j₀, j₁, hj₀, hj₁, hneq⟩ := hne
  have hex : ∃ k : Fin t, 0 < τ i k ∧ h k ^ 2 ≠ Ω' := by
    by_cases h0 : h j₀ ^ 2 = Ω'
    · exact ⟨j₁, hj₁, fun h1 ↦ hneq (h0.trans h1.symm)⟩
    · exact ⟨j₀, hj₀, h0⟩
  obtain ⟨k, hk_pos, hk_ne⟩ := hex
  have hbound : ∀ j : Fin t,
      τ i j * (Real.log (h j ^ 2) - Real.log Ω') ≤ τ i j * (h j ^ 2 / Ω' - 1) := by
    intro j
    have hlog : Real.log (h j ^ 2) - Real.log Ω' ≤ h j ^ 2 / Ω' - 1 := by
      rw [← Real.log_div (sq_pos_of_pos (hh j)).ne' hΩ'.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos (hh j)) hΩ')
    exact mul_le_mul_of_nonneg_left hlog (hτ j)
  have hstrict :
      τ i k * (Real.log (h k ^ 2) - Real.log Ω') < τ i k * (h k ^ 2 / Ω' - 1) := by
    have hdiv_ne : h k ^ 2 / Ω' ≠ 1 := by
      intro heq
      exact hk_ne (by rw [← div_mul_cancel₀ (h k ^ 2) hΩ'.ne', heq, one_mul])
    have hlog_lt : Real.log (h k ^ 2) - Real.log Ω' < h k ^ 2 / Ω' - 1 := by
      rw [← Real.log_div (sq_pos_of_pos (hh k)).ne' hΩ'.ne']
      exact Real.log_lt_sub_one_of_pos (div_pos (sq_pos_of_pos (hh k)) hΩ') hdiv_ne
    exact mul_lt_mul_of_pos_left hlog_lt hk_pos
  have hsum_lt :
      ∑ j : Fin t, τ i j * (Real.log (h j ^ 2) - Real.log Ω') <
        ∑ j : Fin t, τ i j * (h j ^ 2 / Ω' - 1) :=
    Finset.sum_lt_sum (fun j _ ↦ hbound j) ⟨k, Finset.mem_univ k, hstrict⟩
  have hrhs_zero : ∑ j : Fin t, τ i j * (h j ^ 2 / Ω' - 1) = 0 := by
    have hsplit :
        ∑ j : Fin t, τ i j * (h j ^ 2 / Ω' - 1) =
          (∑ j : Fin t, τ i j * h j ^ 2) / Ω' - ∑ j : Fin t, τ i j := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_div_assoc', ← Finset.sum_div]
    rw [hsplit]
    have hdiv : (∑ j : Fin t, τ i j * h j ^ 2) / Ω' = ∑ j : Fin t, τ i j := by
      refine (div_eq_iff hΩ'.ne').mpr ?_
      rw [mul_comm, show Ω' = emScaleUpdate τ h i from rfl, emScaleUpdate_def,
        div_mul_cancel₀ _ hτ_sum.ne']
    linarith
  have hpos_num : 0 < ∑ j : Fin t, τ i j * (Real.log Ω' - Real.log (h j ^ 2)) := by
    have : ∑ j : Fin t, τ i j * (Real.log Ω' - Real.log (h j ^ 2)) =
        -(∑ j : Fin t, τ i j * (Real.log (h j ^ 2) - Real.log Ω')) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  rw [emDelta_def]
  exact div_pos hpos_num hτ_sum

/-- Greenwood–Durand M-step shape estimator `(1 + √(1 + 4 Δ / 3)) / (4 Δ)` for the Nakagami
fading parameter. -/
@[nolint defsWithUnderscore]
def emShapeUpdate (Δ : ℝ) : ℝ :=
  (1 + √(1 + 4 * Δ / 3)) / (4 * Δ)

/-- Definitional unfolding of `emShapeUpdate`. -/
theorem emShapeUpdate_def (Δ : ℝ) :
    emShapeUpdate Δ = (1 + √(1 + 4 * Δ / 3)) / (4 * Δ) :=
  emShapeUpdate.eq_def Δ

/-- For `0 < Δ`, the M-step shape update `emShapeUpdate Δ` is strictly positive. -/
theorem emShapeUpdate_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < emShapeUpdate Δ := by
  rw [emShapeUpdate_def]
  positivity

/-- Exact Greenwood–Durand quadratic identity `12 * Δ * m^2 - 6 * m - 1 = 0` satisfied by
`m = emShapeUpdate Δ` for `0 < Δ`. -/
theorem emShapeUpdate_spec {Δ : ℝ} (hΔ : 0 < Δ) :
    12 * Δ * emShapeUpdate Δ ^ 2 - 6 * emShapeUpdate Δ - 1 = 0 := by
  have h4Δ : 4 * Δ ≠ 0 := mul_ne_zero (by norm_num) hΔ.ne'
  have hm : 4 * Δ * emShapeUpdate Δ - 1 = √(1 + 4 * Δ / 3) := by
    rw [emShapeUpdate_def, mul_div_cancel₀ _ h4Δ]
    ring
  have hsq : (4 * Δ * emShapeUpdate Δ - 1) ^ 2 = 1 + 4 * Δ / 3 := by
    rw [hm, Real.sq_sqrt (by positivity)]
  have hmul : 4 * Δ * (12 * Δ * emShapeUpdate Δ ^ 2 - 6 * emShapeUpdate Δ - 1) = 0 := by
    calc
      4 * Δ * (12 * Δ * emShapeUpdate Δ ^ 2 - 6 * emShapeUpdate Δ - 1)
        = 3 * ((4 * Δ * emShapeUpdate Δ - 1) ^ 2 - (1 + 4 * Δ / 3)) := by ring
      _ = 0 := by rw [hsq, sub_self, mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_left h4Δ

/-- Companion reciprocal identity `1 / (2 * m) + 1 / (12 * m^2) = Δ` satisfied by
`m = emShapeUpdate Δ` for `0 < Δ`. -/
theorem emShapeUpdate_inv_eq {Δ : ℝ} (hΔ : 0 < Δ) :
    1 / (2 * emShapeUpdate Δ) + 1 / (12 * emShapeUpdate Δ ^ 2) = Δ := by
  have hm : emShapeUpdate Δ ≠ 0 := (emShapeUpdate_pos hΔ).ne'
  have h12m : 12 * emShapeUpdate Δ ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hm)
  have h2m : 2 * emShapeUpdate Δ ≠ 0 := mul_ne_zero (by norm_num) hm
  have hmul :
      12 * emShapeUpdate Δ ^ 2 *
          (1 / (2 * emShapeUpdate Δ) + 1 / (12 * emShapeUpdate Δ ^ 2)) =
        12 * emShapeUpdate Δ ^ 2 * Δ := by
    have hterm1 :
        12 * emShapeUpdate Δ ^ 2 * (1 / (2 * emShapeUpdate Δ)) = 6 * emShapeUpdate Δ := by
      calc
        12 * emShapeUpdate Δ ^ 2 * (1 / (2 * emShapeUpdate Δ))
          = 6 * emShapeUpdate Δ * (2 * emShapeUpdate Δ * (1 / (2 * emShapeUpdate Δ))) := by
              ring
        _ = 6 * emShapeUpdate Δ * 1 := by rw [mul_div_cancel₀ _ h2m]
        _ = 6 * emShapeUpdate Δ := by ring
    have hterm2 :
        12 * emShapeUpdate Δ ^ 2 * (1 / (12 * emShapeUpdate Δ ^ 2)) = 1 :=
      mul_div_cancel₀ _ h12m
    have hspec := emShapeUpdate_spec hΔ
    rw [mul_add, hterm1, hterm2]
    calc
      6 * emShapeUpdate Δ + 1
        = 12 * Δ * emShapeUpdate Δ ^ 2 -
            (12 * Δ * emShapeUpdate Δ ^ 2 - 6 * emShapeUpdate Δ - 1) := by ring
      _ = 12 * emShapeUpdate Δ ^ 2 * Δ := by rw [hspec, sub_zero]; ring
  exact mul_left_cancel₀ h12m hmul

/-- Combined Expectation-Maximization update map `(ω, m, Ω) ↦ (ω', m', Ω')` for a two-component
Nakagami-`m` mixture on sample vector `h` (compiled Eqs. `(10)`–`(11)` and Algorithm 1,
`Lopez_Martinez_WCL2021-0814.tex:203-244`). -/
@[nolint defsWithUnderscore]
def emStep {t : ℕ} (h : Fin t → ℝ) (ω m Ω : Fin 2 → ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let τ : Fin 2 → Fin t → ℝ := fun i j ↦ emResponsibility ω m Ω h i j
  let ω' : Fin 2 → ℝ := fun i ↦ emWeightUpdate τ i
  let Ω' : Fin 2 → ℝ := fun i ↦ emScaleUpdate τ h i
  let m' : Fin 2 → ℝ := fun i ↦ emShapeUpdate (emDelta τ (Ω' i) h i)
  (ω', m', Ω')

/-- Definitional unfolding of `emStep`. -/
theorem emStep_def {t : ℕ} (h : Fin t → ℝ) (ω m Ω : Fin 2 → ℝ) :
    emStep h ω m Ω =
      (fun i ↦ emWeightUpdate (fun i' j ↦ emResponsibility ω m Ω h i' j) i,
       fun i ↦ emShapeUpdate
         (emDelta (fun i' j ↦ emResponsibility ω m Ω h i' j)
           (emScaleUpdate (fun i' j ↦ emResponsibility ω m Ω h i' j) h i) h i),
       fun i ↦ emScaleUpdate (fun i' j ↦ emResponsibility ω m Ω h i' j) h i) :=
  emStep.eq_def h ω m Ω

/-- A single EM step preserves simplex weights when `t > 0`, samples are positive, and
initial parameters are valid. -/
theorem emStep_weights_simplex {t : ℕ} (ht : 0 < t) {h : Fin t → ℝ} (hh : ∀ j, 0 < h j)
    {ω m Ω : Fin 2 → ℝ} (hω₀ : ∀ i, 0 ≤ ω i) (hω₁ : ∑ i, ω i = 1)
    (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i) :
    (∀ i, 0 ≤ (emStep h ω m Ω).1 i) ∧ ∑ i, (emStep h ω m Ω).1 i = 1 := by
  rw [emStep_def]
  refine ⟨fun i ↦ emWeightUpdate_nonneg (fun i' j ↦ emResponsibility_nonneg hω₀ h i' j) i, ?_⟩
  exact emWeightUpdate_sum_eq_one ht fun j ↦
    emResponsibility_sum_eq_one hω₀ hω₁ hm hΩ j (hh j)

private theorem emResponsibility_pos {t : ℕ} {ω m Ω : Fin 2 → ℝ} (hω₀ : ∀ l, 0 ≤ ω l)
    (hm : ∀ l, 0 < m l) (hΩ : ∀ l, 0 < Ω l) {i : Fin 2} (hωi : 0 < ω i)
    {h : Fin t → ℝ} {j : Fin t} (hj : 0 < h j) :
    0 < emResponsibility ω m Ω h i j := by
  rw [emResponsibility_def]
  have hnum : 0 < ω i * nakagamiPDFReal (m i) (Ω i) (h j) :=
    mul_pos hωi ((nakagamiPDFReal_pos_iff (hm i) (hΩ i)).mpr hj)
  have hden : 0 < ∑ l : Fin 2, ω l * nakagamiPDFReal (m l) (Ω l) (h j) :=
    lt_of_lt_of_le hnum
      (Finset.single_le_sum
        (fun l _ ↦ mul_nonneg (hω₀ l) (nakagamiPDFReal_nonneg (m l) (Ω l) (h j)))
        (Finset.mem_univ i))
  exact div_pos hnum hden

/-- A single EM step produces strictly positive updated spread parameters `(emStep h ω m Ω).2.2 i`
for any component `i` with `0 < ω i` whenever `t > 0`, samples are positive, and initial
parameters are valid. -/
theorem emStep_scale_pos {t : ℕ} (ht : 0 < t) {h : Fin t → ℝ} (hh : ∀ j, 0 < h j)
    {ω m Ω : Fin 2 → ℝ} (hω₀ : ∀ l, 0 ≤ ω l) (hm : ∀ l, 0 < m l) (hΩ : ∀ l, 0 < Ω l)
    {i : Fin 2} (hωi : 0 < ω i) :
    0 < (emStep h ω m Ω).2.2 i := by
  rw [emStep_def]
  let j₀ : Fin t := ⟨0, ht⟩
  have hτ_sum : 0 < ∑ j : Fin t, emResponsibility ω m Ω h i j :=
    lt_of_lt_of_le (emResponsibility_pos hω₀ hm hΩ hωi (hh j₀))
      (Finset.single_le_sum (fun j _ ↦ emResponsibility_nonneg hω₀ h i j) (Finset.mem_univ j₀))
  exact emScaleUpdate_pos (fun j ↦ emResponsibility_nonneg hω₀ h i j) hτ_sum hh

/-- A single EM step produces strictly positive updated shape parameters `(emStep h ω m Ω).2.1 i`
for any component `i` with `0 < ω i` whenever samples are positive, initial parameters are valid,
and two samples have distinct squared magnitudes. -/
theorem emStep_shape_pos {t : ℕ} {h : Fin t → ℝ} (hh : ∀ j, 0 < h j)
    {ω m Ω : Fin 2 → ℝ} (hω₀ : ∀ l, 0 ≤ ω l) (hm : ∀ l, 0 < m l) (hΩ : ∀ l, 0 < Ω l)
    {i : Fin 2} (hωi : 0 < ω i) (hne : ∃ j₀ j₁ : Fin t, h j₀ ^ 2 ≠ h j₁ ^ 2) :
    0 < (emStep h ω m Ω).2.1 i := by
  rw [emStep_def]
  obtain ⟨j₀, j₁, hneq⟩ := hne
  have hτ_pos : ∀ j : Fin t, 0 < emResponsibility ω m Ω h i j :=
    fun j ↦ emResponsibility_pos hω₀ hm hΩ hωi (hh j)
  have hτ_sum : 0 < ∑ j : Fin t, emResponsibility ω m Ω h i j :=
    lt_of_lt_of_le (hτ_pos j₀)
      (Finset.single_le_sum (fun j _ ↦ emResponsibility_nonneg hω₀ h i j) (Finset.mem_univ j₀))
  exact emShapeUpdate_pos
    (emDelta_pos_of_exists_ne (fun j ↦ emResponsibility_nonneg hω₀ h i j) hτ_sum hh
      ⟨j₀, j₁, hτ_pos j₀, hτ_pos j₁, hneq⟩)

/-- A single EM step preserves strictly positive weights on the simplex when `t > 0`, samples are
positive, and initial parameters are strictly positive. -/
theorem emStep_weights_pos {t : ℕ} (ht : 0 < t) {h : Fin t → ℝ} (hh : ∀ j, 0 < h j)
    {ω m Ω : Fin 2 → ℝ} (hω₀ : ∀ i, 0 < ω i) (hω₁ : ∑ i, ω i = 1)
    (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i) :
    (∀ i, 0 < (emStep h ω m Ω).1 i) ∧ ∑ i, (emStep h ω m Ω).1 i = 1 := by
  have hω_nn : ∀ i, 0 ≤ ω i := fun i ↦ (hω₀ i).le
  refine ⟨fun i ↦ ?_, (emStep_weights_simplex ht hh hω_nn hω₁ hm hΩ).2⟩
  rw [emStep_def]
  dsimp only
  rw [emWeightUpdate_def]
  let j₀ : Fin t := ⟨0, ht⟩
  have hsum : 0 < ∑ j : Fin t, emResponsibility ω m Ω h i j :=
    lt_of_lt_of_le (emResponsibility_pos hω_nn hm hΩ (hω₀ i) (hh j₀))
      (Finset.single_le_sum (fun j _ ↦ emResponsibility_nonneg hω_nn h i j) (Finset.mem_univ j₀))
  exact div_pos hsum (Nat.cast_pos.mpr ht)

/-- `k`-step EM parameter iteration starting from initial weights `ω`, shapes `m`, and mean powers
`Ω` on sample vector `h`. -/
@[nolint defsWithUnderscore]
def emIterate {t : ℕ} (h : Fin t → ℝ) (k : ℕ) (ω m Ω : Fin 2 → ℝ) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (fun p ↦ emStep h p.1 p.2.1 p.2.2)^[k] (ω, m, Ω)

/-- Definitional unfolding of `emIterate`. -/
theorem emIterate_def {t : ℕ} (h : Fin t → ℝ) (k : ℕ) (ω m Ω : Fin 2 → ℝ) :
    emIterate h k ω m Ω = (fun p ↦ emStep h p.1 p.2.1 p.2.2)^[k] (ω, m, Ω) :=
  emIterate.eq_def h k ω m Ω

/-- Zero EM iterations return the initial parameter tuple `(ω, m, Ω)`. -/
@[simp]
theorem emIterate_zero {t : ℕ} (h : Fin t → ℝ) (ω m Ω : Fin 2 → ℝ) :
    emIterate h 0 ω m Ω = (ω, m, Ω) := by
  rw [emIterate_def]
  rfl

/-- Advancing `emIterate` by one step applies `emStep` to the `k`-th iterate. -/
@[simp]
theorem emIterate_succ {t : ℕ} (h : Fin t → ℝ) (k : ℕ) (ω m Ω : Fin 2 → ℝ) :
    emIterate h (k + 1) ω m Ω =
      emStep h (emIterate h k ω m Ω).1 (emIterate h k ω m Ω).2.1 (emIterate h k ω m Ω).2.2 := by
  rw [emIterate_def, emIterate_def, Nat.add_comm k 1, Function.iterate_add_apply]
  rfl

/-- For `t > 0`, positive samples with at least two distinct squared magnitudes, strictly positive
simplex initial weights, and strictly positive initial shapes and scales, every EM iterate `k`
preserves strictly positive simplex weights and strictly positive shapes and scales. -/
theorem emIterate_pos_invariants {t : ℕ} (ht : 0 < t) {h : Fin t → ℝ} (hh : ∀ j, 0 < h j)
    (hne : ∃ j₀ j₁ : Fin t, h j₀ ^ 2 ≠ h j₁ ^ 2) {ω m Ω : Fin 2 → ℝ}
    (hω₀ : ∀ i, 0 < ω i) (hω₁ : ∑ i, ω i = 1) (hm : ∀ i, 0 < m i) (hΩ : ∀ i, 0 < Ω i) (k : ℕ) :
    (∀ i, 0 < (emIterate h k ω m Ω).1 i) ∧
      ∑ i, (emIterate h k ω m Ω).1 i = 1 ∧
      (∀ i, 0 < (emIterate h k ω m Ω).2.1 i) ∧
      (∀ i, 0 < (emIterate h k ω m Ω).2.2 i) := by
  induction k with
  | zero =>
    rw [emIterate_zero]
    exact ⟨hω₀, hω₁, hm, hΩ⟩
  | succ k ih =>
    rcases ih with ⟨hωk₀, hωk₁, hmk, hΩk⟩
    have hωk_nn : ∀ i, 0 ≤ (emIterate h k ω m Ω).1 i := fun i ↦ (hωk₀ i).le
    have hw := emStep_weights_pos ht hh hωk₀ hωk₁ hmk hΩk
    rw [emIterate_succ]
    refine ⟨hw.1, hw.2, fun i ↦ ?_, fun i ↦ ?_⟩
    · exact emStep_shape_pos hh hωk_nn hmk hΩk (hωk₀ i) hne
    · exact emStep_scale_pos ht hh hωk_nn hmk hΩk (hωk₀ i)

/-- Relative-tolerance stopping predicate requiring both component relative parameter changes
`|(Ω'_i - Ω_i) / Ω_i|` and `|(m'_i - m_i) / m_i|` to be strictly below `ε`. -/
@[nolint defsWithUnderscore]
def emRelTolStop (ε : ℝ) (m Ω m_next Ω_next : Fin 2 → ℝ) : Prop :=
  ∀ i : Fin 2, |(Ω_next i - Ω i) / Ω i| < ε ∧ |(m_next i - m i) / m i| < ε

/-- Equivalence lemma for `emRelTolStop`. -/
@[simp]
theorem emRelTolStop_iff (ε : ℝ) (m Ω m_next Ω_next : Fin 2 → ℝ) :
    emRelTolStop ε m Ω m_next Ω_next ↔
      ∀ i : Fin 2, |(Ω_next i - Ω i) / Ω i| < ε ∧ |(m_next i - m i) / m i| < ε := by
  rw [emRelTolStop.eq_def]

end EMUpdates

end Papers.arxiv_2103_13525
