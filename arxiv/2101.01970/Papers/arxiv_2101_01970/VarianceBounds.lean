module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Michael Herty, Dante Kalise,
   Chiara Segala, "Moment-Driven Predictive Control of Mean-Field Collective Dynamics",
   arXiv:2101.01970, https://arxiv.org/abs/2101.01970, DOI: https://doi.org/10.1137/21m1391559.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01970.MeanFieldSystems

import PaperLib.Analysis.ODE.PetrovitschComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Open-Loop Mean-Field Moment Evolution and Bilateral Variance Bounds

Formalizes first-marginal continuity moment identities, scalar exponential ODE solutions, a
Petrovitsch comparison wrapper, and Lemma 3.1 / Proposition 3.2 open-loop moment and variance
results from Section 3.1 of Giacomo Albi, Michael Herty, Dante Kalise, and Chiara Segala,
*Moment-Driven Predictive Control of Mean-Field Collective Dynamics* (`arXiv:2101.01970v2`),
under standard Lean axioms:

1. **First-marginal moment continuity and Petrovitsch variance comparison**:
   `continuousOn_firstMoment_fst`, `continuousOn_secondMoment_fst`,
   `continuousOn_measureVariance_fst`, `continuousOn_doubleIntegral_of_isSupportedInBall`,
   `continuousOn_doubleIntegral_fst_kernel`, `integral_eq_mul_exp_integral_of_hasDerivAt`, and
   `measureVariance_petrovitsch_bounds`.
2. **Open-loop Riccati moment ODEs (Lemma 3.1)**:
   `hasDerivAt_firstMoment_snd_openLoop`, `firstMoment_fst_sub_snd_openLoop`,
   `firstMoment_fst_eq_snd_openLoop`, `hasDerivAt_firstMoment_fst_openLoop`, repaired
   `hasDerivAt_measureVariance_snd_openLoop` and `measureVariance_snd_openLoop_eq`, and
   `hasDerivAt_measureVariance_fst_openLoop`.
3. **Repaired open-loop bilateral variance bounds (Proposition 3.2)**:
   `measureVariance_fst_openLoop_bounds` via `ODE.le_sq_of_hasDerivAt_le_mul_add_mul_sqrt` and
   `ODE.max_zero_sq_le_of_hasDerivAt_ge`.

## Source correspondence
* `arXiv:2101.01970v2` (`AHKS21.tex`):
  * Lemma 3.1 (`\label{lem:sigmaFFA}`, `\eqref{eq:mf_linear_average}`, `\eqref{sigma}`,
    `\eqref{sigmaf}`, lines 348–393): open-loop first-moment and variance ODEs.
  * Proposition 3.2 (`\label{prop:Bounds}`, `\eqref{ul_bounds}`, `\eqref{B}`, lines 408–488):
    open-loop bilateral variance estimates (with repaired `β`, integral limit `t`, and `max 0`).

## Formalization notes
* `\eqref{sigmaf}` (`AHKS21.tex:360`): printed `-2(2\bar p + k_d/\nu)\sigma^2[f]` is repaired to
  `-2(\bar p + k_d/\nu)\sigma^2[f]` in `hasDerivAt_measureVariance_snd_openLoop` and
  `measureVariance_snd_openLoop_eq`.
* `\eqref{B}` and `\eqref{ul_bounds}` (`AHKS21.tex:412,422-423`): integration upper limits
  `t - t₀` are repaired to `t` (`riccatiEnvelopeBPlus`, `riccatiEnvelopeBMinus`) and the
  unguarded lower-bound square `(1 - B⁺)²` is repaired with `max 0 (1 - B⁺)` in
  `measureVariance_fst_openLoop_bounds`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2101_01970

section MomentContinuityAndComparison

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Phase(" d ")" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

private lemma firstMoment_fst_eq_integral {d : ℕ} (lam : Measure (Phase(d))) :
    firstMoment lam.fst = ∫ p, p.1 ∂lam :=
  (integral_fst_eq_firstMoment_fst lam).symm

private lemma secondMoment_fst_eq_integral {d : ℕ} (lam : Measure (Phase(d))) :
    secondMoment lam.fst = ∫ p, ‖p.1‖ ^ 2 ∂lam := by
  rw [secondMoment_def, Measure.fst]
  have hc : Continuous (fun v : Euc(d) ↦ ‖v‖ ^ 2) := continuous_norm.pow 2
  exact integral_map (μ := lam) (measurable_fst (α := Euc(d)) (β := Euc(d))).aemeasurable
    hc.aestronglyMeasurable

/-- Continuity of `t ↦ firstMoment (lam t : Measure _).fst` on `Set.Icc a b`. -/
theorem continuousOn_firstMoment_fst {d : ℕ} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    {a b R : ℝ} (hlam : ContinuousOn lam (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (lam t : Measure (Phase(d))) R) :
    ContinuousOn (fun t ↦ firstMoment (lam t : Measure (Phase(d))).fst) (Set.Icc a b) := by
  have hsum : ∀ t ∈ Set.Icc a b,
      (∑ j : Fin d, (∫ p : Phase(d), p.1 j ∂(lam t : Measure (Phase(d)))) •
        EuclideanSpace.single j (1 : ℝ)) =
        firstMoment (lam t : Measure (Phase(d))).fst := fun t ht ↦ by
    rw [firstMoment_fst_eq_integral]; ext j
    have hproj := (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).integral_comp_comm
      ((hsupp t ht).integrable_of_continuous continuous_fst)
    simp only [EuclideanSpace.coe_proj] at hproj
    rw [← hproj]; simp [Pi.single_apply]
  refine (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_).congr fun t ht ↦ (hsum t ht).symm
  exact (continuousOn_integral_of_isSupportedInBall hlam hsupp
    (((EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).continuous.comp continuous_fst).continuousOn)).smul
    continuousOn_const

/-- Continuity of `t ↦ secondMoment (lam t : Measure _).fst` on `Set.Icc a b`. -/
theorem continuousOn_secondMoment_fst {d : ℕ} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    {a b R : ℝ} (hlam : ContinuousOn lam (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (lam t : Measure (Phase(d))) R) :
    ContinuousOn (fun t ↦ secondMoment (lam t : Measure (Phase(d))).fst) (Set.Icc a b) := by
  simp_rw [secondMoment_fst_eq_integral]
  exact continuousOn_integral_of_isSupportedInBall hlam hsupp
    ((continuous_fst.norm).pow 2).continuousOn

/-- Continuity of `t ↦ measureVariance (lam t : Measure _).fst` on `Set.Icc a b`. -/
theorem continuousOn_measureVariance_fst {d : ℕ} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    {a b R : ℝ} (hlam : ContinuousOn lam (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (lam t : Measure (Phase(d))) R) :
    ContinuousOn (fun t ↦ measureVariance (lam t : Measure (Phase(d))).fst) (Set.Icc a b) := by
  simp_rw [measureVariance_def]
  exact (continuousOn_secondMoment_fst hlam hsupp).sub
    (((continuousOn_firstMoment_fst hlam hsupp).norm).pow 2)

/-- Continuity of `t ↦ ∫ x, ∫ y, Φ x y ∂(μ t) ∂(μ t)` for continuous `Φ` and uniformly
ball-supported continuous probability-measure paths `μ`. -/
theorem continuousOn_doubleIntegral_of_isSupportedInBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : ℝ → ProbabilityMeasure E} {a b R : ℝ} (hμ : ContinuousOn μ (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (μ t : Measure E) R)
    {Φ : E → E → ℝ} (hΦ : Continuous (Function.uncurry Φ)) :
    ContinuousOn (fun t ↦ ∫ x, ∫ y, Φ x y ∂(μ t : Measure E) ∂(μ t : Measure E))
      (Set.Icc a b) := by
  let prodμ : ℝ → ProbabilityMeasure (E × E) := fun t ↦ (μ t).prod (μ t)
  have hP_cont : ContinuousOn prodμ (Set.Icc a b) :=
    ProbabilityMeasure.continuous_prod.comp_continuousOn (hμ.prodMk hμ)
  have hP_supp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (prodμ t : Measure (E × E)) R := fun t ht ↦ by
    dsimp only [prodμ]; rw [ProbabilityMeasure.toMeasure_prod]; exact (hsupp t ht).prod (hsupp t ht)
  have heq : ∀ t ∈ Set.Icc a b,
      (∫ x, ∫ y, Φ x y ∂(μ t : Measure E) ∂(μ t : Measure E)) =
        ∫ z : E × E, Function.uncurry Φ z ∂(prodμ t : Measure (E × E)) := fun t ht ↦ by
    dsimp only [prodμ]; rw [ProbabilityMeasure.toMeasure_prod]
    exact (MeasureTheory.integral_prod (Function.uncurry Φ)
      (((hsupp t ht).prod (hsupp t ht)).integrable_of_continuous hΦ)).symm
  exact (continuousOn_integral_of_isSupportedInBall hP_cont hP_supp hΦ.continuousOn).congr heq

/-- Continuity of the nonlocal kernel quadratic form on the first marginal of `lam`. -/
theorem continuousOn_doubleIntegral_fst_kernel {d : ℕ}
    {lam : ℝ → ProbabilityMeasure (Phase(d))} {a b R : ℝ} (hlam : ContinuousOn lam (Set.Icc a b))
    (hsupp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (lam t : Measure (Phase(d))) R)
    {P : Euc(d) → Euc(d) → ℝ} (hPc : Continuous (Function.uncurry P)) :
    ContinuousOn (fun t ↦ ∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w
        ∂(lam t : Measure (Phase(d))).fst ∂(lam t : Measure (Phase(d))).fst)
      (Set.Icc a b) := by
  let gpm : ℝ → ProbabilityMeasure (Euc(d)) := fun t ↦ (lam t).map Prod.fst
  have hg_cont : ContinuousOn gpm (Set.Icc a b) :=
    (ProbabilityMeasure.continuous_map continuous_fst).comp_continuousOn hlam
  have hg_meas : ∀ t, (gpm t : Measure (Euc(d))) = (lam t : Measure (Phase(d))).fst := fun t ↦ by
    dsimp only [gpm]; rw [ProbabilityMeasure.toMeasure_map (lam t)]; rfl
  have hg_supp : ∀ t ∈ Set.Icc a b, IsSupportedInBall (gpm t : Measure (Euc(d))) R := fun t ht ↦ by
    rw [hg_meas t]; exact (hsupp t ht).fst
  have hΦ : Continuous (Function.uncurry fun v w : Euc(d) ↦ ‖v - w‖ ^ 2 * P v w) :=
    (((continuous_fst.sub continuous_snd).norm).pow 2).mul hPc
  simpa only [hg_meas] using continuousOn_doubleIntegral_of_isSupportedInBall hg_cont hg_supp hΦ

/-- Unique exponential solution `y t = y t₀ * exp (∫ s in t₀..t, q s)` of a scalar linear
ODE `y' = q * y` on `Set.Icc t₀ T`. -/
theorem integral_eq_mul_exp_integral_of_hasDerivAt {t₀ T : ℝ} {y q : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Set.Icc t₀ T)) (hq_cont : ContinuousOn q (Set.Icc t₀ T))
    (hode : ∀ t ∈ Set.Ioo t₀ T, HasDerivAt y (q t * y t) t) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    y t = y t₀ * exp (∫ s in t₀..t, q s) := by
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht.2
  have hsub_oo : Set.Ioo t₀ t ⊆ Set.Ioo t₀ T := Set.Ioo_subset_Ioo_right ht.2
  have hq_ii : IntervalIntegrable q volume t₀ t :=
    (hq_cont.mono hsub).intervalIntegrable_of_Icc ht.1
  have h_le : y t ≤ y t₀ * exp (∫ s in t₀..t, q s) :=
    TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 (hy_cont.mono hsub)
      (hq_cont.mono (Set.Ioo_subset_Icc_self.trans hsub)) hq_ii
      (fun r hr ↦ hode r (hsub_oo hr)) (fun _ _ ↦ le_rfl)
  have h_ge : y t₀ * exp (-(∫ s in t₀..t, -q s)) ≤ y t :=
    TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 (hy_cont.mono hsub)
      (hq_cont.neg.mono (Set.Ioo_subset_Icc_self.trans hsub)) hq_ii.neg
      (fun r hr ↦ hode r (hsub_oo hr)) (fun _ _ ↦ le_of_eq (by ring))
  simp only [intervalIntegral.integral_neg, neg_neg] at h_ge
  exact le_antisymm h_le h_ge

private lemma max_zero_mul_nonneg {c x : ℝ} (hc : 0 ≤ c) : max 0 (c * x) = c * max 0 x := by
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

private lemma petrovitsch_upper_factor {ν t₀ t a r₀ : ℝ} {kd q₀ β : ℝ → ℝ}
    (hq : ∀ s, q₀ s = (kd s / ν) * (r₀ * β s)) :
    (r₀ * exp (a * (t - t₀)) + ∫ s in t₀..t, q₀ s * exp (a * (t - s))) ^ 2 =
      r₀ ^ 2 * exp (2 * a * (t - t₀)) *
        (1 + ν⁻¹ * ∫ s in t₀..t, β s * kd s * exp (-a * (s - t₀))) ^ 2 := by
  have hint_eq : ∫ s in t₀..t, q₀ s * exp (a * (t - s)) =
      r₀ * exp (a * (t - t₀)) *
        (ν⁻¹ * ∫ s in t₀..t, β s * kd s * exp (-a * (s - t₀))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hq s, show exp (a * (t - s)) = exp (a * (t - t₀)) * exp (-a * (s - t₀)) by
      rw [← exp_add]; congr 1; ring]
    ring
  rw [hint_eq, show r₀ * exp (a * (t - t₀)) +
      r₀ * exp (a * (t - t₀)) * (ν⁻¹ * ∫ s in t₀..t, β s * kd s * exp (-a * (s - t₀))) =
      r₀ * exp (a * (t - t₀)) * (1 + ν⁻¹ * ∫ s in t₀..t, β s * kd s * exp (-a * (s - t₀))) by
    ring, mul_pow, mul_pow, show exp (a * (t - t₀)) ^ 2 = exp (2 * a * (t - t₀)) by
    rw [← exp_nat_mul]; congr 1; ring]

private lemma petrovitsch_lower_factor {ν t₀ t b r₀ : ℝ} {kd q₀ β : ℝ → ℝ}
    (hr₀ : 0 ≤ r₀) (hq : ∀ s, q₀ s = (kd s / ν) * (r₀ * β s)) :
    (max 0 (r₀ * exp (-b * (t - t₀)) - ∫ s in t₀..t, q₀ s * exp (-b * (t - s)))) ^ 2 =
      r₀ ^ 2 * exp (-2 * b * (t - t₀)) *
        (max 0 (1 - ν⁻¹ * ∫ s in t₀..t, β s * kd s * exp (b * (s - t₀)))) ^ 2 := by
  have hint_eq : ∫ s in t₀..t, q₀ s * exp (-b * (t - s)) =
      r₀ * exp (-b * (t - t₀)) *
        (ν⁻¹ * ∫ s in t₀..t, β s * kd s * exp (b * (s - t₀))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hq s, show exp (-b * (t - s)) = exp (-b * (t - t₀)) * exp (b * (s - t₀)) by
      rw [← exp_add]; congr 1; ring]
    ring
  rw [hint_eq, show r₀ * exp (-b * (t - t₀)) -
      r₀ * exp (-b * (t - t₀)) * (ν⁻¹ * ∫ s in t₀..t, β s * kd s * exp (b * (s - t₀))) =
      (r₀ * exp (-b * (t - t₀))) *
        (1 - ν⁻¹ * ∫ s in t₀..t, β s * kd s * exp (b * (s - t₀))) by ring,
    max_zero_mul_nonneg (mul_nonneg hr₀ (exp_pos _).le), mul_pow, mul_pow,
    show exp (-b * (t - t₀)) ^ 2 = exp (-2 * b * (t - t₀)) by
      rw [← exp_nat_mul]; congr 1; ring]

/-- General Petrovitsch bilateral variance estimate driven by kernel bounds `[-a, b]` and
correlated control damping `-2 (k_d / ν) ρ √(v_ref · y)`. -/
theorem measureVariance_petrovitsch_bounds {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) {a b ν R : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) (hν : 0 < ν) {kd : ℝ → ℝ} {t₀ T : ℝ}
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hkd_nn : ∀ r ∈ Set.Icc t₀ T, 0 ≤ kd r)
    {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (hsupp : ∀ r ∈ Set.Icc t₀ T, IsSupportedInBall (lam r : Measure (Phase(d))) R)
    {vref : ℝ → ℝ} {β : ℝ → ℝ} (hβ_cont : ContinuousOn β (Set.Icc t₀ T))
    (hβ_nn : ∀ r ∈ Set.Icc t₀ T, 0 ≤ β r)
    (hy_cont : ContinuousOn (fun r ↦ measureVariance (lam r : Measure (Phase(d))).fst)
      (Set.Icc t₀ T))
    (hy_deriv : ∀ r ∈ Set.Ioo t₀ T,
      HasDerivAt (fun s ↦ measureVariance (lam s : Measure (Phase(d))).fst)
        ((-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam r : Measure (Phase(d))).fst
              ∂(lam r : Measure (Phase(d))).fst) -
          2 * (kd r / ν) * jointCorrelation (lam r : Measure (Phase(d))) *
            sqrt (vref r * measureVariance (lam r : Measure (Phase(d))).fst)) r)
    (hvref_sqrt : ∀ r ∈ Set.Icc t₀ T,
      sqrt (vref r * measureVariance (lam r : Measure (Phase(d))).fst) =
        sqrt (measureVariance (lam t₀ : Measure (Phase(d))).fst) * β r *
          sqrt (measureVariance (lam r : Measure (Phase(d))).fst))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    measureVariance (lam t₀ : Measure (Phase(d))).fst * exp (-2 * b * (t - t₀)) *
        (max 0 (1 - ν⁻¹ * ∫ s in t₀..t, β s * kd s * exp (b * (s - t₀)))) ^ 2 ≤
      measureVariance (lam t : Measure (Phase(d))).fst ∧
    measureVariance (lam t : Measure (Phase(d))).fst ≤
      measureVariance (lam t₀ : Measure (Phase(d))).fst * exp (2 * a * (t - t₀)) *
        (1 + ν⁻¹ * ∫ s in t₀..t, β s * kd s * exp (-a * (s - t₀))) ^ 2 := by
  let y : ℝ → ℝ := fun r ↦ measureVariance (lam r : Measure (Phase(d))).fst
  let r₀ : ℝ := sqrt (y t₀)
  let q : ℝ → ℝ := fun r ↦ (kd r / ν) * (r₀ * β r)
  have ht₀ : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hy_nn : ∀ r ∈ Set.Icc t₀ T, 0 ≤ y r := fun r hr ↦ measureVariance_nonneg (hsupp r hr).fst
  have hq_nn : ∀ r ∈ Set.Ioo t₀ T, 0 ≤ q r := fun r hr ↦
    mul_nonneg (div_nonneg (hkd_nn r (Ioo_subset_Icc_self hr)) hν.le)
      (mul_nonneg (sqrt_nonneg _) (hβ_nn r (Ioo_subset_Icc_self hr)))
  have hq_cont : ContinuousOn q (Set.Ioo t₀ T) :=
    ((hkd.div_const ν).mul (continuousOn_const.mul hβ_cont)).mono Ioo_subset_Icc_self
  have hq_int : IntervalIntegrable q volume t₀ T :=
    ((hkd.div_const ν).mul (continuousOn_const.mul hβ_cont)).intervalIntegrable_of_Icc ht₀.2
  have hineq_both : ∀ r ∈ Set.Ioo t₀ T,
      -2 * b * y r - 2 * q r * sqrt (y r) ≤
        ((-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam r : Measure (Phase(d))).fst
            ∂(lam r : Measure (Phase(d))).fst) -
          2 * (kd r / ν) * jointCorrelation (lam r : Measure (Phase(d))) *
            sqrt (vref r * y r)) ∧
      ((-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam r : Measure (Phase(d))).fst
            ∂(lam r : Measure (Phase(d))).fst) -
          2 * (kd r / ν) * jointCorrelation (lam r : Measure (Phase(d))) *
            sqrt (vref r * y r)) ≤
        2 * a * y r + 2 * q r * sqrt (y r) := by
    intro r hr; have hrcc := Ioo_subset_Icc_self hr
    obtain ⟨hker_low, hker_high⟩ := neg_integral_integral_norm_sub_sq_mul_mem_Icc hPm hPb
      (hsupp r hrcc).fst
    have hcorr : |jointCorrelation (lam r : Measure (Phase(d)))| ≤ 1 :=
      abs_jointCorrelation_le_one (hsupp r hrcc)
    have hfac_nn : 0 ≤ 2 * (kd r / ν) * (r₀ * β r * sqrt (y r)) :=
      mul_nonneg (mul_nonneg zero_le_two (div_nonneg (hkd_nn r hrcc) hν.le))
        (mul_nonneg (mul_nonneg (sqrt_nonneg _) (hβ_nn r hrcc)) (sqrt_nonneg _))
    have hterm_low : -2 * q r * sqrt (y r) ≤
        -(2 * (kd r / ν) * jointCorrelation (lam r : Measure (Phase(d))) *
          sqrt (vref r * y r)) := by
      rw [hvref_sqrt r hrcc, show -2 * q r * sqrt (y r) =
          -(2 * (kd r / ν) * (r₀ * β r * sqrt (y r))) by dsimp only [q]; ring]
      linarith [mul_le_mul_of_nonneg_left (le_of_abs_le hcorr) hfac_nn]
    have hterm_high : -(2 * (kd r / ν) * jointCorrelation (lam r : Measure (Phase(d))) *
          sqrt (vref r * y r)) ≤ 2 * q r * sqrt (y r) := by
      rw [hvref_sqrt r hrcc, show 2 * q r * sqrt (y r) = 2 * (kd r / ν) * (r₀ * β r * sqrt (y r))
          by dsimp only [q]; ring]
      linarith [mul_le_mul_of_nonneg_left (neg_le_of_abs_le hcorr) hfac_nn]
    exact ⟨by linarith, by linarith⟩
  have h_low := ODE.max_zero_sq_le_of_hasDerivAt_ge (p := b) hy_nn hy_cont hy_deriv hq_nn
    hq_cont hq_int (fun r hr ↦ (hineq_both r hr).1) t ht
  have h_up := ODE.le_sq_of_hasDerivAt_le_mul_add_mul_sqrt (p := a) hy_nn hy_cont hy_deriv hq_nn
    hq_cont hq_int (fun r hr ↦ (hineq_both r hr).2) t ht
  have hr₀_sq : r₀ ^ 2 = y t₀ := Real.sq_sqrt (hy_nn t₀ ht₀)
  rw [petrovitsch_lower_factor (sqrt_nonneg _) (fun _ ↦ rfl), hr₀_sq] at h_low
  rw [petrovitsch_upper_factor (fun _ ↦ rfl), hr₀_sq] at h_up
  exact ⟨h_low, h_up⟩

/-- Symmetrization of `2 * ∫ inner p.1 (nonlocalDrift P lam.fst p.1) ∂lam` against the first
marginal. -/
theorem integral_inner_nonlocalDrift_fst_eq {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {lam : Measure (Phase(d))} [IsProbabilityMeasure lam]
    {R : ℝ} (hsupp : IsSupportedInBall lam R) :
    2 * ∫ p : Phase(d), inner ℝ p.1 (nonlocalDrift P lam.fst p.1) ∂lam =
      - ∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂lam.fst ∂lam.fst := by
  have hnd : Integrable (nonlocalDrift P lam.fst) lam.fst :=
    integrable_nonlocalDrift hPm hPb hsupp.fst
  have hae : AEStronglyMeasurable
      (fun v : Euc(d) ↦ inner ℝ v (nonlocalDrift P lam.fst v)) lam.fst :=
    continuous_id.aestronglyMeasurable.inner hnd.aestronglyMeasurable
  rw [← two_mul_integral_inner_nonlocalDrift hPm hPsymm hPb hsupp.fst]
  congr 1; exact (integral_map measurable_fst.aemeasurable hae).symm

/-- Decomposition of `2 * ∫ inner p.1 (meanFieldCtrlTerm ν kd ko f p.2) ∂lam`. -/
theorem integral_fst_meanFieldCtrlTerm {d : ℕ} {lam : Measure (Phase(d))}
    [IsProbabilityMeasure lam] {R : ℝ} (hsupp : IsSupportedInBall lam R)
    (ν kd ko : ℝ) (f : Measure (Euc(d))) :
    (2 * ∫ p : Phase(d), inner ℝ p.1 (meanFieldCtrlTerm ν kd ko f p.2) ∂lam) =
      -2 * (kd / ν) * ∫ p : Phase(d), inner ℝ p.1 p.2 ∂lam -
        2 * (ko / ν) * inner ℝ (firstMoment lam.fst) (firstMoment f) := by
  have hi12 : Integrable (fun p : Phase(d) ↦ inner ℝ p.1 p.2) lam :=
    hsupp.integrable_of_continuous (continuous_fst.inner continuous_snd)
  have hi1m : Integrable (fun p : Phase(d) ↦ inner ℝ p.1 (firstMoment f)) lam :=
    hsupp.integrable_of_continuous (continuous_fst.inner continuous_const)
  have hrew : ∀ p : Phase(d), inner ℝ p.1 (meanFieldCtrlTerm ν kd ko f p.2) =
      (-(kd / ν)) * inner ℝ p.1 p.2 + (-(ko / ν)) * inner ℝ p.1 (firstMoment f) := fun p ↦ by
    simp only [meanFieldCtrlTerm_apply, inner_neg_right, inner_add_right, inner_smul_right]; ring
  have h1m : ∫ p : Phase(d), inner ℝ p.1 (firstMoment f) ∂lam =
      inner ℝ (firstMoment lam.fst) (firstMoment f) := by
    have hcomm := (innerSL ℝ (firstMoment f)).integral_comp_comm
      (hsupp.integrable_of_continuous continuous_fst)
    simp only [innerSL_apply_apply, integral_fst_eq_firstMoment_fst] at hcomm
    rw [integral_congr_ae (Filter.Eventually.of_forall fun p : Phase(d) ↦
      real_inner_comm (firstMoment f) p.1), hcomm, real_inner_comm]
  simp_rw [hrew]
  rw [integral_add (hi12.const_mul _) (hi1m.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h1m]; ring

/-- Fréchet derivative of `q ↦ ‖q.1‖ ^ 2` evaluated on `w : Phase(d)`. -/
theorem fderiv_norm_sq_fst_apply {d : ℕ} (p w : Phase(d)) :
    fderiv ℝ (fun q : Phase(d) ↦ ‖q.1‖ ^ 2) p w = 2 * inner ℝ p.1 w.1 := by
  have hcomp : HasFDerivAt (fun q : Phase(d) ↦ ‖q.1‖ ^ 2)
      ((fderiv ℝ (fun v : Euc(d) ↦ ‖v‖ ^ 2) p.1).comp
        (ContinuousLinearMap.fst ℝ (Euc(d)) (Euc(d)))) p :=
    ((contDiff_norm_sq ℝ).differentiable one_ne_zero p.1).hasFDerivAt.comp p hasFDerivAt_fst
  simp only [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    fderiv_norm_sq_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]

/-- Joint integrability of `p ↦ inner p.1 (nonlocalDrift P lam.fst p.1)` under
`IsSupportedInBall`. -/
theorem integrable_inner_nonlocalDrift_fst {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) {a b : ℝ} (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b)
    {lam : Measure (Phase(d))} [IsFiniteMeasure lam] {R : ℝ} (hsupp : IsSupportedInBall lam R) :
    Integrable (fun p : Phase(d) ↦ inner ℝ p.1 (nonlocalDrift P lam.fst p.1)) lam := by
  have hnd : Integrable (nonlocalDrift P lam.fst) lam.fst :=
    integrable_nonlocalDrift hPm hPb hsupp.fst
  have hnd_prod : Integrable (fun p : Phase(d) ↦ nonlocalDrift P lam.fst p.1) lam :=
    (integrable_map_measure hnd.aestronglyMeasurable measurable_fst.aemeasurable).mp hnd
  have hae : AEStronglyMeasurable
      (fun p : Phase(d) ↦ inner ℝ p.1 (nonlocalDrift P lam.fst p.1)) lam :=
    continuous_fst.aestronglyMeasurable.inner hnd_prod.aestronglyMeasurable
  refine (hnd_prod.norm.const_mul (max R 0)).mono' hae ?_
  filter_upwards [hsupp.ae_norm_le] with p hp
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_fst_le p).trans (hp.trans (le_max_left R 0)))
      (norm_nonneg _))

end MomentContinuityAndComparison

section OpenLoopMomentBounds

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Phase(" d ")" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

private lemma integral_openLoop_snd_vf {d : ℕ} (P : Euc(d) → Euc(d) → ℝ) (pbar ν : ℝ)
    (kd ko : ℝ → ℝ) {lam : ℝ → ProbabilityMeasure (Phase(d))} {R r : ℝ}
    (hsupp : IsSupportedInBall (lam r : Measure (Phase(d))) R) :
    (∫ q : Phase(d), (meanFieldOpenLoopJointVF P pbar ν kd ko lam r q).2
        ∂(lam r : Measure (Phase(d)))) =
      -((kd r + ko r) / ν) • firstMoment (lam r : Measure (Phase(d))).snd := by
  let μ := (lam r : Measure (Phase(d)))
  have hq2 : Integrable (fun q : Phase(d) ↦ q.2) μ := hsupp.integrable_of_continuous continuous_snd
  have hc1 : Integrable (fun q : Phase(d) ↦ pbar • (firstMoment μ.snd - q.2)) μ :=
    ((integrable_const _).sub hq2).smul pbar
  have hq2s : Integrable (fun q : Phase(d) ↦ (kd r / ν) • q.2) μ := hq2.smul (kd r / ν)
  have hc2 : Integrable (fun q : Phase(d) ↦ meanFieldCtrlTerm ν (kd r) (ko r) μ.snd q.2) μ := by
    simp only [meanFieldCtrlTerm_apply]
    exact (hq2s.add (integrable_const ((ko r / ν) • firstMoment μ.snd))).neg
  simp only [meanFieldOpenLoopJointVF_apply]
  rw [integral_add hc1 hc2]
  simp only [meanFieldCtrlTerm_apply]
  rw [MeasureTheory.integral_smul, integral_sub (integrable_const _) hq2,
    MeasureTheory.integral_const, probReal_univ, one_smul, integral_snd_eq_firstMoment_snd,
    sub_self, smul_zero, zero_add, MeasureTheory.integral_neg,
    integral_add hq2s (integrable_const _), MeasureTheory.integral_smul,
    integral_snd_eq_firstMoment_snd, MeasureTheory.integral_const, probReal_univ, one_smul]
  ext j; simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- First-moment ODE for the linearized second marginal `f(t) = (lam t).snd` along any
`IsMeanFieldOpenLoopSol` (Lemma 3.1 / `\eqref{eq:mf_linear_average}`). -/
theorem hasDerivAt_firstMoment_snd_openLoop {d : ℕ} {P : Euc(d) → Euc(d) → ℝ} {pbar ν : ℝ}
    {kd ko : ℝ → ℝ} {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))}
    {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun r ↦ firstMoment (lam r : Measure (Phase(d))).snd)
      (-((kd t + ko t) / ν) • firstMoment (lam t : Measure (Phase(d))).snd) t := by
  obtain ⟨hcont, ⟨R, hsupp⟩, _, hce⟩ := isMeanFieldOpenLoopSol_iff.mp h
  have heq : ∀ r ∈ Set.Icc t₀ T,
      (∫ q : Phase(d), (meanFieldOpenLoopJointVF P pbar ν kd ko lam r q).2
        ∂(lam r : Measure (Phase(d)))) =
      -((kd r + ko r) / ν) • firstMoment (lam r : Measure (Phase(d))).snd := fun r hr ↦
    integral_openLoop_snd_vf P pbar ν kd ko (hsupp r hr)
  have hrhs_cont : ContinuousOn
      (fun r ↦ -((kd r + ko r) / ν) • firstMoment (lam r : Measure (Phase(d))).snd)
      (Set.Icc t₀ T) :=
    ((hkd.add hko).div_const ν).neg.smul (continuousOn_firstMoment_snd hcont hsupp)
  have hcontAt : ContinuousAt
      (fun r ↦ ∫ q : Phase(d), (meanFieldOpenLoopJointVF P pbar ν kd ko lam r q).2
        ∂(lam r : Measure (Phase(d)))) t :=
    (hrhs_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ (heq r hr).symm)
  simpa only [heq t (Ioo_subset_Icc_self ht)] using
    hasDerivAt_firstMoment_snd_of_isContinuityEquation hce hcont hsupp ht hcontAt

/-- Exact conservation of `m₁[g(t)] - m₁[f(t)]` along any `IsMeanFieldOpenLoopSol` for symmetric
bounded measurable `P`. -/
theorem firstMoment_fst_sub_snd_openLoop {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {pbar ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    firstMoment (lam t : Measure (Phase(d))).fst -
        firstMoment (lam t : Measure (Phase(d))).snd =
      firstMoment (lam₀ : Measure (Phase(d))).fst -
        firstMoment (lam₀ : Measure (Phase(d))).snd := by
  obtain ⟨hcont, ⟨R, hsupp⟩, hinit, hce⟩ := isMeanFieldOpenLoopSol_iff.mp h
  have ht₀ : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, ht.1.trans ht.2⟩
  ext j
  let L : Phase(d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ (Euc(d)) (Euc(d))) -
      (EuclideanSpace.proj j).comp (ContinuousLinearMap.snd ℝ (Euc(d)) (Euc(d)))
  have hsub := integral_sub_integral_eq_intervalIntegral_fderiv hce hcont hsupp L.contDiff ht₀ ht
  have h_eval : ∀ r ∈ Set.Icc t₀ T, ∫ p : Phase(d), L p ∂(lam r : Measure (Phase(d))) =
      firstMoment (lam r : Measure (Phase(d))).fst j -
        firstMoment (lam r : Measure (Phase(d))).snd j := fun r hr ↦ by
    have hp1 := (hsupp r hr).integrable_of_continuous continuous_fst
    have hp2 := (hsupp r hr).integrable_of_continuous continuous_snd
    have hL1 := (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).integral_comp_comm hp1
    have hL2 := (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).integral_comp_comm hp2
    simp only [EuclideanSpace.coe_proj, integral_fst_eq_firstMoment_fst] at hL1
    simp only [EuclideanSpace.coe_proj, integral_snd_eq_firstMoment_snd] at hL2
    have hi1 : Integrable (fun p : Phase(d) ↦ p.1 j) (lam r : Measure (Phase(d))) := by
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).integrable_comp hp1
    have hi2 : Integrable (fun p : Phase(d) ↦ p.2 j) (lam r : Measure (Phase(d))) := by
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).integrable_comp hp2
    have hLp : ∀ p : Phase(d), L p = p.1 j - p.2 j := fun _ ↦ rfl
    simp_rw [hLp]; rw [integral_sub hi1 hi2, ← hL1, ← hL2]
  have hzero : ∀ r ∈ Set.uIcc t₀ t,
      (∫ p : Phase(d), fderiv ℝ L p (meanFieldOpenLoopJointVF P pbar ν kd ko lam r p)
        ∂(lam r : Measure (Phase(d)))) = 0 := fun r hr ↦ by
    have hrcc := (uIcc_subset_Icc ht₀ ht) hr; have hμ := hsupp r hrcc
    have hfd : ∀ p : Phase(d),
        fderiv ℝ L p (meanFieldOpenLoopJointVF P pbar ν kd ko lam r p) =
          (nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1) j -
            (pbar • (firstMoment (lam r : Measure (Phase(d))).snd - p.2)) j := fun p ↦ by
      rw [L.fderiv]
      simp only [L, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj, meanFieldOpenLoopJointVF_apply,
        PiLp.add_apply]; ring
    have hnd_prod : Integrable
        (fun p : Phase(d) ↦ nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1)
        (lam r : Measure (Phase(d))) :=
      (integrable_map_measure (integrable_nonlocalDrift hPm hPb hμ.fst).aestronglyMeasurable
        measurable_fst.aemeasurable).mp (integrable_nonlocalDrift hPm hPb hμ.fst)
    have hlin_prod : Integrable
        (fun p : Phase(d) ↦ pbar • (firstMoment (lam r : Measure (Phase(d))).snd - p.2))
        (lam r : Measure (Phase(d))) :=
      ((integrable_const _).sub (hμ.integrable_of_continuous continuous_snd)).smul pbar
    have h1 : ∫ p : Phase(d), (nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1) j
        ∂(lam r : Measure (Phase(d))) = 0 := by
      have hproj := (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).integral_comp_comm hnd_prod
      have hmap : ∫ p : Phase(d), nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1
          ∂(lam r : Measure (Phase(d))) = 0 := by
        rw [← integral_map measurable_fst.aemeasurable
          (integrable_nonlocalDrift hPm hPb hμ.fst).aestronglyMeasurable]
        exact integral_nonlocalDrift_eq_zero hPm hPsymm hPb hμ.fst
      simp only [EuclideanSpace.coe_proj] at hproj; rw [hproj, hmap]; simp
    have h2 : ∫ p : Phase(d), (pbar • (firstMoment (lam r : Measure (Phase(d))).snd - p.2)) j
        ∂(lam r : Measure (Phase(d))) = 0 := by
      have hproj := (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).integral_comp_comm hlin_prod
      have hmap : ∫ p : Phase(d), pbar • (firstMoment (lam r : Measure (Phase(d))).snd - p.2)
          ∂(lam r : Measure (Phase(d))) = 0 := by
        rw [MeasureTheory.integral_smul, integral_sub (integrable_const _)
            (hμ.integrable_of_continuous continuous_snd),
          MeasureTheory.integral_const, probReal_univ, one_smul,
          integral_snd_eq_firstMoment_snd, sub_self, smul_zero]
      simp only [EuclideanSpace.coe_proj] at hproj; rw [hproj, hmap]; simp
    have hi1 : Integrable (fun p : Phase(d) ↦
        (nonlocalDrift P (lam r : Measure (Phase(d))).fst p.1) j)
        (lam r : Measure (Phase(d))) := by
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).integrable_comp hnd_prod
    have hi2 : Integrable (fun p : Phase(d) ↦
        (pbar • (firstMoment (lam r : Measure (Phase(d))).snd - p.2)) j)
        (lam r : Measure (Phase(d))) := by
      simpa only [EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ).integrable_comp hlin_prod
    simp_rw [hfd]; rw [integral_sub hi1 hi2, h1, h2, sub_self]
  rw [h_eval t ht, h_eval t₀ ht₀, hinit, intervalIntegral.integral_congr hzero,
    intervalIntegral.integral_zero, sub_eq_zero] at hsub
  simp only [PiLp.sub_apply]; linarith

/-- Whenever `m₁[lam₀.fst] = m₁[lam₀.snd]`, the nonlinear and linear first moments coincide for all
`t ∈ Set.Icc t₀ T` along `IsMeanFieldOpenLoopSol` (Lemma 3.1). -/
theorem firstMoment_fst_eq_snd_openLoop {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {pbar ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam)
    (hm₀ : firstMoment (lam₀ : Measure (Phase(d))).fst =
      firstMoment (lam₀ : Measure (Phase(d))).snd)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    firstMoment (lam t : Measure (Phase(d))).fst =
      firstMoment (lam t : Measure (Phase(d))).snd := by
  have hsub := firstMoment_fst_sub_snd_openLoop hPm hPsymm hPb h ht
  rw [hm₀, sub_self, sub_eq_zero] at hsub; exact hsub

/-- First-moment ODE `\eqref{eq:mf_linear_average}` for the nonlinear marginal `g(t) = (lam t).fst`
along `IsMeanFieldOpenLoopSol` (Lemma 3.1). -/
theorem hasDerivAt_firstMoment_fst_openLoop {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {pbar ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun r ↦ firstMoment (lam r : Measure (Phase(d))).fst)
      (-((kd t + ko t) / ν) • firstMoment (lam t : Measure (Phase(d))).snd) t := by
  have hsnd := (hasDerivAt_firstMoment_snd_openLoop h hkd hko ht).add_const
    (firstMoment (lam₀ : Measure (Phase(d))).fst -
      firstMoment (lam₀ : Measure (Phase(d))).snd)
  refine hsnd.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  exact eq_add_of_sub_eq' (firstMoment_fst_sub_snd_openLoop hPm hPsymm hPb h hr)

/-- Repaired variance ODE (`\eqref{sigmaf}`, Erratum 1) for the linearized second marginal
`f(t) = (lam t).snd` along `IsMeanFieldOpenLoopSol`. -/
theorem hasDerivAt_measureVariance_snd_openLoop {d : ℕ} {P : Euc(d) → Euc(d) → ℝ} {pbar ν : ℝ}
    {kd ko : ℝ → ℝ} {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))}
    {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun r ↦ measureVariance (lam r : Measure (Phase(d))).snd)
      (-2 * (pbar + kd t / ν) * measureVariance (lam t : Measure (Phase(d))).snd) t := by
  obtain ⟨hcont, ⟨R, hsupp⟩, _, hce⟩ := isMeanFieldOpenLoopSol_iff.mp h
  have heq₁ : ∀ r ∈ Set.Icc t₀ T,
      (∫ q : Phase(d), (meanFieldOpenLoopJointVF P pbar ν kd ko lam r q).2
        ∂(lam r : Measure (Phase(d)))) =
      -((kd r + ko r) / ν) • firstMoment (lam r : Measure (Phase(d))).snd := fun r hr ↦
    integral_openLoop_snd_vf P pbar ν kd ko (hsupp r hr)
  have heq₂ : ∀ r ∈ Set.Icc t₀ T,
      (∫ q : Phase(d), inner ℝ q.2 (meanFieldOpenLoopJointVF P pbar ν kd ko lam r q).2
        ∂(lam r : Measure (Phase(d)))) =
      -(pbar + kd r / ν) * secondMoment (lam r : Measure (Phase(d))).snd +
        (pbar - ko r / ν) * ‖firstMoment (lam r : Measure (Phase(d))).snd‖ ^ 2 := by
    intro r hr
    let μ := (lam r : Measure (Phase(d)))
    have hq2 := (hsupp r hr).integrable_of_continuous continuous_snd
    have hq2_sq : Integrable (fun q : Phase(d) ↦ ‖q.2‖ ^ 2) μ :=
      (hsupp r hr).integrable_of_continuous ((continuous_snd.norm).pow 2)
    have hq2_m : Integrable (fun q : Phase(d) ↦ inner ℝ q.2 (firstMoment μ.snd)) μ :=
      (hsupp r hr).integrable_of_continuous (continuous_snd.inner continuous_const)
    have hsq_eq : ∫ q : Phase(d), ‖q.2‖ ^ 2 ∂μ = secondMoment μ.snd := by
      rw [secondMoment_def, Measure.snd]
      exact (integral_map measurable_snd.aemeasurable
        ((continuous_norm (E := Euc(d))).pow 2).aestronglyMeasurable).symm
    have hm_eq : ∫ q : Phase(d), inner ℝ q.2 (firstMoment μ.snd) ∂μ = ‖firstMoment μ.snd‖ ^ 2 := by
      have hcomm := (innerSL ℝ (firstMoment μ.snd)).integral_comp_comm hq2
      simp only [innerSL_apply_apply] at hcomm
      dsimp only [μ] at hcomm ⊢
      rw [integral_snd_eq_firstMoment_snd, real_inner_self_eq_norm_sq] at hcomm
      rw [integral_congr_ae (Filter.Eventually.of_forall fun q : Phase(d) ↦
        real_inner_comm (firstMoment (lam r : Measure (Phase(d))).snd) q.2), hcomm]
    have hexp : ∀ q : Phase(d),
        inner ℝ q.2 (meanFieldOpenLoopJointVF P pbar ν kd ko lam r q).2 =
          -(pbar + kd r / ν) * ‖q.2‖ ^ 2 + (pbar - ko r / ν) * inner ℝ q.2 (firstMoment μ.snd) :=
      fun q ↦ by
        simp only [meanFieldOpenLoopJointVF_apply, meanFieldCtrlTerm_apply, inner_add_right,
          inner_sub_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    simp_rw [hexp]
    rw [integral_add (hq2_sq.const_mul _) (hq2_m.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hsq_eq, hm_eq]
  have hc₁ : ContinuousAt (fun r ↦ ∫ q : Phase(d),
      (meanFieldOpenLoopJointVF P pbar ν kd ko lam r q).2 ∂(lam r : Measure (Phase(d)))) t :=
    ((((hkd.add hko).div_const ν).neg.smul
      (continuousOn_firstMoment_snd hcont hsupp)).continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ (heq₁ r hr).symm)
  have hc₂ : ContinuousAt (fun r ↦ ∫ q : Phase(d),
      inner ℝ q.2 (meanFieldOpenLoopJointVF P pbar ν kd ko lam r q).2
      ∂(lam r : Measure (Phase(d)))) t :=
    (((((continuousOn_const.add (hkd.div_const ν)).neg.mul
        (continuousOn_secondMoment_snd hcont hsupp)).add
      ((continuousOn_const.sub (hko.div_const ν)).mul
        (((continuousOn_firstMoment_snd hcont hsupp).norm).pow 2))).continuousAt
      (Icc_mem_nhds ht.1 ht.2))).congr
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ (heq₂ r hr).symm)
  have hvar := hasDerivAt_measureVariance_snd_of_isContinuityEquation hce hcont hsupp ht hc₁ hc₂
  refine hvar.congr_deriv ?_
  have htcc := Ioo_subset_Icc_self ht
  rw [heq₁ t htcc, heq₂ t htcc, inner_smul_right, real_inner_self_eq_norm_sq, measureVariance_def]
  ring

/-- Exact closed-form solution for the linearized marginal variance along `IsMeanFieldOpenLoopSol`:
`σ²[f(t)] = σ²[lam₀.snd] * riccatiBeta pbar ν kd t₀ t ^ 2`. -/
theorem measureVariance_snd_openLoop_eq {d : ℕ} {P : Euc(d) → Euc(d) → ℝ} {pbar ν : ℝ}
    {kd ko : ℝ → ℝ} {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))}
    {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    measureVariance (lam t : Measure (Phase(d))).snd =
      measureVariance (lam₀ : Measure (Phase(d))).snd * riccatiBeta pbar ν kd t₀ t ^ 2 := by
  obtain ⟨hcont, ⟨R, hsupp⟩, hinit, _⟩ := isMeanFieldOpenLoopSol_iff.mp h
  have hq_cont : ContinuousOn (fun r ↦ -2 * (pbar + kd r / ν)) (Set.Icc t₀ T) :=
    (continuousOn_const (c := (-2 : ℝ))).mul (continuousOn_const.add (hkd.div_const ν))
  have hsol := integral_eq_mul_exp_integral_of_hasDerivAt
    (continuousOn_measureVariance_snd hcont hsupp) hq_cont
    (fun r hr ↦ hasDerivAt_measureVariance_snd_openLoop h hkd hko hr) ht
  rw [hinit] at hsol; rw [hsol]; congr 1
  rw [riccatiBeta_apply, ← exp_nat_mul]; congr 1
  have hsub : Set.uIcc t₀ t ⊆ Set.Icc t₀ T := by
    rw [uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
  have hint_rew : ∫ s in t₀..t, -2 * (pbar + kd s / ν) =
      ∫ s in t₀..t, ((-2 * pbar) + (-(2 / ν)) * kd s) :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hint_rew, intervalIntegral.integral_add intervalIntegrable_const
      ((hkd.mono hsub).intervalIntegrable.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  push_cast; ring

/-- Variance ODE `\eqref{sigma}` for the nonlinear marginal `g(t) = (lam t).fst` along any
`IsMeanFieldOpenLoopSol` (Lemma 3.1). -/
theorem hasDerivAt_measureVariance_fst_openLoop {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPc : Continuous (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {pbar ν : ℝ} {kd ko : ℝ → ℝ} {t₀ T : ℝ}
    {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    {t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    HasDerivAt (fun r ↦ measureVariance (lam r : Measure (Phase(d))).fst)
      ((-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam t : Measure (Phase(d))).fst
            ∂(lam t : Measure (Phase(d))).fst) -
        2 * (kd t / ν) * jointCorrelation (lam t : Measure (Phase(d))) *
          sqrt (measureVariance (lam t : Measure (Phase(d))).snd *
            measureVariance (lam t : Measure (Phase(d))).fst)) t := by
  obtain ⟨hcont, ⟨R, hsupp⟩, _, hce⟩ := isMeanFieldOpenLoopSol_iff.mp h
  have hPm : Measurable (Function.uncurry P) := hPc.measurable
  have hfd_eq : ∀ r ∈ Set.Icc t₀ T,
      (∫ p : Phase(d), fderiv ℝ (fun q : Phase(d) ↦ ‖q.1‖ ^ 2) p
          (meanFieldOpenLoopJointVF P pbar ν kd ko lam r p) ∂(lam r : Measure (Phase(d)))) =
        (-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam r : Measure (Phase(d))).fst
            ∂(lam r : Measure (Phase(d))).fst) -
          2 * (kd r / ν) * (∫ p : Phase(d), inner ℝ p.1 p.2 ∂(lam r : Measure (Phase(d)))) -
          2 * (ko r / ν) * inner ℝ (firstMoment (lam r : Measure (Phase(d))).fst)
            (firstMoment (lam r : Measure (Phase(d))).snd) := by
    intro r hr; let μ := (lam r : Measure (Phase(d)))
    have hsplit : ∀ p : Phase(d),
        fderiv ℝ (fun q : Phase(d) ↦ ‖q.1‖ ^ 2) p
            (meanFieldOpenLoopJointVF P pbar ν kd ko lam r p) =
          2 * inner ℝ p.1 (nonlocalDrift P μ.fst p.1) +
            2 * inner ℝ p.1 (meanFieldCtrlTerm ν (kd r) (ko r) μ.snd p.2) := fun p ↦ by
      rw [fderiv_norm_sq_fst_apply, meanFieldOpenLoopJointVF_apply, inner_add_right]; ring
    have hi_nd := (integrable_inner_nonlocalDrift_fst hPm hPb (hsupp r hr)).const_mul 2
    have hi_ctrl : Integrable
        (fun p : Phase(d) ↦ 2 * inner ℝ p.1 (meanFieldCtrlTerm ν (kd r) (ko r) μ.snd p.2)) μ := by
      simp only [meanFieldCtrlTerm_apply]
      exact ((hsupp r hr).integrable_of_continuous
        (continuous_fst.inner ((((continuous_snd (X := Euc(d)) (Y := Euc(d))).const_smul
          (kd r / ν)).add continuous_const).neg))).const_mul 2
    simp_rw [hsplit]
    rw [integral_add hi_nd hi_ctrl, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul,
      integral_inner_nonlocalDrift_fst_eq hPm hPsymm hPb (hsupp r hr),
      integral_fst_meanFieldCtrlTerm (hsupp r hr) ν (kd r) (ko r) μ.snd]; ring
  have hcontAt : ContinuousAt (fun r ↦ ∫ p : Phase(d), fderiv ℝ (fun q : Phase(d) ↦ ‖q.1‖ ^ 2) p
      (meanFieldOpenLoopJointVF P pbar ν kd ko lam r p) ∂(lam r : Measure (Phase(d)))) t := by
    have h_inner_cont : ContinuousOn
        (fun r ↦ ∫ p : Phase(d), inner ℝ p.1 p.2 ∂(lam r : Measure (Phase(d)))) (Set.Icc t₀ T) :=
      continuousOn_integral_of_isSupportedInBall hcont hsupp
        (continuous_fst.inner continuous_snd).continuousOn
    have h_m1_inner : ContinuousOn
        (fun r ↦ inner ℝ (firstMoment (lam r : Measure (Phase(d))).fst)
          (firstMoment (lam r : Measure (Phase(d))).snd)) (Set.Icc t₀ T) :=
      (continuousOn_firstMoment_fst hcont hsupp).inner (continuousOn_firstMoment_snd hcont hsupp)
    have hrhs : ContinuousOn (fun r ↦
        (-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam r : Measure (Phase(d))).fst
            ∂(lam r : Measure (Phase(d))).fst) -
          2 * (kd r / ν) * (∫ p : Phase(d), inner ℝ p.1 p.2 ∂(lam r : Measure (Phase(d)))) -
          2 * (ko r / ν) * inner ℝ (firstMoment (lam r : Measure (Phase(d))).fst)
            (firstMoment (lam r : Measure (Phase(d))).snd)) (Set.Icc t₀ T) :=
      ((continuousOn_doubleIntegral_fst_kernel hcont hsupp hPc).neg.sub
        ((continuousOn_const.mul (hkd.div_const ν)).mul h_inner_cont)).sub
        ((continuousOn_const.mul (hko.div_const ν)).mul h_m1_inner)
    exact (hrhs.continuousAt (Icc_mem_nhds ht.1 ht.2)).congr
      (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun r hr ↦ (hfd_eq r hr).symm)
  have hm2 : HasDerivAt (fun r ↦ secondMoment (lam r : Measure (Phase(d))).fst)
      ((-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam t : Measure (Phase(d))).fst
            ∂(lam t : Measure (Phase(d))).fst) -
        2 * (kd t / ν) * (∫ p : Phase(d), inner ℝ p.1 p.2 ∂(lam t : Measure (Phase(d)))) -
        2 * (ko t / ν) * inner ℝ (firstMoment (lam t : Measure (Phase(d))).fst)
          (firstMoment (lam t : Measure (Phase(d))).snd)) t := by
    simp_rw [secondMoment_fst_eq_integral]
    rw [← hfd_eq t (Ioo_subset_Icc_self ht)]
    exact hasDerivAt_integral_of_isContinuityEquation hce hcont hsupp
      ((contDiff_norm_sq ℝ).comp contDiff_fst) ht hcontAt
  have hm1 := (hasDerivAt_firstMoment_fst_openLoop hPm hPsymm hPb h hkd hko ht).norm_sq
  have hvar : HasDerivAt (fun r ↦ measureVariance (lam r : Measure (Phase(d))).fst)
      (((-∫ v, ∫ w, ‖v - w‖ ^ 2 * P v w ∂(lam t : Measure (Phase(d))).fst
            ∂(lam t : Measure (Phase(d))).fst) -
        2 * (kd t / ν) * (∫ p : Phase(d), inner ℝ p.1 p.2 ∂(lam t : Measure (Phase(d)))) -
        2 * (ko t / ν) * inner ℝ (firstMoment (lam t : Measure (Phase(d))).fst)
          (firstMoment (lam t : Measure (Phase(d))).snd)) -
        2 * inner ℝ (firstMoment (lam t : Measure (Phase(d))).fst)
          (-((kd t + ko t) / ν) • firstMoment (lam t : Measure (Phase(d))).snd)) t := by
    simp_rw [measureVariance_def]; exact hm2.sub hm1
  refine hvar.congr_deriv ?_
  have hcov := jointCovariance_eq_jointCorrelation_mul_sqrt (hsupp t (Ioo_subset_Icc_self ht))
  rw [jointCovariance_def] at hcov
  have hid : (∫ p : Phase(d), inner ℝ p.1 p.2 ∂(lam t : Measure (Phase(d)))) =
      jointCorrelation (lam t : Measure (Phase(d))) *
        sqrt (measureVariance (lam t : Measure (Phase(d))).snd *
          measureVariance (lam t : Measure (Phase(d))).fst) +
      inner ℝ (firstMoment (lam t : Measure (Phase(d))).fst)
        (firstMoment (lam t : Measure (Phase(d))).snd) := by
    linarith
  rw [hid, inner_smul_right]; ring

/-- Repaired Proposition 3.2 (`\label{prop:Bounds}`, `\eqref{ul_bounds}`): bilateral variance
bounds for the nonlinear marginal `g(t) = (lam t).fst` along `IsMeanFieldOpenLoopSol`, using
`riccatiBeta` and `max 0` in the lower-bound square. -/
theorem measureVariance_fst_openLoop_bounds {d : ℕ} {P : Euc(d) → Euc(d) → ℝ}
    (hPc : Continuous (Function.uncurry P)) (hPsymm : ∀ v w, P v w = P w v) {a b : ℝ}
    (hPb : ∀ v w, P v w ∈ Set.Icc (-a) b) {pbar ν : ℝ} (hν : 0 < ν) {kd ko : ℝ → ℝ}
    {t₀ T : ℝ} {lam₀ : ProbabilityMeasure (Phase(d))} {lam : ℝ → ProbabilityMeasure (Phase(d))}
    (h : IsMeanFieldOpenLoopSol P pbar ν kd ko t₀ T lam₀ lam)
    (hkd : ContinuousOn kd (Set.Icc t₀ T)) (hko : ContinuousOn ko (Set.Icc t₀ T))
    (hkd_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ kd t)
    (hvar₀ : measureVariance (lam₀ : Measure (Phase(d))).snd =
      measureVariance (lam₀ : Measure (Phase(d))).fst)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    measureVariance (lam₀ : Measure (Phase(d))).fst * exp (-2 * b * (t - t₀)) *
        (max 0 (1 - riccatiEnvelopeBPlus pbar ν b kd t₀ t)) ^ 2 ≤
      measureVariance (lam t : Measure (Phase(d))).fst ∧
    measureVariance (lam t : Measure (Phase(d))).fst ≤
      measureVariance (lam₀ : Measure (Phase(d))).fst * exp (2 * a * (t - t₀)) *
        (1 + riccatiEnvelopeBMinus pbar ν a kd t₀ t) ^ 2 := by
  obtain ⟨hcont, ⟨R, hsupp⟩, hinit, _⟩ := isMeanFieldOpenLoopSol_iff.mp h
  have ht₀ : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hβ_cont : ContinuousOn (fun r ↦ riccatiBeta pbar ν kd t₀ r) (Set.Icc t₀ T) := by
    have hprim : ContinuousOn (fun r ↦ ∫ s in t₀..r, kd s) (Set.Icc t₀ T) := by
      simpa only [uIcc_of_le ht₀.2] using intervalIntegral.continuousOn_primitive_interval'
        (hkd.intervalIntegrable_of_Icc ht₀.2) left_mem_uIcc
    simp_rw [riccatiBeta_apply]
    exact Real.continuous_exp.comp_continuousOn
      (((continuousOn_const (c := -pbar)).mul (continuousOn_id.sub continuousOn_const)).sub
        ((continuousOn_const (c := ν⁻¹)).mul hprim))
  have hsqrt_f : ∀ r ∈ Set.Icc t₀ T,
      sqrt (measureVariance (lam r : Measure (Phase(d))).snd *
          measureVariance (lam r : Measure (Phase(d))).fst) =
        sqrt (measureVariance (lam t₀ : Measure (Phase(d))).fst) * riccatiBeta pbar ν kd t₀ r *
          sqrt (measureVariance (lam r : Measure (Phase(d))).fst) := fun r hr ↦ by
    rw [measureVariance_snd_openLoop_eq h hkd hko hr, hvar₀, ← hinit,
      Real.sqrt_mul (mul_nonneg (measureVariance_nonneg (hsupp t₀ ht₀).fst) (sq_nonneg _)),
      Real.sqrt_mul (measureVariance_nonneg (hsupp t₀ ht₀).fst),
      Real.sqrt_sq (riccatiBeta_nonneg _ _ _ _ _)]
  have hbounds := measureVariance_petrovitsch_bounds hPc.measurable hPb hν hkd hkd_nn hsupp
    hβ_cont (fun r _ ↦ riccatiBeta_nonneg _ _ _ _ _)
    (continuousOn_measureVariance_fst hcont hsupp)
    (fun r hr ↦ hasDerivAt_measureVariance_fst_openLoop hPc hPsymm hPb h hkd hko hr)
    hsqrt_f ht
  simpa only [hinit, riccatiEnvelopeBPlus_apply, riccatiEnvelopeBMinus_apply] using hbounds

end OpenLoopMomentBounds

end Papers.arxiv_2101_01970
