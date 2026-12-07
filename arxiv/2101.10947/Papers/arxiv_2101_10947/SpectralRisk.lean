module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hampus Engsner, "Least Squares Monte Carlo
   applied to Dynamic Monetary Utility Functions", arXiv:2101.10947 (v2),
   https://arxiv.org/abs/2101.10947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10947.CondQuantile
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Conditional Spectral Risk Measures and Lipschitz Continuity (`arXiv:2101.10947v2`, Section 3.1)

This module formalizes conditional spectral risk measures (Eq. (20)),
$$\rho_{t,m}(Y) = -\int_0^1 F^{-1}_{t,Y}(u)\,m(u)\,du,$$
connects them to `ProbabilityTheory.spectralRiskMeasure` (and `ProbabilityTheory.IsRiskSpectrum`)
on conditional loss laws `(condLaw P mHt Y ω).map Neg.neg`
(`condSpectralRiskMeasure_eq_spectralRiskMeasure`), and proves Lemma 5: for any decreasing,
bounded, right-continuous probability density `m` on `[0, 1)`, the family `(ρ_{t,m})_{t=0}^{T-1}`
is a conditional-law-invariant dynamic monetary risk measure on `L^2` (and in fact coherent) that
is conditional-$L^1$ Lipschitz continuous with constant `m 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2101_10947

section SpectralRisk

variable {Ω : Type*} {m0 : MeasurableSpace Ω} [@StandardBorelSpace Ω m0] [Nonempty Ω]

/-- A probability density function `m : ℝ → ℝ` on `(0, 1)` that is decreasing, bounded on `[0, 1)`,
and right-continuous on `[0, 1)` (as in Eq. (20)). -/
@[expose] def IsDecreasingRiskDensity (m : ℝ → ℝ) : Prop :=
  (∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ m u) ∧
  AntitoneOn m (Set.Ico (0 : ℝ) 1) ∧
  (∀ u ∈ Set.Ico (0 : ℝ) 1, m u ≤ m 0) ∧
  (∀ u ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt m (Set.Ici u) u) ∧
  ∫ u in Set.Ioo (0 : ℝ) 1, m u = 1

/-- Definitional equality for `IsDecreasingRiskDensity`. -/
lemma isDecreasingRiskDensity_def (m : ℝ → ℝ) :
    IsDecreasingRiskDensity m =
      ((∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ m u) ∧
       AntitoneOn m (Set.Ico (0 : ℝ) 1) ∧
       (∀ u ∈ Set.Ico (0 : ℝ) 1, m u ≤ m 0) ∧
       (∀ u ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt m (Set.Ici u) u) ∧
       ∫ u in Set.Ioo (0 : ℝ) 1, m u = 1) := rfl

/-- Conditional spectral risk measure Eq. (20):
$$\rho_{t,m}(Y) = -\int_0^1 F^{-1}_{t,Y}(u)\,m(u)\,du.$$ -/
@[expose] noncomputable def condSpectralRiskMeasure (P : Measure Ω) [IsFiniteMeasure P]
    (mHt : MeasurableSpace Ω) (m : ℝ → ℝ) (Y : Ω → ℝ) (ω : Ω) : ℝ :=
  -∫ u in Set.Ioo (0 : ℝ) 1, condQuantile P mHt Y u ω * m u

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Definitional equality for `condSpectralRiskMeasure`. -/
lemma condSpectralRiskMeasure_def (P : Measure Ω) [IsFiniteMeasure P]
    (mHt : MeasurableSpace Ω) (m : ℝ → ℝ) (Y : Ω → ℝ) (ω : Ω) :
    condSpectralRiskMeasure P mHt m Y ω =
      -∫ u in Set.Ioo (0 : ℝ) 1, condQuantile P mHt Y u ω * m u := rfl

private noncomputable def dyadicDensityStep (m : ℝ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  let k : ℕ := 2 ^ (n + 1)
  let j : ℕ := ⌊(k : ℝ) * u⌋₊
  if j + 1 < k then m (((j + 1 : ℕ) : ℝ) / k) else 0

private lemma dyadicDensityStep_measurable (m : ℝ → ℝ) (n : ℕ) :
    Measurable (dyadicDensityStep m n) := by
  let k : ℕ := 2 ^ (n + 1)
  have hmono : Monotone (fun u : ℝ ↦ ⌊(k : ℝ) * u⌋₊) :=
    fun _ _ hab ↦ Nat.floor_mono (mul_le_mul_of_nonneg_left hab (by positivity))
  have hfl : Measurable (fun u : ℝ ↦ ⌊(k : ℝ) * u⌋₊) := hmono.measurable
  have hcomp : Measurable (fun j : ℕ ↦
      if j + 1 < k then m (((j + 1 : ℕ) : ℝ) / k) else 0) :=
    measurable_from_nat
  exact hcomp.comp hfl

private lemma dyadicDensityStep_bounds {m : ℝ → ℝ} (hm_dens : IsDecreasingRiskDensity m)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ dyadicDensityStep m n u ∧ dyadicDensityStep m n u ≤ m u := by
  have ⟨hm_nonneg, hm_anti, _, _, _⟩ := hm_dens
  dsimp [dyadicDensityStep]
  split_ifs with hj
  · have hk_pos : (0 : ℝ) < (2 ^ (n + 1) : ℕ) := by positivity
    have hj1_lt1 : ((⌊((2 ^ (n + 1) : ℕ) : ℝ) * u⌋₊ + 1 : ℕ) : ℝ) / (2 ^ (n + 1) : ℕ) < 1 :=
      (div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hj)
    have hu_lt : u < ((⌊((2 ^ (n + 1) : ℕ) : ℝ) * u⌋₊ + 1 : ℕ) : ℝ) / (2 ^ (n + 1) : ℕ) := by
      rw [lt_div_iff₀ hk_pos, mul_comm]; push_cast; exact Nat.lt_floor_add_one _
    have hmem1 : ((⌊((2 ^ (n + 1) : ℕ) : ℝ) * u⌋₊ + 1 : ℕ) : ℝ) / (2 ^ (n + 1) : ℕ) ∈
        Set.Ioo (0 : ℝ) 1 := ⟨div_pos (by positivity) hk_pos, hj1_lt1⟩
    exact ⟨hm_nonneg _ hmem1, hm_anti ⟨hu.1.le, hu.2⟩ ⟨hmem1.1.le, hmem1.2⟩ hu_lt.le⟩
  · exact ⟨le_rfl, hm_nonneg u hu⟩

private lemma dyadicDensityStep_tendsto {m : ℝ → ℝ} (hm_dens : IsDecreasingRiskDensity m)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ dyadicDensityStep m n u) atTop (𝓝 (m u)) := by
  have ⟨_, _, _, hm_rcont, _⟩ := hm_dens
  let nPow : ℕ → ℕ := fun n ↦ 2 ^ (n + 1)
  have hcont := (hm_rcont u ⟨hu.1.le, hu.2⟩).tendsto
  have harg : Tendsto (fun n : ℕ ↦
      ((⌊(nPow n : ℝ) * u⌋₊ + 1 : ℕ) : ℝ) / nPow n) atTop (𝓝[≥] u) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hbound : ∀ n : ℕ,
          ‖((⌊(nPow n : ℝ) * u⌋₊ + 1 : ℕ) : ℝ) / nPow n - u‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        intro n
        have hk_pos : (0 : ℝ) < nPow n := by positivity
        have h1 : u ≤ ((⌊(nPow n : ℝ) * u⌋₊ + 1 : ℕ) : ℝ) / nPow n := by
          rw [le_div_iff₀ hk_pos, mul_comm]; push_cast
          exact (Nat.lt_floor_add_one _).le
        have h2 : ((⌊(nPow n : ℝ) * u⌋₊ + 1 : ℕ) : ℝ) / nPow n - u ≤ 1 / (nPow n : ℝ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
          push_cast
          have := Nat.floor_le (mul_nonneg hk_pos.le hu.1.le)
          have hmul : (1 / (nPow n : ℝ) + u) * (nPow n : ℝ) = 1 + (nPow n : ℝ) * u := by
            field_simp [hk_pos.ne']
          linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
        refine h2.trans ?_
        dsimp [nPow]
        push_cast
        rw [one_div, one_div, inv_pow]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1))
    · refine Eventually.of_forall fun n ↦ ?_
      have hk_pos : (0 : ℝ) < nPow n := by positivity
      simp only [Set.mem_Ici]
      rw [le_div_iff₀ hk_pos, mul_comm]; push_cast
      exact (Nat.lt_floor_add_one _).le
  have hlim := hcont.comp harg
  have hev : ∀ᶠ n : ℕ in atTop,
      dyadicDensityStep m n u = m (((⌊(nPow n : ℝ) * u⌋₊ + 1 : ℕ) : ℝ) / nPow n) := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hu.2) (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hk_pos : (0 : ℝ) < nPow n := by positivity
    have hlt_k : ⌊(nPow n : ℝ) * u⌋₊ + 1 < nPow n := by
      rw [← Nat.cast_lt (α := ℝ)]
      push_cast
      have hfl : (⌊(nPow n : ℝ) * u⌋₊ : ℝ) ≤ (nPow n : ℝ) * u :=
        Nat.floor_le (mul_nonneg hk_pos.le hu.1.le)
      have hpow_le : (1 / 2 : ℝ) ^ (n + 1) < 1 - u := by
        refine lt_of_le_of_lt ?_ hN
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      dsimp [nPow] at hfl ⊢
      push_cast at hfl ⊢
      rw [one_div, inv_pow] at hpow_le
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hmul1 : (1 : ℝ) < (1 - u) * (2 : ℝ) ^ (n + 1) := by
        calc (1 : ℝ) = ((2 : ℝ) ^ (n + 1))⁻¹ * (2 : ℝ) ^ (n + 1) :=
              (inv_mul_cancel₀ hpow_pos.ne').symm
          _ < (1 - u) * (2 : ℝ) ^ (n + 1) := mul_lt_mul_of_pos_right hpow_le hpow_pos
      nlinarith
    dsimp [dyadicDensityStep, nPow]
    split_ifs with hcond
    · rfl
    · exact absurd hlt_k hcond
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

private lemma aemeasurable_of_isDecreasingRiskDensity {m : ℝ → ℝ}
    (hm_dens : IsDecreasingRiskDensity m) :
    AEMeasurable m (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n ↦ (dyadicDensityStep_measurable m n).aemeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact dyadicDensityStep_tendsto hm_dens hu

private lemma integrableOn_quantile_mul_density (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {m : ℝ → ℝ} (hm_dens : IsDecreasingRiskDensity m) :
    IntegrableOn (fun u ↦ μ.quantile u * m u) (Set.Ioo (0 : ℝ) 1) := by
  have ⟨hm_nonneg, _, hm_bdd, _, _⟩ := hm_dens
  have hm_aem := aemeasurable_of_isDecreasingRiskDensity hm_dens
  have hm0 : 0 ≤ m 0 := by
    have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact (hm_nonneg _ h12).trans (hm_bdd _ ⟨by norm_num, by norm_num⟩)
  refine ((integrableOn_abs_quantile μ hμ).const_mul (m 0)).mono'
    ((Measure.measurable_quantile μ).aestronglyMeasurable.mul hm_aem.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm_nonneg u hu), mul_comm]
  exact mul_le_mul_of_nonneg_right (hm_bdd u ⟨hu.1.le, hu.2⟩) (abs_nonneg _)

private lemma abs_spectral_le_mul_integral_abs (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {m : ℝ → ℝ} (hm_dens : IsDecreasingRiskDensity m) :
    |-∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * m u| ≤ m 0 * ∫ x, |x| ∂μ := by
  have ⟨hm_nonneg, _, hm_bdd, _, _⟩ := hm_dens
  have hm0 : 0 ≤ m 0 := by
    have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact (hm_nonneg _ h12).trans (hm_bdd _ ⟨by norm_num, by norm_num⟩)
  rw [abs_neg]
  calc |∫ u in Set.Ioo (0 : ℝ) 1, μ.quantile u * m u|
      ≤ ∫ u in Set.Ioo (0 : ℝ) 1, |μ.quantile u * m u| := abs_integral_le_integral_abs
    _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, m 0 * |μ.quantile u| := by
        refine setIntegral_mono_on (integrableOn_quantile_mul_density μ hμ hm_dens).abs
          ((integrableOn_abs_quantile μ hμ).const_mul (m 0)) measurableSet_Ioo fun u hu ↦ ?_
        rw [abs_mul, abs_of_nonneg (hm_nonneg u hu), mul_comm]
        exact mul_le_mul_of_nonneg_right (hm_bdd u ⟨hu.1.le, hu.2⟩) (abs_nonneg _)
    _ = m 0 * ∫ x, |x| ∂μ := by
        rw [integral_const_mul, integral_abs_quantile_eq]

private lemma sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f j - f (j + 1)) = f a - f b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp
  | succ n ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.le_of_lt_succ hlt), ih (Nat.le_of_lt_succ hlt)]
      ring

private lemma integrable_finset_sum_aux {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun u ↦ ∑ i ∈ s, f i u) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun u ↦ ∑ i ∈ s, f i u) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun u ↦ ∑ i ∈ insert a s, f i u) = f a + fun u ↦ ∑ i ∈ s, f i u := by
      ext u; simp [Finset.sum_insert ha]
    rw [heq]; exact h1.add h2

private lemma integral_finset_sum_restrict {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ u, ∑ i ∈ s, f i u ∂μ) = ∑ i ∈ s, ∫ u, f i u ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun u ↦ ∑ i ∈ s, f i u) μ :=
      integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma quantile_dirac_zero {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (Measure.dirac (0 : ℝ)).quantile u = 0 := by
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ hu.1 hu.2, cdf_eq_real, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl)]
    simpa using hu.2.le
  · by_contra hlt
    rw [not_le] at hlt
    set y : ℝ := (Measure.dirac (0 : ℝ)).quantile u / 2
    have hy_neg : y < 0 := by dsimp [y]; linarith
    have hle_y : (Measure.dirac (0 : ℝ)).quantile u ≤ y := by dsimp [y]; linarith
    have hle := (Measure.quantile_le_iff _ hu.1 hu.2).mp hle_y
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic] at hle
    rw [Set.indicator_of_notMem (a := (0 : ℝ)) (Set.notMem_Iic.mpr hy_neg)] at hle
    simp at hle
    linarith [hu.1]

private lemma quantile_map_const_mul_pos (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (μ.map (fun y ↦ lam * y)).quantile u = lam * μ.quantile u := by
  have hcdf : ∀ x : ℝ, cdf (μ.map (fun y ↦ lam * y)) x = cdf μ (x / lam) := by
    intro x
    rw [cdf_eq_real, cdf_eq_real, measureReal_def,
      Measure.map_apply (measurable_const_mul lam) measurableSet_Iic]
    have hpre : (fun y : ℝ ↦ lam * y) ⁻¹' Set.Iic x = Set.Iic (x / lam) := by
      ext y; simp [le_div_iff₀ hlam, mul_comm lam]
    rw [hpre, measureReal_def]
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ hu.1 hu.2, hcdf, mul_div_cancel_left₀ _ hlam.ne']
    exact Measure.le_cdf_quantile μ hu.2
  · rw [← le_div_iff₀' hlam, Measure.quantile_le_iff _ hu.1 hu.2, ← hcdf]
    exact Measure.le_cdf_quantile _ hu.2

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Lemma 5a ($L^2$-stability)**: if `m` is a decreasing,
bounded, right-continuous probability density and `Y ∈ L^2`,
then `ρ_{t,m}(Y) ∈ L^2(\mathcal{H}_t)`. -/
theorem condSpectralRiskMeasure_inCondL2 (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {m : ℝ → ℝ} (hm_dens : IsDecreasingRiskDensity m)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    InCondL2 P mHt (condSpectralRiskMeasure P mHt m Y) := by
  obtain ⟨mMk, hmMk_meas, hmMk_ae⟩ := aemeasurable_of_isDecreasingRiskDensity hm_dens
  have hmMk_sm : StronglyMeasurable mMk := hmMk_meas.stronglyMeasurable
  let qSub : Ω × Set.Ioo (0 : ℝ) 1 → ℝ := fun p ↦ condQuantile P mHt Y p.2 p.1
  have hqSub_meas :
      @Measurable (Ω × Set.Ioo (0 : ℝ) 1) ℝ (mHt.prod inferInstance) _ qSub :=
    (condQuantile_stronglyMeasurable_prod P mHt Y).measurable
  let toSub : ℝ → Set.Ioo (0 : ℝ) 1 := fun u ↦
    if h : u ∈ Set.Ioo (0 : ℝ) 1 then ⟨u, h⟩ else ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
  have htoSub_meas : Measurable toSub := by
    have hf : Measurable (fun p : Subtype (fun u : ℝ ↦ u ∈ Set.Ioo (0 : ℝ) 1) ↦
        (⟨p.1, p.2⟩ : Set.Ioo (0 : ℝ) 1)) := measurable_id
    have hg : Measurable (fun _ : Subtype (fun u : ℝ ↦ u ∉ Set.Ioo (0 : ℝ) 1) ↦
        (⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩ : Set.Ioo (0 : ℝ) 1)) := measurable_const
    exact Measurable.dite hf hg measurableSet_Ioo
  let qReal : Ω × ℝ → ℝ := fun p ↦ qSub (p.1, toSub p.2)
  have hqReal_meas : @Measurable (Ω × ℝ) ℝ (mHt.prod Real.measurableSpace) _ qReal :=
    hqSub_meas.comp (measurable_fst.prodMk (htoSub_meas.comp measurable_snd))
  have hprod_sm : @StronglyMeasurable (Ω × ℝ) ℝ _ (mHt.prod Real.measurableSpace)
      (fun p ↦ qReal p * mMk p.2) :=
    hqReal_meas.stronglyMeasurable.mul (hmMk_sm.comp_measurable measurable_snd)
  have hint_sm : StronglyMeasurable[mHt]
      (fun ω ↦ ∫ u in Set.Ioo (0 : ℝ) 1, qReal (ω, u) * mMk u) :=
    hprod_sm.integral_prod_right'
  have heq_sub : condSpectralRiskMeasure P mHt m Y =
      fun ω ↦ -(∫ u in Set.Ioo (0 : ℝ) 1, qReal (ω, u) * mMk u) := by
    ext ω
    rw [condSpectralRiskMeasure_def, neg_inj]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [ae_imp_of_ae_restrict hmMk_ae] with u hu hu_mem
    have hto : toSub u = ⟨u, hu_mem⟩ := by dsimp [toSub]; rw [dite_eq_left]
    simp [qReal, qSub, hto, hu hu_mem]
  have hsm : StronglyMeasurable[mHt] (condSpectralRiskMeasure P mHt m Y) := by
    rw [heq_sub]; exact hint_sm.neg
  have hY_int : Integrable Y P := hY.integrable one_le_two
  have hbound_ae : ∀ᵐ ω ∂P,
      ‖condSpectralRiskMeasure P mHt m Y ω‖ ≤ m 0 * P[fun ω' ↦ |Y ω'| | mHt] ω := by
    filter_upwards [condLaw_integrable_id_ae P hm hY_int,
      condLaw_integral_abs_ae_eq P hm hY_int] with ω hω_int hω_eq
    rw [Real.norm_eq_abs, condSpectralRiskMeasure_def, ← hω_eq]
    exact abs_spectral_le_mul_integral_abs _ hω_int hm_dens
  have hce_L2 : MemLp (fun ω ↦ m 0 * P[fun ω' ↦ |Y ω'| | mHt] ω) 2 P := by
    have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ 2) := convexOn_pow 2
    have hcont : LowerSemicontinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Ici (0 : ℝ)) :=
      (continuous_pow 2).lowerSemicontinuous.lowerSemicontinuousOn _
    have hnonneg : ∀ᵐ ω ∂P, |Y ω| ∈ Set.Ici (0 : ℝ) := ae_of_all P fun _ ↦ abs_nonneg _
    have hjensen :=
      ConvexOn.map_condExp_le (μ := P) hm hcvx hcont hnonneg isClosed_Ici hY_int.norm
        (by simpa [Function.comp_def, Real.norm_eq_abs, sq_abs] using
          hY.integrable_norm_rpow (by norm_num) (by norm_num))
    refine MemLp.const_mul ?_ (m 0)
    refine (memLp_two_iff_integrable_sq
      (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable).mpr ?_
    refine (integrable_condExp (μ := P) (m := mHt) (f := fun ω' ↦ |Y ω'| ^ 2)).mono'
      ((stronglyMeasurable_condExp.mono hm).pow 2).aestronglyMeasurable ?_
    filter_upwards [hjensen] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa [Function.comp_def] using hω
  exact ⟨hsm.aestronglyMeasurable,
    hce_L2.of_le_mul (c := 1) (hsm.mono hm).aestronglyMeasurable
      (by
        filter_upwards [hbound_ae] with ω hω
        rw [one_mul, Real.norm_eq_abs]
        exact hω.trans (le_abs_self _))⟩

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Monotonicity of `condSpectralRiskMeasure`**: if `X ≤ᵐ[P] Y`, then
`ρ_{t,m}(Y) ≤ᵐ[P] ρ_{t,m}(X)`. -/
theorem condSpectralRiskMeasure_mono_ae (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {m : ℝ → ℝ} (hm_dens : IsDecreasingRiskDensity m)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) (hXY : X ≤ᵐ[P] Y) :
    condSpectralRiskMeasure P mHt m Y ≤ᵐ[P] condSpectralRiskMeasure P mHt m X := by
  have ⟨hm_nonneg, _, _, _, _⟩ := hm_dens
  filter_upwards [condLaw_cdf_mono_ae P hm hX.1.aemeasurable hY.1.aemeasurable hXY,
    condLaw_integrable_id_ae P hm hX, condLaw_integrable_id_ae P hm hY] with ω hcdf hX_int hY_int
  simp only [condSpectralRiskMeasure_def, neg_le_neg_iff]
  refine setIntegral_mono_on
    (integrableOn_quantile_mul_density _ hX_int hm_dens)
    (integrableOn_quantile_mul_density _ hY_int hm_dens)
    measurableSet_Ioo fun u hu ↦ ?_
  have hq : condQuantile P mHt X u ω ≤ condQuantile P mHt Y u ω :=
    (Measure.cdf_le_iff_quantile_le _ _).mp hcdf u hu.1 hu.2
  exact mul_le_mul_of_nonneg_right hq (hm_nonneg u hu)

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Normalization of `condSpectralRiskMeasure`**: `ρ_{t,m}(0) =ᵐ[P] 0`. -/
theorem condSpectralRiskMeasure_zero (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) (m : ℝ → ℝ) :
    condSpectralRiskMeasure P mHt m 0 =ᵐ[P] 0 := by
  have hzero_meas : @Measurable Ω ℝ m0 Real.measurableSpace (0 : Ω → ℝ) :=
    @measurable_const ℝ Ω Real.measurableSpace m0 (0 : ℝ)
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂P,
      cdf (condLaw P mHt 0 ω) (q : ℝ) = cdf (Measure.dirac (0 : ℝ)) (q : ℝ) := by
    intro q
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hzero_meas measurableSet_Iic (s := Set.Iic (q : ℝ))
    by_cases hq : (0 : ℝ) ≤ q
    · have hpre : (0 : Ω → ℝ) ⁻¹' Set.Iic (q : ℝ) = Set.univ := by ext _; simp [hq]
      have hce : P[((0 : Ω → ℝ) ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
          fun _ ↦ (1 : ℝ) := by
        rw [hpre]
        have hind : (Set.univ : Set Ω).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
          ext _; simp
        rw [hind]
        have hce1 : P[fun _ : Ω ↦ (1 : ℝ) | mHt] = fun _ ↦ (1 : ℝ) := condExp_const hm (1 : ℝ)
        exact EventuallyEq.of_eq hce1
      filter_upwards [h1, hce] with ω hω1 hω2
      rw [condLaw_def]
      simp only [MeasurableSpace.comap_id, id_eq] at hω1
      rw [cdf_eq_real, cdf_eq_real, hω1, hω2, measureReal_def,
        Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem (Set.mem_Iic.mpr hq)]
      simp
    · have hpre : (0 : Ω → ℝ) ⁻¹' Set.Iic (q : ℝ) = ∅ := by ext _; simp [hq]
      have hce : P[((0 : Ω → ℝ) ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
          fun _ ↦ (0 : ℝ) := by
        rw [hpre]
        have hind : (∅ : Set Ω).indicator (fun _ ↦ (1 : ℝ)) = (0 : Ω → ℝ) := by
          ext _; simp
        rw [hind, condExp_zero]
        exact EventuallyEq.rfl
      filter_upwards [h1, hce] with ω hω1 hω2
      rw [condLaw_def]
      simp only [MeasurableSpace.comap_id, id_eq] at hω1
      rw [cdf_eq_real, cdf_eq_real, hω1, hω2, measureReal_def,
        Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_notMem (Set.notMem_Iic.mpr (not_le.mp hq))]
      simp
  filter_upwards [ae_all_iff.mpr hrat] with ω hω
  have hcdf_all : ∀ x : ℝ, cdf (condLaw P mHt 0 ω) x = cdf (Measure.dirac (0 : ℝ)) x := by
    intro x
    obtain ⟨u, hs⟩ := rat_seq_tendsto_nhdsWithin_Ioi x
    have hs_ici : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝[≥] x) :=
      hs.mono_right (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
    have h1 := ((cdf (condLaw P mHt 0 ω)).right_continuous x).tendsto.comp hs_ici
    have h2 := ((cdf (Measure.dirac (0 : ℝ))).right_continuous x).tendsto.comp hs_ici
    exact tendsto_nhds_unique h1 (h2.congr fun n ↦ (hω (u n)).symm)
  simp only [Pi.zero_apply, condSpectralRiskMeasure_def, neg_eq_zero]
  have hq0 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, condQuantile P mHt 0 u ω * m u = 0 := by
    intro u hu
    have hqu : condQuantile P mHt 0 u ω = 0 := by
      rw [condQuantile_def, ← quantile_dirac_zero hu]
      refine le_antisymm ?_ ?_
      · rw [Measure.quantile_le_iff _ hu.1 hu.2, hcdf_all, ← Measure.quantile_le_iff _ hu.1 hu.2]
      · rw [Measure.quantile_le_iff _ hu.1 hu.2, ← hcdf_all, ← Measure.quantile_le_iff _ hu.1 hu.2]
    rw [hqu, zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo hq0, integral_zero]

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Cash-translation equivariance of `condSpectralRiskMeasure`**: for `c` `mHt`-measurable,
`ρ_{t,m}(Y + c) =ᵐ[P] ρ_{t,m}(Y) - c`. -/
theorem condSpectralRiskMeasure_cash_invariant (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {m : ℝ → ℝ} (hm_dens : IsDecreasingRiskDensity m)
    {Y c : Ω → ℝ} (hY : Integrable Y P) (hc : Integrable c P)
    (hY_meas : @Measurable Ω ℝ m0 Real.measurableSpace Y)
    (hc_sm : StronglyMeasurable[mHt] c) :
    condSpectralRiskMeasure P mHt m (Y + c) =ᵐ[P]
      fun ω ↦ condSpectralRiskMeasure P mHt m Y ω - c ω := by
  have ⟨_, _, _, _, hm_int1⟩ := hm_dens
  have hm_int : IntegrableOn m (Set.Ioo (0 : ℝ) 1) := integrable_of_integral_eq_one hm_int1
  have hc_meas0 : @Measurable Ω ℝ m0 Real.measurableSpace c := (hc_sm.mono hm).measurable
  have hq_shift : ∀ q : ℚ, ∀ᵐ ω ∂P,
      cdf (condLaw P mHt (Y + c) ω) (q : ℝ) = cdf (condLaw P mHt Y ω) ((q : ℝ) - c ω) := by
    intro q
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      (hY_meas.add hc_meas0) measurableSet_Iic (s := Set.Iic (q : ℝ))
    have h2 : P[((Y + c) ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
        fun ω ↦ cdf (condLaw P mHt Y ω) ((q : ℝ) - c ω) := by
      let f_ind : Ω × ℝ → ℝ := fun p ↦ if p.2 + c p.1 ≤ (q : ℝ) then 1 else 0
      have hf_sm : @StronglyMeasurable (Ω × ℝ) ℝ _ (mHt.prod Real.measurableSpace) f_ind :=
        stronglyMeasurable_const.ite
          (measurableSet_le (measurable_snd.add
            (@Measurable.comp (Ω × ℝ) Ω ℝ (mHt.prod Real.measurableSpace) mHt Real.measurableSpace
              c Prod.fst hc_sm.measurable measurable_fst))
            measurable_const)
          stronglyMeasurable_const
      have hf_int : Integrable (fun ω ↦ f_ind (ω, Y ω)) P :=
        Integrable.of_bound
          ((hf_sm.mono (MeasurableSpace.prod_mono hm le_rfl)).comp_measurable
            (measurable_id.prodMk hY_meas)).aestronglyMeasurable
          1 (ae_of_all P fun ω ↦ by dsimp [f_ind]; split_ifs <;> norm_num)
      have hdis := condExp_prod_ae_eq_integral_condDistrib (μ := P) (mβ := mHt)
        (id_measurable_of_le hm) hY_meas.aemeasurable hf_sm hf_int
      have hce_eq : P[((Y + c) ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] =
          P[fun ω ↦ f_ind (ω, Y ω) | mHt] := by
        congr 1
      rw [hce_eq]
      filter_upwards [hdis] with ω hω
      rw [condLaw_def]
      simp only [MeasurableSpace.comap_id, id_eq] at hω
      rw [hω, cdf_eq_real, measureReal_def]
      have hset : ∀ y : ℝ,
          f_ind (ω, y) = (Set.Iic ((q : ℝ) - c ω)).indicator (fun _ ↦ (1 : ℝ)) y := by
        intro y
        by_cases h1 : y + c ω ≤ (q : ℝ)
        · have h2 : y ≤ (q : ℝ) - c ω := le_sub_iff_add_le.mpr h1
          simp [f_ind, Set.indicator, h1, h2]
        · have h2 : ¬ y ≤ (q : ℝ) - c ω := fun hle ↦ h1 (le_sub_iff_add_le.mp hle)
          simp [f_ind, Set.indicator, h1, h2]
      simp_rw [hset]
      rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one, measureReal_def]
    filter_upwards [h1, h2] with ω hω1 hω2
    simp only [MeasurableSpace.comap_id, id_eq] at hω1
    rw [cdf_eq_real]
    rw [condLaw_def] at hω2
    rw [condLaw_def, condLaw_def, hω1, hω2]
  filter_upwards [ae_all_iff.mpr hq_shift,
    condLaw_integrable_id_ae P hm hY, condLaw_integrable_id_ae P hm (hY.add hc)] with ω hω hY_int _
  have hcdf_all : ∀ z : ℝ, cdf (condLaw P mHt (Y + c) ω) z = cdf (condLaw P mHt Y ω) (z - c ω) := by
    intro z
    obtain ⟨u, hu⟩ := rat_seq_tendsto_nhdsWithin_Ioi z
    have hu_ici : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝[≥] z) :=
      hu.mono_right (nhdsWithin_mono z Set.Ioi_subset_Ici_self)
    have hlim1 : Tendsto (fun n ↦ cdf (condLaw P mHt (Y + c) ω) (u n : ℝ)) atTop
        (𝓝 (cdf (condLaw P mHt (Y + c) ω) z)) :=
      ((cdf (condLaw P mHt (Y + c) ω)).right_continuous z).tendsto.comp hu_ici
    have hu_shift : Tendsto (fun n ↦ (u n : ℝ) - c ω) atTop (𝓝[≥] (z - c ω)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (hu.mono_right nhdsWithin_le_nhds).sub_const (c ω)
      · filter_upwards [(tendsto_nhdsWithin_iff.mp hu).2] with n hn
        simp only [Set.mem_Ioi] at hn; exact sub_le_sub_right hn.le (c ω)
    have hlim2 : Tendsto (fun n ↦ cdf (condLaw P mHt Y ω) ((u n : ℝ) - c ω)) atTop
        (𝓝 (cdf (condLaw P mHt Y ω) (z - c ω))) :=
      ((cdf (condLaw P mHt Y ω)).right_continuous (z - c ω)).tendsto.comp hu_shift
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun n ↦ (hω (u n)).symm)
  have hquant_shift : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      condQuantile P mHt (Y + c) u ω = condQuantile P mHt Y u ω + c ω := by
    intro u hu
    rw [condQuantile_def, condQuantile_def]
    refine le_antisymm ?_ ?_
    · rw [Measure.quantile_le_iff _ hu.1 hu.2, hcdf_all, add_sub_cancel_right]
      exact Measure.le_cdf_quantile _ hu.2
    · apply le_sub_iff_add_le.mp
      rw [Measure.quantile_le_iff _ hu.1 hu.2, ← hcdf_all]
      exact Measure.le_cdf_quantile _ hu.2
  rw [condSpectralRiskMeasure_def, condSpectralRiskMeasure_def]
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, condQuantile P mHt (Y + c) u ω * m u =
      ∫ u in Set.Ioo (0 : ℝ) 1, (condQuantile P mHt Y u ω * m u + c ω * m u) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [hquant_shift u hu]; ring
  rw [hcongr]
  have hint_add : ∫ u in Set.Ioo (0 : ℝ) 1, (condQuantile P mHt Y u ω * m u + c ω * m u) =
      (∫ u in Set.Ioo (0 : ℝ) 1, condQuantile P mHt Y u ω * m u) +
        ∫ u in Set.Ioo (0 : ℝ) 1, c ω * m u :=
    integral_add (integrableOn_quantile_mul_density _ hY_int hm_dens) (hm_int.const_mul (c ω))
  simp_rw [condQuantile_def] at hint_add ⊢
  rw [hint_add, integral_const_mul, hm_int1, mul_one, neg_add]
  ring

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Subadditivity of `condSpectralRiskMeasure`** (Lemma 5):
`ρ_{t,m}(X + Y) ≤ᵐ[P] ρ_{t,m}(X) + ρ_{t,m}(Y)`. -/
theorem condSpectralRiskMeasure_subadditive (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {m : ℝ → ℝ} (hm_dens : IsDecreasingRiskDensity m)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    condSpectralRiskMeasure P mHt m (X + Y) ≤ᵐ[P]
      condSpectralRiskMeasure P mHt m X + condSpectralRiskMeasure P mHt m Y := by
  have ⟨hm_nonneg, hm_anti, hm_bdd, _, _⟩ := hm_dens
  let nPow : ℕ → ℕ := fun n ↦ 2 ^ (n + 1)
  have hmStep_sum : ∀ (n : ℕ) {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) 1 →
      dyadicDensityStep m n u = ∑ j ∈ Finset.Ico 1 (nPow n),
        (m ((j : ℝ) / nPow n) - if j + 1 < nPow n then m (((j + 1 : ℕ) : ℝ) / nPow n) else 0) *
          (Set.Ioo (0 : ℝ) ((j : ℝ) / nPow n)).indicator (fun _ ↦ (1 : ℝ)) u := by
    intro n u hu
    set k := nPow n
    have hk_pos : (0 : ℝ) < k := by positivity
    set r : ℕ := ⌊(k : ℝ) * u⌋₊
    have hr_lt : r < k := (Nat.floor_lt (mul_nonneg hk_pos.le hu.1.le)).mpr (by nlinarith [hu.2])
    have hu_mem : ∀ j ∈ Finset.Ico 1 k,
        u ∈ Set.Ioo (0 : ℝ) ((j : ℝ) / k) ↔ r + 1 ≤ j := by
      intro j _
      simp only [Set.mem_Ioo, hu.1, true_and, lt_div_iff₀ hk_pos, mul_comm u]
      constructor
      · intro hlt
        exact (Nat.floor_lt (mul_nonneg hk_pos.le hu.1.le)).mpr hlt
      · intro hle
        have hle_cast : ((r + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hle
        push_cast at hle_cast
        exact (Nat.lt_floor_add_one ((k : ℝ) * u)).trans_le hle_cast
    let f : ℕ → ℝ := fun j ↦ if j < k then m ((j : ℝ) / k) else 0
    have hcongr : ∑ j ∈ Finset.Ico 1 k,
        (m ((j : ℝ) / k) - if j + 1 < k then m (((j + 1 : ℕ) : ℝ) / k) else 0) *
          (Set.Ioo (0 : ℝ) ((j : ℝ) / k)).indicator (fun _ ↦ (1 : ℝ)) u =
        ∑ j ∈ Finset.Ico (r + 1) k, (f j - f (j + 1)) := by
      rw [← Finset.sum_subset (Finset.Ico_subset_Ico (Nat.le_add_left 1 r) le_rfl)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < k := (Finset.mem_Ico.mp hj).2
        have hj_ge : r + 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hj1 : 1 ≤ j := Nat.le_trans (Nat.le_add_left 1 r) hj_ge
        rw [Set.indicator_of_mem ((hu_mem j (Finset.mem_Ico.mpr ⟨hj1, hj_lt⟩)).mpr hj_ge)]
        simp [f, hj_lt]
      · intro j hj hnot
        have hj_not_ge : ¬ r + 1 ≤ j :=
          fun hge ↦ hnot (Finset.mem_Ico.mpr ⟨hge, (Finset.mem_Ico.mp hj).2⟩)
        rw [Set.indicator_of_notMem ((hu_mem j hj).not.mpr hj_not_ge), mul_zero]
    rw [hcongr]
    have htele := sum_Ico_telescope f (by omega : r + 1 ≤ k)
    simp only [f, lt_irrefl, ↓reduceIte, sub_zero] at htele
    dsimp [dyadicDensityStep]
    change (if r + 1 < k then m (((r + 1 : ℕ) : ℝ) / k) else 0) =
      ∑ j ∈ Finset.Ico (r + 1) k, (f j - f (j + 1))
    rw [htele]
  have hall_dyadic : ∀ᵐ ω ∂P, ∀ (n : ℕ) (j : ℕ), 1 ≤ j → j < nPow n →
      (-∫ u in Set.Ioo (0 : ℝ) ((j : ℝ) / nPow n), condQuantile P mHt (X + Y) u ω) ≤
        (-∫ u in Set.Ioo (0 : ℝ) ((j : ℝ) / nPow n), condQuantile P mHt X u ω) +
        (-∫ u in Set.Ioo (0 : ℝ) ((j : ℝ) / nPow n), condQuantile P mHt Y u ω) := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro j
    by_cases hcond : 1 ≤ j ∧ j < nPow n
    · obtain ⟨hj1, hj2⟩ := hcond
      have hk_pos : (0 : ℝ) < nPow n := by positivity
      have hα_pos : 0 < (j : ℝ) / nPow n := div_pos (Nat.cast_pos.mpr hj1) hk_pos
      have hα_lt1 : (j : ℝ) / nPow n < 1 := (div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hj2)
      have hβ : 1 - (j : ℝ) / nPow n ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hsub := dyadic_partial_subadditive P hm hX hY hβ
      filter_upwards [hsub] with ω hω _ _
      simpa only [sub_sub_cancel] using hω
    · exact ae_of_all P fun _ h1 h2 ↦ absurd ⟨h1, h2⟩ hcond
  filter_upwards [hall_dyadic, condLaw_integrable_id_ae P hm hX, condLaw_integrable_id_ae P hm hY,
    condLaw_integrable_id_ae P hm (hX.add hY)] with ω hω_dy hX_int hY_int hXY_int
  have hstep_le : ∀ n : ℕ,
      (-∫ u in Set.Ioo (0 : ℝ) 1, condQuantile P mHt (X + Y) u ω * dyadicDensityStep m n u) ≤
        (-∫ u in Set.Ioo (0 : ℝ) 1, condQuantile P mHt X u ω * dyadicDensityStep m n u) +
        (-∫ u in Set.Ioo (0 : ℝ) 1, condQuantile P mHt Y u ω * dyadicDensityStep m n u) := by
    intro n
    let k := nPow n
    have hk_pos : (0 : ℝ) < k := by positivity
    let w : ℕ → ℝ := fun j ↦
      m ((j : ℝ) / k) - if j + 1 < k then m (((j + 1 : ℕ) : ℝ) / k) else 0
    have hw_nonneg : ∀ j ∈ Finset.Ico 1 k, 0 ≤ w j := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj
      have hj_mem : (j : ℝ) / k ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (Nat.cast_pos.mpr (by omega)) hk_pos,
          (div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hjk)⟩
      dsimp [w]
      split_ifs with hj1_lt
      · have hj1_mem : (((j + 1 : ℕ) : ℝ) / k) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (by positivity) hk_pos, (div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hj1_lt)⟩
        have hle : (j : ℝ) / k ≤ (((j + 1 : ℕ) : ℝ) / k) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hk_pos.le
        exact sub_nonneg.mpr (hm_anti ⟨hj_mem.1.le, hj_mem.2⟩ ⟨hj1_mem.1.le, hj1_mem.2⟩ hle)
      · exact sub_nonneg.mpr (hm_nonneg _ hj_mem)
    have hdecomp : ∀ {Z : Ω → ℝ}, Integrable id (condLaw P mHt Z ω) →
        (-∫ u in Set.Ioo (0 : ℝ) 1, condQuantile P mHt Z u ω * dyadicDensityStep m n u) =
          ∑ j ∈ Finset.Ico 1 k,
            w j * (-∫ u in Set.Ioo (0 : ℝ) ((j : ℝ) / k), condQuantile P mHt Z u ω) := by
      intro Z hZ_int
      have hq_int : IntegrableOn (fun u ↦ condQuantile P mHt Z u ω) (Set.Ioo (0 : ℝ) 1) :=
        (Measure.integrableOn_quantile_iff _).mpr hZ_int
      have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, condQuantile P mHt Z u ω * dyadicDensityStep m n u =
          ∫ u in Set.Ioo (0 : ℝ) 1, ∑ j ∈ Finset.Ico 1 k,
            (Set.Ioo (0 : ℝ) ((j : ℝ) / k)).indicator
              (fun v ↦ w j * condQuantile P mHt Z v ω) u := by
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [hmStep_sum n hu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hmem : u ∈ Set.Ioo (0 : ℝ) ((j : ℝ) / k)
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; dsimp [w, k]; ring
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]; ring
      rw [hcongr, integral_finset_sum_restrict]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj
        have hsub_oo : Set.Ioo (0 : ℝ) ((j : ℝ) / k) ⊆ Set.Ioo (0 : ℝ) 1 :=
          Set.Ioo_subset_Ioo_right ((div_lt_one hk_pos).mpr (Nat.cast_lt.mpr hjk)).le
        rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub_oo,
          integral_const_mul]
        ring
      · intro j _
        exact (hq_int.const_mul (w j)).indicator measurableSet_Ioo
    rw [hdecomp hXY_int, hdecomp hX_int, hdecomp hY_int, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hω_dy n j hj1 hjk) (hw_nonneg j hj)
  have hlim : ∀ {Z : Ω → ℝ}, Integrable id (condLaw P mHt Z ω) →
      Tendsto (fun n : ℕ ↦
        -∫ u in Set.Ioo (0 : ℝ) 1, condQuantile P mHt Z u ω * dyadicDensityStep m n u)
        atTop (𝓝 (condSpectralRiskMeasure P mHt m Z ω)) := by
    intro Z hZ_int
    rw [condSpectralRiskMeasure_def]
    refine Tendsto.neg ?_
    have hmeas_step : ∀ n : ℕ, AEStronglyMeasurable
        (fun u ↦ condQuantile P mHt Z u ω * dyadicDensityStep m n u)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun n ↦
      (Measure.measurable_quantile _).aestronglyMeasurable.mul
        (dyadicDensityStep_measurable m n).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun u ↦ m 0 * |condQuantile P mHt Z u ω|)
      hmeas_step ((integrableOn_abs_quantile _ hZ_int).const_mul (m 0)) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      obtain ⟨h0, hle⟩ := dyadicDensityStep_bounds hm_dens n hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, mul_comm]
      exact mul_le_mul_of_nonneg_right (hle.trans (hm_bdd u ⟨hu.1.le, hu.2⟩)) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact tendsto_const_nhds.mul (dyadicDensityStep_tendsto hm_dens hu)
  exact le_of_tendsto_of_tendsto (hlim hXY_int) ((hlim hX_int).add (hlim hY_int))
    (Eventually.of_forall hstep_le)

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Positive homogeneity of `condSpectralRiskMeasure`**: for `lam ≥ 0`,
`ρ_{t,m}(lam • Y) =ᵐ[P] lam • ρ_{t,m}(Y)`. -/
theorem condSpectralRiskMeasure_pos_hom (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) (m : ℝ → ℝ)
    {Y : Ω → ℝ} (hY_meas : @Measurable Ω ℝ m0 Real.measurableSpace Y)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    condSpectralRiskMeasure P mHt m (lam • Y) =ᵐ[P]
      lam • condSpectralRiskMeasure P mHt m Y := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hz : (0 : ℝ) • Y = 0 := zero_smul ℝ Y
    have hz2 : (0 : ℝ) • condSpectralRiskMeasure P mHt m Y = 0 := zero_smul ℝ _
    rw [hz, hz2]
    exact condSpectralRiskMeasure_zero P hm m
  have hsmul_meas : @Measurable Ω ℝ m0 Real.measurableSpace (lam • Y) :=
    (continuous_const_smul lam).measurable.comp hY_meas
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂P,
      cdf (condLaw P mHt (lam • Y) ω) (q : ℝ) =
        cdf ((condLaw P mHt Y ω).map (fun y ↦ lam * y)) (q : ℝ) := by
    intro q
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hsmul_meas measurableSet_Iic (s := Set.Iic (q : ℝ))
    have h2 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
      hY_meas measurableSet_Iic (s := Set.Iic ((q : ℝ) / lam))
    have hset : (lam • Y) ⁻¹' Set.Iic (q : ℝ) = Y ⁻¹' Set.Iic ((q : ℝ) / lam) := by
      ext ω; simp [le_div_iff₀ hlam_pos, mul_comm lam]
    rw [hset] at h1
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [condLaw_def, condLaw_def]
    simp only [MeasurableSpace.comap_id, id_eq] at hω1 hω2
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply (measurable_const_mul lam) measurableSet_Iic]
    have hpre : (fun y : ℝ ↦ lam * y) ⁻¹' Set.Iic (q : ℝ) = Set.Iic ((q : ℝ) / lam) := by
      ext y; simp [le_div_iff₀ hlam_pos, mul_comm lam]
    rw [hpre, ← measureReal_def, ← measureReal_def, hω1, ← hω2]
  filter_upwards [ae_all_iff.mpr hrat] with ω hω
  have hcdf_all : ∀ x : ℝ,
      cdf (condLaw P mHt (lam • Y) ω) x =
        cdf ((condLaw P mHt Y ω).map (fun y ↦ lam * y)) x := by
    intro x
    obtain ⟨u, hs⟩ := rat_seq_tendsto_nhdsWithin_Ioi x
    have hs_ici : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝[≥] x) :=
      hs.mono_right (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
    have h1 := ((cdf (condLaw P mHt (lam • Y) ω)).right_continuous x).tendsto.comp hs_ici
    have h2 :=
      ((cdf ((condLaw P mHt Y ω).map (fun y ↦ lam * y))).right_continuous x).tendsto.comp hs_ici
    exact tendsto_nhds_unique h1 (h2.congr fun n ↦ (hω (u n)).symm)
  have hq_all : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      condQuantile P mHt (lam • Y) u ω = lam * condQuantile P mHt Y u ω := by
    intro u hu
    rw [condQuantile_def, condQuantile_def, ← quantile_map_const_mul_pos _ hlam_pos hu]
    refine le_antisymm ?_ ?_
    · rw [Measure.quantile_le_iff _ hu.1 hu.2, hcdf_all, ← Measure.quantile_le_iff _ hu.1 hu.2]
    · rw [Measure.quantile_le_iff _ hu.1 hu.2, ← hcdf_all, ← Measure.quantile_le_iff _ hu.1 hu.2]
  simp only [Pi.smul_apply, smul_eq_mul, condSpectralRiskMeasure_def]
  have hcongr : ∫ u in Set.Ioo (0 : ℝ) 1, condQuantile P mHt (lam • Y) u ω * m u =
      ∫ u in Set.Ioo (0 : ℝ) 1, lam * (condQuantile P mHt Y u ω * m u) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [hq_all u hu]; ring
  rw [hcongr, integral_const_mul]
  ring

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Conditional law invariance of `condSpectralRiskMeasure`** (Definition 3). -/
theorem condSpectralRiskMeasure_isCondLawInvariant (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) (m : ℝ → ℝ) :
    IsCondLawInvariant P mHt (condSpectralRiskMeasure P mHt m) := by
  intro X Y hX hY heq
  let X' : Ω → ℝ := hX.mk X
  let Y' : Ω → ℝ := hY.mk Y
  have hX'_meas : @Measurable Ω ℝ m0 Real.measurableSpace X' := hX.measurable_mk
  have hY'_meas : @Measurable Ω ℝ m0 Real.measurableSpace Y' := hY.measurable_mk
  have hlawX : condLaw P mHt X = condLaw P mHt X' := condLaw_congr_ae P mHt hX.ae_eq_mk
  have hlawY : condLaw P mHt Y = condLaw P mHt Y' := condLaw_congr_ae P mHt hY.ae_eq_mk
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂P,
      cdf (condLaw P mHt X' ω) (q : ℝ) = cdf (condLaw P mHt Y' ω) (q : ℝ) := by
    intro q
    have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm) hX'_meas
      measurableSet_Iic (s := Set.Iic (q : ℝ))
    have h2 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm) hY'_meas
      measurableSet_Iic (s := Set.Iic (q : ℝ))
    have h3 := heq (Set.Iic (q : ℝ)) measurableSet_Iic
    have hceX : P[(X ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
        P[(X' ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] := by
      refine condExp_congr_ae ?_
      filter_upwards [hX.ae_eq_mk] with ω hω
      have hω' : X ω = X' ω := hω
      by_cases hle : X ω ≤ (q : ℝ)
      · have hle' : X' ω ≤ (q : ℝ) := hω' ▸ hle
        simp [Set.indicator, hle, hle']
      · have hle' : ¬ X' ω ≤ (q : ℝ) := hω' ▸ hle
        simp [Set.indicator, hle, hle']
    have hceY : P[(Y ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
        P[(Y' ⁻¹' Set.Iic (q : ℝ)).indicator (fun _ ↦ (1 : ℝ)) | mHt] := by
      refine condExp_congr_ae ?_
      filter_upwards [hY.ae_eq_mk] with ω hω
      have hω' : Y ω = Y' ω := hω
      by_cases hle : Y ω ≤ (q : ℝ)
      · have hle' : Y' ω ≤ (q : ℝ) := hω' ▸ hle
        simp [Set.indicator, hle, hle']
      · have hle' : ¬ Y' ω ≤ (q : ℝ) := hω' ▸ hle
        simp [Set.indicator, hle, hle']
    filter_upwards [h1, h2, h3, hceX, hceY] with ω hω1 hω2 hω3 hω4 hω5
    rw [condLaw_def, condLaw_def]
    simp only [MeasurableSpace.comap_id, id_eq] at hω1 hω2
    rw [cdf_eq_real, cdf_eq_real, hω1, hω2, ← hω4, ← hω5, hω3]
  filter_upwards [ae_all_iff.mpr hrat] with ω hω
  have hcdf_all : ∀ x : ℝ, cdf (condLaw P mHt X' ω) x = cdf (condLaw P mHt Y' ω) x := by
    intro x
    obtain ⟨u, hs⟩ := rat_seq_tendsto_nhdsWithin_Ioi x
    have hs_ici : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝[≥] x) :=
      hs.mono_right (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
    have h1 := ((cdf (condLaw P mHt X' ω)).right_continuous x).tendsto.comp hs_ici
    have h2 := ((cdf (condLaw P mHt Y' ω)).right_continuous x).tendsto.comp hs_ici
    exact tendsto_nhds_unique h1 (h2.congr fun n ↦ (hω (u n)).symm)
  simp only [condSpectralRiskMeasure_def, condQuantile_def, hlawX, hlawY]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  congr 1
  refine le_antisymm ?_ ?_
  · rw [Measure.quantile_le_iff _ hu.1 hu.2, hcdf_all, ← Measure.quantile_le_iff _ hu.1 hu.2]
  · rw [Measure.quantile_le_iff _ hu.1 hu.2, ← hcdf_all, ← Measure.quantile_le_iff _ hu.1 hu.2]

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Lemma 5**: for any decreasing, bounded, right-continuous
probability density `m` on `[0, 1)`, the conditional spectral risk measure `ρ_{t,m}` is
conditional-$L^1$ Lipschitz continuous with constant `m 0`:
$$|\rho_{t,m}(Y) - \rho_{t,m}(X)| \le m(0)\,\mathbb{E}[|Y - X| \mid \mathcal{H}_t]
\quad \text{a.s.}$$ -/
theorem condSpectralRiskMeasure_condL1Lipschitz (P : Measure Ω) [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {m : ℝ → ℝ} (hm_dens : IsDecreasingRiskDensity m)
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (fun ω ↦ |condSpectralRiskMeasure P mHt m Y ω - condSpectralRiskMeasure P mHt m X ω|) ≤ᵐ[P]
      fun ω ↦ m 0 * P[fun ω' ↦ |Y ω' - X ω'| | mHt] ω := by
  have ⟨hm_nonneg, _, hm_bdd, _, _⟩ := hm_dens
  have hm0 : 0 ≤ m 0 := by
    have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact (hm_nonneg _ h12).trans (hm_bdd _ ⟨by norm_num, by norm_num⟩)
  have hX_int : Integrable X P := hX.integrable one_le_two
  have hY_int : Integrable Y P := hY.integrable one_le_two
  let W : Ω → ℝ := fun ω ↦ |Y ω - X ω|
  have hW_int : Integrable W P := (hY_int.sub hX_int).norm
  let W' : Ω → ℝ := fun ω ↦ max (hW_int.1.mk W ω) 0
  have hW'_meas : @Measurable Ω ℝ m0 Real.measurableSpace W' :=
    hW_int.1.measurable_mk.sup measurable_const
  have hW_ae_W' : W =ᵐ[P] W' := by
    filter_upwards [hW_int.1.ae_eq_mk] with ω hω
    dsimp [W']
    rw [← hω, max_eq_left (abs_nonneg _)]
  have hW_eq : condLaw P mHt (-W) = condLaw P mHt (-W') :=
    condLaw_congr_ae P mHt hW_ae_W'.neg
  have hsub1 := condSpectralRiskMeasure_subadditive P hm hm_dens hX_int (hY_int.sub hX_int)
  have hsub2 := condSpectralRiskMeasure_subadditive P hm hm_dens hY_int (hX_int.sub hY_int)
  have hmono1 := condSpectralRiskMeasure_mono_ae P hm hm_dens hW_int.neg (hY_int.sub hX_int)
    (ae_of_all P fun ω ↦ by dsimp [W]; linarith [neg_le_abs (Y ω - X ω)])
  have hmono2 := condSpectralRiskMeasure_mono_ae P hm hm_dens hW_int.neg (hX_int.sub hY_int)
    (ae_of_all P fun ω ↦ by dsimp [W]; linarith [le_abs_self (Y ω - X ω)])
  have hnegW_bound : condSpectralRiskMeasure P mHt m (-W) ≤ᵐ[P]
      fun ω ↦ m 0 * P[W | mHt] ω := by
    have hnonpos_ae : ∀ᵐ ω ∂P, ∀ u ∈ Set.Ioo (0 : ℝ) 1, condQuantile P mHt (-W') u ω ≤ 0 := by
      have h1 := condDistrib_ae_eq_condExp (μ := P) (mβ := mHt) (id_measurable_of_le hm)
        hW'_meas.neg measurableSet_Iic (s := Set.Iic 0)
      have hfull : P[((-W') ⁻¹' Set.Iic 0).indicator (fun _ ↦ (1 : ℝ)) | mHt] =ᵐ[P]
          fun _ ↦ (1 : ℝ) := by
        have hpre : (-W') ⁻¹' Set.Iic 0 = Set.univ := by
          ext ω
          simp only [Set.mem_preimage, Pi.neg_apply, Set.mem_Iic, Left.neg_nonpos_iff,
            Set.mem_univ, iff_true]
          exact le_max_right _ _
        rw [hpre]
        have hind : (Set.univ : Set Ω).indicator (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
          ext _; simp
        rw [hind]
        exact EventuallyEq.of_eq (condExp_const hm (1 : ℝ))
      filter_upwards [h1, hfull] with ω hω1 hω2 u hu
      simp only [MeasurableSpace.comap_id, id_eq] at hω1
      rw [condQuantile_def, Measure.quantile_le_iff _ hu.1 hu.2, cdf_eq_real]
      rw [condLaw_def]
      rw [hω1, hω2]
      exact hu.2.le
    filter_upwards [hnonpos_ae, condLaw_integrable_id_ae P hm hW_int.neg,
      condLaw_integral_abs_ae_eq P hm hW_int.neg] with ω hnonpos hnegW_int hnegW_abs
    have hce_abs : P[fun ω' ↦ |(-W) ω'| | mHt] ω = P[W | mHt] ω := by
      have heq : (fun ω' ↦ |(-W) ω'|) = W := by ext ω'; simp [W]
      rw [heq]
    rw [condSpectralRiskMeasure_def]
    have hq_congr : ∀ u : ℝ, condQuantile P mHt (-W) u ω = condQuantile P mHt (-W') u ω := by
      intro u; simp only [condQuantile_def, hW_eq]
    have hint_neg : IntegrableOn (fun u ↦ -condQuantile P mHt (-W) u ω * m u)
        (Set.Ioo (0 : ℝ) 1) := by
      have hcongr_fn : (fun u ↦ -condQuantile P mHt (-W) u ω * m u) =
          -(fun u ↦ ((condLaw P mHt (-W)) ω).quantile u * m u) := by
        ext u; simp [condQuantile_def]
      rw [hcongr_fn]
      exact (integrableOn_quantile_mul_density _ hnegW_int hm_dens).neg
    have hint_rhs : IntegrableOn (fun u ↦ m 0 * -condQuantile P mHt (-W) u ω)
        (Set.Ioo (0 : ℝ) 1) :=
      IntegrableOn.congr_fun ((integrableOn_abs_quantile _ hnegW_int).const_mul (m 0))
        (fun u hu ↦ by
          simp only [condQuantile_def]
          rw [abs_of_nonpos (by rw [← condQuantile_def, hq_congr]; exact hnonpos u hu)])
        measurableSet_Ioo
    calc -∫ u in Set.Ioo (0 : ℝ) 1, condQuantile P mHt (-W) u ω * m u
        = ∫ u in Set.Ioo (0 : ℝ) 1, (-condQuantile P mHt (-W) u ω) * m u := by
          rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
      _ ≤ ∫ u in Set.Ioo (0 : ℝ) 1, m 0 * (-condQuantile P mHt (-W) u ω) := by
          refine setIntegral_mono_on hint_neg hint_rhs measurableSet_Ioo fun u hu ↦ ?_
          have hq_nonneg : 0 ≤ -condQuantile P mHt (-W) u ω := by
            rw [hq_congr]; exact neg_nonneg.mpr (hnonpos u hu)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hm_bdd u ⟨hu.1.le, hu.2⟩) hq_nonneg
      _ = m 0 * ∫ u in Set.Ioo (0 : ℝ) 1, |condQuantile P mHt (-W) u ω| := by
          rw [integral_const_mul]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
          rw [abs_of_nonpos (by rw [hq_congr]; exact hnonpos u hu)]
      _ = m 0 * P[W | mHt] ω := by
          simp_rw [condQuantile_def]
          rw [integral_abs_quantile_eq, hnegW_abs, hce_abs]
  have hXY_eq : X + (Y - X) = Y := by ext ω; simp
  have hYX_eq : Y + (X - Y) = X := by ext ω; simp
  rw [hXY_eq] at hsub1
  rw [hYX_eq] at hsub2
  filter_upwards [hsub1, hsub2, hmono1, hmono2, hnegW_bound] with ω h1 h2 h3 h4 h5
  simp only [Pi.add_apply] at h1 h2
  rw [abs_le]
  constructor <;> linarith

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- **Full bundle of Lemma 5**: for a dynamic filtration
`(H_t)_{t=0}^T` and a decreasing, bounded, right-continuous probability density `m`,
`(ρ_{t,m})_{t=0}^{T-1}` is a conditional-law-invariant dynamic monetary risk measure on `L^2`
whose steps are all conditional-$L^1$ Lipschitz continuous with constant `m 0`. -/
theorem condSpectralRiskMeasure_isDynamicMonetaryRiskMeasure_and_lipschitz
    (P : Measure Ω) [IsProbabilityMeasure P] {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} (hH : ∀ t : Fin (T + 1), H t ≤ m0)
    {m : ℝ → ℝ} (hm_dens : IsDecreasingRiskDensity m) :
    IsDynamicMonetaryRiskMeasure P H (fun t ↦ condSpectralRiskMeasure P (H t.castSucc) m) ∧
    (∀ t : Fin T,
      IsCondLawInvariant P (H t.castSucc) (condSpectralRiskMeasure P (H t.castSucc) m)) ∧
    (∀ (t : Fin T) {X Y : Ω → ℝ},
      InCondL2 P (H t.succ) X → InCondL2 P (H t.succ) Y →
      (fun ω ↦ |condSpectralRiskMeasure P (H t.castSucc) m Y ω -
        condSpectralRiskMeasure P (H t.castSucc) m X ω|) ≤ᵐ[P]
        fun ω ↦ m 0 * P[fun ω' ↦ |Y ω' - X ω'| | H t.castSucc] ω) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t Y hY
    exact condSpectralRiskMeasure_inCondL2 P (hH t.castSucc) hm_dens hY.2
  · intro t Y lam hY hlam
    have hY_aem : @AEMeasurable Ω ℝ Real.measurableSpace m0 Y P :=
      (hY.1.mono (hH t.succ)).aemeasurable
    let Y' : Ω → ℝ := hY_aem.mk Y
    have hY'_meas : @Measurable Ω ℝ m0 Real.measurableSpace Y' := hY_aem.measurable_mk
    have hY_ae : Y =ᵐ[P] Y' := hY_aem.ae_eq_mk
    have hY'_int : Integrable Y' P := (hY.2.integrable one_le_two).congr hY_ae
    let lam' : Ω → ℝ := hlam.1.mk lam
    have hlam'_sm : StronglyMeasurable[H t.castSucc] lam' := hlam.1.stronglyMeasurable_mk
    have hlam_ae : lam =ᵐ[P] lam' := hlam.1.ae_eq_mk
    have hlam'_int : Integrable lam' P := (hlam.2.integrable one_le_two).congr hlam_ae
    have hci := condSpectralRiskMeasure_cash_invariant P (hH t.castSucc) hm_dens
      hY'_int hlam'_int hY'_meas hlam'_sm
    have hlaw1 : condLaw P (H t.castSucc) (Y + lam) = condLaw P (H t.castSucc) (Y' + lam') :=
      condLaw_congr_ae P (H t.castSucc) (hY_ae.add hlam_ae)
    have hlaw2 : condLaw P (H t.castSucc) Y = condLaw P (H t.castSucc) Y' :=
      condLaw_congr_ae P (H t.castSucc) hY_ae
    filter_upwards [hci, hlam_ae] with ω hω hlam_ω
    simp only [Pi.sub_apply, condSpectralRiskMeasure_def, condQuantile_def, hlaw1, hlaw2] at hω ⊢
    rw [hω, hlam_ω]
  · intro t Y Y' hY hY' hYY'
    exact condSpectralRiskMeasure_mono_ae P (hH t.castSucc) hm_dens
      (hY.2.integrable one_le_two) (hY'.2.integrable one_le_two) hYY'
  · intro t
    exact condSpectralRiskMeasure_zero P (hH t.castSucc) m
  · intro t
    exact condSpectralRiskMeasure_isCondLawInvariant P (hH t.castSucc) m
  · intro t X Y hX hY
    exact condSpectralRiskMeasure_condL1Lipschitz P (hH t.castSucc) hm_dens hX.2 hY.2

/-- The linear decreasing density `m(u) = 2(1 - u)` satisfies `IsDecreasingRiskDensity`. -/
theorem isDecreasingRiskDensity_linear :
    IsDecreasingRiskDensity (fun u : ℝ ↦ 2 * (1 - u)) := by
  refine ⟨fun u hu ↦ by linarith [hu.2],
    fun u _ v _ huv ↦ by linarith,
    fun u hu ↦ by linarith [hu.1],
    fun u _ ↦
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.continuousWithinAt,
    ?_⟩
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hid,
    intervalIntegral.integral_const, integral_id]
  norm_num

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Concrete instantiation of Lemma 5 for the non-constant decreasing
risk density `m(u) = 2(1 - u)`: `(ρ_{t,m})_{t=0}^{T-1}` is a conditional-law-invariant dynamic
monetary risk measure on `L^2` with conditional-$L^1$ Lipschitz constant `2 * (1 - 0)`. -/
theorem condSpectralRiskMeasure_linear_density_isDynamicMonetaryRiskMeasure
    (P : Measure Ω) [IsProbabilityMeasure P] {T : ℕ}
    {H : Fin (T + 1) → MeasurableSpace Ω} (hH : ∀ t : Fin (T + 1), H t ≤ m0) :
    IsDynamicMonetaryRiskMeasure P H
      (fun t ↦ condSpectralRiskMeasure P (H t.castSucc) (fun u : ℝ ↦ 2 * (1 - u))) ∧
    (∀ t : Fin T,
      IsCondLawInvariant P (H t.castSucc)
        (condSpectralRiskMeasure P (H t.castSucc) (fun u : ℝ ↦ 2 * (1 - u)))) ∧
    (∀ (t : Fin T) {X Y : Ω → ℝ},
      InCondL2 P (H t.succ) X → InCondL2 P (H t.succ) Y →
      (fun ω ↦ |condSpectralRiskMeasure P (H t.castSucc) (fun u : ℝ ↦ 2 * (1 - u)) Y ω -
        condSpectralRiskMeasure P (H t.castSucc) (fun u : ℝ ↦ 2 * (1 - u)) X ω|) ≤ᵐ[P]
        fun ω ↦ (2 * (1 - 0)) * P[fun ω' ↦ |Y ω' - X ω'| | H t.castSucc] ω) :=
  condSpectralRiskMeasure_isDynamicMonetaryRiskMeasure_and_lipschitz P hH
    isDecreasingRiskDensity_linear

private lemma measurePreserving_one_sub_Ioo :
    MeasurePreserving (fun u : ℝ ↦ 1 - u)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hsub := Measure.measurePreserving_sub_left volume (1 : ℝ)
  have himg : (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  have hr := hsub.restrict_preimage (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
  rwa [himg] at hr

/-- For any `IsDecreasingRiskDensity m`, setting the value at `0` to `0` produces a valid
`ProbabilityTheory.IsRiskSpectrum` on `[0, 1)` agreeing with `u ↦ m (1 - u)` on `(0, 1)`. -/
theorem isRiskSpectrum_zero_at_zero_comp_one_sub {m : ℝ → ℝ}
    (hm_dens : IsDecreasingRiskDensity m) :
    ProbabilityTheory.IsRiskSpectrum (fun u ↦ if u = 0 then 0 else m (1 - u)) := by
  have ⟨hm_nonneg, hm_anti, _, _, hm_int1⟩ := hm_dens
  rw [ProbabilityTheory.isRiskSpectrum_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    split_ifs with ht0
    · exact le_rfl
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      exact hm_nonneg (1 - t) ⟨sub_pos.mpr ht.2, by linarith⟩
  · intro t₁ ht₁ t₂ ht₂ hle
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have h2_pos : 0 < t₂ := lt_of_le_of_ne ht₂.1 (Ne.symm h2)
      exact hm_nonneg (1 - t₂) ⟨sub_pos.mpr ht₂.2, by linarith⟩
    · subst h2
      have h1_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 (Ne.symm h1)
      linarith
    · have h1_pos : 0 < t₁ := lt_of_le_of_ne ht₁.1 (Ne.symm h1)
      have h2_pos : 0 < t₂ := lt_of_le_of_ne ht₂.1 (Ne.symm h2)
      exact hm_anti ⟨by linarith [ht₂.2], by linarith⟩ ⟨by linarith [ht₁.2], by linarith⟩
        (sub_le_sub_left hle 1)
  · have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        (if u = 0 then (0 : ℝ) else m (1 - u)) = m (1 - u) := by
      intro u hu
      exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hu.1.ne'
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      measurePreserving_one_sub_Ioo.integral_comp (Homeomorph.subLeft 1).measurableEmbedding m,
      hm_int1]

/-- If `m` satisfies `IsDecreasingRiskDensity m` and extends antitonically and nonnegatively to
`1`, then `u ↦ m (1 - u)` satisfies `ProbabilityTheory.IsRiskSpectrum`. -/
theorem isRiskSpectrum_comp_one_sub {m : ℝ → ℝ} (hm_dens : IsDecreasingRiskDensity m)
    (hm1 : 0 ≤ m 1) (hm_anti : AntitoneOn m (Set.Icc (0 : ℝ) 1)) :
    ProbabilityTheory.IsRiskSpectrum (fun u ↦ m (1 - u)) := by
  have ⟨hm_nonneg, _, _, _, hm_int1⟩ := hm_dens
  rw [ProbabilityTheory.isRiskSpectrum_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    by_cases ht0 : t = 0
    · simpa [ht0] using hm1
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      exact hm_nonneg (1 - t) ⟨sub_pos.mpr ht.2, by linarith⟩
  · intro t₁ ht₁ t₂ ht₂ hle
    exact hm_anti ⟨sub_nonneg.mpr ht₂.2.le, by linarith [ht₂.1]⟩
      ⟨sub_nonneg.mpr ht₁.2.le, by linarith [ht₁.1]⟩ (sub_le_sub_left hle 1)
  · rw [measurePreserving_one_sub_Ioo.integral_comp (Homeomorph.subLeft 1).measurableEmbedding m,
      hm_int1]

/-- Replacing `u ↦ m (1 - u)` by `0` at `u = 0` leaves `ProbabilityTheory.spectralRiskMeasure`
unchanged. -/
theorem spectralRiskMeasure_zero_at_zero_comp_one_sub (m : ℝ → ℝ) (μ : Measure ℝ) :
    ProbabilityTheory.spectralRiskMeasure (fun u ↦ if u = 0 then 0 else m (1 - u)) μ =
      ProbabilityTheory.spectralRiskMeasure (fun u ↦ m (1 - u)) μ := by
  rw [ProbabilityTheory.spectralRiskMeasure_apply, ProbabilityTheory.spectralRiskMeasure_apply]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hu.1.ne']

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Pointwise canonical-carrier bridge identifying `condSpectralRiskMeasure`
(Eq. (20)) with `ProbabilityTheory.spectralRiskMeasure` applied to the
conditional loss distribution `(condLaw P mHt Y ω).map Neg.neg` and the reflected spectrum
`u ↦ m (1 - u)`. -/
theorem condSpectralRiskMeasure_eq_spectralRiskMeasure (P : Measure Ω) [IsFiniteMeasure P]
    (mHt : MeasurableSpace Ω) (m : ℝ → ℝ) (Y : Ω → ℝ) (ω : Ω) :
    condSpectralRiskMeasure P mHt m Y ω =
      ProbabilityTheory.spectralRiskMeasure (fun u ↦ m (1 - u))
        ((condLaw P mHt Y ω).map Neg.neg) := by
  have hq_neg := quantile_neg_ae_eq (condLaw P mHt Y ω)
  have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      m (1 - u) * ((condLaw P mHt Y ω).map Neg.neg).quantile u =
        -((condLaw P mHt Y ω).quantile (1 - u) * m (1 - u)) := by
    filter_upwards [hq_neg] with u hu
    rw [hu]
    ring
  rw [condSpectralRiskMeasure_def, ProbabilityTheory.spectralRiskMeasure_apply]
  simp_rw [condQuantile_def]
  rw [integral_congr_ae hae, integral_neg, neg_inj,
    ← measurePreserving_one_sub_Ioo.integral_comp (Homeomorph.subLeft 1).measurableEmbedding
      (fun u ↦ (condLaw P mHt Y ω).quantile u * m u)]

omit [@StandardBorelSpace Ω m0] [Nonempty Ω] in
/-- Almost-everywhere integrability of the reflected spectrum against the negated conditional
quantile on `(0, 1)` under `IsDecreasingRiskDensity m` and `Integrable Y P`. -/
theorem condSpectralRiskMeasure_integrableOn_spectralRiskMeasure_ae
    (P : Measure Ω) [IsProbabilityMeasure P] {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {Y : Ω → ℝ} (hY : Integrable Y P) {m : ℝ → ℝ} (hm_dens : IsDecreasingRiskDensity m) :
    ∀ᵐ ω ∂P,
      IntegrableOn
        (fun u ↦ m (1 - u) * ((condLaw P mHt Y ω).map Neg.neg).quantile u)
        (Set.Ioo (0 : ℝ) 1) := by
  have ⟨hm_nonneg, _, hm_bdd, _, _⟩ := hm_dens
  obtain ⟨mMk, hmMk_meas, hmMk_ae⟩ := aemeasurable_of_isDecreasingRiskDensity hm_dens
  have hm_sub_aem : AEMeasurable (fun u ↦ m (1 - u)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨fun u ↦ mMk (1 - u), hmMk_meas.comp (measurable_const.sub measurable_id),
      measurePreserving_one_sub_Ioo.quasiMeasurePreserving.ae_eq_comp hmMk_ae⟩
  filter_upwards [condLaw_integrable_id_ae P hm hY] with ω hω_int
  have : IsProbabilityMeasure ((condLaw P mHt Y ω).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have hneg_int : Integrable id ((condLaw P mHt Y ω).map Neg.neg) :=
    (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr hω_int.neg
  refine ((integrableOn_abs_quantile _ hneg_int).const_mul (m 0)).mono'
    (hm_sub_aem.aestronglyMeasurable.mul
      (Measure.measurable_quantile _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have h1u_oo : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm_nonneg _ h1u_oo)]
  exact mul_le_mul_of_nonneg_right (hm_bdd _ ⟨h1u_oo.1.le, h1u_oo.2⟩) (abs_nonneg _)

end SpectralRisk

end Papers.arxiv_2101_10947
