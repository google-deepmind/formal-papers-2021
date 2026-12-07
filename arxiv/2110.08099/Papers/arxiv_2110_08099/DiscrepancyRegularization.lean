module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v1, 2021-10-15), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2110_08099.Discrepancy
public import Papers.arxiv_2110_08099.WassersteinDiscrepancyAppendix

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Radial Test Regularizations and Monotone Decomposition

This module formalizes the first part of Section 2 (`main.tex:538-658, 698-700`) of
Benedetto–Caglioti–Rossi (`arXiv:2110.08099v2`):

1. **Atomic discrepancy separation remarks (`discrepancyDist_dirac_ne`,
   `wassersteinEDist_toReal_dirac`, `inv_natCast_le_discrepancyDist_empirical_of_null`)**:
   non-equivalence of $\mathscr{D}$ and $\mathscr{W}$ on general Dirac pairs (`main.tex:542-547`)
   and the lower bound $\mathscr{D}(\mu^N, \rho) \ge 1/N$ when $\rho$ assigns zero mass to the
   atoms of $\mu^N$ (`main.tex:698-700`), together with spatial-marginal contraction
   `wassersteinEDist_spatialMarginal_le`.
2. **Monotone decomposition and regularizations (`phiTilde`, `phiPos`, `phiNeg`, `phiEps`,
   `IsUnitIntervalMollifier`, `canonicalUnitMollifier`, `psiEps`) and Lemma 2.2
   (``, ``, ``, ``–``)**:
   decomposition $\phi = \phi^+ - \phi^-$ into monotone components in $X$, shifted upper envelope
   $\phi_\varepsilon$, and $C^1$ mollified upper envelope $\psi_\varepsilon$.

## Main declarations

* Remarks & marginal contraction: `discrepancyDist_dirac_ne`, `wassersteinEDist_toReal_dirac`,
  `inv_natCast_le_discrepancyDist_empirical_of_null`, `wassersteinEDist_spatialMarginal_le`.
* Regularizations & Lemma 2.2 (``): `phiTilde`, `phiPos`, `phiNeg`, `phiEps`,
  `IsUnitIntervalMollifier`, `canonicalUnitMollifier`, `isUnitIntervalMollifier_canonical`,
  `psiEps`, `lemma_phipm_part1`, `lemma_phipm_part2`, `lemma_phipm_part3`.

## Source correspondence

* Section 2 (`main.tex:542-658, 698-700`, ``, ``,
  ``, ``–``):
  `Papers.arxiv_2110_08099.discrepancyDist_dirac_ne`,
  `Papers.arxiv_2110_08099.inv_natCast_le_discrepancyDist_empirical_of_null`,
  `Papers.arxiv_2110_08099.phiTilde`, `Papers.arxiv_2110_08099.phiPos`,
  `Papers.arxiv_2110_08099.phiNeg`, `Papers.arxiv_2110_08099.phiEps`,
  `Papers.arxiv_2110_08099.psiEps`, `Papers.arxiv_2110_08099.lemma_phipm_part1`,
  `Papers.arxiv_2110_08099.lemma_phipm_part2`, `Papers.arxiv_2110_08099.lemma_phipm_part3`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_08099

/-! ### 1. Atomic Discrepancy Separation Remarks and Spatial-Marginal Contraction -/

section DiscrepancyRemarks

/-- For distinct points `x₁ ≠ x₂` in a metric space, the discrepancy distance between the Dirac
measures `δ_{x₁}` and `δ_{x₂}` equals `1` (`main.tex:544-547`). -/
theorem discrepancyDist_dirac_ne {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {x₁ x₂ : E} (hne : x₁ ≠ x₂) :
    discrepancyDist (Measure.dirac x₁) (Measure.dirac x₂) = 1 := by
  refine le_antisymm (discrepancyDist_le_one _ _) ?_
  let r : ℝ := dist x₁ x₂ / 2
  have hr : 0 < r := half_pos (dist_pos.mpr hne)
  have hle := abs_rankMass_sub_rankMass_le_discrepancyDist
    (Measure.dirac x₁) (Measure.dirac x₂) x₁ hr
  have hm1 : rankMass (Measure.dirac x₁) x₁ r = 1 := by
    rw [rankMass_def, Measure.dirac_apply' x₁ isClosed_closedBall.measurableSet]
    simp [Metric.mem_closedBall, hr.le]
  have hm2 : rankMass (Measure.dirac x₂) x₁ r = 0 := by
    rw [rankMass_def, Measure.dirac_apply' x₂ isClosed_closedBall.measurableSet]
    have hnot : x₂ ∉ Metric.closedBall x₁ r := by
      rw [Metric.mem_closedBall, dist_comm, not_le]
      exact half_lt_self (dist_pos.mpr hne)
    simp [hnot]
  simpa [hm1, hm2] using hle

/-- In contrast to `discrepancyDist_dirac_ne`, the 1-Wasserstein distance between `δ_{x₁}` and
`δ_{x₂}` equals `dist x₁ x₂` (`main.tex:544-547`). -/
theorem wassersteinEDist_toReal_dirac {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] (x₁ x₂ : E) :
    (TauCeti.wassersteinEDist 1 (Measure.dirac x₁) (Measure.dirac x₂)).toReal = dist x₁ x₂ := by
  rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

/-- If a probability measure `ρ` assigns zero mass to the atoms of an `N`-particle empirical
measure `μ^N`, then `1 / N ≤ discrepancyDist μ^N ρ` (`main.tex:698-700`). -/
theorem inv_natCast_le_discrepancyDist_empirical_of_null {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {N : ℕ} [NeZero N] (X : Fin N → E)
    (ρ : Measure E) [IsProbabilityMeasure ρ] (hatom : ∀ i : Fin N, ρ {X i} = 0) :
    (N : ℝ)⁻¹ ≤
      discrepancyDist (TauCeti.Probability.empiricalMeasureOfFintype X : Measure E) ρ := by
  let i₀ : Fin N := ⟨0, NeZero.pos N⟩
  let x₀ : E := X i₀
  let μN : Measure E := TauCeti.Probability.empiricalMeasureOfFintype X
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hρ_tend : Tendsto (fun n : ℕ ↦ rankMass ρ x₀ (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hanti : Antitone (fun n : ℕ ↦ Metric.closedBall x₀ (1 / ((n : ℝ) + 1))) := by
      intro m n hmn
      refine Metric.closedBall_subset_closedBall (one_div_le_one_div_of_le (by positivity) ?_)
      exact_mod_cast Nat.add_le_add_right hmn 1
    have hinter : (⋂ n : ℕ, Metric.closedBall x₀ (1 / ((n : ℝ) + 1))) = {x₀} := by
      ext y; simp only [mem_iInter, Metric.mem_closedBall, mem_singleton_iff]
      rw [← dist_eq_zero]
      refine ⟨fun h ↦ le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) dist_nonneg,
        fun h n ↦ ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
        have hn' : 1 / ((n : ℝ) + 1) < δ := by simpa [Nat.cast_add, Nat.cast_one] using hn
        linarith [h n]
      · rw [h]; positivity
    have hmeas_lim := tendsto_measure_iInter_atTop
      (fun _ ↦ isClosed_closedBall.nullMeasurableSet) hanti ⟨0, measure_ne_top ρ _⟩
    rw [hinter] at hmeas_lim
    have hlim := (ENNReal.tendsto_toReal (measure_ne_top ρ {x₀})).comp hmeas_lim
    simpa [Function.comp_def, rankMass_def, hatom i₀, x₀] using hlim
  have hstep : ∀ n : ℕ, (N : ℝ)⁻¹ - rankMass ρ x₀ (1 / ((n : ℝ) + 1)) ≤ discrepancyDist μN ρ := by
    intro n
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hμ_ge : (N : ℝ)⁻¹ ≤ rankMass μN x₀ (1 / ((n : ℝ) + 1)) := by
      rw [rankMass_empiricalMeasureOfFintype, inv_eq_one_div, div_le_div_iff_of_pos_right hN_pos]
      have hmem :
          i₀ ∈ Finset.univ.filter (fun k : Fin N ↦ dist (X k) x₀ ≤ 1 / ((n : ℝ) + 1)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀, dist_self]
        exact hr.le
      exact_mod_cast Finset.one_le_card.mpr ⟨i₀, hmem⟩
    calc (N : ℝ)⁻¹ - rankMass ρ x₀ (1 / ((n : ℝ) + 1))
        ≤ rankMass μN x₀ (1 / ((n : ℝ) + 1)) - rankMass ρ x₀ (1 / ((n : ℝ) + 1)) := by linarith
      _ ≤ |rankMass μN x₀ (1 / ((n : ℝ) + 1)) - rankMass ρ x₀ (1 / ((n : ℝ) + 1))| :=
          le_abs_self _
      _ ≤ discrepancyDist μN ρ := abs_rankMass_sub_rankMass_le_discrepancyDist μN ρ x₀ hr
  have htend_sub : Tendsto (fun n : ℕ ↦ (N : ℝ)⁻¹ - rankMass ρ x₀ (1 / ((n : ℝ) + 1)))
      atTop (𝓝 ((N : ℝ)⁻¹ - 0)) := tendsto_const_nhds.sub hρ_tend
  rw [sub_zero] at htend_sub
  exact le_of_tendsto' htend_sub hstep

/-- Contraction of `TauCeti.wassersteinEDist` under `spatialMarginal` (`main.tex:1032, 1219`):
`W_p(S f₁, S f₂) ≤ W_p(f₁, f₂)` for probability measures on `E × F`. -/
theorem wassersteinEDist_spatialMarginal_le {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace F] (p : ℝ≥0∞) (μ ν : Measure (E × F))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist p (spatialMarginal μ) (spatialMarginal ν) ≤
      TauCeti.wassersteinEDist p μ ν := by
  simpa [spatialMarginal_def] using
    TauCeti.wassersteinEDist_map_le_mul (p := p) measurable_edist measurable_fst
      LipschitzWith.prod_fst μ ν

end DiscrepancyRemarks

/-! ### 2. Monotone Decomposition and Regularizations (Lemma 2.2) -/

section RadialRegularizations

/-- Cumulative total variation $\tilde{\phi}(r) := \int_{(0, r]} |\phi'(s)|\,ds$ (`main.tex:570`).
Equals `0` for `r ≤ 0`. -/
def phiTilde (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Ioc (0 : ℝ) r, |deriv φ s|

theorem phiTilde_def (φ : ℝ → ℝ) (r : ℝ) :
    phiTilde φ r = ∫ s in Ioc (0 : ℝ) r, |deriv φ s| := rfl

/-- Nondecreasing positive part $\phi^+(r)$ of $\phi \in X$ (`main.tex:573-578`). -/
def phiPos (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then (phiTilde φ r + φ r) / 2 else φ 0 / 2

theorem phiPos_def (φ : ℝ → ℝ) (r : ℝ) :
    phiPos φ r = if 0 ≤ r then (phiTilde φ r + φ r) / 2 else φ 0 / 2 := rfl

/-- Nondecreasing negative part $\phi^-(r)$ of $\phi \in X$ (`main.tex:573-578`). -/
def phiNeg (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 ≤ r then (phiTilde φ r - φ r) / 2 else -φ 0 / 2

theorem phiNeg_def (φ : ℝ → ℝ) (r : ℝ) :
    phiNeg φ r = if 0 ≤ r then (phiTilde φ r - φ r) / 2 else -φ 0 / 2 := rfl

/-- Shifted upper envelope
$\phi_\varepsilon(r) := \phi^+(r + \varepsilon) - \phi^-(r - \varepsilon)$
(`main.tex:584`, ``). -/
def phiEps (φ : ℝ → ℝ) (ε r : ℝ) : ℝ :=
  phiPos φ (r + ε) - phiNeg φ (r - ε)

theorem phiEps_def (φ : ℝ → ℝ) (ε r : ℝ) :
    phiEps φ ε r = phiPos φ (r + ε) - phiNeg φ (r - ε) := rfl

/-- Nonnegative continuous mollifier supported on `[0, 1]` with unit integral (`main.tex:586`). -/
def IsUnitIntervalMollifier (η : ℝ → ℝ) : Prop :=
  Continuous η ∧ (∀ s, 0 ≤ η s) ∧ (∀ s, s ≤ 0 ∨ 1 ≤ s → η s = 0) ∧
    (∫ s in (0 : ℝ)..1, η s) = 1

theorem isUnitIntervalMollifier_iff (η : ℝ → ℝ) :
    IsUnitIntervalMollifier η ↔
      Continuous η ∧ (∀ s, 0 ≤ η s) ∧ (∀ s, s ≤ 0 ∨ 1 ≤ s → η s = 0) ∧
        (∫ s in (0 : ℝ)..1, η s) = 1 := Iff.rfl

/-- Canonical $C^1$ polynomial mollifier $\eta(s) = 30 \max(0, s(1 - s))^2$ supported in `(0, 1)`
with unit integral and supremum norm `15 / 8`. -/
def canonicalUnitMollifier (s : ℝ) : ℝ :=
  30 * max 0 (s * (1 - s)) ^ 2

theorem canonicalUnitMollifier_def (s : ℝ) :
    canonicalUnitMollifier s = 30 * max 0 (s * (1 - s)) ^ 2 := rfl

/-- `canonicalUnitMollifier` satisfies `IsUnitIntervalMollifier` and `≤ 15 / 8` everywhere. -/
theorem isUnitIntervalMollifier_canonical :
    IsUnitIntervalMollifier canonicalUnitMollifier ∧
      ∀ s : ℝ, canonicalUnitMollifier s ≤ 15 / 8 := by
  refine ⟨⟨by unfold canonicalUnitMollifier; fun_prop, fun s ↦ by
      rw [canonicalUnitMollifier_def]; positivity, fun s hs ↦ ?_, ?_⟩, fun s ↦ ?_⟩
  · rw [canonicalUnitMollifier_def]
    have hle : s * (1 - s) ≤ 0 := by
      rcases hs with hs0 | hs1
      · exact mul_nonpos_of_nonpos_of_nonneg hs0 (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    simp [max_eq_left hle]
  · have hcongr : ∫ s in (0 : ℝ)..1, canonicalUnitMollifier s =
        ∫ s in (0 : ℝ)..1, (30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hnn : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
      rw [canonicalUnitMollifier_def, max_eq_right hnn]
      ring
    rw [hcongr, intervalIntegral.integral_add
        ((show Continuous fun s : ℝ ↦ 30 * s ^ 2 - 60 * s ^ 3 by fun_prop).intervalIntegrable 0 1)
        ((continuous_pow 4).const_mul 30 |>.intervalIntegrable 0 1),
      intervalIntegral.integral_sub ((continuous_pow 2).const_mul 30 |>.intervalIntegrable 0 1)
        ((continuous_pow 3).const_mul 60 |>.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
    norm_num
  · rw [canonicalUnitMollifier_def]
    by_cases hpos : 0 ≤ s * (1 - s)
    · rw [max_eq_right hpos]
      have hquarter : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      nlinarith
    · rw [max_eq_left (not_le.mp hpos).le]; norm_num

/-- Mollified $C^1$ upper envelope
$\psi_\varepsilon(r) := \int_0^\varepsilon \eta_\varepsilon(s) \phi^+(r + s)\,ds -
\int_0^\varepsilon \eta_\varepsilon(s) \phi^-(r - s)\,ds$ (`main.tex:590`, ``). -/
def psiEps (η φ : ℝ → ℝ) (ε r : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..ε, (ε⁻¹ * η (s / ε)) * phiPos φ (r + s)) -
    ∫ s in (0 : ℝ)..ε, (ε⁻¹ * η (s / ε)) * phiNeg φ (r - s)

theorem psiEps_def (η φ : ℝ → ℝ) (ε r : ℝ) :
    psiEps η φ ε r =
      (∫ s in (0 : ℝ)..ε, (ε⁻¹ * η (s / ε)) * phiPos φ (r + s)) -
        ∫ s in (0 : ℝ)..ε, (ε⁻¹ * η (s / ε)) * phiNeg φ (r - s) := rfl

private def posVarDensity (φ : ℝ → ℝ) : ℝ → ℝ :=
  (Ioi (0 : ℝ)).indicator fun s ↦ (|deriv φ s| + deriv φ s) / 2

private def negVarDensity (φ : ℝ → ℝ) : ℝ → ℝ :=
  (Ioi (0 : ℝ)).indicator fun s ↦ (|deriv φ s| - deriv φ s) / 2

private lemma posVarDensity_nonneg (φ : ℝ → ℝ) (s : ℝ) : 0 ≤ posVarDensity φ s := by
  unfold posVarDensity
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem hs]; linarith [neg_le_abs (deriv φ s)]
  · simp [hs]

private lemma negVarDensity_nonneg (φ : ℝ → ℝ) (s : ℝ) : 0 ≤ negVarDensity φ s := by
  unfold negVarDensity
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem hs]; linarith [le_abs_self (deriv φ s)]
  · simp [hs]

private lemma posVarDensity_add_negVarDensity (φ : ℝ → ℝ) (s : ℝ) :
    posVarDensity φ s + negVarDensity φ s =
      (Ioi (0 : ℝ)).indicator (fun r ↦ |deriv φ r|) s := by
  unfold posVarDensity negVarDensity
  by_cases hs : s ∈ Ioi (0 : ℝ) <;> simp [hs]; ring

private lemma integrable_posVarDensity {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) :
    Integrable (posVarDensity φ) volume := by
  have hint : IntegrableOn (fun s ↦ (|deriv φ s| + deriv φ s) / 2) (Ioi 0) volume := by
    have hnorm : Integrable (fun s ↦ |deriv φ s|) (volume.restrict (Ioi 0)) := by
      simpa only [Real.norm_eq_abs] using hφ.2.2.1.norm
    exact (Integrable.add hnorm hφ.2.2.1).div_const 2
  exact hint.integrable_indicator measurableSet_Ioi

private lemma integrable_negVarDensity {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) :
    Integrable (negVarDensity φ) volume := by
  have hint : IntegrableOn (fun s ↦ (|deriv φ s| - deriv φ s) / 2) (Ioi 0) volume := by
    have hnorm : Integrable (fun s ↦ |deriv φ s|) (volume.restrict (Ioi 0)) := by
      simpa only [Real.norm_eq_abs] using hφ.2.2.1.norm
    exact (Integrable.sub hnorm hφ.2.2.1).div_const 2
  exact hint.integrable_indicator measurableSet_Ioi

private lemma integral_posVar_add_negVar {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) :
    (∫ s, posVarDensity φ s) + ∫ s, negVarDensity φ s = radialTV φ := by
  rw [← integral_add (integrable_posVarDensity hφ) (integrable_negVarDensity hφ)]
  simp_rw [posVarDensity_add_negVarDensity, integral_indicator measurableSet_Ioi, radialTV_def]

private lemma phiPos_eq_primitive {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) (r : ℝ) :
    phiPos φ r = φ 0 / 2 + ∫ s in (0 : ℝ)..r, posVarDensity φ s := by
  rw [phiPos_def]
  split_ifs with hr
  · rw [intervalIntegral.integral_of_le hr]
    have hcongr : ∫ s in Ioc 0 r, posVarDensity φ s =
        ∫ s in Ioc 0 r, (|deriv φ s| + deriv φ s) / 2 :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        unfold posVarDensity; exact indicator_of_mem hs.1 _
    have hnorm_int : Integrable (fun s ↦ |deriv φ s|) (volume.restrict (Ioc 0 r)) := by
      simpa only [Real.norm_eq_abs] using (hφ.2.2.1.mono_set Ioc_subset_Ioi_self).norm
    have hd_int : IntegrableOn (deriv φ) (Ioc 0 r) volume := hφ.2.2.1.mono_set Ioc_subset_Ioi_self
    rw [hcongr, integral_div, integral_add hnorm_int hd_int, ← phiTilde_def,
      ← intervalIntegral.integral_of_le hr, ← hφ.2.2.2 r hr]
    ring
  · have hr_lt : r < 0 := not_le.mp hr
    rw [intervalIntegral.integral_of_ge hr_lt.le]
    have hzero : ∫ s in Ioc r 0, posVarDensity φ s = 0 := by
      refine (setIntegral_congr_fun measurableSet_Ioc
        (g := fun _ : ℝ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans (integral_zero ℝ ℝ)
      unfold posVarDensity; exact indicator_of_notMem (not_lt.mpr hs.2) _
    rw [hzero, neg_zero, add_zero]

private lemma phiNeg_eq_primitive {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) (r : ℝ) :
    phiNeg φ r = -φ 0 / 2 + ∫ s in (0 : ℝ)..r, negVarDensity φ s := by
  rw [phiNeg_def]
  split_ifs with hr
  · rw [intervalIntegral.integral_of_le hr]
    have hcongr : ∫ s in Ioc 0 r, negVarDensity φ s =
        ∫ s in Ioc 0 r, (|deriv φ s| - deriv φ s) / 2 :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        unfold negVarDensity; exact indicator_of_mem hs.1 _
    have hnorm_int : Integrable (fun s ↦ |deriv φ s|) (volume.restrict (Ioc 0 r)) := by
      simpa only [Real.norm_eq_abs] using (hφ.2.2.1.mono_set Ioc_subset_Ioi_self).norm
    have hd_int : IntegrableOn (deriv φ) (Ioc 0 r) volume := hφ.2.2.1.mono_set Ioc_subset_Ioi_self
    rw [hcongr, integral_div, integral_sub hnorm_int hd_int, ← phiTilde_def,
      ← intervalIntegral.integral_of_le hr, ← hφ.2.2.2 r hr]
    ring
  · have hr_lt : r < 0 := not_le.mp hr
    rw [intervalIntegral.integral_of_ge hr_lt.le]
    have hzero : ∫ s in Ioc r 0, negVarDensity φ s = 0 := by
      refine (setIntegral_congr_fun measurableSet_Ioc
        (g := fun _ : ℝ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans (integral_zero ℝ ℝ)
      unfold negVarDensity; exact indicator_of_notMem (not_lt.mpr hs.2) _
    rw [hzero, neg_zero, add_zero]

private lemma primitive_properties {c : ℝ} {v : ℝ → ℝ} (hv_int : Integrable v volume)
    (hv_nn : ∀ s, 0 ≤ v s) :
    let F : ℝ → ℝ := fun r ↦ c + ∫ s in (0 : ℝ)..r, v s
    Continuous F ∧ Monotone F ∧ (∀ᵐ r ∂volume, HasDerivAt F (v r) r) ∧
      IsRadialTestFun F ∧ (∫ r in Ioi (0 : ℝ), deriv F r) ≤ ∫ s, v s ∧
      radialTV F ≤ ∫ s, v s := by
  intro F
  have hcont : Continuous F :=
    continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b ↦ hv_int.intervalIntegrable) 0)
  have hmono : Monotone F := by
    intro a b hab
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hv_int.intervalIntegrable (a := 0) (b := a)) (hv_int.intervalIntegrable (a := a) (b := b))
    have hnn : 0 ≤ ∫ s in a..b, v s := by
      rw [intervalIntegral.integral_of_le hab]
      exact integral_nonneg fun s ↦ hv_nn s
    dsimp only [F]; linarith
  have hae : ∀ᵐ r ∂volume, HasDerivAt F (v r) r := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hv_int.locallyIntegrable] with r hr
    simpa only [zero_add] using (hr 0).const_add c
  have hderiv_ae : deriv F =ᵐ[volume] v := hae.mono fun _ hr ↦ hr.deriv
  have hderiv_rest : deriv F =ᵐ[volume.restrict (Ioi 0)] v := ae_restrict_of_ae hderiv_ae
  have hrad : IsRadialTestFun F := by
    refine ⟨hcont.continuousOn, (ae_restrict_of_ae hae).mono fun _ hr ↦ hr.differentiableAt,
      hv_int.integrableOn.congr_fun_ae hderiv_rest.symm, fun s _ ↦ ?_⟩
    have h0 : F 0 = c := by simp [F]
    have hcongr : ∫ r in (0 : ℝ)..s, deriv F r = ∫ r in (0 : ℝ)..s, v r :=
      intervalIntegral.integral_congr_ae (hderiv_ae.mono fun _ hr _ ↦ hr)
    rw [hcongr, h0]; dsimp only [F]; ring
  have hint_le : (∫ r in Ioi (0 : ℝ), deriv F r) ≤ ∫ s, v s := by
    rw [integral_congr_ae hderiv_rest]
    exact setIntegral_le_integral hv_int (.of_forall hv_nn)
  have htv_le : radialTV F ≤ ∫ s, v s := by
    have habs : (fun r ↦ |deriv F r|) =ᵐ[volume.restrict (Ioi 0)] v :=
      hderiv_rest.mono fun s hs ↦ by dsimp only; rw [hs, abs_of_nonneg (hv_nn s)]
    rw [radialTV_def, integral_congr_ae habs]
    exact setIntegral_le_integral hv_int (.of_forall hv_nn)
  exact ⟨hcont, hmono, hae, hrad, hint_le, htv_le⟩

/-- **Lemma 2.2(i) (``, ``)**: for any $\phi \in X$, $\phi^+$ and
$\phi^-$ are globally continuous and nondecreasing on $\mathbb{R}$, belong to $X$, satisfy
$\int_0^\infty (\phi^\pm)'(r)\,dr \le \|\phi\|_X$ (with `radialTV (phiPos φ) + radialTV (phiNeg φ)
≤ radialTV φ`), and recover $\phi(r) = \phi^+(r) - \phi^-(r)$ for all $r \ge 0$. -/
theorem lemma_phipm_part1 {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) :
    Continuous (phiPos φ) ∧ Continuous (phiNeg φ) ∧
    Monotone (phiPos φ) ∧ Monotone (phiNeg φ) ∧
    IsRadialTestFun (phiPos φ) ∧ IsRadialTestFun (phiNeg φ) ∧
    (∫ r in Ioi (0 : ℝ), deriv (phiPos φ) r) ≤ radialTV φ ∧
    (∫ r in Ioi (0 : ℝ), deriv (phiNeg φ) r) ≤ radialTV φ ∧
    radialTV (phiPos φ) + radialTV (phiNeg φ) ≤ radialTV φ ∧
    ∀ r : ℝ, 0 ≤ r → φ r = phiPos φ r - phiNeg φ r := by
  have hp := primitive_properties (c := φ 0 / 2) (integrable_posVarDensity hφ)
    (posVarDensity_nonneg φ)
  have hn := primitive_properties (c := -φ 0 / 2) (integrable_negVarDensity hφ)
    (negVarDensity_nonneg φ)
  have hp_eq : phiPos φ = fun r ↦ φ 0 / 2 + ∫ s in (0 : ℝ)..r, posVarDensity φ s :=
    funext (phiPos_eq_primitive hφ)
  have hn_eq : phiNeg φ = fun r ↦ -φ 0 / 2 + ∫ s in (0 : ℝ)..r, negVarDensity φ s :=
    funext (phiNeg_eq_primitive hφ)
  rw [← hp_eq] at hp
  rw [← hn_eq] at hn
  have hsum := integral_posVar_add_negVar hφ
  have hvp_nn : 0 ≤ ∫ s, posVarDensity φ s := integral_nonneg (posVarDensity_nonneg φ)
  have hvn_nn : 0 ≤ ∫ s, negVarDensity φ s := integral_nonneg (negVarDensity_nonneg φ)
  refine ⟨hp.1, hn.1, hp.2.1, hn.2.1, hp.2.2.2.1, hn.2.2.2.1,
    hp.2.2.2.2.1.trans (by linarith), hn.2.2.2.2.1.trans (by linarith),
    (add_le_add hp.2.2.2.2.2 hn.2.2.2.2.2).trans_eq hsum, fun r hr ↦ ?_⟩
  simp only [phiPos_def, phiNeg_def, hr, ↓reduceIte]; ring

private def shearAddEquiv (sgn : ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toEquiv :=
    { toFun := fun p ↦ (p.1 + sgn * p.2, p.2)
      invFun := fun q ↦ (q.1 - sgn * q.2, q.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp }
  measurable_toFun :=
    (measurable_fst.add (measurable_const.mul measurable_snd)).prodMk measurable_snd
  measurable_invFun :=
    (measurable_fst.sub (measurable_const.mul measurable_snd)).prodMk measurable_snd

private lemma measurePreserving_shearAddEquiv (sgn : ℝ) :
    MeasurePreserving (shearAddEquiv sgn) (volume.prod volume) (volume.prod volume) := by
  have hmeas := (shearAddEquiv sgn).measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs), Measure.prod_apply_symm hs]
  exact lintegral_congr fun ξ ↦
    measure_preimage_add_right volume (sgn * ξ) ((fun r : ℝ ↦ (r, ξ)) ⁻¹' s)

private lemma integrable_add_right_real {f : ℝ → ℝ} (hf : Integrable f volume) (c : ℝ) :
    Integrable (fun u ↦ f (u + c)) volume :=
  ((measurePreserving_add_right volume c).integrable_comp_emb
    (MeasurableEquiv.addRight c).measurableEmbedding).mpr hf

private lemma integral_add_right_real (f : ℝ → ℝ) (c : ℝ) :
    (∫ u, f (u + c)) = ∫ u, f u :=
  (measurePreserving_add_right volume c).integral_comp
    (MeasurableEquiv.addRight c).measurableEmbedding f

private lemma measurePreserving_neg_real :
    MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume := by
  refine ⟨(MeasurableEquiv.neg ℝ).measurable, ?_⟩
  have heq : ⇑(MeasurableEquiv.neg ℝ) = fun x : ℝ ↦ (-1 : ℝ) * x := by ext x; simp
  rw [heq, Real.map_volume_mul_left (by norm_num)]
  simp

private lemma integrable_neg_real {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (fun u ↦ f (-u)) volume :=
  (measurePreserving_neg_real.integrable_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hf

private lemma integral_neg_real (f : ℝ → ℝ) :
    (∫ u, f (-u)) = ∫ u, f u :=
  measurePreserving_neg_real.integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding f

private lemma integral_Ioi_interval_shift_le {v : ℝ → ℝ} (hv_int : Integrable v volume)
    (hv_nn : ∀ s, 0 ≤ v s) (sgn : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (∫ r in Ioi (0 : ℝ), ∫ ξ in Ioc (0 : ℝ) ε, v (r + sgn * ξ)) ≤ ε * ∫ u, v u := by
  let g : ℝ → ℝ := (Ioc (0 : ℝ) ε).indicator fun _ ↦ 1
  have hg_int : Integrable g volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hg_int_val : ∫ ξ, g ξ = ε := by
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real_def,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hε, smul_eq_mul, mul_one]
  let H : ℝ × ℝ → ℝ := fun q ↦ v q.1 * g q.2
  have hH_int : Integrable H (volume.prod volume) := hv_int.mul_prod hg_int
  have hcomp_int : Integrable (H ∘ shearAddEquiv sgn) (volume.prod volume) :=
    ((measurePreserving_shearAddEquiv sgn).integrable_comp_emb
      (shearAddEquiv sgn).measurableEmbedding).mpr hH_int
  have hcomp_val : ∫ p, (H ∘ shearAddEquiv sgn) p ∂(volume.prod volume) = ε * ∫ u, v u := by
    change ∫ p, H (shearAddEquiv sgn p) ∂(volume.prod volume) = ε * ∫ u, v u
    rw [(measurePreserving_shearAddEquiv sgn).integral_comp
        (shearAddEquiv sgn).measurableEmbedding H,
      integral_prod_mul v g, hg_int_val, mul_comm]
  have hfub := integral_prod (H ∘ shearAddEquiv sgn) hcomp_int
  have hinner_eq (r : ℝ) :
      (∫ ξ, (H ∘ shearAddEquiv sgn) (r, ξ)) = ∫ ξ in Ioc (0 : ℝ) ε, v (r + sgn * ξ) := by
    have heq : (fun ξ ↦ (H ∘ shearAddEquiv sgn) (r, ξ)) =
        (Ioc (0 : ℝ) ε).indicator (fun ξ ↦ v (r + sgn * ξ)) := by
      ext ξ; simp only [Function.comp_apply, H, shearAddEquiv, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, g]
      by_cases hξ : ξ ∈ Ioc (0 : ℝ) ε <;> simp [hξ]
    rw [heq, integral_indicator measurableSet_Ioc]
  have houter_int : Integrable (fun r ↦ ∫ ξ in Ioc (0 : ℝ) ε, v (r + sgn * ξ)) volume := by
    simpa only [← hinner_eq] using hcomp_int.integral_prod_left
  have houter_nn : ∀ r : ℝ, 0 ≤ ∫ ξ in Ioc (0 : ℝ) ε, v (r + sgn * ξ) := fun r ↦
    integral_nonneg fun ξ ↦ hv_nn _
  calc (∫ r in Ioi (0 : ℝ), ∫ ξ in Ioc (0 : ℝ) ε, v (r + sgn * ξ))
      ≤ ∫ r, ∫ ξ in Ioc (0 : ℝ) ε, v (r + sgn * ξ) :=
        setIntegral_le_integral houter_int (.of_forall houter_nn)
    _ = ∫ r, ∫ ξ, (H ∘ shearAddEquiv sgn) (r, ξ) := by simp_rw [hinner_eq]
    _ = ε * ∫ u, v u := hfub.symm.trans hcomp_val

/-- **Lemma 2.2(ii) (``, ``, ``)**: for $\phi \in X$
and $\varepsilon > 0$, $\phi_\varepsilon \in X$ with `radialTV (phiEps φ ε) ≤ radialTV φ`,
$\phi(r) \le \phi_\varepsilon(r)$ for all $r \ge 0$, and $\phi_\varepsilon - \phi$ is integrable on
`(0, ∞)` with $\int_0^\infty (\phi_\varepsilon(r) - \phi(r))\,dr \le 2 \varepsilon \|\phi\|_X$. -/
theorem lemma_phipm_part2 {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) {ε : ℝ} (hε : 0 < ε) :
    IsRadialTestFun (phiEps φ ε) ∧
    radialTV (phiEps φ ε) ≤ radialTV φ ∧
    (∀ r : ℝ, 0 ≤ r → φ r ≤ phiEps φ ε r) ∧
    IntegrableOn (fun r ↦ phiEps φ ε r - φ r) (Ioi 0) volume ∧
    (∫ r in Ioi (0 : ℝ), (phiEps φ ε r - φ r)) ≤ 2 * ε * radialTV φ := by
  have hp1 := lemma_phipm_part1 hφ
  have hvp_shift : Integrable (fun u ↦ posVarDensity φ (u + ε)) volume :=
    integrable_add_right_real (integrable_posVarDensity hφ) ε
  have hvn_shift : Integrable (fun u ↦ negVarDensity φ (u - ε)) volume := by
    simpa only [sub_eq_add_neg] using
      integrable_add_right_real (integrable_negVarDensity hφ) (-ε)
  have hpos_shift_eq (r : ℝ) : phiPos φ (r + ε) =
      phiPos φ ε + ∫ u in (0 : ℝ)..r, posVarDensity φ (u + ε) := by
    rw [phiPos_eq_primitive hφ (r + ε), phiPos_eq_primitive hφ ε,
      intervalIntegral.integral_comp_add_right (posVarDensity φ) ε, zero_add]
    have h := intervalIntegral.integral_add_adjacent_intervals
      ((integrable_posVarDensity hφ).intervalIntegrable (a := 0) (b := ε))
      ((integrable_posVarDensity hφ).intervalIntegrable (a := ε) (b := r + ε))
    linarith
  have hneg_shift_eq (r : ℝ) : phiNeg φ (r - ε) =
      phiNeg φ (-ε) + ∫ u in (0 : ℝ)..r, negVarDensity φ (u - ε) := by
    have hcomp := intervalIntegral.integral_comp_sub_right (negVarDensity φ) ε (a := 0) (b := r)
    rw [zero_sub] at hcomp
    rw [phiNeg_eq_primitive hφ (r - ε), phiNeg_eq_primitive hφ (-ε), hcomp]
    have h := intervalIntegral.integral_add_adjacent_intervals
      ((integrable_negVarDensity hφ).intervalIntegrable (a := 0) (b := -ε))
      ((integrable_negVarDensity hφ).intervalIntegrable (a := -ε) (b := r - ε))
    linarith
  have hp_sh := primitive_properties (c := phiPos φ ε) hvp_shift (fun u ↦ posVarDensity_nonneg φ _)
  have hn_sh := primitive_properties (c := phiNeg φ (-ε)) hvn_shift
    (fun u ↦ negVarDensity_nonneg φ _)
  rw [← funext hpos_shift_eq] at hp_sh
  rw [← funext hneg_shift_eq] at hn_sh
  have hrad_eps : IsRadialTestFun (phiEps φ ε) := hp_sh.2.2.2.1.sub hn_sh.2.2.2.1
  have htv_eps : radialTV (phiEps φ ε) ≤ radialTV φ := by
    calc radialTV (phiEps φ ε)
        ≤ radialTV (fun r ↦ phiPos φ (r + ε)) + radialTV (fun r ↦ phiNeg φ (r - ε)) :=
          radialTV_sub_le hp_sh.2.2.2.1 hn_sh.2.2.2.1
      _ ≤ (∫ u, posVarDensity φ (u + ε)) + ∫ u, negVarDensity φ (u - ε) :=
          add_le_add hp_sh.2.2.2.2.2 hn_sh.2.2.2.2.2
      _ = (∫ s, posVarDensity φ s) + ∫ s, negVarDensity φ s := by
          simp_rw [sub_eq_add_neg]
          rw [integral_add_right_real, integral_add_right_real]
      _ = radialTV φ := integral_posVar_add_negVar hφ
  have hle_pt : ∀ r : ℝ, 0 ≤ r → φ r ≤ phiEps φ ε r := fun r hr ↦ by
    rw [hp1.2.2.2.2.2.2.2.2.2 r hr, phiEps_def]
    exact sub_le_sub (hp1.2.2.1 (by linarith)) (hp1.2.2.2.1 (by linarith))
  have hdiff_eq : ∀ r : ℝ, 0 ≤ r → phiEps φ ε r - φ r =
      (∫ ξ in Ioc (0 : ℝ) ε, posVarDensity φ (r + 1 * ξ)) +
        ∫ ξ in Ioc (0 : ℝ) ε, negVarDensity φ (r + (-1) * ξ) := by
    intro r hr
    rw [hp1.2.2.2.2.2.2.2.2.2 r hr, phiEps_def,
      show (phiPos φ (r + ε) - phiNeg φ (r - ε)) - (phiPos φ r - phiNeg φ r) =
        (phiPos φ (r + ε) - phiPos φ r) + (phiNeg φ r - phiNeg φ (r - ε)) by ring]
    have h1 : phiPos φ (r + ε) - phiPos φ r =
        ∫ ξ in Ioc (0 : ℝ) ε, posVarDensity φ (r + 1 * ξ) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((integrable_posVarDensity hφ).intervalIntegrable (a := 0) (b := r))
        ((integrable_posVarDensity hφ).intervalIntegrable (a := r) (b := r + ε))
      have hsub : phiPos φ (r + ε) - phiPos φ r = ∫ s in r..(r + ε), posVarDensity φ s := by
        rw [phiPos_eq_primitive hφ (r + ε), phiPos_eq_primitive hφ r]; linarith
      have hsh := intervalIntegral.integral_comp_add_left (posVarDensity φ) r (a := 0) (b := ε)
      simp only [add_zero, one_mul] at hsh ⊢
      rw [hsub, ← hsh, intervalIntegral.integral_of_le hε.le]
    have h2 : phiNeg φ r - phiNeg φ (r - ε) =
        ∫ ξ in Ioc (0 : ℝ) ε, negVarDensity φ (r + (-1) * ξ) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((integrable_negVarDensity hφ).intervalIntegrable (a := 0) (b := r - ε))
        ((integrable_negVarDensity hφ).intervalIntegrable (a := r - ε) (b := r))
      have hsub : phiNeg φ r - phiNeg φ (r - ε) = ∫ s in (r - ε)..r, negVarDensity φ s := by
        rw [phiNeg_eq_primitive hφ r, phiNeg_eq_primitive hφ (r - ε)]; linarith
      have hsh := intervalIntegral.integral_comp_sub_left (negVarDensity φ) r (a := 0) (b := ε)
      rw [sub_zero] at hsh
      have heq_fn :
          (fun ξ ↦ negVarDensity φ (r + (-1) * ξ)) = fun ξ ↦ negVarDensity φ (r - ξ) := by
        ext ξ; ring_nf
      rw [heq_fn, hsub, ← hsh, intervalIntegral.integral_of_le hε.le]
    rw [h1, h2]
  let g_pos : ℝ → ℝ := fun r ↦ ∫ ξ in Ioc (0 : ℝ) ε, posVarDensity φ (r + 1 * ξ)
  let g_neg : ℝ → ℝ := fun r ↦ ∫ ξ in Ioc (0 : ℝ) ε, negVarDensity φ (r + (-1) * ξ)
  have hint_g_pos : IntegrableOn g_pos (Ioi 0) volume := by
    let H : ℝ × ℝ → ℝ := fun q ↦ posVarDensity φ q.1 * (Ioc (0 : ℝ) ε).indicator (fun _ ↦ 1) q.2
    have hcomp : Integrable (H ∘ shearAddEquiv 1) (volume.prod volume) :=
      ((measurePreserving_shearAddEquiv 1).integrable_comp_emb
        (shearAddEquiv 1).measurableEmbedding).mpr
        ((integrable_posVarDensity hφ).mul_prod
          ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
            measurableSet_Ioc))
    have hleft := hcomp.integral_prod_left
    have heq : (fun r ↦ ∫ ξ, (H ∘ shearAddEquiv 1) (r, ξ)) = g_pos := by
      ext r; dsimp only [g_pos, H, Function.comp_apply, shearAddEquiv, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk]
      rw [← integral_indicator measurableSet_Ioc]; congr 1; ext ξ
      by_cases hξ : ξ ∈ Ioc (0 : ℝ) ε <;> simp [hξ]
    rw [heq] at hleft; exact hleft.integrableOn
  have hint_g_neg : IntegrableOn g_neg (Ioi 0) volume := by
    let H : ℝ × ℝ → ℝ := fun q ↦ negVarDensity φ q.1 * (Ioc (0 : ℝ) ε).indicator (fun _ ↦ 1) q.2
    have hcomp : Integrable (H ∘ shearAddEquiv (-1)) (volume.prod volume) :=
      ((measurePreserving_shearAddEquiv (-1)).integrable_comp_emb
        (shearAddEquiv (-1)).measurableEmbedding).mpr
        ((integrable_negVarDensity hφ).mul_prod
          ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
            measurableSet_Ioc))
    have hleft := hcomp.integral_prod_left
    have heq : (fun r ↦ ∫ ξ, (H ∘ shearAddEquiv (-1)) (r, ξ)) = g_neg := by
      ext r; dsimp only [g_neg, H, Function.comp_apply, shearAddEquiv, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk]
      rw [← integral_indicator measurableSet_Ioc]; congr 1; ext ξ
      by_cases hξ : ξ ∈ Ioc (0 : ℝ) ε <;> simp [hξ]
    rw [heq] at hleft; exact hleft.integrableOn
  have hae_sum :
      (fun r ↦ phiEps φ ε r - φ r) =ᵐ[volume.restrict (Ioi 0)] fun r ↦ g_pos r + g_neg r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hdiff_eq r hr.le
  have hint_diff : IntegrableOn (fun r ↦ phiEps φ ε r - φ r) (Ioi 0) volume :=
    (hint_g_pos.add hint_g_neg).congr_fun_ae hae_sum.symm
  refine ⟨hrad_eps, htv_eps, hle_pt, hint_diff, ?_⟩
  rw [integral_congr_ae hae_sum, integral_add hint_g_pos hint_g_neg]
  have hb1 := integral_Ioi_interval_shift_le (integrable_posVarDensity hφ)
    (posVarDensity_nonneg φ) 1 hε.le
  have hb2 := integral_Ioi_interval_shift_le (integrable_negVarDensity hφ)
    (negVarDensity_nonneg φ) (-1) hε.le
  have hsum := integral_posVar_add_negVar hφ
  have htv_nn := radialTV_nonneg φ
  nlinarith

private def psiEpsDeriv (η φ : ℝ → ℝ) (ε w : ℝ) : ℝ :=
  (∫ τ, (ε⁻¹ * η ((τ - w) / ε)) * posVarDensity φ τ) -
    ∫ τ, (ε⁻¹ * η ((w - τ) / ε)) * negVarDensity φ τ

private lemma conv_integrable_and_integral {k v : ℝ → ℝ} (hk_int : Integrable k volume)
    (hk_nn : ∀ s, 0 ≤ k s) (hk_one : ∫ s, k s = 1) (hv_int : Integrable v volume)
    (hv_nn : ∀ s, 0 ≤ v s) :
    Integrable (fun w ↦ ∫ τ, k (w - τ) * v τ) volume ∧
      (∀ w, 0 ≤ ∫ τ, k (w - τ) * v τ) ∧
      (∫ w, ∫ τ, k (w - τ) * v τ) = ∫ τ, v τ := by
  let H : ℝ × ℝ → ℝ := fun q ↦ k q.1 * v q.2
  have hcomp : Integrable (H ∘ shearAddEquiv (-1)) (volume.prod volume) :=
    ((measurePreserving_shearAddEquiv (-1)).integrable_comp_emb
      (shearAddEquiv (-1)).measurableEmbedding).mpr (hk_int.mul_prod hv_int)
  have hinner (w : ℝ) : (∫ τ, (H ∘ shearAddEquiv (-1)) (w, τ)) = ∫ τ, k (w - τ) * v τ := by
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    simp [H, shearAddEquiv, sub_eq_add_neg]
  have hint_left : Integrable (fun w ↦ ∫ τ, k (w - τ) * v τ) volume := by
    simpa only [← hinner] using hcomp.integral_prod_left
  refine ⟨hint_left, fun w ↦ integral_nonneg fun τ ↦ mul_nonneg (hk_nn _) (hv_nn _), ?_⟩
  calc (∫ w, ∫ τ, k (w - τ) * v τ)
      = ∫ w, ∫ τ, (H ∘ shearAddEquiv (-1)) (w, τ) := by simp_rw [hinner]
    _ = ∫ p, (H ∘ shearAddEquiv (-1)) p ∂(volume.prod volume) := (integral_prod _ hcomp).symm
    _ = ∫ q, H q ∂(volume.prod volume) :=
        (measurePreserving_shearAddEquiv (-1)).integral_comp
          (shearAddEquiv (-1)).measurableEmbedding H
    _ = ∫ τ, v τ := by rw [integral_prod_mul k v, hk_one, one_mul]

/-- **Lemma 2.2(iii) (``, ``, ``,
``)**: for any unit-interval mollifier $\eta$ bounded by $M_\eta$, $\phi \in X$, and
$\varepsilon > 0$, $\psi_\varepsilon$ is $C^1$ on $\mathbb{R}$, belongs to $X$ with
`radialTV (psiEps η φ ε) ≤ radialTV φ`, satisfies $\phi(r) \le \psi_\varepsilon(r) \le
\phi_\varepsilon(r)$ for $r \ge 0$, $|(\psi_\varepsilon)'(r)| \le \frac{2}{\varepsilon} M_\eta
\|\phi\|_X$ for all $r \in \mathbb{R}$, and $\int_0^\infty |\psi_\varepsilon(r) - \phi(r)|\,dr \le
2 \varepsilon \|\phi\|_X$. -/
theorem lemma_phipm_part3 {η : ℝ → ℝ} (hη : IsUnitIntervalMollifier η) {M_η : ℝ}
    (hM_η : ∀ s, η s ≤ M_η) {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (psiEps η φ ε) ∧
    IsRadialTestFun (psiEps η φ ε) ∧
    radialTV (psiEps η φ ε) ≤ radialTV φ ∧
    (∀ r : ℝ, 0 ≤ r → φ r ≤ psiEps η φ ε r ∧ psiEps η φ ε r ≤ phiEps φ ε r) ∧
    (∀ r : ℝ, |deriv (psiEps η φ ε) r| ≤ (2 / ε) * M_η * radialTV φ) ∧
    IntegrableOn (fun r ↦ |psiEps η φ ε r - φ r|) (Ioi 0) volume ∧
    (∫ r in Ioi (0 : ℝ), |psiEps η φ ε r - φ r|) ≤ 2 * ε * radialTV φ := by
  have hM_nn : 0 ≤ M_η := (hη.2.1 0).trans (hM_η 0)
  have hp1 := lemma_phipm_part1 hφ
  have hp2 := lemma_phipm_part2 hφ hε
  let ηε : ℝ → ℝ := fun s ↦ ε⁻¹ * η (s / ε)
  have hηε_cont : Continuous ηε := continuous_const.mul (hη.1.comp (continuous_id.div_const ε))
  have hηε_nn : ∀ s, 0 ≤ ηε s := fun s ↦ mul_nonneg (inv_nonneg.mpr hε.le) (hη.2.1 _)
  have hηε_supp : ∀ s, s ≤ 0 ∨ ε ≤ s → ηε s = 0 := fun s hs ↦ by
    dsimp only [ηε]
    have hdiv : s / ε ≤ 0 ∨ 1 ≤ s / ε := by
      rcases hs with hs0 | hsε
      · exact Or.inl (div_nonpos_of_nonpos_of_nonneg hs0 hε.le)
      · exact Or.inr ((one_le_div hε).mpr hsε)
    rw [hη.2.2.1 _ hdiv, mul_zero]
  have hηε_int1 : ∫ s in (0 : ℝ)..ε, ηε s = 1 := by
    have hcomp := intervalIntegral.integral_comp_div (fun u ↦ η u) hε.ne' (a := 0) (b := ε)
    rw [zero_div, div_self hε.ne', hη.2.2.2, smul_eq_mul, mul_one] at hcomp
    dsimp only [ηε]
    rw [intervalIntegral.integral_const_mul, hcomp, inv_mul_cancel₀ hε.ne']
  have hηε_le : ∀ s, |ηε s| ≤ ε⁻¹ * M_η := fun s ↦ by
    rw [abs_of_nonneg (hηε_nn s)]
    exact mul_le_mul_of_nonneg_left (hM_η _) (inv_nonneg.mpr hε.le)
  have hηε_int : Integrable ηε volume := by
    have heq : ηε = (Ioo (0 : ℝ) ε).indicator ηε := by
      ext s; by_cases hs : s ∈ Ioo (0 : ℝ) ε
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs]
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hs
        exact hηε_supp s hs
    rw [heq]
    exact (hηε_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have hηε_int_all : ∫ s, ηε s = 1 := by
    have heq : ηε = (Ioc (0 : ℝ) ε).indicator ηε := by
      ext s; by_cases hs : s ∈ Ioc (0 : ℝ) ε
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs]
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with hs0 | hsε
        · exact hηε_supp s (Or.inl hs0)
        · exact hηε_supp s (Or.inr hsε.le)
    conv_lhs => rw [heq, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hε.le]
    exact hηε_int1
  have hsand : ∀ r : ℝ, 0 ≤ r → φ r ≤ psiEps η φ ε r ∧ psiEps η φ ε r ≤ phiEps φ ε r := by
    intro r hr
    have hint_pos : IntervalIntegrable (fun s ↦ ηε s * phiPos φ (r + s)) volume 0 ε :=
      (hηε_cont.mul (hp1.1.comp (continuous_const.add continuous_id))).intervalIntegrable 0 ε
    have hint_neg : IntervalIntegrable (fun s ↦ ηε s * phiNeg φ (r - s)) volume 0 ε :=
      (hηε_cont.mul (hp1.2.1.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 ε
    have hconst_pos : ∫ s in (0 : ℝ)..ε, ηε s * phiPos φ r = phiPos φ r := by
      rw [intervalIntegral.integral_mul_const, hηε_int1, one_mul]
    have hconst_neg : ∫ s in (0 : ℝ)..ε, ηε s * phiNeg φ r = phiNeg φ r := by
      rw [intervalIntegral.integral_mul_const, hηε_int1, one_mul]
    have hconst_pos_e : ∫ s in (0 : ℝ)..ε, ηε s * phiPos φ (r + ε) = phiPos φ (r + ε) := by
      rw [intervalIntegral.integral_mul_const, hηε_int1, one_mul]
    have hconst_neg_e : ∫ s in (0 : ℝ)..ε, ηε s * phiNeg φ (r - ε) = phiNeg φ (r - ε) := by
      rw [intervalIntegral.integral_mul_const, hηε_int1, one_mul]
    have hp_lo : phiPos φ r ≤ ∫ s in (0 : ℝ)..ε, ηε s * phiPos φ (r + s) := by
      rw [← hconst_pos]
      exact intervalIntegral.integral_mono_on hε.le
        (hηε_cont.mul continuous_const |>.intervalIntegrable 0 ε) hint_pos
        fun s hs ↦ mul_le_mul_of_nonneg_left (hp1.2.2.1 (by linarith [hs.1])) (hηε_nn s)
    have hp_hi : (∫ s in (0 : ℝ)..ε, ηε s * phiPos φ (r + s)) ≤ phiPos φ (r + ε) := by
      rw [← hconst_pos_e]
      exact intervalIntegral.integral_mono_on hε.le hint_pos
        (hηε_cont.mul continuous_const |>.intervalIntegrable 0 ε)
        fun s hs ↦ mul_le_mul_of_nonneg_left (hp1.2.2.1 (by linarith [hs.2])) (hηε_nn s)
    have hn_hi : (∫ s in (0 : ℝ)..ε, ηε s * phiNeg φ (r - s)) ≤ phiNeg φ r := by
      rw [← hconst_neg]
      exact intervalIntegral.integral_mono_on hε.le hint_neg
        (hηε_cont.mul continuous_const |>.intervalIntegrable 0 ε)
        fun s hs ↦ mul_le_mul_of_nonneg_left (hp1.2.2.2.1 (by linarith [hs.1])) (hηε_nn s)
    have hn_lo : phiNeg φ (r - ε) ≤ ∫ s in (0 : ℝ)..ε, ηε s * phiNeg φ (r - s) := by
      rw [← hconst_neg_e]
      exact intervalIntegral.integral_mono_on hε.le
        (hηε_cont.mul continuous_const |>.intervalIntegrable 0 ε) hint_neg
        fun s hs ↦ mul_le_mul_of_nonneg_left (hp1.2.2.2.1 (by linarith [hs.2])) (hηε_nn s)
    rw [psiEps_def, phiEps_def]
    exact ⟨by rw [hp1.2.2.2.2.2.2.2.2.2 r hr]; linarith, by linarith⟩
  have hc1 : Continuous fun w : ℝ ↦ ∫ τ, ηε (τ - w) * posVarDensity φ τ := by
    refine continuous_of_dominated
      (fun w ↦ (hηε_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
        (integrable_posVarDensity hφ).aestronglyMeasurable)
      (fun w ↦ .of_forall fun τ ↦ ?_) ((integrable_posVarDensity hφ).const_mul (ε⁻¹ * M_η))
      (.of_forall fun τ ↦ by fun_prop)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posVarDensity_nonneg φ τ)]
    exact mul_le_mul_of_nonneg_right (hηε_le _) (posVarDensity_nonneg φ τ)
  have hc2 : Continuous fun w : ℝ ↦ ∫ τ, ηε (w - τ) * negVarDensity φ τ := by
    refine continuous_of_dominated
      (fun w ↦ (hηε_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        (integrable_negVarDensity hφ).aestronglyMeasurable)
      (fun w ↦ .of_forall fun τ ↦ ?_) ((integrable_negVarDensity hφ).const_mul (ε⁻¹ * M_η))
      (.of_forall fun τ ↦ by fun_prop)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (negVarDensity_nonneg φ τ)]
    exact mul_le_mul_of_nonneg_right (hηε_le _) (negVarDensity_nonneg φ τ)
  have hderiv_cont : Continuous (psiEpsDeriv η φ ε) := hc1.sub hc2
  have hprim_psi : ∀ r : ℝ, psiEps η φ ε r - psiEps η φ ε 0 =
      ∫ w in (0 : ℝ)..r, psiEpsDeriv η φ ε w := by
    intro r
    have h_all_s (s : ℝ) : ηε s = 0 ∨ s ∈ Ioo (0 : ℝ) ε := by
      by_cases hs : s ∈ Ioo (0 : ℝ) ε
      · exact Or.inr hs
      · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hs; exact Or.inl (hηε_supp s hs)
    have hterm_pos : (∫ s in (0 : ℝ)..ε, ηε s * phiPos φ (r + s)) -
        (∫ s in (0 : ℝ)..ε, ηε s * phiPos φ (0 + s)) =
        ∫ w in (0 : ℝ)..r, ∫ τ, ηε (τ - w) * posVarDensity φ τ := by
      have hi1 : IntervalIntegrable (fun s ↦ ηε s * phiPos φ (r + s)) volume 0 ε :=
        (hηε_cont.mul (hp1.1.comp (continuous_const.add continuous_id))).intervalIntegrable 0 ε
      have hi2 : IntervalIntegrable (fun s ↦ ηε s * phiPos φ (0 + s)) volume 0 ε :=
        (hηε_cont.mul (hp1.1.comp (continuous_const.add continuous_id))).intervalIntegrable 0 ε
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hsub_s (s : ℝ) : ηε s * phiPos φ (r + s) - ηε s * phiPos φ (0 + s) =
          ∫ w in (0 : ℝ)..r, ηε s * posVarDensity φ (w + s) := by
        have hdiff_p : phiPos φ (r + s) - phiPos φ (0 + s) =
            ∫ w in (0 : ℝ)..r, posVarDensity φ (w + s) := by
          rw [zero_add, phiPos_eq_primitive hφ (r + s), phiPos_eq_primitive hφ s]
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            ((integrable_posVarDensity hφ).intervalIntegrable (a := 0) (b := s))
            ((integrable_posVarDensity hφ).intervalIntegrable (a := s) (b := r + s))
          have hsh := intervalIntegral.integral_comp_add_right (posVarDensity φ) s (a := 0) (b := r)
          rw [zero_add] at hsh; linarith
        rw [← mul_sub, hdiff_p, intervalIntegral.integral_const_mul]
      simp_rw [hsub_s]
      have h_int_full (w : ℝ) :
          ∫ s in Ioc (0 : ℝ) ε, ηε s * posVarDensity φ (w + s) =
            ∫ τ, ηε (τ - w) * posVarDensity φ τ := by
        rw [← integral_indicator measurableSet_Ioc]
        have heq_fn : (Ioc (0 : ℝ) ε).indicator (fun s ↦ ηε s * posVarDensity φ (w + s)) =
            fun s ↦ ηε (s + w - w) * posVarDensity φ (s + w) := by
          ext s; rw [add_sub_cancel_right, add_comm s w]
          by_cases hs : s ∈ Ioc (0 : ℝ) ε
          · rw [indicator_of_mem hs]
          · rcases h_all_s s with h0 | hmem
            · rw [indicator_of_notMem hs, h0, zero_mul]
            · exact absurd ⟨hmem.1, hmem.2.le⟩ hs
        rw [heq_fn]
        exact integral_add_right_real (fun τ ↦ ηε (τ - w) * posVarDensity φ τ) w
      let K_p : ℝ × ℝ → ℝ := fun q ↦ posVarDensity φ q.1 * ηε q.2
      have hK_int : Integrable (K_p ∘ shearAddEquiv 1) (volume.prod volume) :=
        ((measurePreserving_shearAddEquiv 1).integrable_comp_emb
          (shearAddEquiv 1).measurableEmbedding).mpr
          ((integrable_posVarDensity hφ).mul_prod hηε_int)
      have hswap_prod : Integrable (Function.uncurry fun w s ↦ ηε s * posVarDensity φ (w + s))
          ((volume.restrict (Set.uIoc 0 r)).prod (volume.restrict (Ioc 0 ε))) := by
        rw [Measure.prod_restrict]
        refine (hK_int.congr (.of_forall fun ⟨w, s⟩ ↦ ?_)).restrict
        simp [K_p, shearAddEquiv, mul_comm]
      rw [intervalIntegral.integral_of_le hε.le,
        (MeasureTheory.intervalIntegral_integral_swap hswap_prod).symm]
      exact intervalIntegral.integral_congr fun w _ ↦ h_int_full w
    have hterm_neg : (∫ s in (0 : ℝ)..ε, ηε s * phiNeg φ (r - s)) -
        (∫ s in (0 : ℝ)..ε, ηε s * phiNeg φ (0 - s)) =
        ∫ w in (0 : ℝ)..r, ∫ τ, ηε (w - τ) * negVarDensity φ τ := by
      have hi1 : IntervalIntegrable (fun s ↦ ηε s * phiNeg φ (r - s)) volume 0 ε :=
        (hηε_cont.mul (hp1.2.1.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 ε
      have hi2 : IntervalIntegrable (fun s ↦ ηε s * phiNeg φ (0 - s)) volume 0 ε :=
        (hηε_cont.mul (hp1.2.1.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 ε
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hsub_s (s : ℝ) : ηε s * phiNeg φ (r - s) - ηε s * phiNeg φ (0 - s) =
          ∫ w in (0 : ℝ)..r, ηε s * negVarDensity φ (w - s) := by
        have hdiff_n : phiNeg φ (r - s) - phiNeg φ (0 - s) =
            ∫ w in (0 : ℝ)..r, negVarDensity φ (w - s) := by
          rw [zero_sub, phiNeg_eq_primitive hφ (r - s), phiNeg_eq_primitive hφ (-s)]
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            ((integrable_negVarDensity hφ).intervalIntegrable (a := 0) (b := -s))
            ((integrable_negVarDensity hφ).intervalIntegrable (a := -s) (b := r - s))
          have hsh := intervalIntegral.integral_comp_sub_right (negVarDensity φ) s (a := 0) (b := r)
          rw [zero_sub] at hsh; linarith
        rw [← mul_sub, hdiff_n, intervalIntegral.integral_const_mul]
      simp_rw [hsub_s]
      have h_int_full_n (w : ℝ) :
          ∫ s in Ioc (0 : ℝ) ε, ηε s * negVarDensity φ (w - s) =
            ∫ τ, ηε (w - τ) * negVarDensity φ τ := by
        rw [← integral_indicator measurableSet_Ioc]
        have heq_fn : (Ioc (0 : ℝ) ε).indicator (fun s ↦ ηε s * negVarDensity φ (w - s)) =
            fun s ↦ ηε (w - (-s + w)) * negVarDensity φ (-s + w) := by
          ext s
          have hsub1 : w - (-s + w) = s := by ring
          have hsub2 : -s + w = w - s := by ring
          rw [hsub1, hsub2]
          by_cases hs : s ∈ Ioc (0 : ℝ) ε
          · rw [indicator_of_mem hs]
          · rcases h_all_s s with h0 | hmem
            · rw [indicator_of_notMem hs, h0, zero_mul]
            · exact absurd ⟨hmem.1, hmem.2.le⟩ hs
        rw [heq_fn, integral_neg_real (fun u ↦ ηε (w - (u + w)) * negVarDensity φ (u + w)),
          integral_add_right_real (fun τ ↦ ηε (w - τ) * negVarDensity φ τ) w]
      let K_n : ℝ × ℝ → ℝ := fun q ↦ negVarDensity φ q.1 * ηε q.2
      have hK_int : Integrable (K_n ∘ shearAddEquiv (-1)) (volume.prod volume) :=
        ((measurePreserving_shearAddEquiv (-1)).integrable_comp_emb
          (shearAddEquiv (-1)).measurableEmbedding).mpr
          ((integrable_negVarDensity hφ).mul_prod hηε_int)
      have hswap_prod : Integrable (Function.uncurry fun w s ↦ ηε s * negVarDensity φ (w - s))
          ((volume.restrict (Set.uIoc 0 r)).prod (volume.restrict (Ioc 0 ε))) := by
        rw [Measure.prod_restrict]
        refine (hK_int.congr (.of_forall fun ⟨w, s⟩ ↦ ?_)).restrict
        simp [K_n, shearAddEquiv, mul_comm, sub_eq_add_neg]
      rw [intervalIntegral.integral_of_le hε.le,
        (MeasureTheory.intervalIntegral_integral_swap hswap_prod).symm]
      exact intervalIntegral.integral_congr fun w _ ↦ h_int_full_n w
    have hpsi_sub : psiEps η φ ε r - psiEps η φ ε 0 =
        ((∫ s in (0 : ℝ)..ε, ηε s * phiPos φ (r + s)) -
          (∫ s in (0 : ℝ)..ε, ηε s * phiPos φ (0 + s))) -
        ((∫ s in (0 : ℝ)..ε, ηε s * phiNeg φ (r - s)) -
          (∫ s in (0 : ℝ)..ε, ηε s * phiNeg φ (0 - s))) := by
      simp only [psiEps_def]; ring
    rw [hpsi_sub, hterm_pos, hterm_neg,
      ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 r) (hc2.intervalIntegrable 0 r)]
    rfl
  have hhasDeriv : ∀ r : ℝ, HasDerivAt (psiEps η φ ε) (psiEpsDeriv η φ ε r) r := fun r ↦ by
    have heq : psiEps η φ ε = fun x ↦ psiEps η φ ε 0 + ∫ w in (0 : ℝ)..x, psiEpsDeriv η φ ε w :=
      funext fun x ↦ by linarith [hprim_psi x]
    rw [heq]
    simpa only [zero_add] using
      (intervalIntegral.integral_hasDerivAt_right (hderiv_cont.intervalIntegrable 0 r)
        (hderiv_cont.stronglyMeasurableAtFilter volume (𝓝 r))
        hderiv_cont.continuousAt).const_add (psiEps η φ ε 0)
  have hd_diff : Differentiable ℝ (psiEps η φ ε) := fun r ↦ (hhasDeriv r).differentiableAt
  have hderiv_eq : deriv (psiEps η φ ε) = psiEpsDeriv η φ ε := funext fun r ↦ (hhasDeriv r).deriv
  have hC1 : ContDiff ℝ 1 (psiEps η φ ε) :=
    contDiff_one_iff_deriv.mpr ⟨hd_diff, hderiv_eq ▸ hderiv_cont⟩
  have hηε_rev_int : Integrable (fun u ↦ ηε (-u)) volume := integrable_neg_real hηε_int
  have hηε_rev_one : ∫ u, ηε (-u) = 1 := by rw [integral_neg_real, hηε_int_all]
  have hconv1 := conv_integrable_and_integral hηε_rev_int (fun u ↦ hηε_nn (-u)) hηε_rev_one
    (integrable_posVarDensity hφ) (posVarDensity_nonneg φ)
  have hconv1_eq : (fun w ↦ ∫ τ, ηε (-(w - τ)) * posVarDensity φ τ) =
      fun w ↦ ∫ τ, ηε (τ - w) * posVarDensity φ τ := by
    ext w; congr 1; ext τ; rw [neg_sub]
  rw [hconv1_eq] at hconv1
  have hconv2 := conv_integrable_and_integral hηε_int hηε_nn hηε_int_all
    (integrable_negVarDensity hφ) (negVarDensity_nonneg φ)
  have hderiv_int : Integrable (psiEpsDeriv η φ ε) volume := hconv1.1.sub hconv2.1
  have hrad_psi : IsRadialTestFun (psiEps η φ ε) :=
    ⟨hd_diff.continuous.continuousOn, .of_forall fun r ↦ hd_diff r,
      hderiv_eq ▸ hderiv_int.integrableOn, fun r _ ↦ by rw [hderiv_eq]; exact hprim_psi r⟩
  have htv_psi : radialTV (psiEps η φ ε) ≤ radialTV φ := by
    have hsum_int : Integrable (fun w ↦ (∫ τ, ηε (τ - w) * posVarDensity φ τ) +
        ∫ τ, ηε (w - τ) * negVarDensity φ τ) volume := hconv1.1.add hconv2.1
    calc radialTV (psiEps η φ ε)
        = ∫ w in Ioi (0 : ℝ), |psiEpsDeriv η φ ε w| := by rw [radialTV_def, hderiv_eq]
      _ ≤ ∫ w, |psiEpsDeriv η φ ε w| :=
          setIntegral_le_integral hderiv_int.norm (.of_forall fun _ ↦ abs_nonneg _)
      _ ≤ ∫ w, ((∫ τ, ηε (τ - w) * posVarDensity φ τ) +
            ∫ τ, ηε (w - τ) * negVarDensity φ τ) := by
          refine integral_mono hderiv_int.norm hsum_int fun w ↦ ?_
          have h1 : 0 ≤ ∫ τ, ηε (τ - w) * posVarDensity φ τ :=
            integral_nonneg fun τ ↦ mul_nonneg (hηε_nn _) (posVarDensity_nonneg φ τ)
          have h2 : 0 ≤ ∫ τ, ηε (w - τ) * negVarDensity φ τ := hconv2.2.1 w
          change |(∫ τ, ηε (τ - w) * posVarDensity φ τ) -
              ∫ τ, ηε (w - τ) * negVarDensity φ τ| ≤
            (∫ τ, ηε (τ - w) * posVarDensity φ τ) + ∫ τ, ηε (w - τ) * negVarDensity φ τ
          rw [abs_le]; constructor <;> linarith
      _ = radialTV φ := by
          rw [integral_add hconv1.1 hconv2.1, hconv1.2.2, hconv2.2.2,
            integral_posVar_add_negVar hφ]
  have hderiv_bound : ∀ r : ℝ, |deriv (psiEps η φ ε) r| ≤ (2 / ε) * M_η * radialTV φ := by
    intro r
    rw [hderiv_eq]
    have hb1 : ∫ τ, ηε (τ - r) * posVarDensity φ τ ≤
        (ε⁻¹ * M_η) * ∫ τ, posVarDensity φ τ := by
      rw [← integral_const_mul]
      exact integral_mono
        ((hηε_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
          (integrable_posVarDensity hφ).aestronglyMeasurable |> fun hm ↦
          Integrable.mono' ((integrable_posVarDensity hφ).const_mul (ε⁻¹ * M_η)) hm
            (.of_forall fun τ ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (posVarDensity_nonneg φ τ)]
              exact mul_le_mul_of_nonneg_right (hηε_le _) (posVarDensity_nonneg φ τ)))
        ((integrable_posVarDensity hφ).const_mul (ε⁻¹ * M_η))
        fun τ ↦ mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hηε_le _))
          (posVarDensity_nonneg φ τ)
    have hb2 : ∫ τ, ηε (r - τ) * negVarDensity φ τ ≤
        (ε⁻¹ * M_η) * ∫ τ, negVarDensity φ τ := by
      rw [← integral_const_mul]
      exact integral_mono
        ((hηε_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (integrable_negVarDensity hφ).aestronglyMeasurable |> fun hm ↦
          Integrable.mono' ((integrable_negVarDensity hφ).const_mul (ε⁻¹ * M_η)) hm
            (.of_forall fun τ ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (negVarDensity_nonneg φ τ)]
              exact mul_le_mul_of_nonneg_right (hηε_le _) (negVarDensity_nonneg φ τ)))
        ((integrable_negVarDensity hφ).const_mul (ε⁻¹ * M_η))
        fun τ ↦ mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hηε_le _))
          (negVarDensity_nonneg φ τ)
    have h1 : 0 ≤ ∫ τ, ηε (τ - r) * posVarDensity φ τ :=
      integral_nonneg fun τ ↦ mul_nonneg (hηε_nn _) (posVarDensity_nonneg φ τ)
    have h2 : 0 ≤ ∫ τ, ηε (r - τ) * negVarDensity φ τ := hconv2.2.1 r
    have hsum := integral_posVar_add_negVar hφ
    have hsum_mul : (ε⁻¹ * M_η) * (∫ τ, posVarDensity φ τ) +
        (ε⁻¹ * M_η) * (∫ τ, negVarDensity φ τ) = (ε⁻¹ * M_η) * radialTV φ := by
      rw [← mul_add, hsum]
    have htv_nn := radialTV_nonneg φ
    have hε_inv_le : ε⁻¹ ≤ 2 / ε := by rw [inv_eq_one_div]; gcongr; norm_num
    have hle1 : |psiEpsDeriv η φ ε r| ≤ (ε⁻¹ * M_η) * radialTV φ := by
      change |(∫ τ, ηε (τ - r) * posVarDensity φ τ) -
        ∫ τ, ηε (r - τ) * negVarDensity φ τ| ≤ (ε⁻¹ * M_η) * radialTV φ
      have hnn_rhs : 0 ≤ (ε⁻¹ * M_η) * radialTV φ :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) hM_nn) htv_nn
      rw [abs_le]; constructor <;> linarith
    calc |psiEpsDeriv η φ ε r|
        ≤ (ε⁻¹ * M_η) * radialTV φ := hle1
      _ ≤ (2 / ε) * M_η * radialTV φ := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right hε_inv_le (mul_nonneg hM_nn htv_nn)
  have habs_meas : AEStronglyMeasurable (fun r ↦ |psiEps η φ ε r - φ r|)
      (volume.restrict (Ioi 0)) :=
    ((hd_diff.continuous.continuousOn.sub hφ.1).abs.mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  have habs_dom : ∀ᵐ r ∂volume.restrict (Ioi 0),
      ‖|psiEps η φ ε r - φ r|‖ ≤ phiEps φ ε r - φ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hs := hsand r hr.le
    rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  have hint_abs : IntegrableOn (fun r ↦ |psiEps η φ ε r - φ r|) (Ioi 0) volume :=
    hp2.2.2.2.1.mono' habs_meas habs_dom
  have hint_abs_le : (∫ r in Ioi (0 : ℝ), |psiEps η φ ε r - φ r|) ≤ 2 * ε * radialTV φ := by
    refine (integral_mono_ae hint_abs hp2.2.2.2.1 ?_).trans hp2.2.2.2.2
    filter_upwards [habs_dom] with r hr using (le_abs_self _).trans hr
  exact ⟨hC1, hrad_psi, htv_psi, hsand, hderiv_bound, hint_abs, hint_abs_le⟩

end RadialRegularizations

end Papers.arxiv_2110_08099
