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

public import Papers.arxiv_2110_08099.Model
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Discrepancy Distance and Radial Test Space Duality

This module formalizes the discrepancy distance and radial test function duality from Section 2 of
Benedetto–Caglioti–Rossi (`arXiv:2110.08099v2`):

1. **Discrepancy distance (`discrepancyDist`)** and **Proposition 2.1 (``)**:
   the supremum over closed balls of the discrepancy `|M[ρ₁](x, r) - M[ρ₂](x, r)|`, its
   pseudometric properties, and Lipschitz continuity of `rankMass` with respect to
   `discrepancyDist`.
2. **Radial test space $X$ and Lemma 2.1 (``, ``)**:
   the total variation seminorm `radialTV` on radial test functions `IsRadialTestFun` and the
   duality characterization of `discrepancyDist`.

## Main declarations

* Discrepancy distance & Proposition 2.1: `discrepancyDist`, `discrepancyDist_def`,
  `abs_rankMass_sub_rankMass_le_discrepancyDist`, `discrepancyDist_nonneg`,
  `discrepancyDist_self`, `discrepancyDist_comm`, `discrepancyDist_triangle`,
  `discrepancyDist_le_one`, `discrepancyDist_le_of_forall`.
* Radial test space & Lemma 2.1: `IsRadialTestFun`, `isRadialTestFun_iff`, `radialTV`,
  `radialTV_def`, `radialTV_nonneg`, `radialDiscrepancy_eq_iSup`,
  `discrepancyDist_eq_iSup_radial`.

## Source correspondence

* Section 2 (``, Proposition 2.1 ``, Lemma 2.1
  ``, ``): `Papers.arxiv_2110_08099.discrepancyDist`,
  `Papers.arxiv_2110_08099.abs_rankMass_sub_rankMass_le_discrepancyDist`,
  `Papers.arxiv_2110_08099.radialDiscrepancy_eq_iSup`,
  `Papers.arxiv_2110_08099.discrepancyDist_eq_iSup_radial`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_08099

section DiscrepancyMetric

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- The discrepancy distance
$\mathrm{dist}_{\mathrm{disc}}(\rho_1, \rho_2) :=
  \sup_{x, r > 0} |M[\rho_1](x, r) - M[\rho_2](x, r)|$
between two measures on a pseudometric space. -/
def discrepancyDist (ρ₁ ρ₂ : Measure E) : ℝ :=
  ⨆ (x : E) (r : ℝ) (_ : 0 < r), |rankMass ρ₁ x r - rankMass ρ₂ x r|

/-- Defining equation for `discrepancyDist`. -/
theorem discrepancyDist_def (ρ₁ ρ₂ : Measure E) :
    discrepancyDist ρ₁ ρ₂ =
      ⨆ (x : E) (r : ℝ) (_ : 0 < r), |rankMass ρ₁ x r - rankMass ρ₂ x r| := rfl

private lemma abs_rankMass_sub_le_max_univ (ρ₁ ρ₂ : Measure E)
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (x : E) (r : ℝ) :
    |rankMass ρ₁ x r - rankMass ρ₂ x r| ≤ max (ρ₁ univ).toReal (ρ₂ univ).toReal := by
  have h1 : 0 ≤ rankMass ρ₁ x r := rankMass_nonneg ρ₁ x r
  have h2 : 0 ≤ rankMass ρ₂ x r := rankMass_nonneg ρ₂ x r
  have h1u : rankMass ρ₁ x r ≤ (ρ₁ univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top ρ₁ _) (measure_mono (subset_univ _))
  have h2u : rankMass ρ₂ x r ≤ (ρ₂ univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top ρ₂ _) (measure_mono (subset_univ _))
  rw [abs_le]
  constructor
  · linarith [le_max_right (ρ₁ univ).toReal (ρ₂ univ).toReal]
  · linarith [le_max_left (ρ₁ univ).toReal (ρ₂ univ).toReal]

private lemma bddAbove_discrepancy_radius (ρ₁ ρ₂ : Measure E)
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (x : E) :
    BddAbove (range fun r : ℝ ↦ ⨆ (_ : 0 < r), |rankMass ρ₁ x r - rankMass ρ₂ x r|) := by
  refine ⟨max (ρ₁ univ).toReal (ρ₂ univ).toReal, ?_⟩
  rintro _ ⟨r, rfl⟩
  by_cases hr : 0 < r
  · simp only [ciSup_pos hr]
    exact abs_rankMass_sub_le_max_univ ρ₁ ρ₂ x r
  · simp only [ciSup_neg hr, Real.sSup_empty]
    exact le_trans ENNReal.toReal_nonneg (le_max_left _ _)

private lemma bddAbove_discrepancy_center (ρ₁ ρ₂ : Measure E)
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
    BddAbove (range fun x : E ↦
      ⨆ (r : ℝ) (_ : 0 < r), |rankMass ρ₁ x r - rankMass ρ₂ x r|) := by
  refine ⟨max (ρ₁ univ).toReal (ρ₂ univ).toReal, ?_⟩
  rintro _ ⟨x, rfl⟩
  refine ciSup_le fun r ↦ ?_
  by_cases hr : 0 < r
  · simp only [ciSup_pos hr]
    exact abs_rankMass_sub_le_max_univ ρ₁ ρ₂ x r
  · simp only [ciSup_neg hr, Real.sSup_empty]
    exact le_trans ENNReal.toReal_nonneg (le_max_left _ _)

/-- **Proposition 2.1 (``)**: for finite (in particular probability) measures,
the rank counter `rankMass` is 1-Lipschitz with respect to `discrepancyDist` for all `x : E`
and `r > 0`. -/
theorem abs_rankMass_sub_rankMass_le_discrepancyDist (ρ₁ ρ₂ : Measure E)
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (x : E) {r : ℝ} (hr : 0 < r) :
    |rankMass ρ₁ x r - rankMass ρ₂ x r| ≤ discrepancyDist ρ₁ ρ₂ := by
  rw [discrepancyDist_def]
  have h1 : |rankMass ρ₁ x r - rankMass ρ₂ x r| ≤
      ⨆ (_ : 0 < r), |rankMass ρ₁ x r - rankMass ρ₂ x r| := by
    simp only [ciSup_pos hr, le_rfl]
  exact h1.trans ((le_ciSup (bddAbove_discrepancy_radius ρ₁ ρ₂ x) r).trans
    (le_ciSup (bddAbove_discrepancy_center ρ₁ ρ₂) x))

/-- `discrepancyDist` is nonnegative for finite measures. -/
theorem discrepancyDist_nonneg (ρ₁ ρ₂ : Measure E)
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
    0 ≤ discrepancyDist ρ₁ ρ₂ := by
  by_cases hE : Nonempty E
  · obtain ⟨x₀⟩ := hE
    exact (abs_nonneg _).trans
      (abs_rankMass_sub_rankMass_le_discrepancyDist ρ₁ ρ₂ x₀ zero_lt_one)
  · have : IsEmpty E := not_nonempty_iff.mp hE
    simp [discrepancyDist_def]

/-- `discrepancyDist` of a measure with itself is zero. -/
theorem discrepancyDist_self (ρ : Measure E) : discrepancyDist ρ ρ = 0 := by
  simp [discrepancyDist_def]

/-- `discrepancyDist` is symmetric. -/
theorem discrepancyDist_comm (ρ₁ ρ₂ : Measure E) :
    discrepancyDist ρ₁ ρ₂ = discrepancyDist ρ₂ ρ₁ := by
  simp only [discrepancyDist_def, abs_sub_comm]

/-- Upper bound on `discrepancyDist` from a uniform bound over all centers and positive radii. -/
theorem discrepancyDist_le_of_forall (ρ₁ ρ₂ : Measure E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (x : E) {r : ℝ}, 0 < r → |rankMass ρ₁ x r - rankMass ρ₂ x r| ≤ C) :
    discrepancyDist ρ₁ ρ₂ ≤ C := by
  by_cases hE : Nonempty E
  · rw [discrepancyDist_def]
    refine ciSup_le fun x ↦ ciSup_le fun r ↦ ?_
    by_cases hr : 0 < r
    · simp only [ciSup_pos hr]
      exact h x hr
    · simp only [ciSup_neg hr, Real.sSup_empty]
      exact hC
  · have : IsEmpty E := not_nonempty_iff.mp hE
    simpa [discrepancyDist_def] using hC

/-- Triangle inequality for `discrepancyDist` on finite measures. -/
theorem discrepancyDist_triangle (ρ₁ ρ₂ ρ₃ : Measure E)
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] [IsFiniteMeasure ρ₃] :
    discrepancyDist ρ₁ ρ₃ ≤ discrepancyDist ρ₁ ρ₂ + discrepancyDist ρ₂ ρ₃ := by
  refine discrepancyDist_le_of_forall ρ₁ ρ₃
    (add_nonneg (discrepancyDist_nonneg ρ₁ ρ₂) (discrepancyDist_nonneg ρ₂ ρ₃)) fun x {r} hr ↦ ?_
  calc |rankMass ρ₁ x r - rankMass ρ₃ x r|
      ≤ |rankMass ρ₁ x r - rankMass ρ₂ x r| + |rankMass ρ₂ x r - rankMass ρ₃ x r| :=
        abs_sub_le _ _ _
    _ ≤ discrepancyDist ρ₁ ρ₂ + discrepancyDist ρ₂ ρ₃ :=
        add_le_add (abs_rankMass_sub_rankMass_le_discrepancyDist ρ₁ ρ₂ x hr)
          (abs_rankMass_sub_rankMass_le_discrepancyDist ρ₂ ρ₃ x hr)

/-- For probability measures, `discrepancyDist` is at most `1`. -/
theorem discrepancyDist_le_one (ρ₁ ρ₂ : Measure E)
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
    discrepancyDist ρ₁ ρ₂ ≤ 1 := by
  refine discrepancyDist_le_of_forall ρ₁ ρ₂ zero_le_one fun x {r} _ ↦ ?_
  have h1 := rankMass_mem_Icc ρ₁ x r
  have h2 := rankMass_mem_Icc ρ₂ x r
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end DiscrepancyMetric

section RadialTestSpace

/-- A radial test function $\phi : [0, \infty) \to \mathbb{R}$ in the space $X$ of Section 2
of Benedetto–Caglioti–Rossi: continuous on `[0, ∞)`, differentiable almost everywhere on
`(0, ∞)`, with integrable derivative on `(0, ∞)` recovering
$\phi(s) - \phi(0) = \int_0^s \phi'(r)\,dr$. -/
def IsRadialTestFun (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Ici 0) ∧
  (∀ᵐ r ∂volume.restrict (Ioi 0), DifferentiableAt ℝ φ r) ∧
  IntegrableOn (deriv φ) (Ioi 0) volume ∧
  ∀ s : ℝ, 0 ≤ s → φ s - φ 0 = ∫ r in (0 : ℝ)..s, deriv φ r

/-- Unfolding characterization of `IsRadialTestFun`. -/
theorem isRadialTestFun_iff (φ : ℝ → ℝ) :
    IsRadialTestFun φ ↔
      ContinuousOn φ (Ici 0) ∧
      (∀ᵐ r ∂volume.restrict (Ioi 0), DifferentiableAt ℝ φ r) ∧
      IntegrableOn (deriv φ) (Ioi 0) volume ∧
      ∀ s : ℝ, 0 ≤ s → φ s - φ 0 = ∫ r in (0 : ℝ)..s, deriv φ r := Iff.rfl

/-- The total variation seminorm $\|\phi\|_X := \int_0^{+\infty} |\phi'(r)|\,dr$. -/
def radialTV (φ : ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), |deriv φ r|

/-- Defining equation for `radialTV`. -/
theorem radialTV_def (φ : ℝ → ℝ) :
    radialTV φ = ∫ r in Ioi (0 : ℝ), |deriv φ r| := rfl

/-- `radialTV` is always nonnegative. -/
theorem radialTV_nonneg (φ : ℝ → ℝ) : 0 ≤ radialTV φ :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Increment bound `|φ s - φ 0| ≤ radialTV φ` for `s ≥ 0`. -/
theorem IsRadialTestFun.abs_sub_zero_le {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ)
    {s : ℝ} (hs : 0 ≤ s) :
    |φ s - φ 0| ≤ radialTV φ := by
  rw [hφ.2.2.2 s hs, intervalIntegral.integral_of_le hs, radialTV_def]
  calc |∫ r in Ioc 0 s, deriv φ r|
      ≤ ∫ r in Ioc 0 s, |deriv φ r| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (deriv φ)
    _ ≤ ∫ r in Ioi 0, |deriv φ r| :=
        setIntegral_mono_set hφ.2.2.1.norm (ae_of_all _ fun _ ↦ abs_nonneg _)
          Ioc_subset_Ioi_self.eventuallySubset

/-- Uniform bound `|φ s| ≤ |φ 0| + radialTV φ` on `[0, ∞)`. -/
theorem IsRadialTestFun.abs_le_const {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ)
    {s : ℝ} (hs : 0 ≤ s) :
    |φ s| ≤ |φ 0| + radialTV φ := by
  calc |φ s| = |(φ s - φ 0) + φ 0| := by ring_nf
    _ ≤ |φ s - φ 0| + |φ 0| := abs_add_le _ _
    _ ≤ radialTV φ + |φ 0| := add_le_add_left (hφ.abs_sub_zero_le hs) _
    _ = |φ 0| + radialTV φ := add_comm _ _

/-- Negation preserves `IsRadialTestFun`. -/
theorem IsRadialTestFun.neg {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) :
    IsRadialTestFun (fun r ↦ -φ r) := by
  have hderiv : deriv (fun r ↦ -φ r) = fun r ↦ -deriv φ r := by
    ext r; exact deriv.neg
  refine ⟨hφ.1.neg, ?_, ?_, fun s hs ↦ ?_⟩
  · filter_upwards [hφ.2.1] with r hr
    exact hr.neg
  · rw [hderiv]
    exact hφ.2.2.1.neg
  · rw [hderiv, intervalIntegral.integral_neg, ← hφ.2.2.2 s hs]
    ring

/-- Negation preserves `radialTV`. -/
theorem radialTV_neg (φ : ℝ → ℝ) : radialTV (fun r ↦ -φ r) = radialTV φ := by
  have hderiv : deriv (fun r ↦ -φ r) = fun r ↦ -deriv φ r := by
    ext r; exact deriv.neg
  simp [radialTV_def, hderiv]

/-- Scalar multiplication preserves `IsRadialTestFun`. -/
theorem IsRadialTestFun.smul {φ : ℝ → ℝ} (c : ℝ) (hφ : IsRadialTestFun φ) :
    IsRadialTestFun (fun r ↦ c * φ r) := by
  have hderiv : deriv (fun r ↦ c * φ r) = fun r ↦ c * deriv φ r := by
    ext r; exact deriv_const_mul_field c
  refine ⟨continuousOn_const.mul hφ.1, ?_, ?_, fun s hs ↦ ?_⟩
  · filter_upwards [hφ.2.1] with r hr
    exact hr.const_mul c
  · rw [hderiv]
    exact hφ.2.2.1.const_mul c
  · rw [hderiv, intervalIntegral.integral_const_mul, ← hφ.2.2.2 s hs]
    ring

/-- `radialTV (fun r ↦ c * φ r) = |c| * radialTV φ`. -/
theorem radialTV_smul (c : ℝ) (φ : ℝ → ℝ) :
    radialTV (fun r ↦ c * φ r) = |c| * radialTV φ := by
  have hderiv : deriv (fun r ↦ c * φ r) = fun r ↦ c * deriv φ r := by
    ext r; exact deriv_const_mul_field c
  simp only [radialTV_def, hderiv, abs_mul, integral_const_mul]

/-- Difference of two radial test functions is a radial test function. -/
theorem IsRadialTestFun.sub {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : IsRadialTestFun φ₁) (hφ₂ : IsRadialTestFun φ₂) :
    IsRadialTestFun (fun r ↦ φ₁ r - φ₂ r) := by
  have hderiv : deriv (fun r ↦ φ₁ r - φ₂ r) =ᵐ[volume.restrict (Ioi 0)]
      fun r ↦ deriv φ₁ r - deriv φ₂ r := by
    filter_upwards [hφ₁.2.1, hφ₂.2.1] with r hr₁ hr₂
    exact deriv_sub hr₁ hr₂
  refine ⟨hφ₁.1.sub hφ₂.1, ?_, ?_, fun s hs ↦ ?_⟩
  · filter_upwards [hφ₁.2.1, hφ₂.2.1] with r hr₁ hr₂
    exact hr₁.sub hr₂
  · exact (hφ₁.2.2.1.sub hφ₂.2.2.1).congr_fun_ae hderiv.symm
  · have hcongr : ∫ r in (0 : ℝ)..s, deriv (fun r ↦ φ₁ r - φ₂ r) r =
        ∫ r in (0 : ℝ)..s, (deriv φ₁ r - deriv φ₂ r) := by
      rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      rw [← ae_restrict_iff' measurableSet_Ioc]
      exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hderiv
    rw [hcongr, intervalIntegral.integral_sub
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs |>.mpr
        (hφ₁.2.2.1.mono_set Ioc_subset_Ioi_self))
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs |>.mpr
        (hφ₂.2.2.1.mono_set Ioc_subset_Ioi_self)),
      ← hφ₁.2.2.2 s hs, ← hφ₂.2.2.2 s hs]
    ring

/-- Subadditivity of `radialTV` under subtraction. -/
theorem radialTV_sub_le {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : IsRadialTestFun φ₁) (hφ₂ : IsRadialTestFun φ₂) :
    radialTV (fun r ↦ φ₁ r - φ₂ r) ≤ radialTV φ₁ + radialTV φ₂ := by
  have hderiv : deriv (fun r ↦ φ₁ r - φ₂ r) =ᵐ[volume.restrict (Ioi 0)]
      fun r ↦ deriv φ₁ r - deriv φ₂ r := by
    filter_upwards [hφ₁.2.1, hφ₂.2.1] with r hr₁ hr₂
    exact deriv_sub hr₁ hr₂
  have habs_int1 : Integrable (fun r ↦ |deriv φ₁ r|) (volume.restrict (Ioi 0)) := by
    simpa only [Real.norm_eq_abs] using hφ₁.2.2.1.norm
  have habs_int2 : Integrable (fun r ↦ |deriv φ₂ r|) (volume.restrict (Ioi 0)) := by
    simpa only [Real.norm_eq_abs] using hφ₂.2.2.1.norm
  rw [radialTV_def, radialTV_def, radialTV_def, ← integral_add habs_int1 habs_int2]
  refine integral_mono_ae ?_ (habs_int1.add habs_int2) ?_
  · have hsub_int : Integrable (deriv (fun r ↦ φ₁ r - φ₂ r)) (volume.restrict (Ioi 0)) :=
      (hφ₁.2.2.1.sub hφ₂.2.2.1).congr_fun_ae hderiv.symm
    simpa only [Real.norm_eq_abs] using hsub_int.norm
  · filter_upwards [hderiv] with r hr
    rw [hr]
    exact abs_sub _ _

private def radialCutoff (r ε s : ℝ) : ℝ :=
  max 0 (min 1 (1 - (s - r) / ε))

private lemma radialCutoff_of_le {r ε s : ℝ} (hε : 0 < ε) (hs : s ≤ r) :
    radialCutoff r ε s = 1 := by
  unfold radialCutoff
  have h1 : 1 ≤ 1 - (s - r) / ε := by
    have : (s - r) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hε.le
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma radialCutoff_of_ge {r ε s : ℝ} (hε : 0 < ε) (hs : r + ε ≤ s) :
    radialCutoff r ε s = 0 := by
  unfold radialCutoff
  have h1 : 1 - (s - r) / ε ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hε]
    linarith
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

private lemma radialCutoff_of_mem_Icc {r ε s : ℝ} (hε : 0 < ε) (hs1 : r ≤ s) (hs2 : s ≤ r + ε) :
    radialCutoff r ε s = 1 - (s - r) / ε := by
  unfold radialCutoff
  have h1 : 0 ≤ 1 - (s - r) / ε := by
    rw [sub_nonneg, div_le_one hε]
    linarith
  have h2 : 1 - (s - r) / ε ≤ 1 := by
    have : 0 ≤ (s - r) / ε := div_nonneg (sub_nonneg.mpr hs1) hε.le
    linarith
  rw [min_eq_right h2, max_eq_right h1]

private lemma radialCutoff_nonneg (r ε s : ℝ) : 0 ≤ radialCutoff r ε s :=
  le_max_left _ _

private lemma radialCutoff_le_one (r ε s : ℝ) : radialCutoff r ε s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma radialCutoff_hasDerivAt_Ioo1 {r ε s : ℝ} (hε : 0 < ε) (hs : s < r) :
    HasDerivAt (radialCutoff r ε) 0 s := by
  refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hs] with t ht
  exact radialCutoff_of_le hε ht.le

private lemma radialCutoff_hasDerivAt_Ioo2 {r ε s : ℝ} (hε : 0 < ε) (hs1 : r < s)
    (hs2 : s < r + ε) :
    HasDerivAt (radialCutoff r ε) (-ε⁻¹) s := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - (t - r) / ε) (-ε⁻¹) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - r) * ε⁻¹) (1 * ε⁻¹) s :=
      ((hasDerivAt_id s).sub_const r).mul_const ε⁻¹
    simpa [div_eq_mul_inv] using h1.const_sub 1
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs1 hs2] with t ht
  exact radialCutoff_of_mem_Icc hε ht.1.le ht.2.le

private lemma radialCutoff_hasDerivAt_Ioo3 {r ε s : ℝ} (hε : 0 < ε) (hs : r + ε < s) :
    HasDerivAt (radialCutoff r ε) 0 s := by
  refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  exact radialCutoff_of_ge hε ht.le

private lemma radialCutoff_ae_deriv (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ s ∂volume.restrict (Ioi 0),
      deriv (radialCutoff r ε) s = (Ioo r (r + ε)).indicator (fun _ ↦ -ε⁻¹) s := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hnull : volume ({r, r + ε} : Set ℝ) = 0 :=
    (Set.toFinite ({r, r + ε} : Set ℝ)).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs _
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs
  rcases lt_trichotomy s r with hsr | rfl | hsr
  · rw [(radialCutoff_hasDerivAt_Ioo1 hε hsr).deriv,
      indicator_of_notMem (Set.notMem_Ioo_of_le hsr.le)]
  · exact (hs.1 rfl).elim
  · rcases lt_trichotomy s (r + ε) with hsre | rfl | hsre
    · rw [(radialCutoff_hasDerivAt_Ioo2 hε hsr hsre).deriv,
        indicator_of_mem (Set.mem_Ioo.mpr ⟨hsr, hsre⟩)]
    · exact (hs.2 rfl).elim
    · rw [(radialCutoff_hasDerivAt_Ioo3 hε hsre).deriv,
        indicator_of_notMem (Set.notMem_Ioo_of_ge hsre.le)]

private lemma radialCutoff_isRadialTestFun {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    IsRadialTestFun (radialCutoff r ε) := by
  have hcont : Continuous (radialCutoff r ε) :=
    continuous_const.max (continuous_const.min (continuous_const.sub
      ((continuous_id.sub continuous_const).div_const ε)))
  have hae_deriv := radialCutoff_ae_deriv r hε
  have hint : IntegrableOn (deriv (radialCutoff r ε)) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun_ae ?_ (EventuallyEq.symm hae_deriv)
    exact ((integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator
      measurableSet_Ioo).integrableOn
  have hnull2 : volume ({r, r + ε} : Set ℝ) = 0 :=
    (Set.toFinite ({r, r + ε} : Set ℝ)).measure_zero volume
  refine ⟨hcont.continuousOn, ?_, hint, fun s hs ↦ ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [compl_mem_ae_iff.mpr hnull2] with s hs _
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs
    rcases lt_trichotomy s r with hsr | rfl | hsr
    · exact (radialCutoff_hasDerivAt_Ioo1 hε hsr).differentiableAt
    · exact (hs.1 rfl).elim
    · rcases lt_trichotomy s (r + ε) with hsre | rfl | hsre
      · exact (radialCutoff_hasDerivAt_Ioo2 hε hsr hsre).differentiableAt
      · exact (hs.2 rfl).elim
      · exact (radialCutoff_hasDerivAt_Ioo3 hε hsre).differentiableAt
  · have hint_Icc : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable (deriv (radialCutoff r ε)) volume a b :=
      fun a b ha hab ↦ intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.mpr
        (hint.mono_set fun _ hx ↦ lt_of_le_of_lt ha hx.1)
    have hsub1 : ∀ a b : ℝ, a ≤ b → b ≤ r →
        ∫ t in a..b, deriv (radialCutoff r ε) t = radialCutoff r ε b - radialCutoff r ε a := by
      intro a b hab hbr
      rw [radialCutoff_of_le hε (hab.trans hbr), radialCutoff_of_le hε hbr, sub_self]
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      have hnr : volume ({r} : Set ℝ) = 0 := (Set.toFinite ({r} : Set ℝ)).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnr] with t ht hmem
      rw [uIoc_of_le hab] at hmem
      exact (radialCutoff_hasDerivAt_Ioo1 hε (lt_of_le_of_ne (hmem.2.trans hbr) ht)).deriv
    have hsub2 : ∀ a b : ℝ, r ≤ a → a ≤ b → b ≤ r + ε →
        ∫ t in a..b, deriv (radialCutoff r ε) t = radialCutoff r ε b - radialCutoff r ε a := by
      intro a b hra hab hbre
      rw [radialCutoff_of_mem_Icc hε (hra.trans hab) hbre,
        radialCutoff_of_mem_Icc hε hra (hab.trans hbre)]
      have hcongr : ∫ t in a..b, deriv (radialCutoff r ε) t = ∫ _ in a..b, (-ε⁻¹) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr hnull2] with t ht hmem
        rw [uIoc_of_le hab] at hmem
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at ht
        exact (radialCutoff_hasDerivAt_Ioo2 hε (lt_of_le_of_ne (hra.trans hmem.1.le) (Ne.symm ht.1))
          (lt_of_le_of_ne (hmem.2.trans hbre) ht.2)).deriv
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring
    have hsub3 : ∀ a b : ℝ, r + ε ≤ a → a ≤ b →
        ∫ t in a..b, deriv (radialCutoff r ε) t = radialCutoff r ε b - radialCutoff r ε a := by
      intro a b hrea hab
      rw [radialCutoff_of_ge hε (hrea.trans hab), radialCutoff_of_ge hε hrea, sub_self]
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      have hnre : volume ({r + ε} : Set ℝ) = 0 :=
        (Set.toFinite ({r + ε} : Set ℝ)).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnre] with t ht hmem
      rw [uIoc_of_le hab] at hmem
      exact (radialCutoff_hasDerivAt_Ioo3 hε
        (lt_of_le_of_ne (hrea.trans hmem.1.le) (Ne.symm ht))).deriv
    symm
    rcases le_total s r with hsr | hrs
    · exact hsub1 0 s hs hsr
    · rcases le_total s (r + ε) with hsre | hres
      · rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_Icc 0 r le_rfl hr) (hint_Icc r s hr hrs),
          hsub1 0 r hr le_rfl, hsub2 r s le_rfl hrs hsre]
        ring
      · have hre0 : 0 ≤ r + ε := by linarith
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (hint_Icc 0 (r + ε) le_rfl hre0) (hint_Icc (r + ε) s hre0 hres),
          ← intervalIntegral.integral_add_adjacent_intervals
            (hint_Icc 0 r le_rfl hr) (hint_Icc r (r + ε) hr (by linarith)),
          hsub1 0 r hr le_rfl, hsub2 r (r + ε) le_rfl (by linarith) le_rfl,
          hsub3 (r + ε) s le_rfl hres]
        ring

private lemma radialCutoff_radialTV {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    radialTV (radialCutoff r ε) = 1 := by
  have hae : (fun s ↦ |deriv (radialCutoff r ε) s|) =ᵐ[volume.restrict (Ioi 0)]
      (Ioo r (r + ε)).indicator (fun _ ↦ ε⁻¹) := by
    filter_upwards [radialCutoff_ae_deriv r hε] with s hs
    rw [hs]
    by_cases hmem : s ∈ Ioo r (r + ε)
    · simp [hmem, abs_of_pos (inv_pos.mpr hε)]
    · simp [hmem]
  have hsub : Ioo r (r + ε) ⊆ Ioi (0 : ℝ) := fun s hs ↦ lt_of_le_of_lt hr hs.1
  rw [radialTV_def, integral_congr_ae hae, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset hsub, setIntegral_const, Measure.real_def,
    Real.volume_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal hε.le, smul_eq_mul,
    mul_inv_cancel₀ hε.ne']

private lemma integrableOn_Ici_of_isRadialTestFun {g : Measure ℝ} [IsProbabilityMeasure g]
    {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) :
    IntegrableOn φ (Ici 0) g := by
  refine Integrable.mono' (integrable_const (|φ 0| + radialTV φ))
    (hφ.1.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem (μ := g) measurableSet_Ici] with s hs
  rw [Real.norm_eq_abs]
  exact hφ.abs_le_const hs

private lemma setIntegral_Ici_radialCutoff_tendsto (g : Measure ℝ) [IsProbabilityMeasure g]
    {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ ↦ ∫ s in Ici 0, radialCutoff r (1 / ((n : ℝ) + 1)) s ∂g)
      atTop (𝓝 (g (Icc 0 r)).toReal) := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hlower : ∀ n : ℕ, (g (Icc 0 r)).toReal ≤ ∫ s in Ici 0, radialCutoff r (ε n) s ∂g := by
    intro n
    have hint : IntegrableOn (radialCutoff r (ε n)) (Ici 0) g :=
      integrableOn_Ici_of_isRadialTestFun (radialCutoff_isRadialTestFun hr (hε_pos n))
    have h1 : ∫ s in Ici 0, (Icc 0 r).indicator (fun _ ↦ (1 : ℝ)) s ∂g ≤
        ∫ s in Ici 0, radialCutoff r (ε n) s ∂g := by
      refine integral_mono_ae
        ((integrableOn_const (hs := measure_ne_top g _)).integrable_indicator
          measurableSet_Icc).integrableOn hint ?_
      filter_upwards [ae_restrict_mem (μ := g) measurableSet_Ici] with s hs
      by_cases hsr : s ≤ r
      · simp [Set.mem_Icc.mpr ⟨hs, hsr⟩, radialCutoff_of_le (hε_pos n) hsr]
      · have hnot : s ∉ Icc (0 : ℝ) r := fun h ↦ hsr h.2
        simp [hnot, radialCutoff_nonneg r (ε n) s]
    rw [integral_indicator measurableSet_Icc,
      Measure.restrict_restrict_of_subset Icc_subset_Ici_self,
      setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] at h1
    exact h1
  have hupper : ∀ n : ℕ, ∫ s in Ici 0, radialCutoff r (ε n) s ∂g ≤
      (g (Icc 0 (r + ε n))).toReal := by
    intro n
    have hint : IntegrableOn (radialCutoff r (ε n)) (Ici 0) g :=
      integrableOn_Ici_of_isRadialTestFun (radialCutoff_isRadialTestFun hr (hε_pos n))
    have h1 : ∫ s in Ici 0, radialCutoff r (ε n) s ∂g ≤
        ∫ s in Ici 0, (Icc 0 (r + ε n)).indicator (fun _ ↦ (1 : ℝ)) s ∂g := by
      refine integral_mono_ae hint
        ((integrableOn_const (hs := measure_ne_top g _)).integrable_indicator
          measurableSet_Icc).integrableOn ?_
      filter_upwards [ae_restrict_mem (μ := g) measurableSet_Ici] with s hs
      by_cases hsr : s ≤ r + ε n
      · simp [Set.mem_Icc.mpr ⟨hs, hsr⟩, radialCutoff_le_one r (ε n) s]
      · have hnot : s ∉ Icc (0 : ℝ) (r + ε n) := fun h ↦ hsr h.2
        simp [hnot, radialCutoff_of_ge (hε_pos n) (not_le.mp hsr).le]
    rw [integral_indicator measurableSet_Icc,
      Measure.restrict_restrict_of_subset Icc_subset_Ici_self,
      setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] at h1
    exact h1
  have hanti : Antitone (fun n : ℕ ↦ Icc (0 : ℝ) (r + ε n)) := by
    intro m n hmn
    refine Icc_subset_Icc_right ?_
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have : ε n ≤ ε m := one_div_le_one_div_of_le (by positivity) hmn'
    linarith
  have hinter : (⋂ n : ℕ, Icc (0 : ℝ) (r + ε n)) = Icc 0 r := by
    ext s
    simp only [mem_iInter, Set.mem_Icc]
    refine ⟨fun h ↦ ⟨(h 0).1, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩, fun h n ↦ ⟨h.1, ?_⟩⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      have hn' : ε n < δ := by simpa [ε, Nat.cast_add, Nat.cast_one] using hn
      linarith [(h n).2]
    · linarith [h.2, hε_pos n]
  have htmeas : Tendsto (fun n : ℕ ↦ (g (Icc 0 (r + ε n))).toReal) atTop
      (𝓝 (g (Icc 0 r)).toReal) := by
    rw [← hinter]
    exact (ENNReal.tendsto_toReal (measure_ne_top g _)).comp
      (tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Icc.nullMeasurableSet) hanti
        ⟨0, measure_ne_top g _⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htmeas hlower hupper

private lemma countable_measure_singleton_ne_zero (g : Measure ℝ) [IsFiniteMeasure g] :
    {r : ℝ | g {r} ≠ 0}.Countable := by
  have heq : {r : ℝ | g {r} ≠ 0} = ⋃ n : ℕ, {r : ℝ | ((n : ℝ≥0∞) + 1)⁻¹ ≤ g {r}} := by
    ext r
    simp only [Set.mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hr
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr
      refine ⟨n, hn.le.trans' ?_⟩
      gcongr
      norm_cast
      omega
    · rintro ⟨n, hn⟩ h0
      rw [h0] at hn
      exact absurd hn (not_le.mpr (ENNReal.inv_pos.mpr (by simp)))
  rw [heq]
  refine countable_iUnion fun n ↦ Set.Finite.countable ?_
  by_contra hinf
  have hnotfin : ¬ Set.Finite {r : ℝ | ((n : ℝ≥0∞) + 1)⁻¹ ≤ g {r}} := hinf
  obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hnotfin
    ((n + 1) * (⌊(g univ).toReal⌋₊ + 1) + 1)
  have hsum_le : ∑ r ∈ s, g {r} ≤ g univ := by
    rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
      (fun _ _ ↦ measurableSet_singleton _)]
    exact measure_mono (subset_univ _)
  have hsum_ge : (s.card : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ ≤ ∑ r ∈ s, g {r} := by
    calc (s.card : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹
        = ∑ _ ∈ s, ((n : ℝ≥0∞) + 1)⁻¹ := by simp
      _ ≤ ∑ r ∈ s, g {r} := Finset.sum_le_sum fun r hr ↦ hs_sub hr
  have htoReal := ENNReal.toReal_mono (measure_ne_top g univ) (hsum_ge.trans hsum_le)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, hs_card, ENNReal.toReal_inv,
    ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_one] at htoReal
  have hfloor : (g univ).toReal < (⌊(g univ).toReal⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one _
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [mul_inv_le_iff₀ hpos] at htoReal
  push_cast at htoReal
  nlinarith

private lemma setIntegral_Ici_sub_eq_ibp {g₁ g₂ : Measure ℝ}
    [IsProbabilityMeasure g₁] [IsProbabilityMeasure g₂]
    (hg₁ : g₁ (Ici 0)ᶜ = 0) (hg₂ : g₂ (Ici 0)ᶜ = 0)
    {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) :
    ∫ s in Ici 0, φ s ∂g₁ - ∫ s in Ici 0, φ s ∂g₂ =
      -∫ r in Ioi (0 : ℝ), deriv φ r * ((g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal) := by
  have hid (g : Measure ℝ) [IsProbabilityMeasure g] (hg : g (Ici 0)ᶜ = 0) :
      ∫ s in Ici 0, φ s ∂g - φ 0 = ∫ r in Ioi (0 : ℝ), deriv φ r * (g (Ici r)).toReal := by
    have hrest : g.restrict (Ici 0) = g := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hg)
    rw [hrest]
    have hint_φ : Integrable φ g := by
      rw [← hrest]
      exact integrableOn_Ici_of_isRadialTestFun hφ
    have hsub_int : ∫ s, (φ s - φ 0) ∂g = ∫ s, φ s ∂g - φ 0 := by
      rw [integral_sub hint_φ (integrable_const (φ 0)), integral_const, probReal_univ, one_smul]
    rw [← hsub_int]
    have hae_eq : (fun s ↦ φ s - φ 0) =ᵐ[g]
        fun s ↦ ∫ r in Ioi (0 : ℝ), (Iic s).indicator (deriv φ) r := by
      filter_upwards [ae_iff.mpr hg] with s hs
      rw [hφ.2.2.2 s hs, intervalIntegral.integral_of_le hs]
      conv_lhs => rw [← integral_indicator measurableSet_Ioc]
      conv_rhs => rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      by_cases hr0 : 0 < r <;> by_cases hrs : r ≤ s <;>
        simp [Set.mem_Ioc, Set.mem_Iic, hr0, hrs]
    rw [integral_congr_ae hae_eq]
    let F : ℝ × ℝ → ℝ := fun p ↦ (Iic p.1).indicator (deriv φ) p.2
    have hF_meas : AEStronglyMeasurable F (g.prod (volume.restrict (Ioi 0))) :=
      (hφ.2.2.1.aestronglyMeasurable.comp_snd).indicator
        (measurableSet_le measurable_snd measurable_fst)
    have hF_int : Integrable F (g.prod (volume.restrict (Ioi 0))) := by
      refine Integrable.mono (hφ.2.2.1.integrable.comp_snd (μ := g)) hF_meas ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hp : p.2 ≤ p.1 <;> simp [F, Set.mem_Iic, hp]
    rw [integral_integral_swap hF_int]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    have hind : (fun s ↦ (Iic s).indicator (deriv φ) r) =
        (Ici r).indicator (fun _ ↦ deriv φ r) := by
      ext s
      by_cases hrs : r ≤ s <;> simp [Set.mem_Iic, Set.mem_Ici, hrs]
    change ∫ s, (Iic s).indicator (deriv φ) r ∂g = deriv φ r * (g (Ici r)).toReal
    rw [hind, integral_indicator measurableSet_Ici, setIntegral_const, Measure.real_def,
      smul_eq_mul, mul_comm]
  have hint_Ici (g : Measure ℝ) [IsProbabilityMeasure g] :
      Integrable (fun r ↦ deriv φ r * (g (Ici r)).toReal) (volume.restrict (Ioi 0)) := by
    have hanti : Antitone (fun r : ℝ ↦ (g (Ici r)).toReal) := fun a b hab ↦
      ENNReal.toReal_mono (measure_ne_top g _) (measure_mono (Ici_subset_Ici.mpr hab))
    refine (hφ.2.2.1.bdd_mul (c := 1) hanti.measurable.aestronglyMeasurable
      (ae_of_all _ fun r ↦ ?_)).congr (ae_of_all _ fun r ↦ mul_comm _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (measure_ne_top g _) (measure_mono (subset_univ (Ici r)))).trans
      (by simp)
  have hdiff : ∫ s in Ici 0, φ s ∂g₁ - ∫ s in Ici 0, φ s ∂g₂ =
      ∫ r in Ioi (0 : ℝ), deriv φ r * ((g₁ (Ici r)).toReal - (g₂ (Ici r)).toReal) := by
    rw [← sub_sub_sub_cancel_right (∫ s in Ici 0, φ s ∂g₁) (∫ s in Ici 0, φ s ∂g₂) (φ 0),
      hid g₁ hg₁, hid g₂ hg₂, ← integral_sub (hint_Ici g₁) (hint_Ici g₂)]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    ring
  rw [hdiff, ← integral_neg]
  refine integral_congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  have hnull : volume ({r : ℝ | g₁ {r} ≠ 0} ∪ {r : ℝ | g₂ {r} ≠ 0}) = 0 :=
    ((countable_measure_singleton_ne_zero g₁).union
      (countable_measure_singleton_ne_zero g₂)).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with r hr _
  simp only [mem_compl_iff, mem_union, Set.mem_ofPred_eq, not_or, not_not] at hr
  have hdecomp (g : Measure ℝ) [IsProbabilityMeasure g] (hg0 : g (Ici 0)ᶜ = 0) (hgr : g {r} = 0) :
      (g (Ici r)).toReal = 1 - (g (Icc 0 r)).toReal := by
    have hdisj : Disjoint (Iio r) (Ici r) :=
      disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx2 hx1
    have hu : (g (Iio r)).toReal + (g (Ici r)).toReal = 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top g _) (measure_ne_top g _),
        ← measure_union hdisj measurableSet_Ici, Iio_union_Ici,
        measure_univ, ENNReal.toReal_one]
    have hcc : g (Icc 0 r) = g (Iio r) := by
      have hdiff1 : g (Icc 0 r \ Iio r) = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) hgr
        rw [Set.mem_sdiff, Set.mem_Icc, Set.mem_Iio, not_lt] at hx
        exact mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2)
      have hdiff2 : g (Iio r \ Icc 0 r) = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) hg0
        rw [Set.mem_sdiff, Set.mem_Iio, Set.mem_Icc, not_and_or, not_le, not_le] at hx
        simp only [mem_compl_iff, Set.mem_Ici, not_le]
        rcases hx.2 with hx0 | hxr
        · exact hx0
        · exact (lt_asymm hx.1 hxr).elim
      exact measure_congr (ae_eq_set.mpr ⟨hdiff1, hdiff2⟩)
    rw [hcc]
    linarith
  rw [hdecomp g₁ hg₁ hr.1, hdecomp g₂ hg₂ hr.2]
  ring

private lemma abs_Icc_sub_Icc_le_one (g₁ g₂ : Measure ℝ)
    [IsProbabilityMeasure g₁] [IsProbabilityMeasure g₂] (r : ℝ) :
    |(g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal| ≤ 1 := by
  have h1 : 0 ≤ (g₁ (Icc 0 r)).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ (g₂ (Icc 0 r)).toReal := ENNReal.toReal_nonneg
  have h1u : (g₁ (Icc 0 r)).toReal ≤ 1 :=
    (ENNReal.toReal_mono (measure_ne_top g₁ _) (measure_mono (subset_univ _))).trans (by simp)
  have h2u : (g₂ (Icc 0 r)).toReal ≤ 1 :=
    (ENNReal.toReal_mono (measure_ne_top g₂ _) (measure_mono (subset_univ _))).trans (by simp)
  rw [abs_le]
  constructor <;> linarith

private lemma abs_setIntegral_Ici_sub_le {g₁ g₂ : Measure ℝ}
    [IsProbabilityMeasure g₁] [IsProbabilityMeasure g₂]
    (hg₁ : g₁ (Ici 0)ᶜ = 0) (hg₂ : g₂ (Ici 0)ᶜ = 0) {D : ℝ}
    (hD : ∀ r : ℝ, 0 ≤ r → |(g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal| ≤ D)
    {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) :
    |∫ s in Ici 0, φ s ∂g₁ - ∫ s in Ici 0, φ s ∂g₂| ≤ D * radialTV φ := by
  rw [setIntegral_Ici_sub_eq_ibp hg₁ hg₂ hφ, abs_neg]
  have hm1 : Monotone (fun r : ℝ ↦ (g₁ (Icc 0 r)).toReal) := fun a b hab ↦
    ENNReal.toReal_mono (measure_ne_top g₁ _) (measure_mono (Icc_subset_Icc_right hab))
  have hm2 : Monotone (fun r : ℝ ↦ (g₂ (Icc 0 r)).toReal) := fun a b hab ↦
    ENNReal.toReal_mono (measure_ne_top g₂ _) (measure_mono (Icc_subset_Icc_right hab))
  have hint_prod : Integrable (fun r ↦ deriv φ r *
      ((g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal)) (volume.restrict (Ioi 0)) := by
    refine (hφ.2.2.1.bdd_mul (c := 1)
      (hm1.measurable.aestronglyMeasurable.sub hm2.measurable.aestronglyMeasurable)
      (ae_of_all _ fun r ↦ ?_)).congr (ae_of_all _ fun r ↦ mul_comm _ _)
    rw [Real.norm_eq_abs]
    exact abs_Icc_sub_Icc_le_one g₁ g₂ r
  calc |∫ r in Ioi (0 : ℝ), deriv φ r * ((g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal)|
      ≤ ∫ r in Ioi (0 : ℝ), |deriv φ r * ((g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun r ↦ deriv φ r * ((g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal))
    _ ≤ ∫ r in Ioi (0 : ℝ), |deriv φ r| * D := by
        refine integral_mono_ae ?_ (hφ.2.2.1.norm.mul_const D) ?_
        · simpa only [Real.norm_eq_abs] using hint_prod.norm
        · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
          filter_upwards with r hr
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hD r hr.le) (abs_nonneg _)
    _ = D * radialTV φ := by rw [integral_mul_const, radialTV_def, mul_comm]

private lemma bddAbove_radial_Ici (g₁ g₂ : Measure ℝ)
    [IsProbabilityMeasure g₁] [IsProbabilityMeasure g₂]
    (hg₁ : g₁ (Ici 0)ᶜ = 0) (hg₂ : g₂ (Ici 0)ᶜ = 0) :
    BddAbove (range fun φ : ℝ → ℝ ↦
      ⨆ (_ : IsRadialTestFun φ) (_ : radialTV φ ≤ 1),
        |∫ s in Ici (0 : ℝ), φ s ∂g₁ - ∫ s in Ici (0 : ℝ), φ s ∂g₂|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨φ, rfl⟩
  by_cases hφ : IsRadialTestFun φ
  · simp only [ciSup_pos hφ]
    by_cases htv : radialTV φ ≤ 1
    · simp only [ciSup_pos htv]
      refine (abs_setIntegral_Ici_sub_le hg₁ hg₂
        (fun r _ ↦ abs_Icc_sub_Icc_le_one g₁ g₂ r) hφ).trans ?_
      simpa only [one_mul] using htv
    · simp only [ciSup_neg htv, Real.sSup_empty]; exact zero_le_one
  · simp only [ciSup_neg hφ, Real.sSup_empty]; exact zero_le_one

private lemma bddAbove_Icc_zero_sub (g₁ g₂ : Measure ℝ)
    [IsProbabilityMeasure g₁] [IsProbabilityMeasure g₂] :
    BddAbove (range fun r : ℝ ↦
      ⨆ (_ : 0 ≤ r), |(g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨r, rfl⟩
  by_cases hr : 0 ≤ r
  · simp only [ciSup_pos hr]; exact abs_Icc_sub_Icc_le_one g₁ g₂ r
  · simp only [ciSup_neg hr, Real.sSup_empty]; exact zero_le_one

/-- **Lemma 2.1 (``, ``)**: on `[0, ∞)`, the supremum over
`r ≥ 0` of `|g₁([0, r]) - g₂([0, r])|` equals the supremum of `|∫ φ d(g₁ - g₂)|` over radial
test functions `φ` with `radialTV φ ≤ 1`. -/
theorem radialDiscrepancy_eq_iSup (g₁ g₂ : Measure ℝ)
    [IsProbabilityMeasure g₁] [IsProbabilityMeasure g₂]
    (hg₁ : g₁ (Ici 0)ᶜ = 0) (hg₂ : g₂ (Ici 0)ᶜ = 0) :
    (⨆ (r : ℝ) (_ : 0 ≤ r), |(g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal|) =
      ⨆ (φ : ℝ → ℝ) (_ : IsRadialTestFun φ) (_ : radialTV φ ≤ 1),
        |∫ s in Ici (0 : ℝ), φ s ∂g₁ - ∫ s in Ici (0 : ℝ), φ s ∂g₂| := by
  let L := ⨆ (r : ℝ) (_ : 0 ≤ r), |(g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal|
  have hbddL := bddAbove_Icc_zero_sub g₁ g₂
  have hL_le (r : ℝ) (hr : 0 ≤ r) :
      |(g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal| ≤ L := by
    have h1 : |(g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal| ≤
        ⨆ (_ : 0 ≤ r), |(g₁ (Icc 0 r)).toReal - (g₂ (Icc 0 r)).toReal| := by
      simp only [ciSup_pos hr, le_rfl]
    exact h1.trans (le_ciSup hbddL r)
  have hL_nonneg : 0 ≤ L := (abs_nonneg _).trans (hL_le 0 le_rfl)
  have hbddR := bddAbove_radial_Ici g₁ g₂ hg₁ hg₂
  have h_eval_le (r : ℝ) (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
      |∫ s in Ici (0 : ℝ), radialCutoff r ε s ∂g₁ -
        ∫ s in Ici (0 : ℝ), radialCutoff r ε s ∂g₂| ≤
      ⨆ (φ : ℝ → ℝ) (_ : IsRadialTestFun φ) (_ : radialTV φ ≤ 1),
        |∫ s in Ici (0 : ℝ), φ s ∂g₁ - ∫ s in Ici (0 : ℝ), φ s ∂g₂| := by
    have h1 : |∫ s in Ici (0 : ℝ), radialCutoff r ε s ∂g₁ -
        ∫ s in Ici (0 : ℝ), radialCutoff r ε s ∂g₂| ≤
        ⨆ (_ : IsRadialTestFun (radialCutoff r ε)) (_ : radialTV (radialCutoff r ε) ≤ 1),
          |∫ s in Ici (0 : ℝ), radialCutoff r ε s ∂g₁ -
            ∫ s in Ici (0 : ℝ), radialCutoff r ε s ∂g₂| := by
      simp only [ciSup_pos (radialCutoff_isRadialTestFun hr hε),
        ciSup_pos (radialCutoff_radialTV hr hε).le, le_rfl]
    exact h1.trans (le_ciSup hbddR (radialCutoff r ε))
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun r ↦ ?_
    by_cases hr : 0 ≤ r
    · simp only [ciSup_pos hr]
      have ht := ((setIntegral_Ici_radialCutoff_tendsto g₁ hr).sub
        (setIntegral_Ici_radialCutoff_tendsto g₂ hr)).abs
      exact le_of_tendsto_of_tendsto' ht tendsto_const_nhds fun n ↦
        h_eval_le r hr (by positivity)
    · simp only [ciSup_neg hr, Real.sSup_empty]
      exact (abs_nonneg _).trans (h_eval_le 0 le_rfl zero_lt_one)
  · refine ciSup_le fun φ ↦ ?_
    by_cases hφ : IsRadialTestFun φ
    · simp only [ciSup_pos hφ]
      by_cases htv : radialTV φ ≤ 1
      · simp only [ciSup_pos htv]
        exact (abs_setIntegral_Ici_sub_le hg₁ hg₂ hL_le hφ).trans
          (mul_le_of_le_one_right hL_nonneg htv)
      · simp only [ciSup_neg htv, Real.sSup_empty]; exact hL_nonneg
    · simp only [ciSup_neg hφ, Real.sSup_empty]; exact hL_nonneg

private noncomputable def distPushforward {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] (ρ : Measure E) (x : E) : Measure ℝ :=
  ρ.map (fun y ↦ dist x y)

private lemma distPushforward_isProbabilityMeasure {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ρ : Measure E) [IsProbabilityMeasure ρ]
    (x : E) : IsProbabilityMeasure (distPushforward ρ x) := by
  have hmeas : Measurable (fun y : E ↦ dist x y) := (continuous_const.dist continuous_id).measurable
  exact ⟨by rw [distPushforward, Measure.map_apply hmeas MeasurableSet.univ]; exact measure_univ⟩

private lemma distPushforward_compl_Ici_zero {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ρ : Measure E) (x : E) :
    (distPushforward ρ x) (Ici 0)ᶜ = 0 := by
  have hmeas : Measurable (fun y : E ↦ dist x y) := (continuous_const.dist continuous_id).measurable
  rw [distPushforward, Measure.map_apply hmeas measurableSet_Ici.compl]
  have hemp : (fun y : E ↦ dist x y) ⁻¹' (Ici 0)ᶜ = ∅ := by ext y; simp [dist_nonneg]
  rw [hemp, measure_empty]

private lemma distPushforward_Icc_zero_toReal {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ρ : Measure E) (x : E) (s : ℝ) :
    ((distPushforward ρ x) (Icc 0 s)).toReal = rankMass ρ x s := by
  have hmeas : Measurable (fun y : E ↦ dist x y) := (continuous_const.dist continuous_id).measurable
  rw [distPushforward, Measure.map_apply hmeas measurableSet_Icc, rankMass_def]
  congr 2; ext y; simp [Metric.mem_closedBall, dist_comm, dist_nonneg]

private lemma setIntegral_Ici_distPushforward {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ρ : Measure E) (x : E)
    {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) :
    ∫ s in Ici (0 : ℝ), φ s ∂(distPushforward ρ x) = ∫ y, φ (dist x y) ∂ρ := by
  have hmeas : Measurable (fun y : E ↦ dist x y) := (continuous_const.dist continuous_id).measurable
  have hrest : (distPushforward ρ x).restrict (Ici 0) = distPushforward ρ x :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (distPushforward_compl_Ici_zero ρ x))
  rw [hrest, distPushforward, integral_map hmeas.aemeasurable
    (by rw [← distPushforward, ← hrest]; exact hφ.1.aestronglyMeasurable measurableSet_Ici)]

private lemma abs_integral_comp_dist_sub_le_discrepancyDist {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ρ₁ ρ₂ : Measure E)
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
    {φ : ℝ → ℝ} (hφ : IsRadialTestFun φ) (x : E) :
    |∫ y, φ (dist x y) ∂ρ₁ - ∫ y, φ (dist x y) ∂ρ₂| ≤ discrepancyDist ρ₁ ρ₂ * radialTV φ := by
  have := distPushforward_isProbabilityMeasure ρ₁ x
  have := distPushforward_isProbabilityMeasure ρ₂ x
  rw [← setIntegral_Ici_distPushforward ρ₁ x hφ, ← setIntegral_Ici_distPushforward ρ₂ x hφ]
  refine abs_setIntegral_Ici_sub_le (distPushforward_compl_Ici_zero ρ₁ x)
    (distPushforward_compl_Ici_zero ρ₂ x) (fun r hr ↦ ?_) hφ
  rw [distPushforward_Icc_zero_toReal ρ₁ x r, distPushforward_Icc_zero_toReal ρ₂ x r]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have hb (ρ : Measure E) [IsProbabilityMeasure ρ] :
        Tendsto (fun n : ℕ ↦ rankMass ρ x (1 / ((n : ℝ) + 1))) atTop (𝓝 (rankMass ρ x 0)) := by
      have hanti : Antitone (fun n : ℕ ↦ Metric.closedBall x (1 / ((n : ℝ) + 1))) := by
        intro m n hmn
        refine Metric.closedBall_subset_closedBall ?_
        have : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
        exact one_div_le_one_div_of_le (by positivity) this
      have hinter : (⋂ n : ℕ, Metric.closedBall x (1 / ((n : ℝ) + 1))) = Metric.closedBall x 0 := by
        ext y; simp only [mem_iInter, Metric.mem_closedBall]
        refine ⟨fun h ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_, fun h n ↦ ?_⟩
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
          have hn' : 1 / ((n : ℝ) + 1) < δ := by simpa [Nat.cast_add, Nat.cast_one] using hn
          linarith [h n]
        · linarith [h, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      rw [rankMass_def, ← hinter]
      exact (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp
        (tendsto_measure_iInter_atTop (fun _ ↦ Metric.isClosed_closedBall.nullMeasurableSet) hanti
          ⟨0, measure_ne_top ρ _⟩)
    exact le_of_tendsto_of_tendsto' ((hb ρ₁).sub (hb ρ₂)).abs tendsto_const_nhds fun n ↦
      abs_rankMass_sub_rankMass_le_discrepancyDist ρ₁ ρ₂ x (by positivity)
  · exact abs_rankMass_sub_rankMass_le_discrepancyDist ρ₁ ρ₂ x hrpos

/-- **Discrepancy distance via radial test functions (`main.tex:495`)**:
`discrepancyDist ρ₁ ρ₂` equals the supremum of `|∫ φ(dist x y) d(ρ₁ - ρ₂)(y)|` over radial test
functions `φ` with `radialTV φ ≤ 1` and centers `x : E`. -/
theorem discrepancyDist_eq_iSup_radial {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ρ₁ ρ₂ : Measure E)
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
    discrepancyDist ρ₁ ρ₂ =
      ⨆ (φ : ℝ → ℝ) (_ : IsRadialTestFun φ) (_ : radialTV φ ≤ 1),
        ⨆ (x : E), |∫ y, φ (dist x y) ∂ρ₁ - ∫ y, φ (dist x y) ∂ρ₂| := by
  by_cases hE : Nonempty E
  · have hD := discrepancyDist_nonneg ρ₁ ρ₂
    have hbdd_outer : BddAbove (range fun φ : ℝ → ℝ ↦
        ⨆ (_ : IsRadialTestFun φ) (_ : radialTV φ ≤ 1) (x : E),
          |∫ y, φ (dist x y) ∂ρ₁ - ∫ y, φ (dist x y) ∂ρ₂|) := by
      refine ⟨discrepancyDist ρ₁ ρ₂, ?_⟩
      rintro _ ⟨φ, rfl⟩
      by_cases hφ : IsRadialTestFun φ
      · simp only [ciSup_pos hφ]
        by_cases htv : radialTV φ ≤ 1
        · simp only [ciSup_pos htv]
          refine ciSup_le fun x ↦
            (abs_integral_comp_dist_sub_le_discrepancyDist ρ₁ ρ₂ hφ x).trans ?_
          exact mul_le_of_le_one_right hD htv
        · simp only [ciSup_neg htv, Real.sSup_empty]; exact hD
      · simp only [ciSup_neg hφ, Real.sSup_empty]; exact hD
    refine le_antisymm ?_ ?_
    · rw [discrepancyDist_def]
      refine ciSup_le fun x ↦ ?_
      have := distPushforward_isProbabilityMeasure ρ₁ x
      have := distPushforward_isProbabilityMeasure ρ₂ x
      have hbddL := bddAbove_Icc_zero_sub (distPushforward ρ₁ x) (distPushforward ρ₂ x)
      have h1 : (⨆ (r : ℝ) (_ : 0 < r), |rankMass ρ₁ x r - rankMass ρ₂ x r|) ≤
          ⨆ (r : ℝ) (_ : 0 ≤ r),
            |((distPushforward ρ₁ x) (Icc 0 r)).toReal -
              ((distPushforward ρ₂ x) (Icc 0 r)).toReal| := by
        refine ciSup_le fun r ↦ ?_
        by_cases hr : 0 < r
        · simp only [ciSup_pos hr, ← distPushforward_Icc_zero_toReal]
          have hle : |((distPushforward ρ₁ x) (Icc 0 r)).toReal -
              ((distPushforward ρ₂ x) (Icc 0 r)).toReal| ≤
              ⨆ (_ : 0 ≤ r), |((distPushforward ρ₁ x) (Icc 0 r)).toReal -
                ((distPushforward ρ₂ x) (Icc 0 r)).toReal| := by
            simp only [ciSup_pos hr.le, le_rfl]
          exact hle.trans (le_ciSup hbddL r)
        · simp only [ciSup_neg hr, Real.sSup_empty]
          have h0 : |((distPushforward ρ₁ x) (Icc 0 0)).toReal -
              ((distPushforward ρ₂ x) (Icc 0 0)).toReal| ≤
              ⨆ (_ : (0 : ℝ) ≤ 0), |((distPushforward ρ₁ x) (Icc 0 0)).toReal -
                ((distPushforward ρ₂ x) (Icc 0 0)).toReal| := by
            rw [ciSup_pos (le_rfl : (0 : ℝ) ≤ 0)]
          exact (abs_nonneg _).trans (h0.trans (le_ciSup hbddL 0))
      rw [radialDiscrepancy_eq_iSup (distPushforward ρ₁ x) (distPushforward ρ₂ x)
        (distPushforward_compl_Ici_zero ρ₁ x) (distPushforward_compl_Ici_zero ρ₂ x)] at h1
      have h_zero_le : 0 ≤ ⨆ (φ : ℝ → ℝ) (_ : IsRadialTestFun φ) (_ : radialTV φ ≤ 1) (x' : E),
          |∫ y, φ (dist x' y) ∂ρ₁ - ∫ y, φ (dist x' y) ∂ρ₂| := by
        have h0 : |∫ y, radialCutoff 0 1 (dist x y) ∂ρ₁ -
            ∫ y, radialCutoff 0 1 (dist x y) ∂ρ₂| ≤
            ⨆ (_ : IsRadialTestFun (radialCutoff 0 1))
              (_ : radialTV (radialCutoff 0 1) ≤ 1) (x' : E),
              |∫ y, radialCutoff 0 1 (dist x' y) ∂ρ₁ -
                ∫ y, radialCutoff 0 1 (dist x' y) ∂ρ₂| := by
          simp only [ciSup_pos (radialCutoff_isRadialTestFun le_rfl zero_lt_one),
            ciSup_pos (radialCutoff_radialTV le_rfl zero_lt_one).le]
          exact le_ciSup ⟨discrepancyDist ρ₁ ρ₂, by
            rintro _ ⟨x', rfl⟩
            exact (abs_integral_comp_dist_sub_le_discrepancyDist ρ₁ ρ₂
              (radialCutoff_isRadialTestFun le_rfl zero_lt_one) x').trans
              (mul_le_of_le_one_right hD (radialCutoff_radialTV le_rfl zero_lt_one).le)⟩ x
        exact (abs_nonneg _).trans (h0.trans (le_ciSup hbdd_outer (radialCutoff 0 1)))
      refine h1.trans (ciSup_le fun φ ↦ ?_)
      by_cases hφ : IsRadialTestFun φ
      · simp only [ciSup_pos hφ]
        by_cases htv : radialTV φ ≤ 1
        · simp only [ciSup_pos htv]
          rw [setIntegral_Ici_distPushforward ρ₁ x hφ, setIntegral_Ici_distPushforward ρ₂ x hφ]
          have hbdd_x : BddAbove (range fun x' : E ↦
              |∫ y, φ (dist x' y) ∂ρ₁ - ∫ y, φ (dist x' y) ∂ρ₂|) :=
            ⟨discrepancyDist ρ₁ ρ₂, by
              rintro _ ⟨x', rfl⟩
              exact (abs_integral_comp_dist_sub_le_discrepancyDist ρ₁ ρ₂ hφ x').trans
                (mul_le_of_le_one_right hD htv)⟩
          have h2 : |∫ y, φ (dist x y) ∂ρ₁ - ∫ y, φ (dist x y) ∂ρ₂| ≤
              ⨆ (_ : IsRadialTestFun φ) (_ : radialTV φ ≤ 1) (x' : E),
                |∫ y, φ (dist x' y) ∂ρ₁ - ∫ y, φ (dist x' y) ∂ρ₂| := by
            simp only [ciSup_pos hφ, ciSup_pos htv]
            exact le_ciSup hbdd_x x
          exact h2.trans (le_ciSup hbdd_outer φ)
        · simp only [ciSup_neg htv, Real.sSup_empty]; exact h_zero_le
      · simp only [ciSup_neg hφ, Real.sSup_empty]; exact h_zero_le
    · refine ciSup_le fun φ ↦ ?_
      by_cases hφ : IsRadialTestFun φ
      · simp only [ciSup_pos hφ]
        by_cases htv : radialTV φ ≤ 1
        · simp only [ciSup_pos htv]
          refine ciSup_le fun x ↦
            (abs_integral_comp_dist_sub_le_discrepancyDist ρ₁ ρ₂ hφ x).trans ?_
          exact mul_le_of_le_one_right hD htv
        · simp only [ciSup_neg htv, Real.sSup_empty]; exact hD
      · simp only [ciSup_neg hφ, Real.sSup_empty]; exact hD
  · have : IsEmpty E := not_nonempty_iff.mp hE
    simp [discrepancyDist_def]

end RadialTestSpace

end Papers.arxiv_2110_08099
