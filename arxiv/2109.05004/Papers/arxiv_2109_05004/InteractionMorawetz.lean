module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Moini,
   "Kinetic interaction Morawetz and concentration estimates",
   arXiv:2109.05004 (v1), https://arxiv.org/abs/2109.05004.
   Original paper copyright (c) 2021 Nima Moini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2109_05004.BlindCone
public import Papers.arxiv_2109_05004.Mesoscopic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2109_05004.InteractionMorawetzBulk
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Kinetic Interaction Morawetz Estimate

Formalization of Section 2 of `main.tex` (`arXiv:2109.05004v1`) on
`EuclideanSpace ℝ (Fin n)` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2109_05004.twoParticleLocalizedAngularMomentum`,
  `Papers.arxiv_2109_05004.twoParticleLocalizedAngularMomentum_def`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.integrable_twoParticleLocalizedAngularMomentum`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.abs_twoParticleLocalizedAngularMomentum_le`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.twoParticleLocalizedAngularMomentum_lt`:
  two-particle localized angular momentum `A_L(t)` (Definition 2.1), phase-space integrability,
  and uniform time-independent bounds `|A_L(t)| ≤ (M(0) + E(0))²` and `A_L(t) < (M(0) + E(0))²`
  for `M(0) > 0` (unnumbered Remark / Eq. (2.1)).
* `Papers.arxiv_2109_05004.morawetzComplementIntegral`,
  `Papers.arxiv_2109_05004.morawetzComplementIntegral_def`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.integrableOn_morawetzComplementIntegral`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.morawetzComplementIntegral_lt`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.morawetzComplementIntegral_lt_of_pos`:
  blind-cone complement two-particle relative kinetic energy integral, integrability on `(0, ∞)`,
  and sharp bounds `< (M(0) + E(0))² + 1` (and `< (M(0) + E(0))²` for `M(0) > 0`, Equation (2.4)).
* `Papers.arxiv_2109_05004.interactionMorawetzConstant`,
  `Papers.arxiv_2109_05004.interactionMorawetzConstant_def`,
  `Papers.arxiv_2109_05004.interactionMorawetzConstant_pos`,
  `Papers.arxiv_2109_05004.interactionMorawetzBallIntegral`,
  `Papers.arxiv_2109_05004.interactionMorawetzBallIntegral_def`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.integrableOn_interactionMorawetz`,
  `Papers.arxiv_2109_05004.IsMesoscopicSolution.interaction_morawetz_estimate`:
  the kinetic interaction Morawetz estimate `R⁻¹ ∫₀^∞ ∬_{‖x - x₀‖ < R} f(x, ξ, t) f(x₀, ξ₀, t)
  ‖ξ - ξ₀‖² dq dt < W(M(0), E(0))` for any dimension `n` and `R > 0` (Theorem 2.1).

## Source correspondence

* `main.tex` (`arXiv:2109.05004v1`):
  - Section 2, Definition 2.1 (lines 154–158):
    `Papers.arxiv_2109_05004.twoParticleLocalizedAngularMomentum`.
  - Section 2, unnumbered Remark / Eq. (2.1) (lines 159–165):
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.abs_twoParticleLocalizedAngularMomentum_le`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.twoParticleLocalizedAngularMomentum_lt`.
  - Section 2, Equation (2.4) (lines 213–217):
    `Papers.arxiv_2109_05004.morawetzComplementIntegral`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.integrableOn_morawetzComplementIntegral`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.morawetzComplementIntegral_lt`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.morawetzComplementIntegral_lt_of_pos`.
  - Section 2, Theorem 2.1 (lines 167–249):
    `Papers.arxiv_2109_05004.interactionMorawetzConstant`,
    `Papers.arxiv_2109_05004.interactionMorawetzBallIntegral`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.integrableOn_interactionMorawetz`,
    `Papers.arxiv_2109_05004.IsMesoscopicSolution.interaction_morawetz_estimate`.
-/

public section

open Filter MeasureTheory

namespace Papers.arxiv_2109_05004

private abbrev RVec (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Phase (n : ℕ) := RVec n × RVec n
private abbrev TwoPhase (n : ℕ) := Phase n × Phase n
private abbrev KOp (n : ℕ) := (RVec n → RVec n → ℝ → ℝ) → RVec n → RVec n → ℝ → ℝ
private noncomputable abbrev ProdIoc (n : ℕ) (T : ℝ) : Measure (TwoPhase n × ℝ) :=
  volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))
private noncomputable abbrev ProdIoi (n : ℕ) : Measure (TwoPhase n × ℝ) :=
  volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))
private noncomputable abbrev MassEnergy {n : ℕ} (f : RVec n → RVec n → ℝ → ℝ) : ℝ :=
  totalMass f 0 + totalEnergy f 0

/-! ### Two-particle localized angular momentum and uniform bounds -/

section LocalizedAngularMomentum

/-- Two-particle localized angular momentum `A_L(t)` at time `t` (Definition 2.1), integrating
`f(x, ξ, t) f(x₀, ξ₀, t) ⟪‖x - x₀‖⁻¹ • (x - x₀), ξ - ξ₀⟫` over `q = ((x₀, ξ₀), (x, ξ))`. -/
@[expose] noncomputable def twoParticleLocalizedAngularMomentum {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
    f q.2.1 q.2.2 t * f q.1.1 q.1.2 t *
      inner ℝ (‖q.2.1 - q.1.1‖⁻¹ • (q.2.1 - q.1.1)) (q.2.2 - q.1.2)

/-- Unfolding identity for `twoParticleLocalizedAngularMomentum`. -/
theorem twoParticleLocalizedAngularMomentum_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t : ℝ) :
    twoParticleLocalizedAngularMomentum f t =
      ∫ q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        f q.2.1 q.2.2 t * f q.1.1 q.1.2 t *
          inner ℝ (‖q.2.1 - q.1.1‖⁻¹ • (q.2.1 - q.1.1)) (q.2.2 - q.1.2) :=
  rfl

private lemma abs_inner_unit_le_norm {n : ℕ} (u w : RVec n) :
    |inner ℝ (‖u‖⁻¹ • u) w| ≤ ‖w‖ := by
  have h_unit : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u))]
    by_cases hu : ‖u‖ = 0 <;> simp [hu]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_right h_unit (norm_nonneg w)).trans_eq (one_mul _))

private lemma norm_sub_le_one_add_sq_mul {n : ℕ} (ξ ξ₀ : RVec n) :
    ‖ξ - ξ₀‖ + 1 / 2 ≤ (1 + ‖ξ‖ ^ 2) * (1 + ‖ξ₀‖ ^ 2) := by
  have := norm_sub_le ξ ξ₀
  nlinarith [sq_nonneg (‖ξ‖ - 1 / 2), sq_nonneg (‖ξ₀‖ - 1 / 2),
    mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖ξ₀‖)]

private lemma norm_sub_sq_le_two_mul_one_add_sq {n : ℕ} (ξ ξ₀ : RVec n) :
    ‖ξ - ξ₀‖ ^ 2 ≤ 2 * ((1 + ‖ξ‖ ^ 2) * (1 + ‖ξ₀‖ ^ 2)) := by
  have : ‖ξ - ξ₀‖ ^ 2 ≤ (‖ξ‖ + ‖ξ₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ξ ξ₀) 2
  nlinarith [sq_nonneg (‖ξ‖ - ‖ξ₀‖), mul_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖ξ₀‖)]

private lemma integrable_twoPhase_prod {n : ℕ} {g₁ g₂ : Phase n → ℝ}
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) :
    Integrable (fun q : TwoPhase n ↦ g₁ q.2 * g₂ q.1) volume :=
  ((Measure.measurePreserving_swap (μ := (volume : Measure (Phase n)))
    (ν := (volume : Measure (Phase n)))).integrable_comp_emb
    (Homeomorph.prodComm (Phase n) (Phase n)).measurableEmbedding).mpr (hg₁.mul_prod hg₂)

private lemma integral_twoPhase_prod {n : ℕ} (g₁ g₂ : Phase n → ℝ) :
    (∫ q : TwoPhase n, g₁ q.2 * g₂ q.1) = (∫ p : Phase n, g₁ p) * (∫ p : Phase n, g₂ p) := by
  rw [← integral_prod_mul, Measure.volume_eq_prod]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure (Phase n)))
    (ν := (volume : Measure (Phase n)))).integral_comp
    (Homeomorph.prodComm (Phase n) (Phase n)).measurableEmbedding (fun r ↦ g₁ r.1 * g₂ r.2)

private lemma integrable_mass_plus_energy_slice {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : Phase n ↦ f p.1 p.2 t * (1 + ‖p.2‖ ^ 2)) volume :=
  ((hsol.integrable_timeSlice ht).add (hsol.integrable_timeSlice_energy ht)).congr
    (Filter.Eventually.of_forall fun p ↦ by simp only [Pi.add_apply]; ring)

private lemma integral_mass_plus_energy_slice {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ p : Phase n, f p.1 p.2 t * (1 + ‖p.2‖ ^ 2)) = totalMass f 0 + totalEnergy f 0 := by
  rw [show (fun p : Phase n ↦ f p.1 p.2 t * (1 + ‖p.2‖ ^ 2)) =
      fun p ↦ f p.1 p.2 t + f p.1 p.2 t * ‖p.2‖ ^ 2 from funext fun p ↦ by ring,
    integral_add (hsol.integrable_timeSlice ht) (hsol.integrable_timeSlice_energy ht),
    ← totalMass_def, ← totalEnergy_def, hsol.totalMass_eq ht, hsol.totalEnergy_eq ht]

private lemma norm_twoPhase_radial_inner_le {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) (q : TwoPhase n) :
    ‖f q.2.1 q.2.2 t * f q.1.1 q.1.2 t *
        inner ℝ (‖q.2.1 - q.1.1‖⁻¹ • (q.2.1 - q.1.1)) (q.2.2 - q.1.2)‖ ≤
      (f q.2.1 q.2.2 t * (1 + ‖q.2.2‖ ^ 2)) * (f q.1.1 q.1.2 t * (1 + ‖q.1.2‖ ^ 2)) := by
  have hf_nn := mul_nonneg (hsol.1 q.2.1 q.2.2 t ht) (hsol.1 q.1.1 q.1.2 t ht)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
  have h_ang : |inner ℝ (‖q.2.1 - q.1.1‖⁻¹ • (q.2.1 - q.1.1)) (q.2.2 - q.1.2)| ≤
      (1 + ‖q.2.2‖ ^ 2) * (1 + ‖q.1.2‖ ^ 2) := by
    linarith [abs_inner_unit_le_norm (q.2.1 - q.1.1) (q.2.2 - q.1.2),
      norm_sub_le_one_add_sq_mul q.2.2 q.1.2]
  exact (mul_le_mul_of_nonneg_left h_ang hf_nn).trans_eq (by ring)

/-- Two-particle phase-space integrability of the localized angular momentum integrand at any
time `t ≥ 0`. -/
theorem IsMesoscopicSolution.integrable_twoParticleLocalizedAngularMomentum {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
      f q.2.1 q.2.2 t * f q.1.1 q.1.2 t *
        inner ℝ (‖q.2.1 - q.1.1‖⁻¹ • (q.2.1 - q.1.1)) (q.2.2 - q.1.2)) volume := by
  have hu : Measurable (fun q : TwoPhase n ↦ q.2.1 - q.1.1) := by fun_prop
  have hw : Measurable (fun q : TwoPhase n ↦ q.2.2 - q.1.2) := by fun_prop
  exact (integrable_twoPhase_prod (integrable_mass_plus_energy_slice hsol ht)
    (integrable_mass_plus_energy_slice hsol ht)).mono'
    ((integrable_twoPhase_prod (hsol.integrable_timeSlice ht)
      (hsol.integrable_timeSlice ht)).aestronglyMeasurable.mul
      (isBoundedBilinearMap_inner.continuous.measurable.comp
        ((hu.norm.inv.smul hu).prodMk hw)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (norm_twoPhase_radial_inner_le hsol ht))

/-- Uniform bound `|A_L(t)| ≤ (M(0) + E(0))²` for `t ≥ 0` (unnumbered Remark / Eq. (2.1)). -/
theorem IsMesoscopicSolution.abs_twoParticleLocalizedAngularMomentum_le {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    |twoParticleLocalizedAngularMomentum f t| ≤ (totalMass f 0 + totalEnergy f 0) ^ 2 := by
  rw [twoParticleLocalizedAngularMomentum, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hsol.integrable_twoParticleLocalizedAngularMomentum ht).norm
      (integrable_twoPhase_prod (integrable_mass_plus_energy_slice hsol ht)
        (integrable_mass_plus_energy_slice hsol ht))
      (norm_twoPhase_radial_inner_le hsol ht)).trans_eq ?_)
  rw [integral_twoPhase_prod (fun p : Phase n ↦ f p.1 p.2 t * (1 + ‖p.2‖ ^ 2))
      (fun p : Phase n ↦ f p.1 p.2 t * (1 + ‖p.2‖ ^ 2)),
    integral_mass_plus_energy_slice hsol ht, sq]

/-- Strict uniform bound `A_L(t) < (M(0) + E(0))²` for `t ≥ 0` when initial mass is strictly
positive (unnumbered Remark / Eq. (2.1)). -/
theorem IsMesoscopicSolution.twoParticleLocalizedAngularMomentum_lt {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hM : 0 < totalMass f 0) {t : ℝ} (ht : 0 ≤ t) :
    twoParticleLocalizedAngularMomentum f t < (totalMass f 0 + totalEnergy f 0) ^ 2 := by
  have h_int := hsol.integrable_twoParticleLocalizedAngularMomentum ht
  have h_mass := integrable_twoPhase_prod (hsol.integrable_timeSlice ht)
    (hsol.integrable_timeSlice ht)
  have h_dom := integrable_twoPhase_prod (integrable_mass_plus_energy_slice hsol ht)
    (integrable_mass_plus_energy_slice hsol ht)
  have h_dom_int : (∫ q : TwoPhase n, (f q.2.1 q.2.2 t * (1 + ‖q.2.2‖ ^ 2)) *
      (f q.1.1 q.1.2 t * (1 + ‖q.1.2‖ ^ 2))) = (totalMass f 0 + totalEnergy f 0) ^ 2 := by
    rw [integral_twoPhase_prod (fun p : Phase n ↦ f p.1 p.2 t * (1 + ‖p.2‖ ^ 2))
        (fun p : Phase n ↦ f p.1 p.2 t * (1 + ‖p.2‖ ^ 2)),
      integral_mass_plus_energy_slice hsol ht, sq]
  have h_mass_int : (∫ q : TwoPhase n, f q.2.1 q.2.2 t * f q.1.1 q.1.2 t) = totalMass f 0 ^ 2 := by
    rw [integral_twoPhase_prod (fun p : Phase n ↦ f p.1 p.2 t) (fun p ↦ f p.1 p.2 t),
      ← totalMass_def, hsol.totalMass_eq ht, sq]
  have h_gap : (1 / 2 : ℝ) * totalMass f 0 ^ 2 ≤
      (totalMass f 0 + totalEnergy f 0) ^ 2 - twoParticleLocalizedAngularMomentum f t := by
    rw [← h_dom_int, ← h_mass_int, ← integral_const_mul, twoParticleLocalizedAngularMomentum,
      ← integral_sub h_dom h_int]
    refine integral_mono (h_mass.const_mul (1 / 2)) (h_dom.sub h_int) fun q ↦ ?_
    have hf_nn := mul_nonneg (hsol.1 q.2.1 q.2.2 t ht) (hsol.1 q.1.1 q.1.2 t ht)
    have h_inner_le : inner ℝ (‖q.2.1 - q.1.1‖⁻¹ • (q.2.1 - q.1.1)) (q.2.2 - q.1.2) ≤
        ‖q.2.2 - q.1.2‖ :=
      (le_abs_self _).trans (abs_inner_unit_le_norm (q.2.1 - q.1.1) (q.2.2 - q.1.2))
    have h_diff : (1 / 2 : ℝ) ≤ (1 + ‖q.2.2‖ ^ 2) * (1 + ‖q.1.2‖ ^ 2) -
        inner ℝ (‖q.2.1 - q.1.1‖⁻¹ • (q.2.1 - q.1.1)) (q.2.2 - q.1.2) := by
      linarith [norm_sub_le_one_add_sq_mul q.2.2 q.1.2]
    nlinarith
  have h_pos : 0 < (1 / 2 : ℝ) * totalMass f 0 ^ 2 := by positivity
  linarith

end LocalizedAngularMomentum

/-! ### Blind-cone complement Morawetz estimate -/

section BlindConeComplementEstimate

private lemma sqrt_eight_cube_mul_le {M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) :
    √(8 * M ^ 3 * E) ≤ (M + E) ^ 2 := by
  have h_id : (M + E) ^ 4 - 8 * M ^ 3 * E = (M - E) ^ 4 + 8 * M * E ^ 3 := by ring
  have h_sq : 8 * M ^ 3 * E ≤ ((M + E) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg ((M - E) ^ 2), mul_nonneg hM (pow_nonneg hE 3)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h_sq⟩

private lemma sqrt_eight_cube_mul_lt {M E : ℝ} (hM : 0 < M) (hE : 0 ≤ E) :
    √(8 * M ^ 3 * E) < (M + E) ^ 2 := by
  rcases eq_or_lt_of_le hE with rfl | hE_pos
  · simp [pow_pos hM 2]
  · have h_id : (M + E) ^ 4 - 8 * M ^ 3 * E = (M - E) ^ 4 + 8 * M * E ^ 3 := by ring
    have h_lt : 8 * M ^ 3 * E < ((M + E) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((M - E) ^ 2), mul_pos hM (pow_pos hE_pos 3)]
    exact Real.sqrt_lt' (by positivity) |>.mpr h_lt

private lemma restrict_univ_prod_twoPhase {n : ℕ} (s : Set ℝ) :
    (volume.restrict (Set.univ ×ˢ s) : Measure (TwoPhase n × ℝ)) =
      volume.prod (volume.restrict s) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma iUnion_Ioc_nat_add_one :
    (⋃ m : ℕ, Set.Ioc (0 : ℝ) ((m : ℝ) + 1)) = Set.Ioi (0 : ℝ) := by
  ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
  exact ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ let ⟨m, hm⟩ := exists_nat_gt t; ⟨m, ht, by linarith⟩⟩

private lemma aestronglyMeasurable_twoPhase_Ioi_of_Ioc {n : ℕ} {g : TwoPhase n × ℝ → ℝ}
    (hg : ∀ m : ℕ, AEStronglyMeasurable g (ProdIoc n ((m : ℝ) + 1))) :
    AEStronglyMeasurable g (ProdIoi n) := by
  dsimp only [ProdIoi]
  rw [← restrict_univ_prod_twoPhase, ← iUnion_Ioc_nat_add_one, Set.prod_iUnion,
    aestronglyMeasurable_iUnion_iff]
  intro m; rw [restrict_univ_prod_twoPhase]; exact hg m

private lemma ae_twoPhase_ne_diag {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ q : TwoPhase n ∂volume, q.2.1 ≠ q.1.1 := by
  have h_bot : (⊥ : Submodule ℝ (RVec n)) ≠ ⊤ := fun h_top ↦ by
    have h_rank : Module.finrank ℝ (⊥ : Submodule ℝ (RVec n)) = 0 := finrank_bot ℝ _
    rw [h_top, finrank_top, finrank_euclideanSpace_fin] at h_rank; omega
  have h_pt : ∀ x₀ : RVec n, volume ({x₀} : Set (RVec n)) = 0 := fun x₀ ↦ by
    rw [← show ((fun x : RVec n ↦ x + -x₀) ⁻¹' ({(0 : RVec n)} : Set _)) = {x₀} by
      ext x; simp [eq_comm], measure_preimage_add_right]
    simpa using Measure.addHaar_submodule volume (⊥ : Submodule ℝ (RVec n)) h_bot
  rw [ae_iff]; simp only [ne_eq, Decidable.not_not]
  rw [Measure.volume_eq_prod, Measure.prod_apply
    ((isClosed_eq continuous_snd.fst continuous_fst.fst).measurableSet)]
  refine (lintegral_congr_ae (Filter.Eventually.of_forall fun p₀ : Phase n ↦ ?_)).trans
    lintegral_zero
  rw [show Prod.mk p₀ ⁻¹' {q : TwoPhase n | q.2.1 = q.1.1} =
      ({p₀.1} : Set (RVec n)) ×ˢ (Set.univ : Set (RVec n)) by ext p₁; simp,
    Measure.volume_eq_prod, Measure.prod_prod, h_pt p₀.1, zero_mul]

private lemma measurable_angle_of_measurable {n : ℕ} {α : Type*} [MeasurableSpace α]
    {u v : α → RVec n} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a ↦ InnerProductGeometry.angle (u a) (v a)) :=
  Real.continuous_arccos.measurable.comp
    ((isBoundedBilinearMap_inner.continuous.measurable.comp (hu.prodMk hv)).div
      (hu.norm.mul hv.norm))

private noncomputable def bulkWeight {n : ℕ} (u w : RVec n) : ℝ :=
  ‖u‖⁻¹ * ‖w‖ ^ 2 * Real.sin (InnerProductGeometry.angle u w) ^ 2

private lemma bulkWeight_nonneg {n : ℕ} (u w : RVec n) : 0 ≤ bulkWeight u w := by
  dsimp only [bulkWeight]; positivity

private noncomputable def twoPhaseBulkIntegrand {n : ℕ}
    (f₂ f₁ : RVec n → RVec n → ℝ → ℝ) (r : TwoPhase n × ℝ) : ℝ :=
  f₂ r.1.2.1 r.1.2.2 r.2 * f₁ r.1.1.1 r.1.1.2 r.2 *
    bulkWeight (r.1.2.1 - r.1.1.1) (r.1.2.2 - r.1.1.2)

/-- Two-particle relative kinetic energy integral over spatial separation `‖x - x₀‖ < R` outside
the blind cone `blindCone x₀ ξ₀ x c`. -/
@[expose] noncomputable def morawetzComplementIntegral {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (R c t : ℝ) : ℝ :=
  ∫ q in {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
      q.2.1 ∈ Metric.ball q.1.1 R ∧ q.2.2 ∉ blindCone q.1.1 q.1.2 q.2.1 c},
    f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2

/-- Unfolding identity for `morawetzComplementIntegral`. -/
theorem morawetzComplementIntegral_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (R c t : ℝ) :
    morawetzComplementIntegral f R c t =
      ∫ q in {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
          q.2.1 ∈ Metric.ball q.1.1 R ∧ q.2.2 ∉ blindCone q.1.1 q.1.2 q.2.1 c},
        f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2 :=
  rfl

private def morawetzComplementSet {n : ℕ} (R c : ℝ) : Set (TwoPhase n) :=
  {q : TwoPhase n | q.2.1 ∈ Metric.ball q.1.1 R ∧ q.2.2 ∉ blindCone q.1.1 q.1.2 q.2.1 c}

private lemma measurableSet_shifted_ball_twoPhase {n : ℕ} (O : RVec n) (R : ℝ) :
    MeasurableSet {q : TwoPhase n | q.2.1 ∈ Metric.ball (q.1.1 + O) R} :=
  (isOpen_lt (continuous_snd.fst.dist (continuous_fst.fst.add continuous_const))
    continuous_const).measurableSet

private lemma measurableSet_ball_twoPhase {n : ℕ} (R : ℝ) :
    MeasurableSet {q : TwoPhase n | q.2.1 ∈ Metric.ball q.1.1 R} := by
  simpa using measurableSet_shifted_ball_twoPhase (n := n) 0 R

private lemma measurableSet_shifted_not_blindCone_twoPhase {n : ℕ} (O : RVec n) (c : ℝ) :
    MeasurableSet {q : TwoPhase n | q.2.2 ∉ blindCone (q.1.1 + O) q.1.2 q.2.1 c} := by
  rw [show {q : TwoPhase n | q.2.2 ∉ blindCone (q.1.1 + O) q.1.2 q.2.1 c} =
      {q : TwoPhase n | InnerProductGeometry.angle (q.2.1 - (q.1.1 + O)) (q.2.2 - q.1.2) ∈
        Set.Icc c (Real.pi - c)} by ext q; simp only [Set.mem_ofPred_eq, not_mem_blindCone]]
  exact (measurable_angle_of_measurable (by fun_prop) (by fun_prop)) isClosed_Icc.measurableSet

private lemma measurableSet_morawetzComplementSet {n : ℕ} (R c : ℝ) :
    MeasurableSet (morawetzComplementSet (n := n) R c) :=
  (measurableSet_ball_twoPhase (n := n) R).inter (by
    simpa only [add_zero] using measurableSet_shifted_not_blindCone_twoPhase (n := n) 0 c)

private noncomputable def morawetzComplementIntegrandTwoSol {n : ℕ}
    (f₂ f₁ : RVec n → RVec n → ℝ → ℝ) (R c : ℝ) (r : TwoPhase n × ℝ) : ℝ :=
  (Real.sin c ^ 2 / R) * (morawetzComplementSet (n := n) R c).indicator 1 r.1 *
    (f₂ r.1.2.1 r.1.2.2 r.2 * f₁ r.1.1.1 r.1.1.2 r.2 * ‖r.1.2.2 - r.1.1.2‖ ^ 2)

private lemma morawetzComplementIntegrandTwoSol_le_bulk {n : ℕ} {R c : ℝ} (hR : 0 < R)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ Real.pi / 2) {f₂ f₁ : RVec n → RVec n → ℝ → ℝ}
    {r : TwoPhase n × ℝ} (hf_nn : 0 ≤ f₂ r.1.2.1 r.1.2.2 r.2 * f₁ r.1.1.1 r.1.1.2 r.2)
    (hne : r.1.2.1 ≠ r.1.1.1) :
    morawetzComplementIntegrandTwoSol f₂ f₁ R c r ≤ twoPhaseBulkIntegrand f₂ f₁ r := by
  dsimp only [morawetzComplementIntegrandTwoSol, twoPhaseBulkIntegrand]
  by_cases hq : r.1 ∈ morawetzComplementSet R c
  · rw [Set.indicator_of_mem hq, Pi.one_apply, mul_one]
    have h_dist : ‖r.1.2.1 - r.1.1.1‖ < R := by simpa [dist_eq_norm] using Metric.mem_ball.mp hq.1
    have h_inv : R⁻¹ ≤ ‖r.1.2.1 - r.1.1.1‖⁻¹ :=
      inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) h_dist.le
    have h_w : (Real.sin c ^ 2 / R) * ‖r.1.2.2 - r.1.1.2‖ ^ 2 ≤
        bulkWeight (r.1.2.1 - r.1.1.1) (r.1.2.2 - r.1.1.2) := by
      dsimp only [bulkWeight]; rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul
        (sin_sq_angle_ge_of_not_mem_blindCone hc₀ hc₁ hq.2) h_inv (inv_nonneg.mpr hR.le)
        (sq_nonneg _)) (sq_nonneg _)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h_w hf_nn).trans_eq' (by ring)
  · rw [Set.indicator_of_notMem hq, mul_zero, zero_mul]
    exact mul_nonneg hf_nn (bulkWeight_nonneg _ _)

private noncomputable def morawetzComplementSlice {n : ℕ}
    (f₂ f₁ : RVec n → RVec n → ℝ → ℝ) (R c t : ℝ) : ℝ :=
  (Real.sin c ^ 2 / R) * ∫ q : TwoPhase n in morawetzComplementSet (n := n) R c,
    f₂ q.2.1 q.2.2 t * f₁ q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2

private lemma integrable_morawetzComplementTwoSol_Ioi {n : ℕ}
    {I₁ I₂ : KOp n} {f₁ f₂ : RVec n → RVec n → ℝ → ℝ}
    (hsol₁ : IsMesoscopicSolution I₁ f₁) (hsol₂ : IsMesoscopicSolution I₂ f₂)
    (hM : totalMass f₁ 0 = totalMass f₂ 0) (hE : totalEnergy f₁ 0 = totalEnergy f₂ 0)
    (hV : ∀ i, totalMomentum f₁ 0 i = totalMomentum f₂ 0 i)
    {R c : ℝ} (hR : 0 < R) (hc₀ : 0 ≤ c) (hc₁ : c ≤ Real.pi / 2) :
    IntegrableOn (morawetzComplementSlice f₂ f₁ R c) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ t in Set.Ioi (0 : ℝ), morawetzComplementSlice f₂ f₁ R c t) ≤
      √(8 * totalMass f₂ 0 ^ 3 * totalEnergy f₂ 0) := by
  by_cases hn : 1 ≤ n
  · obtain ⟨h_bulk_on, h_bulk_le⟩ :=
      integrableOn_twoParticleRadialBulk_twoSol_Ioi hsol₁ hsol₂ hM hE hV
    rw [IntegrableOn, restrict_univ_prod_twoPhase] at h_bulk_on
    rw [restrict_univ_prod_twoPhase] at h_bulk_le
    have h_le_ae : ∀ᵐ r ∂(ProdIoi n),
        morawetzComplementIntegrandTwoSol f₂ f₁ R c r ≤ twoPhaseBulkIntegrand f₂ f₁ r := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi),
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (TwoPhase n)))
          (ν := volume.restrict (Set.Ioi (0 : ℝ)))).ae (ae_twoPhase_ne_diag hn)] with r hr hne
      exact morawetzComplementIntegrandTwoSol_le_bulk hR hc₀ hc₁
        (mul_nonneg (hsol₂.1 r.1.2.1 r.1.2.2 r.2 hr.le) (hsol₁.1 r.1.1.1 r.1.1.2 r.2 hr.le)) hne
    have h_ind_m : Measurable (fun r : TwoPhase n × ℝ ↦
        (morawetzComplementSet (n := n) R c).indicator (1 : TwoPhase n → ℝ) r.1) :=
      ((measurable_const : Measurable (1 : TwoPhase n → ℝ)).indicator
        (measurableSet_morawetzComplementSet R c)).comp measurable_fst
    have h_int : Integrable (morawetzComplementIntegrandTwoSol f₂ f₁ R c) (ProdIoi n) := by
      refine h_bulk_on.mono' (aestronglyMeasurable_twoPhase_Ioi_of_Ioc fun _ ↦
        (aestronglyMeasurable_const.mul h_ind_m.aestronglyMeasurable).mul
          ((aestronglyMeasurable_twoPhase_prod_eval_Ioc hsol₁ hsol₂ (by positivity)).mul
            ((by fun_prop : Measurable fun r : TwoPhase n × ℝ ↦
              ‖r.1.2.2 - r.1.1.2‖ ^ 2).aestronglyMeasurable))) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi),
        h_le_ae] with r hr _
      have h_nn : 0 ≤ morawetzComplementIntegrandTwoSol f₂ f₁ R c r :=
        mul_nonneg (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
          (mul_nonneg (mul_nonneg (hsol₂.1 r.1.2.1 r.1.2.2 r.2 hr.le)
            (hsol₁.1 r.1.1.1 r.1.1.2 r.2 hr.le)) (sq_nonneg _))
      rwa [Real.norm_eq_abs, abs_of_nonneg h_nn]
    have h_slice : ∀ t : ℝ, (∫ q : TwoPhase n, morawetzComplementIntegrandTwoSol f₂ f₁ R c (q, t)) =
        morawetzComplementSlice f₂ f₁ R c t := fun t ↦ by
      dsimp only [morawetzComplementIntegrandTwoSol, morawetzComplementSlice]
      rw [← integral_indicator (measurableSet_morawetzComplementSet R c), ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
        by_cases hq : q ∈ morawetzComplementSet R c <;> simp [hq])
    refine ⟨h_int.integral_prod_right.congr (Filter.Eventually.of_forall h_slice), ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (h_slice t).symm,
      ← integral_prod_symm (morawetzComplementIntegrandTwoSol f₂ f₁ R c) h_int]
    exact (integral_mono_ae h_int h_bulk_on h_le_ae).trans h_bulk_le
  · have hq : ∀ q : TwoPhase n, q.2.2 - q.1.2 = 0 := fun q ↦ by
      ext i; exact Fin.elim0 ((by omega : n = 0) ▸ i)
    rw [show morawetzComplementSlice f₂ f₁ R c = 0 from funext fun t ↦ by
      simp [morawetzComplementSlice, hq]]
    refine ⟨integrableOn_zero, ?_⟩
    simp only [Pi.zero_apply, integral_zero]
    exact Real.sqrt_nonneg _

/-- Time-integrability on `(0, ∞)` of the blind-cone complement Morawetz integral
(Equation (2.4)). -/
theorem IsMesoscopicSolution.integrableOn_morawetzComplementIntegral {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {R c : ℝ} (hR : 0 < R)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ Real.pi / 2) :
    IntegrableOn (fun t ↦ (Real.sin c ^ 2 / R) * morawetzComplementIntegral f R c t)
      (Set.Ioi (0 : ℝ)) volume :=
  (integrable_morawetzComplementTwoSol_Ioi hsol hsol rfl rfl (fun _ ↦ rfl) hR hc₀ hc₁).1

/-- Blind-cone complement Morawetz estimate over `(0, ∞)` (Equation (2.4)). -/
theorem IsMesoscopicSolution.morawetzComplementIntegral_lt {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {R c : ℝ} (hR : 0 < R)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ Real.pi / 2) :
    (∫ t in Set.Ioi (0 : ℝ), (Real.sin c ^ 2 / R) * morawetzComplementIntegral f R c t) <
      (totalMass f 0 + totalEnergy f 0) ^ 2 + 1 := by
  have h_le :=
    (integrable_morawetzComplementTwoSol_Ioi hsol hsol rfl rfl (fun _ ↦ rfl) hR hc₀ hc₁).2.trans
      (sqrt_eight_cube_mul_le (hsol.nonneg_totalMass le_rfl) (hsol.nonneg_totalEnergy le_rfl))
  simp_rw [morawetzComplementIntegral_def]
  dsimp only [morawetzComplementSlice, morawetzComplementSet] at h_le
  linarith

/-- Strict blind-cone complement Morawetz estimate `< (M(0) + E(0))²` over `(0, ∞)` when
`0 < M(0)` (Equation (2.4)). -/
theorem IsMesoscopicSolution.morawetzComplementIntegral_lt_of_pos {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (hM : 0 < totalMass f 0) {R c : ℝ} (hR : 0 < R)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ Real.pi / 2) :
    (∫ t in Set.Ioi (0 : ℝ), (Real.sin c ^ 2 / R) * morawetzComplementIntegral f R c t) <
      (totalMass f 0 + totalEnergy f 0) ^ 2 :=
  (integrable_morawetzComplementTwoSol_Ioi hsol hsol rfl rfl (fun _ ↦ rfl) hR hc₀ hc₁).2.trans_lt
    (sqrt_eight_cube_mul_lt hM (hsol.nonneg_totalEnergy le_rfl))

end BlindConeComplementEstimate

/-! ### Kinetic interaction Morawetz estimate -/

section KineticInteractionMorawetz

/-- Explicit constant `W(M, E)` in the kinetic interaction Morawetz estimate depending only on
initial total mass `M` and total kinetic energy `E`. -/
@[expose] noncomputable def interactionMorawetzConstant (M E : ℝ) : ℝ :=
  (13 / Real.sin morawetzApexAngle ^ 2) * (M + E) ^ 2 + 1

/-- Unfolding identity for `interactionMorawetzConstant`. -/
theorem interactionMorawetzConstant_def (M E : ℝ) :
    interactionMorawetzConstant M E =
      (13 / Real.sin morawetzApexAngle ^ 2) * (M + E) ^ 2 + 1 :=
  rfl

/-- Positivity of the kinetic interaction Morawetz constant `W(M, E)`. -/
theorem interactionMorawetzConstant_pos (M E : ℝ) : 0 < interactionMorawetzConstant M E := by
  unfold interactionMorawetzConstant; positivity

/-- Two-particle relative kinetic energy integral over spatial separation `‖x - x₀‖ < R`. -/
@[expose] noncomputable def interactionMorawetzBallIntegral {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (R t : ℝ) : ℝ :=
  ∫ q in {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
      q.2.1 ∈ Metric.ball q.1.1 R},
    f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2

/-- Unfolding identity for `interactionMorawetzBallIntegral`. -/
theorem interactionMorawetzBallIntegral_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (R t : ℝ) :
    interactionMorawetzBallIntegral f R t =
      ∫ q in {q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) |
          q.2.1 ∈ Metric.ball q.1.1 R},
        f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2 :=
  rfl

private def spaceShiftHomeomorph {n : ℕ} (O : RVec n) : Phase n ≃ₜ Phase n :=
  ⟨⟨fun p ↦ (p.1 + O, p.2), fun p ↦ (p.1 + (-O), p.2),
    fun p ↦ by ext <;> simp [add_assoc], fun p ↦ by ext <;> simp [add_assoc]⟩,
    by fun_prop, by fun_prop⟩

private lemma measurePreserving_spaceShift {n : ℕ} (O : RVec n) :
    MeasurePreserving (spaceShiftHomeomorph O : Phase n → Phase n) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_right volume O).prod (MeasurePreserving.id volume)

private lemma isMesoscopicSolution_spaceShift {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) (O : RVec n) :
    IsMesoscopicSolution (fun g y η t ↦ I (fun x' ξ' s ↦ g (x' + O) ξ' s) (y - O) η t)
      (fun y η t ↦ f (y - O) η t) := by
  have h_self : (fun x' ξ' s ↦ f ((x' + O) - O) ξ' s) = f := by ext x' ξ' s; simp
  have h_mp : ∀ {g : Phase n → ℝ}, Integrable g volume →
      Integrable (fun p : Phase n ↦ g (p.1 + (-O), p.2)) volume := fun hg ↦
    ((measurePreserving_spaceShift (-O)).integrable_comp_emb
      (spaceShiftHomeomorph (-O)).measurableEmbedding).mpr hg
  refine ⟨fun y η t ht ↦ hsol.1 (y - O) η t ht,
    fun y t ht ↦ by simp only [h_self]; exact hsol.2.1 (y - O) t ht,
    fun y η t ht ↦ by
      simp only [h_self]; convert hsol.2.2.1 (y - O) η t ht using 1 <;> simp [sub_add_eq_add_sub],
    ?_, ?_, (h_mp hsol.2.2.2.2.2.1).congr (Filter.Eventually.of_forall fun p ↦ by
      simp [sub_eq_add_neg]),
    (h_mp hsol.2.2.2.2.2.2).congr (Filter.Eventually.of_forall fun p ↦ by simp [sub_eq_add_neg])⟩
  · simp only [h_self]
    rw [show (fun q : (RVec n × RVec n) × ℝ ↦ I f (q.1.1 + q.2 • q.1.2 - O) q.1.2 q.2) =
        (fun q : (RVec n × RVec n) × ℝ ↦ I f (q.1.1 + q.2 • q.1.2) q.1.2 q.2) ∘
          fun q : (RVec n × RVec n) × ℝ ↦ ((q.1.1 - O, q.1.2), q.2) from
      funext fun q ↦ by simp only [Function.comp_apply, sub_add_eq_add_sub]]
    exact hsol.2.2.2.1.comp (by fun_prop)
  · intro T hT; obtain ⟨G, hG, hG_en, hG_bound⟩ := hsol.2.2.2.2.1 T hT
    refine ⟨fun p : Phase n ↦ G (p.1 + (-O), p.2), h_mp hG, h_mp hG_en, fun p s hs ↦ ?_⟩
    have h_eq : (p.1 + -O) + s • p.2 = p.1 + s • p.2 - O := by module
    dsimp only; rw [h_self, ← h_eq]; exact hG_bound (p.1 + -O, p.2) s hs

private noncomputable def shiftedObserverComplementIntegral {n : ℕ}
    (f : RVec n → RVec n → ℝ → ℝ) (O : RVec n) (R c t : ℝ) : ℝ :=
  ∫ q in {q : TwoPhase n |
      q.2.1 ∈ Metric.ball (q.1.1 + O) (2 * R) ∧ q.2.2 ∉ blindCone (q.1.1 + O) q.1.2 q.2.1 c},
    f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2

private lemma shiftedObserverComplementIntegral_eq {n : ℕ}
    (f : RVec n → RVec n → ℝ → ℝ) (O : RVec n) (R c t : ℝ) :
    shiftedObserverComplementIntegral f O R c t =
      ∫ q : TwoPhase n in morawetzComplementSet (n := n) (2 * R) c,
        f q.2.1 q.2.2 t * f (q.1.1 - O) q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2 := by
  let φ : TwoPhase n ≃ₜ TwoPhase n := (spaceShiftHomeomorph O).prodCongr (Homeomorph.refl _)
  have hφ_mp : MeasurePreserving φ volume volume :=
    (measurePreserving_spaceShift O).prod (MeasurePreserving.id volume)
  let S_O : Set (TwoPhase n) := {q |
    q.2.1 ∈ Metric.ball (q.1.1 + O) (2 * R) ∧ q.2.2 ∉ blindCone (q.1.1 + O) q.1.2 q.2.1 c}
  have hS_meas : MeasurableSet S_O :=
    (measurableSet_shifted_ball_twoPhase O (2 * R)).inter
      (measurableSet_shifted_not_blindCone_twoPhase O c)
  change (∫ q in S_O, f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2) = _
  rw [← integral_indicator hS_meas,
    ← integral_indicator (measurableSet_morawetzComplementSet (2 * R) c)]
  conv_rhs => rw [← hφ_mp.integral_comp φ.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  have hφq : φ q = ((q.1.1 + O, q.1.2), q.2) := rfl
  change S_O.indicator (fun q ↦ f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2) q =
    (morawetzComplementSet (2 * R) c).indicator
      (fun q ↦ f q.2.1 q.2.2 t * f (q.1.1 - O) q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2) (φ q)
  by_cases hq : q ∈ S_O
  · have hq' : φ q ∈ morawetzComplementSet (2 * R) c := by
      simpa [hφq, S_O, morawetzComplementSet] using hq
    rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq', hφq]; simp [add_sub_cancel_right]
  · have hq' : φ q ∉ morawetzComplementSet (2 * R) c := by
      simpa [hφq, S_O, morawetzComplementSet] using hq
    rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']

private lemma shifted_observer_morawetz_bound {n : ℕ}
    {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f)
    (O : RVec n) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t ↦ R⁻¹ * shiftedObserverComplementIntegral f O R morawetzApexAngle t)
      (Set.Ioi (0 : ℝ)) volume ∧
    (∫ t in Set.Ioi (0 : ℝ), R⁻¹ * shiftedObserverComplementIntegral f O R morawetzApexAngle t) ≤
      (2 / Real.sin morawetzApexAngle ^ 2) * MassEnergy f ^ 2 := by
  let f_O : RVec n → RVec n → ℝ → ℝ := fun y η s ↦ f (y - O) η s
  have h_sh : ∀ g : Phase n → ℝ, (∫ p : Phase n, g (p.1 + (-O), p.2)) = ∫ p : Phase n, g p :=
    (measurePreserving_spaceShift (-O)).integral_comp
      (spaceShiftHomeomorph (-O)).measurableEmbedding
  have hM_O : totalMass f_O 0 = totalMass f 0 := by
    simpa [totalMass_def, f_O, sub_eq_add_neg] using h_sh (fun p ↦ f p.1 p.2 0)
  have hE_O : totalEnergy f_O 0 = totalEnergy f 0 := by
    simpa [totalEnergy_def, f_O, sub_eq_add_neg] using h_sh (fun p ↦ f p.1 p.2 0 * ‖p.2‖ ^ 2)
  have hV_O : ∀ i, totalMomentum f_O 0 i = totalMomentum f 0 i := fun i ↦ by
    simpa [totalMomentum_def, f_O, sub_eq_add_neg] using h_sh (fun p ↦ f p.1 p.2 0 * p.2 i)
  obtain ⟨h_int_O, h_le_O⟩ := integrable_morawetzComplementTwoSol_Ioi
    (isMesoscopicSolution_spaceShift hsol O) hsol hM_O hE_O hV_O (R := 2 * R)
    (c := morawetzApexAngle) (by positivity) morawetzApexAngle_pos.le
    morawetzApexAngle_lt_pi_div_two.le
  have h_le_sq : (∫ t in Set.Ioi (0 : ℝ),
      morawetzComplementSlice f f_O (2 * R) morawetzApexAngle t) ≤ MassEnergy f ^ 2 :=
    h_le_O.trans (sqrt_eight_cube_mul_le (hsol.nonneg_totalMass le_rfl)
      (hsol.nonneg_totalEnergy le_rfl))
  have h_scale : (fun t : ℝ ↦ R⁻¹ * shiftedObserverComplementIntegral f O R morawetzApexAngle t) =
      fun t : ℝ ↦ (2 / Real.sin morawetzApexAngle ^ 2) *
        morawetzComplementSlice f f_O (2 * R) morawetzApexAngle t := by
    ext t; dsimp only [morawetzComplementSlice, f_O]; rw [shiftedObserverComplementIntegral_eq]
    field_simp [hR.ne', sin_morawetzApexAngle_pos.ne']
  rw [h_scale]; refine ⟨h_int_O.const_mul _, ?_⟩; rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h_le_sq (by positivity)

private lemma integrable_twoPhase_relVelSq {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun q : TwoPhase n ↦
      f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2) volume := by
  refine ((integrable_twoPhase_prod (integrable_mass_plus_energy_slice hsol ht)
    (integrable_mass_plus_energy_slice hsol ht)).const_mul 2).mono'
    ((integrable_twoPhase_prod (hsol.integrable_timeSlice ht)
      (hsol.integrable_timeSlice ht)).aestronglyMeasurable.mul
      (by fun_prop : Measurable fun q : TwoPhase n ↦ ‖q.2.2 - q.1.2‖ ^ 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q ↦ ?_)
  have hf_nn := mul_nonneg (hsol.1 q.2.1 q.2.2 t ht) (hsol.1 q.1.1 q.1.2 t ht)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (norm_sub_sq_le_two_mul_one_add_sq q.2.2 q.1.2) hf_nn).trans_eq
    (by ring)

private lemma interactionMorawetzBallIntegral_nonneg {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) {R t : ℝ} (ht : 0 ≤ t) :
    0 ≤ interactionMorawetzBallIntegral f R t :=
  setIntegral_nonneg (measurableSet_ball_twoPhase R) fun q _ ↦
    mul_nonneg (mul_nonneg (hsol.1 q.2.1 q.2.2 t ht) (hsol.1 q.1.1 q.1.2 t ht)) (sq_nonneg _)

private lemma interactionMorawetzBallIntegral_le_three_observers {n : ℕ} (hn : 2 ≤ n)
    {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f)
    {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    interactionMorawetzBallIntegral f R t ≤
      shiftedObserverComplementIntegral f (morawetzObserver₁ hn R) R morawetzApexAngle t +
        shiftedObserverComplementIntegral f (morawetzObserver₂ hn R) R morawetzApexAngle t +
        shiftedObserverComplementIntegral f (morawetzObserver₃ hn R) R morawetzApexAngle t := by
  let obs₁ := morawetzObserver₁ hn R; let obs₂ := morawetzObserver₂ hn R
  let obs₃ := morawetzObserver₃ hn R; let c := morawetzApexAngle
  let W : TwoPhase n → ℝ := fun q ↦ f q.2.1 q.2.2 t * f q.1.1 q.1.2 t * ‖q.2.2 - q.1.2‖ ^ 2
  have hW_int := integrable_twoPhase_relVelSq hsol ht
  have hW_nn : ∀ q : TwoPhase n, 0 ≤ W q := fun q ↦
    mul_nonneg (mul_nonneg (hsol.1 q.2.1 q.2.2 t ht) (hsol.1 q.1.1 q.1.2 t ht)) (sq_nonneg _)
  let B_set : Set (TwoPhase n) := {q | q.2.1 ∈ Metric.ball q.1.1 R}
  let S_obs : RVec n → Set (TwoPhase n) := fun O ↦
    {q | q.2.1 ∈ Metric.ball (q.1.1 + O) (2 * R) ∧ q.2.2 ∉ blindCone (q.1.1 + O) q.1.2 q.2.1 c}
  have hS_meas : ∀ O : RVec n, MeasurableSet (S_obs O) := fun O ↦
    (measurableSet_shifted_ball_twoPhase O (2 * R)).inter
      (measurableSet_shifted_not_blindCone_twoPhase O c)
  have h_int_S : ∀ O : RVec n, Integrable ((S_obs O).indicator W) volume :=
    fun O ↦ hW_int.indicator (hS_meas O)
  change (∫ q in B_set, W q) ≤
    (∫ q in S_obs obs₁, W q) + (∫ q in S_obs obs₂, W q) + (∫ q in S_obs obs₃, W q)
  rw [← integral_indicator (measurableSet_ball_twoPhase R), ← integral_indicator (hS_meas obs₁),
    ← integral_indicator (hS_meas obs₂), ← integral_indicator (hS_meas obs₃)]
  refine (integral_mono (hW_int.indicator (measurableSet_ball_twoPhase R))
    (((h_int_S obs₁).add (h_int_S obs₂)).add (h_int_S obs₃)) fun q ↦ ?_).trans_eq ?_
  · by_cases hq : q ∈ B_set
    · rw [Set.indicator_of_mem hq]
      obtain ⟨⟨hb₁, hb₂⟩, hb₃⟩ := ball_subset_inter_observer_balls hn hR q.1.1 hq
      have h_ind : ∀ O : RVec n, q.2.1 ∈ Metric.ball (q.1.1 + O) (2 * R) → (S_obs O).indicator W q =
          (blindCone (q.1.1 + O) q.1.2 q.2.1 c)ᶜ.indicator (1 : RVec n → ℝ) q.2.2 * W q := by
        intro O hb; by_cases hc : q.2.2 ∈ blindCone (q.1.1 + O) q.1.2 q.2.1 c
        · have h_not : q ∉ S_obs O := fun h ↦ h.2 hc
          rw [Set.indicator_of_notMem h_not, Set.indicator_of_notMem (by simp [hc]), zero_mul]
        · have h_mem : q ∈ S_obs O := ⟨hb, hc⟩
          rw [Set.indicator_of_mem h_mem, Set.indicator_of_mem hc, Pi.one_apply, one_mul]
      dsimp only [Pi.add_apply]; rw [h_ind obs₁ hb₁, h_ind obs₂ hb₂, h_ind obs₃ hb₃]
      exact ((one_mul (W q)).symm.trans_le (mul_le_mul_of_nonneg_right
        (one_le_sum_compl_blindCone_indicator hn hR hq q.1.2 q.2.2) (hW_nn q))).trans_eq (by ring)
    · dsimp only [Pi.add_apply]; rw [Set.indicator_of_notMem hq]
      exact add_nonneg (add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hW_nn _) _)
        (Set.indicator_nonneg (fun _ _ ↦ hW_nn _) _)) (Set.indicator_nonneg (fun _ _ ↦ hW_nn _) _)
  · exact (integral_add ((h_int_S obs₁).add (h_int_S obs₂)) (h_int_S obs₃)).trans
      (congrArg (· + _) (integral_add (h_int_S obs₁) (h_int_S obs₂)))

private lemma aestronglyMeasurable_ball_relVelSq {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) (R : ℝ) {T : ℝ}
    (hT : 0 ≤ T) :
    AEStronglyMeasurable (fun r : TwoPhase n × ℝ ↦
        R⁻¹ * ({q : TwoPhase n | q.2.1 ∈ Metric.ball q.1.1 R}.indicator 1 r.1 *
          (f r.1.2.1 r.1.2.2 r.2 * f r.1.1.1 r.1.1.2 r.2 * ‖r.1.2.2 - r.1.1.2‖ ^ 2)))
      (ProdIoc n T) :=
  aestronglyMeasurable_const.mul ((((measurable_const : Measurable (1 : TwoPhase n → ℝ)).indicator
      (measurableSet_ball_twoPhase R)).comp measurable_fst).aestronglyMeasurable.mul
    ((aestronglyMeasurable_twoPhase_prod_eval_Ioc hsol hsol hT).mul
      ((by fun_prop : Measurable fun r : TwoPhase n × ℝ ↦
        ‖r.1.2.2 - r.1.1.2‖ ^ 2).aestronglyMeasurable)))

private lemma aestronglyMeasurable_interactionMorawetzBall_Ioi {n : ℕ} {I : KOp n}
    {f : RVec n → RVec n → ℝ → ℝ} (hsol : IsMesoscopicSolution I f) (R : ℝ) :
    AEStronglyMeasurable (fun t ↦ R⁻¹ * interactionMorawetzBallIntegral f R t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [← iUnion_Ioc_nat_add_one, aestronglyMeasurable_iUnion_iff]; intro m
  refine (AEStronglyMeasurable.integral_prod_right' ((aestronglyMeasurable_ball_relVelSq hsol R
    (by positivity)).comp_measurePreserving Measure.measurePreserving_swap)).congr
    (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [interactionMorawetzBallIntegral]
  rw [← integral_indicator (measurableSet_ball_twoPhase (n := n) R), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [Function.comp_apply, Prod.swap_prod_mk]
  by_cases hq : q ∈ {q : TwoPhase n | q.2.1 ∈ Metric.ball q.1.1 R}
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, zero_mul, mul_zero]

private lemma lintegral_ofReal_restrict_eq_iSup {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {s : ℕ → Set α}
    (hs_m : ∀ m, MeasurableSet (s m)) (hs_mono : Monotone s) (hs_sub : ∀ m, s m ⊆ S)
    (hs_eq : (⋃ m, s m) = S) {g : α → ℝ} (hg : AEMeasurable g (μ.restrict S)) :
    (∫⁻ x in S, ENNReal.ofReal (g x) ∂μ) = ⨆ m : ℕ, ∫⁻ x in s m, ENNReal.ofReal (g x) ∂μ := by
  have hS_m : MeasurableSet S := hs_eq ▸ MeasurableSet.iUnion hs_m
  have h_sup : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[μ.restrict S]
      fun x ↦ ⨆ m : ℕ, (s m).indicator (ENNReal.ofReal ∘ g) x :=
    (ae_restrict_mem hS_m).mono fun x hx ↦ by
      rw [← hs_eq, Set.mem_iUnion] at hx; obtain ⟨m, hm⟩ := hx
      have h_le : ENNReal.ofReal (g x) ≤ ⨆ k : ℕ, (s k).indicator (ENNReal.ofReal ∘ g) x := by
        simpa [hm] using le_iSup (fun k : ℕ ↦ (s k).indicator (ENNReal.ofReal ∘ g) x) m
      exact le_antisymm h_le (iSup_le fun k ↦ by by_cases hk : x ∈ s k <;> simp [hk])
  rw [lintegral_congr_ae h_sup, lintegral_iSup'
    (fun m ↦ (ENNReal.measurable_ofReal.comp_aemeasurable hg).indicator (hs_m m))
    (Filter.Eventually.of_forall fun x m k hmk ↦ by
      by_cases hm : x ∈ s m <;> simp [hm, fun h ↦ hs_mono hmk h])]
  refine iSup_congr fun m ↦ ?_
  rw [lintegral_indicator (hs_m m), Measure.restrict_restrict (hs_m m),
    Set.inter_eq_left.mpr (hs_sub m)]; rfl

private lemma interactionMorawetz_Ioi_bound {n : ℕ} {I : KOp n} {f : RVec n → RVec n → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t ↦ R⁻¹ * interactionMorawetzBallIntegral f R t)
      (Set.Ioi (0 : ℝ)) volume ∧
    (∫ t in Set.Ioi (0 : ℝ), R⁻¹ * interactionMorawetzBallIntegral f R t) ≤
      (12 / Real.sin morawetzApexAngle ^ 2) * MassEnergy f ^ 2 := by
  by_cases hn : 2 ≤ n
  · obtain ⟨h1, hb1⟩ := shifted_observer_morawetz_bound hsol (morawetzObserver₁ hn R) hR
    obtain ⟨h2, hb2⟩ := shifted_observer_morawetz_bound hsol (morawetzObserver₂ hn R) hR
    obtain ⟨h3, hb3⟩ := shifted_observer_morawetz_bound hsol (morawetzObserver₃ hn R) hR
    have h_pt : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        R⁻¹ * interactionMorawetzBallIntegral f R t ≤
          ((fun t ↦ R⁻¹ * shiftedObserverComplementIntegral f (morawetzObserver₁ hn R)
              R morawetzApexAngle t) +
            (fun t ↦ R⁻¹ * shiftedObserverComplementIntegral f (morawetzObserver₂ hn R)
              R morawetzApexAngle t) +
            (fun t ↦ R⁻¹ * shiftedObserverComplementIntegral f (morawetzObserver₃ hn R)
              R morawetzApexAngle t)) t :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        (mul_le_mul_of_nonneg_left (interactionMorawetzBallIntegral_le_three_observers
          hn hsol hR ht.le) (inv_nonneg.mpr hR.le)).trans_eq (by simp [Pi.add_apply]; ring)
    have h_int : IntegrableOn (fun t ↦ R⁻¹ * interactionMorawetzBallIntegral f R t)
        (Set.Ioi (0 : ℝ)) volume := ((h1.add h2).add h3).mono'
      (aestronglyMeasurable_interactionMorawetzBall_Ioi hsol R)
      (((ae_restrict_mem measurableSet_Ioi).and h_pt).mono fun t ⟨ht, _⟩ ↦ by
        rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hR.le)
          (interactionMorawetzBallIntegral_nonneg hsol ht.le))])
    have h_a1 := integral_add (μ := volume.restrict (Set.Ioi (0 : ℝ))) (h1.add h2) h3
    have h_a2 := integral_add (μ := volume.restrict (Set.Ioi (0 : ℝ))) h1 h2
    have h_mono := integral_mono_ae h_int ((h1.add h2).add h3) h_pt
    simp only [Pi.add_apply] at h_a1 h_a2 h_mono; rw [h_a1, h_a2] at h_mono
    have h_sum : (2 : ℝ) / Real.sin morawetzApexAngle ^ 2 * MassEnergy f ^ 2 +
        2 / Real.sin morawetzApexAngle ^ 2 * MassEnergy f ^ 2 +
        2 / Real.sin morawetzApexAngle ^ 2 * MassEnergy f ^ 2 ≤
        12 / Real.sin morawetzApexAngle ^ 2 * MassEnergy f ^ 2 := by
      rw [show (2 : ℝ) / Real.sin morawetzApexAngle ^ 2 * MassEnergy f ^ 2 +
          2 / Real.sin morawetzApexAngle ^ 2 * MassEnergy f ^ 2 +
          2 / Real.sin morawetzApexAngle ^ 2 * MassEnergy f ^ 2 =
          6 / Real.sin morawetzApexAngle ^ 2 * MassEnergy f ^ 2 by ring]
      gcongr; norm_num
    exact ⟨h_int, by linarith [h_mono, hb1, hb2, hb3, h_sum]⟩
  · let g : ℝ → ℝ := fun t ↦ R⁻¹ * interactionMorawetzBallIntegral f R t
    have hg_meas := aestronglyMeasurable_interactionMorawetzBall_Ioi hsol R
    have h_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ g t :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        mul_nonneg (inv_nonneg.mpr hR.le) (interactionMorawetzBallIntegral_nonneg hsol ht.le)
    have h_lint : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (g t)) ≤
        ENNReal.ofReal (8 * MassEnergy f ^ 2) := by
      rw [lintegral_ofReal_restrict_eq_iSup
        (s := fun m : ℕ ↦ Set.Ioc (0 : ℝ) ((m : ℝ) + 1)) (fun _ ↦ measurableSet_Ioc)
        (fun m k hmk ↦ Set.Ioc_subset_Ioc_right (by gcongr))
        (fun _ ↦ Set.Ioc_subset_Ioi_self) iUnion_Ioc_nat_add_one hg_meas.aemeasurable]
      refine iSup_le fun m ↦ ?_
      have h_m := hsol.interactionMorawetzBall_Ioc_le hR m
      dsimp only [g, interactionMorawetzBallIntegral]
      rw [← ofReal_integral_eq_lintegral_ofReal h_m.1
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
          mul_nonneg (inv_nonneg.mpr hR.le) (interactionMorawetzBallIntegral_nonneg hsol ht.1.le))]
      exact ENNReal.ofReal_le_ofReal h_m.2
    have h_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := ⟨hg_meas, by
      rw [HasFiniteIntegral, lintegral_congr_ae (h_nn.mono fun t ht ↦ Real.eNorm_of_nonneg ht)]
      exact h_lint.trans_lt ENNReal.ofReal_lt_top⟩
    have h_sin_lt : Real.sin morawetzApexAngle < 1 / 20 := by
      simpa [morawetzApexAngle_def] using Real.sin_lt morawetzApexAngle_pos
    have h_coeff : (8 : ℝ) ≤ 12 / Real.sin morawetzApexAngle ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos sin_morawetzApexAngle_pos)).mpr
        (by nlinarith [sin_morawetzApexAngle_pos, h_sin_lt])
    refine ⟨h_int, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nn,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h_lint
    exact h_lint.trans (mul_le_mul_of_nonneg_right h_coeff (sq_nonneg _))

/-- Kinetic interaction Morawetz time-integrability on `(0, ∞)` (Theorem 2.1). -/
theorem IsMesoscopicSolution.integrableOn_interactionMorawetz {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t ↦ R⁻¹ * interactionMorawetzBallIntegral f R t)
      (Set.Ioi (0 : ℝ)) volume :=
  (interactionMorawetz_Ioi_bound hsol hR).1

/-- Kinetic interaction Morawetz estimate (Theorem 2.1): for any spatial dimension
`n` and radius `R > 0`, the time-integrated two-particle relative kinetic energy within
distance `R` scaled by `R⁻¹` is strictly bounded by `W(M(0), E(0))`. -/
theorem IsMesoscopicSolution.interaction_morawetz_estimate {n : ℕ}
    {I : (EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hsol : IsMesoscopicSolution I f) {R : ℝ} (hR : 0 < R) :
    R⁻¹ * ∫ t in Set.Ioi (0 : ℝ), interactionMorawetzBallIntegral f R t <
      interactionMorawetzConstant (totalMass f 0) (totalEnergy f 0) := by
  have h_sum_le := (interactionMorawetz_Ioi_bound hsol hR).2
  rw [← integral_const_mul, interactionMorawetzConstant]; dsimp only [MassEnergy] at h_sum_le
  nlinarith [div_le_div_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 13)
    (sq_nonneg (Real.sin morawetzApexAngle)), sq_nonneg (totalMass f 0 + totalEnergy f 0)]

end KineticInteractionMorawetz

end Papers.arxiv_2109_05004
