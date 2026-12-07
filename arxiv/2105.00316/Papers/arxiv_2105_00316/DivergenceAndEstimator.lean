module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Debolina Paul,
   Swagatam Das, "t-Entropy: A New Measure of Uncertainty with Some Applications",
   arXiv:2105.00316 (v2), https://arxiv.org/abs/2105.00316. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00316.Defs
public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Papers.arxiv_2105_00316.Convexity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# $t$-Divergence, $f$-Divergence Bridges, and Minimum $t$-Divergence Estimator

Formalization of Section 5 and Section 5.1 of Saptarshi Chakraborty, Debolina Paul, and Swagatam
Das, *"t-Entropy: A New Measure of Uncertainty with Some Applications"* (`arXiv:2105.00316v2`),
under standard Lean axioms.

## Main declarations & source correspondence

- `tDivGen`, `convexOn_tDivGen`, `strictConvexOn_tDivGen`: $f$-divergence generator
  $f(t) = t \tan^{-1}(t) - \pi / 4$ (`main.tex:745`).
- `tDivDensity_nonneg`, `tDivDensity_le_pi_div_four`, `tDivDensity_self`,
  `tDivDensity_eq_zero_iff`, `tDivDensity_eq_integral_fDivGen`, `tDivDensity_abs_sub_le`:
  nonnegativity, bound $\pi / 4$, Gibbs equality, $f$-divergence integral, and TV Lipschitz bound
  (`main.tex:745,790`).
- `tDivMeasure_nonneg`, `tDivMeasure_le_pi_div_four`, `tDivMeasure_self`,
  `tDivMeasure_eq_zero_iff`, `tDivMeasure_eq_integral_arctan_of_ac`,
  `tDivMeasure_eq_integral_tDivGen_of_ac`, `tDivMeasure_eq_fDiv`,
  `tDivMeasure_eq_toReal_fDiv_of_ac`: measure-level properties and bridge to
  `InformationTheory.fDiv` under absolute continuity (`main.tex:738-745`).
- `tDivObj`, `IsTEstimatorMinimizer`, `tEstimator`, `abs_tDivObj_sub_le`,
  `abs_tDivObj_min_sub_le`: estimator functional and TV bounds (`main.tex:759-763,790,804-807`).
- `tEstimator_exists`, `tEstimator_tendsto_of_tv`, `tEstimator_self_eq_iff`, `tEstimator_self`:
  Theorem 1 (`main.tex:765-772`), giving existence, TV continuity, and Fisher consistency.
- `witness_theorem1_joint`: non-degenerate continuous parametric family on
  `(ℝ, volume.restrict (Set.Icc 0 1))` witnessing all Theorem 1 hypotheses jointly.
-/

public section

noncomputable section

open scoped Topology ENNReal
open Filter MeasureTheory Real

namespace Papers.arxiv_2105_00316

/-! ### $t$-Divergence generator, basic properties, and $f$-divergence bridges -/

section DivergenceProperties

/-- Generator $f(t) = t \tan^{-1}(t) - \pi / 4$ realizing $t$-divergence as a Csiszár
$f$-divergence when $P \ll Q$ (`main.tex:745`). -/
def tDivGen (t : ℝ) : ℝ := t * Real.arctan t - Real.pi / 4

/-- Definitional unfolding of `tDivGen`. -/
theorem tDivGen_def (t : ℝ) : tDivGen t = t * Real.arctan t - Real.pi / 4 := by rfl

/-- Normalization `tDivGen 1 = 0`. -/
@[simp, grind =]
theorem tDivGen_one : tDivGen 1 = 0 := by rw [tDivGen_def, one_mul, Real.arctan_one, sub_self]

/-- Evaluation at `0`: `tDivGen 0 = -Real.pi / 4`. -/
@[simp, grind =]
theorem tDivGen_zero : tDivGen 0 = -Real.pi / 4 := by
  rw [tDivGen_def, zero_mul, zero_sub, neg_div]

/-- Continuity of `tDivGen` on `ℝ`. -/
theorem continuous_tDivGen : Continuous tDivGen := by
  rw [show tDivGen = fun t : ℝ ↦ t * Real.arctan t - Real.pi / 4 from rfl]
  exact (continuous_id.mul Real.continuous_arctan).sub continuous_const

/-- Strict convexity of `tDivGen` on `ℝ`. -/
theorem strictConvexOn_tDivGen_univ : StrictConvexOn ℝ Set.univ tDivGen := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have h := strictConvexOn_mul_arctan.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [tDivGen_def, tDivGen_def, tDivGen_def]
  linear_combination h + (Real.pi / 4) * hab

/-- Strict convexity of `tDivGen` on `(0, ∞)`. -/
theorem strictConvexOn_tDivGen : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) tDivGen :=
  strictConvexOn_tDivGen_univ.subset (Set.subset_univ _) (convex_Ioi 0)

/-- Convexity of `tDivGen` on `(0, ∞)`. -/
theorem convexOn_tDivGen : ConvexOn ℝ (Set.Ioi (0 : ℝ)) tDivGen :=
  strictConvexOn_tDivGen.convexOn

/-- Supporting tangent-line lower bound at `1`: for all `t ≥ 0`,
`(Real.pi / 4 + 1 / 2) * (t - 1) ≤ tDivGen t`. -/
theorem tDivGen_ge_subgrad {t : ℝ} (ht : 0 ≤ t) :
    (Real.pi / 4 + 1 / 2) * (t - 1) ≤ tDivGen t := by
  have h := tDivKern_ge_affine ht zero_le_one
  rw [tDivGen_def]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have harc : Real.pi / 2 - Real.arctan (1 / t) = Real.arctan t := by
      rw [one_div, Real.arctan_inv_of_pos ht_pos]; ring
    rw [harc] at h; linarith

/-- Strong measurability of `x ↦ tDivKern (p x) (q x)` from `AEStronglyMeasurable` inputs. -/
theorem aestronglyMeasurable_tDivKern {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} (hp : AEStronglyMeasurable p μ) (hq : AEStronglyMeasurable q μ) :
    AEStronglyMeasurable (fun x ↦ tDivKern (p x) (q x)) μ := by
  have hmeas : AEMeasurable (fun x ↦ p x * (Real.pi / 2 - Real.arctan (q x / p x))) μ :=
    hp.aemeasurable.mul (aemeasurable_const.sub
      (Real.continuous_arctan.measurable.comp_aemeasurable
        (hq.aemeasurable.div hp.aemeasurable)))
  simpa only [← tDivKern_def] using hmeas.aestronglyMeasurable

/-- Integrability of `x ↦ tDivKern (p x) (q x)` whenever `p` is `μ`-integrable and `q` is
`AEStronglyMeasurable`. -/
theorem tDivDensity_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} (hp : Integrable p μ) (hq : AEStronglyMeasurable q μ) :
    Integrable (fun x ↦ tDivKern (p x) (q x)) μ := by
  refine (hp.abs.const_mul Real.pi).mono'
    (aestronglyMeasurable_tDivKern hp.aestronglyMeasurable hq) ?_
  filter_upwards with x; rw [Real.norm_eq_abs]; exact abs_tDivKern_le (p x) (q x)

/-- Nonnegativity of density-level $t$-divergence: `0 ≤ tDivDensity μ p q` for nonnegative
densities `p, q` integrating to `1`. -/
theorem tDivDensity_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : α → ℝ}
    (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hq_nn : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp_one : ∫ x, p x ∂μ = 1) (hq_one : ∫ x, q x ∂μ = 1) :
    0 ≤ tDivDensity μ p q := by
  rw [tDivDensity_def]
  have hint_aff : Integrable (fun x ↦ (Real.pi / 4 + 1 / 2) * p x - (1 / 2) * q x) μ :=
    (hp_int.const_mul _).sub (hq_int.const_mul _)
  have hae : (fun x ↦ (Real.pi / 4 + 1 / 2) * p x - (1 / 2) * q x) ≤ᵐ[μ]
      fun x ↦ tDivKern (p x) (q x) := by
    filter_upwards [hp_nn, hq_nn] with x hp hq
    rw [tDivKern_def]; exact tDivKern_ge_affine hp hq
  have hle := integral_mono_ae hint_aff
    (tDivDensity_integrable hp_int hq_int.aestronglyMeasurable) hae
  rw [integral_sub (hp_int.const_mul _) (hq_int.const_mul _),
    integral_const_mul, integral_const_mul, hp_one, hq_one] at hle
  linarith

/-- Upper bound `tDivDensity μ p q ≤ Real.pi / 4` for nonnegative densities with `∫ p = 1`. -/
theorem tDivDensity_le_pi_div_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hq_nn : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_meas : AEStronglyMeasurable q μ)
    (hp_one : ∫ x, p x ∂μ = 1) :
    tDivDensity μ p q ≤ Real.pi / 4 := by
  rw [tDivDensity_def]
  have hae : (fun x ↦ tDivKern (p x) (q x)) ≤ᵐ[μ] fun x ↦ p x * (Real.pi / 2) := by
    filter_upwards [hp_nn, hq_nn] with x hp hq; exact tDivKern_le_pi_div_two_mul hp hq
  have hle := integral_mono_ae (tDivDensity_integrable hp_int hq_meas)
    (hp_int.mul_const (Real.pi / 2)) hae
  rw [integral_mul_const, hp_one, one_mul] at hle; linarith

/-- Self-divergence vanishes: `tDivDensity μ p p = 0` for any nonnegative density `p` with
`∫ x, p x ∂μ = 1`. -/
theorem tDivDensity_self {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hp_one : ∫ x, p x ∂μ = 1) :
    tDivDensity μ p p = 0 := by
  rw [tDivDensity_def]
  have hae : (fun x ↦ tDivKern (p x) (p x)) =ᵐ[μ] fun x ↦ p x * (Real.pi / 4) := by
    filter_upwards [hp_nn] with x hp; exact tDivKern_self hp
  rw [integral_congr_ae hae, integral_mul_const, hp_one, one_mul, sub_self]

/-- Gibbs equality characterization for densities: for nonnegative probability densities `p, q`,
`tDivDensity μ p q = 0 ↔ p =ᵐ[μ] q`. -/
theorem tDivDensity_eq_zero_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hq_nn : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp_one : ∫ x, p x ∂μ = 1) (hq_one : ∫ x, q x ∂μ = 1) :
    tDivDensity μ p q = 0 ↔ p =ᵐ[μ] q := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · let diff : α → ℝ := fun x ↦
      tDivKern (p x) (q x) - ((Real.pi / 4 + 1 / 2) * p x - (1 / 2) * q x)
    have hint_kern := tDivDensity_integrable hp_int hq_int.aestronglyMeasurable
    have hint_aff : Integrable (fun x ↦ (Real.pi / 4 + 1 / 2) * p x - (1 / 2) * q x) μ :=
      (hp_int.const_mul _).sub (hq_int.const_mul _)
    have hdiff_nn : 0 ≤ᵐ[μ] diff := by
      filter_upwards [hp_nn, hq_nn] with x hp hq
      change 0 ≤ tDivKern (p x) (q x) - ((Real.pi / 4 + 1 / 2) * p x - (1 / 2) * q x)
      rw [sub_nonneg, tDivKern_def]; exact tDivKern_ge_affine hp hq
    have hdiff_zero : ∫ x, diff x ∂μ = 0 := by
      change ∫ x, (tDivKern (p x) (q x) - ((Real.pi / 4 + 1 / 2) * p x - (1 / 2) * q x)) ∂μ = 0
      rw [integral_sub hint_kern hint_aff,
        integral_sub (hp_int.const_mul _) (hq_int.const_mul _),
        integral_const_mul, integral_const_mul, hp_one, hq_one]
      rw [tDivDensity_def] at h0; linarith
    have hdiff_ae := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hint_kern.sub hint_aff)).mp
      hdiff_zero
    filter_upwards [hp_nn, hq_nn, hdiff_ae] with x hp hq hx
    have heq : (Real.pi / 4 + 1 / 2) * p x - (1 / 2) * q x =
        p x * (Real.pi / 2 - Real.arctan (q x / p x)) := by
      change tDivKern (p x) (q x) - ((Real.pi / 4 + 1 / 2) * p x - (1 / 2) * q x) = 0 at hx
      rw [← tDivKern_def]; linarith
    exact (tDivKern_ge_affine_eq_iff hp hq).mp heq
  · have hcongr : tDivDensity μ p q = tDivDensity μ p p := by
      rw [tDivDensity_def, tDivDensity_def]
      exact congrArg (· - Real.pi / 4)
        (integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx]))
    rw [hcongr]; exact tDivDensity_self hp_nn hp_one

/-- Uniform total-variation Lipschitz bound for `tDivDensity` (`main.tex:790`):
`|tDivDensity μ g₁ q - tDivDensity μ g₂ q| ≤ 2 * ∫ x, |g₁ x - g₂ x| ∂μ`. -/
theorem tDivDensity_abs_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ q : α → ℝ} (hg₁_nn : ∀ᵐ x ∂μ, 0 ≤ g₁ x) (hg₂_nn : ∀ᵐ x ∂μ, 0 ≤ g₂ x)
    (hq_nn : ∀ᵐ x ∂μ, 0 ≤ q x) (hg₁_int : Integrable g₁ μ) (hg₂_int : Integrable g₂ μ)
    (hq_meas : AEStronglyMeasurable q μ) :
    |tDivDensity μ g₁ q - tDivDensity μ g₂ q| ≤ 2 * ∫ x, |g₁ x - g₂ x| ∂μ := by
  have hint_sub : Integrable (fun x ↦ tDivKern (g₁ x) (q x) - tDivKern (g₂ x) (q x)) μ :=
    (tDivDensity_integrable hg₁_int hq_meas).sub (tDivDensity_integrable hg₂_int hq_meas)
  rw [tDivDensity_def, tDivDensity_def, show (∫ x, tDivKern (g₁ x) (q x) ∂μ) - Real.pi / 4 -
      ((∫ x, tDivKern (g₂ x) (q x) ∂μ) - Real.pi / 4) =
      ∫ x, (tDivKern (g₁ x) (q x) - tDivKern (g₂ x) (q x)) ∂μ by
    rw [integral_sub (tDivDensity_integrable hg₁_int hq_meas)
      (tDivDensity_integrable hg₂_int hq_meas)]; ring]
  have hae : (fun x ↦ |tDivKern (g₁ x) (q x) - tDivKern (g₂ x) (q x)|) ≤ᵐ[μ]
      fun x ↦ 2 * |g₁ x - g₂ x| := by
    filter_upwards [hg₁_nn, hg₂_nn, hq_nn] with x h1 h2 hq
    rw [tDivKern_def, tDivKern_def]; exact abs_tDivKern_sub_le h1 h2 hq
  calc |∫ x, (tDivKern (g₁ x) (q x) - tDivKern (g₂ x) (q x)) ∂μ|
      ≤ ∫ x, |tDivKern (g₁ x) (q x) - tDivKern (g₂ x) (q x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, 2 * |g₁ x - g₂ x| ∂μ :=
        integral_mono_ae hint_sub.abs ((hg₁_int.sub hg₂_int).abs.const_mul 2) hae
    _ = 2 * ∫ x, |g₁ x - g₂ x| ∂μ := integral_const_mul _ _

/-- Density-level representation as a Csiszár $f$-divergence integral (`main.tex:745`):
when `p` is dominated by `q` (`∀ᵐ x ∂μ, q x = 0 → p x = 0`),
`tDivDensity μ p q = ∫ x, q x * tDivGen (p x / q x) ∂μ`. -/
theorem tDivDensity_eq_integral_fDivGen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hq_nn : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ) (hq_one : ∫ x, q x ∂μ = 1)
    (hac : ∀ᵐ x ∂μ, q x = 0 → p x = 0) :
    tDivDensity μ p q = ∫ x, q x * tDivGen (p x / q x) ∂μ := by
  have hae : (fun x ↦ q x * tDivGen (p x / q x)) =ᵐ[μ]
      fun x ↦ tDivKern (p x) (q x) - (Real.pi / 4) * q x := by
    filter_upwards [hp_nn, hq_nn, hac] with x hp hq h0
    rcases hq.eq_or_lt with hq0 | hq_pos
    · simp [hq0.symm, h0 hq0.symm]
    · rw [tDivGen_def, tDivKern_eq_perspective hp hq_pos]; ring
  rw [integral_congr_ae hae,
    integral_sub (tDivDensity_integrable hp_int hq_int.aestronglyMeasurable) (hq_int.const_mul _),
    integral_const_mul, hq_one, mul_one, tDivDensity_def]

/-- Nonnegativity of measure-level $t$-divergence for probability measures `P, Q ≪ μ`. -/
theorem tDivMeasure_nonneg {α : Type*} [MeasurableSpace α] {μ P Q : Measure α}
    [SigmaFinite μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P ≪ μ) (hQ : Q ≪ μ) : 0 ≤ tDivMeasure μ P Q := by
  rw [tDivMeasure_def]
  exact tDivDensity_nonneg (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) Measure.integrable_toReal_rnDeriv
    Measure.integrable_toReal_rnDeriv (by rw [Measure.integral_toReal_rnDeriv hP, probReal_univ])
    (by rw [Measure.integral_toReal_rnDeriv hQ, probReal_univ])

/-- Upper bound `tDivMeasure μ P Q ≤ Real.pi / 4` for `P ≪ μ` (`P` a probability measure). -/
theorem tDivMeasure_le_pi_div_four {α : Type*} [MeasurableSpace α] {μ P Q : Measure α}
    [SigmaFinite μ] [IsProbabilityMeasure P] (hP : P ≪ μ) :
    tDivMeasure μ P Q ≤ Real.pi / 4 := by
  rw [tDivMeasure_def]
  exact tDivDensity_le_pi_div_four (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) Measure.integrable_toReal_rnDeriv
    ((Q.measurable_rnDeriv μ).ennreal_toReal.aestronglyMeasurable)
    (by rw [Measure.integral_toReal_rnDeriv hP, probReal_univ])

/-- Self-divergence vanishes for any probability measure `P ≪ μ`. -/
theorem tDivMeasure_self {α : Type*} [MeasurableSpace α] {μ P : Measure α}
    [SigmaFinite μ] [IsProbabilityMeasure P] (hP : P ≪ μ) : tDivMeasure μ P P = 0 := by
  rw [tDivMeasure_def]
  exact tDivDensity_self (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    (by rw [Measure.integral_toReal_rnDeriv hP, probReal_univ])

/-- Gibbs equality characterization at measure level: for probability measures `P, Q ≪ μ`,
`tDivMeasure μ P Q = 0 ↔ P = Q`. -/
theorem tDivMeasure_eq_zero_iff {α : Type*} [MeasurableSpace α] {μ P Q : Measure α}
    [SigmaFinite μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P ≪ μ) (hQ : Q ≪ μ) : tDivMeasure μ P Q = 0 ↔ P = Q := by
  rw [tDivMeasure_def, tDivDensity_eq_zero_iff
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    Measure.integrable_toReal_rnDeriv Measure.integrable_toReal_rnDeriv
    (by rw [Measure.integral_toReal_rnDeriv hP, probReal_univ])
    (by rw [Measure.integral_toReal_rnDeriv hQ, probReal_univ])]
  refine ⟨fun hae ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hrn : P.rnDeriv μ =ᵐ[μ] Q.rnDeriv μ := by
    filter_upwards [hae, P.rnDeriv_ne_top μ, Q.rnDeriv_ne_top μ] with x hx hp hq
    exact (ENNReal.toReal_eq_toReal_iff' hp hq).mp hx
  rw [← Measure.withDensity_rnDeriv_eq P μ hP, ← Measure.withDensity_rnDeriv_eq Q μ hQ,
    withDensity_congr_ae hrn]

/-- Representation of `tDivMeasure` when `P ≪ Q ≪ μ` (`main.tex:743`):
`tDivMeasure μ P Q = (∫ x, Real.arctan ((P.rnDeriv Q x).toReal) ∂P) - Real.pi / 4`. -/
theorem tDivMeasure_eq_integral_arctan_of_ac {α : Type*} [MeasurableSpace α] {μ P Q : Measure α}
    [SigmaFinite μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQμ : Q ≪ μ) :
    tDivMeasure μ P Q = (∫ x, Real.arctan ((P.rnDeriv Q x).toReal) ∂P) - Real.pi / 4 := by
  rw [tDivMeasure_def, tDivDensity_def]
  have hchain : (fun x ↦ tDivKern (P.rnDeriv μ x).toReal (Q.rnDeriv μ x).toReal) =ᵐ[μ]
      fun x ↦ (Q.rnDeriv μ x).toReal *
        ((P.rnDeriv Q x).toReal * Real.arctan (P.rnDeriv Q x).toReal) := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := μ) hPQ] with x hx
    have hmul : (P.rnDeriv μ x).toReal = (P.rnDeriv Q x).toReal * (Q.rnDeriv μ x).toReal := by
      rw [← ENNReal.toReal_mul]; exact congrArg ENNReal.toReal hx.symm
    rw [hmul]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q.rnDeriv μ x)) with hq0 | hq_pos
    · simp [← hq0]
    · rw [tDivKern_eq_perspective (mul_nonneg ENNReal.toReal_nonneg hq_pos.le) hq_pos,
        mul_div_cancel_right₀ _ hq_pos.ne']
  rw [integral_congr_ae hchain, integral_toReal_rnDeriv_mul hQμ, integral_toReal_rnDeriv_mul hPQ]

private lemma integrable_rnDeriv_mul_arctan {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsFiniteMeasure P] :
    Integrable (fun x ↦ (P.rnDeriv Q x).toReal * Real.arctan (P.rnDeriv Q x).toReal) Q := by
  have hrn_int : Integrable (fun x ↦ (P.rnDeriv Q x).toReal) Q :=
    Measure.integrable_toReal_rnDeriv
  refine (hrn_int.abs.const_mul (Real.pi / 2)).mono' ?_ ?_
  · exact (hrn_int.aestronglyMeasurable.aemeasurable.mul
      (Real.continuous_arctan.measurable.comp_aemeasurable
        hrn_int.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, mul_comm (|(P.rnDeriv Q x).toReal|)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,
      (Real.arctan_lt_pi_div_two _).le⟩) (abs_nonneg _)

/-- Representation of `tDivMeasure` as $\int f(dP/dQ)\,dQ$ when `P ≪ Q ≪ μ` (`main.tex:745`). -/
theorem tDivMeasure_eq_integral_tDivGen_of_ac {α : Type*} [MeasurableSpace α] {μ P Q : Measure α}
    [SigmaFinite μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQμ : Q ≪ μ) :
    tDivMeasure μ P Q = ∫ x, tDivGen ((P.rnDeriv Q x).toReal) ∂Q := by
  rw [tDivMeasure_eq_integral_arctan_of_ac hPQ hQμ, ← integral_toReal_rnDeriv_mul hPQ]
  symm; simp_rw [tDivGen_def]
  rw [integral_sub (integrable_rnDeriv_mul_arctan P Q) (integrable_const (Real.pi / 4)),
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Bridge between `tDivMeasure` and `InformationTheory.fDiv tDivGen P Q` when `P ≪ Q ≪ μ`
(`main.tex:745`). -/
theorem tDivMeasure_eq_fDiv {α : Type*} [MeasurableSpace α] {μ P Q : Measure α}
    [SigmaFinite μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQμ : Q ≪ μ) :
    ENNReal.ofReal (tDivMeasure μ P Q) = InformationTheory.fDiv tDivGen P Q := by
  let a : ℝ := Real.pi / 4 + 1 / 2
  have ha : ∀ t > 0, a * (t - 1) ≤ tDivGen t := fun _ ht ↦ tDivGen_ge_subgrad ht.le
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad convexOn_tDivGen tDivGen_one ha hPQ]
  let φ : ℝ → ℝ := fun t ↦ t * Real.arctan t - a * t + 1 / 2
  have hφ_eq : ∀ t : ℝ, tDivGen t - a * (t - 1) = φ t := fun t ↦ by
    rw [tDivGen_def]; dsimp only [φ, a]; ring
  have hsh_eq : ∀ {t : ℝ}, 0 ≤ t →
      InformationTheory.fDivShifted tDivGen a t = ENNReal.ofReal (φ t) := fun {t} ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hcont_sh := ((InformationTheory.continuousOn_fDivShifted convexOn_tDivGen tDivGen_one
          ha).continuousWithinAt (Set.mem_Ici.mpr le_rfl)).mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have hcont_φ : Continuous (fun s : ℝ ↦ ENNReal.ofReal (φ s)) :=
        ENNReal.continuous_ofReal.comp (((continuous_id.mul Real.continuous_arctan).sub
          (continuous_const.mul continuous_id)).add continuous_const)
      have hev : InformationTheory.fDivShifted tDivGen a =ᶠ[𝓝[>] 0]
          fun s ↦ ENNReal.ofReal (φ s) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [InformationTheory.fDivShifted_of_pos tDivGen a hs, hφ_eq s]
      exact tendsto_nhds_unique (hcont_sh.congr' hev)
        ((hcont_φ.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
    · rw [InformationTheory.fDivShifted_of_pos tDivGen a ht_pos, hφ_eq t]
  have hrn_int : Integrable (fun x ↦ (P.rnDeriv Q x).toReal) Q :=
    Measure.integrable_toReal_rnDeriv
  have harc_int := integrable_rnDeriv_mul_arctan P Q
  have hφ_int : Integrable (fun x ↦ φ (P.rnDeriv Q x).toReal) Q :=
    (harc_int.sub (hrn_int.const_mul a)).add (integrable_const (1 / 2))
  have hφ_nn : ∀ᵐ x ∂Q, 0 ≤ φ (P.rnDeriv Q x).toReal := ae_of_all _ fun _ ↦ by
    rw [← hφ_eq, sub_nonneg]; exact tDivGen_ge_subgrad ENNReal.toReal_nonneg
  rw [lintegral_congr fun x ↦ hsh_eq ENNReal.toReal_nonneg,
    ← ofReal_integral_eq_lintegral_ofReal hφ_int hφ_nn]
  congr 1
  rw [tDivMeasure_eq_integral_arctan_of_ac hPQ hQμ, ← integral_toReal_rnDeriv_mul hPQ]
  symm; dsimp only [φ]
  have hint1 : Integrable (fun x ↦ (P.rnDeriv Q x).toReal * Real.arctan (P.rnDeriv Q x).toReal -
      a * (P.rnDeriv Q x).toReal) Q := harc_int.sub (hrn_int.const_mul a)
  rw [integral_add hint1 (integrable_const (1 / 2)),
    integral_sub harc_int (hrn_int.const_mul a), integral_const_mul,
    Measure.integral_toReal_rnDeriv hPQ, probReal_univ, integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  dsimp only [a]; ring

/-- Real-valued $f$-divergence bridge when `P ≪ Q ≪ μ`:
`tDivMeasure μ P Q = (InformationTheory.fDiv tDivGen P Q).toReal`. -/
theorem tDivMeasure_eq_toReal_fDiv_of_ac {α : Type*} [MeasurableSpace α] {μ P Q : Measure α}
    [SigmaFinite μ] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hQμ : Q ≪ μ) :
    tDivMeasure μ P Q = (InformationTheory.fDiv tDivGen P Q).toReal := by
  rw [← tDivMeasure_eq_fDiv hPQ hQμ,
    ENNReal.toReal_ofReal (tDivMeasure_nonneg (hPQ.trans hQμ) hQμ)]

end DivergenceProperties

/-! ### Minimum $t$-divergence estimator and Theorem 1 (`Section 5.1`, `main.tex:759-812`) -/

section TEstimator

/-- Objective function $\theta \mapsto D_t(g \Vert f_\theta)$ (`main.tex:760`). -/
def tDivObj {α P : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ)
    (f : P → α → ℝ) (θ : P) : ℝ := tDivDensity μ g (f θ)

/-- Definitional unfolding of `tDivObj`. -/
theorem tDivObj_def {α P : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ)
    (f : P → α → ℝ) (θ : P) : tDivObj μ g f θ = tDivDensity μ g (f θ) := by rfl

/-- Minimizer predicate for the minimum $t$-divergence estimator (`main.tex:760`):
$\theta \in \Theta$ and $D_t(g \Vert f_\theta) \le D_t(g \Vert f_t)$ for all $t \in \Theta$. -/
def IsTEstimatorMinimizer {α P : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ)
    (f : P → α → ℝ) (Θ : Set P) (θ : P) : Prop :=
  θ ∈ Θ ∧ ∀ t ∈ Θ, tDivObj μ g f θ ≤ tDivObj μ g f t

/-- Definitional unfolding of `IsTEstimatorMinimizer`. -/
theorem isTEstimatorMinimizer_def {α P : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ)
    (f : P → α → ℝ) (Θ : Set P) (θ : P) :
    IsTEstimatorMinimizer μ g f Θ θ ↔ θ ∈ Θ ∧ ∀ t ∈ Θ, tDivObj μ g f θ ≤ tDivObj μ g f t := by
  rfl

/-- Selected minimum $t$-divergence functional $T(G) \in \Theta$ (`main.tex:760`). -/
def tEstimator {α P : Type*} [MeasurableSpace α] [Nonempty P] (μ : Measure α) (g : α → ℝ)
    (f : P → α → ℝ) (Θ : Set P) : P := Classical.epsilon (IsTEstimatorMinimizer μ g f Θ)

/-- Definitional unfolding of `tEstimator`. -/
theorem tEstimator_def {α P : Type*} [MeasurableSpace α] [Nonempty P] (μ : Measure α) (g : α → ℝ)
    (f : P → α → ℝ) (Θ : Set P) :
    tEstimator μ g f Θ = Classical.epsilon (IsTEstimatorMinimizer μ g f Θ) := by rfl

/-- Whenever a minimizer exists on `Θ`, `tEstimator μ g f Θ` is a minimizer. -/
theorem isTEstimatorMinimizer_tEstimator {α P : Type*} [MeasurableSpace α] [Nonempty P]
    {μ : Measure α} {g : α → ℝ} {f : P → α → ℝ} {Θ : Set P}
    (h : ∃ θ, IsTEstimatorMinimizer μ g f Θ θ) :
    IsTEstimatorMinimizer μ g f Θ (tEstimator μ g f Θ) := Classical.epsilon_spec h

/-- Continuity of `θ ↦ tDivObj μ g f θ` on `Θ` via dominated convergence (`main.tex:776-780`). -/
theorem continuousOn_tDivObj {α P : Type*} [MeasurableSpace α] [TopologicalSpace P]
    [FirstCountableTopology P] {μ : Measure α} {g : α → ℝ} {f : P → α → ℝ} {Θ : Set P}
    (hg_int : Integrable g μ) (hf_meas : ∀ θ ∈ Θ, AEStronglyMeasurable (f θ) μ)
    (hf_cont : ∀ᵐ x ∂μ, ContinuousOn (fun θ ↦ f θ x) Θ) :
    ContinuousOn (tDivObj μ g f) Θ := by
  intro θ₀ hθ₀
  change Tendsto (fun θ ↦ tDivDensity μ g (f θ)) (𝓝[Θ] θ₀) (𝓝 (tDivDensity μ g (f θ₀)))
  simp_rw [tDivDensity_def]
  refine Filter.Tendsto.sub ?_ tendsto_const_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ Real.pi * |g x|) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with θ hθ
    exact aestronglyMeasurable_tDivKern hg_int.aestronglyMeasurable (hf_meas θ hθ)
  · filter_upwards with θ; filter_upwards with x
    rw [Real.norm_eq_abs]; exact abs_tDivKern_le (g x) (f θ x)
  · exact hg_int.abs.const_mul Real.pi
  · filter_upwards [hf_cont] with x hx
    have hkern_cont : Continuous (fun y : ℝ ↦ tDivKern (g x) y) := by
      simp_rw [tDivKern_def]
      exact continuous_const.mul
        (continuous_const.sub (Real.continuous_arctan.comp (continuous_id.div_const (g x))))
    exact (hkern_cont.continuousAt (x := f θ₀ x)).tendsto.comp (hx θ₀ hθ₀)

/-- Existence of a minimum $t$-divergence minimizer on a compact nonempty parameter set. -/
theorem exists_isTEstimatorMinimizer {α P : Type*} [MeasurableSpace α] [TopologicalSpace P]
    [FirstCountableTopology P] {μ : Measure α} {g : α → ℝ} {f : P → α → ℝ} {Θ : Set P}
    (hΘ_ne : Θ.Nonempty) (hΘ_cpct : IsCompact Θ) (hg_int : Integrable g μ)
    (hf_meas : ∀ θ ∈ Θ, AEStronglyMeasurable (f θ) μ)
    (hf_cont : ∀ᵐ x ∂μ, ContinuousOn (fun θ ↦ f θ x) Θ) :
    ∃ θ, IsTEstimatorMinimizer μ g f Θ θ := by
  obtain ⟨θ, hθ_mem, hθ_min⟩ :=
    hΘ_cpct.exists_isMinOn hΘ_ne (continuousOn_tDivObj hg_int hf_meas hf_cont)
  exact ⟨θ, hθ_mem, fun t ht ↦ hθ_min ht⟩

/-- **Theorem 1, Part 1** (`main.tex:768`): for a nonempty compact subset `Θ ⊆ ℝ^p`, `tEstimator`
exists and minimizes `tDivObj μ g f` over `Θ`. -/
theorem tEstimator_exists {α : Type*} {p : ℕ} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {f : EuclideanSpace ℝ (Fin p) → α → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hΘ_ne : Θ.Nonempty) (hΘ_cpct : IsCompact Θ) (hg_int : Integrable g μ)
    (hf_meas : ∀ θ ∈ Θ, AEStronglyMeasurable (f θ) μ)
    (hf_cont : ∀ᵐ x ∂μ, ContinuousOn (fun θ ↦ f θ x) Θ) :
    IsTEstimatorMinimizer μ g f Θ (tEstimator μ g f Θ) :=
  isTEstimatorMinimizer_tEstimator
    (exists_isTEstimatorMinimizer hΘ_ne hΘ_cpct hg_int hf_meas hf_cont)

/-- Uniform $L^1$ / total-variation perturbation bound on `tDivObj` (`main.tex:790`):
for any parameter `t ∈ Θ`, `|tDivObj μ g₁ f t - tDivObj μ g₂ f t| ≤ 2 * ∫ x, |g₁ x - g₂ x| ∂μ`. -/
theorem abs_tDivObj_sub_le {α P : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ : α → ℝ} {f : P → α → ℝ} (hg₁_nn : ∀ᵐ x ∂μ, 0 ≤ g₁ x)
    (hg₂_nn : ∀ᵐ x ∂μ, 0 ≤ g₂ x) (hg₁_int : Integrable g₁ μ) (hg₂_int : Integrable g₂ μ)
    {t : P} (ht_nn : ∀ᵐ x ∂μ, 0 ≤ f t x) (ht_meas : AEStronglyMeasurable (f t) μ) :
    |tDivObj μ g₁ f t - tDivObj μ g₂ f t| ≤ 2 * ∫ x, |g₁ x - g₂ x| ∂μ :=
  tDivDensity_abs_sub_le hg₁_nn hg₂_nn ht_nn hg₁_int hg₂_int ht_meas

/-- Stability of the minimum divergence value under $L^1$ perturbations (`main.tex:804-807`):
if `θ₁` minimizes `tDivObj μ g₁ f` on `Θ` and `θ₂` minimizes `tDivObj μ g₂ f` on `Θ`, then
`|tDivObj μ g₁ f θ₁ - tDivObj μ g₂ f θ₂| ≤ 2 * ∫ x, |g₁ x - g₂ x| ∂μ`. -/
theorem abs_tDivObj_min_sub_le {α P : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ : α → ℝ} {f : P → α → ℝ} {Θ : Set P} {θ₁ θ₂ : P}
    (hg₁_nn : ∀ᵐ x ∂μ, 0 ≤ g₁ x) (hg₂_nn : ∀ᵐ x ∂μ, 0 ≤ g₂ x)
    (hg₁_int : Integrable g₁ μ) (hg₂_int : Integrable g₂ μ)
    (hf_nn : ∀ t ∈ Θ, ∀ᵐ x ∂μ, 0 ≤ f t x)
    (hf_meas : ∀ t ∈ Θ, AEStronglyMeasurable (f t) μ)
    (hθ₁ : IsTEstimatorMinimizer μ g₁ f Θ θ₁) (hθ₂ : IsTEstimatorMinimizer μ g₂ f Θ θ₂) :
    |tDivObj μ g₁ f θ₁ - tDivObj μ g₂ f θ₂| ≤ 2 * ∫ x, |g₁ x - g₂ x| ∂μ := by
  have hbd1 := abs_tDivObj_sub_le hg₁_nn hg₂_nn hg₁_int hg₂_int
    (hf_nn θ₁ hθ₁.1) (hf_meas θ₁ hθ₁.1)
  have hbd2 := abs_tDivObj_sub_le hg₁_nn hg₂_nn hg₁_int hg₂_int
    (hf_nn θ₂ hθ₂.1) (hf_meas θ₂ hθ₂.1)
  have h1 := hθ₁.2 θ₂ hθ₂.1; have h2 := hθ₂.2 θ₁ hθ₁.1
  rw [abs_le] at hbd1 hbd2 ⊢; constructor <;> linarith

/-- Total-variation continuity of minimizers on a compact parameter space (`main.tex:769`):
if `θ` is the unique minimizer of `tDivObj μ g f` on compact `Θ`, and `θ_n` minimizes
`tDivObj μ (g_n n) f` on `Θ` with `∫ |g_n n - g| ∂μ → 0`, then `θ_n → θ`. -/
theorem tendsto_isTEstimatorMinimizer_of_tv {α P : Type*} [MeasurableSpace α]
    [TopologicalSpace P] [FirstCountableTopology P] {μ : Measure α}
    {g : α → ℝ} {g_n : ℕ → α → ℝ} {f : P → α → ℝ} {Θ : Set P} {θ : P} {θ_n : ℕ → P}
    (hΘ_cpct : IsCompact Θ)
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hg_int : Integrable g μ)
    (hgn_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ g_n n x) (hgn_int : ∀ n, Integrable (g_n n) μ)
    (hf_nn : ∀ t ∈ Θ, ∀ᵐ x ∂μ, 0 ≤ f t x)
    (hf_meas : ∀ t ∈ Θ, AEStronglyMeasurable (f t) μ)
    (hf_cont : ∀ᵐ x ∂μ, ContinuousOn (fun t ↦ f t x) Θ)
    (htv : Tendsto (fun n ↦ ∫ x, |g_n n x - g x| ∂μ) atTop (𝓝 0))
    (hθ : IsTEstimatorMinimizer μ g f Θ θ)
    (hθ_uniq : ∀ t, IsTEstimatorMinimizer μ g f Θ t → t = θ)
    (hθn : ∀ n, IsTEstimatorMinimizer μ (g_n n) f Θ (θ_n n)) :
    Tendsto θ_n atTop (𝓝 θ) := by
  have hcont := continuousOn_tDivObj hg_int hf_meas hf_cont
  have hval_lim : Tendsto (fun n ↦ tDivObj μ g f (θ_n n)) atTop (𝓝 (tDivObj μ g f θ)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [htv.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity)] with n hn
    have h1 := abs_tDivObj_sub_le (hgn_nn n) hg_nn (hgn_int n) hg_int
      (hf_nn (θ_n n) (hθn n).1) (hf_meas (θ_n n) (hθn n).1)
    have h2 := abs_tDivObj_min_sub_le (hgn_nn n) hg_nn (hgn_int n) hg_int hf_nn hf_meas (hθn n) hθ
    rw [Real.dist_eq]
    calc |tDivObj μ g f (θ_n n) - tDivObj μ g f θ|
        ≤ |tDivObj μ g f (θ_n n) - tDivObj μ (g_n n) f (θ_n n)| +
            |tDivObj μ (g_n n) f (θ_n n) - tDivObj μ g f θ| := abs_sub_le _ _ _
      _ = |tDivObj μ (g_n n) f (θ_n n) - tDivObj μ g f (θ_n n)| +
            |tDivObj μ (g_n n) f (θ_n n) - tDivObj μ g f θ| := by rw [abs_sub_comm]
      _ ≤ 4 * ∫ x, |g_n n x - g x| ∂μ := by linarith
      _ < ε := by linarith
  rw [tendsto_nhds]; intro U hU hθU
  by_cases hne : (Θ \ U).Nonempty
  · obtain ⟨θ', hθ'_mem, hθ'_min⟩ :=
      (hΘ_cpct.diff hU).exists_isMinOn hne (hcont.mono Set.sdiff_subset)
    have hlt : tDivObj μ g f θ < tDivObj μ g f θ' := lt_of_not_ge fun h ↦
      hθ'_mem.2 (hθ_uniq θ' ⟨hθ'_mem.1, fun t ht ↦ h.trans (hθ.2 t ht)⟩ ▸ hθU)
    filter_upwards [hval_lim.eventually_lt_const hlt] with n hn
    by_contra hnot
    exact absurd (hθ'_min ⟨(hθn n).1, hnot⟩) (not_le.mpr hn)
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    exact Eventually.of_forall fun n ↦ hne (hθn n).1

/-- **Theorem 1, Part 2** (`main.tex:769`): for a compact subset `Θ ⊆ ℝ^p`, if `θ` is the unique
minimizer of `tDivObj μ g f` on `Θ` and `∫ |g_n n - g| ∂μ → 0`, then
`tEstimator μ (g_n n) f Θ → θ`. -/
theorem tEstimator_tendsto_of_tv {α : Type*} {p : ℕ} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {g_n : ℕ → α → ℝ}
    {f : EuclideanSpace ℝ (Fin p) → α → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {θ : EuclideanSpace ℝ (Fin p)}
    (hΘ_cpct : IsCompact Θ)
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hg_int : Integrable g μ)
    (hgn_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ g_n n x) (hgn_int : ∀ n, Integrable (g_n n) μ)
    (hf_nn : ∀ t ∈ Θ, ∀ᵐ x ∂μ, 0 ≤ f t x)
    (hf_meas : ∀ t ∈ Θ, AEStronglyMeasurable (f t) μ)
    (hf_cont : ∀ᵐ x ∂μ, ContinuousOn (fun t ↦ f t x) Θ)
    (htv : Tendsto (fun n ↦ ∫ x, |g_n n x - g x| ∂μ) atTop (𝓝 0))
    (hθ : IsTEstimatorMinimizer μ g f Θ θ)
    (hθ_uniq : ∀ t, IsTEstimatorMinimizer μ g f Θ t → t = θ) :
    Tendsto (fun n ↦ tEstimator μ (g_n n) f Θ) atTop (𝓝 θ) :=
  tendsto_isTEstimatorMinimizer_of_tv hΘ_cpct hg_nn hg_int hgn_nn hgn_int hf_nn hf_meas
    hf_cont htv hθ hθ_uniq fun n ↦
      tEstimator_exists ⟨θ, hθ.1⟩ hΘ_cpct (hgn_int n) hf_meas hf_cont

/-- Under identifiability, `tDivObj μ (f θ) f t = 0 ↔ t = θ` for `t ∈ Θ`. -/
theorem tDivObj_self_eq_zero_iff {α P : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : P → α → ℝ} {Θ : Set P} {θ : P}
    (hθ : θ ∈ Θ) (hf_nn : ∀ t ∈ Θ, ∀ᵐ x ∂μ, 0 ≤ f t x)
    (hf_int : ∀ t ∈ Θ, Integrable (f t) μ) (hf_one : ∀ t ∈ Θ, ∫ x, f t x ∂μ = 1)
    (hident : ∀ t₁ ∈ Θ, ∀ t₂ ∈ Θ, f t₁ =ᵐ[μ] f t₂ → t₁ = t₂)
    {t : P} (ht : t ∈ Θ) :
    tDivObj μ (f θ) f t = 0 ↔ t = θ := by
  rw [tDivObj_def, tDivDensity_eq_zero_iff (hf_nn θ hθ) (hf_nn t ht) (hf_int θ hθ) (hf_int t ht)
    (hf_one θ hθ) (hf_one t ht)]
  exact ⟨fun hae ↦ (hident θ hθ t ht hae).symm, fun h ↦ h ▸ ae_eq_refl _⟩

/-- **Theorem 1, Part 3 (minimizer uniqueness)** (`main.tex:770`): under identifiability, `θ` is
the unique minimizer of `tDivObj μ (f θ) f` on `Θ`. -/
theorem tEstimator_self_eq_iff {α P : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : P → α → ℝ} {Θ : Set P} {θ : P}
    (hθ : θ ∈ Θ) (hf_nn : ∀ t ∈ Θ, ∀ᵐ x ∂μ, 0 ≤ f t x)
    (hf_int : ∀ t ∈ Θ, Integrable (f t) μ) (hf_one : ∀ t ∈ Θ, ∫ x, f t x ∂μ = 1)
    (hident : ∀ t₁ ∈ Θ, ∀ t₂ ∈ Θ, f t₁ =ᵐ[μ] f t₂ → t₁ = t₂) (t : P) :
    IsTEstimatorMinimizer μ (f θ) f Θ t ↔ t = θ := by
  refine ⟨fun ht ↦ ?_, fun h ↦ ?_⟩
  · have hle := ht.2 θ hθ
    have hself := tDivDensity_self (hf_nn θ hθ) (hf_one θ hθ)
    have hnn := tDivDensity_nonneg (hf_nn θ hθ) (hf_nn t ht.1) (hf_int θ hθ) (hf_int t ht.1)
      (hf_one θ hθ) (hf_one t ht.1)
    exact (tDivObj_self_eq_zero_iff hθ hf_nn hf_int hf_one hident ht.1).mp
      (le_antisymm (hle.trans_eq hself) hnn)
  · rw [h]
    refine ⟨hθ, fun s hs ↦ ?_⟩
    rw [tDivObj_def, tDivDensity_self (hf_nn θ hθ) (hf_one θ hθ)]
    exact tDivDensity_nonneg (hf_nn θ hθ) (hf_nn s hs) (hf_int θ hθ) (hf_int s hs)
      (hf_one θ hθ) (hf_one s hs)

/-- **Theorem 1, Part 3 (Fisher consistency)** (`main.tex:770`): under identifiability,
`tEstimator μ (f θ) f Θ = θ` for all `θ ∈ Θ`. -/
theorem tEstimator_self {α P : Type*} [MeasurableSpace α] [Nonempty P]
    {μ : Measure α} {f : P → α → ℝ} {Θ : Set P} {θ : P}
    (hθ : θ ∈ Θ) (hf_nn : ∀ t ∈ Θ, ∀ᵐ x ∂μ, 0 ≤ f t x)
    (hf_int : ∀ t ∈ Θ, Integrable (f t) μ) (hf_one : ∀ t ∈ Θ, ∫ x, f t x ∂μ = 1)
    (hident : ∀ t₁ ∈ Θ, ∀ t₂ ∈ Θ, f t₁ =ᵐ[μ] f t₂ → t₁ = t₂) :
    tEstimator μ (f θ) f Θ = θ :=
  (tEstimator_self_eq_iff hθ hf_nn hf_int hf_one hident _).mp
    (isTEstimatorMinimizer_tEstimator
      ⟨θ, (tEstimator_self_eq_iff hθ hf_nn hf_int hf_one hident θ).mpr rfl⟩)

end TEstimator

/-! ### Non-degenerate intended-domain witness for Theorem 1 -/

section Witness

/-- Reference measure `volume.restrict (Set.Icc 0 1)` on `ℝ` for the Theorem 1 witness. -/
def witnessMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `witnessMeasure`. -/
theorem witnessMeasure_def : witnessMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

/-- Parameter embedding `r ↦ (r, ...)` into `EuclideanSpace ℝ (Fin 1)`. -/
def witnessParam (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r)

/-- Definitional unfolding of `witnessParam`. -/
theorem witnessParam_def (r : ℝ) :
    witnessParam r = (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ r) := by rfl

/-- Compact parameter set `Θ ⊆ EuclideanSpace ℝ (Fin 1)` corresponding to `r ∈ [-1/2, 1/2]`. -/
def witnessTheta : Set (EuclideanSpace ℝ (Fin 1)) :=
  witnessParam '' Set.Icc (-1 / 2 : ℝ) (1 / 2)

/-- Definitional unfolding of `witnessTheta`. -/
theorem witnessTheta_def : witnessTheta = witnessParam '' Set.Icc (-1 / 2 : ℝ) (1 / 2) := by rfl

/-- Linear tilted-uniform parametric family `f_θ(x) = 1 + θ₀ (2x - 1)` on `[0, 1]`. -/
def witnessDensity (θ : EuclideanSpace ℝ (Fin 1)) (x : ℝ) : ℝ := 1 + θ 0 * (2 * x - 1)

/-- Definitional unfolding of `witnessDensity`. -/
theorem witnessDensity_def (θ : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    witnessDensity θ x = 1 + θ 0 * (2 * x - 1) := by rfl

private lemma witnessParam_apply (r : ℝ) : witnessParam r 0 = r := by
  rw [witnessParam_def]; rfl

private lemma witnessParam_injective : Function.Injective witnessParam := fun _ _ h ↦ by
  simpa only [witnessParam_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h

private lemma witnessDensity_nonneg {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ witnessTheta) :
    ∀ᵐ x ∂witnessMeasure, 0 ≤ witnessDensity θ x := by
  rcases hθ with ⟨r, hr, rfl⟩
  rw [witnessMeasure_def]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [witnessDensity_def, witnessParam_apply]
  have h1 : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmul : |r * (2 * x - 1)| ≤ 1 / 2 := by rw [abs_mul]; nlinarith [abs_nonneg r]
  linarith [(abs_le.mp hmul).1]

private lemma witnessDensity_integrable (θ : EuclideanSpace ℝ (Fin 1)) :
    Integrable (witnessDensity θ) witnessMeasure := by
  rw [witnessMeasure_def]
  exact (by fun_prop : Continuous fun x ↦ 1 + θ 0 * (2 * x - 1)).continuousOn.integrableOn_compact
    isCompact_Icc

private lemma witnessDensity_integral (θ : EuclideanSpace ℝ (Fin 1)) :
    ∫ x, witnessDensity θ x ∂witnessMeasure = 1 := by
  rw [witnessMeasure_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have heq : (fun x : ℝ ↦ witnessDensity θ x) = fun x : ℝ ↦ (1 - θ 0) + (2 * θ 0) * x := by
    ext x; rw [witnessDensity_def]; ring
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ ↦ (2 * θ 0) * x).intervalIntegrable 0 1),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- **Joint intended-domain witness for Theorem 1**: the linear tilted-uniform family on
`(ℝ, volume.restrict [0, 1])` with parameter space `[-1/2, 1/2] ⊆ ℝ¹` satisfies every standing
hypothesis of Theorem 1 simultaneously, attains strictly positive divergence on distinct
parameters, is Fisher consistent, and exhibits total-variation convergence. -/
theorem witness_theorem1_joint :
    witnessTheta.Nonempty ∧ IsCompact witnessTheta ∧
    (∀ θ ∈ witnessTheta, (∀ᵐ x ∂witnessMeasure, 0 ≤ witnessDensity θ x) ∧
      Integrable (witnessDensity θ) witnessMeasure ∧
      ∫ x, witnessDensity θ x ∂witnessMeasure = 1) ∧
    (∀ᵐ x ∂witnessMeasure, ContinuousOn (fun θ ↦ witnessDensity θ x) witnessTheta) ∧
    (∀ θ₁ ∈ witnessTheta, ∀ θ₂ ∈ witnessTheta,
      witnessDensity θ₁ =ᵐ[witnessMeasure] witnessDensity θ₂ → θ₁ = θ₂) ∧
    (∀ θ ∈ witnessTheta,
      tEstimator witnessMeasure (witnessDensity θ) witnessDensity witnessTheta = θ) ∧
    (∃ θ₀ ∈ witnessTheta, ∃ θ₁ ∈ witnessTheta, θ₀ ≠ θ₁ ∧
      0 < tDivDensity witnessMeasure (witnessDensity θ₀) (witnessDensity θ₁) ∧
      ∃ g_n : ℕ → ℝ → ℝ, (∀ n, ∀ᵐ x ∂witnessMeasure, 0 ≤ g_n n x) ∧
        (∀ n, Integrable (g_n n) witnessMeasure) ∧
        (∀ n, ∫ x, g_n n x ∂witnessMeasure = 1) ∧
        Tendsto (fun n ↦ ∫ x, |g_n n x - witnessDensity θ₀ x| ∂witnessMeasure) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ tEstimator witnessMeasure (g_n n) witnessDensity witnessTheta)
          atTop (𝓝 θ₀)) := by
  have hcont_param : Continuous witnessParam :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)
  have hne : witnessTheta.Nonempty := ⟨witnessParam 0, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hcpct : IsCompact witnessTheta := isCompact_Icc.image hcont_param
  have hnn : ∀ θ ∈ witnessTheta, ∀ᵐ x ∂witnessMeasure, 0 ≤ witnessDensity θ x :=
    fun _ hθ ↦ witnessDensity_nonneg hθ
  have hint := witnessDensity_integrable; have hone := witnessDensity_integral
  have hcont_on : ∀ᵐ x ∂witnessMeasure, ContinuousOn (fun θ ↦ witnessDensity θ x) witnessTheta :=
    ae_of_all _ fun x ↦ by
      have hproj : Continuous (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) :=
        (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous
      exact ((continuous_const.add (continuous_id.mul continuous_const)).comp hproj).continuousOn
  have hident : ∀ θ₁ ∈ witnessTheta, ∀ θ₂ ∈ witnessTheta,
      witnessDensity θ₁ =ᵐ[witnessMeasure] witnessDensity θ₂ → θ₁ = θ₂ := by
    intro θ₁ _ θ₂ _ hae
    have h0 : θ₁ 0 = θ₂ 0 := by
      by_contra hne0
      have hsub : Set.Ioo (3 / 4 : ℝ) 1 ⊆ {x | witnessDensity θ₁ x ≠ witnessDensity θ₂ x} := by
        intro x hx; simp only [Set.mem_ofPred_eq, witnessDensity_def, ne_eq]; intro heq
        rcases mul_eq_zero.mp (show (θ₁ 0 - θ₂ 0) * (2 * x - 1) = 0 by linarith) with h | h
        · exact hne0 (sub_eq_zero.mp h)
        · linarith [hx.1]
      have hsub_icc : Set.Ioo (3 / 4 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
        Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by norm_num))
      have hIoo_zero := measure_mono_null hsub (ae_iff.mp hae)
      rw [witnessMeasure_def, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr hsub_icc, Real.volume_Ioo] at hIoo_zero
      norm_num at hIoo_zero
    ext i; fin_cases i; exact h0
  have hfisher : ∀ θ ∈ witnessTheta,
      tEstimator witnessMeasure (witnessDensity θ) witnessDensity witnessTheta = θ :=
    fun θ hθ ↦ tEstimator_self hθ hnn (fun t _ ↦ hint t) (fun t _ ↦ hone t) hident
  refine ⟨hne, hcpct, fun θ hθ ↦ ⟨hnn θ hθ, hint θ, hone θ⟩, hcont_on, hident, hfisher, ?_⟩
  let θ₀ := witnessParam 0; let θ₁ := witnessParam (1 / 2)
  have hθ₀_mem : θ₀ ∈ witnessTheta := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hθ₁_mem : θ₁ ∈ witnessTheta := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hne_01 : θ₀ ≠ θ₁ := fun h ↦ by have := witnessParam_injective h; norm_num at this
  have hpos_div : 0 < tDivDensity witnessMeasure (witnessDensity θ₀) (witnessDensity θ₁) := by
    refine lt_of_le_of_ne (tDivDensity_nonneg (hnn θ₀ hθ₀_mem) (hnn θ₁ hθ₁_mem)
      (hint θ₀) (hint θ₁) (hone θ₀) (hone θ₁)) fun hz ↦ ?_
    exact hne_01 (hident θ₀ hθ₀_mem θ₁ hθ₁_mem
      ((tDivDensity_eq_zero_iff (hnn θ₀ hθ₀_mem) (hnn θ₁ hθ₁_mem) (hint θ₀) (hint θ₁)
        (hone θ₀) (hone θ₁)).mp hz.symm))
  let p_n : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ witnessParam (1 / ((n : ℝ) + 2))
  have hp_n_mem : ∀ n, p_n n ∈ witnessTheta := fun n ↦
    ⟨1 / ((n : ℝ) + 2), ⟨by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) by positivity],
      by rw [div_le_iff₀ (by positivity)]; linarith⟩, rfl⟩
  let g_n : ℕ → ℝ → ℝ := fun n ↦ witnessDensity (p_n n)
  have htv_bd :
      ∀ n, ∫ x, |g_n n x - witnessDensity θ₀ x| ∂witnessMeasure ≤ 1 / ((n : ℝ) + 2) := by
    intro n; set c : ℝ := 1 / ((n : ℝ) + 2); have hc : 0 < c := by positivity
    have hae_bd : (fun x ↦ |g_n n x - witnessDensity θ₀ x|) ≤ᵐ[witnessMeasure] fun _ ↦ c := by
      rw [witnessMeasure_def]; filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      dsimp only [g_n, θ₀]
      rw [witnessDensity_def, witnessDensity_def, witnessParam_apply, witnessParam_apply,
        show 1 + c * (2 * x - 1) - (1 + 0 * (2 * x - 1)) = c * (2 * x - 1) by ring,
        abs_mul, abs_of_pos hc]
      have hx1 : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      nlinarith
    have hmeas_univ : witnessMeasure.real Set.univ = 1 := by
      rw [witnessMeasure_def, Measure.real, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, Real.volume_Icc]; norm_num
    have hint_rhs : Integrable (fun _ : ℝ ↦ c) witnessMeasure := by
      rw [witnessMeasure_def]; exact integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    exact (integral_mono_ae ((hint _).sub (hint θ₀)).abs hint_rhs hae_bd).trans_eq
      (by rw [integral_const, hmeas_univ, smul_eq_mul, one_mul])
  have htv_tendsto : Tendsto (fun n ↦ ∫ x, |g_n n x - witnessDensity θ₀ x| ∂witnessMeasure)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) htv_bd ?_
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have huniq := tEstimator_self_eq_iff hθ₀_mem hnn (fun t _ ↦ hint t) (fun t _ ↦ hone t) hident
  have hest_tendsto :
      Tendsto (fun n ↦ tEstimator witnessMeasure (g_n n) witnessDensity witnessTheta)
        atTop (𝓝 θ₀) :=
    tEstimator_tendsto_of_tv hcpct (hnn θ₀ hθ₀_mem) (hint θ₀) (fun n ↦ hnn _ (hp_n_mem n))
      (fun n ↦ hint _) hnn (fun t _ ↦ (hint t).aestronglyMeasurable) hcont_on htv_tendsto
      ((huniq θ₀).mpr rfl) (fun t ht ↦ (huniq t).mp ht)
  exact ⟨θ₀, hθ₀_mem, θ₁, hθ₁_mem, hne_01, hpos_div, g_n, fun n ↦ hnn _ (hp_n_mem n),
    fun n ↦ hint _, fun n ↦ hone _, htv_tendsto, hest_tendsto⟩

end Witness

end Papers.arxiv_2105_00316
