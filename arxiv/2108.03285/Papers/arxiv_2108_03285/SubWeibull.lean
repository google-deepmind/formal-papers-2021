module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seunghyun Kim, Liam Madden, Emiliano
   Dall'Anese, "Online Stochastic Gradient Methods Under Sub-Weibull Noise and the
   Polyak-{\L}ojasiewicz Condition", arXiv:2108.03285 (v2), https://arxiv.org/abs/2108.03285,
   DOI: https://doi.org/10.1109/CDC51059.2022.9993166. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sub-Weibull Random Variables and Closure Properties

Formalization of Section 2.2 ("Sub-Weibull random variables") of Kim, Madden, and Dall'Anese,
*Online Stochastic Gradient Methods Under Sub-Weibull Noise and the Polyak-Łojasiewicz Condition*
(`arXiv:2108.03285v2`).

## Main declarations

* `Papers.arxiv_2108_03285.IsSubWeibullMoment`: polynomial $L^p$-moment characterization
  $\|X\|_p \le K p^\theta$ for all $p \ge 1$.
* `Papers.arxiv_2108_03285.IsSubWeibullTailDef`: tail-decay characterization
  $\mathbb{P}[|X| \ge \varepsilon] \le 2 \exp(-(\varepsilon / K_1)^{1/\theta})$ built on
  `ProbabilityTheory.HasSubWeibullTail`.
* `Papers.arxiv_2108_03285.IsSubWeibullMoment.const_mul`,
  `Papers.arxiv_2108_03285.IsSubWeibullMoment.const_add`,
  `Papers.arxiv_2108_03285.IsSubWeibullMoment.add`: closure under scalar multiplication,
  translation, and sums of possibly dependent random variables.
* `Papers.arxiv_2108_03285.IsSubWeibullMoment.mono`: monotonicity in $(\theta, K)$.
* `Papers.arxiv_2108_03285.IsSubWeibullMoment.abs_rpow`: closure under positive powers $|X|^a$.
* `Papers.arxiv_2108_03285.IsSubWeibullMoment.prob_abs_le`: high-probability deviation bound
  $\mathbb{P}[|X| \le K \log^\theta(2\delta^{-1})(2e/\theta)^\theta] \ge 1 - \delta$.

## Source correspondence

* Definition 3: `IsSubWeibullTailDef` (i) and `IsSubWeibullMoment` (ii).
* Lemma 2.1: `IsSubWeibullMoment.const_mul`,
  `IsSubWeibullMoment.const_add`, and `IsSubWeibullMoment.add`.
* Lemma 2.2: `IsSubWeibullMoment.mono`.
* Lemma 2.3: `IsSubWeibullMoment.abs_rpow` and `IsSubWeibullMoment.sq`.
* Lemma 2.4: `IsSubWeibullMoment.prob_abs_le` and
  `IsSubWeibullMoment.prob_abs_le_of_theta_le`.

## Formalization Notes

In Lemma 2.4 (`paper_CDC.tex`, Eq. (8)), deriving the high-probability bound from the
moment condition $\|X\|_p \le K p^\theta$ ($p \ge 1$) via Markov's inequality at
$p = (2/\theta)\log(2\delta^{-1})$ requires $p \ge 1$, i.e., $\delta \le 2 e^{-\theta/2}$ (which
holds for all $\delta \in (0, 1)$ whenever $\theta \le 2 \log 2$, covering sub-Gaussian and
sub-exponential variables; for large $\theta$ and $\delta$ close to $1$, e.g., $X \equiv 1$,
$\theta = 10$, $\delta = 1/2$, the bound fails without $\delta \le 2 e^{-\theta/2}$). We state
`IsSubWeibullMoment.prob_abs_le` under the exact Markov $p \ge 1$ condition
$\delta \le 2 e^{-\theta/2}$ and deduce the unrestricted $\delta \in (0, 1)$ version for
$\theta \le 2 \log 2$.
-/

public section
noncomputable section

open Filter MeasureTheory Set Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2108_03285

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Moment characterization of a sub-Weibull random variable `X ~ subW(θ, K)` with tail index
`θ > 0` and scale `K ≥ 0`: `X` is a.e.-strongly-measurable and satisfies
`‖X‖_p ≤ K * p ^ θ` for every real `p ≥ 1`. -/
def IsSubWeibullMoment (X : Ω → ℝ) (μ : Measure Ω) (θ K : ℝ) : Prop :=
  0 < θ ∧ 0 ≤ K ∧ AEStronglyMeasurable X μ ∧
    ∀ p : ℝ, 1 ≤ p → eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K * p ^ θ)

/-- Defining formula for `IsSubWeibullMoment`. -/
theorem isSubWeibullMoment_def (X : Ω → ℝ) (μ : Measure Ω) (θ K : ℝ) :
    IsSubWeibullMoment X μ θ K =
      (0 < θ ∧ 0 ≤ K ∧ AEStronglyMeasurable X μ ∧
        ∀ p : ℝ, 1 ≤ p → eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K * p ^ θ)) := by rfl

/-- Unfolding equivalence for `IsSubWeibullMoment`. -/
@[simp, grind =]
theorem isSubWeibullMoment_iff (X : Ω → ℝ) (μ : Measure Ω) (θ K : ℝ) :
    IsSubWeibullMoment X μ θ K ↔
      0 < θ ∧ 0 ≤ K ∧ AEStronglyMeasurable X μ ∧
        ∀ p : ℝ, 1 ≤ p → eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K * p ^ θ) := by rfl

/-- Tail-decay characterization of a sub-Weibull random variable with tail index `θ > 0` and
scale `K₁ > 0`: `μ {ω | ε ≤ |X ω|} ≤ ENNReal.ofReal (2 * exp (-(ε / K₁) ^ (1 / θ)))` for all
`ε ≥ 0`. -/
def IsSubWeibullTailDef (X : Ω → ℝ) (μ : Measure Ω) (θ K₁ : ℝ) : Prop :=
  0 < θ ∧ ProbabilityTheory.HasSubWeibullTail X μ 2 K₁ (1 / θ)

/-- Defining formula for `IsSubWeibullTailDef`. -/
theorem isSubWeibullTailDef_def (X : Ω → ℝ) (μ : Measure Ω) (θ K₁ : ℝ) :
    IsSubWeibullTailDef X μ θ K₁ =
      (0 < θ ∧ ProbabilityTheory.HasSubWeibullTail X μ 2 K₁ (1 / θ)) := by rfl

/-- Unfolding equivalence for `IsSubWeibullTailDef`. -/
@[simp, grind =]
theorem isSubWeibullTailDef_iff (X : Ω → ℝ) (μ : Measure Ω) (θ K₁ : ℝ) :
    IsSubWeibullTailDef X μ θ K₁ ↔
      0 < θ ∧ ProbabilityTheory.HasSubWeibullTail X μ 2 K₁ (1 / θ) := by rfl

end Definitions

section BasicAPI

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ} {θ K : ℝ}

/-- The tail exponent `θ` of `IsSubWeibullMoment` is strictly positive. -/
theorem IsSubWeibullMoment.theta_pos (h : IsSubWeibullMoment X μ θ K) : 0 < θ := h.1

/-- The scale parameter `K` of `IsSubWeibullMoment` is nonnegative. -/
theorem IsSubWeibullMoment.scale_nonneg (h : IsSubWeibullMoment X μ θ K) : 0 ≤ K := h.2.1

/-- A sub-Weibull random variable is a.e.-strongly-measurable. -/
theorem IsSubWeibullMoment.aestronglyMeasurable (h : IsSubWeibullMoment X μ θ K) :
    AEStronglyMeasurable X μ := h.2.2.1

/-- The `L^p` seminorm bound `eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K * p ^ θ)` for
`1 ≤ p`. -/
theorem IsSubWeibullMoment.eLpNorm_le (h : IsSubWeibullMoment X μ θ K) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K * p ^ θ) := h.2.2.2 p hp

/-- Almost-everywhere congruence preserves `IsSubWeibullMoment`. -/
theorem IsSubWeibullMoment.congr (h : IsSubWeibullMoment X μ θ K) (hXY : X =ᵐ[μ] Y) :
    IsSubWeibullMoment Y μ θ K :=
  ⟨h.theta_pos, h.scale_nonneg, h.aestronglyMeasurable.congr hXY, fun _ hp ↦
    (eLpNorm_congr_ae hXY).symm.trans_le (h.eLpNorm_le hp)⟩

/-- A sub-Weibull random variable belongs to `L^p(μ)` for every finite real `p ≥ 1`. -/
theorem IsSubWeibullMoment.memLp (h : IsSubWeibullMoment X μ θ K) {p : ℝ} (hp : 1 ≤ p) :
    MemLp X (ENNReal.ofReal p) μ := by
  rw [MemLp]
  exact (h.eLpNorm_le hp).trans_lt ENNReal.ofReal_lt_top

/-- A sub-Weibull random variable is Bochner integrable. -/
theorem IsSubWeibullMoment.integrable (h : IsSubWeibullMoment X μ θ K) :
    Integrable X μ := by
  have h1 : MemLp X 1 μ := by
    simpa only [ENNReal.ofReal_one] using h.memLp (p := 1) le_rfl
  exact memLp_one_iff_integrable.mp h1

/-- The square of a sub-Weibull random variable is Bochner integrable. -/
theorem IsSubWeibullMoment.integrable_sq (h : IsSubWeibullMoment X μ θ K) :
    Integrable (fun ω ↦ X ω ^ 2) μ := by
  have h2 : MemLp X 2 μ := by
    simpa only [ENNReal.ofReal_ofNat] using h.memLp (p := 2) (by norm_num)
  exact h2.integrable_sq

/-- First absolute moment bound `∫ ω, |X ω| ∂μ ≤ K`. -/
theorem IsSubWeibullMoment.integral_abs_le (h : IsSubWeibullMoment X μ θ K) :
    ∫ ω, |X ω| ∂μ ≤ K := by
  have h1 := h.eLpNorm_le (p := 1) le_rfl
  simp only [ENNReal.ofReal_one, Real.one_rpow, mul_one] at h1
  rw [eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
    h.aestronglyMeasurable.norm]
  simp_rw [← Real.eNorm_eq_ofReal_abs]
  exact ENNReal.toReal_le_of_le_ofReal h.scale_nonneg h1

/-- Second moment bound `∫ ω, X ω ^ 2 ∂μ ≤ 4 ^ θ * K ^ 2`. -/
theorem IsSubWeibullMoment.integral_sq_le (h : IsSubWeibullMoment X μ θ K) :
    ∫ ω, X ω ^ 2 ∂μ ≤ 4 ^ θ * K ^ 2 := by
  have h2 := h.eLpNorm_le (p := 2) (by norm_num)
  rw [ENNReal.ofReal_ofNat, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero
    ENNReal.ofNat_ne_top h.aestronglyMeasurable] at h2
  simp only [ENNReal.toReal_ofNat] at h2
  have hlint : ∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal (4 ^ θ * K ^ 2) := by
    have hrpow := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 2)
    have hK2 : 0 ≤ K * 2 ^ θ := mul_nonneg h.scale_nonneg (Real.rpow_nonneg zero_le_two _)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hK2 (by norm_num : (0 : ℝ) ≤ 2)] at hrpow
    refine hrpow.trans_eq ?_
    congr 1
    have h4 : (4 : ℝ) ^ θ = (2 ^ θ) ^ (2 : ℕ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul zero_le_two, mul_comm (2 : ℝ) θ, Real.rpow_mul zero_le_two]
      norm_cast
    rw [h4]
    norm_cast
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    (h.aestronglyMeasurable.pow 2)]
  have hcongr : ∀ ω, ENNReal.ofReal (X ω ^ 2) = ‖X ω‖ₑ ^ (2 : ℝ) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← sq_abs (X ω),
      show |X ω| ^ (2 : ℕ) = |X ω| ^ (2 : ℝ) by norm_cast,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
  simp_rw [hcongr]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (sq_nonneg _)) hlint

end BasicAPI

section ClosureAndInclusion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X X₁ X₂ : Ω → ℝ} {θ θ₁ θ₂ K K₁ K₂ : ℝ}

/-- **Closure under scalar multiplication** (Lemma 2.1(a)): if `X ~ subW(θ, K)` and `a ∈ ℝ`, then
`a * X ~ subW(θ, |a| * K)`. -/
theorem IsSubWeibullMoment.const_mul (h : IsSubWeibullMoment X μ θ K) (a : ℝ) :
    IsSubWeibullMoment (fun ω ↦ a * X ω) μ θ (|a| * K) := by
  refine ⟨h.theta_pos, mul_nonneg (abs_nonneg a) h.scale_nonneg,
    h.aestronglyMeasurable.const_mul a, fun p hp ↦ ?_⟩
  have hsmul : eLpNorm (fun ω ↦ a * X ω) (ENNReal.ofReal p) μ =
      ENNReal.ofReal |a| * eLpNorm X (ENNReal.ofReal p) μ := by
    have hs := eLpNorm_const_smul a X (ENNReal.ofReal p) μ
    simpa only [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal_abs] using hs
  rw [hsmul, mul_assoc, ENNReal.ofReal_mul (abs_nonneg a)]
  exact mul_le_mul_right (h.eLpNorm_le hp) (ENNReal.ofReal |a|)

/-- **Closure under translation by a scalar** (Lemma 2.1(b)): on a probability space, if
`X ~ subW(θ, K)` and `a ∈ ℝ`, then `a + X ~ subW(θ, |a| + K)`. -/
theorem IsSubWeibullMoment.const_add [IsProbabilityMeasure μ]
    (h : IsSubWeibullMoment X μ θ K) (a : ℝ) :
    IsSubWeibullMoment (fun ω ↦ a + X ω) μ θ (|a| + K) := by
  refine ⟨h.theta_pos, add_nonneg (abs_nonneg a) h.scale_nonneg,
    aestronglyMeasurable_const.add h.aestronglyMeasurable, fun p hp ↦ ?_⟩
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have htri : eLpNorm (fun ω ↦ a + X ω) (ENNReal.ofReal p) μ ≤
      eLpNorm (fun _ : Ω ↦ a) (ENNReal.ofReal p) μ + eLpNorm X (ENNReal.ofReal p) μ :=
    eLpNorm_add_le hp1
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hconst : eLpNorm (fun _ : Ω ↦ a) (ENNReal.ofReal p) μ = ENNReal.ofReal |a| := by
    rw [eLpNorm_const a (ENNReal.ofReal_pos.mpr hp_pos).ne' (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs]
  have hp_rpow : 1 ≤ p ^ θ := Real.one_le_rpow hp h.theta_pos.le
  calc eLpNorm (fun ω ↦ a + X ω) (ENNReal.ofReal p) μ
      ≤ eLpNorm (fun _ : Ω ↦ a) (ENNReal.ofReal p) μ + eLpNorm X (ENNReal.ofReal p) μ := htri
    _ ≤ ENNReal.ofReal |a| + ENNReal.ofReal (K * p ^ θ) := by
        rw [hconst]; exact add_le_add le_rfl (h.eLpNorm_le hp)
    _ = ENNReal.ofReal (|a| + K * p ^ θ) :=
        (ENNReal.ofReal_add (abs_nonneg a) (mul_nonneg h.scale_nonneg
          (Real.rpow_nonneg hp_pos.le _))).symm
    _ ≤ ENNReal.ofReal ((|a| + K) * p ^ θ) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg a])

/-- **Closure under addition of possibly dependent sub-Weibull variables** (Lemma 2.1(c)):
if `X₁ ~ subW(θ₁, K₁)` and `X₂ ~ subW(θ₂, K₂)`, then
`X₁ + X₂ ~ subW(max θ₁ θ₂, K₁ + K₂)`. -/
theorem IsSubWeibullMoment.add (h₁ : IsSubWeibullMoment X₁ μ θ₁ K₁)
    (h₂ : IsSubWeibullMoment X₂ μ θ₂ K₂) :
    IsSubWeibullMoment (fun ω ↦ X₁ ω + X₂ ω) μ (max θ₁ θ₂) (K₁ + K₂) := by
  refine ⟨lt_max_of_lt_left h₁.theta_pos, add_nonneg h₁.scale_nonneg h₂.scale_nonneg,
    h₁.aestronglyMeasurable.add h₂.aestronglyMeasurable, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have htri : eLpNorm (fun ω ↦ X₁ ω + X₂ ω) (ENNReal.ofReal p) μ ≤
      eLpNorm X₁ (ENNReal.ofReal p) μ + eLpNorm X₂ (ENNReal.ofReal p) μ :=
    eLpNorm_add_le hp1
  have hr1 : p ^ θ₁ ≤ p ^ max θ₁ θ₂ := Real.rpow_le_rpow_of_exponent_le hp (le_max_left _ _)
  have hr2 : p ^ θ₂ ≤ p ^ max θ₁ θ₂ := Real.rpow_le_rpow_of_exponent_le hp (le_max_right _ _)
  calc eLpNorm (fun ω ↦ X₁ ω + X₂ ω) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal (K₁ * p ^ θ₁) + ENNReal.ofReal (K₂ * p ^ θ₂) :=
        htri.trans (add_le_add (h₁.eLpNorm_le hp) (h₂.eLpNorm_le hp))
    _ = ENNReal.ofReal (K₁ * p ^ θ₁ + K₂ * p ^ θ₂) :=
        (ENNReal.ofReal_add (mul_nonneg h₁.scale_nonneg (Real.rpow_nonneg hp_pos.le _))
          (mul_nonneg h₂.scale_nonneg (Real.rpow_nonneg hp_pos.le _))).symm
    _ ≤ ENNReal.ofReal ((K₁ + K₂) * p ^ max θ₁ θ₂) :=
        ENNReal.ofReal_le_ofReal (by
          nlinarith [h₁.scale_nonneg, h₂.scale_nonneg])

/-- **Parameter monotonicity / inclusion** (Lemma 2.2): if `X ~ subW(θ, K)` and `θ ≤ θ'`, `K ≤ K'`,
then `X ~ subW(θ', K')`. -/
theorem IsSubWeibullMoment.mono (h : IsSubWeibullMoment X μ θ K) {θ' K' : ℝ}
    (hθ : θ ≤ θ') (hK : K ≤ K') :
    IsSubWeibullMoment X μ θ' K' := by
  refine ⟨h.theta_pos.trans_le hθ, h.scale_nonneg.trans hK, h.aestronglyMeasurable, fun p hp ↦ ?_⟩
  refine (h.eLpNorm_le hp).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul hK (Real.rpow_le_rpow_of_exponent_le hp hθ)
    (Real.rpow_nonneg (zero_le_one.trans hp) _) (h.scale_nonneg.trans hK)

/-- Finite weighted sum of sub-Weibull random variables with common exponent `θ > 0` and
nonnegative weights `c τ ≥ 0`, shifted by `κ ≥ 0`. -/
theorem isSubWeibullMoment_const_add_sum [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → ℝ} {M c : ℕ → ℝ} {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 ≤ κ)
    (hZ : ∀ i : ℕ, IsSubWeibullMoment (Z i) μ θ (M i))
    (hc : ∀ i : ℕ, 0 ≤ c i) (s : Finset ℕ) :
    IsSubWeibullMoment (fun ω ↦ κ + ∑ i ∈ s, c i * Z i ω) μ θ
      (κ + ∑ i ∈ s, c i * M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    refine ⟨hθ, hκ, aestronglyMeasurable_const, fun p hp ↦ ?_⟩
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    rw [eLpNorm_const κ (ENNReal.ofReal_pos.mpr hp_pos).ne' (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hκ]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hκ (Real.one_le_rpow hp hθ.le))
  | @insert j s hj ih =>
    have hsum_ins : (∑ i ∈ insert j s, c i * M i) = c j * M j + ∑ i ∈ s, c i * M i :=
      Finset.sum_insert hj
    rw [hsum_ins]
    have hterm : IsSubWeibullMoment (fun ω ↦ c j * Z j ω) μ θ (c j * M j) := by
      simpa only [abs_of_nonneg (hc j)] using (hZ j).const_mul (c j)
    have hsum := hterm.add ih
    rw [max_self, ← add_assoc, add_comm (c j * M j) κ, add_assoc] at hsum
    refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [Finset.sum_insert hj]
    ring

end ClosureAndInclusion

section Powers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {θ K : ℝ}

/-- **Closure under positive powers** (Lemma 2.3): on a probability space, if `X ~ subW(θ, K)` and
`a > 0`, then `|X|^a ~ subW(a * θ, K ^ a * max 1 (a ^ (a * θ)))`. -/
theorem IsSubWeibullMoment.abs_rpow [IsProbabilityMeasure μ]
    (h : IsSubWeibullMoment X μ θ K) {a : ℝ} (ha : 0 < a) :
    IsSubWeibullMoment (fun ω ↦ |X ω| ^ a) μ (a * θ) (K ^ a * max 1 (a ^ (a * θ))) := by
  have haθ : 0 < a * θ := mul_pos ha h.theta_pos
  have hmax_pos : 0 < max 1 (a ^ (a * θ)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have haesm : AEStronglyMeasurable (fun ω ↦ |X ω| ^ a) μ :=
    ((Real.continuous_rpow_const ha.le).comp_aestronglyMeasurable h.aestronglyMeasurable.norm)
  refine ⟨haθ, mul_nonneg (Real.rpow_nonneg h.scale_nonneg a) hmax_pos.le, haesm, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hap_pos : 0 < a * p := mul_pos ha hp_pos
  have hnorm_eq : eLpNorm (fun ω ↦ |X ω| ^ a) (ENNReal.ofReal p) μ =
      (eLpNorm X (ENNReal.ofReal (a * p)) μ) ^ a := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top haesm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hap_pos).ne'
        ENNReal.ofReal_ne_top h.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le, ENNReal.toReal_ofReal hap_pos.le,
      ← ENNReal.rpow_mul,
      show (1 / (a * p)) * a = 1 / p by field_simp [ha.ne', hp_pos.ne']]
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a),
      Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ha.le,
      ← ENNReal.rpow_mul, mul_comm a p]
  rw [hnorm_eq]
  by_cases hap1 : 1 ≤ a * p
  · have hstep := ENNReal.rpow_le_rpow (h.eLpNorm_le hap1) ha.le
    have hKap : 0 ≤ K * (a * p) ^ θ :=
      mul_nonneg h.scale_nonneg (Real.rpow_nonneg hap_pos.le _)
    rw [ENNReal.ofReal_rpow_of_nonneg hKap ha.le] at hstep
    refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.mul_rpow h.scale_nonneg (Real.rpow_nonneg hap_pos.le _),
      ← Real.rpow_mul hap_pos.le, Real.mul_rpow ha.le hp_pos.le,
      show θ * a = a * θ by ring]
    calc K ^ a * (a ^ (a * θ) * p ^ (a * θ))
        = K ^ a * a ^ (a * θ) * p ^ (a * θ) := by ring
      _ ≤ K ^ a * max 1 (a ^ (a * θ)) * p ^ (a * θ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _)
            (Real.rpow_nonneg h.scale_nonneg a)) (Real.rpow_nonneg hp_pos.le _)
  · push Not at hap1
    have hlyap : eLpNorm X (ENNReal.ofReal (a * p)) μ ≤ eLpNorm X (ENNReal.ofReal 1) μ :=
      eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hap1.le)
    have h1 := h.eLpNorm_le (p := 1) le_rfl
    simp only [Real.one_rpow, mul_one] at h1
    have hstep := ENNReal.rpow_le_rpow (hlyap.trans h1) ha.le
    rw [ENNReal.ofReal_rpow_of_nonneg h.scale_nonneg ha.le] at hstep
    refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
    have h12 : (1 : ℝ) ≤ max 1 (a ^ (a * θ)) * p ^ (a * θ) :=
      one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hp haθ.le)
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.rpow_nonneg h.scale_nonneg a) h12

/-- **Square of a sub-Weibull random variable**: if `X ~ subW(θ, K)` on a probability space,
then `X ^ 2 ~ subW(2 * θ, 4 ^ θ * K ^ 2)`. -/
theorem IsSubWeibullMoment.sq [IsProbabilityMeasure μ]
    (h : IsSubWeibullMoment X μ θ K) :
    IsSubWeibullMoment (fun ω ↦ X ω ^ 2) μ (2 * θ) (4 ^ θ * K ^ 2) := by
  have h2 := h.abs_rpow (a := 2) zero_lt_two
  have hmax : max (1 : ℝ) ((2 : ℝ) ^ (2 * θ)) = 4 ^ θ := by
    have h4 : (4 : ℝ) ^ θ = (2 : ℝ) ^ (2 * θ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    rw [h4, max_eq_right (Real.one_le_rpow one_le_two (mul_pos two_pos h.theta_pos).le)]
  rw [hmax] at h2
  have hmul : K ^ (2 : ℝ) * 4 ^ θ = 4 ^ θ * K ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_comm]
  rw [hmul] at h2
  refine h2.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

end Powers

section HighProbability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {θ K : ℝ}

/-- Markov-moment exponential tail estimate for `ε ≥ K * exp θ`:
`μ.real {ω | ε ≤ |X ω|} ≤ exp (-(ε / (K * (exp 1 / θ) ^ θ)) ^ (1 / θ))`. -/
theorem IsSubWeibullMoment.measureReal_ge_le_of_le
    (h : IsSubWeibullMoment X μ θ K) (hK : 0 < K) {ε : ℝ} (hε : K * Real.exp θ ≤ ε) :
    μ.real {ω | ε ≤ |X ω|} ≤
      Real.exp (-((ε / (K * (Real.exp 1 / θ) ^ θ)) ^ (1 / θ))) := by
  have hθ : 0 < θ := h.theta_pos
  have hε_pos : 0 < ε := lt_of_lt_of_le (mul_pos hK (Real.exp_pos θ)) hε
  set u : ℝ := (ε / K) ^ (1 / θ)
  have hu_ge : Real.exp 1 ≤ u := by
    have hdiv : Real.exp θ ≤ ε / K := (le_div_iff₀ hK).mpr (by linarith [mul_comm K (Real.exp θ)])
    have hrpow := Real.rpow_le_rpow (Real.exp_pos θ).le hdiv (one_div_nonneg.mpr hθ.le)
    rw [← Real.exp_mul, mul_one_div_cancel hθ.ne'] at hrpow
    exact hrpow
  set p : ℝ := u / Real.exp 1
  have hp1 : 1 ≤ p := (one_le_div (Real.exp_pos 1)).mpr hu_ge
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hεp_pos : 0 < ε ^ p := Real.rpow_pos_of_pos hε_pos p
  have hmarkov := mul_meas_ge_le_pow_eLpNorm (μ := μ) (f := X)
    (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top (ENNReal.ofReal (ε ^ p))
  rw [ENNReal.toReal_ofReal hp_pos.le] at hmarkov
  have hmom := ENNReal.rpow_le_rpow (h.eLpNorm_le hp1) hp_pos.le
  have hKp : 0 ≤ K * p ^ θ := mul_nonneg hK.le (Real.rpow_nonneg hp_pos.le _)
  rw [ENNReal.ofReal_rpow_of_nonneg hKp hp_pos.le] at hmom
  have hset : {ω | ε ≤ |X ω|} = {ω | ENNReal.ofReal (ε ^ p) ≤ ‖X ω‖ₑ ^ p} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le,
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (abs_nonneg _) _)]
    exact ⟨fun h1 ↦ Real.rpow_le_rpow hε_pos.le h1 hp_pos.le, fun h1 ↦ by
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hε_pos.le _) h1 (one_div_nonneg.mpr hp_pos.le)
      rwa [← Real.rpow_mul hε_pos.le, ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at hr⟩
  have hbound_enn : μ {ω | ε ≤ |X ω|} ≤ ENNReal.ofReal ((K * p ^ θ / ε) ^ p) := by
    rw [hset]
    have hmul_le : ENNReal.ofReal (ε ^ p) * μ {ω | ENNReal.ofReal (ε ^ p) ≤ ‖X ω‖ₑ ^ p} ≤
        ENNReal.ofReal ((K * p ^ θ) ^ p) := hmarkov.trans hmom
    have hdiv_le : μ {ω | ENNReal.ofReal (ε ^ p) ≤ ‖X ω‖ₑ ^ p} ≤
        ENNReal.ofReal ((K * p ^ θ) ^ p) / ENNReal.ofReal (ε ^ p) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hεp_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rwa [mul_comm])
    rw [← ENNReal.ofReal_div_of_pos hεp_pos, ← Real.div_rpow hKp hε_pos.le] at hdiv_le
    exact hdiv_le
  have hbase : K * p ^ θ / ε = Real.exp (-θ) := by
    have hp_rpow : p ^ θ = (ε / K) / Real.exp θ := by
      dsimp only [p, u]
      rw [Real.div_rpow (Real.rpow_nonneg (div_nonneg hε_pos.le hK.le) _) (Real.exp_pos 1).le,
        ← Real.rpow_mul (div_nonneg hε_pos.le hK.le), one_div_mul_cancel hθ.ne', Real.rpow_one,
        ← Real.exp_mul, one_mul]
    rw [hp_rpow, Real.exp_neg]
    field_simp [hK.ne', hε_pos.ne', (Real.exp_pos θ).ne']
  have hrhs_eq : (K * p ^ θ / ε) ^ p =
      Real.exp (-((ε / (K * (Real.exp 1 / θ) ^ θ)) ^ (1 / θ))) := by
    rw [hbase, ← Real.exp_mul]
    congr 1
    have hdiv_rpow : (ε / (K * (Real.exp 1 / θ) ^ θ)) ^ (1 / θ) =
        u / (Real.exp 1 / θ) := by
      have : ((ε / K) / (Real.exp 1 / θ) ^ θ) ^ (1 / θ) = u / (Real.exp 1 / θ) := by
        rw [Real.div_rpow (div_nonneg hε_pos.le hK.le)
            (Real.rpow_nonneg (div_nonneg (Real.exp_pos 1).le hθ.le) _),
          ← Real.rpow_mul (div_nonneg (Real.exp_pos 1).le hθ.le),
          mul_one_div_cancel hθ.ne', Real.rpow_one]
      have heq : ε / (K * (Real.exp 1 / θ) ^ θ) = (ε / K) / (Real.exp 1 / θ) ^ θ := by
        field_simp [hK.ne']
      rw [heq, this]
    rw [hdiv_rpow]
    dsimp only [p]
    field_simp [hθ.ne', (Real.exp_pos 1).ne']
  rw [hrhs_eq] at hbound_enn
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) hbound_enn

/-- Bridge from Definition 3(ii) (`IsSubWeibullMoment`) to Definition 3(i)
(`IsSubWeibullTailDef` / `ProbabilityTheory.HasSubWeibullTail`) when `θ ≤ 2 * log 2`. -/
theorem IsSubWeibullMoment.hasSubWeibullTail_of_theta_le [IsProbabilityMeasure μ]
    (h : IsSubWeibullMoment X μ θ K) (hK : 0 < K) (hθ : θ ≤ 2 * Real.log 2) :
    IsSubWeibullTailDef X μ θ ((2 * Real.exp 1 / θ) ^ θ * K) := by
  have hθ0 : 0 < θ := h.theta_pos
  set K₁ : ℝ := (2 * Real.exp 1 / θ) ^ θ * K
  have hK₁ : 0 < K₁ := mul_pos (Real.rpow_pos_of_pos (by positivity) _) hK
  refine ⟨hθ0, (ProbabilityTheory.hasSubWeibullTail_iff_measureReal).mpr
    ⟨zero_lt_two, hK₁, one_div_pos.mpr hθ0, fun t ht ↦ ?_⟩⟩
  by_cases ht_small : t < K * Real.exp θ
  · have hprob1 : μ.real {ω | t ≤ |X ω|} ≤ 1 := by
      have hm : μ.real {ω | t ≤ |X ω|} ≤ μ.real Set.univ :=
        measureReal_mono (μ := μ) (subset_univ {ω | t ≤ |X ω|})
      rwa [probReal_univ] at hm
    have hlog_le : (t / K₁) ^ (1 / θ) ≤ Real.log 2 := by
      have ht_le : t / K₁ ≤ (θ / 2) ^ θ := by
        have h1 : t / K₁ ≤ (K * Real.exp θ) / K₁ :=
          div_le_div_of_nonneg_right ht_small.le hK₁.le
        have h2 : (K * Real.exp θ) / K₁ = (θ / 2) ^ θ := by
          dsimp only [K₁]
          rw [Real.div_rpow (mul_nonneg zero_le_two (Real.exp_pos 1).le) hθ0.le,
            Real.div_rpow hθ0.le zero_le_two,
            Real.mul_rpow zero_le_two (Real.exp_pos 1).le, ← Real.exp_mul, one_mul]
          field_simp [hK.ne', (Real.rpow_pos_of_pos hθ0 θ).ne',
            (Real.rpow_pos_of_pos zero_lt_two θ).ne']
        exact h1.trans_eq h2
      have hrpow := Real.rpow_le_rpow (div_nonneg ht hK₁.le) ht_le (one_div_nonneg.mpr hθ0.le)
      rw [← Real.rpow_mul (div_nonneg hθ0.le zero_le_two),
        mul_one_div_cancel hθ0.ne', Real.rpow_one] at hrpow
      exact hrpow.trans (by linarith)
    have hexp_ge : 1 ≤ 2 * Real.exp (-((t / K₁) ^ (1 / θ))) := by
      have h1 : (2 : ℝ)⁻¹ ≤ Real.exp (-((t / K₁) ^ (1 / θ))) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (neg_le_neg hlog_le)
      linarith
    exact hprob1.trans hexp_ge
  · push Not at ht_small
    refine (h.measureReal_ge_le_of_le hK ht_small).trans ?_
    have hK_le : K * (Real.exp 1 / θ) ^ θ ≤ K₁ := by
      dsimp only [K₁]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hK.le
      exact Real.rpow_le_rpow (div_nonneg (Real.exp_pos 1).le hθ0.le)
        (div_le_div_of_nonneg_right (by linarith [Real.exp_pos 1]) hθ0.le) hθ0.le
    have hbase_le : t / K₁ ≤ t / (K * (Real.exp 1 / θ) ^ θ) :=
      div_le_div_of_nonneg_left ht (mul_pos hK (Real.rpow_pos_of_pos (by positivity) _)) hK_le
    have hexp_le : Real.exp (-((t / (K * (Real.exp 1 / θ) ^ θ)) ^ (1 / θ))) ≤
        Real.exp (-((t / K₁) ^ (1 / θ))) :=
      Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (div_nonneg ht hK₁.le) hbase_le
        (one_div_nonneg.mpr hθ0.le)))
    linarith [Real.exp_nonneg (-((t / K₁) ^ (1 / θ)))]

/-- **High-probability bound for sub-Weibull random variables** (Lemma 2.4): if `X ~ subW(θ, K)`
with `K > 0` and `0 < δ ≤ 2 * exp (-(θ / 2))`, then
`1 - δ ≤ μ.real {ω | |X ω| ≤ K * log (2 * δ⁻¹) ^ θ * (2 * exp 1 / θ) ^ θ}`. -/
theorem IsSubWeibullMoment.prob_abs_le [IsProbabilityMeasure μ]
    (h : IsSubWeibullMoment X μ θ K) (hK : 0 < K) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 2 * Real.exp (-(θ / 2))) :
    1 - δ ≤ μ.real {ω | |X ω| ≤ K * Real.log (2 * δ⁻¹) ^ θ * (2 * Real.exp 1 / θ) ^ θ} := by
  have hθ : 0 < θ := h.theta_pos
  set B : ℝ := K * Real.log (2 * δ⁻¹) ^ θ * (2 * Real.exp 1 / θ) ^ θ
  have hlog_ge : θ / 2 ≤ Real.log (2 * δ⁻¹) := by
    have h2d : Real.exp (θ / 2) ≤ 2 * δ⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left hδ (inv_nonneg.mpr hδ0.le)
      rw [inv_mul_cancel₀ hδ0.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (θ / 2)).le
      have hexp_c : Real.exp (θ / 2) * (δ⁻¹ * (2 * Real.exp (-(θ / 2)))) = 2 * δ⁻¹ := by
        calc Real.exp (θ / 2) * (δ⁻¹ * (2 * Real.exp (-(θ / 2))))
            = 2 * δ⁻¹ * (Real.exp (θ / 2) * Real.exp (-(θ / 2))) := by ring
          _ = 2 * δ⁻¹ * Real.exp (θ / 2 + -(θ / 2)) := by rw [← Real.exp_add]
          _ = 2 * δ⁻¹ := by simp
      linarith
    calc θ / 2 = Real.log (Real.exp (θ / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (2 * δ⁻¹) := Real.log_le_log (Real.exp_pos _) h2d
  have hlog_pos : 0 < Real.log (2 * δ⁻¹) := (half_pos hθ).trans_le hlog_ge
  have hB_ge : K * Real.exp θ ≤ B := by
    dsimp only [B]
    have hprod : Real.exp 1 ≤ Real.log (2 * δ⁻¹) * (2 * Real.exp 1 / θ) := by
      have := mul_le_mul_of_nonneg_right hlog_ge (by positivity : 0 ≤ 2 * Real.exp 1 / θ)
      have heq : θ / 2 * (2 * Real.exp 1 / θ) = Real.exp 1 := by field_simp [hθ.ne']
      linarith
    have hrpow := Real.rpow_le_rpow (Real.exp_pos 1).le hprod hθ.le
    rw [← Real.exp_mul, one_mul,
      Real.mul_rpow hlog_pos.le (div_nonneg (mul_nonneg zero_le_two (Real.exp_pos 1).le) hθ.le)]
      at hrpow
    calc K * Real.exp θ ≤ K * (Real.log (2 * δ⁻¹) ^ θ * (2 * Real.exp 1 / θ) ^ θ) :=
          mul_le_mul_of_nonneg_left hrpow hK.le
      _ = K * Real.log (2 * δ⁻¹) ^ θ * (2 * Real.exp 1 / θ) ^ θ := by ring
  have htail := h.measureReal_ge_le_of_le hK hB_ge
  have hexp_eq : Real.exp (-((B / (K * (Real.exp 1 / θ) ^ θ)) ^ (1 / θ))) =
      (δ / 2) ^ (2 : ℕ) := by
    have hdiv : B / (K * (Real.exp 1 / θ) ^ θ) =
        (Real.log (2 * δ⁻¹) * 2) ^ θ := by
      dsimp only [B]
      rw [Real.div_rpow (Real.exp_pos 1).le hθ.le,
        Real.div_rpow (mul_nonneg zero_le_two (Real.exp_pos 1).le) hθ.le,
        Real.mul_rpow zero_le_two (Real.exp_pos 1).le,
        Real.mul_rpow hlog_pos.le zero_le_two]
      field_simp [hK.ne', (Real.rpow_pos_of_pos hθ θ).ne']
    rw [hdiv, ← Real.rpow_mul (mul_nonneg hlog_pos.le zero_le_two),
      mul_one_div_cancel hθ.ne', Real.rpow_one,
      mul_comm (Real.log (2 * δ⁻¹)) 2,
      show -(2 * Real.log (2 * δ⁻¹)) = Real.log (2 * δ⁻¹) * (-2 : ℝ) by ring,
      Real.exp_mul, Real.exp_log (mul_pos zero_lt_two (inv_pos.mpr hδ0)),
      Real.rpow_neg (mul_nonneg zero_le_two (inv_nonneg.mpr hδ0.le)),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hδ0.ne']
  rw [hexp_eq] at htail
  have hdelta_sq : (δ / 2) ^ (2 : ℕ) ≤ δ := by
    rcases le_total δ 2 with hδ2 | hδ2
    · nlinarith
    · have hcontra : δ ≤ 2 := hδ.trans (mul_le_of_le_one_right zero_le_two
        (Real.exp_le_one_iff.mpr (by linarith)))
      nlinarith
  have hstrict : μ.real {ω | B < |X ω|} ≤ δ :=
    (measureReal_mono (ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans (htail.trans hdelta_sq)
  set Y : Ω → ℝ := h.aestronglyMeasurable.mk X
  have hXY : X =ᵐ[μ] Y := h.aestronglyMeasurable.ae_eq_mk
  have hY_meas : Measurable Y := h.aestronglyMeasurable.measurable_mk
  have hmeas_le : MeasurableSet {ω | |Y ω| ≤ B} :=
    measurableSet_le (Measurable.norm hY_meas) measurable_const
  have hcompl : μ.real {ω | |Y ω| ≤ B} + μ.real {ω | |Y ω| ≤ B}ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hmeas_le, probReal_univ]
  have hcompl_eq : {ω | |Y ω| ≤ B}ᶜ = {ω | B < |Y ω|} := by
    ext ω; simp
  have heq1 : μ.real {ω | |X ω| ≤ B} = μ.real {ω | |Y ω| ≤ B} :=
    measureReal_congr (hXY.mono fun _ hω ↦ by simp only [mem_ofPred_eq, hω])
  have heq2 : μ.real {ω | B < |X ω|} = μ.real {ω | B < |Y ω|} :=
    measureReal_congr (hXY.mono fun _ hω ↦ by simp only [mem_ofPred_eq, hω])
  rw [heq1]
  rw [hcompl_eq, ← heq2] at hcompl
  linarith

/-- High-probability bound for sub-Weibull random variables with `θ ≤ 2 * log 2` (covering
sub-Gaussian `θ = 1/2` and sub-exponential `θ = 1` variables) valid for all `δ ∈ (0, 1)`. -/
theorem IsSubWeibullMoment.prob_abs_le_of_theta_le [IsProbabilityMeasure μ]
    (h : IsSubWeibullMoment X μ θ K) (hK : 0 < K) (hθ : θ ≤ 2 * Real.log 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | |X ω| ≤ K * Real.log (2 * δ⁻¹) ^ θ * (2 * Real.exp 1 / θ) ^ θ} := by
  refine h.prob_abs_le hK hδ0 ?_
  have hexp : (2 : ℝ)⁻¹ ≤ Real.exp (-(θ / 2)) := by
    have hlog : -Real.log 2 ≤ -(θ / 2) := by linarith
    calc (2 : ℝ)⁻¹ = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log two_pos]
      _ ≤ Real.exp (-(θ / 2)) := Real.exp_le_exp.mpr hlog
  linarith

end HighProbability

section Witnesses

/-- Every deterministic constant `c : ℝ` on a probability space is sub-Weibull with arbitrary
exponent `θ > 0` and scale `|c|`. -/
theorem isSubWeibullMoment_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    IsSubWeibullMoment (fun _ : Ω ↦ c) μ θ |c| := by
  refine ⟨hθ, abs_nonneg c, aestronglyMeasurable_const, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [eLpNorm_const c (ENNReal.ofReal_pos.mpr hp_pos).ne' (IsProbabilityMeasure.ne_zero μ),
    measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (abs_nonneg c)
    (Real.one_le_rpow hp hθ.le))

/-- Non-vacuity witness: on any probability space, `IsSubWeibullMoment` is inhabited by nontrivial
nonzero variables and excludes scale `0` on nonzero constants. -/
theorem exists_isSubWeibullMoment_and_not_zero_scale {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] :
    (∃ X : Ω → ℝ, IsSubWeibullMoment X μ (1 / 2) 1 ∧ ∫ ω, X ω ^ 2 ∂μ = 1) ∧
      ¬ IsSubWeibullMoment (fun _ : Ω ↦ (1 : ℝ)) μ (1 / 2) 0 := by
  refine ⟨⟨fun _ ↦ 1, ?_, by simp⟩, fun h0 ↦ ?_⟩
  · simpa using isSubWeibullMoment_const (μ := μ) (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  · have h1 := h0.integral_abs_le
    norm_num at h1

end Witnesses

end Papers.arxiv_2108_03285

end
