module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyue Han, "A Gladyshev theorem for
   trifractional Brownian motion and $n$-th order fractional Brownian motion", arXiv:2105.02385,
   https://arxiv.org/abs/2105.02385, DOI: https://doi.org/10.1214/21-ecp422. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.CovarianceBilinDual
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Weighted Quadratic Variation, Dyadic Increment Covariance, and Asymptotic Tools

Shared definitions, Isserlis moment identities, covariance-sum functionals, and asymptotic
convergence helpers for the formalization of Xiyue Han, *A Gladyshev theorem for trifractional
Brownian motion and n-th order fractional Brownian motion* (`arXiv:2105.02385`).

## Main declarations

* `Papers.arxiv_2105_02385.weightedQuadraticVar`: dyadic weighted quadratic variation on `[0, T]`.
* `Papers.arxiv_2105_02385.HasCriticalExponentOn`: almost-sure critical exponent predicate.
* `Papers.arxiv_2105_02385.incrCov`: dyadic increment covariance `\phi^{(m,n)}_{j,k}`.
* `Papers.arxiv_2105_02385.doubleIncrCovSum`,
  `Papers.arxiv_2105_02385.scaledDoubleIncrCovSum`: normalized double sums `a_{m,n}` of squared
  increment covariances.
* `Papers.arxiv_2105_02385.trifbmBoundConst₁`, `Papers.arxiv_2105_02385.trifbmBoundConst₂`,
  `Papers.arxiv_2105_02385.trifbmBoundConst₃` (with `trifbmBoundConst₁_def`,
  `trifbmBoundConst₂_def`, `trifbmBoundConst₃_def`): constants `L₁, L₂, L₃` for trifractional
  increment covariance bounds.
* `Papers.arxiv_2105_02385.integral_weightedQuadraticVar_one`,
  `Papers.arxiv_2105_02385.cov_weightedQuadraticVar_one`,
  `Papers.arxiv_2105_02385.variance_weightedQuadraticVar_one`,
  `Papers.arxiv_2105_02385.integral_sub_sq_weightedQuadraticVar_one`,
  `Papers.arxiv_2105_02385.integral_pow_four_weightedQuadraticVar_le`: Isserlis expectation,
  covariance, variance, and fourth-moment bounds for centered Gaussian processes.
* `Papers.arxiv_2105_02385.tendsto_zero_ae_of_summable_second_moment`,
  `Papers.arxiv_2105_02385.tendsto_zero_ae_of_tendsto_integral_of_summable_variance`,
  `Papers.arxiv_2105_02385.not_tendstoInMeasure_of_l2_covariance_gap`,
  `Papers.arxiv_2105_02385.tendsto_atTop_ae_of_contDiffOn_Ioi_two`: reusable Borel-Cantelli,
  `L⁴`-to-`L²` convergence-in-probability obstruction, and `C²` Riemann-sum divergence lemmas.

## Source correspondence

* `TriGladysehv_210504.tex` (`arXiv:2105.02385`):
  * Eq. (1.1): `Papers.arxiv_2105_02385.weightedQuadraticVar`.
  * Eq. (2.1): `Papers.arxiv_2105_02385.HasCriticalExponentOn`.
  * Eq. (2.6): `Papers.arxiv_2105_02385.incrCov`.
  * Proof of Proposition 2.3 and Eq. (3.16) (`a_{m,n}`):
    `Papers.arxiv_2105_02385.doubleIncrCovSum`,
    `Papers.arxiv_2105_02385.scaledDoubleIncrCovSum`.
  * Lemma 3.1 (`L_1, L_2, L_3`):
    `Papers.arxiv_2105_02385.trifbmBoundConst₁`,
    `Papers.arxiv_2105_02385.trifbmBoundConst₂`,
    `Papers.arxiv_2105_02385.trifbmBoundConst₃`.
  * Eq. (3.8):
    `Papers.arxiv_2105_02385.integral_weightedQuadraticVar_one`,
    `Papers.arxiv_2105_02385.cov_weightedQuadraticVar_one`,
    `Papers.arxiv_2105_02385.variance_weightedQuadraticVar_one`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2105_02385

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Nat

section WeightedQuadraticVar

/-- The weighted dyadic quadratic variation of `X` on `[0, T]` with exponent `α` at level `n`:
`2 ^ (α * n) * ∑ k ∈ Icc 1 (2 ^ n), (X (k * T / 2 ^ n) - X ((k - 1) * T / 2 ^ n)) ^ 2`. -/
def weightedQuadraticVar {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (2 : ℝ) ^ (α * (n : ℝ)) *
    ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
      (X (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
        X ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω) ^ 2

/-- Definitional expansion of `weightedQuadraticVar`. -/
theorem weightedQuadraticVar_def {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ) (n : ℕ) :
    weightedQuadraticVar X T α n = fun ω ↦
      (2 : ℝ) ^ (α * (n : ℝ)) *
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
          (X (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
            X ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω) ^ 2 := by
  rfl

/-- Evaluation formula for `weightedQuadraticVar`. -/
@[simp, grind =]
theorem weightedQuadraticVar_apply {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ)
    (n : ℕ) (ω : Ω) :
    weightedQuadraticVar X T α n ω =
      (2 : ℝ) ^ (α * (n : ℝ)) *
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
          (X (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
            X ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω) ^ 2 := by
  rfl

/-- The weighted quadratic variation is pointwise nonnegative. -/
theorem weightedQuadraticVar_nonneg {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (α : ℝ)
    (n : ℕ) (ω : Ω) :
    0 ≤ weightedQuadraticVar X T α n ω := by
  rw [weightedQuadraticVar_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Rescaling time reduces the weighted quadratic variation on `[0, T]` to `[0, 1]`. -/
theorem weightedQuadraticVar_add_scale {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (α : ℝ) (n : ℕ) :
    weightedQuadraticVar X T α n =
      weightedQuadraticVar (fun t ω ↦ X (T * t) ω) 1 α n := by
  ext ω
  simp only [weightedQuadraticVar_apply, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (k : ℝ≥0) T, mul_div_assoc, mul_comm (((k - 1 : ℕ) : ℝ≥0)) T, mul_div_assoc]

/-- The weighted quadratic variation is a.e. measurable when all time marginals of `X` are
a.e. measurable. -/
theorem aemeasurable_weightedQuadraticVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, AEMeasurable (X t) P)
    (T : ℝ≥0) (α : ℝ) (n : ℕ) :
    AEMeasurable (weightedQuadraticVar X T α n) P := by
  rw [weightedQuadraticVar_def]
  refine AEMeasurable.const_mul ?_ _
  exact Finset.aemeasurable_fun_sum _ fun k _ ↦ ((hX _).sub (hX _)).pow_const 2

/-- The weighted quadratic variation is a.e. strongly measurable when all time marginals of `X`
are a.e. measurable. -/
theorem aestronglyMeasurable_weightedQuadraticVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, AEMeasurable (X t) P)
    (T : ℝ≥0) (α : ℝ) (n : ℕ) :
    AEStronglyMeasurable (weightedQuadraticVar X T α n) P :=
  (aemeasurable_weightedQuadraticVar hX T α n).aestronglyMeasurable

end WeightedQuadraticVar

section CriticalExponent

/-- `X` has critical exponent `γ` on `[0, T]` under `P` if its weighted quadratic variation
converges `P`-a.s. to `0` for `α < γ` and to `+∞` for `α > γ`. -/
def HasCriticalExponentOn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0) (γ : ℝ) : Prop :=
  (∀ α : ℝ, α < γ →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar X T α n ω) atTop (𝓝 0)) ∧
  (∀ α : ℝ, γ < α →
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar X T α n ω) atTop atTop)

/-- Definitional expansion of `HasCriticalExponentOn`. -/
theorem hasCriticalExponentOn_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0) (γ : ℝ) :
    HasCriticalExponentOn X P T γ =
      ((∀ α : ℝ, α < γ →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar X T α n ω) atTop (𝓝 0)) ∧
      (∀ α : ℝ, γ < α →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar X T α n ω) atTop atTop)) := by
  rfl

/-- Characterization of `HasCriticalExponentOn`. -/
@[simp, grind =]
theorem hasCriticalExponentOn_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ≥0} {γ : ℝ} :
    HasCriticalExponentOn X P T γ ↔
      (∀ α : ℝ, α < γ →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar X T α n ω) atTop (𝓝 0)) ∧
      (∀ α : ℝ, γ < α →
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar X T α n ω) atTop atTop) := by
  exact Iff.rfl

/-- Time-scaling invariance of `HasCriticalExponentOn`. -/
theorem hasCriticalExponentOn_iff_scale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {T : ℝ≥0} {γ : ℝ} :
    HasCriticalExponentOn X P T γ ↔
      HasCriticalExponentOn (fun t ω ↦ X (T * t) ω) P 1 γ := by
  simp only [hasCriticalExponentOn_iff]
  have hscale (ω : Ω) (α : ℝ) :
      (fun n : ℕ ↦ weightedQuadraticVar X T α n ω) =
        fun n : ℕ ↦ weightedQuadraticVar (fun t ω ↦ X (T * t) ω) 1 α n ω :=
    funext fun n ↦ congrFun (weightedQuadraticVar_add_scale X T α n) ω
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · refine (h1 α hα).mono fun ω h ↦ ?_; rwa [← hscale ω α]
  · refine (h2 α hα).mono fun ω h ↦ ?_; rwa [← hscale ω α]
  · refine (h1 α hα).mono fun ω h ↦ ?_; rwa [hscale ω α]
  · refine (h2 α hα).mono fun ω h ↦ ?_; rwa [hscale ω α]

end CriticalExponent

section IncrCov

private lemma integral_mul_sq_le_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, f ω * g ω ∂P) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂P) * (∫ ω, g ω ^ 2 ∂P) := by
  set a := ∫ ω, f ω ^ 2 ∂P
  set b := ∫ ω, f ω * g ω ∂P
  set c := ∫ ω, g ω ^ 2 ∂P
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  have hc : 0 ≤ c := integral_nonneg fun _ ↦ sq_nonneg _
  have hq (t : ℝ) : 0 ≤ a + 2 * b * t + c * t ^ 2 := by
    have h1 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
    have h2 : Integrable (fun ω ↦ 2 * t * (f ω * g ω)) P :=
      (hf.integrable_mul hg).const_mul (2 * t)
    have h3 : Integrable (fun ω ↦ t ^ 2 * g ω ^ 2) P := hg.integrable_sq.const_mul (t ^ 2)
    have h0 : 0 ≤ ∫ ω, (f ω + t * g ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hid : ∫ ω, (f ω + t * g ω) ^ 2 ∂P = a + 2 * b * t + c * t ^ 2 := by
      calc ∫ ω, (f ω + t * g ω) ^ 2 ∂P
          = ∫ ω, ((f ω ^ 2 + 2 * t * (f ω * g ω)) + t ^ 2 * g ω ^ 2) ∂P := by
            congr 1 with ω; ring
        _ = (∫ ω, (f ω ^ 2 + 2 * t * (f ω * g ω)) ∂P) + ∫ ω, t ^ 2 * g ω ^ 2 ∂P :=
            integral_add (h1.add h2) h3
        _ = a + 2 * b * t + c * t ^ 2 := by
            rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
            dsimp only [a, b, c]; ring
    linarith
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · have hb : b = 0 := by
      by_contra hne
      have h1 := hq (-(a + 1) / (2 * b))
      rw [← hc0, zero_mul, add_zero] at h1
      have hcancel : 2 * b * (-(a + 1) / (2 * b)) = -(a + 1) := by field_simp [hne]
      linarith
    rw [hb, ← hc0]; norm_num
  · have h1 := hq (-b / c)
    have hmul : 2 * b * (-b / c) + c * (-b / c) ^ 2 = -(b ^ 2 / c) := by
      field_simp [hcpos.ne']; ring
    have h2 : b ^ 2 / c ≤ a := by linarith
    exact (div_le_iff₀ hcpos).mp h2

/-- Dyadic increment covariance `\phi^{(m,n)}_{j,k}` of `X` under `P` on `[0, 1]`. -/
def incrCov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n j k : ℕ) : ℝ :=
  ∫ ω,
    (X ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) ω -
      X (((j - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω) *
    (X ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ω -
      X (((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ∂P

/-- Definitional expansion of `incrCov`. -/
theorem incrCov_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n j k : ℕ) :
    incrCov X P m n j k =
      ∫ ω,
        (X ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) ω -
          X (((j - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω) *
        (X ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ω -
          X (((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ∂P := by
  rfl

/-- Evaluation formula for `incrCov`. -/
@[simp, grind =]
theorem incrCov_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n j k : ℕ) :
    incrCov X P m n j k =
      ∫ ω,
        (X ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) ω -
          X (((j - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω) *
        (X ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ω -
          X (((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ∂P := by
  rfl

/-- Symmetry of the dyadic increment covariance `incrCov`. -/
theorem incrCov_symm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n j k : ℕ) :
    incrCov X P m n j k = incrCov X P n m k j := by
  simp only [incrCov_apply, mul_comm]

/-- Diagonal dyadic increment covariances are nonnegative. -/
theorem incrCov_self_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (n k : ℕ) :
    0 ≤ incrCov X P n n k k := by
  rw [incrCov_apply]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- Cauchy-Schwarz inequality for dyadic increment covariances when time marginals are in `L²`. -/
theorem incrCov_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (m n j k : ℕ) :
    incrCov X P m n j k ^ 2 ≤ incrCov X P m m j j * incrCov X P n n k k := by
  simp only [incrCov_apply]
  have hf : MemLp (fun ω ↦
      X ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) ω -
        X (((j - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω) 2 P := (hX _).sub (hX _)
  have hg : MemLp (fun ω ↦
      X ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ω -
        X (((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) 2 P := (hX _).sub (hX _)
  simpa only [sq] using integral_mul_sq_le_integral_sq hf hg

private lemma nnreal_dyadic_pred_div {n k : ℕ} (hk : 1 ≤ k) :
    (((2 * k - 1 - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)) =
      ((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
  have hnat : 2 * k - 1 - 1 = 2 * (k - 1) := by omega
  rw [hnat, Nat.cast_mul, Nat.cast_ofNat, pow_succ',
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]

private lemma nnreal_dyadic_double_div {n k : ℕ} :
    ((2 * k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1) = (k : ℝ≥0) / (2 : ℝ≥0) ^ n := by
  rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ',
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ≥0) ≠ 0)]

/-- Dyadic refinement identity in the right index for `incrCov`. -/
theorem incrCov_add_right {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {m n j k : ℕ}
    (hX : ∀ t, MemLp (X t) 2 P) (hk : 1 ≤ k) :
    incrCov X P m n j k =
      incrCov X P m (n + 1) j (2 * k - 1) + incrCov X P m (n + 1) j (2 * k) := by
  simp only [incrCov_apply]
  have hf : MemLp (fun ω ↦
      X ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) ω -
        X (((j - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω) 2 P := (hX _).sub (hX _)
  have hint1 : Integrable (fun ω ↦
      (X ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) ω - X (((j - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω) *
      (X (((2 * k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)) ω -
        X (((2 * k - 1 - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)) ω)) P :=
    hf.integrable_mul ((hX _).sub (hX _))
  have hint2 : Integrable (fun ω ↦
      (X ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) ω - X (((j - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω) *
      (X (((2 * k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)) ω -
        X (((2 * k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (n + 1)) ω)) P :=
    hf.integrable_mul ((hX _).sub (hX _))
  rw [← integral_add hint1 hint2]
  congr 1 with ω
  rw [nnreal_dyadic_pred_div hk, nnreal_dyadic_double_div]
  ring

/-- Dyadic refinement identity in the left index for `incrCov`. -/
theorem incrCov_add_left {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {m n j k : ℕ}
    (hX : ∀ t, MemLp (X t) 2 P) (hj : 1 ≤ j) :
    incrCov X P m n j k =
      incrCov X P (m + 1) n (2 * j - 1) k + incrCov X P (m + 1) n (2 * j) k := by
  rw [incrCov_symm, incrCov_add_right hX hj, incrCov_symm, incrCov_symm X P n (m + 1)]

/-- For a centered integrable process, `incrCov` equals the `ProbabilityTheory.covariance` of
the corresponding dyadic increments. -/
theorem incrCov_eq_covariance_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {m n j k : ℕ}
    (hX_int : ∀ t, Integrable (X t) P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0) :
    incrCov X P m n j k =
      cov[fun ω ↦
          X ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) ω -
            X (((j - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω,
        fun ω ↦
          X ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ω -
            X (((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω; P] := by
  have hint1 :
      ∫ ω, (X ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) ω -
        X (((j - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω) ∂P = 0 := by
    rw [integral_sub (hX_int _) (hX_int _), hX_mean, hX_mean, sub_self]
  have hint2 :
      ∫ ω, (X ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ω -
        X (((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ∂P = 0 := by
    rw [integral_sub (hX_int _) (hX_int _), hX_mean, hX_mean, sub_self]
  simp only [incrCov_apply, ProbabilityTheory.covariance, hint1, hint2, sub_zero]

/-- The normalized double sum `a_{m,n}` of squared dyadic increment covariances. -/
def doubleIncrCovSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((m + n : ℕ) : ℝ) *
    ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m),
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P m n j k ^ 2

/-- Definitional expansion of `doubleIncrCovSum`. -/
theorem doubleIncrCovSum_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n : ℕ) :
    doubleIncrCovSum X P m n =
      (2 : ℝ) ^ ((m + n : ℕ) : ℝ) *
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P m n j k ^ 2 := by
  rfl

/-- Evaluation formula for `doubleIncrCovSum`. -/
@[simp]
theorem doubleIncrCovSum_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n : ℕ) :
    doubleIncrCovSum X P m n =
      (2 : ℝ) ^ ((m + n : ℕ) : ℝ) *
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P m n j k ^ 2 := by
  rfl

/-- The `c`-scaled double sum of squared dyadic increment covariances. -/
def scaledDoubleIncrCovSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n : ℕ) : ℝ :=
  (2 : ℝ) ^ (c * ((m + n : ℕ) : ℝ)) *
    ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m),
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P m n j k ^ 2

/-- Definitional expansion of `scaledDoubleIncrCovSum`. -/
theorem scaledDoubleIncrCovSum_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n : ℕ) :
    scaledDoubleIncrCovSum c X P m n =
      (2 : ℝ) ^ (c * ((m + n : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P m n j k ^ 2 := by
  rfl

/-- Evaluation formula for `scaledDoubleIncrCovSum`. -/
@[simp]
theorem scaledDoubleIncrCovSum_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n : ℕ) :
    scaledDoubleIncrCovSum c X P m n =
      (2 : ℝ) ^ (c * ((m + n : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P m n j k ^ 2 := by
  rfl

/-- `doubleIncrCovSum` is the `c = 1` specialization of `scaledDoubleIncrCovSum`. -/
theorem doubleIncrCovSum_eq_scaledDoubleIncrCovSum_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n : ℕ) :
    doubleIncrCovSum X P m n = scaledDoubleIncrCovSum 1 X P m n := by
  simp only [doubleIncrCovSum_apply, scaledDoubleIncrCovSum_apply, one_mul]

/-- `doubleIncrCovSum` is nonnegative. -/
theorem doubleIncrCovSum_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n : ℕ) :
    0 ≤ doubleIncrCovSum X P m n := by
  rw [doubleIncrCovSum_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `scaledDoubleIncrCovSum` is nonnegative. -/
theorem scaledDoubleIncrCovSum_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n : ℕ) :
    0 ≤ scaledDoubleIncrCovSum c X P m n := by
  rw [scaledDoubleIncrCovSum_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Symmetry of `scaledDoubleIncrCovSum` in `(m, n)`. -/
theorem scaledDoubleIncrCovSum_symm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (c : ℝ) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n : ℕ) :
    scaledDoubleIncrCovSum c X P m n = scaledDoubleIncrCovSum c X P n m := by
  simp only [scaledDoubleIncrCovSum_apply, add_comm m n]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [incrCov_symm]

/-- Symmetry of `doubleIncrCovSum` in `(m, n)`. -/
theorem doubleIncrCovSum_symm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (m n : ℕ) :
    doubleIncrCovSum X P m n = doubleIncrCovSum X P n m := by
  simp only [doubleIncrCovSum_eq_scaledDoubleIncrCovSum_one, scaledDoubleIncrCovSum_symm]

end IncrCov

section TrifbmBoundConsts

/-- First constant `L₁ = 2 ^ K * (1 - K) * K * H ^ 2` in trifractional covariance bounds. -/
def trifbmBoundConst₁ (H K : ℝ) : ℝ := (2 : ℝ) ^ K * (1 - K) * K * H ^ 2

/-- Definitional expansion of `trifbmBoundConst₁`. -/
theorem trifbmBoundConst₁_def (H K : ℝ) :
    trifbmBoundConst₁ H K = (2 : ℝ) ^ K * (1 - K) * K * H ^ 2 := by
  rfl

/-- Evaluation formula for `trifbmBoundConst₁`. -/
@[simp]
theorem trifbmBoundConst₁_apply (H K : ℝ) :
    trifbmBoundConst₁ H K = (2 : ℝ) ^ K * (1 - K) * K * H ^ 2 := by
  rfl

/-- Positivity of `trifbmBoundConst₁` for `0 < H` and `0 < K < 1`. -/
theorem trifbmBoundConst₁_pos {H K : ℝ} (hH : 0 < H) (hK0 : 0 < K) (hK1 : K < 1) :
    0 < trifbmBoundConst₁ H K := by
  rw [trifbmBoundConst₁_apply]
  have h1K : 0 < 1 - K := sub_pos.mpr hK1
  positivity

/-- Second constant `L₂ = 4 * K * (1 - K) * H ^ 2` in trifractional covariance bounds. -/
def trifbmBoundConst₂ (H K : ℝ) : ℝ := 4 * K * (1 - K) * H ^ 2

/-- Definitional expansion of `trifbmBoundConst₂`. -/
theorem trifbmBoundConst₂_def (H K : ℝ) :
    trifbmBoundConst₂ H K = 4 * K * (1 - K) * H ^ 2 := by
  rfl

/-- Evaluation formula for `trifbmBoundConst₂`. -/
@[simp]
theorem trifbmBoundConst₂_apply (H K : ℝ) :
    trifbmBoundConst₂ H K = 4 * K * (1 - K) * H ^ 2 := by
  rfl

/-- Positivity of `trifbmBoundConst₂` for `0 < H` and `0 < K < 1`. -/
theorem trifbmBoundConst₂_pos {H K : ℝ} (hH : 0 < H) (hK0 : 0 < K) (hK1 : K < 1) :
    0 < trifbmBoundConst₂ H K := by
  rw [trifbmBoundConst₂_apply]
  have h1K : 0 < 1 - K := sub_pos.mpr hK1
  positivity

/-- Third constant `L₃ = 2 * H * K * (1 - K)` in trifractional covariance bounds. -/
def trifbmBoundConst₃ (H K : ℝ) : ℝ := 2 * H * K * (1 - K)

/-- Definitional expansion of `trifbmBoundConst₃`. -/
theorem trifbmBoundConst₃_def (H K : ℝ) :
    trifbmBoundConst₃ H K = 2 * H * K * (1 - K) := by
  rfl

/-- Evaluation formula for `trifbmBoundConst₃`. -/
@[simp]
theorem trifbmBoundConst₃_apply (H K : ℝ) :
    trifbmBoundConst₃ H K = 2 * H * K * (1 - K) := by
  rfl

/-- Positivity of `trifbmBoundConst₃` for `0 < H` and `0 < K < 1`. -/
theorem trifbmBoundConst₃_pos {H K : ℝ} (hH : 0 < H) (hK0 : 0 < K) (hK1 : K < 1) :
    0 < trifbmBoundConst₃ H K := by
  rw [trifbmBoundConst₃_apply]
  have h1K : 0 < 1 - K := sub_pos.mpr hK1
  positivity

end TrifbmBoundConsts

section GaussianIsserlis

private lemma memLp_sq_of_memLp_two_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} {p : ℝ≥0∞} (hp : p ≠ ∞) (hf : MemLp f (2 * p) P) :
    MemLp (fun ω ↦ f ω ^ 2) p P := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [memLp_zero_iff_aestronglyMeasurable]
    exact hf.aestronglyMeasurable.pow 2
  · have hht : ENNReal.HolderTriple (2 * p) (2 * p) p := by
      refine ⟨?_⟩
      rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← two_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    have hmul : (fun ω ↦ f ω ^ 2) = f * f := by ext ω; simp [sq]
    rw [hmul]
    exact hf.mul hf

/-- For any Gaussian process `X`, the weighted quadratic variation belongs to `Lᵖ(P)` for every
finite `p ≠ ∞`. -/
theorem memLp_weightedQuadraticVar_of_ne_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P)
    (T : ℝ≥0) (α : ℝ) (n : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (weightedQuadraticVar X T α n) p P := by
  rw [weightedQuadraticVar_def]
  refine MemLp.const_mul ?_ _
  refine memLp_finsetSum _ fun k _ ↦ ?_
  exact memLp_sq_of_memLp_two_mul hp
    (hX.hasGaussianLaw_fun_sub.memLp (ENNReal.mul_ne_top (by simp) hp))

/-- For any Gaussian process `X`, the weighted quadratic variation belongs to `L²(P)`. -/
theorem memLp_weightedQuadraticVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P)
    (T : ℝ≥0) (α : ℝ) (n : ℕ) :
    MemLp (weightedQuadraticVar X T α n) 2 P :=
  memLp_weightedQuadraticVar_of_ne_top hX T α n (by simp)

/-- For any Gaussian process `X`, the weighted quadratic variation is `P`-integrable. -/
theorem integrable_weightedQuadraticVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P)
    (T : ℝ≥0) (α : ℝ) (n : ℕ) :
    Integrable (weightedQuadraticVar X T α n) P := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact (memLp_weightedQuadraticVar hX T α n).integrable one_le_two

/-- Expectation of `weightedQuadraticVar X 1 α n` for any Gaussian process. -/
theorem integral_weightedQuadraticVar_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P) (α : ℝ) (n : ℕ) :
    ∫ ω, weightedQuadraticVar X 1 α n ω ∂P =
      (2 : ℝ) ^ (α * (n : ℝ)) *
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n k k := by
  simp only [weightedQuadraticVar_apply, mul_one, incrCov_apply]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1 with ω
    exact sq _
  · intro k _
    exact (hX.hasGaussianLaw_fun_sub.memLp_two).integrable_sq

private lemma hasGaussianLaw_pair_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P) (t₁ t₂ t₃ t₄ : ℝ≥0) :
    HasGaussianLaw (fun ω ↦ (X t₁ ω - X t₂ ω, X t₃ ω - X t₄ ω)) P := by
  classical
  let I : Finset ℝ≥0 := {t₁, t₂, t₃, t₄}
  let L : (I → ℝ) →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.proj ⟨t₁, by simp [I]⟩ - ContinuousLinearMap.proj ⟨t₂, by simp [I]⟩)
      (ContinuousLinearMap.proj ⟨t₃, by simp [I]⟩ - ContinuousLinearMap.proj ⟨t₄, by simp [I]⟩)
  exact (hX.hasGaussianLaw I).map L

private lemma cov_sq_sq_of_centered_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P)
    (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0) (t₁ t₂ t₃ t₄ : ℝ≥0) :
    cov[fun ω ↦ (X t₁ ω - X t₂ ω) ^ 2, fun ω ↦ (X t₃ ω - X t₄ ω) ^ 2; P] =
      2 * (∫ ω, (X t₁ ω - X t₂ ω) * (X t₃ ω - X t₄ ω) ∂P) ^ 2 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let U : Ω → ℝ := fun ω ↦ X t₁ ω - X t₂ ω
  let V : Ω → ℝ := fun ω ↦ X t₃ ω - X t₄ ω
  have hU_mem4 : MemLp U (2 * 2) P := hX.hasGaussianLaw_fun_sub.memLp (by norm_num)
  have hV_mem4 : MemLp V (2 * 2) P := hX.hasGaussianLaw_fun_sub.memLp (by norm_num)
  rw [covariance_eq_sub (memLp_sq_of_memLp_two_mul (by simp) hU_mem4)
    (memLp_sq_of_memLp_two_mul (by simp) hV_mem4)]
  have hUV : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P := hasGaussianLaw_pair_sub hX t₁ t₂ t₃ t₄
  let ν : Measure (ℝ × ℝ) := P.map (fun ω ↦ (U ω, V ω))
  have hν : IsGaussian ν := hUV.isGaussian_map
  let π₁ : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ
  let π₂ : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hπ₁_id : π₁ ν[id] = 0 := by
    change π₁ (∫ x : ℝ × ℝ, id x ∂ν) = 0
    rw [← π₁.integral_comp_comm IsGaussian.integrable_id]
    change ∫ p : ℝ × ℝ, p.1 ∂(P.map (fun ω ↦ (U ω, V ω))) = 0
    rw [integral_map hUV.aemeasurable measurable_fst.aestronglyMeasurable]
    simp only [U, integral_sub (hX.hasGaussianLaw_eval _).integrable
      (hX.hasGaussianLaw_eval _).integrable, hX_mean, sub_self]
  have hπ₂_id : π₂ ν[id] = 0 := by
    change π₂ (∫ x : ℝ × ℝ, id x ∂ν) = 0
    rw [← π₂.integral_comp_comm IsGaussian.integrable_id]
    change ∫ p : ℝ × ℝ, p.2 ∂(P.map (fun ω ↦ (U ω, V ω))) = 0
    rw [integral_map hUV.aemeasurable measurable_snd.aestronglyMeasurable]
    simp only [V, integral_sub (hX.hasGaussianLaw_eval _).integrable
      (hX.hasGaussianLaw_eval _).integrable, hX_mean, sub_self]
  have hL0 (L : StrongDual ℝ (ℝ × ℝ)) : L ν[id] = 0 := by
    have hL : L = (L (1, 0)) • π₁ + (L (0, 1)) • π₂ := by
      refine ContinuousLinearMap.ext fun p ↦ ?_
      have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := Prod.ext (by simp) (by simp)
      calc L p = L (p.1 • (1, 0) + p.2 • (0, 1)) := congrArg L hp
        _ = (L (1, 0) • π₁ + L (0, 1) • π₂) p := by
            simp only [map_add, map_smul, add_apply, smul_apply, π₁, π₂,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
            ring
    rw [hL, add_apply, smul_apply, smul_apply, hπ₁_id, hπ₂_id, smul_zero, smul_zero, add_zero]
  have hisserlis := IsGaussian.integral_mul_mul_mul_sub_dual ν π₁ π₁ π₂ π₂
  have hlhs :
      (∫ x : ℝ × ℝ, π₁ (x - ν[id]) * π₁ (x - ν[id]) *
        π₂ (x - ν[id]) * π₂ (x - ν[id]) ∂ν) = ∫ ω, U ω ^ 2 * V ω ^ 2 ∂P := by
    have hsub : (fun x : ℝ × ℝ ↦ π₁ (x - ν[id]) * π₁ (x - ν[id]) *
        π₂ (x - ν[id]) * π₂ (x - ν[id])) = fun x : ℝ × ℝ ↦ x.1 * x.1 * x.2 * x.2 := by
      ext x
      rw [map_sub, map_sub, hπ₁_id, hπ₂_id, sub_zero, sub_zero]
      rfl
    rw [hsub, integral_map hUV.aemeasurable (by fun_prop)]
    congr 1 with ω; ring
  have hcov (L₁ L₂ : StrongDual ℝ (ℝ × ℝ)) :
      covarianceBilinDual ν L₁ L₂ = ∫ ω, L₁ (U ω, V ω) * L₂ (U ω, V ω) ∂P := by
    rw [covarianceBilinDual_apply' IsGaussian.memLp_two_id]
    have hsub : (fun x : ℝ × ℝ ↦ L₁ (x - ν[id]) * L₂ (x - ν[id])) =
        fun x : ℝ × ℝ ↦ L₁ x * L₂ x := by
      ext x; rw [map_sub, map_sub, hL0 L₁, hL0 L₂, sub_zero, sub_zero]
    rw [hsub, integral_map hUV.aemeasurable (by fun_prop)]
  rw [hlhs, hcov π₁ π₁, hcov π₂ π₂, hcov π₁ π₂] at hisserlis
  simp only [π₁, π₂, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ← sq] at hisserlis
  change ∫ ω, U ω ^ 2 * V ω ^ 2 ∂P - (∫ ω, U ω ^ 2 ∂P) * (∫ ω, V ω ^ 2 ∂P) =
    2 * (∫ ω, U ω * V ω ∂P) ^ 2
  linarith

/-- Covariance of `weightedQuadraticVar X 1 α m` and `weightedQuadraticVar X 1 β n` for a
centered Gaussian process, via Isserlis' theorem. -/
theorem cov_weightedQuadraticVar_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (α β : ℝ) (m n : ℕ) :
    cov[weightedQuadraticVar X 1 α m, weightedQuadraticVar X 1 β n; P] =
      2 * (2 : ℝ) ^ (α * (m : ℝ) + β * (n : ℝ)) *
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m),
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P m n j k ^ 2 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [weightedQuadraticVar_def, weightedQuadraticVar_def]
  simp only [mul_one]
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance_fun_sum_fun_sum']
  · have hterm (j k : ℕ) :
        cov[fun ω ↦
            (X ((j : ℝ≥0) / (2 : ℝ≥0) ^ m) ω -
              X (((j - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m) ω) ^ 2,
          fun ω ↦
            (X ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ω -
              X (((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ^ 2; P] =
          2 * incrCov X P m n j k ^ 2 := by
      rw [incrCov_apply]
      exact cov_sq_sq_of_centered_gaussian hX hX_mean _ _ _ _
    simp_rw [hterm, ← Finset.mul_sum, Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    ring
  · exact fun j _ ↦
      memLp_sq_of_memLp_two_mul (by simp) (hX.hasGaussianLaw_fun_sub.memLp (by norm_num))
  · exact fun k _ ↦
      memLp_sq_of_memLp_two_mul (by simp) (hX.hasGaussianLaw_fun_sub.memLp (by norm_num))

/-- Variance of `weightedQuadraticVar X 1 α n` for a centered Gaussian process. -/
theorem variance_weightedQuadraticVar_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (α : ℝ) (n : ℕ) :
    Var[weightedQuadraticVar X 1 α n; P] =
      2 * (2 : ℝ) ^ (2 * α * (n : ℝ)) *
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ n),
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov X P n n j k ^ 2 := by
  rw [← covariance_self (aemeasurable_weightedQuadraticVar hX.aemeasurable 1 α n),
    cov_weightedQuadraticVar_one hX hX_mean,
    show α * (n : ℝ) + α * (n : ℝ) = 2 * α * (n : ℝ) by ring]

/-- `L²` increment identity between levels `m` and `n` of `weightedQuadraticVar X 1 α`. -/
theorem integral_sub_sq_weightedQuadraticVar_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P)
    (α : ℝ) (m n : ℕ) :
    ∫ ω, (weightedQuadraticVar X 1 α m ω - weightedQuadraticVar X 1 α n ω) ^ 2 ∂P =
      (∫ ω, weightedQuadraticVar X 1 α m ω ∂P -
          ∫ ω, weightedQuadraticVar X 1 α n ω ∂P) ^ 2 +
        (Var[weightedQuadraticVar X 1 α m; P] + Var[weightedQuadraticVar X 1 α n; P] -
          2 * cov[weightedQuadraticVar X 1 α m, weightedQuadraticVar X 1 α n; P]) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hm := memLp_weightedQuadraticVar hX 1 α m
  have hn := memLp_weightedQuadraticVar hX 1 α n
  have hv := variance_eq_sub (hm.sub hn)
  have hint :
      P[weightedQuadraticVar X 1 α m - weightedQuadraticVar X 1 α n] =
        ∫ ω, weightedQuadraticVar X 1 α m ω ∂P -
          ∫ ω, weightedQuadraticVar X 1 α n ω ∂P :=
    integral_sub (hm.integrable one_le_two) (hn.integrable one_le_two)
  have hvar := variance_sub hm hn
  have hsq : P[(weightedQuadraticVar X 1 α m - weightedQuadraticVar X 1 α n) ^ 2] =
      ∫ ω, (weightedQuadraticVar X 1 α m ω - weightedQuadraticVar X 1 α n ω) ^ 2 ∂P := rfl
  rw [hint, hsq] at hv
  linarith [hv, hvar]

private lemma integrable_pow_four_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ f ω ^ 4) P := by
  have h4 (ω : Ω) : ‖f ω‖ ^ (4 : ℕ) = f ω ^ 4 := by
    rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  exact (hf.integrable_norm_pow (by norm_num)).congr (Eventually.of_forall h4)

private lemma eLpNorm_four_toReal_pow_four {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 4 P) :
    (eLpNorm f 4 P).toReal ^ 4 = ∫ ω, f ω ^ 4 ∂P := by
  have h4 (ω : Ω) : ‖f ω‖ ^ (4 : ℕ) = f ω ^ 4 := by
    rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hint4 : Integrable (fun ω ↦ f ω ^ 4) P := integrable_pow_four_of_memLp hf
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ (4 : ℝ) ∂P = ENNReal.ofReal (∫ ω, f ω ^ 4 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint4
      (Eventually.of_forall fun ω ↦ by change 0 ≤ f ω ^ 4; rw [← h4]; positivity)]
    congr 1 with ω
    rw [Real.eNorm_eq_ofReal_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), show |f ω| ^ (4 : ℕ) = f ω ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
  have hnn : 0 ≤ ∫ ω, f ω ^ 4 ∂P := integral_nonneg fun ω ↦ by rw [← h4]; positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
    show (4 : ℝ≥0∞).toReal = (4 : ℝ) by norm_num, hlint,
    ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _),
    ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- Fourth-moment bound `∫ (S_n) ^ 4 ≤ 105 * (∫ S_n) ^ 4` for the weighted quadratic variation of a
centered Gaussian process. -/
theorem integral_pow_four_weightedQuadraticVar_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (T : ℝ≥0) (α : ℝ) (n : ℕ) :
    ∫ ω, weightedQuadraticVar X T α n ω ^ 4 ∂P ≤
      105 * (∫ ω, weightedQuadraticVar X T α n ω ∂P) ^ 4 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Δ : ℕ → Ω → ℝ := fun k ω ↦
    X (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
      X ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω
  have hΔ_gauss (k : ℕ) : HasGaussianLaw (Δ k) P := hX.hasGaussianLaw_fun_sub
  have hΔ_mem4 (k : ℕ) : MemLp (fun ω ↦ Δ k ω ^ 2) 4 P :=
    memLp_sq_of_memLp_two_mul (by simp) ((hΔ_gauss k).memLp (by norm_num))
  have hΔ_eighth (k : ℕ) :
      ∫ ω, ((Δ k ω) ^ 2) ^ 4 ∂P = 105 * (∫ ω, Δ k ω ^ 2 ∂P) ^ 4 := by
    have hint_id : P[Δ k] = 0 := by
      simp only [Δ, integral_sub (hX.hasGaussianLaw_eval _).integrable
        (hX.hasGaussianLaw_eval _).integrable, hX_mean, sub_self]
    have hlaw := (hΔ_gauss k).map_eq_gaussianReal
    rw [hint_id] at hlaw
    have hvar : Var[Δ k; P] = ∫ ω, Δ k ω ^ 2 ∂P :=
      variance_of_integral_eq_zero (hΔ_gauss k).aemeasurable hint_id
    have h8 : ∫ ω, (Δ k ω) ^ 8 ∂P =
        ∫ x, (x - 0) ^ (2 * 4) ∂gaussianReal 0 Var[Δ k; P].toNNReal := by
      rw [← hlaw, integral_map (hΔ_gauss k).aemeasurable (by fun_prop)]
      simp only [sub_zero, Nat.reduceMul]
    rw [TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal,
      Real.coe_toNNReal _ (variance_nonneg _ _), hvar] at h8
    have hfact : ((Nat.doubleFactorial (2 * 4 - 1)) : ℝ) = 105 := by
      norm_num [Nat.doubleFactorial]
    have hpow8 : (fun ω ↦ ((Δ k ω) ^ 2) ^ 4) = fun ω ↦ (Δ k ω) ^ 8 := by ext ω; ring
    rw [hpow8, h8, hfact, mul_comm]
  have heLp_elem (k : ℕ) :
      (eLpNorm (fun ω ↦ Δ k ω ^ 2) 4 P).toReal ≤
        (105 : ℝ) ^ (1 / 4 : ℝ) * ∫ ω, Δ k ω ^ 2 ∂P := by
    have h_eq := eLpNorm_four_toReal_pow_four (hΔ_mem4 k)
    have h_rhs : ((105 : ℝ) ^ (1 / 4 : ℝ) * ∫ ω, Δ k ω ^ 2 ∂P) ^ 4 =
        105 * (∫ ω, Δ k ω ^ 2 ∂P) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((105 : ℝ) ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hle4 : (eLpNorm (fun ω ↦ Δ k ω ^ 2) 4 P).toReal ^ 4 ≤
        ((105 : ℝ) ^ (1 / 4 : ℝ) * ∫ ω, Δ k ω ^ 2 ∂P) ^ 4 := by
      rw [h_eq, hΔ_eighth k, h_rhs]
    exact le_of_pow_le_pow_left₀ (by norm_num)
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)) hle4
  have hmemS : MemLp (weightedQuadraticVar X T α n) 4 P :=
    memLp_weightedQuadraticVar_of_ne_top hX T α n (by simp)
  have heLp_sum :
      eLpNorm (weightedQuadraticVar X T α n) 4 P ≤
        ENNReal.ofReal ((2 : ℝ) ^ (α * (n : ℝ))) *
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), eLpNorm (fun ω ↦ Δ k ω ^ 2) 4 P := by
    rw [weightedQuadraticVar_def]
    have hsmul :
        (fun ω ↦ (2 : ℝ) ^ (α * (n : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), Δ k ω ^ 2) =
          ((2 : ℝ) ^ (α * (n : ℝ))) •
            (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), fun ω ↦ Δ k ω ^ 2) := by
      ext ω; simp [smul_eq_mul]
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (eLpNorm_sum_le (by norm_num)) (by simp)
  have hfin : ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), eLpNorm (fun ω ↦ Δ k ω ^ 2) 4 P ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun k _ ↦ (hΔ_mem4 k).eLpNorm_ne_top
  have h1 :
      (eLpNorm (weightedQuadraticVar X T α n) 4 P).toReal ≤
        (2 : ℝ) ^ (α * (n : ℝ)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (eLpNorm (fun ω ↦ Δ k ω ^ 2) 4 P).toReal := by
    have h0 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) heLp_sum
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_sum (fun k _ ↦ (hΔ_mem4 k).eLpNorm_ne_top)] at h0
  have hint_S :
      ∫ ω, weightedQuadraticVar X T α n ω ∂P =
        (2 : ℝ) ^ (α * (n : ℝ)) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), ∫ ω, Δ k ω ^ 2 ∂P := by
    rw [weightedQuadraticVar_def, integral_const_mul, integral_finsetSum]
    intro k _
    exact (hΔ_gauss k).memLp_two.integrable_sq
  have htoReal :
      (eLpNorm (weightedQuadraticVar X T α n) 4 P).toReal ≤
        (105 : ℝ) ^ (1 / 4 : ℝ) * ∫ ω, weightedQuadraticVar X T α n ω ∂P := by
    have h2 :
        (2 : ℝ) ^ (α * (n : ℝ)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (eLpNorm (fun ω ↦ Δ k ω ^ 2) 4 P).toReal ≤
          (2 : ℝ) ^ (α * (n : ℝ)) *
            ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), ((105 : ℝ) ^ (1 / 4 : ℝ) * ∫ ω, Δ k ω ^ 2 ∂P) := by
      gcongr with k _; exact heLp_elem k
    rw [← Finset.mul_sum] at h2
    calc (eLpNorm (weightedQuadraticVar X T α n) 4 P).toReal
        ≤ (2 : ℝ) ^ (α * (n : ℝ)) *
            ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (eLpNorm (fun ω ↦ Δ k ω ^ 2) 4 P).toReal := h1
      _ ≤ (2 : ℝ) ^ (α * (n : ℝ)) *
            ((105 : ℝ) ^ (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), ∫ ω, Δ k ω ^ 2 ∂P) := h2
      _ = (105 : ℝ) ^ (1 / 4 : ℝ) * ∫ ω, weightedQuadraticVar X T α n ω ∂P := by
          rw [hint_S]; ring
  have hpow_le := pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 4
  have h105 : ((105 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 105 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [eLpNorm_four_toReal_pow_four hmemS, mul_pow, h105] at hpow_le
  exact hpow_le

end GaussianIsserlis

section AsymptoticHelpers

/-- Borel-Cantelli almost-sure convergence to `0` from summable second moments. -/
theorem tendsto_zero_ae_of_summable_second_moment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {S : ℕ → Ω → ℝ}
    (hS : ∀ n, MemLp (S n) 2 P)
    (hSq : Summable (fun n ↦ ∫ ω, S n ω ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω) atTop (𝓝 0) := by
  have hband (k : ℕ) :
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |S n ω| < 1 / ((k : ℝ) + 1) := by
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hmeas (n : ℕ) :
        P {ω | ε ≤ |S n ω|} ≤ ENNReal.ofReal ((∫ ω, S n ω ^ 2 ∂P) / ε ^ 2) := by
      have hmul :
          ENNReal.ofReal (ε ^ 2) * P {ω | ε ≤ |S n ω|} ≤
            ∫⁻ ω, ENNReal.ofReal (S n ω ^ 2) ∂P := by
        have hsub :
            {ω | ε ≤ |S n ω|} ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (S n ω ^ 2)} := by
          intro ω hω
          exact ENNReal.ofReal_le_ofReal (by
            have h1 : |ε| ≤ |S n ω| := by rwa [abs_of_pos hε]
            exact sq_le_sq.mpr h1)
        calc ENNReal.ofReal (ε ^ 2) * P {ω | ε ≤ |S n ω|}
            ≤ ENNReal.ofReal (ε ^ 2) *
                P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (S n ω ^ 2)} := by gcongr
          _ ≤ ∫⁻ ω, ENNReal.ofReal (S n ω ^ 2) ∂P :=
              mul_meas_ge_le_lintegral₀ ((hS n).aemeasurable.pow_const 2 |>.ennreal_ofReal) _
      have hlint :
          ∫⁻ ω, ENNReal.ofReal (S n ω ^ 2) ∂P = ENNReal.ofReal (∫ ω, S n ω ^ 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal (hS n).integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      rw [hlint] at hmul
      rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε), ENNReal.div_eq_inv_mul,
        ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hε), mul_comm]
      have hinv : ENNReal.ofReal (ε ^ 2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hε)
      calc P {ω | ε ≤ |S n ω|}
          = (ENNReal.ofReal (ε ^ 2))⁻¹ * (ENNReal.ofReal (ε ^ 2) * P {ω | ε ≤ |S n ω|}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hinv ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (ε ^ 2))⁻¹ * ENNReal.ofReal (∫ ω, S n ω ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_left hmul (by simp)
        _ = ENNReal.ofReal (∫ ω, S n ω ^ 2 ∂P) * ENNReal.ofReal ((ε ^ 2)⁻¹) := by
            rw [mul_comm, ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hε)]
    have hsum : ∑' n, P {ω | ε ≤ |S n ω|} ≠ ∞ := by
      have hs : Summable (fun n ↦ (∫ ω, S n ω ^ 2 ∂P) / ε ^ 2) := hSq.div_const (ε ^ 2)
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hmeas) ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (sq_nonneg _)) hs]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    filter_upwards [hω] with n hn
    simpa only [Set.mem_ofPred_eq, not_le] using hn
  filter_upwards [ae_all_iff.mpr hband] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := (hω k).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact lt_trans (hN n hn) hk

/-- Borel-Cantelli almost-sure convergence to `0` from `E[Sₙ] → 0` and `∑ Var[Sₙ] < ∞`. -/
theorem tendsto_zero_ae_of_tendsto_integral_of_summable_variance
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {S : ℕ → Ω → ℝ} (hS : ∀ n, MemLp (S n) 2 P)
    (hMean : Tendsto (fun n ↦ ∫ ω, S n ω ∂P) atTop (𝓝 0))
    (hVar : Summable (fun n ↦ Var[S n; P])) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω) atTop (𝓝 0) := by
  have hS' : ∀ n, MemLp (fun ω ↦ S n ω - ∫ x, S n x ∂P) 2 P :=
    fun n ↦ (hS n).sub (memLp_const _)
  have hSq : Summable (fun n ↦ ∫ ω, (S n ω - ∫ x, S n x ∂P) ^ 2 ∂P) :=
    hVar.congr fun n ↦ variance_eq_integral (hS n).aemeasurable
  filter_upwards [tendsto_zero_ae_of_summable_second_moment hS' hSq] with ω hω
  simpa using hω.add hMean

/-- If `Sₙ` is uniformly bounded in `L⁴` and converges in probability, then `Sₘ - Sₙ → 0` in
`L²`. -/
theorem tendsto_integral_sq_sub_of_tendstoInMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hS4 : ∀ n, MemLp (S n) 4 P)
    (hBdd : ∃ C : ℝ, ∀ n, ∫ ω, S n ω ^ 4 ∂P ≤ C)
    (hConv : TendstoInMeasure P S atTop Y) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∫ ω, (S m ω - S n ω) ^ 2 ∂P < ε := by
  intro ε hε
  obtain ⟨C, hC⟩ := hBdd
  let C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hC₀ (n : ℕ) : ∫ ω, S n ω ^ 4 ∂P ≤ C₀ := (hC n).trans (le_max_left C 0)
  let δ : ℝ := √(ε / 2)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (half_pos hε)
  have hδ_sq : δ ^ 2 = ε / 2 := Real.sq_sqrt (half_pos hε).le
  let η : ℝ := (ε / 2) ^ 2 / (4 * (16 * C₀ + 1))
  have hη : 0 < η := by positivity
  have htm := (MeasureTheory.tendstoInMeasure_iff_measureReal_norm.mp hConv) (δ / 2) (half_pos hδ)
  rw [Metric.tendsto_atTop] at htm
  obtain ⟨N, hN⟩ := htm (η / 2) (half_pos hη)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  let f : Ω → ℝ := (hS4 m).aestronglyMeasurable.mk (S m)
  let g : Ω → ℝ := (hS4 n).aestronglyMeasurable.mk (S n)
  let h : Ω → ℝ := fun ω ↦ f ω - g ω
  have hh_ae : (fun ω ↦ S m ω - S n ω) =ᵐ[P] h :=
    (hS4 m).aestronglyMeasurable.ae_eq_mk.sub (hS4 n).aestronglyMeasurable.ae_eq_mk
  have hh_meas : Measurable h :=
    (hS4 m).aestronglyMeasurable.stronglyMeasurable_mk.measurable.sub
      (hS4 n).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let A : Set Ω := {ω | δ ≤ |h ω|}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hh_meas)
  have hPA : P.real A < η := by
    have hsub : ∀ᵐ ω ∂P, ω ∈ A →
        ω ∈ {ω | δ / 2 ≤ ‖S m ω - Y ω‖} ∪ {ω | δ / 2 ≤ ‖S n ω - Y ω‖} := by
      filter_upwards [hh_ae] with ω hω hωA
      rw [Set.mem_ofPred_eq, ← hω] at hωA
      have htri : |S m ω - S n ω| ≤ |S m ω - Y ω| + |S n ω - Y ω| := by
        simpa [abs_sub_comm (Y ω) (S n ω)] using abs_sub_le (S m ω) (Y ω) (S n ω)
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hnot
      linarith
    have hreal_bound (k : ℕ) (hk : k ≥ N) : P.real {ω | δ / 2 ≤ ‖S k ω - Y ω‖} < η / 2 := by
      have := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg MeasureTheory.measureReal_nonneg] at this
    have hmeas_le : P A ≤ P {ω | δ / 2 ≤ ‖S m ω - Y ω‖} + P {ω | δ / 2 ≤ ‖S n ω - Y ω‖} :=
      (measure_mono_ae hsub).trans (measure_union_le _ _)
    have hreal_le : P.real A ≤
        P.real {ω | δ / 2 ≤ ‖S m ω - Y ω‖} + P.real {ω | δ / 2 ≤ ‖S n ω - Y ω‖} := by
      simp only [MeasureTheory.measureReal_def]
      calc (P A).toReal
          ≤ (P {ω | δ / 2 ≤ ‖S m ω - Y ω‖} + P {ω | δ / 2 ≤ ‖S n ω - Y ω‖}).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
              hmeas_le
        _ = (P {ω | δ / 2 ≤ ‖S m ω - Y ω‖}).toReal +
              (P {ω | δ / 2 ≤ ‖S n ω - Y ω‖}).toReal :=
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    linarith [hreal_bound m hm, hreal_bound n hn]
  have hh_mem4 : MemLp h (2 * 2) P := by
    have h4 : MemLp h 4 P := ((hS4 m).sub (hS4 n)).ae_eq hh_ae
    simpa only [show (2 : ℝ≥0∞) * 2 = 4 by norm_num] using h4
  have hh2_mem2 : MemLp (fun ω ↦ h ω ^ 2) 2 P := memLp_sq_of_memLp_two_mul (by simp) hh_mem4
  have h1A_mem2 : MemLp (A.indicator (fun _ ↦ (1 : ℝ))) 2 P :=
    (memLp_const (1 : ℝ)).indicator hA_meas.nullMeasurableSet
  have hsplit : ∀ ω, h ω ^ 2 ≤ δ ^ 2 + h ω ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω, mul_one, le_add_iff_nonneg_left]; exact sq_nonneg δ
    · have hlt : |h ω| < δ := by simpa only [A, Set.mem_ofPred_eq, not_le] using hω
      simp only [Set.indicator_of_notMem hω, mul_zero, add_zero]
      exact (sq_abs (h ω)).symm.trans_le (sq_le_sq' (by linarith [abs_nonneg (h ω)]) hlt.le)
  have hint_bound :
      ∫ ω, h ω ^ 2 ∂P ≤ δ ^ 2 + ∫ ω, h ω ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    have hint_const : Integrable (fun _ : Ω ↦ δ ^ 2) P := integrable_const (δ ^ 2)
    have hint_prod : Integrable (fun ω ↦ h ω ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
      hh2_mem2.integrable_mul h1A_mem2
    have h1 := integral_mono (hh2_mem2.integrable one_le_two) (hint_const.add hint_prod) hsplit
    change ∫ ω, h ω ^ 2 ∂P ≤ ∫ ω, δ ^ 2 + h ω ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P at h1
    rw [integral_add hint_const hint_prod, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at h1
    exact h1
  have hfourth : ∫ ω, (h ω ^ 2) ^ 2 ∂P ≤ 16 * C₀ := by
    have h4_eq : ∫ ω, (h ω ^ 2) ^ 2 ∂P = ∫ ω, (S m ω - S n ω) ^ 4 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hh_ae] with ω hω
      rw [← hω]; ring
    have hpow_le (a b : ℝ) : (a - b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
      nlinarith [sq_nonneg (a + b), sq_nonneg (a ^ 2 - b ^ 2)]
    have h4m := integrable_pow_four_of_memLp (hS4 m)
    have h4n := integrable_pow_four_of_memLp (hS4 n)
    have h4sub : Integrable (fun ω ↦ (S m ω - S n ω) ^ 4) P :=
      integrable_pow_four_of_memLp ((hS4 m).sub (hS4 n))
    rw [h4_eq]
    calc ∫ ω, (S m ω - S n ω) ^ 4 ∂P
        ≤ ∫ ω, (8 * S m ω ^ 4 + 8 * S n ω ^ 4) ∂P :=
          integral_mono h4sub ((h4m.const_mul 8).add (h4n.const_mul 8)) (fun ω ↦ hpow_le _ _)
      _ = 8 * ∫ ω, S m ω ^ 4 ∂P + 8 * ∫ ω, S n ω ^ 4 ∂P := by
          rw [integral_add (h4m.const_mul 8) (h4n.const_mul 8), integral_const_mul,
            integral_const_mul]
      _ ≤ 8 * C₀ + 8 * C₀ := by gcongr; exacts [hC₀ m, hC₀ n]
      _ = 16 * C₀ := by ring
  have hmeas_sq : ∫ ω, (A.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂P = P.real A := by
    have hsq_ind : (fun ω ↦ (A.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
        A.indicator (1 : Ω → ℝ) := by
      ext ω; by_cases hω : ω ∈ A <;> simp [hω]
    rw [hsq_ind, integral_indicator_one hA_meas]
  have hprod_lt : ∫ ω, h ω ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P < ε / 2 := by
    have hcs := integral_mul_sq_le_integral_sq hh2_mem2 h1A_mem2
    rw [hmeas_sq] at hcs
    have hsq_le := hcs.trans (mul_le_mul_of_nonneg_right hfourth MeasureTheory.measureReal_nonneg)
    have hlt_sq : 16 * C₀ * P.real A < (ε / 2) ^ 2 := by
      calc 16 * C₀ * P.real A
          ≤ 16 * C₀ * η := mul_le_mul_of_nonneg_left hPA.le (by positivity)
        _ < (16 * C₀ + 1) * η := by nlinarith [hη]
        _ = (ε / 2) ^ 2 / 4 := by simp only [η]; field_simp
        _ < (ε / 2) ^ 2 := by linarith [sq_pos_of_pos (half_pos hε)]
    have hnn : 0 ≤ ∫ ω, h ω ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
      integral_nonneg fun ω ↦
        mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    nlinarith [sq_nonneg (ε / 2 - ∫ ω, h ω ^ 2 * A.indicator (fun _ ↦ (1 : ℝ)) ω ∂P)]
  have heq_sub : ∫ ω, (S m ω - S n ω) ^ 2 ∂P = ∫ ω, h ω ^ 2 ∂P :=
    integral_congr_ae (hh_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  linarith [hint_bound, hprod_lt, hδ_sq, heq_sub]

/-- A uniformly `L⁴`-bounded sequence with `liminf Var[Sₙ] > 0` and `cov[Sₘ, Sₙ] → 0` (as
`m → ∞` for fixed `n`) cannot converge in probability. -/
theorem not_tendstoInMeasure_of_l2_covariance_gap
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℝ}
    (hS4 : ∀ n, MemLp (S n) 4 P)
    (hBdd : ∃ C : ℝ, ∀ n, ∫ ω, S n ω ^ 4 ∂P ≤ C)
    (hVar : ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b ≤ Var[S n; P])
    (hCov : ∀ n : ℕ, Tendsto (fun m : ℕ ↦ cov[S m, S n; P]) atTop (𝓝 0)) :
    ∀ Y : Ω → ℝ, ¬ TendstoInMeasure P S atTop Y := by
  intro Y hConv
  obtain ⟨b, hb, hVar_ev⟩ := hVar
  rw [eventually_atTop] at hVar_ev
  obtain ⟨N₀, hN₀⟩ := hVar_ev
  obtain ⟨N₁, hN₁⟩ := tendsto_integral_sq_sub_of_tendstoInMeasure hS4 hBdd hConv b hb
  let n : ℕ := max N₀ N₁
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (hCov n)) (b / 2) (half_pos hb)
  let m : ℕ := max M n
  have hS2 (k : ℕ) : MemLp (S k) 2 P := (hS4 k).mono_exponent (by norm_num)
  have hvar_sub_lt : Var[fun ω ↦ S m ω - S n ω; P] < b :=
    lt_of_le_of_lt (variance_le_expectation_sq ((hS2 m).aestronglyMeasurable.sub
      (hS2 n).aestronglyMeasurable)) (hN₁ m (le_trans (le_max_right N₀ N₁) (le_max_right M n)) n
        (le_max_right N₀ N₁))
  have hvar_sub_eq :
      Var[fun ω ↦ S m ω - S n ω; P] = Var[S m; P] - 2 * cov[S m, S n; P] + Var[S n; P] :=
    variance_fun_sub (hS2 m) (hS2 n)
  have hcov_bound : cov[S m, S n; P] ≤ b / 2 := by
    have := hM m (le_max_left M n)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  have hvm : b ≤ Var[S m; P] := hN₀ m (le_trans (le_max_left N₀ N₁) (le_max_right M n))
  have hvn : b ≤ Var[S n; P] := hN₀ n (le_max_left N₀ N₁)
  linarith

/-- A real Gaussian random variable with strictly positive variance is almost surely nonzero. -/
theorem ae_ne_zero_of_hasGaussianLaw_of_variance_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}
    (hY : HasGaussianLaw Y P) (hVar : 0 < Var[Y; P]) :
    ∀ᵐ ω ∂P, Y ω ≠ 0 := by
  have hv : Var[Y; P].toNNReal ≠ 0 := by
    simpa only [ne_eq, Real.toNNReal_eq_zero] using not_le_of_gt hVar
  have hnull : NullSingletonClass (gaussianReal P[Y] Var[Y; P].toNNReal) :=
    nullSingletonClass_gaussianReal hv
  have h0 : P {ω | Y ω = 0} = 0 := by
    change P (Y ⁻¹' {0}) = 0
    rw [← Measure.map_apply_of_aemeasurable hY.aemeasurable (measurableSet_singleton 0),
      hY.map_eq_gaussianReal, @measure_singleton _ _ _ hnull 0]
  simpa only [ae_iff, ne_eq, not_not] using h0

private lemma exists_intervalIntegral_deriv_sq_pos
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (hf_nc : ¬ (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f s = f t)) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, 0 < ∫ t in ε..1, deriv f t ^ 2 := by
  by_contra hnone
  push Not at hnone
  have hderiv_cont : ContinuousOn (deriv f) (Ioi 0) :=
    hf_c2.continuousOn_deriv_of_isOpen isOpen_Ioi one_le_two
  have hderiv_zero : ∀ t ∈ Ioo (0 : ℝ) 1, deriv f t = 0 := by
    intro t ht
    let ε : ℝ := t / 2
    have hε : ε ∈ Ioo (0 : ℝ) 1 := by
      dsimp only [ε]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hint_zero : ∫ u in ε..1, deriv f u ^ 2 = 0 :=
      le_antisymm (hnone ε hε) (intervalIntegral.integral_nonneg hε.2.le fun _ _ ↦ sq_nonneg _)
    have hg_cont : ContinuousOn (fun u ↦ deriv f u ^ 2) (Icc ε 1) :=
      (hderiv_cont.mono fun u (hu : u ∈ Icc ε 1) ↦ lt_of_lt_of_le hε.1 hu.1).pow 2
    have hae_oo : (fun u ↦ deriv f u ^ 2) =ᵐ[volume.restrict (Ioo ε 1)] 0 :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self
        ((intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hε.2.le
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (hg_cont.intervalIntegrable_of_Icc hε.2.le)).mp hint_zero)
    have heq_on : EqOn (fun u ↦ deriv f u ^ 2) 0 (Ioo ε 1) :=
      Measure.eqOn_of_ae_eq hae_oo (hg_cont.mono Ioo_subset_Icc_self) continuousOn_const
        (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)
    have ht_mem : t ∈ Ioo ε 1 := by
      dsimp only [ε]; exact ⟨by linarith [ht.1], ht.2⟩
    simpa only [Pi.zero_apply, sq_eq_zero_iff] using heq_on ht_mem
  have hdiff_oo : DifferentiableOn ℝ f (Ioo 0 1) :=
    (hf_c2.differentiableOn (by norm_num)).mono fun _ hx ↦ hx.1
  obtain ⟨c, hc⟩ :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_oo hderiv_zero
  have hconst_cc : ∀ t ∈ Icc (0 : ℝ) 1, f t = c := by
    intro t ht
    have ht_clos : t ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ht
    have hne : (𝓝[Ioo (0 : ℝ) 1] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_clos
    exact tendsto_nhds_unique
      ((hf_cont t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ (hc u hu).symm))
  exact hf_nc fun s hs t ht ↦ (hconst_cc s hs).trans (hconst_cc t ht).symm

private lemma riemann_cell_bound_of_contDiffOn
    {f : ℝ → ℝ} (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    {ε I δ : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hg_cont : ContinuousOn (fun t ↦ deriv f t ^ 2) (Icc ε 1))
    (hδ : ∀ x ∈ Icc ε 1, ∀ y ∈ Icc ε 1, dist x y < δ →
      dist (deriv f x ^ 2) (deriv f y ^ 2) < I / 4)
    {n k₀ k : ℕ} (hk₀_pos : 1 ≤ k₀) (hk_lo : k₀ ≤ k) (hk_hi : k ≤ 2 ^ n)
    (hstep_lt_δ : (2 : ℝ)⁻¹ ^ n < δ)
    (h_eps_le : ε ≤ ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) :
    ∫ t in (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)..((k : ℝ) / (2 : ℝ) ^ n), deriv f t ^ 2 ≤
      (2 : ℝ) ^ n *
          (f ((k : ℝ) / (2 : ℝ) ^ n) - f (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) ^ 2 +
        (I / 4) * (2 : ℝ)⁻¹ ^ n := by
  let g : ℝ → ℝ := fun t ↦ deriv f t ^ 2
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) / (2 : ℝ) ^ n
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hak_lt : a (k - 1) < a k := by
    simp only [a]; gcongr; exact Nat.sub_lt (hk₀_pos.trans hk_lo) zero_lt_one
  have h_le_one : a k ≤ 1 := by
    simp only [a]; rw [div_le_one h2n_pos]; exact_mod_cast hk_hi
  have h_icc_sub : Icc (a (k - 1)) (a k) ⊆ Ioi 0 :=
    fun t ht ↦ lt_of_lt_of_le hε.1 (h_eps_le.trans ht.1)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f hak_lt
    (hf_c2.continuousOn.mono h_icc_sub)
    ((hf_c2.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans h_icc_sub))
  have hwidth : a k - a (k - 1) = (2 : ℝ)⁻¹ ^ n := by
    simp only [a]
    rw [Nat.cast_sub (hk₀_pos.trans hk_lo), Nat.cast_one, sub_div, sub_sub_cancel, inv_pow, one_div]
  have h_sq_eq : (2 : ℝ) ^ n * (f (a k) - f (a (k - 1))) ^ 2 = g c * (2 : ℝ)⁻¹ ^ n := by
    have hdiff_eq : f (a k) - f (a (k - 1)) = deriv f c * (2 : ℝ)⁻¹ ^ n := by
      rw [hc_eq, hwidth, div_mul_cancel₀ _ (by positivity)]
    calc (2 : ℝ) ^ n * (f (a k) - f (a (k - 1))) ^ 2
        = (2 : ℝ) ^ n * (deriv f c * (2 : ℝ)⁻¹ ^ n) ^ 2 := by rw [hdiff_eq]
      _ = g c * (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) := by simp only [g]; ring
      _ = g c * (2 : ℝ)⁻¹ ^ n := by rw [hinv, mul_one]
  have hc_in : c ∈ Icc ε 1 := ⟨h_eps_le.trans hc_mem.1.le, hc_mem.2.le.trans h_le_one⟩
  have hmono :
      ∫ t in a (k - 1)..a k, g t ≤ ∫ _ in a (k - 1)..a k, (g c + I / 4) := by
    refine intervalIntegral.integral_mono_on hak_lt.le
      ((hg_cont.mono (Set.Icc_subset_Icc h_eps_le h_le_one)).intervalIntegrable_of_Icc hak_lt.le)
      intervalIntegrable_const fun t ht ↦ ?_
    have hdist : dist t c < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t - c ≤ a k - a (k - 1) := by linarith [ht.2, hc_mem.1]
      have h2 : -(a k - a (k - 1)) ≤ t - c := by linarith [ht.1, hc_mem.2]
      rw [hwidth] at h1 h2
      exact ⟨lt_of_lt_of_le (neg_lt_neg hstep_lt_δ) h2, lt_of_le_of_lt h1 hstep_lt_δ⟩
    have hg_lt := hδ t ⟨h_eps_le.trans ht.1, ht.2.trans h_le_one⟩ c hc_in hdist
    rw [Real.dist_eq] at hg_lt
    linarith [(le_abs_self (g t - g c)).trans_lt hg_lt]
  rw [intervalIntegral.integral_const, smul_eq_mul, hwidth] at hmono
  linarith [hmono, h_sq_eq]

private lemma riemann_lower_bound_of_contDiffOn
    {f : ℝ → ℝ} (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hI_pos : 0 < ∫ t in ε..1, deriv f t ^ 2) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∫ t in ε..1, deriv f t ^ 2) / 2 ≤ (2 : ℝ) ^ (n : ℝ) *
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
          (f ((k : ℝ) / (2 : ℝ) ^ n) - f (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ deriv f t ^ 2
  let I : ℝ := ∫ t in ε..1, g t
  have hI : 0 < I := hI_pos
  have hderiv_cont : ContinuousOn (deriv f) (Ioi 0) :=
    hf_c2.continuousOn_deriv_of_isOpen isOpen_Ioi one_le_two
  have hg_cont : ContinuousOn g (Icc ε 1) :=
    (hderiv_cont.mono fun t (ht : t ∈ Icc ε 1) ↦ lt_of_lt_of_le hε.1 ht.1).pow 2
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hg_cont
  let B₀ : ℝ := max B 0
  have hB₀_nonneg : 0 ≤ B₀ := le_max_right B 0
  have hB₀ (t : ℝ) (ht : t ∈ Icc ε 1) : g t ≤ B₀ := (hB ⟨t, ht, rfl⟩).trans (le_max_left B 0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg_cont) (I / 4) (by linarith)
  have hlim_pow : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_pow) δ hδ_pos
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_pow) (1 - ε) (sub_pos.mpr hε.2)
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hlim_pow) (I / (4 * (B₀ + 1))) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinv : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hstep_lt_δ : (2 : ℝ)⁻¹ ^ n < δ := by
    have := hN₁ n (le_trans (le_max_left _ _) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have hstep_lt_1mε : (2 : ℝ)⁻¹ ^ n < 1 - ε := by
    have := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  have hstep_lt_I : (2 : ℝ)⁻¹ ^ n < I / (4 * (B₀ + 1)) := by
    have := hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  let k₀ : ℕ := Nat.ceil (ε * (2 : ℝ) ^ n) + 1
  have hk₀_pos : 1 ≤ k₀ := by omega
  have hk₀_le : k₀ ≤ 2 ^ n := by
    have hceil_le : Nat.ceil (ε * (2 : ℝ) ^ n) ≤ 2 ^ n - 1 := by
      rw [Nat.ceil_le, Nat.cast_sub Nat.one_le_two_pow]
      push_cast; nlinarith [hstep_lt_1mε, hinv]
    have h2n1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / (2 : ℝ) ^ n
  have ha_k₀_ge : ε ≤ a (k₀ - 1) := by
    simp only [a, k₀, Nat.add_sub_cancel]; rw [le_div_iff₀ h2n_pos]; exact Nat.le_ceil _
  have ha_k₀_lt : a (k₀ - 1) < ε + (2 : ℝ)⁻¹ ^ n := by
    simp only [a, k₀, Nat.add_sub_cancel]
    have hc : (Nat.ceil (ε * (2 : ℝ) ^ n) : ℝ) < ε * (2 : ℝ) ^ n + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hε.1.le h2n_pos.le)
    rw [div_lt_iff₀ h2n_pos, add_mul, inv_pow, inv_mul_cancel₀ h2n_pos.ne']
    exact hc
  have ha_k₀_le_1 : a (k₀ - 1) ≤ 1 := by
    simp only [a]; rw [div_le_one h2n_pos]; exact_mod_cast (Nat.sub_le k₀ 1).trans hk₀_le
  have hint_split : I = (∫ t in ε..a (k₀ - 1), g t) + ∫ t in a (k₀ - 1)..1, g t := by
    rw [intervalIntegral.integral_add_adjacent_intervals]
    · exact (hg_cont.mono (Set.Icc_subset_Icc_right ha_k₀_le_1)).intervalIntegrable_of_Icc ha_k₀_ge
    · exact (hg_cont.mono (Set.Icc_subset_Icc_left ha_k₀_ge)).intervalIntegrable_of_Icc ha_k₀_le_1
  have hhead_le : ∫ t in ε..a (k₀ - 1), g t ≤ I / 4 := by
    have h1 : ∫ t in ε..a (k₀ - 1), g t ≤ ∫ _ in ε..a (k₀ - 1), B₀ :=
      intervalIntegral.integral_mono_on ha_k₀_ge
        ((hg_cont.mono (Set.Icc_subset_Icc_right ha_k₀_le_1)).intervalIntegrable_of_Icc ha_k₀_ge)
        intervalIntegrable_const fun t ht ↦ hB₀ t ⟨ht.1, ht.2.trans ha_k₀_le_1⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 : (a (k₀ - 1) - ε) * B₀ ≤ (2 : ℝ)⁻¹ ^ n * (B₀ + 1) := by
      nlinarith [ha_k₀_lt, hB₀_nonneg, h2n_pos]
    have h3 : (2 : ℝ)⁻¹ ^ n * (B₀ + 1) < I / 4 := by
      calc (2 : ℝ)⁻¹ ^ n * (B₀ + 1)
          < (I / (4 * (B₀ + 1))) * (B₀ + 1) :=
            mul_lt_mul_of_pos_right hstep_lt_I (by linarith [hB₀_nonneg])
        _ = I / 4 := by field_simp
    linarith
  have htail_eq :
      ∫ t in a (k₀ - 1)..1, g t =
        ∑ k ∈ Finset.Ico (k₀ - 1) (2 ^ n), ∫ t in a k..a (k + 1), g t := by
    have ha2n : a (2 ^ n) = 1 := by
      simp only [a, Nat.cast_pow, Nat.cast_ofNat, div_self h2n_pos.ne']
    rw [← ha2n, intervalIntegral.sum_integral_adjacent_intervals_Ico
      (Nat.sub_le_of_le_add (hk₀_le.trans (Nat.le_add_right _ 1)))]
    intro k hk
    refine (hg_cont.mono (Set.Icc_subset_Icc ?_ ?_)).intervalIntegrable_of_Icc ?_
    · refine ha_k₀_ge.trans ?_; simp only [a]; gcongr; exact hk.1
    · simp only [a]; rw [div_le_one h2n_pos]; exact_mod_cast hk.2
    · simp only [a]; gcongr; exact Nat.le_succ k
  have hcell_bound : ∀ k ∈ Finset.Icc k₀ (2 ^ n),
      ∫ t in a (k - 1)..a k, g t ≤
        (2 : ℝ) ^ n * (f (a k) - f (a (k - 1))) ^ 2 + (I / 4) * (2 : ℝ)⁻¹ ^ n := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h_eps_le : ε ≤ a (k - 1) := ha_k₀_ge.trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right hk.1 1)) h2n_pos.le)
    exact riemann_cell_bound_of_contDiffOn hf_c2 hε hg_cont hδ hk₀_pos hk.1 hk.2
      hstep_lt_δ h_eps_le
  have hsum_cells :
      ∑ k ∈ Finset.Ico (k₀ - 1) (2 ^ n), ∫ t in a k..a (k + 1), g t =
        ∑ k ∈ Finset.Icc k₀ (2 ^ n), ∫ t in a (k - 1)..a k, g t := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _; simp
  have herr_le : ((Finset.Icc k₀ (2 ^ n)).card : ℝ) * ((I / 4) * (2 : ℝ)⁻¹ ^ n) ≤ I / 4 := by
    have hcard : ((Finset.Icc k₀ (2 ^ n)).card : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Finset.card_le_card (Finset.Icc_subset_Icc_left hk₀_pos)).trans (by simp)
    calc ((Finset.Icc k₀ (2 ^ n)).card : ℝ) * ((I / 4) * (2 : ℝ)⁻¹ ^ n)
        ≤ (2 : ℝ) ^ n * ((I / 4) * (2 : ℝ)⁻¹ ^ n) := by gcongr
      _ = (I / 4) * ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) := by ring
      _ = I / 4 := by rw [hinv, mul_one]
  have htail_bound :
      ∫ t in a (k₀ - 1)..1, g t ≤
        ∑ k ∈ Finset.Icc k₀ (2 ^ n), (2 : ℝ) ^ n * (f (a k) - f (a (k - 1))) ^ 2 + I / 4 := by
    rw [htail_eq, hsum_cells]
    calc ∑ k ∈ Finset.Icc k₀ (2 ^ n), ∫ t in a (k - 1)..a k, g t
        ≤ ∑ k ∈ Finset.Icc k₀ (2 ^ n),
            ((2 : ℝ) ^ n * (f (a k) - f (a (k - 1))) ^ 2 + (I / 4) * (2 : ℝ)⁻¹ ^ n) :=
          Finset.sum_le_sum hcell_bound
      _ = ∑ k ∈ Finset.Icc k₀ (2 ^ n), (2 : ℝ) ^ n * (f (a k) - f (a (k - 1))) ^ 2 +
            ((Finset.Icc k₀ (2 ^ n)).card : ℝ) * ((I / 4) * (2 : ℝ)⁻¹ ^ n) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hsub_sum :
      ∑ k ∈ Finset.Icc k₀ (2 ^ n), (2 : ℝ) ^ n * (f (a k) - f (a (k - 1))) ^ 2 ≤
        (2 : ℝ) ^ (n : ℝ) *
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), (f (a k) - f (a (k - 1))) ^ 2 := by
    rw [← Finset.mul_sum]; simp only [Real.rpow_natCast]; gcongr
  rw [Real.rpow_natCast] at hsub_sum ⊢
  linarith

private lemma tendsto_atTop_weightedQuadraticVar_of_contDiffOn
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_c2 : ContDiffOn ℝ 2 f (Ioi 0))
    (hf_nc : ¬ (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f s = f t))
    {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦
      (2 : ℝ) ^ (α * (n : ℝ)) *
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
          (f ((k : ℝ) / (2 : ℝ) ^ n) - f (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) ^ 2)
      atTop atTop := by
  obtain ⟨ε, hε, hI_pos⟩ := exists_intervalIntegral_deriv_sq_pos hf_cont hf_c2 hf_nc
  let I : ℝ := ∫ t in ε..1, deriv f t ^ 2
  obtain ⟨N, h_lower⟩ := riemann_lower_bound_of_contDiffOn hf_c2 hε hI_pos
  have h_alpha : ∀ n ≥ N,
      (2 : ℝ) ^ ((α - 1) * (n : ℝ)) * (I / 2) ≤
        (2 : ℝ) ^ (α * (n : ℝ)) *
          ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
            (f ((k : ℝ) / (2 : ℝ) ^ n) - f (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) ^ 2 := by
    intro n hn
    have hpow : (2 : ℝ) ^ (α * (n : ℝ)) = (2 : ℝ) ^ ((α - 1) * (n : ℝ)) * (2 : ℝ) ^ (n : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    rw [hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h_lower n hn) (by positivity)
  have htend_base : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ ((α - 1) * (n : ℝ)) * (I / 2)) atTop atTop := by
    have hrewrite :
        (fun n : ℕ ↦ (2 : ℝ) ^ ((α - 1) * (n : ℝ)) * (I / 2)) =
          fun n : ℕ ↦ ((2 : ℝ) ^ (α - 1)) ^ n * (I / 2) := by
      ext n; rw [← Real.rpow_natCast ((2 : ℝ) ^ (α - 1)) n, ← Real.rpow_mul (by norm_num)]
    rw [hrewrite]
    exact (tendsto_pow_atTop_atTop_of_one_lt
      (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hα))).atTop_mul_const (half_pos hI_pos)
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨N, h_alpha⟩) htend_base

/-- For any process `X` with `P`-a.s. continuous paths on `ℝ≥0` that are `C²` on `(0, ∞)` and
not constant on `[0, 1]`, `weightedQuadraticVar X 1 α n → +∞` `P`-a.s. for every `α > 1`. -/
theorem tendsto_atTop_ae_of_contDiffOn_Ioi_two
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hCont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X t ω))
    (hC2 : ∀ᵐ ω ∂P, ContDiffOn ℝ 2 (fun t : ℝ ↦ X (Real.toNNReal t) ω) (Ioi 0))
    (hNonconst : ∀ᵐ ω ∂P, ¬ (∀ s ∈ Icc (0 : ℝ≥0) 1, ∀ t ∈ Icc (0 : ℝ≥0) 1, X s ω = X t ω))
    {α : ℝ} (hα : 1 < α) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar X 1 α n ω) atTop atTop := by
  filter_upwards [hCont, hC2, hNonconst] with ω hω_cont hω_c2 hω_nc
  let f : ℝ → ℝ := fun t ↦ X (Real.toNNReal t) ω
  have hf_cont : ContinuousOn f (Icc 0 1) := (hω_cont.comp continuous_real_toNNReal).continuousOn
  have hf_nc : ¬ (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f s = f t) := by
    intro hconst; apply hω_nc; intro s hs t ht
    have h1 := hconst (s : ℝ) ⟨NNReal.coe_nonneg s, hs.2⟩ (t : ℝ) ⟨NNReal.coe_nonneg t, ht.2⟩
    simpa only [f, Real.toNNReal_coe] using h1
  refine (tendsto_atTop_weightedQuadraticVar_of_contDiffOn hf_cont hω_c2 hf_nc hα).congr
    fun n ↦ ?_
  rw [weightedQuadraticVar_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoe₁ : Real.toNNReal ((k : ℝ) / (2 : ℝ) ^ n) = (k : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    rw [← NNReal.coe_natCast k, ← NNReal.coe_ofNat 2, ← NNReal.coe_pow, ← NNReal.coe_div,
      Real.toNNReal_coe]
  have hcoe₂ : Real.toNNReal (((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) =
      ((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
    rw [← NNReal.coe_natCast (k - 1), ← NNReal.coe_ofNat 2, ← NNReal.coe_pow, ← NNReal.coe_div,
      Real.toNNReal_coe]
  simp only [f, mul_one, hcoe₁, hcoe₂]

end AsymptoticHelpers

section GaussianCovarianceHelpers

/-- Scaling and time-rescaling preserves `IsGaussianProcess`. -/
theorem isGaussianProcess_scale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsGaussianProcess X P) (c : ℝ) (T : ℝ≥0) :
    IsGaussianProcess (fun t ω ↦ c * X (T * t) ω) P := by
  have hP := hX.isProbabilityMeasure
  refine ⟨fun I ↦ ?_⟩
  classical
  let J : Finset ℝ≥0 := I.image (T * ·)
  let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
    { toFun x t := c * x ⟨T * t.1, Finset.mem_image_of_mem _ t.2⟩
      map_add' x y := by ext t; simp only [Pi.add_apply]; ring
      map_smul' a x := by ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hcomp :
      (fun ω ↦ I.restrict (fun t ↦ c * X (T * t) ω)) =
        L ∘ (fun ω ↦ J.restrict (fun s ↦ X s ω)) := by
    ext ω t; rfl
  rw [hcomp]
  exact (hX.hasGaussianLaw J).map L

/-- Increment second moment `∫ ω, (X t ω - X s ω) ^ 2 ∂P` for a centered Gaussian process with
covariance kernel `K`. -/
theorem integral_sub_sq_of_cov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {K : ℝ≥0 → ℝ≥0 → ℝ}
    (hX_gp : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hX_cov : ∀ s t, cov[X s, X t; P] = K s t) (s t : ℝ≥0) :
    ∫ ω, (X t ω - X s ω) ^ 2 ∂P = K t t + K s s - 2 * K s t := by
  have := hX_gp.isProbabilityMeasure
  have ht := hX_gp.hasGaussianLaw_eval t
  have hs := hX_gp.hasGaussianLaw_eval s
  have hsub := hX_gp.hasGaussianLaw_sub (s := t) (t := s)
  have hmean : ∫ ω, (X t - X s) ω ∂P = 0 := by
    change ∫ ω, (X t ω - X s ω) ∂P = 0
    rw [integral_sub ht.integrable hs.integrable, hX_mean t, hX_mean s, sub_zero]
  have hvar : Var[X t - X s; P] = K t t + K s s - 2 * K s t := by
    rw [variance_sub ht.memLp_two hs.memLp_two, ← covariance_self ht.aemeasurable,
      ← covariance_self hs.aemeasurable, hX_cov t t, hX_cov s s, covariance_comm, hX_cov s t]
    ring
  have hv := variance_eq_sub hsub.memLp_two
  rw [hvar, hmean, zero_pow two_ne_zero, sub_zero] at hv
  simpa [Pi.pow_apply, Pi.sub_apply] using hv.symm

/-- A centered Gaussian random variable with zero covariance at `(0, 0)` vanishes `P`-a.s. -/
theorem eval_zero_ae_eq_zero_of_cov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {K : ℝ≥0 → ℝ≥0 → ℝ}
    (hX_gp : IsGaussianProcess X P) (hX_mean : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hX_cov : ∀ s t, cov[X s, X t; P] = K s t) (hK0 : K 0 0 = 0) :
    ∀ᵐ ω ∂P, X 0 ω = 0 := by
  have := hX_gp.isProbabilityMeasure
  have h0 := hX_gp.hasGaussianLaw_eval 0
  have hvar : Var[X 0; P] = 0 := by
    rw [← covariance_self h0.aemeasurable, hX_cov 0 0, hK0]
  have hlaw : HasLaw (X 0) (gaussianReal 0 0) P := ⟨h0.aemeasurable, by
    rw [h0.map_eq_gaussianReal, hX_mean 0, hvar, Real.toNNReal_zero]⟩
  rw [gaussianReal_zero_var] at hlaw
  exact hlaw.ae_eq_of_dirac

end GaussianCovarianceHelpers

end

end

end Papers.arxiv_2105_02385
