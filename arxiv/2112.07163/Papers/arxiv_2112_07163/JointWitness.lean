module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Minimization of Stochastic
   First-order Oracle Complexity of Adaptive Methods for Nonconvex Optimization",
   arXiv:2112.07163 (v2), https://arxiv.org/abs/2112.07163. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2112_07163.Defs
public import Papers.arxiv_2112_07163.Preconditioners
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Process.Filtration
import TauCeti.Analysis.Calculus.Gradient

/-!
# Non-Degenerate Stochastic Quadratic Witness and Joint Hypothesis Verification

Construction of a concrete, non-degenerate 1-dimensional Rademacher stochastic quadratic instance
`witnessOptimizer` of Algorithm 1 (`σ² = 1 > 0`, `θ₀ ≠ θ⋆ = 0`, `X = 27 / 128 > 0`), together
with a joint proof that all standing assumptions `(S1)`--`(S3)`, `(A1)`--`(A2)`, `(L1)`--`(L2)`,
and `(U1)`--`(U3)` hold simultaneously, and trajectory moment bounds used in sharpness and
counterexample constructions.

## Main declarations

* `rademacherBoolMeasure`, `witnessMeasure`, `witnessFiltration`: infinite product Rademacher
  probability space `(ℕ → Bool, witnessMeasure)` and natural filtration.
* `rademacherStep`, `witnessNoise`, `witnessVec`, `witnessThetaVal`: Rademacher perturbations and
  closed-form iterate process `θ_{k+1} = (3/4) θ_k - (1/4) ξ_k`.
* `witnessOptimizer`: non-degenerate 1D stochastic quadratic optimizer (`d = 1`, `b = 1`, `α = 1/4`,
  `β = γ = 0`, `H_k = I_1`).
* `witnessOptimizer_theta_zero_ne_zero`, `nondegenerateOptimizer_joint_satisfies`: joint
  satisfaction of `(S1)`--`(S3)`, `(A1)`--`(A2)`, `(L1)`--`(L2)`, and `(U1)`--`(U3)`.
* `witnessThetaVal_one_mem`, `integral_witnessThetaVal_sq_one`,
  `one_div_seven_le_integral_witnessThetaVal_sq`: exact first-step and lower second-moment bounds.

## Source correspondence

* Sections 2.2 & 3 (`iiduka2021.tex`, lines 210--465): `witnessOptimizer`,
  `nondegenerateOptimizer_joint_satisfies`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_07163

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section ProbabilitySetup

/-- Uniform Rademacher probability measure `(1 / 2) • dirac true + (1 / 2) • dirac false`
on `Bool`. -/
noncomputable def rademacherBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma rademacherBoolMeasure_isProb : IsProbabilityMeasure rademacherBoolMeasure := by
  refine ⟨?_⟩
  simp only [rademacherBoolMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma integral_rademacherBool (f : Bool → ℝ) :
    ∫ b, f b ∂rademacherBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have : IsProbabilityMeasure rademacherBoolMeasure := rademacherBoolMeasure_isProb
  have h1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have h2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  simp only [rademacherBoolMeasure]
  rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

/-- Infinite product Rademacher probability measure on `ℕ → Bool`. -/
noncomputable def witnessMeasure : Measure (ℕ → Bool) :=
  let : IsProbabilityMeasure rademacherBoolMeasure := rademacherBoolMeasure_isProb
  Measure.infinitePi (fun _ : ℕ ↦ rademacherBoolMeasure)

private instance instIsProbabilityMeasureWitnessMeasure : IsProbabilityMeasure witnessMeasure := by
  let : IsProbabilityMeasure rademacherBoolMeasure := rademacherBoolMeasure_isProb
  dsimp [witnessMeasure]
  infer_instance

/-- `witnessMeasure` is a probability measure on `ℕ → Bool`. -/
theorem isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure :=
  instIsProbabilityMeasureWitnessMeasure

/-- Rademacher sign `±1` associated with `b : Bool`. -/
def rademacherStep (b : Bool) : ℝ := if b then 1 else -1

/-- Unfolding lemma for `rademacherStep`. -/
theorem rademacherStep_def (b : Bool) : rademacherStep b = if b then 1 else -1 := by
  unfold rademacherStep; rfl

/-- Independent Rademacher noise sequence `ξ_k(ω) = ±1` on `ℕ → Bool`. -/
def witnessNoise (k : ℕ) (ω : ℕ → Bool) : ℝ := rademacherStep (ω k)

/-- Unfolding lemma for `witnessNoise`. -/
theorem witnessNoise_def (k : ℕ) (ω : ℕ → Bool) : witnessNoise k ω = rademacherStep (ω k) := by
  unfold witnessNoise; rfl

theorem witnessNoise_measurable (k : ℕ) : Measurable (witnessNoise k) :=
  (Measurable.of_discrete).comp (measurable_pi_apply k)

theorem witnessNoise_stronglyMeasurable (k : ℕ) : StronglyMeasurable (witnessNoise k) :=
  (witnessNoise_measurable k).stronglyMeasurable

theorem witnessNoise_abs_le_one (k : ℕ) (ω : ℕ → Bool) : |witnessNoise k ω| ≤ 1 := by
  unfold witnessNoise rademacherStep
  split_ifs <;> norm_num

private lemma witnessNoise_iIndep : iIndepFun witnessNoise witnessMeasure := by
  let : IsProbabilityMeasure rademacherBoolMeasure := rademacherBoolMeasure_isProb
  exact iIndepFun_infinitePi (fun _ ↦ Measurable.of_discrete)

theorem integral_witnessNoise (k : ℕ) : ∫ ω, witnessNoise k ω ∂witnessMeasure = 0 := by
  let : IsProbabilityMeasure rademacherBoolMeasure := rademacherBoolMeasure_isProb
  have hmap : witnessMeasure.map (fun ω : ℕ → Bool ↦ ω k) = rademacherBoolMeasure :=
    Measure.infinitePi_map_eval _ k
  have hint :
      ∫ ω, witnessNoise k ω ∂witnessMeasure =
        ∫ b, rademacherStep b ∂(witnessMeasure.map (fun ω : ℕ → Bool ↦ ω k)) := by
    rw [integral_map (measurable_pi_apply k).aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable)]
    rfl
  rw [hint, hmap, integral_rademacherBool]
  simp only [rademacherStep, ↓reduceIte, Bool.false_eq_true]
  norm_num

theorem integral_witnessNoise_sq (k : ℕ) :
    ∫ ω, (witnessNoise k ω) ^ 2 ∂witnessMeasure = 1 := by
  let : IsProbabilityMeasure rademacherBoolMeasure := rademacherBoolMeasure_isProb
  have hmap : witnessMeasure.map (fun ω : ℕ → Bool ↦ ω k) = rademacherBoolMeasure :=
    Measure.infinitePi_map_eval _ k
  have hint :
      ∫ ω, (witnessNoise k ω) ^ 2 ∂witnessMeasure =
        ∫ b, (rademacherStep b) ^ 2 ∂(witnessMeasure.map (fun ω : ℕ → Bool ↦ ω k)) := by
    rw [integral_map (measurable_pi_apply k).aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable)]
    rfl
  rw [hint, hmap, integral_rademacherBool]
  simp only [rademacherStep, ↓reduceIte, Bool.false_eq_true]
  norm_num

/-- Natural filtration `ℱ_k` generated by `(ξ_0, ..., ξ_{k-1})`, with `ℱ_0 = ⊥`. -/
@[instance_reducible]
noncomputable def witnessFiltration : ℕ → MeasurableSpace (ℕ → Bool)
  | 0 => ⊥
  | k + 1 => Filtration.natural witnessNoise witnessNoise_stronglyMeasurable k

theorem witnessFiltration_le (k : ℕ) :
    witnessFiltration k ≤ (inferInstance : MeasurableSpace (ℕ → Bool)) := by
  cases k with
  | zero => exact bot_le
  | succ k => exact Filtration.le _ k

theorem witnessFiltration_mono {j k : ℕ} (hjk : j ≤ k) :
    witnessFiltration j ≤ witnessFiltration k := by
  cases j with
  | zero => exact bot_le
  | succ j =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
    have hk : j + 1 + m = (j + m) + 1 := by omega
    rw [hk]
    exact (Filtration.natural witnessNoise witnessNoise_stronglyMeasurable).mono
      (Nat.le_add_right j m)

theorem witnessNoise_indep_filtration (k : ℕ) :
    Indep (MeasurableSpace.comap (witnessNoise k) inferInstance)
      (witnessFiltration k) witnessMeasure := by
  cases k with
  | zero =>
    rw [Indep_iff]
    intro s t _ ht
    change MeasurableSet[⊥] t at ht
    rw [MeasurableSpace.measurableSet_bot_iff] at ht
    rcases ht with rfl | rfl
    · simp
    · simp
  | succ k =>
    exact witnessNoise_iIndep.indep_comap_natural_of_lt
      witnessNoise_stronglyMeasurable (Nat.lt_succ_self k)

/-- Scalar-to-1D-Euclidean embedding `x ↦ (x)` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def witnessVec (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ x)

@[simp]
theorem witnessVec_apply (x : ℝ) (i : Fin 1) : witnessVec x i = x := by
  unfold witnessVec; rfl

theorem continuous_witnessVec : Continuous witnessVec := by
  unfold witnessVec
  exact Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ))
    (continuous_pi fun _ ↦ continuous_id)

@[simp]
theorem witnessVec_zero : witnessVec 0 = 0 := by ext i; simp

theorem witnessVec_add (x y : ℝ) : witnessVec (x + y) = witnessVec x + witnessVec y := by
  ext i; simp

theorem witnessVec_norm_sq (x : ℝ) : ‖witnessVec x‖ ^ 2 = x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

theorem witnessVec_inner (x y : ℝ) : inner ℝ (witnessVec x) (witnessVec y) = x * y := by
  simp [PiLp.inner_apply, witnessVec, mul_comm]

end ProbabilitySetup

section StochasticQuadraticWitness

/-- Scalar iterate process `θ_{k,0}` solving `θ_0 = 1` and `θ_{k+1} = (3/4) θ_k - (1/4) ξ_k`. -/
noncomputable def witnessThetaVal : ℕ → (ℕ → Bool) → ℝ
  | 0, _ => 1
  | k + 1, ω => (3 / 4 : ℝ) * witnessThetaVal k ω - (1 / 4 : ℝ) * witnessNoise k ω

@[simp]
theorem witnessThetaVal_zero (ω : ℕ → Bool) : witnessThetaVal 0 ω = 1 := by
  unfold witnessThetaVal; rfl

@[simp]
theorem witnessThetaVal_succ (k : ℕ) (ω : ℕ → Bool) :
    witnessThetaVal (k + 1) ω =
      (3 / 4 : ℝ) * witnessThetaVal k ω - (1 / 4 : ℝ) * witnessNoise k ω := by
  simp only [witnessThetaVal]

/-- At step `k = 1`, `witnessThetaVal 1 ω` takes only values `1/2` or `1`. -/
theorem witnessThetaVal_one_mem (ω : ℕ → Bool) :
    witnessThetaVal 1 ω = 1 / 2 ∨ witnessThetaVal 1 ω = 1 := by
  rw [witnessThetaVal_succ, witnessThetaVal_zero, witnessNoise_def, rademacherStep_def]
  split_ifs
  · left; norm_num
  · right; norm_num

private lemma witnessThetaVal_abs_le_one (k : ℕ) (ω : ℕ → Bool) :
    |witnessThetaVal k ω| ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnoise : |witnessNoise k ω| ≤ 1 := witnessNoise_abs_le_one k ω
    calc
      |witnessThetaVal (k + 1) ω|
          = |(3 / 4 : ℝ) * witnessThetaVal k ω - (1 / 4 : ℝ) * witnessNoise k ω| := by
              rw [witnessThetaVal_succ]
      _ ≤ |(3 / 4 : ℝ) * witnessThetaVal k ω| + |(1 / 4 : ℝ) * witnessNoise k ω| :=
          abs_sub _ _
      _ = (3 / 4 : ℝ) * |witnessThetaVal k ω| + (1 / 4 : ℝ) * |witnessNoise k ω| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      _ ≤ (3 / 4 : ℝ) * 1 + (1 / 4 : ℝ) * 1 := by linarith
      _ = 1 := by norm_num

private lemma witnessThetaVal_stronglyMeasurable (k : ℕ) :
    StronglyMeasurable[witnessFiltration k] (witnessThetaVal k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    have hprev : StronglyMeasurable[witnessFiltration (k + 1)] (witnessThetaVal k) :=
      ih.mono (witnessFiltration_mono (Nat.le_succ k))
    have hcurr : StronglyMeasurable[witnessFiltration (k + 1)] (witnessNoise k) := by
      have hle :
          MeasurableSpace.comap (witnessNoise k) inferInstance ≤ witnessFiltration (k + 1) :=
        le_iSup₂_of_le k (le_rfl : k ≤ k) le_rfl
      exact (comap_measurable (witnessNoise k)).stronglyMeasurable.mono hle
    exact (hprev.const_mul (3 / 4 : ℝ)).sub (hcurr.const_mul (1 / 4 : ℝ))

theorem witnessThetaVal_integrable (k : ℕ) :
    Integrable (witnessThetaVal k) witnessMeasure := by
  refine Integrable.of_bound
    ((witnessThetaVal_stronglyMeasurable k).mono (witnessFiltration_le k)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact witnessThetaVal_abs_le_one k ω

theorem witnessThetaVal_sq_integrable (k : ℕ) :
    Integrable (fun ω ↦ (witnessThetaVal k ω) ^ 2) witnessMeasure := by
  have hsm : StronglyMeasurable (fun ω ↦ (witnessThetaVal k ω) ^ 2) :=
    ((witnessThetaVal_stronglyMeasurable k).mono (witnessFiltration_le k)).pow 2
  refine Integrable.of_bound hsm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have habs := witnessThetaVal_abs_le_one k ω
  nlinarith [abs_nonneg (witnessThetaVal k ω), sq_abs (witnessThetaVal k ω)]

theorem witnessNoise_integrable (k : ℕ) :
    Integrable (witnessNoise k) witnessMeasure := by
  refine Integrable.of_bound (witnessNoise_stronglyMeasurable k).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; exact witnessNoise_abs_le_one k ω

theorem witnessNoise_sq_integrable (k : ℕ) :
    Integrable (fun ω ↦ (witnessNoise k ω) ^ 2) witnessMeasure := by
  have hsm : StronglyMeasurable (fun ω ↦ (witnessNoise k ω) ^ 2) :=
    (witnessNoise_stronglyMeasurable k).pow 2
  refine Integrable.of_bound hsm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hn := witnessNoise_abs_le_one k ω
  nlinarith [abs_nonneg (witnessNoise k ω), sq_abs (witnessNoise k ω)]

private lemma witnessThetaVal_mul_noise_integrable (k : ℕ) :
    Integrable (fun ω ↦ witnessThetaVal k ω * witnessNoise k ω) witnessMeasure := by
  have hsm : StronglyMeasurable (fun ω ↦ witnessThetaVal k ω * witnessNoise k ω) :=
    ((witnessThetaVal_stronglyMeasurable k).mono (witnessFiltration_le k)).mul
      (witnessNoise_stronglyMeasurable k)
  refine Integrable.of_bound hsm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have ht := witnessThetaVal_abs_le_one k ω
  have hn := witnessNoise_abs_le_one k ω
  nlinarith [abs_nonneg (witnessThetaVal k ω), abs_nonneg (witnessNoise k ω)]

private lemma integral_witnessThetaVal_mul_noise (k : ℕ) :
    ∫ ω, witnessThetaVal k ω * witnessNoise k ω ∂witnessMeasure = 0 := by
  have hind : IndepFun (witnessThetaVal k) (witnessNoise k) witnessMeasure := by
    rw [IndepFun_iff_Indep, Indep_iff]
    intro s t hs ht
    have hs' : MeasurableSet[witnessFiltration k] s :=
      (witnessThetaVal_stronglyMeasurable k).measurable.comap_le s hs
    exact (Indep_iff _ _ _).mp (witnessNoise_indep_filtration k).symm s t hs' ht
  have hm1 : AEStronglyMeasurable (witnessThetaVal k) witnessMeasure :=
    ((witnessThetaVal_stronglyMeasurable k).mono (witnessFiltration_le k)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (witnessNoise k) witnessMeasure :=
    (witnessNoise_stronglyMeasurable k).aestronglyMeasurable
  change ∫ ω, (witnessThetaVal k * witnessNoise k) ω ∂witnessMeasure = 0
  rw [hind.integral_mul_eq_mul_integral hm1 hm2, integral_witnessNoise k, mul_zero]

/-- One-step second-moment recursion `𝔼[θ_{k+1}²] = (9/16) 𝔼[θ_k²] + 1/16` for
`witnessThetaVal`. -/
theorem integral_witnessThetaVal_sq_succ (k : ℕ) :
    ∫ ω, (witnessThetaVal (k + 1) ω) ^ 2 ∂witnessMeasure =
      (9 / 16 : ℝ) * (∫ ω, (witnessThetaVal k ω) ^ 2 ∂witnessMeasure) + 1 / 16 := by
  have h1 : Integrable (fun ω ↦ (9 / 16 : ℝ) * (witnessThetaVal k ω) ^ 2) witnessMeasure :=
    (witnessThetaVal_sq_integrable k).const_mul (9 / 16)
  have h2 : Integrable (fun ω ↦ (3 / 8 : ℝ) * (witnessThetaVal k ω * witnessNoise k ω))
      witnessMeasure :=
    (witnessThetaVal_mul_noise_integrable k).const_mul (3 / 8)
  have h12 :
      Integrable (fun ω ↦ (9 / 16 : ℝ) * (witnessThetaVal k ω) ^ 2 -
        (3 / 8 : ℝ) * (witnessThetaVal k ω * witnessNoise k ω)) witnessMeasure :=
    h1.sub h2
  have h3 : Integrable (fun ω ↦ (1 / 16 : ℝ) * (witnessNoise k ω) ^ 2) witnessMeasure :=
    (witnessNoise_sq_integrable k).const_mul (1 / 16)
  have hrew :
      (fun ω ↦ (witnessThetaVal (k + 1) ω) ^ 2) =
        fun ω ↦
          ((9 / 16 : ℝ) * (witnessThetaVal k ω) ^ 2 -
            (3 / 8 : ℝ) * (witnessThetaVal k ω * witnessNoise k ω)) +
            (1 / 16 : ℝ) * (witnessNoise k ω) ^ 2 := by
    funext ω; simp only [witnessThetaVal_succ]; ring
  rw [hrew, integral_add h12 h3, integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_witnessThetaVal_mul_noise k, integral_witnessNoise_sq k]
  ring

/-- Exact first-step second moment `𝔼[θ_1²] = 5 / 8` for `witnessThetaVal`. -/
theorem integral_witnessThetaVal_sq_one :
    ∫ ω, (witnessThetaVal 1 ω) ^ 2 ∂witnessMeasure = 5 / 8 := by
  have h0 : ∫ ω, (witnessThetaVal 0 ω) ^ 2 ∂witnessMeasure = 1 := by simp
  rw [integral_witnessThetaVal_sq_succ 0, h0]
  norm_num

/-- Uniform second-moment lower bound `1 / 7 ≤ 𝔼[θ_k²]` for all `k ≥ 1`. -/
theorem one_div_seven_le_integral_witnessThetaVal_sq {k : ℕ} (hk : 1 ≤ k) :
    (1 / 7 : ℝ) ≤ ∫ ω, (witnessThetaVal k ω) ^ 2 ∂witnessMeasure := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    change (1 / 7 : ℝ) ≤ ∫ ω, (witnessThetaVal 1 ω) ^ 2 ∂witnessMeasure
    rw [integral_witnessThetaVal_sq_one]
    norm_num
  | succ m ih =>
    have hsucc : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hsucc, integral_witnessThetaVal_sq_succ]
    have hm := ih (by omega)
    linarith

private lemma integral_witnessThetaVal_sq_le_one (k : ℕ) :
    ∫ ω, (witnessThetaVal k ω) ^ 2 ∂witnessMeasure ≤ 1 := by
  have hle : (fun ω ↦ (witnessThetaVal k ω) ^ 2) ≤ fun _ ↦ (1 : ℝ) := fun ω ↦ by
    have habs := witnessThetaVal_abs_le_one k ω
    nlinarith [abs_nonneg (witnessThetaVal k ω), sq_abs (witnessThetaVal k ω)]
  calc
    ∫ ω, (witnessThetaVal k ω) ^ 2 ∂witnessMeasure ≤ ∫ _ : ℕ → Bool, (1 : ℝ) ∂witnessMeasure :=
      integral_mono (witnessThetaVal_sq_integrable k) (integrable_const 1) hle
    _ = 1 := by simp

private lemma integral_witnessThetaVal_sq_le_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (witnessThetaVal k ω) ^ 2 ∂witnessMeasure ≤ 5 / 8 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero =>
    change ∫ ω, (witnessThetaVal 1 ω) ^ 2 ∂witnessMeasure ≤ 5 / 8
    rw [integral_witnessThetaVal_sq_one]
  | succ m ih =>
    have hsucc : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hsucc, integral_witnessThetaVal_sq_succ]
    have hm := ih (by omega)
    linarith

/-- Explicit 1-dimensional stochastic quadratic instance of Algorithm 1 with `d = 1`, `b = 1`,
`S = ℝ`, `L(θ) = (1/2) ‖θ‖²`, `G_ξ(θ) = θ + ξ` (`ξ ∈ {±1}`), `β = γ = 0`, `H_k = I_1`,
`α = 1/4`, and `θ_0 = 1`. -/
noncomputable def witnessOptimizer : DeepLearningOptimizer 1 1 (ℕ → Bool) Bool where
  α := 1 / 4
  β := 0
  γ := 0
  hα := by norm_num
  hβ₀ := le_rfl
  hβ₁ := zero_lt_one
  hγ₀ := le_rfl
  hγ₁ := zero_lt_one
  hb := Nat.zero_lt_one
  S := Set.univ
  L := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  gradL := fun θ ↦ θ
  oracle := fun b θ ↦ θ + witnessVec (rademacherStep b)
  ξ := fun k _ ω ↦ ω k
  θ := fun k ω ↦ witnessVec (witnessThetaVal k ω)
  m := fun k ω ↦ witnessVec (witnessThetaVal k ω + witnessNoise k ω)
  mHat := fun k ω ↦ witnessVec (witnessThetaVal k ω + witnessNoise k ω)
  hDiag := identityPrecondDiag
  dir := fun k ω ↦ witnessVec (-(witnessThetaVal k ω + witnessNoise k ω))
  theta_mem := fun _ _ ↦ Set.mem_univ _
  hDiag_pos := identityPrecondDiag_pos
  m_zero := fun ω ↦ by
    ext i
    simp only [batchGrad_def, witnessVec_apply, witnessThetaVal_zero, sub_zero, one_smul,
      Nat.cast_one, div_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      PiLp.add_apply, witnessNoise]
  m_succ := fun k ω ↦ by
    ext i
    simp only [batchGrad_def, witnessVec_apply, witnessThetaVal_succ, zero_smul, zero_add,
      sub_zero, one_smul, Nat.cast_one, div_one, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, PiLp.add_apply, witnessNoise]
  mHat_eq := fun k ω ↦ by
    ext i
    simp only [witnessVec_apply, zero_pow (Nat.succ_ne_zero _), sub_zero, inv_one, one_smul]
  dir_eq := fun k ω ↦ by
    ext i
    rw [Matrix.mulVec_diagonal]
    change identityPrecondDiag k ω i *
        witnessVec (-(witnessThetaVal k ω + witnessNoise k ω)) i =
      -witnessVec (witnessThetaVal k ω + witnessNoise k ω) i
    simp only [identityPrecondDiag_apply, one_mul, witnessVec_apply]
  theta_succ := fun k ω ↦ by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, witnessVec_apply, witnessThetaVal_succ,
      smul_eq_mul]
    ring

@[simp]
theorem witnessOptimizer_alpha : witnessOptimizer.α = 1 / 4 := by
  unfold witnessOptimizer; rfl

@[simp]
theorem witnessOptimizer_beta : witnessOptimizer.β = 0 := by
  unfold witnessOptimizer; rfl

@[simp]
theorem witnessOptimizer_gamma : witnessOptimizer.γ = 0 := by
  unfold witnessOptimizer; rfl

@[simp]
theorem witnessOptimizer_theta_apply (k : ℕ) (ω : ℕ → Bool) (i : Fin 1) :
    witnessOptimizer.θ k ω i = witnessThetaVal k ω := by
  unfold witnessOptimizer; simp

@[simp]
theorem witnessOptimizer_gradL (θ : EuclideanSpace ℝ (Fin 1)) :
    witnessOptimizer.gradL θ = θ := by
  unfold witnessOptimizer; rfl

@[simp]
theorem witnessOptimizer_S : witnessOptimizer.S = Set.univ := by
  unfold witnessOptimizer; rfl

/-- The initial iterate `θ_0 = 1` of `witnessOptimizer` is strictly nonzero (`θ_0 ≠ θ⋆ = 0`). -/
theorem witnessOptimizer_theta_zero_ne_zero : witnessOptimizer.θ 0 ≠ 0 := by
  intro h
  have h0 : witnessOptimizer.θ 0 (fun _ ↦ true) 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (congrFun h (fun _ ↦ true))
  simp [witnessOptimizer] at h0

/-- Joint non-vacuity theorem: `witnessOptimizer` simultaneously satisfies all standing conditions
`(S1)`, `(S2)`, `(A1)`, `(A2)`, `(L1)`, `(L2)`, `(U1)`, `(U2)`, and `(U3)` on the non-degenerate
stochastic problem (`σ² = 1 > 0`, `θ₀ ≠ θ⋆ = 0`, `X = 27 / 128 > 0`). -/
theorem nondegenerateOptimizer_joint_satisfies :
    witnessOptimizer.SatisfiesS1 ∧
      witnessOptimizer.SatisfiesS2 witnessMeasure witnessFiltration 1 ∧
      witnessOptimizer.SatisfiesA1 ∧
      witnessOptimizer.SatisfiesA2 witnessMeasure (fun _ ↦ 1) ∧
      witnessOptimizer.SatisfiesL1 witnessMeasure 1 ∧
      witnessOptimizer.SatisfiesL2 (fun θ ↦ 2 * (1 + |θ 0|) ^ 2 + 1) ∧
      witnessOptimizer.SatisfiesU1 witnessMeasure 1 1 ∧
      witnessOptimizer.SatisfiesU2 witnessMeasure 1 1 1 0 ∧
      witnessOptimizer.SatisfiesU3 witnessMeasure 0 (27 / 128) ∧
      (0 : ℝ) < 1 ∧ witnessOptimizer.θ 0 ≠ 0 ∧ (0 : ℝ) < (27 / 128 : ℝ) := by
  have hS1 : witnessOptimizer.SatisfiesS1 := by
    rw [witnessOptimizer.satisfiesS1_iff]
    refine ⟨(contDiff_norm_sq (𝕜 := ℝ)).const_smul (1 / 2 : ℝ), fun θ ↦ ?_⟩
    have hg := TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (0 : ℝ) θ
    have hfun :
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) =
          witnessOptimizer.L := by
      funext y; simp [witnessOptimizer]
    rw [hfun, one_smul] at hg; exact hg
  have hS2 : witnessOptimizer.SatisfiesS2 witnessMeasure witnessFiltration 1 := by
    refine
      { hσ := zero_le_one
        hℱ_le := witnessFiltration_le
        θ_measurable := fun k ↦ ?_
        prevMomentum_measurable := fun k ↦ ?_
        θ_norm_sq_integrable := fun k ↦ ?_
        prevMomentum_norm_sq_integrable := fun k ↦ ?_
        gradL_norm_sq_integrable := fun k ↦ ?_
        oracle_aestronglyMeasurable := fun k _ ↦ ?_
        oracle_norm_sq_integrable := fun k _ ↦ ?_
        weighted_curr_integrable := fun k θ ↦ ?_
        weighted_next_integrable := fun k θ ↦ ?_
        weighted_dir_integrable := fun k ↦ ?_
        oracle_condExp_eq := fun k i j ↦ ?_
        oracle_var_le := fun k i ↦ ?_
        oracle_batch_orth := fun _ i j hij ↦ False.elim (hij (Subsingleton.elim i j)) }
    · have hcomp : witnessOptimizer.θ k = witnessVec ∘ witnessThetaVal k := rfl
      rw [hcomp]
      exact continuous_witnessVec.comp_stronglyMeasurable (witnessThetaVal_stronglyMeasurable k)
    · cases k with
      | zero =>
        have hzero : witnessOptimizer.prevMomentum 0 = 0 :=
          funext fun ω ↦ DeepLearningOptimizer.prevMomentum_zero witnessOptimizer ω
        rw [hzero]; exact stronglyMeasurable_const
      | succ k =>
        have hsucc : witnessOptimizer.prevMomentum (k + 1) = witnessOptimizer.m k :=
          funext fun ω ↦ DeepLearningOptimizer.prevMomentum_succ witnessOptimizer k ω
        rw [hsucc]
        have hsum :
            StronglyMeasurable[witnessFiltration (k + 1)]
              (fun ω ↦ witnessThetaVal k ω + witnessNoise k ω) := by
          have hprev := (witnessThetaVal_stronglyMeasurable k).mono
            (witnessFiltration_mono (Nat.le_succ k))
          have hle :
              MeasurableSpace.comap (witnessNoise k) inferInstance ≤ witnessFiltration (k + 1) :=
            le_iSup₂_of_le k (le_rfl : k ≤ k) le_rfl
          exact hprev.add ((comap_measurable (witnessNoise k)).stronglyMeasurable.mono hle)
        exact continuous_witnessVec.comp_stronglyMeasurable hsum
    · simpa [witnessOptimizer, witnessVec_norm_sq] using witnessThetaVal_sq_integrable k
    · cases k with
      | zero =>
        have hzero : witnessOptimizer.prevMomentum 0 = 0 :=
          funext fun ω ↦ DeepLearningOptimizer.prevMomentum_zero witnessOptimizer ω
        rw [hzero]; simp
      | succ k =>
        have hsucc : witnessOptimizer.prevMomentum (k + 1) = witnessOptimizer.m k :=
          funext fun ω ↦ DeepLearningOptimizer.prevMomentum_succ witnessOptimizer k ω
        rw [hsucc]
        simp only [witnessOptimizer, witnessVec_norm_sq]
        have hrew :
            (fun ω ↦ (witnessThetaVal k ω + witnessNoise k ω) ^ 2) =
              fun ω ↦
                ((witnessThetaVal k ω) ^ 2 + 2 * (witnessThetaVal k ω * witnessNoise k ω)) +
                  (witnessNoise k ω) ^ 2 := by
          funext ω; ring
        rw [hrew]
        exact ((witnessThetaVal_sq_integrable k).add
          ((witnessThetaVal_mul_noise_integrable k).const_mul 2)).add
          (witnessNoise_sq_integrable k)
    · simpa [witnessOptimizer, witnessVec_norm_sq] using witnessThetaVal_sq_integrable k
    · have hsm : StronglyMeasurable (fun ω ↦ witnessThetaVal k ω + witnessNoise k ω) :=
        ((witnessThetaVal_stronglyMeasurable k).mono (witnessFiltration_le k)).add
          (witnessNoise_stronglyMeasurable k)
      exact (continuous_witnessVec.comp_stronglyMeasurable hsm).aestronglyMeasurable
    · simp only [witnessOptimizer, ← witnessVec_add, witnessVec_norm_sq]
      have hrew :
          (fun ω ↦ (witnessThetaVal k ω + rademacherStep (ω k)) ^ 2) =
            fun ω ↦
              ((witnessThetaVal k ω) ^ 2 + 2 * (witnessThetaVal k ω * witnessNoise k ω)) +
                (witnessNoise k ω) ^ 2 := by
        funext ω; dsimp [witnessNoise]; ring
      rw [hrew]
      exact ((witnessThetaVal_sq_integrable k).add
        ((witnessThetaVal_mul_noise_integrable k).const_mul 2)).add
        (witnessNoise_sq_integrable k)
    · simp only [witnessOptimizer, DeepLearningOptimizer.precondMatrix_def,
        identityPrecondDiag_apply, weightedNormSq_diagonal, one_mul, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, witnessVec_apply]
      have hrew :
          (fun ω ↦ (witnessThetaVal k ω - θ 0) ^ 2) =
            fun ω ↦
              ((witnessThetaVal k ω) ^ 2 - (2 * θ 0) * witnessThetaVal k ω) + (θ 0) ^ 2 := by
        funext ω; ring
      rw [hrew]
      exact ((witnessThetaVal_sq_integrable k).sub
        ((witnessThetaVal_integrable k).const_mul _)).add (integrable_const _)
    · simp only [witnessOptimizer, DeepLearningOptimizer.precondMatrix_def,
        identityPrecondDiag_apply, weightedNormSq_diagonal, one_mul, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, witnessVec_apply]
      have hrew :
          (fun ω ↦ (witnessThetaVal (k + 1) ω - θ 0) ^ 2) =
            fun ω ↦
              ((witnessThetaVal (k + 1) ω) ^ 2 - (2 * θ 0) * witnessThetaVal (k + 1) ω) +
                (θ 0) ^ 2 := by
        funext ω; ring
      rw [hrew]
      exact ((witnessThetaVal_sq_integrable (k + 1)).sub
        ((witnessThetaVal_integrable (k + 1)).const_mul _)).add (integrable_const _)
    · simp only [witnessOptimizer, DeepLearningOptimizer.precondMatrix_def,
        identityPrecondDiag_apply, weightedNormSq_diagonal, one_mul, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, witnessVec_apply]
      have hrew :
          (fun ω ↦ (-(witnessThetaVal k ω + witnessNoise k ω)) ^ 2) =
            fun ω ↦
              ((witnessThetaVal k ω) ^ 2 + 2 * (witnessThetaVal k ω * witnessNoise k ω)) +
                (witnessNoise k ω) ^ 2 := by
        funext ω; ring
      rw [hrew]
      exact ((witnessThetaVal_sq_integrable k).add
        ((witnessThetaVal_mul_noise_integrable k).const_mul 2)).add
        (witnessNoise_sq_integrable k)
    · fin_cases i; fin_cases j
      simp only [Fin.zero_eta]
      have hfn :
          (fun ω ↦
            witnessOptimizer.oracle (witnessOptimizer.ξ k 0 ω) (witnessOptimizer.θ k ω) 0) =
            witnessThetaVal k + witnessNoise k := by
        funext ω; simp [witnessOptimizer, witnessNoise]
      rw [hfn]
      have hadd := condExp_add (witnessThetaVal_integrable k) (witnessNoise_integrable k)
        (witnessFiltration k)
      have htheta := condExp_of_stronglyMeasurable (witnessFiltration_le k)
        (witnessThetaVal_stronglyMeasurable k) (witnessThetaVal_integrable k)
      have hnoise :
          witnessMeasure[witnessNoise k | witnessFiltration k] =ᵐ[witnessMeasure]
            fun _ ↦ (0 : ℝ) := by
        refine (condExp_indep_eq (witnessNoise_measurable k).comap_le
          (witnessFiltration_le k) (comap_measurable (witnessNoise k)).stronglyMeasurable
          (witnessNoise_indep_filtration k)).trans ?_
        filter_upwards with ω
        exact integral_witnessNoise k
      filter_upwards [hadd, hnoise] with ω hω1 hω2
      simp only [Pi.add_apply, htheta] at hω1
      rw [hω1, hω2]; simp [witnessOptimizer]
    · fin_cases i
      simp only [Fin.zero_eta]
      have hfn :
          (fun ω ↦
            ‖witnessOptimizer.oracle (witnessOptimizer.ξ k 0 ω) (witnessOptimizer.θ k ω) -
              witnessOptimizer.gradL (witnessOptimizer.θ k ω)‖ ^ 2) =
            fun ω ↦ (witnessNoise k ω) ^ 2 := by
        funext ω; simp [witnessOptimizer, witnessVec_norm_sq, witnessNoise]
      rw [hfn, integral_witnessNoise_sq k]
  have hA1 : witnessOptimizer.SatisfiesA1 :=
    identityPrecondDiag_satisfiesA1 witnessOptimizer fun _ _ _ ↦ rfl
  have hA2 : witnessOptimizer.SatisfiesA2 witnessMeasure (fun _ ↦ 1) :=
    identityPrecondDiag_satisfiesA2 witnessMeasure witnessOptimizer fun _ _ _ ↦ rfl
  have hL1 : witnessOptimizer.SatisfiesL1 witnessMeasure 1 := by
    rw [witnessOptimizer.satisfiesL1_iff]
    refine ⟨zero_lt_one, fun k ↦ ?_⟩
    simp only [witnessOptimizer, witnessVec_norm_sq, one_pow]
    exact integral_witnessThetaVal_sq_le_one k
  have hL2 : witnessOptimizer.SatisfiesL2 (fun θ ↦ 2 * (1 + |θ 0|) ^ 2 + 1) := by
    rw [witnessOptimizer.satisfiesL2_iff]
    intro θ _
    have hnonneg : 0 ≤ 1 + |θ 0| := by linarith [abs_nonneg (θ 0)]
    refine ⟨by nlinarith [sq_nonneg (1 + |θ 0|)], fun k ω i ↦ ?_⟩
    fin_cases i
    simp only [Fin.zero_eta, witnessOptimizer, witnessVec_apply]
    have ht : |witnessThetaVal k ω| ≤ 1 := witnessThetaVal_abs_le_one k ω
    have hdiff : |witnessThetaVal k ω - θ 0| ≤ 1 + |θ 0| := by
      have habs : |witnessThetaVal k ω - θ 0| ≤ |witnessThetaVal k ω| + |θ 0| := abs_sub _ _
      linarith
    have hsq : (witnessThetaVal k ω - θ 0) ^ 2 ≤ (1 + |θ 0|) ^ 2 := by
      rw [← sq_abs (witnessThetaVal k ω - θ 0)]
      exact sq_le_sq.mpr
        (by rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hnonneg]; exact hdiff)
    nlinarith [sq_nonneg (1 + |θ 0|)]
  have hU1 : witnessOptimizer.SatisfiesU1 witnessMeasure 1 1 := by
    rw [witnessOptimizer.satisfiesU1_iff]
    refine ⟨zero_le_one, le_rfl, fun k ↦ ?_⟩
    simp only [witnessOptimizer, DeepLearningOptimizer.precondMatrix_def,
      identityPrecondDiag_apply, weightedNormSq_diagonal, one_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, witnessVec_apply, Nat.cast_one, div_one]
    have hrew :
        (fun ω ↦ (-(witnessThetaVal k ω + witnessNoise k ω)) ^ 2) =
          fun ω ↦
            ((witnessThetaVal k ω) ^ 2 + 2 * (witnessThetaVal k ω * witnessNoise k ω)) +
              (witnessNoise k ω) ^ 2 := by
      funext ω; ring
    have h1 : Integrable (fun ω ↦ (witnessThetaVal k ω) ^ 2) witnessMeasure :=
      witnessThetaVal_sq_integrable k
    have h2 : Integrable (fun ω ↦ 2 * (witnessThetaVal k ω * witnessNoise k ω)) witnessMeasure :=
      (witnessThetaVal_mul_noise_integrable k).const_mul 2
    have h12 :
        Integrable (fun ω ↦ (witnessThetaVal k ω) ^ 2 +
          2 * (witnessThetaVal k ω * witnessNoise k ω)) witnessMeasure :=
      h1.add h2
    have h3 : Integrable (fun ω ↦ (witnessNoise k ω) ^ 2) witnessMeasure :=
      witnessNoise_sq_integrable k
    rw [hrew, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
      integral_witnessThetaVal_mul_noise k, integral_witnessNoise_sq k]
    have hnonneg : 0 ≤ ∫ ω, (witnessThetaVal k ω) ^ 2 ∂witnessMeasure :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hvi : (0 : EuclideanSpace ℝ (Fin 1)) ∈ viSet witnessOptimizer.S witnessOptimizer.gradL := by
    rw [mem_viSet_iff]
    refine ⟨Set.mem_univ _, fun θ _ ↦ ?_⟩
    simp [witnessOptimizer]
  have hU2 : witnessOptimizer.SatisfiesU2 witnessMeasure 1 1 1 0 := by
    rw [witnessOptimizer.satisfiesU2_iff]
    refine ⟨hvi, zero_le_one, fun k ↦ ?_⟩
    cases k with
    | zero =>
      simp only [DeepLearningOptimizer.prevMomentum_zero, inner_zero_right, integral_zero,
        Nat.cast_one, div_one, one_pow]
      norm_num
    | succ k =>
      simp only [DeepLearningOptimizer.prevMomentum_succ, witnessOptimizer, zero_sub,
        inner_neg_left, witnessVec_inner, Nat.cast_one, div_one, one_pow]
      have h1 : Integrable (fun ω ↦ (3 / 4 : ℝ) * (witnessThetaVal k ω) ^ 2) witnessMeasure :=
        (witnessThetaVal_sq_integrable k).const_mul (3 / 4)
      have h1n : Integrable (fun ω ↦ -((3 / 4 : ℝ) * (witnessThetaVal k ω) ^ 2)) witnessMeasure :=
        h1.neg
      have h2 :
          Integrable (fun ω ↦ (1 / 2 : ℝ) * (witnessThetaVal k ω * witnessNoise k ω))
            witnessMeasure :=
        (witnessThetaVal_mul_noise_integrable k).const_mul (1 / 2)
      have h12 :
          Integrable (fun ω ↦ -((3 / 4 : ℝ) * (witnessThetaVal k ω) ^ 2) -
            (1 / 2 : ℝ) * (witnessThetaVal k ω * witnessNoise k ω)) witnessMeasure :=
        h1n.sub h2
      have h3 : Integrable (fun ω ↦ (1 / 4 : ℝ) * (witnessNoise k ω) ^ 2) witnessMeasure :=
        (witnessNoise_sq_integrable k).const_mul (1 / 4)
      have hrew :
          (fun ω ↦
            -(witnessThetaVal (k + 1) ω * (witnessThetaVal k ω + witnessNoise k ω))) =
            fun ω ↦
              (-((3 / 4 : ℝ) * (witnessThetaVal k ω) ^ 2) -
                (1 / 2 : ℝ) * (witnessThetaVal k ω * witnessNoise k ω)) +
                (1 / 4 : ℝ) * (witnessNoise k ω) ^ 2 := by
        funext ω; simp only [witnessThetaVal_succ]; ring
      rw [hrew, integral_add h12 h3, integral_sub h1n h2, integral_neg,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_witnessThetaVal_mul_noise k, integral_witnessNoise_sq k]
      have hle1 := integral_witnessThetaVal_sq_le_one k
      linarith
  have hU3 : witnessOptimizer.SatisfiesU3 witnessMeasure 0 (27 / 128) := by
    rw [witnessOptimizer.satisfiesU3_iff]
    refine ⟨hvi, by norm_num, fun k hk ↦ ?_⟩
    simp only [witnessOptimizer, DeepLearningOptimizer.precondMatrix_def,
      identityPrecondDiag_apply, weightedNormSq_diagonal, one_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, sub_zero, witnessVec_apply]
    rw [integral_witnessThetaVal_sq_one, integral_witnessThetaVal_sq_succ k]
    have hle := integral_witnessThetaVal_sq_le_of_one_le hk
    linarith
  exact ⟨hS1, hS2, hA1, hA2, hL1, hL2, hU1, hU2, hU3,
    zero_lt_one, witnessOptimizer_theta_zero_ne_zero, by norm_num⟩

end StochasticQuadraticWitness

end Papers.arxiv_2112_07163
