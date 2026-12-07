module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luofeng Liao, Li Shen, Jia Duan, Mladen
   Kolar, Dacheng Tao, "Local AdaGrad-Type Algorithm for Stochastic Convex-Concave
   Optimization", arXiv:2106.10022 (v2), https://arxiv.org/abs/2106.10022. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10022.SequenceBounds
public import Papers.arxiv_2106_10022.SaddleProblem
public import Papers.arxiv_2106_10022.Algorithm
public import Papers.arxiv_2106_10022.UnboundedOracle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Papers.arxiv_2106_10022.BilinearGame
import Papers.arxiv_2106_10022.Convergence
import Papers.arxiv_2106_10022.UnboundedConvergence
import Papers.arxiv_2106_10022.SmoothNoVConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witnesses for LocalAdaSEG Convergence Theorems

Constructs concrete non-degenerate intended-domain problem and stochastic-oracle realizations on
`EuclideanSpace ℝ (Fin 2)` over `Measure.infinitePi`, verifying that all standing and theorem
hypotheses of Theorems 1, 2, 5, and Remark 2 are jointly satisfiable under standard Lean axioms:

1. **Skew-symmetric bilinear game (`witnessProblem`)**: box-constrained 2D bilinear minimax game on
   `[-1, 1]^2 × [-1, 1]^2` satisfying `witnessProblem.IsSmooth 1` and
   `‖witnessProblem.gradOp z‖ ≤ 2` on `witnessProblem.domZ`.
2. **Bounded Rademacher oracle (`witnessBoundedOracle`)**: unbiased `Bool`-driven stochastic
   gradient oracle satisfying `IsBounded 3` and `HasBoundedVariance 1`, jointly instantiating
   Theorems 1, 2, and 5 (`witness_bounded_joint_theorems`).
3. **Unbounded Gaussian oracle (`witnessGaussianOracle`)**: unbiased `gaussianReal 0 1`-driven
   additive homogeneous stochastic gradient oracle satisfying `HasBoundedVariance 2`, jointly
   instantiating Remark 2 in both the nonsmooth and smooth regimes
   (`witness_unbounded_joint_remarks`).

## Main declarations

- `witnessProblem`, `witnessProblem_isSmooth`, `witnessProblem_gradOp_norm_le`
- `witnessBoundedOracle`, `witnessBoundedOracle_isBounded`
- `witnessBoundedOracle_hasBoundedVariance`
- `witnessGaussianOracle`, `witnessGaussianOracle_hasBoundedVariance`
- `witness_bounded_joint_theorems`, `witness_unbounded_joint_remarks`

## Source correspondence

Instantiates the bilinear saddle-point framework of Section 4.1 (`\eqref{spp-bilinear}`) together
with Assumptions 1–4 and the homogeneous Gaussian noise model of Remark 2 in `sn-article.tex`
(`arXiv:2106.10022v2`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2106_10022

section JointNonVacuityWitness

private noncomputable def witnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, (1 : ℝ)], ![-1, 0]]

/-- Non-degenerate skew-symmetric 2D box-constrained bilinear minimax problem serving as a joint
intended-domain witness for all convergence theorems (`P.IsSmooth 1`, `‖P.gradOp z‖ ≤ 2`). -/
noncomputable def witnessProblem :
    ConvexConcaveProblem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  bilinearSaddleProblem (by norm_num : (0 : ℕ) < 2) witnessA 0 0

private noncomputable def witnessE0 :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (WithLp.toLp 2 ![1, 0], 0)

private lemma witnessE0_norm : ‖witnessE0‖ = 1 := by
  have hsq : ‖witnessE0‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [witnessE0, EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg witnessE0]

private lemma witnessProblem_gradOp_sub_norm (z z' :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    ‖witnessProblem.gradOp z - witnessProblem.gradOp z'‖ = ‖z - z'‖ := by
  have h1 : witnessProblem.gradOp z - witnessProblem.gradOp z' = WithLp.toLp 2
      (Matrix.toEuclideanLin witnessA (z.snd - z'.snd),
        -Matrix.toEuclideanLin witnessA.transpose (z.fst - z'.fst)) := by
    rw [WithLp.ext_iff]
    dsimp only [witnessProblem]
    simp only [bilinearSaddleProblem_gradOp, WithLp.ofLp_sub, add_zero, map_sub]
    apply Prod.ext
    · rfl
    · change -Matrix.toEuclideanLin witnessA.transpose z.fst -
          -Matrix.toEuclideanLin witnessA.transpose z'.fst =
        -(Matrix.toEuclideanLin witnessA.transpose z.fst -
          Matrix.toEuclideanLin witnessA.transpose z'.fst)
      rw [sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm]
  have hsq : ‖witnessProblem.gradOp z - witnessProblem.gradOp z'‖ ^ 2 = ‖z - z'‖ ^ 2 := by
    rw [h1]
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg]
    have hA1 : ‖Matrix.toEuclideanLin witnessA (z.snd - z'.snd)‖ ^ 2 =
        ‖z.snd - z'.snd‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.toLpLin_apply,
        Matrix.mulVec, witnessA, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        dotProduct, zero_mul, one_mul, zero_add, neg_mul, add_zero, Real.norm_eq_abs, sq_abs,
        neg_sq]
      ring
    have hA2 : ‖Matrix.toEuclideanLin witnessA.transpose (z.fst - z'.fst)‖ ^ 2 =
        ‖z.fst - z'.fst‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.toLpLin_apply,
        Matrix.mulVec, Matrix.transpose_apply, witnessA, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, dotProduct, zero_mul, neg_mul, one_mul, zero_add, add_zero,
        Real.norm_eq_abs, sq_abs, neg_sq]
      ring
    rw [hA1, hA2, show (z - z').fst = z.fst - z'.fst from rfl,
      show (z - z').snd = z.snd - z'.snd from rfl]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 2 ≠ 0)).mp hsq

/-- Smoothness `witnessProblem.IsSmooth 1` on `witnessProblem.domZ`. -/
theorem witnessProblem_isSmooth : witnessProblem.IsSmooth 1 := by
  rw [ConvexConcaveProblem.isSmooth_iff]
  refine ⟨by norm_num, fun z _ z' _ ↦ ?_⟩
  rw [witnessProblem_gradOp_sub_norm, one_mul]

/-- Uniform saddle-gradient bound `‖witnessProblem.gradOp z‖ ≤ 2` on `witnessProblem.domZ`. -/
theorem witnessProblem_gradOp_norm_le {z :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hz : z ∈ witnessProblem.domZ) : ‖witnessProblem.gradOp z‖ ≤ 2 := by
  have h0 : witnessProblem.gradOp 0 = 0 := by
    rw [WithLp.ext_iff]
    dsimp only [witnessProblem]
    simp only [bilinearSaddleProblem_gradOp, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero,
      map_zero, zero_add, neg_zero]
    rfl
  have heq : ‖witnessProblem.gradOp z‖ = ‖z‖ := by
    simpa only [h0, sub_zero] using witnessProblem_gradOp_sub_norm z 0
  have hrad := witnessProblem.norm_le_sqrt_two_mul_domRadius hz
  have hD : witnessProblem.domRadius = Real.sqrt 2 := by
    dsimp only [witnessProblem]
    rw [bilinearSaddleProblem_domRadius]
    norm_num
  rw [heq]
  refine hrad.trans_eq ?_
  rw [hD, Real.mul_self_sqrt (by norm_num)]

private lemma witness_gradOp_continuous : Continuous witnessProblem.gradOp :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun z z' ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      (witnessProblem_gradOp_sub_norm z z').le).continuous

/-- Bounded Rademacher stochastic gradient oracle for `witnessProblem` (`eval z b = gradOp z ± e₀`),
satisfying `IsBounded 3` and `HasBoundedVariance 1`. -/
noncomputable def witnessBoundedOracle : StochasticGradientOracle witnessProblem Bool where
  law := ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) + ((2⁻¹ : ℝ≥0∞) • Measure.dirac false)
  isProb := ⟨by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  eval z b := witnessProblem.gradOp z + (if b then (1 : ℝ) else -1) • witnessE0
  eval_measurable :=
    (witness_gradOp_continuous.measurable.comp measurable_fst).add
      (((measurable_from_top : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        measurable_snd).smul_const witnessE0)
  eval_integrable _ _ := by
    have : IsFiniteMeasure (((2⁻¹ : ℝ≥0∞) • Measure.dirac true) +
        ((2⁻¹ : ℝ≥0∞) • Measure.dirac false)) := ⟨by simp⟩
    exact Integrable.of_finite
  eval_unbiased z _ := by
    let l1 : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    let l2 : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    have : IsFiniteMeasure l1 := ⟨by simp [l1]⟩
    have : IsFiniteMeasure l2 := ⟨by simp [l2]⟩
    change ∫ b : Bool, (witnessProblem.gradOp z +
      (if b then (1 : ℝ) else -1) • witnessE0) ∂(l1 + l2) = witnessProblem.gradOp z
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite]
    dsimp [l1, l2]
    rw [integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true,
      one_smul, neg_smul, ← smul_add]
    rw [show (witnessProblem.gradOp z + witnessE0) + (witnessProblem.gradOp z + -witnessE0) =
        (2 : ℝ) • witnessProblem.gradOp z by
      rw [two_smul]; abel]
    rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- `witnessBoundedOracle` satisfies `IsBounded 3`. -/
theorem witnessBoundedOracle_isBounded : witnessBoundedOracle.IsBounded 3 := by
  rw [StochasticGradientOracle.isBounded_iff]
  refine ⟨by norm_num, Filter.Eventually.of_forall fun b z hz ↦ ?_⟩
  dsimp [witnessBoundedOracle]
  have h1 := witnessProblem_gradOp_norm_le hz
  have h2 : ‖(if b then (1 : ℝ) else -1) • witnessE0‖ = 1 := by
    cases b <;> simp [witnessE0_norm]
  linarith [norm_add_le (witnessProblem.gradOp z) ((if b then (1 : ℝ) else -1) • witnessE0)]

/-- `witnessBoundedOracle` satisfies `HasBoundedVariance 1`. -/
theorem witnessBoundedOracle_hasBoundedVariance : witnessBoundedOracle.HasBoundedVariance 1 := by
  rw [StochasticGradientOracle.hasBoundedVariance_iff]
  have : IsProbabilityMeasure witnessBoundedOracle.law := witnessBoundedOracle.isProb
  refine ⟨by norm_num, fun z _ ↦ ⟨Integrable.of_finite, ?_⟩⟩
  have hconst : ∀ b : Bool,
      ‖witnessProblem.gradOp z - witnessBoundedOracle.eval z b‖ ^ 2 = 1 := fun b ↦ by
    dsimp [witnessBoundedOracle]
    rw [sub_add_cancel_left, norm_neg, norm_smul, witnessE0_norm]
    cases b <;> simp
  simp_rw [hconst, integral_const, probReal_univ, one_smul, one_pow, le_rfl]

/-- Unbounded additive standard-normal stochastic gradient oracle for `witnessProblem`
(`eval z r = gradOp z + (2 * r) • e₀`), satisfying `HasBoundedVariance 2`. -/
noncomputable def witnessGaussianOracle : StochasticGradientOracle witnessProblem ℝ where
  law := gaussianReal 0 1
  isProb := inferInstance
  eval z r := witnessProblem.gradOp z + (2 * r) • witnessE0
  eval_measurable :=
    (witness_gradOp_continuous.measurable.comp measurable_fst).add
      ((measurable_const.mul measurable_snd).smul_const witnessE0)
  eval_integrable z _ := by
    have hid : Integrable (fun r : ℝ ↦ r) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    exact (integrable_const (witnessProblem.gradOp z)).add
      ((hid.const_mul 2).smul_const witnessE0)
  eval_unbiased z _ := by
    have hid : Integrable (fun r : ℝ ↦ r) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    have hnoise : Integrable (fun r : ℝ ↦ (2 * r) • witnessE0) (gaussianReal 0 1) :=
      (hid.const_mul 2).smul_const witnessE0
    rw [integral_add (integrable_const _) hnoise, integral_const, probReal_univ, one_smul,
      integral_smul_const, integral_const_mul, integral_id_gaussianReal, mul_zero, zero_smul,
      add_zero]

/-- `witnessGaussianOracle` satisfies `HasBoundedVariance 2`. -/
theorem witnessGaussianOracle_hasBoundedVariance : witnessGaussianOracle.HasBoundedVariance 2 := by
  rw [StochasticGradientOracle.hasBoundedVariance_iff]
  have hmem2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hsq_int : Integrable (fun r : ℝ ↦ r ^ 2) (gaussianReal 0 1) := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).1 hmem2
  have hsq_mean : ∫ r : ℝ, r ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hvar
    simp only [id_eq, integral_id_gaussianReal] at hvar
    simpa using hvar
  have hconst : ∀ z : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      (fun r : ℝ ↦ ‖witnessProblem.gradOp z - witnessGaussianOracle.eval z r‖ ^ 2) =
        fun r ↦ 4 * r ^ 2 := fun z ↦ funext fun r ↦ by
    dsimp only [witnessGaussianOracle]
    rw [sub_add_cancel_left, norm_neg, norm_smul, witnessE0_norm, mul_one, Real.norm_eq_abs,
      sq_abs]
    ring
  refine ⟨by norm_num, fun z _ ↦ ⟨?_, ?_⟩⟩
  · rw [hconst z]
    exact hsq_int.const_mul 4
  · rw [hconst z, integral_const_mul]
    dsimp only [witnessGaussianOracle]
    rw [hsq_mean]
    norm_num

/-- **Joint Non-Vacuity Witness (Bounded Theorems 1, 2, and 5)**: on `witnessProblem` and
`witnessBoundedOracle` over the infinite product measure `Measure.infinitePi`, Theorems 1, 2, and 5
all hold simultaneously. -/
theorem witness_bounded_joint_theorems
    {G₀ ε : ℝ} (hG₀ : 0 < G₀) (hε : 0 < ε) {K R M : ℕ} (hK : 0 < K) (hR : 0 < R) (hM : 0 < M)
    (hLargeT : (4 * (M : ℝ)) ^ (1 / (2 * ε)) ≤ ((K * R : ℕ) : ℝ)) :
    let μ : Measure (ℕ × Fin M × Bool → Bool) :=
      Measure.infinitePi fun _ ↦ witnessBoundedOracle.law
    let ξ : ℕ × Fin M × Bool → (ℕ × Fin M × Bool → Bool) → Bool := fun q ω ↦ ω q
    let T : ℕ := K * R
    let γ : ℝ := guessRatio 3 G₀
    let D : ℝ := witnessProblem.domRadius
    let α₂ : ℝ := (Real.sqrt M)⁻¹
    let α₅ : ℝ := (T : ℝ) ^ ε / Real.sqrt M
    (∫ ω, witnessProblem.dualGap (localAdaSEG witnessProblem witnessBoundedOracle G₀ 1 K R
        (fun q ↦ ξ q ω)) ∂μ ≤
      Real.sqrt 2 * 1 * D / Real.sqrt ((M : ℝ) * T) +
        5 * γ * 3 * D / T +
        (4 + 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))) *
          3 * D / Real.sqrt T) ∧
    (∫ ω, witnessProblem.dualGap (localAdaSEG witnessProblem witnessBoundedOracle G₀ α₂ K R
        (fun q ↦ ξ q ω)) ∂μ ≤
      (Real.sqrt 2 + 2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) *
        1 * D / Real.sqrt ((M : ℝ) * T) +
        12 * D * Real.sqrt M *
          cumGradNorm witnessProblem witnessBoundedOracle G₀ α₂ K R T μ ξ ⟨0, hM⟩ / T +
        (5 * 1 * D ^ 2 / (2 * ((M : ℝ) * T))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * D * 1 / (Real.sqrt M * G₀)))) +
        (37 * γ * Real.sqrt M + 8 * Real.sqrt 2 * (1 + 3 * Real.log γ)) * 3 * D / T) ∧
    (∫ ω, witnessProblem.dualGap (localAdaSEG witnessProblem witnessBoundedOracle G₀ α₅ K R
        (fun q ↦ ξ q ω)) ∂μ ≤
      (Real.sqrt 2 + 2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T)) +
          4 * Real.sqrt 2 * Real.sqrt (1 + 3 * Real.log γ)) *
        1 * D / Real.sqrt ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)) +
        (5 * 1 * D ^ 2 / (2 * ((M : ℝ) * (T : ℝ) ^ (1 - 2 * ε)))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * (T : ℝ) ^ ε * D * 1 / (Real.sqrt M * G₀)))) +
        24 * 1 * D ^ 2 / T +
        25 * γ * 3 * D * Real.sqrt M / (T : ℝ) ^ (1 + ε)) := by
  have : IsProbabilityMeasure witnessBoundedOracle.law := witnessBoundedOracle.isProb
  let μ : Measure (ℕ × Fin M × Bool → Bool) :=
    Measure.infinitePi fun _ ↦ witnessBoundedOracle.law
  let ξ : ℕ × Fin M × Bool → (ℕ × Fin M × Bool → Bool) → Bool := fun q ω ↦ ω q
  have hMeas : ∀ q, Measurable (ξ q) := fun q ↦ measurable_pi_apply q
  have hIndep : iIndepFun ξ μ :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hLaw : ∀ q, HasLaw (ξ q) witnessBoundedOracle.law μ := fun q ↦
    ⟨(measurable_pi_apply q).aemeasurable, MeasureTheory.Measure.infinitePi_map_eval _ q⟩
  exact ⟨theorem_nonsmooth hG₀ hK hR hM witnessBoundedOracle_isBounded
      witnessBoundedOracle_hasBoundedVariance hMeas hIndep hLaw,
    theorem_smooth hG₀ hK hR hM witnessBoundedOracle_isBounded
      witnessBoundedOracle_hasBoundedVariance witnessProblem_isSmooth hMeas hIndep hLaw,
    theorem_smooth_noV hG₀ hK hR hM hε witnessBoundedOracle_isBounded
      witnessBoundedOracle_hasBoundedVariance witnessProblem_isSmooth hLargeT hMeas hIndep hLaw⟩

/-- **Joint Non-Vacuity Witness (Unbounded Remark 2)**: on `witnessProblem` and
`witnessGaussianOracle` over `Measure.infinitePi`, both the nonsmooth and smooth unbounded-oracle
high-probability guarantees (`cond`) and event probability bounds `1 - δ ≤ μ.real E` hold
simultaneously with `G_inf = 2` and `σ = 2`. -/
theorem witness_unbounded_joint_remarks
    {G₀ δ : ℝ} (hG₀ : 0 < G₀) (hδ0 : 0 < δ) (hδ1 : δ < 1) {K R M : ℕ}
    (hK : 0 < K) (hR : 0 < R) (hM : 0 < M) :
    let μ : Measure (ℕ × Fin M × Bool → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
    let ξ : ℕ × Fin M × Bool → (ℕ × Fin M × Bool → ℝ) → ℝ := fun q ω ↦ ω q
    let T : ℕ := K * R
    let G_eff : ℝ := 2 + unboundedGradThreshold 2 M T δ
    let γ : ℝ := guessRatio G_eff G₀
    let D : ℝ := witnessProblem.domRadius
    let α₂ : ℝ := (Real.sqrt M)⁻¹
    let E₁ : Set (ℕ × Fin M × Bool → ℝ) := unboundedGoodEvent witnessProblem witnessGaussianOracle
      G₀ 1 K R 2 T δ ξ
    let E₂ : Set (ℕ × Fin M × Bool → ℝ) := unboundedGoodEvent witnessProblem witnessGaussianOracle
      G₀ α₂ K R 2 T δ ξ
    (1 - δ ≤ μ.real E₁ ∧ 1 - δ ≤ μ.real E₂) ∧
    (∫ ω, witnessProblem.dualGap (localAdaSEG witnessProblem witnessGaussianOracle G₀ 1 K R
        (fun q ↦ ξ q ω)) ∂μ[|E₁] ≤
      (1 - δ)⁻¹ * ((1 + Real.sqrt δ) * Real.sqrt 2 * 2 * D / Real.sqrt ((M : ℝ) * T) +
        5 * γ * G_eff * D / T +
        (4 + 2 * Real.sqrt 5 * Real.sqrt (2 + 4 * γ ^ 2 + 2 * Real.log (1 + γ ^ 2 * T))) *
          G_eff * D / Real.sqrt T)) ∧
    (∫ ω, witnessProblem.dualGap (localAdaSEG witnessProblem witnessGaussianOracle G₀ α₂ K R
        (fun q ↦ ξ q ω)) ∂μ[|E₂] ≤
      (1 - δ)⁻¹ * (((1 + Real.sqrt δ) * Real.sqrt 2 +
            2 * Real.sqrt 10 * Real.sqrt (Real.log (1 + γ ^ 2 * T))) *
          2 * D / Real.sqrt ((M : ℝ) * T) +
        12 * D * Real.sqrt M *
          cumGradNorm witnessProblem witnessGaussianOracle G₀ α₂ K R T μ ξ ⟨0, hM⟩ / T +
        (5 * 1 * D ^ 2 / (2 * ((M : ℝ) * T))) *
          (6 * γ ^ 2 + 4 * Real.log (max 1 (2 * D * 1 / (Real.sqrt M * G₀)))) +
        (37 * γ * Real.sqrt M + 8 * Real.sqrt 2 * (1 + 3 * Real.log γ)) * G_eff * D / T)) := by
  let μ : Measure (ℕ × Fin M × Bool → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let ξ : ℕ × Fin M × Bool → (ℕ × Fin M × Bool → ℝ) → ℝ := fun q ω ↦ ω q
  let noise : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun r ↦ r • witnessE0
  have hNoiseMeas : Measurable noise := measurable_id.smul_const witnessE0
  have hEval : ∀ z r, witnessGaussianOracle.eval z r =
      witnessProblem.gradOp z + (2 : ℝ) • noise r := fun z r ↦ by
    dsimp [witnessGaussianOracle, noise]
    rw [smul_smul]
  have hMeas : ∀ q, Measurable (ξ q) := fun q ↦ measurable_pi_apply q
  have hIndep : iIndepFun ξ μ := ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hLaw : ∀ q, HasLaw (ξ q) witnessGaussianOracle.law μ := fun q ↦
    ⟨(measurable_pi_apply q).aemeasurable, MeasureTheory.Measure.infinitePi_map_eval _ q⟩
  have hLaw_noise : HasLaw (fun r ↦ ‖noise r‖) ((gaussianReal 0 1).map abs)
      witnessGaussianOracle.law := by
    have hnorm : (fun r : ℝ ↦ ‖noise r‖) = abs := funext fun r ↦ by
      dsimp [noise]; rw [norm_smul, witnessE0_norm, mul_one, Real.norm_eq_abs]
    rw [hnorm]
    exact ⟨continuous_abs.aemeasurable, rfl⟩
  have hT : 0 < K * R := Nat.mul_pos hK hR
  obtain ⟨hErrInd1, hErrLaw1⟩ :=
    homogAdditiveOracle_normalized_errors_iIndepFun (P := witnessProblem)
      (O := witnessGaussianOracle) (G₀ := G₀) (α := 1) (K := K) (R := R) (T := K * R) (M := M)
      (by norm_num : (0 : ℝ) < 2) hNoiseMeas hEval hIndep hLaw hLaw_noise
  obtain ⟨hErrInd2, hErrLaw2⟩ :=
    homogAdditiveOracle_normalized_errors_iIndepFun (P := witnessProblem)
      (O := witnessGaussianOracle) (G₀ := G₀) (α := (Real.sqrt M)⁻¹) (K := K) (R := R)
      (T := K * R) (M := M) (by norm_num : (0 : ℝ) < 2) hNoiseMeas hEval hIndep hLaw hLaw_noise
  exact ⟨⟨probReal_unboundedGoodEvent_ge witnessProblem witnessGaussianOracle G₀ 1 K R
        (by norm_num) hM hT hδ0 hδ1 hErrInd1 hErrLaw1,
      probReal_unboundedGoodEvent_ge witnessProblem witnessGaussianOracle G₀ (Real.sqrt M)⁻¹ K R
        (by norm_num) hM hT hδ0 hδ1 hErrInd2 hErrLaw2⟩,
    remark_unbounded_nonsmooth_cond hG₀ hK hR hM (by norm_num)
      (fun _ hz ↦ witnessProblem_gradOp_norm_le hz) witnessGaussianOracle_hasBoundedVariance
      hδ0 hδ1 hMeas hIndep hLaw hErrInd1 hErrLaw1,
    remark_unbounded_smooth_cond hG₀ hK hR hM (by norm_num)
      (fun _ hz ↦ witnessProblem_gradOp_norm_le hz) witnessGaussianOracle_hasBoundedVariance
      witnessProblem_isSmooth hδ0 hδ1 hMeas hIndep hLaw hErrInd2 hErrLaw2⟩

end JointNonVacuityWitness

end Papers.arxiv_2106_10022
