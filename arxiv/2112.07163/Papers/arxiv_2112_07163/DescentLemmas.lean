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

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Papers.arxiv_2112_07163.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Descent Identities, Auxiliary Sums, and Moment Bounds

Formalization of Appendix Lemma A.1, Lemma A.2, Section 3 identity (3.1), and Appendix Lemma A.3
for the unified stochastic adaptive optimizer (Algorithm 1) in `arXiv:2112.07163v2`.

## Main declarations

* `DeepLearningOptimizer.weightedInner_precondMatrix_dir`,
  `DeepLearningOptimizer.weightedNormSq_theta_succ`: pointwise weighted-distance expansion
  along one step of Algorithm 1.
* `DeepLearningOptimizer.integral_inner_batchGrad`, `DeepLearningOptimizer.lemma_one`:
  conditional-expectation unbiasedness of the mini-batch inner product and Lemma A.1.
* `DeepLearningOptimizer.gammaTerm`, `DeepLearningOptimizer.aTerm`,
  `DeepLearningOptimizer.bTerm`, `DeepLearningOptimizer.lemma_key`,
  `DeepLearningOptimizer.expectedGap_eq_sum`: auxiliary sums `Γ_K`, `A_K`, `B_K`, Lemma A.2,
  and the decomposition of the expected variational inequality gap `V(K, θ)`.
* `DeepLearningOptimizer.batchGrad_sub_gradL_norm_sq_le`,
  `DeepLearningOptimizer.batchGrad_norm_sq_le`, `DeepLearningOptimizer.lemma_bdd_momentum`,
  `DeepLearningOptimizer.lemma_bdd_dir`, `DeepLearningOptimizer.lemma_bdd_dir_of_init`:
  mini-batch gradient second-moment bound and Lemma A.3.

## Source correspondence

* Section 3 (`iiduka2021.tex`, lines 357--379): `expectedGap_eq_sum`.
* Appendix A.1 (`iiduka2021.tex`, lines 965--1033): `weightedInner_precondMatrix_dir`,
  `weightedNormSq_theta_succ`, `integral_inner_batchGrad`, `lemma_one`.
* Appendix A.1 (`iiduka2021.tex`, lines 1037--1087): `gammaTerm`, `aTerm`, `bTerm`, `lemma_key`.
* Appendix A.1 (`iiduka2021.tex`, lines 1089--1181): `batchGrad_sub_gradL_norm_sq_le`,
  `batchGrad_norm_sq_le`, `lemma_bdd_momentum`, `lemma_bdd_dir`,
  `lemma_bdd_dir_of_init`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_07163

open MeasureTheory

namespace DeepLearningOptimizer

section CoordinateHelpers

private theorem inner_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x y = ∑ i : Fin d, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem norm_sq_eq_sum {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem norm_smul_add_one_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (u v : E) :
    ‖β • u + (1 - β) • v‖ ^ 2 ≤ β * ‖u‖ ^ 2 + (1 - β) * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hβ₀,
    Real.norm_of_nonneg (sub_nonneg.mpr hβ₁), inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have hdiff : 0 ≤ β * (1 - β) * ‖u - v‖ ^ 2 :=
    mul_nonneg (mul_nonneg hβ₀ (sub_nonneg.mpr hβ₁)) (sq_nonneg _)
  rw [norm_sub_sq_real] at hdiff
  nlinarith

end CoordinateHelpers

section PointwiseDescent

variable {d b : ℕ} {Ω Ξ : Type*} (opt : DeepLearningOptimizer d b Ω Ξ)

/-- Identity for the `H_k`-weighted inner product `⟨θ_k - θ, d_k⟩_{H_k}` in terms of `m_{k-1}`
and `∇L_{B_k}(θ_k)`. -/
theorem weightedInner_precondMatrix_dir (k : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    weightedInner (opt.precondMatrix k ω) (opt.θ k ω - θ) (opt.dir k ω) =
      (opt.β / gammaTildeSeq opt.γ k) *
          inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω) +
        (betaTilde opt.β / gammaTildeSeq opt.γ k) *
          inner ℝ (θ - opt.θ k ω) (batchGrad opt.oracle opt.ξ opt.θ k ω) := by
  rw [opt.precondMatrix_def, weightedInner_diagonal]
  have hcoord :
      ∑ i : Fin d, opt.hDiag k ω i * (opt.θ k ω - θ) i * opt.dir k ω i =
        inner ℝ (θ - opt.θ k ω) (opt.mHat k ω) := by
    rw [inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [opt.dir_apply]
    have hpos : opt.hDiag k ω i ≠ 0 := ne_of_gt (opt.hDiag_pos k ω i)
    simp only [PiLp.sub_apply]
    field_simp [hpos]
    ring
  rw [hcoord, opt.mHat_eq, inner_smul_right, ← gammaTildeSeq_def, opt.m_eq_prevMomentum,
    inner_add_right, inner_smul_right, inner_smul_right, ← betaTilde_def]
  ring

/-- Pointwise `H_k`-weighted squared-distance identity along one update step
of Algorithm 1. -/
theorem weightedNormSq_theta_succ (k : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    weightedNormSq (opt.precondMatrix k ω) (opt.θ (k + 1) ω - θ) =
      weightedNormSq (opt.precondMatrix k ω) (opt.θ k ω - θ) +
        opt.α ^ 2 * weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) +
        2 * opt.α *
          ((opt.β / gammaTildeSeq opt.γ k) *
              inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω) +
            (betaTilde opt.β / gammaTildeSeq opt.γ k) *
              inner ℝ (θ - opt.θ k ω) (batchGrad opt.oracle opt.ξ opt.θ k ω)) := by
  have hsplit : opt.θ (k + 1) ω - θ = (opt.θ k ω - θ) + opt.α • opt.dir k ω := by
    rw [opt.theta_succ]
    abel
  rw [hsplit, weightedNormSq_add_smul (opt.precondMatrix_isSymm k ω),
    opt.weightedInner_precondMatrix_dir]
  ring

end PointwiseDescent

section IntegrabilityHelpers

private theorem integrable_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hf2).div_const 2 |>.mono' hf ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  nlinarith [sq_abs (f ω), sq_nonneg (|f ω| - 1)]

private theorem integrable_mul_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  refine (hf2.add hg2).div_const 2 |>.mono' (hf.mul hg) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul]
  dsimp only [Pi.add_apply]
  nlinarith [sq_abs (f ω), sq_abs (g ω), sq_nonneg (|f ω| - |g ω|)]

private theorem aestronglyMeasurable_coord {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : AEStronglyMeasurable v μ)
    (j : Fin d) :
    AEStronglyMeasurable (fun ω ↦ v ω j) μ :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_aestronglyMeasurable hv

private theorem stronglyMeasurable_coord {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : StronglyMeasurable[m] v) (j : Fin d) :
    StronglyMeasurable[m] (fun ω ↦ v ω j) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_stronglyMeasurable hv

private theorem integrable_coord_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : AEStronglyMeasurable v μ)
    (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) (j : Fin d) :
    Integrable (fun ω ↦ (v ω j) ^ 2) μ := by
  refine hv2.mono' ((aestronglyMeasurable_coord hv j).pow 2) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_eq_sum]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (v ω i)) (Finset.mem_univ j)

private theorem integrable_inner_of_integrable_norm_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ inner ℝ (u ω) (v ω)) μ := by
  have hsum : (fun ω ↦ inner ℝ (u ω) (v ω)) = fun ω ↦ ∑ j : Fin d, u ω j * v ω j := by
    ext ω
    exact inner_eq_sum (u ω) (v ω)
  rw [hsum]
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  exact integrable_mul_of_integrable_sq (aestronglyMeasurable_coord hu j)
    (aestronglyMeasurable_coord hv j) (integrable_coord_sq hu hu2 j)
    (integrable_coord_sq hv hv2 j)

private theorem continuous_gradL_of_S1 {d b : ℕ} {Ω Ξ : Type*}
    {opt : DeepLearningOptimizer d b Ω Ξ} (hS1 : opt.SatisfiesS1) :
    Continuous opt.gradL := by
  rw [opt.satisfiesS1_iff] at hS1
  have heq : opt.gradL = fun x ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ opt.L x) := by
    funext x
    exact ((hS1.2 x).gradient).symm
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    (hS1.1.continuous_fderiv one_ne_zero)

private theorem theta_sub_aestronglyMeasurable {d b : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : ℕ → MeasurableSpace Ω} {σSq : ℝ}
    {opt : DeepLearningOptimizer d b Ω Ξ} (hS2 : opt.SatisfiesS2 μ ℱ σSq) (k : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun ω ↦ θ - opt.θ k ω) μ :=
  aestronglyMeasurable_const.sub ((hS2.θ_measurable k).mono (hS2.hℱ_le k)).aestronglyMeasurable

private theorem theta_sub_norm_sq_integrable {d b : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {σSq : ℝ} {opt : DeepLearningOptimizer d b Ω Ξ}
    (hS2 : opt.SatisfiesS2 μ ℱ σSq) (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ ‖θ - opt.θ k ω‖ ^ 2) μ := by
  refine ((integrable_const (2 * ‖θ‖ ^ 2)).add ((hS2.θ_norm_sq_integrable k).const_mul 2)).mono'
    ((theta_sub_aestronglyMeasurable hS2 k θ).norm.pow 2) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply]
  have htri : ‖θ - opt.θ k ω‖ ≤ ‖θ‖ + ‖opt.θ k ω‖ := norm_sub_le θ (opt.θ k ω)
  nlinarith [norm_nonneg (θ - opt.θ k ω), sq_nonneg (‖θ‖ - ‖opt.θ k ω‖)]

private theorem batchGrad_aestronglyMeasurable {d b : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : ℕ → MeasurableSpace Ω} {σSq : ℝ}
    {opt : DeepLearningOptimizer d b Ω Ξ} (hS2 : opt.SatisfiesS2 μ ℱ σSq) (k : ℕ) :
    AEStronglyMeasurable (fun ω ↦ batchGrad opt.oracle opt.ξ opt.θ k ω) μ := by
  have heq : (fun ω ↦ batchGrad opt.oracle opt.ξ opt.θ k ω) =
      fun ω ↦ ((1 : ℝ) / (b : ℝ)) • ∑ i : Fin b, opt.oracle (opt.ξ k i ω) (opt.θ k ω) := by
    funext ω
    exact batchGrad_def opt.oracle opt.ξ opt.θ k ω
  rw [heq]
  exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    hS2.oracle_aestronglyMeasurable k i).const_smul ((1 : ℝ) / (b : ℝ))

private theorem batchGrad_norm_sq_integrable {d b : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {ℱ : ℕ → MeasurableSpace Ω} {σSq : ℝ}
    {opt : DeepLearningOptimizer d b Ω Ξ} (hS2 : opt.SatisfiesS2 μ ℱ σSq) (k : ℕ) :
    Integrable (fun ω ↦ ‖batchGrad opt.oracle opt.ξ opt.θ k ω‖ ^ 2) μ := by
  have hbound : Integrable (fun ω ↦
      (((1 : ℝ) / (b : ℝ)) ^ 2 * (b : ℝ)) *
        ∑ i : Fin b, ‖opt.oracle (opt.ξ k i ω) (opt.θ k ω)‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hS2.oracle_norm_sq_integrable k i).const_mul _
  refine hbound.mono' ((batchGrad_aestronglyMeasurable hS2 k).norm.pow 2) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (sq_nonneg _), batchGrad_def, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hsum : ‖∑ i : Fin b, opt.oracle (opt.ξ k i ω) (opt.θ k ω)‖ ≤
      ∑ i : Fin b, ‖opt.oracle (opt.ξ k i ω) (opt.θ k ω)‖ := norm_sum_le _ _
  have hsq : (∑ i : Fin b, ‖opt.oracle (opt.ξ k i ω) (opt.θ k ω)‖) ^ 2 ≤
      (b : ℝ) * ∑ i : Fin b, ‖opt.oracle (opt.ξ k i ω) (opt.θ k ω)‖ ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin b)))
      (f := fun i ↦ ‖opt.oracle (opt.ξ k i ω) (opt.θ k ω)‖)
    simpa [Fintype.card_fin] using hcs
  nlinarith [norm_nonneg (∑ i : Fin b, opt.oracle (opt.ξ k i ω) (opt.θ k ω))]

private theorem integral_inner_eq_of_stronglyMeasurable {d b : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : ℕ → MeasurableSpace Ω} {σSq : ℝ} {opt : DeepLearningOptimizer d b Ω Ξ}
    (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq) (k : ℕ)
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv_meas : StronglyMeasurable[ℱ k] v)
    (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    ∫ ω, inner ℝ (v ω) (batchGrad opt.oracle opt.ξ opt.θ k ω) ∂μ =
      ∫ ω, inner ℝ (v ω) (opt.gradL (opt.θ k ω)) ∂μ := by
  have hv_ae : AEStronglyMeasurable v μ := (hv_meas.mono (hS2.hℱ_le k)).aestronglyMeasurable
  have hgrad_ae : AEStronglyMeasurable (fun ω ↦ opt.gradL (opt.θ k ω)) μ :=
    (continuous_gradL_of_S1 hS1).comp_aestronglyMeasurable
      ((hS2.θ_measurable k).mono (hS2.hℱ_le k)).aestronglyMeasurable
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt opt.hb)
  have hexpand :
      (fun ω ↦ inner ℝ (v ω) (batchGrad opt.oracle opt.ξ opt.θ k ω)) =
        fun ω ↦ ((1 : ℝ) / (b : ℝ)) *
          ∑ i : Fin b, ∑ j : Fin d, v ω j * opt.oracle (opt.ξ k i ω) (opt.θ k ω) j := by
    ext ω
    rw [batchGrad_def, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact inner_eq_sum (v ω) (opt.oracle (opt.ξ k i ω) (opt.θ k ω))
  rw [hexpand, integral_const_mul, integral_finsetSum]
  · have hterm :
        ∀ i ∈ (Finset.univ : Finset (Fin b)),
          ∫ ω, ∑ j : Fin d, v ω j * opt.oracle (opt.ξ k i ω) (opt.θ k ω) j ∂μ =
            ∫ ω, inner ℝ (v ω) (opt.gradL (opt.θ k ω)) ∂μ := by
      intro i _
      rw [integral_finsetSum]
      · have hcoord :
            ∀ j ∈ (Finset.univ : Finset (Fin d)),
              ∫ ω, v ω j * opt.oracle (opt.ξ k i ω) (opt.θ k ω) j ∂μ =
                ∫ ω, v ω j * opt.gradL (opt.θ k ω) j ∂μ := by
          intro j _
          let f : Ω → ℝ := fun ω ↦ v ω j
          let g : Ω → ℝ := fun ω ↦ opt.oracle (opt.ξ k i ω) (opt.θ k ω) j
          let g₀ : Ω → ℝ := fun ω ↦ opt.gradL (opt.θ k ω) j
          have hf_m : StronglyMeasurable[ℱ k] f := stronglyMeasurable_coord hv_meas j
          have hf_ae : AEStronglyMeasurable f μ := aestronglyMeasurable_coord hv_ae j
          have hg_ae : AEStronglyMeasurable g μ :=
            aestronglyMeasurable_coord (hS2.oracle_aestronglyMeasurable k i) j
          have hf2 : Integrable (fun ω ↦ f ω ^ 2) μ := integrable_coord_sq hv_ae hv2 j
          have hg2 : Integrable (fun ω ↦ g ω ^ 2) μ :=
            integrable_coord_sq (hS2.oracle_aestronglyMeasurable k i)
              (hS2.oracle_norm_sq_integrable k i) j
          have hg_int : Integrable g μ := integrable_of_integrable_sq hg_ae hg2
          have hfg_int : Integrable (f * g) μ := integrable_mul_of_integrable_sq hf_ae hg_ae hf2 hg2
          have hce1 : μ[f * g | ℱ k] =ᵐ[μ] f * μ[g | ℱ k] :=
            condExp_mul_of_stronglyMeasurable_left hf_m hfg_int hg_int
          have hce2 : μ[g | ℱ k] =ᵐ[μ] g₀ := hS2.oracle_condExp_eq k i j
          have hce3 : μ[f * g | ℱ k] =ᵐ[μ] f * g₀ := by
            filter_upwards [hce1, hce2] with ω h1 h2
            simp only [Pi.mul_apply] at h1 ⊢
            rw [h1, h2]
          calc
            ∫ ω, f ω * g ω ∂μ = ∫ ω, (f * g) ω ∂μ := rfl
            _ = ∫ ω, (μ[f * g | ℱ k]) ω ∂μ := (integral_condExp (hS2.hℱ_le k)).symm
            _ = ∫ ω, (f * g₀) ω ∂μ := integral_congr_ae hce3
            _ = ∫ ω, f ω * g₀ ω ∂μ := rfl
        rw [Finset.sum_congr rfl hcoord, ← integral_finsetSum]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          exact (inner_eq_sum (v ω) (opt.gradL (opt.θ k ω))).symm
        · intro j _
          exact integrable_mul_of_integrable_sq (aestronglyMeasurable_coord hv_ae j)
            (aestronglyMeasurable_coord hgrad_ae j) (integrable_coord_sq hv_ae hv2 j)
            (integrable_coord_sq hgrad_ae (hS2.gradL_norm_sq_integrable k) j)
      · intro j _
        exact integrable_mul_of_integrable_sq (aestronglyMeasurable_coord hv_ae j)
          (aestronglyMeasurable_coord (hS2.oracle_aestronglyMeasurable k i) j)
          (integrable_coord_sq hv_ae hv2 j)
          (integrable_coord_sq (hS2.oracle_aestronglyMeasurable k i)
            (hS2.oracle_norm_sq_integrable k i) j)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hb_ne]
  · intro i _
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact integrable_mul_of_integrable_sq (aestronglyMeasurable_coord hv_ae j)
      (aestronglyMeasurable_coord (hS2.oracle_aestronglyMeasurable k i) j)
      (integrable_coord_sq hv_ae hv2 j)
      (integrable_coord_sq (hS2.oracle_aestronglyMeasurable k i)
        (hS2.oracle_norm_sq_integrable k i) j)

end IntegrabilityHelpers

section LemmaOneAndKey

variable {d b : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (opt : DeepLearningOptimizer d b Ω Ξ) {ℱ : ℕ → MeasurableSpace Ω} {σSq : ℝ}

/-- Unbiasedness of the expected inner product with the mini-batch stochastic gradient
(`iiduka2021.tex`, lines 1022--1031). -/
theorem integral_inner_batchGrad (hS1 : opt.SatisfiesS1)
    (hS2 : opt.SatisfiesS2 μ ℱ σSq) (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, inner ℝ (θ - opt.θ k ω) (batchGrad opt.oracle opt.ξ opt.θ k ω) ∂μ =
      ∫ ω, inner ℝ (θ - opt.θ k ω) (opt.gradL (opt.θ k ω)) ∂μ :=
  integral_inner_eq_of_stronglyMeasurable hS1 hS2 k
    (stronglyMeasurable_const.sub (hS2.θ_measurable k))
    (theta_sub_norm_sq_integrable hS2 k θ)

/-- Appendix Lemma A.1: one-step expected `H_k`-weighted squared-distance
identity for Algorithm 1. -/
theorem lemma_one (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq)
    (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.θ (k + 1) ω - θ) ∂μ =
      ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.θ k ω - θ) ∂μ +
        opt.α ^ 2 * ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ +
        2 * opt.α *
          ((opt.β / gammaTildeSeq opt.γ k) *
              ∫ ω, inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω) ∂μ +
            (betaTilde opt.β / gammaTildeSeq opt.γ k) *
              ∫ ω, inner ℝ (θ - opt.θ k ω) (opt.gradL (opt.θ k ω)) ∂μ) := by
  have hsub_ae := theta_sub_aestronglyMeasurable hS2 k θ
  have hsub2 := theta_sub_norm_sq_integrable hS2 k θ
  have hm_ae : AEStronglyMeasurable (fun ω ↦ opt.prevMomentum k ω) μ :=
    ((hS2.prevMomentum_measurable k).mono (hS2.hℱ_le k)).aestronglyMeasurable
  have hint_m : Integrable (fun ω ↦ inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω)) μ :=
    integrable_inner_of_integrable_norm_sq hsub_ae hm_ae hsub2
      (hS2.prevMomentum_norm_sq_integrable k)
  have hint_g :
      Integrable (fun ω ↦ inner ℝ (θ - opt.θ k ω) (batchGrad opt.oracle opt.ξ opt.θ k ω)) μ :=
    integrable_inner_of_integrable_norm_sq hsub_ae (batchGrad_aestronglyMeasurable hS2 k) hsub2
      (batchGrad_norm_sq_integrable hS2 k)
  have hpt :
      (fun ω ↦ weightedNormSq (opt.precondMatrix k ω) (opt.θ (k + 1) ω - θ)) =
        fun ω ↦
          weightedNormSq (opt.precondMatrix k ω) (opt.θ k ω - θ) +
            opt.α ^ 2 * weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) +
            2 * opt.α *
              ((opt.β / gammaTildeSeq opt.γ k) *
                  inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω) +
                (betaTilde opt.β / gammaTildeSeq opt.γ k) *
                  inner ℝ (θ - opt.θ k ω) (batchGrad opt.oracle opt.ξ opt.θ k ω)) := by
    ext ω
    exact opt.weightedNormSq_theta_succ k ω θ
  rw [hpt, integral_add, integral_add, integral_const_mul, integral_const_mul, integral_add,
    integral_const_mul, integral_const_mul, opt.integral_inner_batchGrad hS1 hS2 k θ]
  · exact hint_m.const_mul _
  · exact hint_g.const_mul _
  · exact hS2.weighted_curr_integrable k θ
  · exact (hS2.weighted_dir_integrable k).const_mul _
  · exact (hS2.weighted_curr_integrable k θ).add ((hS2.weighted_dir_integrable k).const_mul _)
  · exact ((hint_m.const_mul _).add (hint_g.const_mul _)).const_mul _

/-- Auxiliary weighted-distance telescoping sum `Γ_K` from Lemma A.2. -/
noncomputable def gammaTerm (μ : Measure Ω) (K : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    gammaTildeSeq opt.γ k *
      ((∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.θ k ω - θ) ∂μ) -
        ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.θ (k + 1) ω - θ) ∂μ)

/-- Unfolding lemma for `gammaTerm`. -/
theorem gammaTerm_def (μ : Measure Ω) (K : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    opt.gammaTerm μ K θ =
      ∑ k ∈ Finset.Icc 1 K,
        gammaTildeSeq opt.γ k *
          ((∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.θ k ω - θ) ∂μ) -
            ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.θ (k + 1) ω - θ) ∂μ) := by
  unfold gammaTerm
  rfl

/-- Auxiliary preconditioned-direction sum `A_K` from Lemma A.2. -/
noncomputable def aTerm (μ : Measure Ω) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    gammaTildeSeq opt.γ k *
      ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ

/-- Unfolding lemma for `aTerm`. -/
theorem aTerm_def (μ : Measure Ω) (K : ℕ) :
    opt.aTerm μ K =
      ∑ k ∈ Finset.Icc 1 K,
        gammaTildeSeq opt.γ k *
          ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ := by
  unfold aTerm
  rfl

/-- Auxiliary momentum-alignment sum `B_K` from Lemma A.2. -/
noncomputable def bTerm (μ : Measure Ω) (K : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    ∫ ω, inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω) ∂μ

/-- Unfolding lemma for `bTerm`. -/
theorem bTerm_def (μ : Measure Ω) (K : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    opt.bTerm μ K θ =
      ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω) ∂μ := by
  unfold bTerm
  rfl

private theorem single_step_vi_eq (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq)
    (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, inner ℝ (opt.θ k ω - θ) (opt.gradL (opt.θ k ω)) ∂μ =
      (gammaTildeSeq opt.γ k / (2 * opt.α * betaTilde opt.β)) *
          ((∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.θ k ω - θ) ∂μ) -
            ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.θ (k + 1) ω - θ) ∂μ) +
        (opt.α * gammaTildeSeq opt.γ k / (2 * betaTilde opt.β)) *
          ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ +
        (opt.β / betaTilde opt.β) *
          ∫ ω, inner ℝ (θ - opt.θ k ω) (opt.prevMomentum k ω) ∂μ := by
  have hflip :
      ∫ ω, inner ℝ (opt.θ k ω - θ) (opt.gradL (opt.θ k ω)) ∂μ =
        -(∫ ω, inner ℝ (θ - opt.θ k ω) (opt.gradL (opt.θ k ω)) ∂μ) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hneg : opt.θ k ω - θ = -(θ - opt.θ k ω) := by abel
    rw [hneg, inner_neg_left]
  have h1 := opt.lemma_one hS1 hS2 k θ
  have hα : opt.α ≠ 0 := ne_of_gt opt.hα
  have hβ : betaTilde opt.β ≠ 0 := ne_of_gt (betaTilde_pos opt.hβ₁)
  have hγ : gammaTildeSeq opt.γ k ≠ 0 := ne_of_gt (gammaTildeSeq_pos opt.hγ₀ opt.hγ₁ k)
  rw [hflip]
  field_simp [hα, hβ, hγ] at h1 ⊢
  linarith

/-- Appendix Lemma A.2: decomposition of `∑_{k=1}^K V_k(θ)` into `Γ_K`,
`A_K`, and `B_K`. -/
theorem lemma_key (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq)
    (K : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, inner ℝ (opt.θ k ω - θ) (opt.gradL (opt.θ k ω)) ∂μ =
      (1 / (2 * opt.α * betaTilde opt.β)) * opt.gammaTerm μ K θ +
        (opt.α / (2 * betaTilde opt.β)) * opt.aTerm μ K +
        (opt.β / betaTilde opt.β) * opt.bTerm μ K θ := by
  simp_rw [opt.single_step_vi_eq hS1 hS2 _ θ, Finset.sum_add_distrib]
  rw [opt.gammaTerm_def, opt.aTerm_def, opt.bTerm_def, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Section 3 identity: decomposition of the expected variational inequality gap
`V(K, θ)` for `K ≥ 1`. -/
theorem expectedGap_eq_sum (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq)
    {K : ℕ} (hK : 1 ≤ K) (θ : EuclideanSpace ℝ (Fin d)) :
    opt.expectedGap μ K θ =
      (1 / (2 * opt.α * betaTilde opt.β * (K : ℝ))) * opt.gammaTerm μ K θ +
        (opt.α / (2 * betaTilde opt.β * (K : ℝ))) * opt.aTerm μ K +
        (opt.β / (betaTilde opt.β * (K : ℝ))) * opt.bTerm μ K θ := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hα_ne : opt.α ≠ 0 := ne_of_gt opt.hα
  have hβ_ne : betaTilde opt.β ≠ 0 := ne_of_gt (betaTilde_pos opt.hβ₁)
  rw [opt.expectedGap_def, opt.lemma_key hS1 hS2 K θ]
  field_simp [hK_ne, hα_ne, hβ_ne]

end LemmaOneAndKey

section MomentBounds

variable {d b : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (opt : DeepLearningOptimizer d b Ω Ξ) {ℱ : ℕ → MeasurableSpace Ω} {σSq P : ℝ}

omit [IsProbabilityMeasure μ] in
/-- Mini-batch gradient variance bound `𝔼[‖∇L_{B_k}(θ_k) - ∇L(θ_k)‖²] ≤ σ² / b` from `(S2)` and
batch orthogonality `(S3)`. -/
theorem batchGrad_sub_gradL_norm_sq_le (hS1 : opt.SatisfiesS1)
    (hS2 : opt.SatisfiesS2 μ ℱ σSq) (k : ℕ) :
    ∫ ω, ‖batchGrad opt.oracle opt.ξ opt.θ k ω - opt.gradL (opt.θ k ω)‖ ^ 2 ∂μ ≤
      σSq / (b : ℝ) := by
  let δ : Fin b → Ω → EuclideanSpace ℝ (Fin d) :=
    fun i ω ↦ opt.oracle (opt.ξ k i ω) (opt.θ k ω) - opt.gradL (opt.θ k ω)
  have hgrad_ae : AEStronglyMeasurable (fun ω ↦ opt.gradL (opt.θ k ω)) μ :=
    (continuous_gradL_of_S1 hS1).comp_aestronglyMeasurable
      ((hS2.θ_measurable k).mono (hS2.hℱ_le k)).aestronglyMeasurable
  have hδ_ae : ∀ i : Fin b, AEStronglyMeasurable (δ i) μ :=
    fun i ↦ (hS2.oracle_aestronglyMeasurable k i).sub hgrad_ae
  have hδ2 : ∀ i : Fin b, Integrable (fun ω ↦ ‖δ i ω‖ ^ 2) μ := by
    intro i
    refine (((hS2.oracle_norm_sq_integrable k i).const_mul 2).add
      ((hS2.gradL_norm_sq_integrable k).const_mul 2)).mono' ((hδ_ae i).norm.pow 2) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri := norm_sub_le (opt.oracle (opt.ξ k i ω) (opt.θ k ω)) (opt.gradL (opt.θ k ω))
    nlinarith [norm_nonneg (δ i ω),
      sq_nonneg (‖opt.oracle (opt.ξ k i ω) (opt.θ k ω)‖ - ‖opt.gradL (opt.θ k ω)‖)]
  have hinner_int : ∀ i j : Fin b, Integrable (fun ω ↦ inner ℝ (δ i ω) (δ j ω)) μ := by
    intro i j
    refine (((hδ2 i).add (hδ2 j)).div_const 2).mono'
      (Continuous.comp_aestronglyMeasurable₂ continuous_inner (hδ_ae i) (hδ_ae j)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    have hcs := abs_real_inner_le_norm (δ i ω) (δ j ω)
    nlinarith [sq_nonneg (‖δ i ω‖ - ‖δ j ω‖)]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt opt.hb)
  have hdiff :
      (fun ω ↦ ‖batchGrad opt.oracle opt.ξ opt.θ k ω - opt.gradL (opt.θ k ω)‖ ^ 2) =
        fun ω ↦ ((1 : ℝ) / (b : ℝ)) ^ 2 *
          ∑ i : Fin b, ∑ j : Fin b, inner ℝ (δ i ω) (δ j ω) := by
    ext ω
    have hvec : batchGrad opt.oracle opt.ξ opt.θ k ω - opt.gradL (opt.θ k ω) =
        ((1 : ℝ) / (b : ℝ)) • ∑ i : Fin b, δ i ω := by
      have hsum_sub : ∑ i : Fin b, δ i ω =
          (∑ i : Fin b, opt.oracle (opt.ξ k i ω) (opt.θ k ω)) -
            (b : ℝ) • opt.gradL (opt.θ k ω) := by
        simp [δ, Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul ℝ]
      rw [batchGrad_def, hsum_sub, smul_sub, smul_smul]
      have hone : (1 : ℝ) / (b : ℝ) * (b : ℝ) = 1 := by field_simp [hb_ne]
      rw [hone, one_smul]
    rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq,
      sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact inner_sum _ _ _
  rw [hdiff, integral_const_mul, integral_finsetSum]
  · have hrow :
        ∀ i ∈ (Finset.univ : Finset (Fin b)),
          ∫ ω, ∑ j : Fin b, inner ℝ (δ i ω) (δ j ω) ∂μ = ∫ ω, ‖δ i ω‖ ^ 2 ∂μ := by
      intro i _
      rw [integral_finsetSum _ (fun j _ ↦ hinner_int i j),
        Finset.sum_eq_single i]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact real_inner_self_eq_norm_sq (δ i ω)
      · intro j _ hji
        exact hS2.oracle_batch_orth k i j (Ne.symm hji)
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [Finset.sum_congr rfl hrow]
    have hsum_le : ∑ i : Fin b, ∫ ω, ‖δ i ω‖ ^ 2 ∂μ ≤ (b : ℝ) * σSq := by
      calc
        ∑ i : Fin b, ∫ ω, ‖δ i ω‖ ^ 2 ∂μ ≤ ∑ _ : Fin b, σSq :=
          Finset.sum_le_sum fun i _ ↦ hS2.oracle_var_le k i
        _ = (b : ℝ) * σSq := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      ((1 : ℝ) / (b : ℝ)) ^ 2 * ∑ i : Fin b, ∫ ω, ‖δ i ω‖ ^ 2 ∂μ
        ≤ ((1 : ℝ) / (b : ℝ)) ^ 2 * ((b : ℝ) * σSq) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = σSq / (b : ℝ) := by
          field_simp [hb_ne]
  · intro i _
    exact integrable_finsetSum Finset.univ fun j _ ↦ hinner_int i j

/-- Mini-batch gradient second-moment bound `𝔼[‖∇L_{B_k}(θ_k)‖²] ≤ σ² / b + P²`. -/
theorem batchGrad_norm_sq_le (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq)
    (hL1 : opt.SatisfiesL1 μ P) (k : ℕ) :
    ∫ ω, ‖batchGrad opt.oracle opt.ξ opt.θ k ω‖ ^ 2 ∂μ ≤ σSq / (b : ℝ) + P ^ 2 := by
  have hgrad_meas : StronglyMeasurable[ℱ k] (fun ω ↦ opt.gradL (opt.θ k ω)) :=
    (continuous_gradL_of_S1 hS1).comp_stronglyMeasurable (hS2.θ_measurable k)
  have hgrad_ae : AEStronglyMeasurable (fun ω ↦ opt.gradL (opt.θ k ω)) μ :=
    (hgrad_meas.mono (hS2.hℱ_le k)).aestronglyMeasurable
  have hbatch_ae := batchGrad_aestronglyMeasurable hS2 k
  have hbatch2 := batchGrad_norm_sq_integrable hS2 k
  have hgrad2 := hS2.gradL_norm_sq_integrable k
  have hdiff_ae : AEStronglyMeasurable
      (fun ω ↦ batchGrad opt.oracle opt.ξ opt.θ k ω - opt.gradL (opt.θ k ω)) μ :=
    hbatch_ae.sub hgrad_ae
  have hdiff2 : Integrable
      (fun ω ↦ ‖batchGrad opt.oracle opt.ξ opt.θ k ω - opt.gradL (opt.θ k ω)‖ ^ 2) μ := by
    refine ((hbatch2.const_mul 2).add (hgrad2.const_mul 2)).mono' (hdiff_ae.norm.pow 2) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri := norm_sub_le (batchGrad opt.oracle opt.ξ opt.θ k ω) (opt.gradL (opt.θ k ω))
    nlinarith [norm_nonneg (batchGrad opt.oracle opt.ξ opt.θ k ω - opt.gradL (opt.θ k ω)),
      sq_nonneg (‖batchGrad opt.oracle opt.ξ opt.θ k ω‖ - ‖opt.gradL (opt.θ k ω)‖)]
  have hcross_int : Integrable
      (fun ω ↦ inner ℝ (batchGrad opt.oracle opt.ξ opt.θ k ω - opt.gradL (opt.θ k ω))
        (opt.gradL (opt.θ k ω))) μ :=
    integrable_inner_of_integrable_norm_sq hdiff_ae hgrad_ae hdiff2 hgrad2
  have hsplit :
      (fun ω ↦ ‖batchGrad opt.oracle opt.ξ opt.θ k ω‖ ^ 2) =
        fun ω ↦
          ‖batchGrad opt.oracle opt.ξ opt.θ k ω - opt.gradL (opt.θ k ω)‖ ^ 2 +
            2 * inner ℝ (batchGrad opt.oracle opt.ξ opt.θ k ω - opt.gradL (opt.θ k ω))
              (opt.gradL (opt.θ k ω)) +
            ‖opt.gradL (opt.θ k ω)‖ ^ 2 := by
    ext ω
    have heq : batchGrad opt.oracle opt.ξ opt.θ k ω =
        (batchGrad opt.oracle opt.ξ opt.θ k ω - opt.gradL (opt.θ k ω)) +
          opt.gradL (opt.θ k ω) := by abel
    conv_lhs => rw [heq, norm_add_sq_real]
  have hcross_zero :
      ∫ ω, inner ℝ (batchGrad opt.oracle opt.ξ opt.θ k ω - opt.gradL (opt.θ k ω))
        (opt.gradL (opt.θ k ω)) ∂μ = 0 := by
    have hsub :
        (fun ω ↦ inner ℝ (batchGrad opt.oracle opt.ξ opt.θ k ω - opt.gradL (opt.θ k ω))
          (opt.gradL (opt.θ k ω))) =
          fun ω ↦
            inner ℝ (opt.gradL (opt.θ k ω)) (batchGrad opt.oracle opt.ξ opt.θ k ω) -
              inner ℝ (opt.gradL (opt.θ k ω)) (opt.gradL (opt.θ k ω)) := by
      ext ω
      rw [inner_sub_left, real_inner_comm (batchGrad opt.oracle opt.ξ opt.θ k ω)]
    rw [hsub, integral_sub,
      integral_inner_eq_of_stronglyMeasurable hS1 hS2 k hgrad_meas hgrad2, sub_self]
    · exact integrable_inner_of_integrable_norm_sq hgrad_ae hbatch_ae hgrad2 hbatch2
    · exact integrable_inner_of_integrable_norm_sq hgrad_ae hgrad_ae hgrad2 hgrad2
  rw [opt.satisfiesL1_iff] at hL1
  rw [hsplit, integral_add, integral_add, integral_const_mul, hcross_zero]
  · linarith [opt.batchGrad_sub_gradL_norm_sq_le hS1 hS2 k, hL1.2 k]
  · exact hdiff2
  · exact hcross_int.const_mul 2
  · exact hdiff2.add (hcross_int.const_mul 2)
  · exact hgrad2

private theorem m_aestronglyMeasurable_and_bound (hS1 : opt.SatisfiesS1)
    (hS2 : opt.SatisfiesS2 μ ℱ σSq) (hL1 : opt.SatisfiesL1 μ P) (k : ℕ) :
    AEStronglyMeasurable (opt.m k) μ ∧
      Integrable (fun ω ↦ ‖opt.m k ω‖ ^ 2) μ ∧
      ∫ ω, ‖opt.m k ω‖ ^ 2 ∂μ ≤ σSq / (b : ℝ) + P ^ 2 := by
  have hC_nonneg : 0 ≤ σSq / (b : ℝ) + P ^ 2 :=
    add_nonneg (div_nonneg hS2.hσ (Nat.cast_nonneg b)) (sq_nonneg P)
  induction k with
  | zero =>
    have hm0_ae : AEStronglyMeasurable (opt.m 0) μ := by
      have heq : opt.m 0 = fun ω ↦ (1 - opt.β) • batchGrad opt.oracle opt.ξ opt.θ 0 ω := by
        funext ω
        exact opt.m_zero ω
      rw [heq]
      exact (batchGrad_aestronglyMeasurable hS2 0).const_smul (1 - opt.β)
    have hm0_eq :
        (fun ω ↦ ‖opt.m 0 ω‖ ^ 2) =
          fun ω ↦ (1 - opt.β) ^ 2 * ‖batchGrad opt.oracle opt.ξ opt.θ 0 ω‖ ^ 2 := by
      ext ω
      rw [opt.m_zero, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt opt.hβ₁)), mul_pow]
    have hm0_int : Integrable (fun ω ↦ ‖opt.m 0 ω‖ ^ 2) μ := by
      rw [hm0_eq]
      exact (batchGrad_norm_sq_integrable hS2 0).const_mul _
    refine ⟨hm0_ae, hm0_int, ?_⟩
    rw [hm0_eq, integral_const_mul]
    have h1b₀ : 0 ≤ 1 - opt.β := sub_nonneg.mpr (le_of_lt opt.hβ₁)
    have h1b₁ : 1 - opt.β ≤ 1 := sub_le_self 1 opt.hβ₀
    have hsq1 : (1 - opt.β) ^ 2 ≤ 1 := by nlinarith
    calc
      (1 - opt.β) ^ 2 * ∫ ω, ‖batchGrad opt.oracle opt.ξ opt.θ 0 ω‖ ^ 2 ∂μ
        ≤ 1 * (σSq / (b : ℝ) + P ^ 2) :=
          mul_le_mul hsq1 (opt.batchGrad_norm_sq_le hS1 hS2 hL1 0)
            (integral_nonneg fun _ ↦ sq_nonneg _) zero_le_one
      _ = σSq / (b : ℝ) + P ^ 2 := one_mul _
  | succ k ih =>
    rcases ih with ⟨hmk_ae, hmk_int, hmk_le⟩
    have hm1_ae : AEStronglyMeasurable (opt.m (k + 1)) μ := by
      have heq : opt.m (k + 1) =
          fun ω ↦ opt.β • opt.m k ω +
            (1 - opt.β) • batchGrad opt.oracle opt.ξ opt.θ (k + 1) ω := by
        funext ω
        exact opt.m_succ k ω
      rw [heq]
      exact (hmk_ae.const_smul opt.β).add
        ((batchGrad_aestronglyMeasurable hS2 (k + 1)).const_smul (1 - opt.β))
    have hconv : ∀ ω,
        ‖opt.m (k + 1) ω‖ ^ 2 ≤
          opt.β * ‖opt.m k ω‖ ^ 2 +
            (1 - opt.β) * ‖batchGrad opt.oracle opt.ξ opt.θ (k + 1) ω‖ ^ 2 := by
      intro ω
      rw [opt.m_succ]
      exact norm_smul_add_one_sub_sq_le opt.hβ₀ (le_of_lt opt.hβ₁) _ _
    have hrhs_int : Integrable (fun ω ↦
        opt.β * ‖opt.m k ω‖ ^ 2 +
          (1 - opt.β) * ‖batchGrad opt.oracle opt.ξ opt.θ (k + 1) ω‖ ^ 2) μ :=
      (hmk_int.const_mul _).add ((batchGrad_norm_sq_integrable hS2 (k + 1)).const_mul _)
    have hm1_int : Integrable (fun ω ↦ ‖opt.m (k + 1) ω‖ ^ 2) μ := by
      refine hrhs_int.mono' (hm1_ae.norm.pow 2) ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hconv ω
    refine ⟨hm1_ae, hm1_int, ?_⟩
    have hmono :
        ∫ ω, ‖opt.m (k + 1) ω‖ ^ 2 ∂μ ≤
          ∫ ω, (opt.β * ‖opt.m k ω‖ ^ 2 +
            (1 - opt.β) * ‖batchGrad opt.oracle opt.ξ opt.θ (k + 1) ω‖ ^ 2) ∂μ :=
      integral_mono hm1_int hrhs_int hconv
    rw [integral_add (hmk_int.const_mul _)
      ((batchGrad_norm_sq_integrable hS2 (k + 1)).const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    have hstep1 : opt.β * ∫ ω, ‖opt.m k ω‖ ^ 2 ∂μ ≤ opt.β * (σSq / (b : ℝ) + P ^ 2) :=
      mul_le_mul_of_nonneg_left hmk_le opt.hβ₀
    have hstep2 :
        (1 - opt.β) * ∫ ω, ‖batchGrad opt.oracle opt.ξ opt.θ (k + 1) ω‖ ^ 2 ∂μ ≤
          (1 - opt.β) * (σSq / (b : ℝ) + P ^ 2) :=
      mul_le_mul_of_nonneg_left (opt.batchGrad_norm_sq_le hS1 hS2 hL1 (k + 1))
        (sub_nonneg.mpr (le_of_lt opt.hβ₁))
    linarith

/-- Appendix Lemma A.3, part 1: uniform bound `𝔼[‖m_k‖²] ≤ σ² / b + P²`
on the first-moment buffer. -/
theorem lemma_bdd_momentum (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq)
    (hL1 : opt.SatisfiesL1 μ P) (k : ℕ) :
    ∫ ω, ‖opt.m k ω‖ ^ 2 ∂μ ≤ σSq / (b : ℝ) + P ^ 2 :=
  (opt.m_aestronglyMeasurable_and_bound hS1 hS2 hL1 k).2.2

omit [MeasurableSpace Ω] in
private theorem hDiag_ge_zero (hA1 : opt.SatisfiesA1) (k : ℕ) (ω : Ω) (i : Fin d) :
    opt.hDiag 0 ω i ≤ opt.hDiag k ω i := by
  rw [opt.satisfiesA1_iff] at hA1
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans ih (hA1 k ω i)

/-- Appendix Lemma A.3, part 2: uniform bound
`𝔼[‖d_k‖_{H_k}²] ≤ (1 / ((1 - γ)² h_0^*)) (σ² / b + P²)` given a uniform positive lower bound
`h_0^* ≤ h_{0,i}`. -/
theorem lemma_bdd_dir (hS1 : opt.SatisfiesS1) (hS2 : opt.SatisfiesS2 μ ℱ σSq)
    (hA1 : opt.SatisfiesA1) (hL1 : opt.SatisfiesL1 μ P) {h0Star : ℝ}
    (hh0_pos : 0 < h0Star) (hh0 : ∀ ω i, h0Star ≤ opt.hDiag 0 ω i) (k : ℕ) :
    ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ ≤
      (1 / ((1 - opt.γ) ^ 2 * h0Star)) * (σSq / (b : ℝ) + P ^ 2) := by
  have hm_int := (opt.m_aestronglyMeasurable_and_bound hS1 hS2 hL1 k).2.1
  have hm_le := opt.lemma_bdd_momentum hS1 hS2 hL1 k
  have hgt_pos : 0 < 1 - opt.γ := sub_pos.mpr opt.hγ₁
  have hgt_le : 1 - opt.γ ≤ 1 - opt.γ ^ (k + 1) := by
    simpa [gammaTilde_def, gammaTildeSeq_def] using
      gammaTilde_le_gammaTildeSeq opt.hγ₀ (le_of_lt opt.hγ₁) k
  have hpt : ∀ ω,
      weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ≤
        (1 / ((1 - opt.γ) ^ 2 * h0Star)) * ‖opt.m k ω‖ ^ 2 := by
    intro ω
    rw [opt.precondMatrix_def, weightedNormSq_diagonal]
    have hsum1 :
        ∑ i : Fin d, opt.hDiag k ω i * (opt.dir k ω i) ^ 2 ≤
          (1 / h0Star) * ‖opt.mHat k ω‖ ^ 2 := by
      rw [norm_sq_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [opt.dir_apply]
      have hpos : opt.hDiag k ω i ≠ 0 := ne_of_gt (opt.hDiag_pos k ω i)
      have hterm :
          opt.hDiag k ω i * (-(opt.mHat k ω i) / opt.hDiag k ω i) ^ 2 =
            (opt.mHat k ω i) ^ 2 / opt.hDiag k ω i := by
        field_simp [hpos]
      rw [hterm, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hh0_pos
        (le_trans (hh0 ω i) (opt.hDiag_ge_zero hA1 k ω i))
    have hmHat_sq :
        ‖opt.mHat k ω‖ ^ 2 ≤ (1 / (1 - opt.γ) ^ 2) * ‖opt.m k ω‖ ^ 2 := by
      rw [opt.mHat_eq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_trans (le_of_lt hgt_pos) hgt_le)), mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hinv : (1 - opt.γ ^ (k + 1))⁻¹ ≤ (1 - opt.γ)⁻¹ :=
        inv_anti₀ hgt_pos hgt_le
      have hinv_sq : ((1 - opt.γ ^ (k + 1))⁻¹) ^ 2 ≤ ((1 - opt.γ)⁻¹) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (inv_nonneg.mpr (le_trans (le_of_lt hgt_pos) hgt_le)),
            abs_of_nonneg (inv_nonneg.mpr (le_of_lt hgt_pos))]
          exact hinv)
      simpa [one_div, inv_pow] using hinv_sq
    have hconst : (1 / h0Star) * (1 / (1 - opt.γ) ^ 2) = 1 / ((1 - opt.γ) ^ 2 * h0Star) := by
      rw [one_div_mul_one_div, mul_comm]
    calc
      ∑ i : Fin d, opt.hDiag k ω i * (opt.dir k ω i) ^ 2
        ≤ (1 / h0Star) * ‖opt.mHat k ω‖ ^ 2 := hsum1
      _ ≤ (1 / h0Star) * ((1 / (1 - opt.γ) ^ 2) * ‖opt.m k ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmHat_sq (one_div_nonneg.mpr (le_of_lt hh0_pos))
      _ = (1 / ((1 - opt.γ) ^ 2 * h0Star)) * ‖opt.m k ω‖ ^ 2 := by
          rw [← mul_assoc, hconst]
  have hmono :
      ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ ≤
        ∫ ω, (1 / ((1 - opt.γ) ^ 2 * h0Star)) * ‖opt.m k ω‖ ^ 2 ∂μ :=
    integral_mono (hS2.weighted_dir_integrable k) (hm_int.const_mul _) hpt
  rw [integral_const_mul] at hmono
  have hc_nonneg : 0 ≤ 1 / ((1 - opt.γ) ^ 2 * h0Star) :=
    one_div_nonneg.mpr (mul_nonneg (sq_nonneg _) (le_of_lt hh0_pos))
  exact le_trans hmono (mul_le_mul_of_nonneg_left hm_le hc_nonneg)

/-- Appendix Lemma A.3, part 2 specialized to deterministic initial diagonal
`hDiag 0 ω = h0` with `h_0^* = h0Min h0`. -/
theorem lemma_bdd_dir_of_init [NeZero d] (hS1 : opt.SatisfiesS1)
    (hS2 : opt.SatisfiesS2 μ ℱ σSq) (hA1 : opt.SatisfiesA1) (hL1 : opt.SatisfiesL1 μ P)
    (h0 : Fin d → ℝ) (hh0_pos : ∀ i, 0 < h0 i) (hh0_eq : ∀ ω, opt.hDiag 0 ω = h0) (k : ℕ) :
    ∫ ω, weightedNormSq (opt.precondMatrix k ω) (opt.dir k ω) ∂μ ≤
      (1 / ((1 - opt.γ) ^ 2 * h0Min h0)) * (σSq / (b : ℝ) + P ^ 2) :=
  opt.lemma_bdd_dir hS1 hS2 hA1 hL1 (h0Min_pos hh0_pos)
    (fun ω i ↦ by rw [hh0_eq ω]; exact h0Min_le h0 i) k

end MomentBounds

end DeepLearningOptimizer

end Papers.arxiv_2112_07163
