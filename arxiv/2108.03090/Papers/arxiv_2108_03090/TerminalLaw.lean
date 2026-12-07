module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wiebke Bartolomaeus, Youness Boutaib,
   Sandra Nestler, Holger Rauhut, "Path classification by stochastic linear recurrent neural
   networks", arXiv:2108.03090 (v2), https://arxiv.org/abs/2108.03090, DOI:
   https://doi.org/10.1186/s13662-022-03686-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03090.Setup
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Terminal Gaussian Law, Binary Risks, and Exact Expected Loss Formula

Formalization of the terminal mean `rnnMean`, terminal covariance `rnnCov`, multivariate Gaussian
terminal law `hasLaw_rnnState_terminal`, affine readout Gaussian law `hasLaw_inner_rnnState_add`,
binary classification losses/risks, and exact Gaussian CDF formula (`Proposition 3.4`)
from Bartolomaeus, Boutaib, Nestler, and Rauhut, *Path classification by stochastic linear
recurrent neural networks* (`arXiv:2108.03090v2`).

## Main declarations

* `Papers.arxiv_2108_03090.rnnMean`, `rnnCov`, `isSymm_rnnCov`, `posSemidef_rnnCov`,
  `hasLaw_rnnState_terminal`, `hasLaw_inner_rnnState_add`.
* `Papers.arxiv_2108_03090.hyperplaneClassifier`, `globalClassifierOfState`,
  `globalClassifier`, `binaryLoss`, `stochasticLoss`, `generalizationRisk`, `empiricalRisk`,
  `estimationError`, `approximationError`, `risk_decomposition`, `standardGaussianCDF`,
  `ker_rnnCov_iff_quad_eq_zero`, `stochasticLoss_globalClassifier_eq`,
  `stochasticLoss_globalClassifier_pos_of_posDef`,
  `empiricalRisk_globalClassifier_pos_of_posDef`, `stochasticLoss_globalClassifier_of_mem_ker`,
  `noiseMatrixOfOrthogonal`, `posDef_rnnCov_of_noiseMatrixOfOrthogonal`.

## Source correspondence

* `arXiv:2108.03090`
  `Path-classification-by-stochastic-linear-recurrent-neural-networks.tex`
  (`arXiv:2108.03090v2`), Sections 2.2–2.3, 3.1, 3.2 (`Proposition 3.4`), and 5.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix RealInnerProductSpace

namespace Papers.arxiv_2108_03090

/-! ### 3. Terminal Mean, Covariance, and Gaussian Law -/

section TerminalLaw

private def expMat' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (s • A)

private def expMatMul' {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (s : ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  expMat' (W - 1) s * Sigma

private lemma continuous_expMat' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (expMat' A) := by
  open scoped Matrix.Norms.L2Operator in exact (differentiable_exp_smul_const ℝ A).continuous

private lemma continuous_expMatMul' {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (T : ℝ) (i : Fin n) (k : Fin d) :
    Continuous (fun s : ℝ ↦ expMatMul' W Sigma (T - s) i k) := by
  have h1 : Continuous (fun s : ℝ ↦ expMat' (W - 1) (T - s)) :=
    (continuous_expMat' (W - 1)).comp (continuous_const.sub continuous_id)
  simp_rw [expMatMul', Matrix.mul_apply]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp h1)).mul continuous_const

private lemma integral_Ioc_nnvolume_coe' {a b : ℝ≥0} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ s in Set.Ioc a b, f (s : ℝ) ∂nnvolume) = ∫ s in (a : ℝ)..(b : ℝ), f s := by
  have hind : (Set.Ioc a b).indicator (fun s : ℝ≥0 ↦ f (s : ℝ)) =
      fun s : ℝ≥0 ↦ (Set.Ioc (a : ℝ) (b : ℝ)).indicator f (s : ℝ) := by
    ext s; have hs' : (s : ℝ) ∈ Set.Ioc (a : ℝ) (b : ℝ) ↔ s ∈ Set.Ioc a b := by simp
    by_cases hs : s ∈ Set.Ioc a b <;> simp [hs, hs']
  rw [← integral_indicator measurableSet_Ioc, hind,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map, map_coe_nnvolume,
    setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (fun s (hx : s ∈ Set.Ioc (a : ℝ) (b : ℝ)) ↦
      a.coe_nonneg.trans hx.1.le),
    intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]

private lemma comap_volume_restrict_Ioc_eq_timeMeasure' (T : ℝ≥0) :
    (volume.restrict (Set.Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ) = timeMeasure T :=
  (NNReal.comap_volume_restrict_Ioc T).trans (timeMeasure_def T).symm

private lemma ae_le_timeMeasure' (T : ℝ≥0) : ∀ᵐ s : ℝ≥0 ∂(timeMeasure T), s ≤ T := by
  rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2

private lemma brownianIntegrable_of_continuous' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {f : ℝ≥0 → ℝ} (hf : Continuous f) : BrownianIntegrable ℱ P (fun t (_ : Ω) ↦ f t) := by
  refine ⟨hf.measurable.stronglyMeasurable.comp_measurable ℱ.measurable_fst_predictable,
    fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  rw [comap_volume_restrict_Ioc_eq_timeMeasure' T]
  exact MemLp.of_bound
    ((hf.measurable.stronglyMeasurable.comp_measurable
      ℱ.measurable_fst_predictable).mono ℱ.predictable_le_prod).aestronglyMeasurable
    C ((Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_le_timeMeasure' T)).mono
      fun p hp ↦ hC p.1 ⟨bot_le, hp⟩)

private lemma brownianIntegrable_finsetSum' {κ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (s : Finset κ) {H : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ k ∈ s, BrownianIntegrable ℱ P (H k)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s, H k t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  | insert a s ha ih =>
    rw [show (fun t ω ↦ ∑ k ∈ insert a s, H k t ω) = H a + fun t ω ↦ ∑ k ∈ s, H k t ω by
      ext t ω; simp [Finset.sum_insert ha]]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk))

private lemma itoIntegral_finsetSum' {κ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s : Finset κ) {H : κ → ℝ≥0 → Ω → ℝ} (hH : ∀ k ∈ s, BrownianIntegrable ℱ P (H k)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s, H k t ω) ∧
      hW.itoIntegral (fun t ω ↦ ∑ k ∈ s, H k t ω) ≡ᵐ[P]
        fun t ω ↦ ∑ k ∈ s, hW.itoIntegral (H k) t ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨brownianIntegrable_finsetSum' s hH, ?_⟩
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : ℝ≥0 → Ω → ℝ) = fun _ _ ↦ 0 := rfl
    exact (hW.itoIntegral_zero_indist hc).mono fun ω hω t ↦ by rw [← h0]; exact hω t
  | insert a s ha ih =>
    have hbi_s := brownianIntegrable_finsetSum' s fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)
    rw [show (fun t ω ↦ ∑ k ∈ insert a s, H k t ω) = H a + fun t ω ↦ ∑ k ∈ s, H k t ω by
      ext t ω; simp [Finset.sum_insert ha]]
    filter_upwards [hW.itoIntegral_add_indist hc (hH a (Finset.mem_insert_self a s)) hbi_s,
      ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)] with ω h1 h2 t
    simp only [Pi.add_apply] at h1; rw [h1 t, h2 t, Finset.sum_insert ha]

/-- Deterministic terminal mean vector
$\nu_{x, u} = \int_0^T e^{(W - I)(T - s)} u(x(s))\,\mathrm{d}s$. -/
def rnnMean {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (T : ℝ) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    ∫ s in (0 : ℝ)..T,
      (NormedSpace.exp ((T - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i

/-- Definitional unfolding lemma for `rnnMean`. -/
theorem rnnMean_def {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (T : ℝ) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    rnnMean W u T x = WithLp.toLp 2 fun i ↦
      ∫ s in (0 : ℝ)..T,
        (NormedSpace.exp ((T - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i := rfl

@[simp] theorem rnnMean_apply {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) (T : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (i : Fin n) :
    (rnnMean W u T x).ofLp i =
      ∫ s in (0 : ℝ)..T,
        (NormedSpace.exp ((T - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i := rfl

/-- Deterministic terminal covariance matrix
$A = \int_0^T e^{(W - I)(T - s)} \Sigma \Sigma^\top (e^{(W - I)(T - s)})^\top\,\mathrm{d}s$. -/
def rnnCov {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (T : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..T,
    ((NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ) * Sigma * Sigmaᵀ *
      (NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j

/-- Definitional unfolding lemma for `rnnCov`. -/
theorem rnnCov_def {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (T : ℝ) :
    rnnCov W Sigma T = Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..T,
      ((NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ) * Sigma * Sigmaᵀ *
        (NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j := rfl

@[simp] theorem rnnCov_apply {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (T : ℝ) (i j : Fin n) :
    rnnCov W Sigma T i j = ∫ s in (0 : ℝ)..T,
      ((NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ) * Sigma * Sigmaᵀ *
        (NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j := rfl

private lemma rnnCovIntegrand_eq {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (T s : ℝ) (i j : Fin n) :
    ((NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ) * Sigma * Sigmaᵀ *
      (NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j =
    ∑ k : Fin d, expMatMul' W Sigma (T - s) i k * expMatMul' W Sigma (T - s) j k := by
  have hmul : (NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ) * Sigma * Sigmaᵀ *
      (NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ)ᵀ =
      expMatMul' W Sigma (T - s) * (expMatMul' W Sigma (T - s))ᵀ := by
    simp [expMatMul', expMat', Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmul, Matrix.mul_apply]; simp [Matrix.transpose_apply]

private lemma continuous_rnnCovIntegrand {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (T : ℝ) (i j : Fin n) :
    Continuous (fun s : ℝ ↦
      ((NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ) * Sigma * Sigmaᵀ *
        (NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j) := by
  simp_rw [rnnCovIntegrand_eq]
  exact continuous_finsetSum Finset.univ fun k _ ↦
    (continuous_expMatMul' W Sigma T i k).mul (continuous_expMatMul' W Sigma T j k)

private lemma dotProduct_rnnCov_mulVec_eq {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (T : ℝ) (ξ : Fin n → ℝ) :
    ξ ⬝ᵥ rnnCov W Sigma T *ᵥ ξ =
      ∫ s in (0 : ℝ)..T, ∑ k : Fin d,
        (∑ i : Fin n, ξ i * expMatMul' W Sigma (T - s) i k) ^ 2 := by
  let F : ℝ → Fin n → Fin n → ℝ := fun s i j ↦
    ((NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ) * Sigma * Sigmaᵀ *
      (NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ)ᵀ) i j
  have hF_cont (i j : Fin n) : Continuous (fun s ↦ F s i j) :=
    continuous_rnnCovIntegrand W Sigma T i j
  have hsum_ij : (∑ i : Fin n, ∑ j : Fin n, ξ i * (∫ s in (0 : ℝ)..T, F s i j) * ξ j) =
      ∫ s in (0 : ℝ)..T, ∑ i : Fin n, ∑ j : Fin n, ξ i * F s i j * ξ j := by
    have h1 (i j : Fin n) : ξ i * (∫ s in (0 : ℝ)..T, F s i j) * ξ j =
        ∫ s in (0 : ℝ)..T, ξ i * F s i j * ξ j := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
    have h2 (i : Fin n) : (∑ j : Fin n, ∫ s in (0 : ℝ)..T, ξ i * F s i j * ξ j) =
        ∫ s in (0 : ℝ)..T, ∑ j : Fin n, ξ i * F s i j * ξ j :=
      (intervalIntegral.integral_finsetSum fun j _ ↦
        (((continuous_const (y := ξ i)).mul (hF_cont i j)).mul
          continuous_const).intervalIntegrable 0 T).symm
    simp_rw [h1, h2]
    exact (intervalIntegral.integral_finsetSum fun i _ ↦
      (continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_const (y := ξ i)).mul (hF_cont i j)).mul
          continuous_const).intervalIntegrable 0 T).symm
  have hdot : ξ ⬝ᵥ rnnCov W Sigma T *ᵥ ξ =
      ∑ i : Fin n, ∑ j : Fin n, ξ i * (∫ s in (0 : ℝ)..T, F s i j) * ξ j := by
    simp only [dotProduct, Matrix.mulVec, rnnCov, Matrix.of_apply, F, Finset.mul_sum, mul_assoc]
  rw [hdot, hsum_ij]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hFs : ∀ i j, F s i j = ∑ k : Fin d, expMatMul' W Sigma (T - s) i k *
      expMatMul' W Sigma (T - s) j k := rnnCovIntegrand_eq W Sigma T s
  simp_rw [hFs, sq, Finset.mul_sum, Finset.sum_mul]
  rw [show (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d,
        ξ i * (expMatMul' W Sigma (T - s) i k * expMatMul' W Sigma (T - s) j k) * ξ j) =
      ∑ i : Fin n, ∑ k : Fin d, ∑ j : Fin n,
        (ξ i * expMatMul' W Sigma (T - s) i k) * (ξ j * expMatMul' W Sigma (T - s) j k) from
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact Finset.sum_comm

/-- The terminal covariance matrix `rnnCov W Sigma T` is symmetric for every `T : ℝ`. -/
theorem isSymm_rnnCov {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (T : ℝ) : (rnnCov W Sigma T).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ intervalIntegral.integral_congr fun s _ ↦ ?_
  simp_rw [rnnCovIntegrand_eq, mul_comm]

/-- The terminal covariance matrix `rnnCov W Sigma T` is positive semidefinite for every `0 ≤ T`. -/
theorem posSemidef_rnnCov {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) {T : ℝ} (hT : 0 ≤ T) : (rnnCov W Sigma T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_rnnCov W Sigma T) fun ξ ↦ ?_
  rw [star_trivial, dotProduct_rnnCov_mulVec_eq]
  exact intervalIntegral.integral_nonneg hT fun s _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- Terminal Gaussian distribution theorem: for `0 ≤ T`, the terminal state
`rnnState W u Sigma hB T x ⟨T, hT⟩` has multivariate Gaussian distribution
`multivariateGaussian (rnnMean W u T x) (rnnCov W Sigma T)`. -/
theorem hasLaw_rnnState_terminal {n r d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {T : ℝ} (hT : 0 ≤ T) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    HasLaw (rnnState W u Sigma hB T x ⟨T, hT⟩)
      (multivariateGaussian (rnnMean W u T x) (rnnCov W Sigma T)) P := by
  have := hB.isProbabilityMeasure
  let tT : ℝ≥0 := ⟨T, hT⟩
  let h_ik (i : Fin n) (k : Fin d) (s : ℝ≥0) : ℝ := expMatMul' W Sigma (T - s) i k
  let H_ik (i : Fin n) (k : Fin d) (s : ℝ≥0) (_ : Ω) : ℝ := h_ik i k s
  have hHik_bi (i : Fin n) (k : Fin d) : BrownianIntegrable ℱ P (H_ik i k) :=
    brownianIntegrable_of_continuous'
      ((continuous_expMatMul' W Sigma T i k).comp NNReal.continuous_coe)
  let Y : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun i ↦
    (rnnMean W u T x).ofLp i +
      ∑ k : Fin d, (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_ik i k) tT ω
  have hXY : rnnState W u Sigma hB T x ⟨T, hT⟩ =ᵐ[P] Y := by
    have htT : (tT : ℝ) = T := rfl
    filter_upwards [rnnState_ae_eq W u Sigma hB hB_cont T x tT] with ω hω
    rw [hω]; dsimp only [Y, rnnMean]; rw [htT]; rfl
  have hY_meas : Measurable Y := by
    refine Continuous.measurable (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ) |>.comp ?_
    refine measurable_pi_iff.mpr fun i ↦ measurable_const.add ?_
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    exact (((hB.coord_isFilteredPreBrownianReal k).isStronglyPredictable_itoIntegral
      (hB_cont k) (hHik_bi i k)).stronglyAdapted tT).mono (ℱ.le tT) |>.measurable
  have hY_law : HasLaw Y (multivariateGaussian (rnnMean W u T x) (rnnCov W Sigma T)) P := by
    refine ⟨hY_meas.aemeasurable, Measure.ext_of_charFun (funext fun ξ ↦ ?_)⟩
    have hcont_char : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp ((⟪y, ξ⟫ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
          continuous_const)
    rw [charFun_multivariateGaussian (posSemidef_rnnCov W Sigma hT) ξ,
      charFun_apply, integral_map hY_meas.aemeasurable hcont_char.aestronglyMeasurable]
    let H_ξ (k : Fin d) (s : ℝ≥0) (_ : Ω) : ℝ := ∑ i : Fin n, ξ.ofLp i * h_ik i k s
    have hHξ_bi (k : Fin d) : BrownianIntegrable ℱ P (H_ξ k) :=
      brownianIntegrable_finsetSum' Finset.univ fun i _ ↦ (hHik_bi i k).const_mul (ξ.ofLp i)
    have hinner_ae : (fun ω ↦ ⟪Y ω, ξ⟫) =ᵐ[P] fun ω ↦
        ⟪rnnMean W u T x, ξ⟫ + multiLocalItoIntegral hB H_ξ tT ω := by
      have hk_ae (k : Fin d) :
          (fun ω ↦ ∑ i : Fin n, ξ.ofLp i *
            (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_ik i k) tT ω) =ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_ξ k) tT := by
        obtain ⟨_, hsum⟩ := itoIntegral_finsetSum' (hB.coord_isFilteredPreBrownianReal k)
          (hB_cont k) Finset.univ fun i _ ↦ (hHik_bi i k).const_mul (ξ.ofLp i)
        have hmul (i : Fin n) := (hB.coord_isFilteredPreBrownianReal k).itoIntegral_const_mul_indist
          (hB_cont k) (hHik_bi i k) (ξ.ofLp i)
        filter_upwards [hsum.ae_eq_eval tT, ae_all_iff.mpr hmul] with ω hs hm
        change ∑ i : Fin n, ξ.ofLp i *
          (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_ik i k) tT ω =
          (hB.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω' ↦ ∑ i : Fin n, ξ.ofLp i * H_ik i k s ω') tT ω
        rw [hs]; exact Finset.sum_congr rfl fun i _ ↦ (hm i tT).symm
      have hloc_eq :=
        (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hB_cont hHξ_bi).ae_eq_eval tT
      filter_upwards [ae_all_iff.mpr hk_ae, hloc_eq] with ω hω hloc
      rw [multiLocalItoIntegral_apply, indepMultiIto_apply] at hloc
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Y,
        mul_add, Finset.sum_add_distrib]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      calc ∑ k : Fin d, ∑ i : Fin n,
              ξ.ofLp i * (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_ik i k) tT ω
          = ∑ k : Fin d, (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_ξ k) tT ω :=
            Finset.sum_congr rfl fun k _ ↦ hω k
        _ = multiLocalItoIntegral hB H_ξ tT ω := by rw [multiLocalItoIntegral_apply, ← hloc]
    let Q : ℝ := ξ.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ξ.ofLp
    have hQV (ω : Ω) : multiItoQuadVar H_ξ tT ω = Q := by
      simp only [multiItoQuadVar_apply, itoQuadVar_apply, H_ξ, h_ik]
      have hk_int (k : Fin d) :
          (∫ s in Set.Ioc 0 tT, (∑ i : Fin n, ξ.ofLp i * expMatMul' W Sigma (T - s) i k) ^ 2
            ∂nnvolume) =
          ∫ s in (0 : ℝ)..T, (∑ i : Fin n, ξ.ofLp i * expMatMul' W Sigma (T - s) i k) ^ 2 :=
        integral_Ioc_nnvolume_coe' (zero_le : (0 : ℝ≥0) ≤ tT)
          (fun s ↦ (∑ i : Fin n, ξ.ofLp i * expMatMul' W Sigma (T - s) i k) ^ 2)
      simp_rw [hk_int]
      rw [← intervalIntegral.integral_finsetSum
        (f := fun k s ↦ (∑ i : Fin n, ξ.ofLp i * expMatMul' W Sigma (T - s) i k) ^ 2)
        fun k _ ↦ ((continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_const : Continuous (fun _ : ℝ ↦ ξ.ofLp i)).mul
            (continuous_expMatMul' W Sigma T i k)).pow 2).intervalIntegrable 0 T]
      exact (dotProduct_rnnCov_mulVec_eq W Sigma T ξ.ofLp).symm
    have hexp_one := (hB.integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one hB_cont
      (fun k ↦ (hHξ_bi k).locallyBrownianIntegrable) tT (M := Q)
      (.of_forall fun ω ↦ (hQV ω).le) 1).2
    have hrew_int : (fun ω ↦ Complex.exp ((⟪Y ω, ξ⟫ : ℂ) * Complex.I)) =ᵐ[P] fun ω ↦
        Complex.exp ((⟪ξ, rnnMean W u T x⟫ : ℂ) * Complex.I - (Q : ℂ) / 2) *
          Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (multiLocalItoIntegral hB H_ξ tT ω : ℂ) +
            ((1 : ℝ) : ℂ) ^ 2 / 2 * (multiItoQuadVar H_ξ tT ω : ℂ)) := by
      filter_upwards [hinner_ae] with ω hω
      rw [hω, hQV ω,
        ← Complex.exp_add ((⟪ξ, rnnMean W u T x⟫ : ℂ) * Complex.I - (Q : ℂ) / 2)]
      congr 1; simp only [Complex.ofReal_add, Complex.ofReal_one, one_pow, real_inner_comm]; ring
    rw [integral_congr_ae hrew_int, integral_const_mul, hexp_one, mul_one]
  exact hY_law.congr hXY

/-- Affine Gaussian law of the linear readout
`ω_p ↦ ⟪rnnState W u Sigma hB T x ⟨T, hT⟩ ω_p, ω⟫ + b` at terminal horizon `0 ≤ T`. -/
theorem hasLaw_inner_rnnState_add {n r d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)))
    (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    HasLaw (fun ω_p ↦ ⟪rnnState W u Sigma hB T x ⟨T, hT⟩ ω_p, ω⟫ + b)
      (gaussianReal (⟪rnnMean W u T x, ω⟫ + b)
        (ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp).toNNReal) P := by
  have hterm := hasLaw_rnnState_terminal W u Sigma hB hB_cont hT x
  let L : Matrix Unit (Fin n) ℝ := Matrix.of fun _ i ↦ ω.ofLp i
  let c : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ ↦ b
  let g₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ Unit := fun y ↦ L.toEuclideanLin y + c
  have hg₁_cont : Continuous g₁ :=
    (LinearMap.continuous_of_finiteDimensional L.toEuclideanLin).add continuous_const
  have haff : (multivariateGaussian (rnnMean W u T x) (rnnCov W Sigma T)).map g₁ =
      multivariateGaussian (g₁ (rnnMean W u T x)) (L * rnnCov W Sigma T * Lᵀ) :=
    TauCeti.Probability.map_affine_multivariateGaussian (rnnMean W u T x)
      (posSemidef_rnnCov W Sigma hT) L c
  have hS_aff : (L * rnnCov W Sigma T * Lᵀ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsSymm.ext fun _ _ ↦ rfl) fun z ↦ ?_
    have hquad : star z ⬝ᵥ (L * rnnCov W Sigma T * Lᵀ) *ᵥ z =
        (Lᵀ *ᵥ z) ⬝ᵥ rnnCov W Sigma T *ᵥ (Lᵀ *ᵥ z) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad]; simpa using (posSemidef_rnnCov W Sigma hT).dotProduct_mulVec_nonneg (Lᵀ *ᵥ z)
  have heval : MeasurePreserving (fun z : EuclideanSpace ℝ Unit ↦ z ())
      (multivariateGaussian (g₁ (rnnMean W u T x)) (L * rnnCov W Sigma T * Lᵀ))
      (gaussianReal ((g₁ (rnnMean W u T x)) ())
        ((L * rnnCov W Sigma T * Lᵀ) () ()).toNNReal) :=
    measurePreserving_eval_multivariateGaussian hS_aff (i := ())
  have hg₂_meas : Measurable (fun z : EuclideanSpace ℝ Unit ↦ z ()) :=
    ((continuous_apply ()).comp (PiLp.continuous_ofLp 2 fun _ : Unit ↦ ℝ)).measurable
  have hcomp : HasLaw (fun ω_p ↦ g₁ (rnnState W u Sigma hB T x ⟨T, hT⟩ ω_p) ())
      (gaussianReal (g₁ (rnnMean W u T x) ())
        ((L * rnnCov W Sigma T * Lᵀ) () ()).toNNReal) P := by
    refine ⟨hg₂_meas.comp_aemeasurable (hg₁_cont.measurable.comp_aemeasurable hterm.aemeasurable),
      ?_⟩
    have h1 : P.map (g₁ ∘ rnnState W u Sigma hB T x ⟨T, hT⟩) =
        multivariateGaussian (g₁ (rnnMean W u T x)) (L * rnnCov W Sigma T * Lᵀ) := by
      rw [← AEMeasurable.map_map_of_aemeasurable
        hg₁_cont.measurable.aemeasurable hterm.aemeasurable, hterm.map_eq, haff]
    rw [show (fun ω_p ↦ g₁ (rnnState W u Sigma hB T x ⟨T, hT⟩ ω_p) ()) =
        (fun z : EuclideanSpace ℝ Unit ↦ z ()) ∘
          (g₁ ∘ rnnState W u Sigma hB T x ⟨T, hT⟩) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hg₂_meas.aemeasurable
        (hg₁_cont.measurable.comp_aemeasurable hterm.aemeasurable), h1]
    exact heval.map_eq
  have hfn_eq : (fun ω_p ↦ g₁ (rnnState W u Sigma hB T x ⟨T, hT⟩ ω_p) ()) =
      fun ω_p ↦ ⟪rnnState W u Sigma hB T x ⟨T, hT⟩ ω_p, ω⟫ + b := by
    ext ω_p; simp [g₁, L, c, Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct,
      PiLp.inner_apply]
  have hmean_eq : g₁ (rnnMean W u T x) () = ⟪rnnMean W u T x, ω⟫ + b := by
    simp [g₁, L, c, Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct,
      PiLp.inner_apply]
  have hcov_eq : (L * rnnCov W Sigma T * Lᵀ) () () = ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp := by
    simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.IsSymm.apply (isSymm_rnnCov W Sigma T) i j]; ring
  rwa [hfn_eq, hmean_eq, hcov_eq] at hcomp

end TerminalLaw

/-! ### 4. Hyperplane & Global Classifiers, Losses, Risks, and Proposition 3.4 -/

section ClassifiersAndRisks

/-- Binary hyperplane classifier `h_{ω, b}(y) = sign(⟪y, ω⟫ + b)` with `sign(0) = 1`. -/
def hyperplaneClassifier {n : ℕ} (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ := if 0 ≤ ⟪y, ω⟫ + b then 1 else -1

/-- Definitional unfolding lemma for `hyperplaneClassifier`. -/
theorem hyperplaneClassifier_def {n : ℕ} (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    hyperplaneClassifier ω b y = if 0 ≤ ⟪y, ω⟫ + b then 1 else -1 := rfl

/-- `hyperplaneClassifier ω b` is Borel measurable. -/
theorem measurable_hyperplaneClassifier {n : ℕ} (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Measurable (hyperplaneClassifier ω b) :=
  Measurable.ite (isClosed_le continuous_const ((continuous_id.inner continuous_const).add
    continuous_const)).measurableSet measurable_const measurable_const

/-- Global stochastic classifier induced by a random state map `state : X → Ω → ℝⁿ` and `(ω, b)`. -/
def globalClassifierOfState {n : ℕ} {𝒳 Ω : Type*}
    (state : 𝒳 → Ω → EuclideanSpace ℝ (Fin n)) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : 𝒳) (ω_p : Ω) : ℝ := hyperplaneClassifier ω b (state x ω_p)

@[simp] theorem globalClassifierOfState_apply {n : ℕ} {𝒳 Ω : Type*}
    (state : 𝒳 → Ω → EuclideanSpace ℝ (Fin n)) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : 𝒳) (ω_p : Ω) :
    globalClassifierOfState state ω b x ω_p = hyperplaneClassifier ω b (state x ω_p) := rfl

/-- Global stochastic linear RNN classifier `H_{u, ω, b}(x) = h_{ω, b}(y_u(T, x))` at `0 ≤ T`. -/
def globalClassifier {n r d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ) (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (ω_p : Ω) : ℝ :=
  globalClassifierOfState (fun x' ω' ↦ rnnState W u Sigma hB T x' ⟨T, hT⟩ ω') ω b x ω_p

@[simp] theorem globalClassifier_apply {n r d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (T : ℝ) (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (ω_p : Ω) :
    globalClassifier W u Sigma hB T hT ω b x ω_p =
      hyperplaneClassifier ω b (rnnState W u Sigma hB T x ⟨T, hT⟩ ω_p) := rfl

/-- Zero-one binary classification loss `l̃(v₁, v₂) = 1_{v₁ ≠ v₂}`. -/
def binaryLoss (v₁ v₂ : ℝ) : ℝ := if v₁ = v₂ then 0 else 1

/-- Definitional unfolding lemma for `binaryLoss`. -/
theorem binaryLoss_def (v₁ v₂ : ℝ) : binaryLoss v₁ v₂ = if v₁ = v₂ then 0 else 1 := rfl

@[simp] theorem binaryLoss_self (v : ℝ) : binaryLoss v v = 0 := ite_eq_left rfl

/-- `binaryLoss v₁ v₂ = 1` whenever `v₁ ≠ v₂`. -/
theorem binaryLoss_of_ne {v₁ v₂ : ℝ} (h : v₁ ≠ v₂) : binaryLoss v₁ v₂ = 1 := ite_eq_right h

/-- `binaryLoss` is nonnegative everywhere. -/
theorem binaryLoss_nonneg (v₁ v₂ : ℝ) : 0 ≤ binaryLoss v₁ v₂ := by
  dsimp only [binaryLoss]; split_ifs <;> norm_num

/-- `binaryLoss` is bounded above by `1`. -/
theorem binaryLoss_le_one (v₁ v₂ : ℝ) : binaryLoss v₁ v₂ ≤ 1 := by
  dsimp only [binaryLoss]; split_ifs <;> norm_num

/-- Expected binary loss of a random prediction `v_tilde : Ω → ℝ` against label `v`. -/
def stochasticLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v_tilde : Ω → ℝ) (v : BinaryLabel) : ℝ := P.real {ω | v_tilde ω ≠ v.1}

/-- Definitional unfolding lemma for `stochasticLoss`. -/
theorem stochasticLoss_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v_tilde : Ω → ℝ) (v : BinaryLabel) :
    stochasticLoss P v_tilde v = P.real {ω | v_tilde ω ≠ v.1} := rfl

/-- `stochasticLoss P v_tilde v` equals `∫ ω, binaryLoss (v_tilde ω) v.1 ∂P`. -/
theorem stochasticLoss_eq_integral_binaryLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {v_tilde : Ω → ℝ} (hv : Measurable v_tilde) (v : BinaryLabel) :
    stochasticLoss P v_tilde v = ∫ ω, binaryLoss (v_tilde ω) v.1 ∂P := by
  have hmeas : MeasurableSet {ω | v_tilde ω ≠ v.1} := (hv (measurableSet_singleton v.1)).compl
  have hind : (fun ω ↦ binaryLoss (v_tilde ω) v.1) =
      {ω | v_tilde ω ≠ v.1}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases h : v_tilde ω = v.1 <;> simp [binaryLoss, h]
  rw [stochasticLoss, hind, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]

/-- `stochasticLoss` is nonnegative. -/
theorem stochasticLoss_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v_tilde : Ω → ℝ) (v : BinaryLabel) : 0 ≤ stochasticLoss P v_tilde v := measureReal_nonneg

/-- `stochasticLoss` is bounded above by `1` on any probability space. -/
theorem stochasticLoss_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (v_tilde : Ω → ℝ) (v : BinaryLabel) :
    stochasticLoss P v_tilde v ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])

/-- Generalization risk `R(H) = E_{(x, v) ~ D}[l(H(x), v)]` of a random hypothesis `H`. -/
def generalizationRisk {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (P : Measure Ω) (D : Measure (𝒳 × BinaryLabel)) (H : 𝒳 → Ω → ℝ) : ℝ :=
  ∫ p : 𝒳 × BinaryLabel, stochasticLoss P (H p.1) p.2 ∂D

/-- Empirical risk `R̂_{(X, V)}(H) = (1 / m) ∑_{i=1}^m l(H(x_i), v_i)` on a finite sample. -/
def empiricalRisk {𝒳 Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (x : Fin m → 𝒳) (v : Fin m → BinaryLabel) (H : 𝒳 → Ω → ℝ) : ℝ :=
  ProbabilityTheory.empiricalExpectation (fun i : Fin m ↦ (x i, v i))
    (fun p ↦ stochasticLoss P (H p.1) p.2)

/-- Definitional unfolding lemma for `empiricalRisk`. -/
theorem empiricalRisk_eq_sum {𝒳 Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (x : Fin m → 𝒳) (v : Fin m → BinaryLabel) (H : 𝒳 → Ω → ℝ) :
    empiricalRisk P x v H = (m : ℝ)⁻¹ * ∑ i : Fin m, stochasticLoss P (H (x i)) (v i) := by
  simp [empiricalRisk, ProbabilityTheory.empiricalExpectation_def]

/-- Estimation error `E_est(H) = R(H) - inf_{H₀ ∈ ℋ} R(H₀)`. -/
def estimationError {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (P : Measure Ω) (D : Measure (𝒳 × BinaryLabel))
    (ℋ : Set (𝒳 → Ω → ℝ)) (H : 𝒳 → Ω → ℝ) : ℝ :=
  generalizationRisk P D H - sInf (generalizationRisk P D '' ℋ)

/-- Approximation error `E_app = inf_{H₀ ∈ ℋ} R(H₀) - inf_{H₀ ∈ ℋ_bar} R(H₀)`. -/
def approximationError {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (P : Measure Ω) (D : Measure (𝒳 × BinaryLabel))
    (ℋ ℋ_bar : Set (𝒳 → Ω → ℝ)) : ℝ :=
  sInf (generalizationRisk P D '' ℋ) - sInf (generalizationRisk P D '' ℋ_bar)

/-- The image of `generalizationRisk P D` on any hypothesis set is bounded below by `0`. -/
theorem bddBelow_generalizationRisk_image {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (P : Measure Ω) (D : Measure (𝒳 × BinaryLabel)) (ℋ : Set (𝒳 → Ω → ℝ)) :
    BddBelow (generalizationRisk P D '' ℋ) :=
  ⟨0, by rintro _ ⟨H, _, rfl⟩; exact integral_nonneg fun _ ↦ stochasticLoss_nonneg P _ _⟩

/-- Excess risk decomposition `R(H) - inf_{H₀ ∈ ℋ_bar} R(H₀) = E_est(H) + E_app`. -/
theorem risk_decomposition {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (P : Measure Ω) (D : Measure (𝒳 × BinaryLabel))
    (ℋ ℋ_bar : Set (𝒳 → Ω → ℝ)) (H : 𝒳 → Ω → ℝ) :
    generalizationRisk P D H - sInf (generalizationRisk P D '' ℋ_bar) =
      estimationError P D ℋ H + approximationError P D ℋ ℋ_bar := by
  rw [estimationError, approximationError]; ring

/-- Nonnegativity of `estimationError` for any `H ∈ ℋ`. -/
theorem estimationError_nonneg {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (P : Measure Ω) (D : Measure (𝒳 × BinaryLabel))
    {ℋ : Set (𝒳 → Ω → ℝ)} {H : 𝒳 → Ω → ℝ} (hH : H ∈ ℋ)
    (hbdd : BddBelow (generalizationRisk P D '' ℋ)) : 0 ≤ estimationError P D ℋ H :=
  sub_nonneg.mpr (csInf_le hbdd ⟨H, hH, rfl⟩)

/-- Nonnegativity of `approximationError` when `ℋ ⊆ ℋ_bar` and `ℋ` is nonempty. -/
theorem approximationError_nonneg {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    (P : Measure Ω) (D : Measure (𝒳 × BinaryLabel))
    {ℋ ℋ_bar : Set (𝒳 → Ω → ℝ)} (hℋ : ℋ.Nonempty) (hsub : ℋ ⊆ ℋ_bar)
    (hbdd_bar : BddBelow (generalizationRisk P D '' ℋ_bar)) :
    0 ≤ approximationError P D ℋ ℋ_bar :=
  sub_nonneg.mpr (csInf_le_csInf hbdd_bar (hℋ.image _) (Set.image_mono hsub))

/-- Standard normal cumulative distribution function `Φ(z) = P(Z ≤ z)` for `Z ~ N(0, 1)`. -/
def standardGaussianCDF (z : ℝ) : ℝ := ProbabilityTheory.cdf (gaussianReal 0 1) z

/-- Definitional unfolding lemma for `standardGaussianCDF`. -/
theorem standardGaussianCDF_def (z : ℝ) :
    standardGaussianCDF z = ProbabilityTheory.cdf (gaussianReal 0 1) z := rfl

@[simp] theorem standardGaussianCDF_neg (z : ℝ) :
    standardGaussianCDF (-z) = 1 - standardGaussianCDF z :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg z

@[simp] theorem standardGaussianCDF_zero : standardGaussianCDF 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- `standardGaussianCDF` is strictly increasing on `ℝ`. -/
theorem strictMono_standardGaussianCDF : StrictMono standardGaussianCDF :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- `standardGaussianCDF` is nonnegative everywhere. -/
theorem standardGaussianCDF_nonneg (z : ℝ) : 0 ≤ standardGaussianCDF z :=
  ProbabilityTheory.cdf_nonneg (gaussianReal 0 1) z

/-- `standardGaussianCDF` is bounded above by `1`. -/
theorem standardGaussianCDF_le_one (z : ℝ) : standardGaussianCDF z ≤ 1 :=
  ProbabilityTheory.cdf_le_one (gaussianReal 0 1) z

/-- `standardGaussianCDF` is strictly positive everywhere on `ℝ`. -/
theorem standardGaussianCDF_pos (z : ℝ) : 0 < standardGaussianCDF z :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z

/-- `standardGaussianCDF` is strictly less than `1` everywhere on `ℝ`. -/
theorem standardGaussianCDF_lt_one (z : ℝ) : standardGaussianCDF z < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z

/-- Kernel characterization of `rnnCov W Sigma T` for `0 ≤ T`:
`rnnCov W Sigma T *ᵥ ω.ofLp = 0` iff `ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp = 0`. -/
theorem ker_rnnCov_iff_quad_eq_zero {n d : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (ω : EuclideanSpace ℝ (Fin n)) :
    rnnCov W Sigma T *ᵥ ω.ofLp = 0 ↔ ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp = 0 := by
  refine ⟨fun h ↦ by simp [h], fun hquad ↦ ?_⟩
  rw [dotProduct_rnnCov_mulVec_eq, intervalIntegral.integral_of_le hT] at hquad
  let g : ℝ → ℝ := fun s ↦ ∑ k : Fin d,
    (∑ i : Fin n, ω.ofLp i * expMatMul' W Sigma (T - s) i k) ^ 2
  have hg_cont : Continuous g :=
    continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (continuous_expMatMul' W Sigma T i k)).pow 2
  have hae0 : g =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      hg_cont.integrableOn_Ioc).mp hquad
  ext j
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, rnnCov, Matrix.of_apply]
  have hint_m (m : Fin n) : IntervalIntegrable
      (fun s : ℝ ↦ ((NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ) * Sigma *
        Sigmaᵀ * (NormedSpace.exp ((T - s) • (W - 1)) : Matrix (Fin n) (Fin n) ℝ)ᵀ) j m *
        ω.ofLp m) volume 0 T :=
    ((continuous_rnnCovIntegrand W Sigma T j m).mul
      (continuous_const : Continuous (fun _ : ℝ ↦ ω.ofLp m))).intervalIntegrable 0 T
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum fun m _ ↦ hint_m m, intervalIntegral.integral_of_le hT]
  refine integral_eq_zero_of_ae (hae0.mono fun s hs ↦ ?_)
  simp only [Pi.zero_apply, g] at hs
  have hterm (k : Fin d) : (∑ i : Fin n, ω.ofLp i * expMatMul' W Sigma (T - s) i k) = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs k
      (Finset.mem_univ k))
  simp_rw [rnnCovIntegrand_eq, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  calc ∑ m : Fin n, expMatMul' W Sigma (T - s) j k * expMatMul' W Sigma (T - s) m k * ω.ofLp m
      = expMatMul' W Sigma (T - s) j k *
          ∑ m : Fin n, ω.ofLp m * expMatMul' W Sigma (T - s) m k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = 0 := by rw [hterm k, mul_zero]

/-- Exact Gaussian CDF formula for the expected binary loss of `globalClassifier`
(`Proposition 3.4`): when `0 ≤ T` and `rnnCov W Sigma T *ᵥ ω.ofLp ≠ 0`,
$$\ell(H_{u, \omega, b}(x), v) = \Phi\left(-v \frac{\langle \nu_{x, u}, \omega \rangle + b}
  {\sqrt{\omega^\top A \omega}}\right).$$ -/
theorem stochasticLoss_globalClassifier_eq {n r d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : BinaryLabel)
    (hker : rnnCov W Sigma T *ᵥ ω.ofLp ≠ 0) :
    stochasticLoss P (globalClassifier W u Sigma hB T hT ω b x) v =
      standardGaussianCDF (-v.1 * ((⟪rnnMean W u T x, ω⟫ + b) /
        Real.sqrt (ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp))) := by
  have := hB.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω_p ↦ ⟪rnnState W u Sigma hB T x ⟨T, hT⟩ ω_p, ω⟫ + b
  let μZ : ℝ := ⟪rnnMean W u T x, ω⟫ + b
  let q : ℝ := ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp
  have hq_nn : 0 ≤ q := (posSemidef_rnnCov W Sigma hT).dotProduct_mulVec_nonneg ω.ofLp
  have hq_ne : q ≠ 0 := mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mpr hker
  let vZ : ℝ≥0 := q.toNNReal
  have hvZ_coe : (vZ : ℝ) = q := Real.coe_toNNReal q hq_nn
  have hvZ_ne : vZ ≠ 0 := fun h ↦ hq_ne (by rw [← hvZ_coe, h, NNReal.coe_zero])
  have hZ_law : HasLaw Z (gaussianReal μZ vZ) P :=
    hasLaw_inner_rnnState_add W u Sigma hB hB_cont hT x ω b
  have hZ_nz : ∀ᵐ ω_p ∂P, Z ω_p ≠ 0 := by
    have := nullSingletonClass_gaussianReal (μ := μZ) hvZ_ne
    rw [ae_iff]; simp only [not_not]
    have h0 : P.real {ω_p | Z ω_p = 0} = 0 := by
      rw [hZ_law.measureReal_eq (p := fun y : ℝ ↦ y = 0) (measurableSet_singleton 0)]
      simp [Measure.real]
    exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top P _)
  have hae_set : ({ω_p | globalClassifier W u Sigma hB T hT ω b x ω_p ≠ v.1} : Set Ω) =ᵐ[P]
      {ω_p | v.1 * Z ω_p ≤ 0} := by
    filter_upwards [hZ_nz] with ω_p hnz
    simp only [globalClassifier_apply, hyperplaneClassifier_def]
    have hZ_eq : ⟪rnnState W u Sigma hB T x ⟨T, hT⟩ ω_p, ω⟫ + b = Z ω_p := rfl
    rw [hZ_eq]
    rcases v.2 with hv1 | hv1
    · rw [hv1, one_mul]; split_ifs with h0
      · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h (not_le.mpr (lt_of_le_of_ne h0 hnz.symm))⟩
      · exact ⟨fun _ ↦ (not_le.mp h0).le, fun _ ↦ by norm_num⟩
    · rw [hv1]; split_ifs with h0
      · exact ⟨fun _ ↦ by linarith, fun _ ↦ by norm_num⟩
      · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd (by linarith : 0 ≤ Z ω_p) h0⟩
  rw [stochasticLoss, measureReal_congr hae_set, standardGaussianCDF_def]
  rcases v.2 with hv1 | hv1
  · have hle : ({ω_p | v.1 * Z ω_p ≤ 0} : Set Ω) = {ω_p | Z ω_p ≤ 0} := by ext ω_p; simp [hv1]
    rw [hle, hZ_law.measureReal_eq (p := fun y : ℝ ↦ y ≤ 0) measurableSet_Iic,
      show ({x : ℝ | x ≤ 0} : Set ℝ) = Set.Iic 0 from rfl, ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μZ hvZ_ne 0, hvZ_coe, hv1]
    congr 1; ring
  · have hlt : ({ω_p | v.1 * Z ω_p ≤ 0} : Set Ω) =ᵐ[P] {ω_p | 0 < Z ω_p} := by
      filter_upwards [hZ_nz] with ω_p hnz
      constructor
      · intro h; exact lt_of_le_of_ne (by rw [hv1] at h; linarith) hnz.symm
      · intro h; rw [hv1]; linarith
    rw [measureReal_congr hlt,
      hZ_law.measureReal_eq (p := fun y : ℝ ↦ 0 < y) measurableSet_Ioi,
      show ({x : ℝ | 0 < x} : Set ℝ) = Set.Ioi 0 from rfl,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μZ hvZ_ne 0, hvZ_coe, hv1]
    congr 1; ring

/-- Strict positivity and non-degeneracy of `stochasticLoss` (`0 < loss < 1`) when
`rnnCov W Sigma T` is positive definite and `ω ≠ 0`. -/
theorem stochasticLoss_globalClassifier_pos_of_posDef {n r d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : BinaryLabel)
    (hA : (rnnCov W Sigma T).PosDef) (hω : ω ≠ 0) :
    0 < stochasticLoss P (globalClassifier W u Sigma hB T hT ω b x) v ∧
      stochasticLoss P (globalClassifier W u Sigma hB T hT ω b x) v < 1 := by
  have hω_lp : ω.ofLp ≠ 0 := fun h ↦ hω (WithLp.ofLp_injective 2 h)
  have hquad_pos : 0 < ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp := by
    simpa using hA.dotProduct_mulVec_pos hω_lp
  have hker : rnnCov W Sigma T *ᵥ ω.ofLp ≠ 0 :=
    mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mp hquad_pos.ne'
  rw [stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b x v hker]
  exact ⟨standardGaussianCDF_pos _, standardGaussianCDF_lt_one _⟩

/-- Strict positivity of `empiricalRisk` (`0 < empiricalRisk`) for nonempty training samples
(`0 < m`) when `rnnCov W Sigma T` is positive definite and `ω ≠ 0`. -/
theorem empiricalRisk_globalClassifier_pos_of_posDef {n r d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel)
    (hA : (rnnCov W Sigma T).PosDef) (hω : ω ≠ 0) (hm : 0 < m) :
    0 < empiricalRisk P x v (globalClassifier W u Sigma hB T hT ω b) := by
  rw [empiricalRisk_eq_sum]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm)) (Finset.sum_pos
    (fun i _ ↦ (stochasticLoss_globalClassifier_pos_of_posDef W u Sigma hB hB_cont hT ω b
      (x i) (v i) hA hω).1) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)

/-- Non-stochastic regime: when `rnnCov W Sigma T *ᵥ ω.ofLp = 0`, the expected binary loss of
`globalClassifier` collapses to the deterministic `binaryLoss` at `rnnMean W u T x`. -/
theorem stochasticLoss_globalClassifier_of_mem_ker {n r d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (u : Matrix (Fin n) (Fin r) ℝ)
    (Sigma : Matrix (Fin n) (Fin d) ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : BinaryLabel)
    (hker : rnnCov W Sigma T *ᵥ ω.ofLp = 0) :
    stochasticLoss P (globalClassifier W u Sigma hB T hT ω b x) v =
      binaryLoss (hyperplaneClassifier ω b (rnnMean W u T x)) v.1 := by
  have := hB.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω_p ↦ ⟪rnnState W u Sigma hB T x ⟨T, hT⟩ ω_p, ω⟫ + b
  let μZ : ℝ := ⟪rnnMean W u T x, ω⟫ + b
  have hquad : ω.ofLp ⬝ᵥ rnnCov W Sigma T *ᵥ ω.ofLp = 0 :=
    (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mp hker
  have hZ_law : HasLaw Z (gaussianReal μZ 0) P := by
    simpa [Z, μZ, hquad] using hasLaw_inner_rnnState_add W u Sigma hB hB_cont hT x ω b
  have hZ_ae : Z =ᵐ[P] fun _ ↦ μZ := by
    change ∀ᵐ ω_p ∂P, Z ω_p = μZ
    rw [ae_iff]
    have h0 : P.real {ω_p | Z ω_p ≠ μZ} = 0 := by
      rw [hZ_law.measureReal_eq (p := fun y : ℝ ↦ y ≠ μZ) (measurableSet_singleton μZ).compl,
        gaussianReal_zero_var]
      simp [Measure.real]
    exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top P _)
  have hae_set : ({ω_p | globalClassifier W u Sigma hB T hT ω b x ω_p ≠ v.1} : Set Ω) =ᵐ[P]
      {(_ : Ω) | hyperplaneClassifier ω b (rnnMean W u T x) ≠ v.1} := by
    filter_upwards [hZ_ae] with ω_p hωp
    simp only [globalClassifier_apply, hyperplaneClassifier_def]
    have hZ_eq : ⟪rnnState W u Sigma hB T x ⟨T, hT⟩ ω_p, ω⟫ + b = Z ω_p := rfl
    have hμ_eq : ⟪rnnMean W u T x, ω⟫ + b = μZ := rfl
    rw [hZ_eq, hμ_eq, hωp]
  rw [stochasticLoss, measureReal_congr hae_set]
  by_cases hpred : hyperplaneClassifier ω b (rnnMean W u T x) = v.1
  · rw [binaryLoss_def, ite_eq_left hpred]; simp [hpred]
  · rw [binaryLoss_of_ne hpred,
      show ({(_ : Ω) | hyperplaneClassifier ω b (rnnMean W u T x) ≠ v.1} : Set Ω) = Set.univ from
        Set.eq_univ_of_forall fun _ ↦ hpred]
    simp [Measure.real]

/-- Orthogonal noise matrix construction $\Sigma = \delta U^\top \mathrm{diag}(\lambda) U$. -/
def noiseMatrixOfOrthogonal {n : ℕ} (δ : ℝ) (lam : Fin n → ℝ)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  δ • ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * Matrix.diagonal lam * (U : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional unfolding lemma for `noiseMatrixOfOrthogonal`. -/
theorem noiseMatrixOfOrthogonal_def {n : ℕ} (δ : ℝ) (lam : Fin n → ℝ)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    noiseMatrixOfOrthogonal δ lam U =
      δ • ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * Matrix.diagonal lam *
        (U : Matrix (Fin n) (Fin n) ℝ)) := rfl

/-- Positive definiteness of `rnnCov W (noiseMatrixOfOrthogonal δ lam U) T` for `0 < T`, `δ ≠ 0`,
and strictly positive eigenvalues `∀ i, 0 < lam i`. -/
theorem posDef_rnnCov_of_noiseMatrixOfOrthogonal {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (δ : ℝ) (lam : Fin n → ℝ) (U : Matrix.orthogonalGroup (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) (hδ : δ ≠ 0) (hlam : ∀ i : Fin n, 0 < lam i) :
    (rnnCov W (noiseMatrixOfOrthogonal δ lam U) T).PosDef := by
  let Sigma : Matrix (Fin n) (Fin n) ℝ := noiseMatrixOfOrthogonal δ lam U
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isSymm_rnnCov W Sigma T) fun ξ hξ ↦ ?_
  rw [star_trivial, dotProduct_rnnCov_mulVec_eq]
  let g : ℝ → ℝ := fun s ↦ ∑ k : Fin n,
    (∑ i : Fin n, ξ i * expMatMul' W Sigma (T - s) i k) ^ 2
  have hg_cont : Continuous g :=
    continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (continuous_expMatMul' W Sigma T i k)).pow 2
  have hgT_pos : 0 < g T := by
    have hSigma_nz : Sigmaᵀ *ᵥ ξ ≠ 0 := by
      intro h0
      have hSigma_symm : Sigmaᵀ = Sigma := by
        simp only [Sigma, noiseMatrixOfOrthogonal, Matrix.transpose_smul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
      rw [hSigma_symm] at h0
      simp only [Sigma, noiseMatrixOfOrthogonal, Matrix.smul_mulVec, smul_eq_zero] at h0
      rcases h0 with hδ0 | h1
      · exact absurd hδ0 hδ
      · have hUU : (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
          (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp U.2
        have hU'U : (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
          (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2
        have h2 : Matrix.diagonal lam *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ ξ) = 0 := by
          calc Matrix.diagonal lam *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ ξ)
              = ((U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ *
                  Matrix.diagonal lam * (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ξ := by
                rw [hUU, Matrix.one_mul, Matrix.mulVec_mulVec]
            _ = (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ
                  (((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * Matrix.diagonal lam *
                    (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ξ) := by
                simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = 0 := by rw [h1, Matrix.mulVec_zero]
        have h3 : (U : Matrix (Fin n) (Fin n) ℝ) *ᵥ ξ = 0 := by
          ext i
          have hi : lam i * ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ ξ) i = 0 := by
            simpa [Matrix.mulVec_diagonal] using congr_fun h2 i
          exact (mul_eq_zero.mp hi).resolve_left (hlam i).ne'
        apply hξ
        calc ξ = ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ξ := by
              rw [hU'U, Matrix.one_mulVec]
          _ = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ ξ) := by
              rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h3, Matrix.mulVec_zero]
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hSigma_nz
    have hk₀' : (∑ i : Fin n, ξ i * Sigma i k₀) ≠ 0 := by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hk₀
    have hgT_eq : g T = ∑ k : Fin n, (∑ i : Fin n, ξ i * Sigma i k) ^ 2 := by
      simp [g, expMatMul', expMat']
    rw [hgT_eq]
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨k₀, Finset.mem_univ k₀, sq_pos_of_ne_zero hk₀'⟩
  exact intervalIntegral.integral_pos hT hg_cont.continuousOn
    (fun s _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    ⟨T, right_mem_Icc.mpr hT.le, hgT_pos⟩

end ClassifiersAndRisks

end Papers.arxiv_2108_03090

end
