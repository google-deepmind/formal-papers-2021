module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Marchioni, Andriy Enttsel, Mauro
   Mangia, Riccardo Rovatti, Gianluca Setti, "Anomaly Detection based on Compressed Data: an
   Information Theoretic Characterization", arXiv:2110.02579 (v3),
   https://arxiv.org/abs/2110.02579. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Moments

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Random Anomalies, Simplex Expectation, and Asymptotic Concentration

This module formalizes the random-anomaly covariance model and high-dimensional concentration
results from Marchioni, Enttsel, Mangia, Rovatti, and Setti (`arXiv:2110.02579v3`), proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

An $n$-dimensional zero-mean Gaussian anomaly with normalized total energy $\mathrm{tr}(\Sigma) = n$
is modeled by $\Sigma^{\mathrm{ko}} = U \mathrm{diag}(\lambda) U^\top$, where the eigenvalue vector
$\lambda$ is uniformly distributed on the scaled standard simplex
$\mathbb{S}^n = \{\lambda \in \mathbb{R}_+^n : \sum_{j=0}^{n-1} \lambda_j = n\}$ (realized as the
$n$-fold scaling of the symmetric $\mathrm{Dirichlet}(1, \dots, 1)$ law) and the eigenbasis $U$ is
independently drawn from the normalized Haar probability measure on the orthogonal group
$\mathbb{O}^n = O(n)$.

Using exact Beta-marginal integration on $\mathbb{S}^n$ together with exact fourth-moment
symmetries of Haar-random orthogonal matrices (via diagonal sign-flips, row permutations, and
$45^\circ$ Givens rotations), we establish:
1. Almost-sure positive semidefiniteness and unit average energy
   $\mathrm{tr}(\Sigma^{\mathrm{ko}}) = n$, as well as the white-noise mean
   $\mathbb{E}[\Sigma^{\mathrm{ko}}] = I_n$.
2. The one-dimensional marginal expectation formula on $\mathbb{S}^n$ for $n \ge 2$ and exact
   first and second simplex moments $\mathbb{E}[\lambda_l] = 1$,
   $\mathbb{E}[\lambda_l^2] = 2n/(n+1)$, and $\mathbb{E}[\lambda_{l_1}\lambda_{l_2}] = n/(n+1)$
   ($l_1 \ne l_2$).
3. Exact finite-$n$ second moments of $\Sigma^{\mathrm{ko}} - I_n$ (both entrywise and in
   Frobenius trace norm $\mathbb{E}[\mathrm{tr}((\Sigma^{\mathrm{ko}} - I_n)^2)] = n(n-1)/(n+1)$)
   and Chebyshev tail bounds showing $\Sigma^{\mathrm{ko}} \to I_n$ in probability as
   $n \to \infty$.

## Main declarations

- `Papers.arxiv_2110_02579.simplexProbMeasure`,
  `Papers.arxiv_2110_02579.randomAnomalyCov`, `Papers.arxiv_2110_02579.randomAnomalyLaw`:
  uniform law on $\mathbb{S}^n$, random anomaly covariance, and joint law with
  `MeasureTheory.orthogonalHaarProbMeasure`.
- `Papers.arxiv_2110_02579.randomAnomalyCov_posSemidef_ae`,
  `Papers.arxiv_2110_02579.randomAnomalyCov_trace_ae`,
  `Papers.arxiv_2110_02579.expected_randomAnomalyCov`: almost-sure spectral properties and
  expectation $\mathbb{E}[\Sigma^{\mathrm{ko}}] = I_n$.
- `Papers.arxiv_2110_02579.lemma4_simplex_expectation`,
  `Papers.arxiv_2110_02579.integral_sq_simplex`,
  `Papers.arxiv_2110_02579.integral_mul_simplex_of_ne`: simplex marginal integral formula and
  exact second moments.
- `Papers.arxiv_2110_02579.haarOrth_integral_sq_mul_sq_same`,
  `Papers.arxiv_2110_02579.haarOrth_integral_sq_mul_sq_diff_row`,
  `Papers.arxiv_2110_02579.haarOrth_integral_quad_diff_col`,
  `Papers.arxiv_2110_02579.haarOrth_integral_cross_diff_col`: exact fourth moments of Haar-random
  orthogonal matrices.
- `Papers.arxiv_2110_02579.expected_randomAnomalyCov_diag_sub_one_sq`,
  `Papers.arxiv_2110_02579.expected_randomAnomalyCov_offdiag_sq`,
  `Papers.arxiv_2110_02579.expected_randomAnomalyCov_entry_sub_one_sq`,
  `Papers.arxiv_2110_02579.expected_trace_sq_sub_one`: exact finite-$n$ variance formulas.
- `Papers.arxiv_2110_02579.theorem2_entry_prob_bound`,
  `Papers.arxiv_2110_02579.theorem2_covko_tendsto_in_probability`: finite-$n$ concentration bound
  and convergence in probability $\Sigma^{\mathrm{ko}} \to I_n$.

## Source correspondence

- `main_arXiv_2nd.tex` (`arXiv:2110.02579v3`):
  - Section IV.A (``, `\eqref{eq:avecovko}`): `simplexProbMeasure`,
    `randomAnomalyCov`, `randomAnomalyLaw`, `ae_mem_scaledSimplex`,
    `randomAnomalyCov_posSemidef_ae`, `randomAnomalyCov_trace_ae`, `expected_randomAnomalyCov`.
  - Appendix Lemma 4 (``): `lemma4_simplex_expectation`,
    `integral_sq_simplex`, `integral_mul_simplex_of_ne`.
  - Section IV.B and Appendix Theorem 2 (``, `\eqref{eq:jneqk}`,
    `\eqref{eq:jeqk}`): `haarOrth_integral_sq_mul_sq_same`,
    `haarOrth_integral_sq_mul_sq_diff_row`, `haarOrth_integral_quad_diff_col`,
    `haarOrth_integral_cross_diff_col`, `expected_randomAnomalyCov_diag_sub_one_sq`,
    `expected_randomAnomalyCov_offdiag_sq`, `expected_randomAnomalyCov_entry_sub_one_sq`,
    `expected_trace_sq_sub_one`, `theorem2_entry_prob_bound`,
    `theorem2_covko_tendsto_in_probability`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2110_02579

/-! ### 1. Uniform Laws on $\mathbb{S}^n$ and $\mathbb{O}^n$, and Random Anomaly Covariance -/

/-- The uniform probability measure on the scaled standard simplex
$\mathbb{S}^n = \{\lambda \in \mathbb{R}_+^n : \sum_j \lambda_j = n\}$, realized as the $n$-fold
scaling of the symmetric $\mathrm{Dirichlet}(1, \dots, 1)$ distribution. -/
def simplexProbMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ))).map (fun x ↦ (n : ℝ) • x)

/-- Definitional unfolding of `simplexProbMeasure`. -/
theorem simplexProbMeasure_def (n : ℕ) :
    simplexProbMeasure n =
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ))).map
        (fun x ↦ (n : ℝ) • x) := rfl

private lemma cont_euc {n : ℕ} (j : Fin n) :
    Continuous (fun lam : EuclideanSpace ℝ (Fin n) ↦ lam j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

private lemma cont_orth {n : ℕ} (j l : Fin n) :
    Continuous (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ U.1 j l) :=
  (continuous_subtype_val (X := Matrix (Fin n) (Fin n) ℝ)).matrix_elem j l

/-- For `n ≠ 0`, `simplexProbMeasure n` is a probability measure. -/
instance isProbabilityMeasure_simplexProbMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (simplexProbMeasure n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne n))
  have : IsProbabilityMeasure (TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one
  rw [simplexProbMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_const_smul (n : ℝ)).aemeasurable).mpr inferInstance

/-- Under `simplexProbMeasure n` with `0 < n`, vectors almost surely have strictly positive
coordinates summing to `n`. -/
theorem ae_mem_scaledSimplex {n : ℕ} (hn : 0 < n) :
    ∀ᵐ lam ∂simplexProbMeasure n, (∀ j, 0 < lam j) ∧ ∑ j, lam j = (n : ℝ) := by
  have h1 : IsOpen {lam : EuclideanSpace ℝ (Fin n) | ∀ j, 0 < lam j} := by
    rw [show {lam : EuclideanSpace ℝ (Fin n) | ∀ j, 0 < lam j} =
      ⋂ j : Fin n, {lam : EuclideanSpace ℝ (Fin n) | 0 < lam j} by ext lam; simp]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (cont_euc j)
  have h2 : IsClosed {lam : EuclideanSpace ℝ (Fin n) | ∑ j, lam j = (n : ℝ)} :=
    isClosed_eq (continuous_finsetSum _ fun j _ ↦ cont_euc j) continuous_const
  rw [simplexProbMeasure_def]
  refine (ae_map_iff (continuous_const_smul (n : ℝ)).aemeasurable
    (h1.measurableSet.inter h2.measurableSet)).mpr ?_
  filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := fun _ : Fin n ↦ (1 : ℝ)),
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := fun _ : Fin n ↦ (1 : ℝ))]
    with x hx hsum
  exact ⟨fun j ↦ mul_pos (Nat.cast_pos.mpr hn) (hx j), by
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, mul_one]⟩

/-- The random anomaly covariance matrix
$\Sigma^{\mathrm{ko}} = U \mathrm{diag}(\lambda) U^\top$. -/
def randomAnomalyCov {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal lam.ofLp *
    (U : Matrix (Fin n) (Fin n) ℝ)ᵀ

/-- Definitional unfolding of `randomAnomalyCov`. -/
theorem randomAnomalyCov_def {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin n)) :
    randomAnomalyCov U lam =
      (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal lam.ofLp *
        (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := rfl

/-- Entrywise expansion of the random anomaly covariance matrix. -/
@[simp, grind =]
theorem randomAnomalyCov_apply {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    randomAnomalyCov U lam j k = ∑ l, U.1 j l * lam l * U.1 k l := by
  rw [randomAnomalyCov_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- The joint distribution of $(U, \lambda)$ on $O(n) \times \mathbb{R}^n$, with independent
Haar-uniform $U$ and scaled-simplex-uniform $\lambda$. -/
def randomAnomalyLaw (n : ℕ) :
    Measure (Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n)) :=
  (MeasureTheory.orthogonalHaarProbMeasure n).prod (simplexProbMeasure n)

/-- Definitional unfolding of `randomAnomalyLaw`. -/
theorem randomAnomalyLaw_def (n : ℕ) :
    randomAnomalyLaw n =
      (MeasureTheory.orthogonalHaarProbMeasure n).prod (simplexProbMeasure n) := rfl

/-- For `n ≠ 0`, `randomAnomalyLaw n` is a probability measure. -/
instance isProbabilityMeasure_randomAnomalyLaw (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (randomAnomalyLaw n) := by
  rw [randomAnomalyLaw_def]; infer_instance

private lemma ae_mem_scaledSimplex_prod {n : ℕ} (hn : 0 < n) :
    ∀ᵐ p ∂randomAnomalyLaw n, (∀ j, 0 < p.2 j) ∧ ∑ j, p.2 j = (n : ℝ) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [randomAnomalyLaw_def]
  exact MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae (ae_mem_scaledSimplex hn)

/-- The random anomaly covariance matrix is almost surely positive semidefinite for `0 < n`. -/
theorem randomAnomalyCov_posSemidef_ae {n : ℕ} (hn : 0 < n) :
    ∀ᵐ p ∂randomAnomalyLaw n, (randomAnomalyCov p.1 p.2).PosSemidef := by
  filter_upwards [ae_mem_scaledSimplex_prod hn] with p hp
  rw [randomAnomalyCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.PosSemidef.diagonal fun j ↦ (hp.1 j).le).mul_mul_conjTranspose_same p.1.1

/-- The random anomaly covariance matrix almost surely has trace equal to `n` for `0 < n`. -/
theorem randomAnomalyCov_trace_ae {n : ℕ} (hn : 0 < n) :
    ∀ᵐ p ∂randomAnomalyLaw n, (randomAnomalyCov p.1 p.2).trace = (n : ℝ) := by
  filter_upwards [ae_mem_scaledSimplex_prod hn] with p hp
  rw [randomAnomalyCov_def, Matrix.trace_mul_cycle,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp p.1.2, one_mul, Matrix.trace_diagonal]
  exact hp.2

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

private lemma abs_orth_entry_le_one {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (j l : Fin n) : |U.1 j l| ≤ 1 := by
  have hcol : ∑ r : Fin n, (U.1 r l) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2) l) l
  have hle : (U.1 j l) ^ 2 ≤ 1 :=
    hcol ▸ Finset.single_le_sum (fun r _ ↦ sq_nonneg (U.1 r l)) (Finset.mem_univ j)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma memLp_randomAnomalyCov_entry (n : ℕ) (j k : Fin n) (q : ℝ≥0∞) :
    MemLp (fun p ↦ randomAnomalyCov p.1 p.2 j k) q (randomAnomalyLaw n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 j
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hcont : Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      randomAnomalyCov p.1 p.2 j k) := by
    simp_rw [randomAnomalyCov_apply]
    exact continuous_finsetSum _ fun l _ ↦ (((cont_orth j l).comp continuous_fst).mul
      ((cont_euc l).comp continuous_snd)).mul ((cont_orth k l).comp continuous_fst)
  refine MemLp.of_bound hcont.aestronglyMeasurable ((n : ℝ) ^ 2) ?_
  filter_upwards [ae_mem_scaledSimplex_prod hn] with p hp
  rw [Real.norm_eq_abs, randomAnomalyCov_apply]
  have hterm : ∀ l : Fin n, |p.1.1 j l * p.2 l * p.1.1 k l| ≤ (n : ℝ) := fun l ↦ by
    have h1 := abs_orth_entry_le_one p.1 j l
    have h2 := abs_orth_entry_le_one p.1 k l
    have h3 : |p.2 l| ≤ (n : ℝ) := by
      rw [abs_of_pos (hp.1 l), ← hp.2]
      exact Finset.single_le_sum (fun m _ ↦ (hp.1 m).le) (Finset.mem_univ l)
    calc
      |p.1.1 j l * p.2 l * p.1.1 k l| = |p.1.1 j l| * |p.2 l| * |p.1.1 k l| := by simp [abs_mul]
      _ ≤ 1 * (n : ℝ) * 1 := by gcongr
      _ = (n : ℝ) := by ring
  calc
    |∑ l : Fin n, p.1.1 j l * p.2 l * p.1.1 k l| ≤
        ∑ l : Fin n, |p.1.1 j l * p.2 l * p.1.1 k l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, (n : ℝ) := Finset.sum_le_sum fun l _ ↦ hterm l
    _ = (n : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]

/-- Each entry of the random anomaly covariance matrix is integrable under `randomAnomalyLaw n`. -/
theorem integrable_randomAnomalyCov_entry (n : ℕ) (j k : Fin n) :
    Integrable (fun p ↦ randomAnomalyCov p.1 p.2 j k) (randomAnomalyLaw n) :=
  memLp_one_iff_integrable.mp (memLp_randomAnomalyCov_entry n j k 1)

private def matCLE (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Fin n → Fin n → ℝ) where
  toFun A := A
  invFun f := Matrix.of f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

private lemma integral_matrix_entry {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
    {F : α → Matrix (Fin n) (Fin n) ℝ} (hF : ∀ j k, Integrable (fun a ↦ F a j k) μ)
    (j k : Fin n) : (∫ a, F a ∂μ) j k = ∫ a, F a j k ∂μ := by
  have h1 := ContinuousLinearEquiv.integral_comp_comm (matCLE n) F (μ := μ)
  have hint : ∀ r, Integrable (fun a ↦ (matCLE n (F a)) r) μ := fun r ↦
    integrable_pi_iff.mpr fun c ↦ hF r c
  have hjk := congrFun (congrFun h1.symm j) k
  change (∫ a, F a ∂μ) j k = (∫ x, matCLE n (F x) ∂μ) j k at hjk
  rw [hjk, eval_integral hint j]
  exact eval_integral (fun c ↦ hF j c) k

private lemma integrable_eval_simplex {n : ℕ} (hn : 0 < n) (l : Fin n) :
    Integrable (fun lam : EuclideanSpace ℝ (Fin n) ↦ lam l) (simplexProbMeasure n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [simplexProbMeasure_def]
  refine (integrable_map_measure (cont_euc l).aestronglyMeasurable
    (continuous_const_smul (n : ℝ)).aemeasurable).mpr ?_
  change Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) * x l) _
  have hm := TauCeti.Probability.memLp_eval_dirichletMeasure (a := fun _ : Fin n ↦ (1 : ℝ)) l 1
  exact (memLp_one_iff_integrable.mp hm).const_mul (n : ℝ)

private lemma integral_eval_simplex {n : ℕ} (hn : 0 < n) (l : Fin n) :
    ∫ lam, lam l ∂simplexProbMeasure n = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [simplexProbMeasure_def, integral_map (continuous_const_smul (n : ℝ)).aemeasurable
    (cont_euc l).aestronglyMeasurable]
  simp [PiLp.smul_apply, smul_eq_mul, integral_const_mul,
    TauCeti.Probability.integral_eval_dirichletMeasure (fun _ : Fin n ↦ zero_lt_one) l,
    mul_inv_cancel₀ hnpos]

private lemma integrable_orth_prod₂ {n : ℕ} (j₁ l₁ j₂ l₂ : Fin n) :
    Integrable (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ U.1 j₁ l₁ * U.1 j₂ l₂)
      (orthogonalHaarProbMeasure n) :=
  Integrable.of_bound ((cont_orth j₁ l₁).mul (cont_orth j₂ l₂)).aestronglyMeasurable 1
    (ae_of_all _ fun U ↦ by
      simpa [Real.norm_eq_abs] using
        abs_mul_le_one (abs_orth_entry_le_one U j₁ l₁) (abs_orth_entry_le_one U j₂ l₂))

private lemma integrable_orth_prod₄ {n : ℕ} (j₁ l₁ j₂ l₂ j₃ l₃ j₄ l₄ : Fin n) :
    Integrable (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
      U.1 j₁ l₁ * U.1 j₂ l₂ * U.1 j₃ l₃ * U.1 j₄ l₄) (orthogonalHaarProbMeasure n) :=
  Integrable.of_bound
    ((((cont_orth j₁ l₁).mul (cont_orth j₂ l₂)).mul (cont_orth j₃ l₃)).mul
      (cont_orth j₄ l₄)).aestronglyMeasurable 1
    (ae_of_all _ fun U ↦ by
      simpa [Real.norm_eq_abs] using abs_mul_le_one (abs_mul_le_one (abs_mul_le_one
        (abs_orth_entry_le_one U j₁ l₁) (abs_orth_entry_le_one U j₂ l₂))
        (abs_orth_entry_le_one U j₃ l₃)) (abs_orth_entry_le_one U j₄ l₄))

private lemma integrable_prod_es {n : ℕ} (hn : 0 < n)
    {g : Matrix.orthogonalGroup (Fin n) ℝ → ℝ} (hg : Integrable g (orthogonalHaarProbMeasure n))
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : Integrable h (simplexProbMeasure n)) :
    Integrable (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      g p.1 * h p.2) (randomAnomalyLaw n) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [randomAnomalyLaw_def]; exact hg.mul_prod hh

private lemma integral_prod_es {n : ℕ} (hn : 0 < n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ → ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n), g p.1 * h p.2
      ∂randomAnomalyLaw n =
      (∫ U, g U ∂orthogonalHaarProbMeasure n) * (∫ lam, h lam ∂simplexProbMeasure n) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [randomAnomalyLaw_def]; exact integral_prod_mul g h

/-- The expected random anomaly covariance matrix equals the identity matrix $I_n$. -/
theorem expected_randomAnomalyCov {n : ℕ} (hn : 0 < n) :
    ∫ p, randomAnomalyCov p.1 p.2 ∂randomAnomalyLaw n = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext j k
  rw [integral_matrix_entry (fun r c ↦ integrable_randomAnomalyCov_entry n r c) j k]
  simp_rw [randomAnomalyCov_apply]
  have hint : ∀ l ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        p.1.1 j l * p.2 l * p.1.1 k l) (randomAnomalyLaw n) := fun l _ ↦ by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      integrable_prod_es hn (integrable_orth_prod₂ j l k l) (integrable_eval_simplex hn l)
  have hterm : ∀ l : Fin n,
      ∫ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n),
        p.1.1 j l * p.2 l * p.1.1 k l ∂randomAnomalyLaw n =
        ∫ U, U.1 j l * U.1 k l ∂orthogonalHaarProbMeasure n := fun l ↦ by
    have heq : (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        p.1.1 j l * p.2 l * p.1.1 k l) = fun p ↦ (p.1.1 j l * p.1.1 k l) * p.2 l := by ext p; ring
    rw [heq, integral_prod_es hn (fun U ↦ U.1 j l * U.1 k l) (fun lam ↦ lam l),
      integral_eval_simplex hn l, mul_one]
  rw [integral_finsetSum _ hint]
  simp_rw [hterm]
  rw [← integral_finsetSum _ fun l _ ↦ integrable_orth_prod₂ j l k l]
  have horth : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      ∑ l : Fin n, U.1 j l * U.1 k l = (1 : Matrix (Fin n) (Fin n) ℝ) j k := fun U ↦ by
    simpa [Matrix.mul_apply] using
      congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp U.2) j) k
  simp [horth]

/-! ### 2. Simplex Marginal Expectation and Second Moments -/

private lemma map_eval_simplexProbMeasure {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (simplexProbMeasure n).map (fun lam ↦ lam j) =
      (ProbabilityTheory.betaMeasure 1 ((n : ℝ) - 1)).map (fun u : ℝ ↦ (n : ℝ) * u) := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hcard : (∑ l : Fin n with l ≠ j, (1 : ℝ)) = (n : ℝ) - 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.cast_sub (by omega),
      Nat.cast_one]
  rw [simplexProbMeasure_def, Measure.map_map (cont_euc j).measurable
    (continuous_const_smul (n : ℝ)).measurable]
  change (TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ))).map
      ((fun u : ℝ ↦ (n : ℝ) * u) ∘ fun x : EuclideanSpace ℝ (Fin n) ↦ x j) = _
  rw [← Measure.map_map (continuous_const_mul (n : ℝ)).measurable (cont_euc j).measurable,
    TauCeti.Probability.map_eval_dirichletMeasure (fun _ : Fin n ↦ zero_lt_one) j, hcard]

private lemma map_eval_simplexProbMeasure_ac {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (simplexProbMeasure n).map (fun lam ↦ lam j) ≪
      volume.restrict (Set.Icc (0 : ℝ) (n : ℝ)) := by
  have hc : (0 : ℝ) < (n : ℝ) := by positivity
  rw [map_eval_simplexProbMeasure hn j]
  intro s hs
  rw [Measure.restrict_apply₀' measurableSet_Icc.nullMeasurableSet] at hs
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (n : ℝ) hc.ne').toMeasurableEquiv
  change (ProbabilityTheory.betaMeasure 1 ((n : ℝ) - 1)).map e s = 0
  rw [e.map_apply]
  have hcompl : ProbabilityTheory.betaMeasure 1 ((n : ℝ) - 1) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp (TauCeti.Probability.ae_mem_Icc_betaMeasure 1 ((n : ℝ) - 1))
  have hac : ProbabilityTheory.betaMeasure 1 ((n : ℝ) - 1) ≪ volume := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous _ _
  have hvol0 : volume ((e ⁻¹' s) ∩ Set.Icc (0 : ℝ) 1) = 0 := by
    have hsub2 :
        (e ⁻¹' s) ∩ Set.Icc (0 : ℝ) 1 ⊆ ((n : ℝ) * ·) ⁻¹' (s ∩ Set.Icc 0 (n : ℝ)) := by
      rintro u ⟨hu1, hu2⟩
      exact ⟨hu1, mul_nonneg hc.le hu2.1, by simpa using mul_le_mul_of_nonneg_left hu2.2 hc.le⟩
    refine le_antisymm ((measure_mono hsub2).trans ?_) bot_le
    rw [Real.volume_preimage_mul_left hc.ne', hs, mul_zero]
  have hsub : e ⁻¹' s ⊆ (e ⁻¹' s ∩ Set.Icc (0 : ℝ) 1) ∪ (Set.Icc (0 : ℝ) 1)ᶜ :=
    fun u hu ↦ if h : u ∈ Set.Icc (0 : ℝ) 1 then Or.inl ⟨hu, h⟩ else Or.inr h
  refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) bot_le
  rw [hac hvol0, hcompl, add_zero]

/-- Marginal expectation formula on the scaled simplex $\mathbb{S}^n$: for $n \ge 2$ and any
Lebesgue-integrable $f$ on $[0, n]$,
$\mathbb{E}[f(\lambda_j)] = \frac{n-1}{n^{n-1}} \int_0^n f(p)(n-p)^{n-2}\,\mathrm{d}p$. -/
theorem lemma4_simplex_expectation {n : ℕ} (hn : 2 ≤ n) (j : Fin n) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) (n : ℝ)) volume) :
    ∫ lam, f (lam j) ∂simplexProbMeasure n =
      (((n : ℝ) - 1) / (n : ℝ) ^ (n - 1)) *
        ∫ p in (0 : ℝ)..(n : ℝ), f p * ((n : ℝ) - p) ^ (n - 2) := by
  have hc : (0 : ℝ) < (n : ℝ) := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - 1 := by
    linarith [(show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)]
  have hf_meas : AEStronglyMeasurable f ((simplexProbMeasure n).map (fun lam ↦ lam j)) :=
    hf.aestronglyMeasurable.mono_ac (map_eval_simplexProbMeasure_ac hn j)
  rw [← integral_map (cont_euc j).aemeasurable hf_meas, map_eval_simplexProbMeasure hn j,
    integral_map (continuous_const_mul (n : ℝ)).aemeasurable
      (by simpa [map_eval_simplexProbMeasure hn j] using hf_meas),
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul zero_lt_one hb
      (fun u ↦ f ((n : ℝ) * u)),
    ProbabilityTheory.beta_one_left hb, one_div_one_div, smul_eq_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∫ u in (0 : ℝ)..(1 : ℝ),
      (u ^ ((1 : ℝ) - 1) * (1 - u) ^ (((n : ℝ) - 1) - 1)) • f ((n : ℝ) * u) =
      ∫ u in (0 : ℝ)..(1 : ℝ),
        ((n : ℝ) ^ (n - 2))⁻¹ * (f ((n : ℝ) * u) * ((n : ℝ) - (n : ℝ) * u) ^ (n - 2)) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp : ((n : ℝ) - 1) - 1 = ((n - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hn]; ring
    have hpow : ((n : ℝ) - (n : ℝ) * u) ^ (n - 2) = (n : ℝ) ^ (n - 2) * (1 - u) ^ (n - 2) := by
      rw [← mul_pow]; ring_nf
    have hpow_ne : (n : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ hc.ne'
    rw [sub_self, Real.rpow_zero, one_mul, hexp, Real.rpow_natCast, smul_eq_mul, hpow]
    field_simp
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun p ↦ f p * ((n : ℝ) - p) ^ (n - 2)) hc.ne',
    mul_zero, mul_one, smul_eq_mul]
  have hpow_succ : (n : ℝ) ^ (n - 2) * (n : ℝ) = (n : ℝ) ^ (n - 1) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  rw [← mul_assoc, ← mul_assoc, div_eq_mul_inv, mul_assoc ((n : ℝ) - 1), ← mul_inv, hpow_succ]

private lemma integral_mul_simplex_eq {n : ℕ} (hn : 0 < n) (l₁ l₂ : Fin n) :
    ∫ lam, lam l₁ * lam l₂ ∂simplexProbMeasure n =
      (n : ℝ) ^ 2 * (cov[fun x ↦ x l₁, fun x ↦ x l₂;
        TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ)] +
        (1 / (n : ℝ)) * (1 / (n : ℝ))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have ha : ∀ _ : Fin n, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  rw [simplexProbMeasure_def,
    integral_map (f := fun lam : EuclideanSpace ℝ (Fin n) ↦ lam l₁ * lam l₂)
      (continuous_const_smul (n : ℝ)).aemeasurable
      ((cont_euc l₁).mul (cont_euc l₂)).aestronglyMeasurable]
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ((n : ℝ) • x) l₁ * ((n : ℝ) • x) l₂) =
      fun x ↦ (n : ℝ) ^ 2 * (x l₁ * x l₂) := by ext x; simp [PiLp.smul_apply]; ring
  change ∫ x, ((n : ℝ) • x) l₁ * ((n : ℝ) • x) l₂
      ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ)) = _
  rw [hfun, integral_const_mul, TauCeti.Probability.integral_mul_eval_dirichletMeasure ha l₁ l₂]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Second moment of a coordinate on the scaled simplex $\mathbb{S}^n$:
$\mathbb{E}[\lambda_l^2] = \frac{2n}{n+1}$ for $n > 0$. -/
theorem integral_sq_simplex {n : ℕ} (hn : 0 < n) (l : Fin n) :
    ∫ lam, (lam l) ^ 2 ∂simplexProbMeasure n = 2 * (n : ℝ) / ((n : ℝ) + 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have ha : ∀ _ : Fin n, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  simpa [sq] using (by
    rw [integral_mul_simplex_eq hn l l,
      covariance_self (TauCeti.Probability.memLp_eval_dirichletMeasure l 2).aemeasurable,
      TauCeti.Probability.variance_eval_dirichletMeasure ha l]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp; ring :
    ∫ lam, lam l * lam l ∂simplexProbMeasure n = 2 * (n : ℝ) / ((n : ℝ) + 1))

/-- Cross second moment of distinct coordinates on the scaled simplex $\mathbb{S}^n$:
$\mathbb{E}[\lambda_{l_1} \lambda_{l_2}] = \frac{n}{n+1}$ for $n > 0$ and $l_1 \ne l_2$. -/
theorem integral_mul_simplex_of_ne {n : ℕ} (hn : 0 < n) {l₁ l₂ : Fin n} (hne : l₁ ≠ l₂) :
    ∫ lam, lam l₁ * lam l₂ ∂simplexProbMeasure n = (n : ℝ) / ((n : ℝ) + 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have ha : ∀ _ : Fin n, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  rw [integral_mul_simplex_eq hn l₁ l₂,
    TauCeti.Probability.covariance_eval_dirichletMeasure_of_ne ha hne]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp; ring

/-! ### 3. Exact Orthogonal Haar Fourth Moments and Asymptotic Concentration -/

private lemma inv_orth_entry {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ) (j l : Fin n) :
    (U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).1 j l = U.1 l j := by
  have h1 : U.1 * (U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).1 = 1 :=
    congrArg Subtype.val (mul_inv_cancel U)
  have h2 : (U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).1 = U.1ᵀ := by
    calc
      (U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).1 =
          (U.1ᵀ * U.1) * (U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).1 := by
        rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2, one_mul]
      _ = U.1ᵀ * (U.1 * (U⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).1) := Matrix.mul_assoc _ _ _
      _ = U.1ᵀ := by rw [h1, mul_one]
  rw [h2, Matrix.transpose_apply]

private def permOrth {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩

private lemma permOrth_mul_entry {n : ℕ} (σ : Equiv.Perm (Fin n))
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (r c : Fin n) :
    (permOrth σ * U).1 r c = U.1 (σ r) c := by
  change (σ.permMatrix ℝ * U.1) r c = U.1 (σ r) c
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ r)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  · intro m _ hm; simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma diagRefl_mul_entry {n : ℕ} (k : Fin n)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (r c : Fin n) :
    (TauCeti.orthogonalDiagonalReflection ℝ k * U).1 r c =
      if r = k then -U.1 k c else U.1 r c := by
  change ((TauCeti.orthogonalDiagonalReflection ℝ k : Matrix (Fin n) (Fin n) ℝ) * U.1) r c = _
  rw [TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_mul]
  by_cases hr : r = k <;> simp [hr]

private def givensMatrix {n : ℕ} (j k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c ↦
    if r = j then if c = j then (Real.sqrt 2)⁻¹ else if c = k then (Real.sqrt 2)⁻¹ else 0
    else if r = k then if c = j then -(Real.sqrt 2)⁻¹ else if c = k then (Real.sqrt 2)⁻¹ else 0
    else if r = c then 1 else 0

private lemma sum_givensMatrix_mul {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (a : Fin n)
    (f : Fin n → ℝ) :
    ∑ c, givensMatrix j k a c * f c =
      if a = j then (Real.sqrt 2)⁻¹ * (f j + f k)
      else if a = k then (Real.sqrt 2)⁻¹ * (-f j + f k)
      else f a := by
  have hsum₂ : ∀ x y : ℝ, ∑ c : Fin n, (if c = j then x else if c = k then y else 0) * f c =
      x * f j + y * f k := fun x y ↦ by
    have hsplit : ∀ c : Fin n, (if c = j then x else if c = k then y else 0) * f c =
        (if c = j then x * f c else 0) + (if c = k then y * f c else 0) := fun c ↦ by
      by_cases hcj : c = j
      · subst hcj; simp [hjk]
      · by_cases hck : c = k
        · subst hck; simp [hcj]
        · simp [hcj, hck]
    simp [hsplit, Finset.sum_add_distrib]
  by_cases haj : a = j
  · subst haj
    have hfun : (fun c ↦ givensMatrix a k a c * f c) =
        fun c ↦ (if c = a then (Real.sqrt 2)⁻¹ else if c = k then (Real.sqrt 2)⁻¹ else 0) *
          f c := by ext c; simp [givensMatrix]
    simp_rw [hfun, hsum₂]; simp; ring
  · by_cases hak : a = k
    · subst hak
      have hfun : (fun c ↦ givensMatrix j a a c * f c) =
          fun c ↦ (if c = j then -(Real.sqrt 2)⁻¹ else if c = a then (Real.sqrt 2)⁻¹ else 0) *
            f c := by ext c; simp [givensMatrix, haj]
      simp_rw [hfun, hsum₂]; simp [haj]; ring
    · have hfun : (fun c ↦ givensMatrix j k a c * f c) = fun c ↦ if a = c then f c else 0 := by
        ext c; by_cases hac : a = c
        · subst hac; simp [givensMatrix, haj, hak]
        · simp [givensMatrix, haj, hak, hac]
      simp [hfun, haj, hak]

private def givensOrth {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨givensMatrix j k, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply, sum_givensMatrix_mul hjk]
    have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      rw [← sq, inv_pow, Real.sq_sqrt zero_le_two]; norm_num
    have hrow : ∀ r c, givensMatrix j k r c =
        if r = j then if c = j then (Real.sqrt 2)⁻¹ else if c = k then (Real.sqrt 2)⁻¹ else 0
        else if r = k then if c = j then -(Real.sqrt 2)⁻¹ else if c = k then (Real.sqrt 2)⁻¹ else 0
        else if r = c then 1 else 0 := fun _ _ ↦ rfl
    by_cases haj : a = j <;> by_cases hak : a = k <;>
      by_cases hbj : b = j <;> by_cases hbk : b = k
    all_goals simp only [hrow, haj, hak, hbj, hbk, hjk, hjk.symm, ↓reduceIte]
    all_goals try simp [Ne.symm hbj, Ne.symm hbk, eq_comm]
    all_goals linarith⟩

private lemma givensOrth_mul_entry_fst {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (c : Fin n) :
    (givensOrth j k hjk * U).1 j c = (Real.sqrt 2)⁻¹ * (U.1 j c + U.1 k c) := by
  change (givensMatrix j k * U.1) j c = _
  rw [Matrix.mul_apply, sum_givensMatrix_mul hjk j (fun r ↦ U.1 r c), ite_eq_left rfl]

private lemma haarOrth_integral_sq_entry {n : ℕ} (hn : 0 < n) (j l : Fin n) :
    ∫ U, (U.1 j l) ^ 2 ∂orthogonalHaarProbMeasure n = 1 / (n : ℝ) := by
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsame : ∀ r : Fin n,
      ∫ U, (U.1 r l) ^ 2 ∂orthogonalHaarProbMeasure n =
        ∫ U, (U.1 j l) ^ 2 ∂orthogonalHaarProbMeasure n :=
    fun r ↦ by
      rw [← integral_mul_left_eq_self (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 r l) ^ 2)
        (permOrth (Equiv.swap r j))]
      simp [permOrth_mul_entry]
  have hsum : ∑ r : Fin n, ∫ U, (U.1 r l) ^ 2 ∂orthogonalHaarProbMeasure n = 1 := by
    rw [← integral_finsetSum _ fun r _ ↦ by simpa [sq] using integrable_orth_prod₂ r l r l]
    have hcol : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ, ∑ r : Fin n, (U.1 r l) ^ 2 = 1 := fun U ↦ by
      simpa [Matrix.mul_apply, sq] using
        congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2) l) l
    simp [hcol]
  simp_rw [hsame] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact eq_div_of_mul_eq hnpos (by linarith)

private lemma haarOrth_fourth_moment_relations {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j ≠ k)
    (l : Fin n) :
    let A := ∫ U, (U.1 j l) ^ 4 ∂orthogonalHaarProbMeasure n
    let B := ∫ U, (U.1 j l) ^ 2 * (U.1 k l) ^ 2 ∂orthogonalHaarProbMeasure n
    A + ((n : ℝ) - 1) * B = 1 / (n : ℝ) ∧ A = 3 * B := by
  intro A B
  have hint4 : ∀ r : Fin n, Integrable (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
      (U.1 j l) ^ 2 * (U.1 r l) ^ 2) (orthogonalHaarProbMeasure n) := fun r ↦ by
    convert integrable_orth_prod₄ j l j l r l r l using 2; ring
  constructor
  · have hcol : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
        (U.1 j l) ^ 2 = (U.1 j l) ^ 2 * (U.1 j l) ^ 2 +
          ∑ r ∈ Finset.univ.erase j, (U.1 j l) ^ 2 * (U.1 r l) ^ 2 := fun U ↦ by
      have h1 : ∑ r : Fin n, (U.1 r l) ^ 2 = 1 := by
        simpa [Matrix.mul_apply, sq] using
          congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2) l) l
      calc
        (U.1 j l) ^ 2 = (U.1 j l) ^ 2 * ∑ r : Fin n, (U.1 r l) ^ 2 := by rw [h1, mul_one]
        _ = ∑ r : Fin n, (U.1 j l) ^ 2 * (U.1 r l) ^ 2 := Finset.mul_sum _ _ _
        _ = _ := (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    have hint_eq := integral_congr_ae (ae_of_all (orthogonalHaarProbMeasure n) hcol)
    rw [haarOrth_integral_sq_entry (by omega) j l,
      integral_add (hint4 j) (integrable_finsetSum _ fun r _ ↦ hint4 r),
      integral_finsetSum _ fun r _ ↦ hint4 r] at hint_eq
    have h4 : (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 j l) ^ 2 * (U.1 j l) ^ 2) =
        fun U ↦ (U.1 j l) ^ 4 := by ext U; ring
    have hsum_eq : ∑ r ∈ Finset.univ.erase j,
        ∫ U, (U.1 j l) ^ 2 * (U.1 r l) ^ 2 ∂orthogonalHaarProbMeasure n = ((n : ℝ) - 1) * B := by
      have hterm : ∀ r ∈ Finset.univ.erase j,
          ∫ U, (U.1 j l) ^ 2 * (U.1 r l) ^ 2 ∂orthogonalHaarProbMeasure n = B := fun r hr ↦ by
        rw [← integral_mul_left_eq_self
          (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 j l) ^ 2 * (U.1 r l) ^ 2)
          (permOrth (Equiv.swap r k))]
        simp only [permOrth_mul_entry, Equiv.swap_apply_of_ne_of_ne
          (Finset.mem_erase.mp hr).1.symm hjk, Equiv.swap_apply_left]; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [h4, hsum_eq] at hint_eq
    exact hint_eq.symm
  · have hgiv :
        A = ∫ U, ((Real.sqrt 2)⁻¹ * (U.1 j l + U.1 k l)) ^ 4 ∂orthogonalHaarProbMeasure n := by
      have h := integral_mul_left_eq_self (μ := orthogonalHaarProbMeasure n)
        (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 j l) ^ 4) (givensOrth j k hjk)
      simpa only [givensOrth_mul_entry_fst hjk] using h.symm
    let t1 : Matrix.orthogonalGroup (Fin n) ℝ → ℝ :=
      fun U ↦ (1 / 4 : ℝ) * ((U.1 j l) ^ 4 + (U.1 k l) ^ 4)
    let t2 : Matrix.orthogonalGroup (Fin n) ℝ → ℝ :=
      fun U ↦ (U.1 j l) ^ 3 * U.1 k l + U.1 j l * (U.1 k l) ^ 3
    let t3 : Matrix.orthogonalGroup (Fin n) ℝ → ℝ :=
      fun U ↦ (3 / 2 : ℝ) * ((U.1 j l) ^ 2 * (U.1 k l) ^ 2)
    have hpow4 : ∀ U, ((Real.sqrt 2)⁻¹ * (U.1 j l + U.1 k l)) ^ 4 = t1 U + t2 U + t3 U := fun U ↦ by
      have hs : (Real.sqrt 2)⁻¹ ^ 4 = (1 / 4 : ℝ) := by
        have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
          rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
        rw [show (Real.sqrt 2)⁻¹ ^ 4 = ((Real.sqrt 2)⁻¹ ^ 2) ^ 2 by ring, h2]; norm_num
      dsimp only [t1, t2, t3]; rw [mul_pow, hs]; ring
    have hj4 : Integrable (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 j l) ^ 4)
        (orthogonalHaarProbMeasure n) := by
      convert integrable_orth_prod₄ j l j l j l j l using 2; ring
    have hk4 : Integrable (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 k l) ^ 4)
        (orthogonalHaarProbMeasure n) := by
      convert integrable_orth_prod₄ k l k l k l k l using 2; ring
    have ht1 : Integrable t1 (orthogonalHaarProbMeasure n) := (hj4.add hk4).const_mul _
    have ht2 : Integrable t2 (orthogonalHaarProbMeasure n) :=
      (by convert integrable_orth_prod₄ j l j l j l k l using 2; ring :
        Integrable (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 j l) ^ 3 * U.1 k l) _).add
      (by convert integrable_orth_prod₄ j l k l k l k l using 2; ring)
    have ht3 : Integrable t3 (orthogonalHaarProbMeasure n) := (hint4 k).const_mul _
    have ht2_0 : ∫ U, t2 U ∂orthogonalHaarProbMeasure n = 0 := by
      refine integral_eq_zero_of_mul_left_eq_neg
        (g := TauCeti.orthogonalDiagonalReflection ℝ k) fun U ↦ ?_
      dsimp only [t2]; simp [diagRefl_mul_entry, hjk]; ring
    have hsame_k : ∫ U, (U.1 k l) ^ 4 ∂orthogonalHaarProbMeasure n = A := by
      rw [← integral_mul_left_eq_self (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 k l) ^ 4)
        (permOrth (Equiv.swap k j))]
      simp only [permOrth_mul_entry, Equiv.swap_apply_left]; rfl
    have ht1_val : ∫ U, t1 U ∂orthogonalHaarProbMeasure n = (1 / 2 : ℝ) * A := by
      dsimp only [t1]; rw [integral_const_mul, integral_add hj4 hk4, hsame_k]
      change (1 / 4 : ℝ) * (A + A) = _; ring
    have hlin : ∫ U, t1 U + t2 U + t3 U ∂orthogonalHaarProbMeasure n =
        (1 / 2 : ℝ) * A + 0 + (3 / 2 : ℝ) * B := by
      have ht12 : Integrable (fun U ↦ t1 U + t2 U) (orthogonalHaarProbMeasure n) := ht1.add ht2
      have ht1' : Integrable (fun U ↦ t1 U) (orthogonalHaarProbMeasure n) := ht1
      have ht2' : Integrable (fun U ↦ t2 U) (orthogonalHaarProbMeasure n) := ht2
      have ht3' : Integrable (fun U ↦ t3 U) (orthogonalHaarProbMeasure n) := ht3
      rw [integral_add ht12 ht3', integral_add ht1' ht2', ht1_val, ht2_0]
      change _ +
        (∫ U, (3 / 2 : ℝ) * ((U.1 j l) ^ 2 * (U.1 k l) ^ 2) ∂orthogonalHaarProbMeasure n) = _
      rw [integral_const_mul]
    linarith [hgiv, integral_congr_ae (ae_of_all (orthogonalHaarProbMeasure n) hpow4), hlin]

/-- Fourth moment of a single entry of a Haar-random orthogonal matrix:
$\mathbb{E}[U_{j,l}^4] = \frac{3}{n(n+2)}$ for $n \ge 2$. -/
theorem haarOrth_integral_sq_mul_sq_same {n : ℕ} (hn : 2 ≤ n) (j l : Fin n) :
    ∫ U, (U.1 j l) ^ 4 ∂orthogonalHaarProbMeasure n = 3 / ((n : ℝ) * ((n : ℝ) + 2)) := by
  obtain ⟨k, hjk⟩ : ∃ k : Fin n, j ≠ k :=
    if hj : j = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by rw [hj]; simp [Fin.ext_iff]⟩
    else ⟨⟨0, by omega⟩, hj⟩
  obtain ⟨h1, h2⟩ := haarOrth_fourth_moment_relations hn hjk l
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [h2] at h1
  have hB : ∫ U, (U.1 j l) ^ 2 * (U.1 k l) ^ 2 ∂orthogonalHaarProbMeasure n =
      1 / ((n : ℝ) * ((n : ℝ) + 2)) := by field_simp at h1 ⊢; linarith
  rw [h2, hB]; ring

/-- Same-column distinct-row fourth moment of a Haar-random orthogonal matrix:
$\mathbb{E}[U_{j,l}^2 U_{k,l}^2] = \frac{1}{n(n+2)}$ for $n \ge 2$ and $j \ne k$. -/
theorem haarOrth_integral_sq_mul_sq_diff_row {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j ≠ k)
    (l : Fin n) :
    ∫ U, (U.1 j l) ^ 2 * (U.1 k l) ^ 2 ∂orthogonalHaarProbMeasure n =
      1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
  obtain ⟨h1, h2⟩ := haarOrth_fourth_moment_relations hn hjk l
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [h2] at h1; field_simp at h1 ⊢; linarith

/-- Same-row distinct-column fourth moment of a Haar-random orthogonal matrix:
$\mathbb{E}[U_{j,l_1}^2 U_{j,l_2}^2] = \frac{1}{n(n+2)}$ for $n \ge 2$ and $l_1 \ne l_2$. -/
theorem haarOrth_integral_quad_diff_col {n : ℕ} (hn : 2 ≤ n) (j : Fin n) {l₁ l₂ : Fin n}
    (hl : l₁ ≠ l₂) :
    ∫ U, (U.1 j l₁) ^ 2 * (U.1 j l₂) ^ 2 ∂orthogonalHaarProbMeasure n =
      1 / ((n : ℝ) * ((n : ℝ) + 2)) := by
  rw [← integral_inv_eq_self (μ := orthogonalHaarProbMeasure n)
    (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 j l₁) ^ 2 * (U.1 j l₂) ^ 2)]
  simp_rw [inv_orth_entry]
  exact haarOrth_integral_sq_mul_sq_diff_row hn hl j

/-- Distinct-row distinct-column cross fourth moment of a Haar-random orthogonal matrix:
$\mathbb{E}[U_{j,l_1} U_{k,l_1} U_{j,l_2} U_{k,l_2}] = -\frac{1}{n(n-1)(n+2)}$
for $n \ge 2$, $j \ne k$, and $l_1 \ne l_2$. -/
theorem haarOrth_integral_cross_diff_col {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j ≠ k)
    {l₁ l₂ : Fin n} (hl : l₁ ≠ l₂) :
    ∫ U, U.1 j l₁ * U.1 k l₁ * U.1 j l₂ * U.1 k l₂ ∂orthogonalHaarProbMeasure n =
      -1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 2)) := by
  have hint : ∀ r : Fin n, Integrable (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
      U.1 j l₁ * U.1 r l₁ * U.1 j l₂ * U.1 r l₂) (orthogonalHaarProbMeasure n) :=
    fun r ↦ integrable_orth_prod₄ j l₁ r l₁ j l₂ r l₂
  have horth : ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
      (0 : ℝ) = U.1 j l₁ * U.1 j l₁ * U.1 j l₂ * U.1 j l₂ +
        ∑ r ∈ Finset.univ.erase j, U.1 j l₁ * U.1 r l₁ * U.1 j l₂ * U.1 r l₂ := fun U ↦ by
    have h0 : ∑ r : Fin n, U.1 r l₁ * U.1 r l₂ = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply_ne hl] using
        congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2) l₁) l₂
    calc
      (0 : ℝ) = (U.1 j l₁ * U.1 j l₂) * ∑ r : Fin n, U.1 r l₁ * U.1 r l₂ := by rw [h0, mul_zero]
      _ = ∑ r : Fin n, U.1 j l₁ * U.1 r l₁ * U.1 j l₂ * U.1 r l₂ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = _ := (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hsum_eq : ∑ r ∈ Finset.univ.erase j,
      ∫ U, U.1 j l₁ * U.1 r l₁ * U.1 j l₂ * U.1 r l₂ ∂orthogonalHaarProbMeasure n =
      ((n : ℝ) - 1) *
        ∫ U, U.1 j l₁ * U.1 k l₁ * U.1 j l₂ * U.1 k l₂ ∂orthogonalHaarProbMeasure n := by
    have hterm : ∀ r ∈ Finset.univ.erase j,
        ∫ U, U.1 j l₁ * U.1 r l₁ * U.1 j l₂ * U.1 r l₂ ∂orthogonalHaarProbMeasure n =
          ∫ U, U.1 j l₁ * U.1 k l₁ * U.1 j l₂ * U.1 k l₂ ∂orthogonalHaarProbMeasure n :=
      fun r hr ↦ by
      rw [← integral_mul_left_eq_self (μ := orthogonalHaarProbMeasure n)
        (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ U.1 j l₁ * U.1 r l₁ * U.1 j l₂ * U.1 r l₂)
        (permOrth (Equiv.swap r k))]
      simp [permOrth_mul_entry, Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hr).1.symm hjk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have h0 := integral_congr_ae (ae_of_all (orthogonalHaarProbMeasure n) horth)
  rw [integral_zero, integral_add (hint j) (integrable_finsetSum _ fun r _ ↦ hint r),
    integral_finsetSum _ fun r _ ↦ hint r, hsum_eq] at h0
  have hj_int : ∫ U, U.1 j l₁ * U.1 j l₁ * U.1 j l₂ * U.1 j l₂ ∂orthogonalHaarProbMeasure n =
      ∫ U, (U.1 j l₁) ^ 2 * (U.1 j l₂) ^ 2 ∂orthogonalHaarProbMeasure n :=
    integral_congr_ae (ae_of_all _ fun U ↦ by ring)
  rw [hj_int, haarOrth_integral_quad_diff_col hn j hl] at h0
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith [(show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)]
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp at h0 ⊢; linarith

private lemma integrable_mul_simplex {n : ℕ} (hn : 0 < n) (l₁ l₂ : Fin n) :
    Integrable (fun lam : EuclideanSpace ℝ (Fin n) ↦ lam l₁ * lam l₂) (simplexProbMeasure n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [simplexProbMeasure_def]
  refine (integrable_map_measure
    ((cont_euc l₁).mul (cont_euc l₂)).aestronglyMeasurable
    (continuous_const_smul (n : ℝ)).aemeasurable).mpr ?_
  have h1 := TauCeti.Probability.memLp_eval_dirichletMeasure (a := fun _ : Fin n ↦ (1 : ℝ)) l₁ 2
  have h2 := TauCeti.Probability.memLp_eval_dirichletMeasure (a := fun _ : Fin n ↦ (1 : ℝ)) l₂ 2
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (((n : ℝ) • x) l₁) * (((n : ℝ) • x) l₂)) =
      fun x ↦ (n : ℝ) ^ 2 * (x l₁ * x l₂) := by ext x; simp [PiLp.smul_apply]; ring
  change Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (((n : ℝ) • x) l₁) * (((n : ℝ) • x) l₂)) _
  rw [heq]
  exact (h1.integrable_mul h2).const_mul ((n : ℝ) ^ 2)

private lemma integrable_sq_simplex {n : ℕ} (hn : 0 < n) (l : Fin n) :
    Integrable (fun lam : EuclideanSpace ℝ (Fin n) ↦ (lam l) ^ 2) (simplexProbMeasure n) := by
  simpa [sq] using integrable_mul_simplex hn l l

private lemma integral_sub_one_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {X : α → ℝ} (h1 : Integrable X μ)
    (h2 : Integrable (fun a ↦ (X a) ^ 2) μ) :
    ∫ a, (X a - 1) ^ 2 ∂μ = (∫ a, (X a) ^ 2 ∂μ) - 2 * (∫ a, X a ∂μ) + 1 := by
  have hcongr : ∫ a, (X a - 1) ^ 2 ∂μ =
      ∫ a, (X a ^ 2 - 2 * X a) + (1 : ℝ) ∂μ :=
    integral_congr_ae (ae_of_all _ fun a ↦ by ring)
  have h1c : Integrable (fun a ↦ 2 * X a) μ := h1.const_mul 2
  have h12 : Integrable (fun a ↦ X a ^ 2 - 2 * X a) μ := h2.sub h1c
  rw [hcongr, integral_add h12 (integrable_const (1 : ℝ)), integral_sub h2 h1c,
    integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma expected_randomAnomalyCov_entry_sq_eval {n : ℕ} (hn : 0 < n) (j k : Fin n)
    (a b : ℝ)
    (ha : ∀ l : Fin n,
      (∫ U, (U.1 j l) ^ 2 * (U.1 k l) ^ 2 ∂orthogonalHaarProbMeasure n) *
        (∫ lam, (lam l) ^ 2 ∂simplexProbMeasure n) = a)
    (hb : ∀ l₁ : Fin n, ∀ l₂ ∈ Finset.univ.erase l₁,
      (∫ U, U.1 j l₁ * U.1 k l₁ * U.1 j l₂ * U.1 k l₂ ∂orthogonalHaarProbMeasure n) *
        (∫ lam, lam l₁ * lam l₂ ∂simplexProbMeasure n) = b) :
    ∫ p, (randomAnomalyCov p.1 p.2 j k) ^ 2 ∂randomAnomalyLaw n =
      (n : ℝ) * a + (n : ℝ) * (((n : ℝ) - 1) * b) := by
  have hsq : ∀ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n),
      (randomAnomalyCov p.1 p.2 j k) ^ 2 =
        (∑ l : Fin n, ((p.1.1 j l) ^ 2 * (p.1.1 k l) ^ 2) * (p.2 l) ^ 2) +
        ∑ l₁ : Fin n, ∑ l₂ ∈ Finset.univ.erase l₁,
          (p.1.1 j l₁ * p.1.1 k l₁ * p.1.1 j l₂ * p.1.1 k l₂) * (p.2 l₁ * p.2 l₂) := by
    intro p
    rw [randomAnomalyCov_apply, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ l₁ : Fin n,
        ∑ l₂ : Fin n, p.1.1 j l₁ * p.2 l₁ * p.1.1 k l₁ * (p.1.1 j l₂ * p.2 l₂ * p.1.1 k l₂) =
          ((p.1.1 j l₁) ^ 2 * (p.1.1 k l₁) ^ 2) * (p.2 l₁) ^ 2 +
            ∑ l₂ ∈ Finset.univ.erase l₁,
              (p.1.1 j l₁ * p.1.1 k l₁ * p.1.1 j l₂ * p.1.1 k l₂) * (p.2 l₁ * p.2 l₂) := by
      intro l₁
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₁)]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun l₂ _ ↦ by ring)
    simp_rw [hsplit]
    exact Finset.sum_add_distrib
  have hint_diag : ∀ l : Fin n, Integrable
      (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        ((p.1.1 j l) ^ 2 * (p.1.1 k l) ^ 2) * (p.2 l) ^ 2) (randomAnomalyLaw n) := fun l ↦
    integrable_prod_es hn
      (by
        have hfun : (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 j l) ^ 2 * (U.1 k l) ^ 2) =
            fun U ↦ U.1 j l * U.1 j l * U.1 k l * U.1 k l := by ext U; ring
        exact hfun ▸ integrable_orth_prod₄ j l j l k l k l)
      (integrable_sq_simplex hn l)
  have hint_off : ∀ l₁ l₂ : Fin n, Integrable
      (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        (p.1.1 j l₁ * p.1.1 k l₁ * p.1.1 j l₂ * p.1.1 k l₂) * (p.2 l₁ * p.2 l₂))
      (randomAnomalyLaw n) := fun l₁ l₂ ↦
    integrable_prod_es hn (integrable_orth_prod₄ j l₁ k l₁ j l₂ k l₂)
      (integrable_mul_simplex hn l₁ l₂)
  rw [integral_congr_ae (ae_of_all _ hsq),
    integral_add (integrable_finsetSum _ fun l _ ↦ hint_diag l)
      (integrable_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ hint_off l₁ l₂),
    integral_finsetSum _ fun l _ ↦ hint_diag l,
    integral_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦ hint_off l₁ l₂]
  have h1 : ∑ l : Fin n,
      ∫ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n),
        ((p.1.1 j l) ^ 2 * (p.1.1 k l) ^ 2) * (p.2 l) ^ 2 ∂randomAnomalyLaw n = (n : ℝ) * a := by
    have hterm : ∀ l : Fin n,
        ∫ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n),
          ((p.1.1 j l) ^ 2 * (p.1.1 k l) ^ 2) * (p.2 l) ^ 2 ∂randomAnomalyLaw n = a := fun l ↦ by
      rw [integral_prod_es hn (fun U ↦ (U.1 j l) ^ 2 * (U.1 k l) ^ 2) (fun lam ↦ (lam l) ^ 2),
        ha l]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ l₁ : Fin n, ∑ l₂ ∈ Finset.univ.erase l₁,
      ∫ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n),
        (p.1.1 j l₁ * p.1.1 k l₁ * p.1.1 j l₂ * p.1.1 k l₂) * (p.2 l₁ * p.2 l₂)
        ∂randomAnomalyLaw n = (n : ℝ) * (((n : ℝ) - 1) * b) := by
    have hinner : ∀ l₁ : Fin n, ∑ l₂ ∈ Finset.univ.erase l₁,
        ∫ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n),
          (p.1.1 j l₁ * p.1.1 k l₁ * p.1.1 j l₂ * p.1.1 k l₂) * (p.2 l₁ * p.2 l₂)
          ∂randomAnomalyLaw n = ((n : ℝ) - 1) * b := fun l₁ ↦ by
      have hterm : ∀ l₂ ∈ Finset.univ.erase l₁,
          ∫ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n),
            (p.1.1 j l₁ * p.1.1 k l₁ * p.1.1 j l₂ * p.1.1 k l₂) * (p.2 l₁ * p.2 l₂)
            ∂randomAnomalyLaw n = b := fun l₂ hl₂ ↦ by
        rw [integral_prod_es hn (fun U ↦ U.1 j l₁ * U.1 k l₁ * U.1 j l₂ * U.1 k l₂)
          (fun lam ↦ lam l₁ * lam l₂), hb l₁ l₂ hl₂]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ l₁), Finset.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_one]
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1]; congr 1
  calc
    ∑ l₁ : Fin n, ∫ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n),
        ∑ l₂ ∈ Finset.univ.erase l₁,
          (p.1.1 j l₁ * p.1.1 k l₁ * p.1.1 j l₂ * p.1.1 k l₂) * (p.2 l₁ * p.2 l₂)
        ∂randomAnomalyLaw n
      = ∑ l₁ : Fin n, ∑ l₂ ∈ Finset.univ.erase l₁,
          ∫ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n),
            (p.1.1 j l₁ * p.1.1 k l₁ * p.1.1 j l₂ * p.1.1 k l₂) * (p.2 l₁ * p.2 l₂)
          ∂randomAnomalyLaw n :=
          Finset.sum_congr rfl fun l₁ _ ↦ integral_finsetSum _ fun l₂ _ ↦ hint_off l₁ l₂
    _ = (n : ℝ) * (((n : ℝ) - 1) * b) := h2

/-- Exact diagonal variance of the random anomaly covariance matrix for $n \ge 2$:
$\mathbb{E}[(\Sigma^{\mathrm{ko}}_{j,j} - 1)^2] = \frac{2(n-1)}{(n+1)(n+2)}$. -/
theorem expected_randomAnomalyCov_diag_sub_one_sq {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    ∫ p, (randomAnomalyCov p.1 p.2 j j - 1) ^ 2 ∂randomAnomalyLaw n =
      2 * ((n : ℝ) - 1) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have : NeZero n := ⟨by omega⟩
  have hexp : ∫ p, randomAnomalyCov p.1 p.2 j j ∂randomAnomalyLaw n = 1 := by
    have h := congrFun (congrFun (expected_randomAnomalyCov (by omega)) j) j
    rw [integral_matrix_entry (fun r c ↦ integrable_randomAnomalyCov_entry n r c) j j] at h
    simpa using h
  have hsq_exp : ∫ p, (randomAnomalyCov p.1 p.2 j j) ^ 2 ∂randomAnomalyLaw n =
      (n : ℝ) * ((3 / ((n : ℝ) * ((n : ℝ) + 2))) * (2 * (n : ℝ) / ((n : ℝ) + 1))) +
      (n : ℝ) * (((n : ℝ) - 1) * ((1 / ((n : ℝ) * ((n : ℝ) + 2))) * ((n : ℝ) / ((n : ℝ) + 1)))) :=
    expected_randomAnomalyCov_entry_sq_eval (by omega) j j _ _
      (fun l ↦ by
        have h4 : (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦ (U.1 j l) ^ 2 * (U.1 j l) ^ 2) =
            fun U ↦ (U.1 j l) ^ 4 := by ext U; ring
        rw [h4, haarOrth_integral_sq_mul_sq_same hn j l, integral_sq_simplex (by omega) l])
      (fun l₁ l₂ hl₂ ↦ by
        have h4 : (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
            U.1 j l₁ * U.1 j l₁ * U.1 j l₂ * U.1 j l₂) =
            fun U ↦ (U.1 j l₁) ^ 2 * (U.1 j l₂) ^ 2 := by ext U; ring
        rw [h4, haarOrth_integral_quad_diff_col hn j (Finset.mem_erase.mp hl₂).1.symm,
          integral_mul_simplex_of_ne (by omega) (Finset.mem_erase.mp hl₂).1.symm])
  rw [integral_sub_one_sq (integrable_randomAnomalyCov_entry n j j)
    ((memLp_randomAnomalyCov_entry n j j 2).integrable_sq), hexp, hsq_exp]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

/-- Exact off-diagonal second moment of the random anomaly covariance matrix for $n \ge 2$ and
$j \ne k$: $\mathbb{E}[(\Sigma^{\mathrm{ko}}_{j,k})^2] = \frac{n}{(n+1)(n+2)}$. -/
theorem expected_randomAnomalyCov_offdiag_sq {n : ℕ} (hn : 2 ≤ n) {j k : Fin n} (hjk : j ≠ k) :
    ∫ p, (randomAnomalyCov p.1 p.2 j k) ^ 2 ∂randomAnomalyLaw n =
      (n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  rw [expected_randomAnomalyCov_entry_sq_eval (by omega) j k
    ((1 / ((n : ℝ) * ((n : ℝ) + 2))) * (2 * (n : ℝ) / ((n : ℝ) + 1)))
    ((-1 / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 2))) * ((n : ℝ) / ((n : ℝ) + 1)))
    (fun l ↦ by
      rw [haarOrth_integral_sq_mul_sq_diff_row hn hjk l, integral_sq_simplex (by omega) l])
    (fun l₁ l₂ hl₂ ↦ by
      rw [haarOrth_integral_cross_diff_col hn hjk (Finset.mem_erase.mp hl₂).1.symm,
        integral_mul_simplex_of_ne (by omega) (Finset.mem_erase.mp hl₂).1.symm])]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by linarith [(show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

/-- Uniform entrywise mean-square bound
$\mathbb{E}[(\Sigma^{\mathrm{ko}}_{j,k} - (I_n)_{j,k})^2] \le \frac{2}{n+1}$
for all $n \ge 1$ and all $j, k$. -/
theorem expected_randomAnomalyCov_entry_sub_one_sq {n : ℕ} (hn : 1 ≤ n) (j k : Fin n) :
    ∫ p, (randomAnomalyCov p.1 p.2 j k - (1 : Matrix (Fin n) (Fin n) ℝ) j k) ^ 2
      ∂randomAnomalyLaw n ≤ 2 / ((n : ℝ) + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain rfl := Subsingleton.elim j k
    have hae : (fun p : Matrix.orthogonalGroup (Fin 1) ℝ × EuclideanSpace ℝ (Fin 1) ↦
        (randomAnomalyCov p.1 p.2 j j - (1 : Matrix (Fin 1) (Fin 1) ℝ) j j) ^ 2)
        =ᵐ[randomAnomalyLaw 1] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_mem_scaledSimplex_prod Nat.zero_lt_one] with p hp
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      have hcol : (p.1.1 0 0) ^ 2 = 1 := by
        simpa [Matrix.mul_apply, sq] using
          congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 1) ℝ).mp p.1.2) 0) 0
      have hlam : p.2 0 = 1 := by simpa using hp.2
      rw [randomAnomalyCov_apply, Matrix.one_apply_eq, Fin.sum_univ_one, hlam]
      calc
        (p.1.1 0 0 * 1 * p.1.1 0 0 - 1) ^ 2 = ((p.1.1 0 0) ^ 2 - 1) ^ 2 := by ring
        _ = 0 := by rw [hcol]; norm_num
    rw [integral_congr_ae hae, integral_zero]; positivity
  · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2p : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.one_apply_eq]
      rw [expected_randomAnomalyCov_diag_sub_one_sq hn2 j,
        div_le_div_iff₀ (mul_pos hn1 hn2p) hn1]
      nlinarith
    · simp only [Matrix.one_apply_ne hjk, sub_zero]
      rw [expected_randomAnomalyCov_offdiag_sq hn2 hjk, div_le_div_iff₀ (mul_pos hn1 hn2p) hn1]
      nlinarith

/-- Expected squared Frobenius deviation from the identity matrix for $n \ge 1$:
$\mathbb{E}[\mathrm{tr}((\Sigma^{\mathrm{ko}} - I_n)^2)] = \frac{n(n-1)}{n+1}$. -/
theorem expected_trace_sq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ∫ p, ((randomAnomalyCov p.1 p.2 - 1) * (randomAnomalyCov p.1 p.2 - 1)).trace
      ∂randomAnomalyLaw n = (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
  have : NeZero n := ⟨by omega⟩
  have htr : ∀ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n),
      ((randomAnomalyCov p.1 p.2 - 1) * (randomAnomalyCov p.1 p.2 - 1)).trace =
        ∑ l : Fin n, (1 : ℝ) * (p.2 l - 1) ^ 2 := fun p ↦ by
    have horth1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp p.1.2
    have horth2 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp p.1.2
    have hsub : randomAnomalyCov p.1 p.2 - 1 =
        p.1.1 * (Matrix.diagonal p.2.ofLp - 1) * p.1.1ᵀ := by
      rw [randomAnomalyCov_def]
      nth_rw 1 [show (1 : Matrix (Fin n) (Fin n) ℝ) = p.1.1 * 1 * p.1.1ᵀ by
        rw [mul_one, horth1]]
      simp [mul_sub, sub_mul]
    have hprod : (randomAnomalyCov p.1 p.2 - 1) * (randomAnomalyCov p.1 p.2 - 1) =
        p.1.1 * ((Matrix.diagonal p.2.ofLp - 1) * (Matrix.diagonal p.2.ofLp - 1)) * p.1.1ᵀ := by
      rw [hsub]
      calc
        p.1.1 * (Matrix.diagonal p.2.ofLp - 1) * p.1.1ᵀ *
            (p.1.1 * (Matrix.diagonal p.2.ofLp - 1) * p.1.1ᵀ) =
            p.1.1 * (Matrix.diagonal p.2.ofLp - 1) * (p.1.1ᵀ * p.1.1) *
              (Matrix.diagonal p.2.ofLp - 1) * p.1.1ᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [horth2, mul_one]; simp only [Matrix.mul_assoc]
    have hdiag_sub : Matrix.diagonal p.2.ofLp - (1 : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal fun l ↦ p.2.ofLp l - 1 := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [hprod, Matrix.trace_mul_cycle, horth2, one_mul, hdiag_sub, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hint_sub : ∀ l : Fin n,
      Integrable (fun lam : EuclideanSpace ℝ (Fin n) ↦ (lam l - 1) ^ 2) (simplexProbMeasure n) :=
    fun l ↦ by
      rw [show (fun lam : EuclideanSpace ℝ (Fin n) ↦ (lam l - 1) ^ 2) =
        fun lam ↦ (lam l) ^ 2 - 2 * lam l + 1 by ext lam; ring]
      exact ((integrable_sq_simplex hn l).sub
        ((integrable_eval_simplex hn l).const_mul 2)).add (integrable_const 1)
  have hint_prod : ∀ l ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        (1 : ℝ) * (p.2 l - 1) ^ 2) (randomAnomalyLaw n) := fun l _ ↦
    integrable_prod_es hn (integrable_const 1) (hint_sub l)
  have hterm : ∀ l : Fin n,
      ∫ p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n),
        (1 : ℝ) * (p.2 l - 1) ^ 2 ∂randomAnomalyLaw n = ((n : ℝ) - 1) / ((n : ℝ) + 1) := fun l ↦ by
    rw [integral_prod_es hn (fun _ : Matrix.orthogonalGroup (Fin n) ℝ ↦ (1 : ℝ))
      (fun lam : EuclideanSpace ℝ (Fin n) ↦ (lam l - 1) ^ 2),
      integral_const, probReal_univ, one_smul, one_mul,
      integral_sub_one_sq (integrable_eval_simplex hn l) (integrable_sq_simplex hn l),
      integral_sq_simplex hn l, integral_eval_simplex hn l]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  simp_rw [htr]
  rw [integral_finsetSum _ hint_prod]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Chebyshev concentration bound for each entry of the random anomaly covariance matrix:
for all $n \ge 1$, $j, k$, and $\varepsilon > 0$,
$\mathbb{P}(|\Sigma^{\mathrm{ko}}_{j,k} - (I_n)_{j,k}| \ge \varepsilon)
\le \frac{2}{(n+1)\varepsilon^2}$. -/
theorem theorem2_entry_prob_bound {n : ℕ} (hn : 1 ≤ n) (j k : Fin n) {ε : ℝ} (hε : 0 < ε) :
    (randomAnomalyLaw n).real
      {p | ε ≤ |randomAnomalyCov p.1 p.2 j k - (1 : Matrix (Fin n) (Fin n) ℝ) j k|} ≤
      2 / (((n : ℝ) + 1) * ε ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  let X : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ randomAnomalyCov p.1 p.2 j k - (1 : Matrix (Fin n) (Fin n) ℝ) j k
  have hsub : {p | ε ≤ |X p|} ⊆ {p | ε ^ 2 ≤ (X p) ^ 2} := fun p (hp : ε ≤ |X p|) ↦
    show ε ^ 2 ≤ (X p) ^ 2 from sq_le_sq.mpr (by rwa [abs_of_pos hε])
  have hint : Integrable (fun p ↦ (X p) ^ 2) (randomAnomalyLaw n) :=
    ((memLp_randomAnomalyCov_entry n j k 2).sub (memLp_const _)).integrable_sq
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p ↦ sq_nonneg (X p))
    hint (ε ^ 2)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  calc
    (randomAnomalyLaw n).real {p | ε ≤ |X p|} ≤
        (randomAnomalyLaw n).real {p | ε ^ 2 ≤ (X p) ^ 2} := measureReal_mono hsub
    _ ≤ (∫ p, (X p) ^ 2 ∂randomAnomalyLaw n) / ε ^ 2 := (le_div_iff₀' hε2).mpr hmarkov
    _ ≤ (2 / ((n : ℝ) + 1)) / ε ^ 2 :=
      div_le_div_of_nonneg_right (expected_randomAnomalyCov_entry_sub_one_sq hn j k) hε2.le
    _ = 2 / (((n : ℝ) + 1) * ε ^ 2) := div_div _ _ _

/-- Asymptotic convergence in probability of the random anomaly covariance matrix to the identity
matrix as the dimension grows: for any sequence of coordinate pairs $(j_n, k_n)$ and any
$\varepsilon > 0$,
$\mathbb{P}(|\Sigma^{\mathrm{ko}}_{j_n,k_n} - (I_{n+1})_{j_n,k_n}| \ge \varepsilon) \to 0$
as $n \to \infty$. -/
theorem theorem2_covko_tendsto_in_probability (j k : (n : ℕ) → Fin (n + 1))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦ (randomAnomalyLaw (n + 1)).real
        {p | ε ≤ |randomAnomalyCov p.1 p.2 (j n) (k n) -
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j n) (k n)|})
      Filter.atTop (nhds 0) := by
  have hden : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1) * ε ^ 2)
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
    exact ((h1.atTop_mul_const (sq_pos_of_pos hε))).congr fun n ↦ by push_cast; ring
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ theorem2_entry_prob_bound (Nat.le_add_left 1 n) (j n) (k n) hε)
    (tendsto_const_nhds.div_atTop hden)

end Papers.arxiv_2110_02579
