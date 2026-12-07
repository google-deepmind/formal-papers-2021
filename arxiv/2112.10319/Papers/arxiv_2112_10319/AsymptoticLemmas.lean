module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, Lennart
   Ljung, "Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite
   Impulse Response Model", arXiv:2112.10319, https://arxiv.org/abs/2112.10319. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yue Ju, Tianshi Chen, Biqiang Mu, and
Lennart Ljung, "A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator
for Finite Impulse Response Model", arXiv:2112.10319 (v2), https://arxiv.org/abs/2112.10319.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2112_10319.ConvergenceTools

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Appendix B Asymptotic Convergence Lemmas for Regularized FIR Least Squares

This module formalizes the remaining stochastic convergence, Slutsky, continuous-mapping, strong
law, squeeze, uniform-evaluation, and moment-convergence lemmas from Appendix B of the tutorial by
Ju, Chen, Mu, and Ljung (`arXiv:2112.10319v2`).

## Main declarations

* `FIRLeastSquares.posSemidef_of_tendsto_secondMoment`,
  `FIRLeastSquares.tendstoInDistribution_sum_mDependent_clt`: automatic positive semidefiniteness of
  limiting second-moment matrices and the unconditional $M$-dependent multivariate central limit
  theorem.
* `FIRLeastSquares.tendsto_multivariateCdf_sum_of_continuousAt`,
  `FIRLeastSquares.tendstoInDistribution_sum_multivariateGaussian_of_l2_approx`,
  `FIRLeastSquares.exists_sum_limit_not_tendsto_multivariateCdf_at_discontinuity`: the $L^2$
  approximation sum limit theorem at continuity points of the limiting joint cumulative distribution
  function, its multivariate Gaussian weak-convergence and second-moment counterpart, and a
  discontinuity-point counterexample.
* `FIRLeastSquares.isBigOP_one_of_tendstoInDistribution`,
  `FIRLeastSquares.isBigOP_of_tendstoInDistribution_smul`,
  `FIRLeastSquares.isBigOP_of_tendstoAE_smul`: boundedness in probability $O_p(1)$ and $O_p(a_N)$
  from convergence in distribution and almost sure convergence.
* `FIRLeastSquares.TendstoAE.tendstoInProb`,
  `FIRLeastSquares.TendstoInProb.tendstoInDistribution`,
  `FIRLeastSquares.tendstoInProb_const_iff_tendstoInDistribution`: implications between almost sure
  convergence, convergence in probability, and convergence in distribution, and equivalence of
  convergence in probability and in distribution to a constant.
* `FIRLeastSquares.tendstoAE_comp_of_continuousOn_ae`,
  `FIRLeastSquares.tendstoInProb_comp_of_continuousOn_ae`,
  `FIRLeastSquares.tendstoInDistribution_comp_of_continuousOn_ae`: Mann–Wald continuous mapping
  theorems for almost sure convergence, convergence in probability, and convergence in distribution.
* `FIRLeastSquares.tendstoInDistribution_add_of_tendstoInDistribution_const`,
  `FIRLeastSquares.tendstoInDistribution_smul_of_tendstoInDistribution_const`,
  `FIRLeastSquares.tendstoInDistribution_mul_of_tendstoInDistribution_const`,
  `FIRLeastSquares.tendstoInDistribution_inv_smul_of_tendstoInDistribution_const`,
  `FIRLeastSquares.tendstoInDistribution_div_of_tendstoInDistribution_const`: Slutsky's perturbation
  theorems for sums, products, scalar multiples, inverse-scalar multiples, and quotients.
* `FIRLeastSquares.tendstoAE_avg_of_iid`,
  `FIRLeastSquares.tendstoInDistribution_of_le_of_le`,
  `FIRLeastSquares.tendstoAE_eval_of_uniform_tendstoAE`,
  `FIRLeastSquares.tendstoAE_eval_of_sSup_dist_tendstoAE`: Kolmogorov's strong law of large numbers,
  the distributional squeeze theorem, and almost sure convergence at a convergent random argument.
* `FIRLeastSquares.tendsto_integral_pow_of_tendstoInDistribution_of_bdd`,
  `FIRLeastSquares.tendsto_integral_of_tendstoInDistribution_of_norm_sq_le`,
  `FIRLeastSquares.tendsto_secondMoment_of_tendstoInDistribution_of_norm_pow_four_le`,
  `FIRLeastSquares.tendsto_matrix_secondMoment_of_tendstoInDistribution_of_norm_pow_four_le`,
  `FIRLeastSquares.integral_pow_le_of_ae_abs_le`: scalar and multivariate moment convergence under
  distributional convergence and uniform moment bounds, together with moment bounds for
  almost-everywhere bounded nonnegative random variables.

## Source correspondence

* Appendix B (`Tutorial_ls_estimator.tex`, lines 1396–1582, 1613–1644, 1673–1789):
  * `\label{lem:CLT for M-dependent sequence}`:
    `FIRLeastSquares.posSemidef_of_tendsto_secondMoment`,
    `FIRLeastSquares.tendstoInDistribution_sum_mDependent_clt`.
  * `\label{lem:Limiting theorem of sum}`:
    `FIRLeastSquares.tendsto_multivariateCdf_sum_of_continuousAt`,
    `FIRLeastSquares.tendstoInDistribution_sum_multivariateGaussian_of_l2_approx`,
    `FIRLeastSquares.exists_sum_limit_not_tendsto_multivariateCdf_at_discontinuity`.
  * `\label{lemma:convergence in distribution and tightness}`:
    `FIRLeastSquares.isBigOP_one_of_tendstoInDistribution`,
    `FIRLeastSquares.isBigOP_of_tendstoInDistribution_smul`,
    `FIRLeastSquares.isBigOP_of_tendstoAE_smul`.
  * `\label{lemma:continuous mapping theorem for vector case}`:
    `FIRLeastSquares.tendstoInDistribution_comp_of_continuousOn_ae`,
    `FIRLeastSquares.tendstoInProb_comp_of_continuousOn_ae`,
    `FIRLeastSquares.tendstoAE_comp_of_continuousOn_ae`.
  * `\label{lemma:Relationships between modes of convergence}`:
    `FIRLeastSquares.TendstoAE.tendstoInProb`,
    `FIRLeastSquares.TendstoInProb.tendstoInDistribution`,
    `FIRLeastSquares.tendstoInProb_const_iff_tendstoInDistribution`.
  * `\label{lemma:Slutsky Theorem}`:
    `FIRLeastSquares.tendstoInDistribution_add_of_tendstoInDistribution_const`,
    `FIRLeastSquares.tendstoInDistribution_smul_of_tendstoInDistribution_const`,
    `FIRLeastSquares.tendstoInDistribution_mul_of_tendstoInDistribution_const`,
    `FIRLeastSquares.tendstoInDistribution_inv_smul_of_tendstoInDistribution_const`,
    `FIRLeastSquares.tendstoInDistribution_div_of_tendstoInDistribution_const`.
  * `\label{lem:kolmogorov strong law}`:
    `FIRLeastSquares.tendstoAE_avg_of_iid`.
  * `\label{lemma:squeeze theorem}`:
    `FIRLeastSquares.tendstoInDistribution_of_le_of_le`.
  * `\label{lemma:almost sure convergence of a function at convergent estimate}`:
    `FIRLeastSquares.tendstoAE_eval_of_uniform_tendstoAE`,
    `FIRLeastSquares.tendstoAE_eval_of_sSup_dist_tendstoAE`.
  * `\label{lem:relationship of convergence in dist and convergence of moments for scalars}`:
    `FIRLeastSquares.tendsto_integral_pow_of_tendstoInDistribution_of_bdd`.
  * `\label{lem:relationship of convergence in dist and convergence of expectation for multidim}`:
    `FIRLeastSquares.tendsto_integral_of_tendstoInDistribution_of_norm_sq_le`.
  * `\label{lem:relationship of convergence in dist and convergence of moments for multidim}`:
    `FIRLeastSquares.tendsto_secondMoment_of_tendstoInDistribution_of_norm_pow_four_le`,
    `FIRLeastSquares.tendsto_matrix_secondMoment_of_tendstoInDistribution_of_norm_pow_four_le`.
  * `\label{lem:relationship of essentially boundedness and bounded expectation for positive rv}`:
    `FIRLeastSquares.integral_pow_le_of_ae_abs_le`.

## Formalization Notes

* Statement discrepancy in `\label{lem:Limiting theorem of sum}` (`arXiv:2112.10319v2`, lines
  1419–1437): the pointwise cumulative-distribution conclusion $\lim_{N \to \infty} \Pr\{S_N \le z\}
  = F(z)$ requires $z$ to be a continuity point of the limiting function $F$ (as in Ljung 1999,
  Lemma 9.A2). In `arXiv:2112.10319v2` this lemma is applied exclusively to centered Gaussian
  limits (`Tutorial_ls_estimator.tex`, lines 786–793), where weak convergence holds unconditionally;
  `FIRLeastSquares.tendsto_multivariateCdf_sum_of_continuousAt` adds `ContinuousAt F z`,
  `FIRLeastSquares.tendstoInDistribution_sum_multivariateGaussian_of_l2_approx` proves the
  unconditional multivariate Gaussian convergence in distribution, and
  `FIRLeastSquares.exists_sum_limit_not_tendsto_multivariateCdf_at_discontinuity` exhibits a
  discontinuity-point counterexample.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 1. Positive Semidefiniteness of Limiting Second Moments and $M$-Dependent CLT -/

section MDependentWrapper

private lemma abs_coord_le_norm {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) (i : ι) :
    |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- If `x N : Ω N → EuclideanSpace ℝ ι` is square-integrable under `P N` for each `N` and its
entrywise second moments converge to `Q : Matrix ι ι ℝ`, then `Q` is symmetric positive
semidefinite. -/
theorem posSemidef_of_tendsto_secondMoment {ι : Type*} [Fintype ι]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)}
    {x : (N : ℕ) → Ω N → EuclideanSpace ℝ ι} {Q : Matrix ι ι ℝ}
    (hLp : ∀ N, MemLp (x N) 2 (P N))
    (hcov : ∀ a b : ι, Tendsto (fun N ↦ ∫ ω, x N ω a * x N ω b ∂P N) atTop (𝓝 (Q a b))) :
    Q.PosSemidef := by
  have hsymm : Q.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial]
    refine tendsto_nhds_unique (hcov b a) ((hcov a b).congr fun N ↦ ?_)
    exact integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm (x N ω a) (x N ω b))
  refine ⟨hsymm, fun v ↦ ?_⟩
  have hsum_eq : (v.sum fun a va ↦ v.sum fun b vb ↦ star va * Q a b * vb) =
      ∑ a : ι, ∑ b : ι, v a * v b * Q a b := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [star_trivial]; ring
  rw [hsum_eq]
  have hquad_lim : Tendsto
      (fun N ↦ ∑ a : ι, ∑ b : ι, v a * v b * ∫ ω, x N ω a * x N ω b ∂P N) atTop
      (𝓝 (∑ a : ι, ∑ b : ι, v a * v b * Q a b)) :=
    tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_finsetSum Finset.univ fun b _ ↦
      (hcov a b).const_mul (v a * v b)
  refine ge_of_tendsto hquad_lim (Eventually.of_forall fun N ↦ ?_)
  have hint_ab (a b : ι) : Integrable (fun ω ↦ v a * v b * (x N ω a * x N ω b)) (P N) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hLp N)).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (hLp N))).const_mul _
  have h_eq : (∑ a : ι, ∑ b : ι, v a * v b * ∫ ω, x N ω a * x N ω b ∂P N) =
      ∫ ω, (∑ a : ι, v a * x N ω a) ^ 2 ∂P N := by
    have hpt (ω : Ω N) : (∑ a : ι, v a * x N ω a) ^ 2 =
        ∑ a : ι, ∑ b : ι, v a * v b * (x N ω a * x N ω b) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hint_ab a b]
    exact (Finset.sum_congr rfl fun a _ ↦ (integral_finsetSum Finset.univ fun b _ ↦
      hint_ab a b).trans (Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _)).symm
  rw [h_eq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- **Unconditional $M$-dependent multivariate central limit theorem**: if `(x N t)_{1 ≤ t ≤ N}` in
`EuclideanSpace ℝ ι` is centered, satisfies `IsMDependentArray M x μ`, has eventually bounded sum of
squared norms and vanishing `(2 + δ)`-moment sum (`δ > 0`), and the second-moment matrix of
`Z N = ∑ t ∈ Finset.Icc 1 N, x N t` converges entrywise to `Q_z`, then `Q_z` is positive
semidefinite and `Z N` converges in distribution to `multivariateGaussian 0 Q_z`. -/
theorem tendstoInDistribution_sum_mDependent_clt {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : ℕ} {x : ℕ → ℕ → Ω → EuclideanSpace ℝ ι} {Q_z : Matrix ι ι ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hind : IsMDependentArray M x μ)
    (hx_rpow : ∀ N, ∀ t ∈ Finset.Icc 1 N, MemLp (x N t) (ENNReal.ofReal (2 + δ)) μ)
    (hmean : ∀ N, ∀ t ∈ Finset.Icc 1 N, ∫ ω, x N t ω ∂μ = 0)
    (h2_bound : ∃ C₂ : ℝ, ∀ᶠ N in atTop,
      ∑ t ∈ Finset.Icc 1 N, ∫ ω, ‖x N t ω‖ ^ 2 ∂μ ≤ C₂)
    (hmom_tendsto : Tendsto
      (fun N ↦ ∑ t ∈ Finset.Icc 1 N, ∫ ω, ‖x N t ω‖ ^ (2 + δ) ∂μ) atTop (𝓝 0))
    (hcov : ∀ a b : ι, Tendsto (fun N ↦ ∫ ω,
        (∑ t ∈ Finset.Icc 1 N, x N t ω) a * (∑ t ∈ Finset.Icc 1 N, x N t ω) b ∂μ)
      atTop (𝓝 (Q_z a b))) :
    Q_z.PosSemidef ∧
      TendstoInDistribution (fun N ω ↦ ∑ t ∈ Finset.Icc 1 N, x N t ω) atTop id
        (fun _ ↦ μ) (multivariateGaussian 0 Q_z) := by
  have h2_le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hZ_Lp (N : ℕ) : MemLp (fun ω ↦ ∑ t ∈ Finset.Icc 1 N, x N t ω) 2 μ := by
    have hsub : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
        MemLp (fun ω ↦ ∑ t ∈ S, x N t ω) 2 μ := by
      intro S
      classical
      refine Finset.induction_on S (fun _ ↦ by simp) fun t s hts ih hs ↦ ?_
      have hadd : MemLp (fun ω ↦ x N t ω + ∑ u ∈ s, x N u ω) 2 μ :=
        ((hx_rpow N t (hs (Finset.mem_insert_self t s))).mono_exponent h2_le).add
          (ih fun u hu ↦ hs (Finset.mem_insert_of_mem hu))
      simpa only [Finset.sum_insert hts] using hadd
    exact hsub (Finset.Icc 1 N) Finset.Subset.rfl
  have hQ_psd : Q_z.PosSemidef := posSemidef_of_tendsto_secondMoment hZ_Lp hcov
  exact ⟨hQ_psd, tendstoInDistribution_sum_mDependent_multivariateGaussian hQ_psd hδ
    (isMDependentArray_iff.mp hind) hx_rpow hmean h2_bound hmom_tendsto hcov HasLaw.id⟩

end MDependentWrapper

/-! ### 2. Limiting Theorem of a Sum Under Vanishing $L^2$ Remainders -/

section SumLimitTheorem

/-- **Limiting cumulative distribution theorem for sums with $L^2$-small remainders**: if for all
`M ≥ 1` and `N ≥ 1`, `S N = Z M N + X M N` on a probability space `(Ω, μ)` with
`∫ ω, ‖X M N ω‖ ^ 2 ∂μ ≤ C M` and `C M → 0`, the joint cumulative distribution functions of
`Z M N` converge pointwise as `N → ∞` to `F_M M`, `F_M M` converges pointwise as `M → ∞` to `F`,
and `F` is continuous at `z`, then `multivariateCdf (fun ω ↦ (S N ω).ofLp) μ z → F z`. -/
theorem tendsto_multivariateCdf_sum_of_continuousAt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {Z X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {C : ℕ → ℝ} {F_M : ℕ → (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → ℝ} {z : Fin d → ℝ}
    (hS : ∀ M ≥ 1, ∀ N ≥ 1, ∀ ω, S N ω = Z M N ω + X M N ω)
    (hX_Lp : ∀ M ≥ 1, ∀ N ≥ 1, MemLp (X M N) 2 μ)
    (hX_bound : ∀ M ≥ 1, ∀ N ≥ 1, ∫ ω, ‖X M N ω‖ ^ 2 ∂μ ≤ C M)
    (hC : Tendsto C atTop (𝓝 0))
    (hZ_lim : ∀ M ≥ 1, ∀ w,
      Tendsto (fun N ↦ multivariateCdf (fun ω ↦ (Z M N ω).ofLp) μ w) atTop (𝓝 (F_M M w)))
    (hFM_lim : ∀ w, Tendsto (fun M ↦ F_M M w) atTop (𝓝 (F w)))
    (hF_cont : ContinuousAt F z) :
    Tendsto (fun N ↦ multivariateCdf (fun ω ↦ (S N ω).ofLp) μ z) atTop (𝓝 (F z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hshift_cont : ContinuousAt (fun t : ℝ ↦ F (fun i ↦ z i + t)) 0 := by
    have h1 : ContinuousAt F (fun i ↦ z i + (0 : ℝ)) := by simpa only [add_zero] using hF_cont
    exact h1.comp (continuous_pi fun _ ↦ continuous_const.add continuous_id).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hshift_cont (ε / 3) (by positivity)
  let η : ℝ := δ / 2
  have hη_pos : 0 < η := half_pos hδ_pos
  let zPlus : Fin d → ℝ := fun i ↦ z i + η
  let zMinus : Fin d → ℝ := fun i ↦ z i - η
  have hF_plus : |F zPlus - F z| < ε / 3 := by
    have hη_lt : dist η 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]; dsimp only [η]; linarith
    simpa only [zPlus, add_zero, Real.dist_eq] using hδ hη_lt
  have hF_minus : |F zMinus - F z| < ε / 3 := by
    have hη_lt : dist (-η) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη_pos]; dsimp only [η]; linarith
    simpa only [zMinus, sub_eq_add_neg, add_zero, Real.dist_eq] using hδ hη_lt
  have hC_div : Tendsto (fun M ↦ C M / η ^ 2) atTop (𝓝 0) := by
    simpa only [zero_div] using hC.div_const (η ^ 2)
  obtain ⟨M, ⟨⟨hM1, hM_plus, hM_minus⟩, hM_C⟩⟩ :=
    (((eventually_ge_atTop 1).and
      ((Metric.tendsto_nhds.mp (hFM_lim zPlus) (ε / 3) (by positivity)).and
        (Metric.tendsto_nhds.mp (hFM_lim zMinus) (ε / 3) (by positivity)))).and
      ((tendsto_order.mp hC_div).2 (ε / 6) (by positivity))).exists
  filter_upwards [eventually_ge_atTop 1,
    Metric.tendsto_nhds.mp (hZ_lim M hM1 zPlus) (ε / 6) (by positivity),
    Metric.tendsto_nhds.mp (hZ_lim M hM1 zMinus) (ε / 6) (by positivity)]
    with N hN1 hZN_plus hZN_minus
  have htail : μ.real {ω | η < ‖X M N ω‖} ≤ C M / η ^ 2 := by
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hnorm_Lp : MemLp (fun ω ↦ ‖X M N ω‖) (ENNReal.ofReal 2) μ :=
      h2.symm ▸ (hX_Lp M hM1 N hN1).norm
    have hm := markov_ineq_rpow zero_lt_two hη_pos hnorm_Lp
    have h_eq : (∫ ω, |‖X M N ω‖| ^ (2 : ℝ) ∂μ) = ∫ ω, ‖X M N ω‖ ^ 2 ∂μ :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (norm_nonneg _), Real.rpow_two])
    have hset : {ω | η < |‖X M N ω‖|} = {ω | η < ‖X M N ω‖} := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, abs_of_nonneg (norm_nonneg _)]
    rw [hset, h_eq, Real.rpow_two] at hm
    exact hm.trans (div_le_div_of_nonneg_right (hX_bound M hM1 N hN1) (sq_nonneg η))
  have h_upper : multivariateCdf (fun ω ↦ (S N ω).ofLp) μ z ≤
      multivariateCdf (fun ω ↦ (Z M N ω).ofLp) μ zPlus + μ.real {ω | η < ‖X M N ω‖} := by
    rw [multivariateCdf_apply, multivariateCdf_apply]
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_cases hgt : η < ‖X M N ω‖
    · exact Or.inr hgt
    · refine Or.inl fun i ↦ ?_
      have hS_eq : (S N ω).ofLp i = (Z M N ω).ofLp i + (X M N ω).ofLp i :=
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) (hS M hM1 N hN1 ω)
      linarith [hω i, (abs_le.mp ((abs_coord_le_norm (X M N ω) i).trans (not_lt.mp hgt))).1]
  have h_lower : multivariateCdf (fun ω ↦ (Z M N ω).ofLp) μ zMinus ≤
      multivariateCdf (fun ω ↦ (S N ω).ofLp) μ z + μ.real {ω | η < ‖X M N ω‖} := by
    rw [multivariateCdf_apply, multivariateCdf_apply]
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
    by_cases hgt : η < ‖X M N ω‖
    · exact Or.inr hgt
    · refine Or.inl fun i ↦ ?_
      have hS_eq : (S N ω).ofLp i = (Z M N ω).ofLp i + (X M N ω).ofLp i :=
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) (hS M hM1 N hN1 ω)
      linarith [hω i, (abs_le.mp ((abs_coord_le_norm (X M N ω) i).trans (not_lt.mp hgt))).2]
  rw [Real.dist_eq] at hM_plus hM_minus hZN_plus hZN_minus ⊢
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · linarith [(abs_lt.mp hF_minus).1, (abs_lt.mp hM_minus).1, (abs_lt.mp hZN_minus).1]
  · linarith [(abs_lt.mp hF_plus).2, (abs_lt.mp hM_plus).2, (abs_lt.mp hZN_plus).2]

private lemma norm_charFun_inner_sub_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S_N Z_MN X_MN : Ω → EuclideanSpace ℝ ι}
    (hS_eq : ∀ ω, S_N ω = Z_MN ω + X_MN ω)
    (hS_meas : AEMeasurable S_N μ) (hZ_meas : AEMeasurable Z_MN μ) (hX_Lp : MemLp X_MN 2 μ)
    (u : EuclideanSpace ℝ ι) (t : ℝ) :
    ‖charFun (μ.map (fun ω ↦ ⟪S_N ω, u⟫)) t - charFun (μ.map (fun ω ↦ ⟪Z_MN ω, u⟫)) t‖ ≤
      |t| * ‖u‖ * Real.sqrt (∫ ω, ‖X_MN ω‖ ^ 2 ∂μ) := by
  have hproj_meas : Measurable (fun z : EuclideanSpace ℝ ι ↦ ⟪z, u⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hSu_meas : AEMeasurable (fun ω ↦ ⟪S_N ω, u⟫) μ := hproj_meas.comp_aemeasurable hS_meas
  have hZu_meas : AEMeasurable (fun ω ↦ ⟪Z_MN ω, u⟫) μ := hproj_meas.comp_aemeasurable hZ_meas
  have hint_exp {Y : Ω → ℝ} (hY : AEMeasurable Y μ) :
      Integrable (fun ω ↦ Complex.exp ((t : ℂ) * (Y ω : ℂ) * Complex.I)) μ := by
    have hae : AEMeasurable (fun ω ↦ Complex.exp ((t : ℂ) * (Y ω : ℂ) * Complex.I)) μ :=
      Complex.continuous_exp.measurable.comp_aemeasurable
        (((Complex.measurable_ofReal.comp_aemeasurable hY).const_mul (t : ℂ)).mul_const Complex.I)
    refine Integrable.of_bound hae.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [show (t : ℂ) * (Y ω : ℂ) * Complex.I = ((t * Y ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hSu_meas (by fun_prop), integral_map hZu_meas (by fun_prop),
    ← integral_sub (hint_exp hSu_meas) (hint_exp hZu_meas)]
  have hpt (ω : Ω) :
      ‖Complex.exp ((t : ℂ) * (⟪S_N ω, u⟫ : ℂ) * Complex.I) -
          Complex.exp ((t : ℂ) * (⟪Z_MN ω, u⟫ : ℂ) * Complex.I)‖ ≤
        (|t| * ‖u‖) * ‖X_MN ω‖ := by
    have hsplit : (t : ℂ) * (⟪S_N ω, u⟫ : ℂ) * Complex.I =
        ((t * ⟪Z_MN ω, u⟫ : ℝ) : ℂ) * Complex.I +
          ((t * ⟪X_MN ω, u⟫ : ℝ) : ℂ) * Complex.I := by
      rw [hS_eq ω, inner_add_left]; push_cast; ring
    have hfac : Complex.exp ((t : ℂ) * (⟪S_N ω, u⟫ : ℂ) * Complex.I) -
          Complex.exp ((t : ℂ) * (⟪Z_MN ω, u⟫ : ℂ) * Complex.I) =
        Complex.exp (((t * ⟪Z_MN ω, u⟫ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((t * ⟪X_MN ω, u⟫ : ℝ) : ℂ)) - 1) := by
      rw [hsplit, Complex.exp_add,
        mul_comm Complex.I ((t * ⟪X_MN ω, u⟫ : ℝ) : ℂ), mul_sub, mul_one]
      push_cast; rfl
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * ⟪X_MN ω, u⟫)).trans ?_
    rw [Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (X_MN ω) u |>.trans_eq (mul_comm _ _))
      (abs_nonneg t)
  have hX_int : Integrable (fun ω ↦ ‖X_MN ω‖) μ := (hX_Lp.integrable one_le_two).norm
  have h1 : ‖∫ ω, Complex.exp ((t : ℂ) * (⟪S_N ω, u⟫ : ℂ) * Complex.I) -
        Complex.exp ((t : ℂ) * (⟪Z_MN ω, u⟫ : ℂ) * Complex.I) ∂μ‖ ≤
      (|t| * ‖u‖) * ∫ ω, ‖X_MN ω‖ ∂μ :=
    (norm_integral_le_integral_norm _).trans ((integral_mono
      ((hint_exp hSu_meas).sub (hint_exp hZu_meas)).norm (hX_int.const_mul _) hpt).trans_eq
      (integral_const_mul _ _))
  have hcs := abs_integral_mul_le_sqrt_integral_sq hX_Lp.norm (memLp_const (1 : ℝ))
  have h_l1_l2 : ∫ ω, ‖X_MN ω‖ ∂μ ≤ Real.sqrt (∫ ω, ‖X_MN ω‖ ^ 2 ∂μ) := by
    simpa [abs_of_nonneg (norm_nonneg _)] using hcs.2
  exact h1.trans (mul_le_mul_of_nonneg_left h_l1_l2 (by positivity))

/-- **Multivariate Gaussian sum limit theorem under $L^2$ approximation**: if for `M ≥ 1` and
`N ≥ 1`, `S N = Z M N + X M N` in `EuclideanSpace ℝ ι`, each `Z M` converges in distribution to
`multivariateGaussian 0 (Q M)` (`(Q M).PosSemidef`) with second moments converging entrywise to
`Q M`, and `∫ ω, ‖X M N ω‖ ^ 2 ∂μ ≤ C M` with `C M → 0` (together with `AEMeasurable (S 0) μ` and
`MemLp (Z 1 N) 2 μ` for `N ≥ 1`), then there exists a positive semidefinite matrix `Q_s` such that
`Q → Q_s`, the second moments of `S N` converge entrywise to `Q_s`, and `S` converges in
distribution to `multivariateGaussian 0 Q_s`. -/
theorem tendstoInDistribution_sum_multivariateGaussian_of_l2_approx {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → EuclideanSpace ℝ ι} {Z X : ℕ → ℕ → Ω → EuclideanSpace ℝ ι}
    {Q : ℕ → Matrix ι ι ℝ} {C : ℕ → ℝ}
    (hS0 : AEMeasurable (S 0) μ)
    (hS : ∀ M ≥ 1, ∀ N ≥ 1, ∀ ω, S N ω = Z M N ω + X M N ω)
    (hZ1_Lp : ∀ N ≥ 1, MemLp (Z 1 N) 2 μ)
    (hQ_psd : ∀ M ≥ 1, (Q M).PosSemidef)
    (hZ_dist : ∀ M ≥ 1,
      TendstoInDistribution (Z M) atTop id (fun _ ↦ μ) (multivariateGaussian 0 (Q M)))
    (hZ_cov : ∀ M ≥ 1, ∀ a b : ι,
      Tendsto (fun N ↦ ∫ ω, Z M N ω a * Z M N ω b ∂μ) atTop (𝓝 (Q M a b)))
    (hX : ∀ M ≥ 1, ∀ N ≥ 1, MemLp (X M N) 2 μ ∧ ∫ ω, ‖X M N ω‖ ^ 2 ∂μ ≤ C M)
    (hC : Tendsto C atTop (𝓝 0)) :
    ∃ Q_s : Matrix ι ι ℝ,
      Q_s.PosSemidef ∧
      Tendsto Q atTop (𝓝 Q_s) ∧
      (∀ a b : ι, Tendsto (fun N ↦ ∫ ω, S N ω a * S N ω b ∂μ) atTop (𝓝 (Q_s a b))) ∧
      TendstoInDistribution S atTop id (fun _ ↦ μ) (multivariateGaussian 0 Q_s) := by
  have hS_Lp {N : ℕ} (hN : 1 ≤ N) : MemLp (S N) 2 μ := by
    rw [show S N = Z 1 N + X 1 N from funext (hS 1 le_rfl N hN)]
    exact (hZ1_Lp N hN).add (hX 1 le_rfl N hN).1
  have hZ_Lp {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) : MemLp (Z M N) 2 μ := by
    rw [show Z M N = S N - X M N from funext fun ω ↦ eq_sub_of_add_eq (hS M hM N hN ω).symm]
    exact (hS_Lp hN).sub (hX M hM N hN).1
  have hC_nn {M : ℕ} (hM : 1 ≤ M) : 0 ≤ C M :=
    (integral_nonneg fun _ ↦ sq_nonneg _).trans (hX M hM 1 le_rfl).2
  have hZ1_norm_lim :
      Tendsto (fun N ↦ ∑ a : ι, ∫ ω, Z 1 N ω a * Z 1 N ω a ∂μ) atTop
        (𝓝 (∑ a : ι, Q 1 a a)) :=
    tendsto_finsetSum Finset.univ fun a _ ↦ hZ_cov 1 le_rfl a a
  obtain ⟨N₀, hN₀_ge1, hZ1_bdd⟩ :
      ∃ N₀ ≥ 1, ∀ N ≥ N₀, ∑ a : ι, ∫ ω, Z 1 N ω a * Z 1 N ω a ∂μ ≤
        (∑ a : ι, Q 1 a a) + 1 := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((tendsto_order.mp hZ1_norm_lim).2 ((∑ a : ι, Q 1 a a) + 1) (by linarith))
    exact ⟨max 1 N₁, le_max_left _ _, fun N hN ↦ (hN₁ N ((le_max_right _ _).trans hN)).le⟩
  let K : ℝ := max 0 (2 * ((∑ a : ι, Q 1 a a) + 1) + 2 * C 1)
  have hK_nn : 0 ≤ K := le_max_left _ _
  have hS_norm_le {N : ℕ} (hN : N₀ ≤ N) : ∫ ω, ‖S N ω‖ ^ 2 ∂μ ≤ K := by
    have hN1 : 1 ≤ N := hN₀_ge1.trans hN
    have hZ1_eq : ∫ ω, ‖Z 1 N ω‖ ^ 2 ∂μ = ∑ a : ι, ∫ ω, Z 1 N ω a * Z 1 N ω a ∂μ := by
      have hpt (ω : Ω) : ‖Z 1 N ω‖ ^ 2 = ∑ a : ι, Z 1 N ω a * Z 1 N ω a := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
      simp_rw [hpt]
      exact integral_finsetSum Finset.univ fun a _ ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hZ1_Lp N hN1)).integrable_mul
          ((EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hZ1_Lp N hN1)))
    have hpt (ω : Ω) : ‖S N ω‖ ^ 2 ≤ 2 * ‖Z 1 N ω‖ ^ 2 + 2 * ‖X 1 N ω‖ ^ 2 := by
      have htri : ‖S N ω‖ ≤ ‖Z 1 N ω‖ + ‖X 1 N ω‖ := by
        rw [hS 1 le_rfl N hN1 ω]; exact norm_add_le _ _
      nlinarith [sq_nonneg (‖Z 1 N ω‖ - ‖X 1 N ω‖), norm_nonneg (S N ω)]
    have hintS := (hS_Lp hN1).norm.integrable_sq
    have hintZ := (hZ1_Lp N hN1).norm.integrable_sq
    have hintX := (hX 1 le_rfl N hN1).1.norm.integrable_sq
    have hle : ∫ ω, ‖S N ω‖ ^ 2 ∂μ ≤ 2 * ∫ ω, ‖Z 1 N ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖X 1 N ω‖ ^ 2 ∂μ := by
      have hint_rhs : Integrable (fun ω ↦ 2 * ‖Z 1 N ω‖ ^ 2 + 2 * ‖X 1 N ω‖ ^ 2) μ :=
        (hintZ.const_mul 2).add (hintX.const_mul 2)
      refine (integral_mono hintS hint_rhs hpt).trans_eq ?_
      rw [integral_add (hintZ.const_mul 2) (hintX.const_mul 2), integral_const_mul,
        integral_const_mul]
    refine (hle.trans ?_).trans (le_max_right _ _)
    rw [hZ1_eq]
    linarith [hZ1_bdd N hN, (hX 1 le_rfl N hN1).2]
  let err : ℕ → ℝ := fun M ↦ 2 * Real.sqrt (K * C M) + |C M|
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    simpa only [err, mul_zero, Real.sqrt_zero, abs_zero, add_zero] using
      (((hC.const_mul K).sqrt).const_mul 2).add hC.abs
  have hcov_diff {M N : ℕ} (hM : 1 ≤ M) (hN : N₀ ≤ N) (a b : ι) :
      |(∫ ω, S N ω a * S N ω b ∂μ) - ∫ ω, Z M N ω a * Z M N ω b ∂μ| ≤ err M := by
    have hN1 : 1 ≤ N := hN₀_ge1.trans hN
    let Sa : Ω → ℝ := fun ω ↦ S N ω a
    let Sb : Ω → ℝ := fun ω ↦ S N ω b
    let Xa : Ω → ℝ := fun ω ↦ X M N ω a
    let Xb : Ω → ℝ := fun ω ↦ X M N ω b
    have hSa : MemLp Sa 2 μ := (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hS_Lp hN1)
    have hSb : MemLp Sb 2 μ := (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (hS_Lp hN1)
    have hXa : MemLp Xa 2 μ := (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hX M hM N hN1).1
    have hXb : MemLp Xb 2 μ := (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (hX M hM N hN1).1
    have hZa : MemLp (fun ω ↦ Z M N ω a) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' (hZ_Lp hM hN1)
    have hZb : MemLp (fun ω ↦ Z M N ω b) 2 μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' (hZ_Lp hM hN1)
    have hcoord_sq {Y : Ω → EuclideanSpace ℝ ι} (hY : MemLp Y 2 μ) (c : ι) :
        ∫ ω, (Y ω c) ^ 2 ∂μ ≤ ∫ ω, ‖Y ω‖ ^ 2 ∂μ :=
      integral_mono (((EuclideanSpace.proj (𝕜 := ℝ) c).comp_memLp' hY).integrable_sq)
        hY.norm.integrable_sq fun ω ↦
          (sq_abs (Y ω c)).symm.trans_le
            (pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm (Y ω) c) 2)
    have hSa_le : ∫ ω, Sa ω ^ 2 ∂μ ≤ K := (hcoord_sq (hS_Lp hN1) a).trans (hS_norm_le hN)
    have hSb_le : ∫ ω, Sb ω ^ 2 ∂μ ≤ K := (hcoord_sq (hS_Lp hN1) b).trans (hS_norm_le hN)
    have hXa_le : ∫ ω, Xa ω ^ 2 ∂μ ≤ C M :=
      (hcoord_sq (hX M hM N hN1).1 a).trans (hX M hM N hN1).2
    have hXb_le : ∫ ω, Xb ω ^ 2 ∂μ ≤ C M :=
      (hcoord_sq (hX M hM N hN1).1 b).trans (hX M hM N hN1).2
    have hpt (ω : Ω) : S N ω a * S N ω b - Z M N ω a * Z M N ω b =
        Sa ω * Xb ω + Xa ω * Sb ω - Xa ω * Xb ω := by
      have ha : Z M N ω a = Sa ω - Xa ω :=
        eq_sub_of_add_eq (congrArg (· a) (hS M hM N hN1 ω)).symm
      have hb : Z M N ω b = Sb ω - Xb ω :=
        eq_sub_of_add_eq (congrArg (· b) (hS M hM N hN1 ω)).symm
      rw [ha, hb]; dsimp only [Sa, Sb, Xa, Xb]; ring
    have hint_S : Integrable (fun ω ↦ S N ω a * S N ω b) μ := hSa.integrable_mul hSb
    have hint_Z : Integrable (fun ω ↦ Z M N ω a * Z M N ω b) μ := hZa.integrable_mul hZb
    have hint_SX : Integrable (fun ω ↦ Sa ω * Xb ω) μ := hSa.integrable_mul hXb
    have hint_XS : Integrable (fun ω ↦ Xa ω * Sb ω) μ := hXa.integrable_mul hSb
    have hint_XX : Integrable (fun ω ↦ Xa ω * Xb ω) μ := hXa.integrable_mul hXb
    have hint_SXS : Integrable (fun ω ↦ Sa ω * Xb ω + Xa ω * Sb ω) μ := hint_SX.add hint_XS
    rw [← integral_sub hint_S hint_Z]
    simp_rw [hpt]
    rw [integral_sub hint_SXS hint_XX, integral_add hint_SX hint_XS]
    have h1 : |∫ ω, Sa ω * Xb ω ∂μ| ≤ Real.sqrt (K * C M) := by
      have hcs := abs_integral_mul_le_sqrt_integral_sq hSa hXb
      exact (hcs.1.trans hcs.2).trans (Real.sqrt_le_sqrt
        (mul_le_mul hSa_le hXb_le (integral_nonneg fun _ ↦ sq_nonneg _) hK_nn))
    have h2 : |∫ ω, Xa ω * Sb ω ∂μ| ≤ Real.sqrt (K * C M) := by
      have hcs := abs_integral_mul_le_sqrt_integral_sq hXa hSb
      exact (hcs.1.trans hcs.2).trans ((Real.sqrt_le_sqrt
        (mul_le_mul hXa_le hSb_le (integral_nonneg fun _ ↦ sq_nonneg _) (hC_nn hM))).trans_eq
        (congrArg Real.sqrt (mul_comm _ _)))
    have h3 : |∫ ω, Xa ω * Xb ω ∂μ| ≤ |C M| := by
      have hcs := abs_integral_mul_le_sqrt_integral_sq hXa hXb
      exact (hcs.1.trans hcs.2).trans ((Real.sqrt_le_sqrt
        (mul_le_mul hXa_le hXb_le (integral_nonneg fun _ ↦ sq_nonneg _) (hC_nn hM))).trans
        (by rw [Real.sqrt_mul_self (hC_nn hM)]; exact le_abs_self _))
    dsimp only [err]
    linarith [(abs_sub (∫ ω, Sa ω * Xb ω ∂μ + ∫ ω, Xa ω * Sb ω ∂μ) (∫ ω, Xa ω * Xb ω ∂μ)).trans
      (add_le_add (abs_add_le _ _) le_rfl)]
  have hQ_cauchy (a b : ι) : CauchySeq (fun M ↦ Q M a b) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      ((tendsto_order.mp herr_lim).2 (ε / 2) (by positivity))
    refine ⟨max 1 M₀, fun M₁ hM₁ M₂ hM₂ ↦ ?_⟩
    have hM₁_1 : 1 ≤ M₁ := (le_max_left _ _).trans hM₁
    have hM₂_1 : 1 ≤ M₂ := (le_max_left _ _).trans hM₂
    have hle : |Q M₁ a b - Q M₂ a b| ≤ err M₁ + err M₂ := by
      refine le_of_tendsto (((hZ_cov M₁ hM₁_1 a b).sub (hZ_cov M₂ hM₂_1 a b)).abs) ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hd1 := hcov_diff hM₁_1 hN a b
      have hd2 := hcov_diff hM₂_1 hN a b
      linarith [abs_sub_le (∫ ω, Z M₁ N ω a * Z M₁ N ω b ∂μ)
        (∫ ω, S N ω a * S N ω b ∂μ) (∫ ω, Z M₂ N ω a * Z M₂ N ω b ∂μ),
        abs_sub_comm (∫ ω, S N ω a * S N ω b ∂μ) (∫ ω, Z M₁ N ω a * Z M₁ N ω b ∂μ)]
    rw [Real.dist_eq]
    linarith [hM₀ M₁ ((le_max_right _ _).trans hM₁), hM₀ M₂ ((le_max_right _ _).trans hM₂)]
  let Q_s : Matrix ι ι ℝ := Matrix.of fun a b ↦ limUnder atTop (fun M ↦ Q M a b)
  have hQ_entry_lim (a b : ι) : Tendsto (fun M ↦ Q M a b) atTop (𝓝 (Q_s a b)) :=
    (hQ_cauchy a b).tendsto_limUnder
  have hQ_lim : Tendsto Q atTop (𝓝 Q_s) :=
    tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ hQ_entry_lim a b
  have hS_cov (a b : ι) :
      Tendsto (fun N ↦ ∫ ω, S N ω a * S N ω b ∂μ) atTop (𝓝 (Q_s a b)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, ⟨hM1, hM_err⟩, hM_Q⟩ :=
      (((eventually_ge_atTop 1).and
        ((tendsto_order.mp herr_lim).2 (ε / 3) (by positivity))).and
        (Metric.tendsto_nhds.mp (hQ_entry_lim a b) (ε / 3) (by positivity))).exists
    filter_upwards [eventually_ge_atTop N₀,
      Metric.tendsto_nhds.mp (hZ_cov M hM1 a b) (ε / 3) (by positivity)] with N hN hZN
    have hd := hcov_diff hM1 hN a b
    rw [Real.dist_eq] at hM_Q hZN ⊢
    linarith [abs_sub_le (∫ ω, S N ω a * S N ω b ∂μ)
      (∫ ω, Z M N ω a * Z M N ω b ∂μ) (Q_s a b),
      abs_sub_le (∫ ω, Z M N ω a * Z M N ω b ∂μ) (Q M a b) (Q_s a b)]
  have hQs_psd : Q_s.PosSemidef :=
    posSemidef_of_tendsto_secondMoment (x := fun N ↦ S (N + 1))
      (fun N ↦ hS_Lp (Nat.le_add_left 1 N))
      (fun a b ↦ (hS_cov a b).comp (tendsto_add_atTop_nat 1))
  have hS_meas (N : ℕ) : AEMeasurable (S N) μ := by
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · exact hS0
    · exact (hS_Lp hN_pos).aemeasurable
  refine ⟨Q_s, hQs_psd, hQ_lim, hS_cov, ?_⟩
  rw [tendstoInDistribution_multivariateGaussian_iff hQs_psd hS_meas HasLaw.id]
  intro u
  let vu : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ Q_s.mulVec u.ofLp) (hQs_psd.dotProduct_mulVec_nonneg u.ofLp)
  have hSu_meas (N : ℕ) : AEMeasurable (fun ω ↦ ⟪S N ω, u⟫) μ :=
    (continuous_id.inner continuous_const).measurable.comp_aemeasurable (hS_meas N)
  refine TendstoInDistribution.of_tendsto_charFun hSu_meas aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id, inner_zero_left, charFun_gaussianReal]
  have hv_eq : Complex.exp
      ((t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
        ((NNReal.mk (u.ofLp ⬝ᵥ Q_s.mulVec u.ofLp)
          (hQs_psd.dotProduct_mulVec_nonneg u.ofLp) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) =
      Complex.exp (-(vu : ℝ) * t ^ 2 / 2) := by
    simp [vu, neg_div]
  rw [hv_eq]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hquad_Q : Tendsto (fun M ↦ u.ofLp ⬝ᵥ (Q M).mulVec u.ofLp) atTop (𝓝 (vu : ℝ)) := by
    have hvu_eq : (vu : ℝ) = ∑ a : ι, ∑ b : ι, u.ofLp a * (Q_s a b * u.ofLp b) := by
      change u.ofLp ⬝ᵥ Q_s.mulVec u.ofLp = _
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hvu_eq]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_finsetSum Finset.univ fun b _ ↦
      ((hQ_entry_lim a b).mul_const (u.ofLp b)).const_mul (u.ofLp a)
  have hexp_M : Tendsto
      (fun M ↦ Complex.exp (-(u.ofLp ⬝ᵥ (Q M).mulVec u.ofLp) * t ^ 2 / 2)) atTop
      (𝓝 (Complex.exp (-(vu : ℝ) * t ^ 2 / 2))) := by
    have hcont : Continuous (fun x : ℝ ↦ Complex.exp (-(x : ℂ) * (t : ℂ) ^ 2 / 2)) := by fun_prop
    exact (hcont.tendsto (vu : ℝ)).comp hquad_Q
  have hcf_err : Tendsto (fun M ↦ |t| * ‖u‖ * Real.sqrt (C M)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using hC.sqrt.const_mul (|t| * ‖u‖)
  obtain ⟨M, ⟨hM1, hM_cf⟩, hM_exp⟩ :=
    (((eventually_ge_atTop 1).and
      ((tendsto_order.mp hcf_err).2 (ε / 3) (by positivity))).and
      (Metric.tendsto_nhds.mp hexp_M (ε / 3) (by positivity))).exists
  let vu_M : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ (Q M).mulVec u.ofLp)
    ((hQ_psd M hM1).dotProduct_mulVec_nonneg u.ofLp)
  have hZM_u : TendstoInDistribution (fun N ω ↦ ⟪Z M N ω, u⟫) atTop (id : ℝ → ℝ)
      (fun _ ↦ μ) (gaussianReal 0 vu_M) := by
    have hall := (tendstoInDistribution_multivariateGaussian_iff (hQ_psd M hM1)
      (hZ_dist M hM1).forall_aemeasurable HasLaw.id).mp (hZ_dist M hM1) u
    simpa only [inner_zero_left] using hall
  have hZM_cf : Tendsto (fun N ↦ charFun (μ.map (fun ω ↦ ⟪Z M N ω, u⟫)) t) atTop
      (𝓝 (Complex.exp (-(u.ofLp ⬝ᵥ (Q M).mulVec u.ofLp) * t ^ 2 / 2))) := by
    have ht := hZM_u.tendsto_charFun t
    rwa [Measure.map_id, charFun_gaussianReal, show Complex.exp
      ((t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - (vu_M : ℂ) * (t : ℂ) ^ 2 / 2) =
      Complex.exp (-(u.ofLp ⬝ᵥ (Q M).mulVec u.ofLp) * t ^ 2 / 2) by
        simp [vu_M, neg_div]] at ht
  filter_upwards [eventually_ge_atTop 1,
    Metric.tendsto_nhds.mp hZM_cf (ε / 3) (by positivity)] with N hN1 hZN_cf
  have hdiff : ‖charFun (μ.map (fun ω ↦ ⟪S N ω, u⟫)) t -
      charFun (μ.map (fun ω ↦ ⟪Z M N ω, u⟫)) t‖ ≤ |t| * ‖u‖ * Real.sqrt (C M) :=
    (norm_charFun_inner_sub_le (hS M hM1 N hN1) (hS_meas N)
      ((hZ_dist M hM1).forall_aemeasurable N) (hX M hM1 N hN1).1 u t).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hX M hM1 N hN1).2) (by positivity))
  rw [dist_eq_norm] at hM_exp hZN_cf ⊢
  calc ‖charFun (μ.map (fun ω ↦ ⟪S N ω, u⟫)) t - Complex.exp (-↑vu * ↑t ^ 2 / 2)‖
      ≤ ‖charFun (μ.map (fun ω ↦ ⟪S N ω, u⟫)) t -
            charFun (μ.map (fun ω ↦ ⟪Z M N ω, u⟫)) t‖ +
          ‖charFun (μ.map (fun ω ↦ ⟪Z M N ω, u⟫)) t -
            Complex.exp (-(u.ofLp ⬝ᵥ (Q M).mulVec u.ofLp) * ↑t ^ 2 / 2)‖ +
          ‖Complex.exp (-(u.ofLp ⬝ᵥ (Q M).mulVec u.ofLp) * ↑t ^ 2 / 2) -
            Complex.exp (-↑vu * ↑t ^ 2 / 2)‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ < ε := by linarith

/-- **Discontinuity-point counterexample for the sum limit theorem**: on any probability space
`(Ω, μ)`, there exist 1-dimensional random vectors `S N = Z M N + X M N` satisfying uniform $L^2$
bounds `∫ ω, ‖X M N ω‖ ^ 2 ∂μ ≤ C M` with `C M → 0` and pointwise limits `F_M` and `F`, such that
`F 0 = 1` while `multivariateCdf (fun ω ↦ (S N ω).ofLp) μ 0 = 0` for all `N ≥ 1`. -/
theorem exists_sum_limit_not_tendsto_multivariateCdf_at_discontinuity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ (S : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (Z X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (C : ℕ → ℝ) (F_M : ℕ → (Fin 1 → ℝ) → ℝ) (F : (Fin 1 → ℝ) → ℝ) (z : Fin 1 → ℝ),
      (∀ M ≥ 1, ∀ N ≥ 1, ∀ ω, S N ω = Z M N ω + X M N ω) ∧
      (∀ M ≥ 1, ∀ N ≥ 1, MemLp (X M N) 2 μ) ∧
      (∀ M ≥ 1, ∀ N ≥ 1, ∫ ω, ‖X M N ω‖ ^ 2 ∂μ ≤ C M) ∧
      Tendsto C atTop (𝓝 0) ∧
      (∀ M ≥ 1, ∀ w,
        Tendsto (fun N ↦ multivariateCdf (fun ω ↦ (Z M N ω).ofLp) μ w) atTop (𝓝 (F_M M w))) ∧
      (∀ w, Tendsto (fun M ↦ F_M M w) atTop (𝓝 (F w))) ∧
      F z = 1 ∧
      (∀ N ≥ 1, multivariateCdf (fun ω ↦ (S N ω).ofLp) μ z = 0) ∧
      ¬ Tendsto (fun N ↦ multivariateCdf (fun ω ↦ (S N ω).ofLp) μ z) atTop (𝓝 (F z)) := by
  let S : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun N _ ↦ toLp 2 (fun _ ↦ (N : ℝ)⁻¹)
  let Z : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun M N _ ↦ if N ≤ M then toLp 2 (fun _ ↦ (N : ℝ)⁻¹) else 0
  let X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun M N _ ↦ if N ≤ M then 0 else toLp 2 (fun _ ↦ (N : ℝ)⁻¹)
  let C : ℕ → ℝ := fun M ↦ ((M : ℝ)⁻¹) ^ 2
  let F : (Fin 1 → ℝ) → ℝ := fun w ↦ if 0 ≤ w 0 then 1 else 0
  let F_M : ℕ → (Fin 1 → ℝ) → ℝ := fun _ ↦ F
  have hS_zero (N : ℕ) (hN : 1 ≤ N) :
      multivariateCdf (fun ω ↦ (S N ω).ofLp) μ 0 = 0 := by
    rw [multivariateCdf_apply]
    have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
    have hempty : {ω : Ω | ∀ i : Fin 1, (S N ω).ofLp i ≤ (0 : Fin 1 → ℝ) i} = ∅ := by
      ext ω; simp [S, not_le.mpr hpos]
    rw [hempty, measureReal_empty]
  refine ⟨S, Z, X, C, F_M, F, 0, ?_, ?_, ?_, ?_, ?_, ?_, by simp [F], hS_zero, ?_⟩
  · intro M _ N _ _; dsimp only [S, Z, X]; split_ifs <;> simp
  · intro M _ N _; dsimp only [X]; split_ifs <;> exact memLp_const _
  · intro M hM N _
    dsimp only [X, C]
    split_ifs with hNM
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      positivity
    · push Not at hNM
      have hnorm : ‖(toLp 2 (fun _ : Fin 1 ↦ (N : ℝ)⁻¹) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
          ((N : ℝ)⁻¹) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
      simp_rw [hnorm, integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact pow_le_pow_left₀ (by positivity)
        (inv_anti₀ (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr hNM.le)) 2
  · simpa only [C, Function.comp_def, zero_pow two_ne_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).pow 2
  · intro M _ w
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop M] with N hN
    rw [multivariateCdf_apply]
    simp only [Z, not_le.mpr hN, ↓reduceIte, ofLp_zero, Pi.zero_apply, Fin.forall_fin_one, F_M, F]
    split_ifs with hw <;> simp [hw]
  · intro _; exact tendsto_const_nhds
  · intro hlim
    have h0 : Tendsto (fun N ↦ multivariateCdf (fun ω ↦ (S N ω).ofLp) μ 0) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ (hS_zero N hN).symm)
    have heq := tendsto_nhds_unique h0 hlim
    simp [F] at heq

end SumLimitTheorem

/-! ### 3. Boundedness in Probability from Distributional and Almost Sure Convergence -/

section BoundedInProbability

/-- **Prokhorov tightness / boundedness in probability**: on a real normed Borel space `E`, if `X`
converges in distribution as `N → ∞`, then `X` is bounded in probability (`IsBigOP X (fun _ ↦ 1)
μ`). -/
theorem isBigOP_one_of_tendstoInDistribution {Ω Ω₀ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} {X₀ : Ω₀ → E}
    (hX : TendstoInDistribution X atTop X₀ (fun _ ↦ μ) μ₀) :
    IsBigOP X (fun _ ↦ 1) μ := by
  rw [isBigOP_iff_forall_le]
  intro ε hε
  let μ_lim : ProbabilityMeasure E := ⟨μ₀.map X₀, inferInstance⟩
  let Cseq : ℕ → Set E := fun k ↦ {x : E | (k + 1 : ℝ) ≤ ‖x‖}
  have hC_closed (k : ℕ) : IsClosed (Cseq k) := isClosed_le continuous_const continuous_norm
  have hC_anti : Antitone Cseq := fun a b hab x hx ↦ by
    have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
    exact (by linarith : (a + 1 : ℝ) ≤ b + 1).trans hx
  have hC_inter : (⋂ k : ℕ, Cseq k) = ∅ := by
    ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, Cseq, mem_ofPred_eq,
      not_le]
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖; exact ⟨k, by linarith⟩
  have htend_lim : Tendsto (fun k : ℕ ↦ (μ_lim : Measure E) (Cseq k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (fun k ↦ (hC_closed k).nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top _ _⟩
  obtain ⟨k₀, hk₀⟩ := (htend_lim.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4)))).exists
  let R : ℝ := (k₀ + 1 : ℝ)
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto (hC_closed k₀)
  have hlt : (atTop.limsup fun N ↦ (μ.map (X N)) (Cseq k₀)) < ENNReal.ofReal (ε / 2) :=
    hlimsup.trans_lt (hk₀.trans ((ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr (by linarith)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlt)
  have hsingle (N : ℕ) : ∃ LN > (0 : ℝ), μ.real {ω | LN < ‖X N ω‖} ≤ ε / 2 := by
    let Dseq : ℕ → Set Ω := fun m ↦ {ω | (m + 1 : ℝ) < ‖X N ω‖}
    have hD_meas (m : ℕ) : NullMeasurableSet (Dseq m) μ :=
      nullMeasurableSet_lt aemeasurable_const (continuous_norm.measurable.comp_aemeasurable
        (hX.forall_aemeasurable N))
    have hD_anti : Antitone Dseq := fun a b hab ω hω ↦ by
      have hab' : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
      exact lt_of_le_of_lt (by linarith : (a + 1 : ℝ) ≤ b + 1) hω
    have hD_inter : (⋂ m : ℕ, Dseq m) = ∅ := by
      ext ω; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, Dseq, mem_ofPred_eq,
        not_lt]
      obtain ⟨m, hm⟩ := exists_nat_gt ‖X N ω‖; exact ⟨m, by linarith⟩
    have htendD : Tendsto (fun m : ℕ ↦ μ (Dseq m)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hD_inter, measure_empty] using
        tendsto_measure_iInter_atTop hD_meas hD_anti ⟨0, measure_ne_top _ _⟩
    have htendD_real : Tendsto (fun m : ℕ ↦ μ.real (Dseq m)) atTop (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htendD
    obtain ⟨m, hm⟩ := ((tendsto_order.mp htendD_real).2 (ε / 2) (half_pos hε)).exists
    exact ⟨(m + 1 : ℝ), by positivity, hm.le⟩
  choose L_fn hL_pos hL_le using hsingle
  let L : ℝ := max R (Finset.sup' (Finset.range (N₀ + 1)) Finset.nonempty_range_add_one L_fn)
  refine ⟨L, lt_of_lt_of_le (by positivity : 0 < R) (le_max_left _ _), fun N hN1 ↦ ?_⟩
  simp only [inv_one, one_smul]
  rcases lt_or_ge N N₀ with hN_lt | hN_ge
  · have hLN_le : L_fn N ≤ L :=
      (Finset.le_sup' L_fn (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    have hsub : {ω | L < ‖X N ω‖} ⊆ {ω | L_fn N < ‖X N ω‖} :=
      fun ω (hω : L < ‖X N ω‖) ↦ lt_of_le_of_lt hLN_le hω
    exact (measureReal_mono hsub).trans (hL_le N)
  · have hR_le : R ≤ L := le_max_left _ _
    have hmap : (μ.map (X N)) (Cseq k₀) = μ {ω | R ≤ ‖X N ω‖} :=
      Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable N) (hC_closed k₀).measurableSet
    have hN_real : μ.real {ω | R ≤ ‖X N ω‖} < ε / 2 :=
      ENNReal.toReal_lt_of_lt_ofReal (hmap ▸ hN₀ N hN_ge)
    have hsub : {ω | L < ‖X N ω‖} ⊆ {ω | R ≤ ‖X N ω‖} :=
      fun ω (hω : L < ‖X N ω‖) ↦ hR_le.trans hω.le
    exact (measureReal_mono hsub).trans hN_real.le

/-- Rescaled boundedness in probability: if `(a N)⁻¹ • ξ N ω` converges in distribution as `N → ∞`,
then `IsBigOP ξ a μ`. -/
theorem isBigOP_of_tendstoInDistribution_smul {Ω Ω₀ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ξ : ℕ → Ω → E} {a : ℕ → ℝ} {X₀ : Ω₀ → E}
    (h : TendstoInDistribution (fun N ω ↦ (a N)⁻¹ • ξ N ω) atTop X₀ (fun _ ↦ μ) μ₀) :
    IsBigOP ξ a μ := by
  have h1 := isBigOP_one_of_tendstoInDistribution h
  rw [isBigOP_iff] at h1 ⊢
  simpa only [inv_one, one_smul] using h1

end BoundedInProbability

/-! ### 4. Relationships Between Modes of Convergence -/

section ModesOfConvergence

private lemma tendstoInProb_iff_tendstoInMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {X : ℕ → Ω → E} {X₀ : Ω → E} {μ : Measure Ω} [IsFiniteMeasure μ] :
    TendstoInProb X X₀ μ ↔ TendstoInMeasure μ X atTop X₀ := by
  rw [tendstoInProb_iff_ge, tendstoInMeasure_iff_dist]
  refine forall₂_congr fun ε _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h :
      Tendsto (fun N ↦ ENNReal.ofReal (μ.real {ω | ε ≤ dist (X N ω) (X₀ ω)}))
        atTop (𝓝 0)).congr fun N ↦ MeasureTheory.ofReal_measureReal
  · simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- **Almost sure convergence implies convergence in probability**: on a finite measure space, if
`X N → X₀` almost surely and each `X N` is `μ`-almost everywhere measurable into a second-countable
pseudometric Borel space `E`, then `TendstoInProb X X₀ μ`. -/
theorem TendstoAE.tendstoInProb {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E} {X₀ : Ω → E}
    (h : TendstoAE X X₀ μ) (hX_meas : ∀ N, AEMeasurable (X N) μ) :
    TendstoInProb X X₀ μ :=
  tendstoInProb_iff_tendstoInMeasure.mpr
    (tendstoInMeasure_of_tendsto_ae (fun N ↦ (hX_meas N).aestronglyMeasurable)
      (tendstoAE_iff.mp h))

/-- **Convergence in probability implies convergence in distribution**: on a probability space, if
`TendstoInProb X X₀ μ` and each `X N` is `μ`-almost everywhere measurable into a pseudometric Borel
space `E`, then `X` converges in distribution to `X₀`. -/
theorem TendstoInProb.tendstoInDistribution {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {X₀ : Ω → E}
    (h : TendstoInProb X X₀ μ) (hX_meas : ∀ N, AEMeasurable (X N) μ) :
    TendstoInDistribution X atTop X₀ (fun _ ↦ μ) μ :=
  (tendstoInProb_iff_tendstoInMeasure.mp h).tendstoInDistribution hX_meas

private lemma tendsto_measureReal_dist_const_of_tendstoInDistribution {Ω Ω₀ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {X : ℕ → Ω → E} {c : E}
    (h : TendstoInDistribution X atTop (fun _ : Ω₀ ↦ c) (fun _ ↦ μ) μ₀)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ μ.real {ω | ε ≤ dist (X N ω) c}) atTop (𝓝 0) := by
  let F : Set E := {x : E | ε ≤ dist x c}
  have hF_closed : IsClosed F := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hlim_zero : (μ₀.map (fun _ : Ω₀ ↦ c)) F = 0 := by
    rw [Measure.map_apply measurable_const hF_closed.measurableSet]
    have hempty : (fun _ : Ω₀ ↦ c) ⁻¹' F = ∅ := by
      ext ω₀; simp [F, dist_self, not_le.mpr hε]
    simp [hempty]
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF_closed
  change limsup (fun N ↦ (μ.map (X N)) F) atTop ≤ (μ₀.map (fun _ : Ω₀ ↦ c)) F at hlimsup
  rw [hlim_zero, nonpos_iff_eq_zero] at hlimsup
  have htend_enn : Tendsto (fun N ↦ μ {ω | ε ≤ dist (X N ω) c}) atTop (𝓝 0) := by
    refine (tendsto_of_le_liminf_of_limsup_le (by simp)
      (by rw [hlimsup]) (by isBoundedDefault) (by isBoundedDefault)).congr fun N ↦ ?_
    exact Measure.map_apply_of_aemeasurable (h.forall_aemeasurable N) hF_closed.measurableSet
  simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn

/-- **Equivalence of convergence in probability and convergence in distribution to a constant**:
on a probability space and pseudometric Borel space `E`, `TendstoInProb X (fun _ ↦ c) μ` holds if
and only if `X` converges in distribution to `fun _ ↦ c`. -/
theorem tendstoInProb_const_iff_tendstoInDistribution {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {X : ℕ → Ω → E} (hX_meas : ∀ N, AEMeasurable (X N) μ) (c : E) :
    TendstoInProb X (fun _ ↦ c) μ ↔
      TendstoInDistribution X atTop (fun _ ↦ c) (fun _ ↦ μ) μ :=
  ⟨fun h ↦ h.tendstoInDistribution hX_meas,
    fun h ↦ tendstoInProb_iff_ge.mpr fun _ hε ↦
      tendsto_measureReal_dist_const_of_tendstoInDistribution h hε⟩

/-- Rescaled boundedness in probability from almost sure convergence: if `(a N)⁻¹ • ξ N ω`
converges almost surely to `X₀` in a second-countable real normed Borel space, then
`IsBigOP ξ a μ`. -/
theorem isBigOP_of_tendstoAE_smul {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {ξ : ℕ → Ω → E} {a : ℕ → ℝ} {X₀ : Ω → E}
    (hξ : ∀ N ≥ 1, AEMeasurable (ξ N) μ) (hX₀ : AEMeasurable X₀ μ)
    (h : TendstoAE (fun N ω ↦ (a N)⁻¹ • ξ N ω) X₀ μ) :
    IsBigOP ξ a μ := by
  let Y : ℕ → Ω → E := fun N ↦ if N = 0 then X₀ else fun ω ↦ (a N)⁻¹ • ξ N ω
  have hY_meas (N : ℕ) : AEMeasurable (Y N) μ := by
    dsimp only [Y]; split_ifs with h0
    · exact hX₀
    · exact (hξ N (Nat.one_le_iff_ne_zero.mpr h0)).const_smul (a N)⁻¹
  have hY_ae : TendstoAE Y X₀ μ := by
    refine h.congr_eventually (ae_of_all _ fun ω ↦ ?_) EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hne : N ≠ 0 := by omega
    simp [Y, hne]
  have hY_big : IsBigOP Y (fun _ ↦ 1) μ :=
    isBigOP_one_of_tendstoInDistribution ((hY_ae.tendstoInProb hY_meas).tendstoInDistribution
      hY_meas)
  rw [isBigOP_iff] at hY_big ⊢
  intro ε hε
  obtain ⟨L, hL, hsup⟩ := hY_big ε hε
  refine ⟨L, hL, ?_⟩
  have himg : ((fun N : ℕ ↦ μ.real {ω | L < ‖(a N)⁻¹ • ξ N ω‖}) '' Ici 1) =
      ((fun N : ℕ ↦ μ.real {ω | L < ‖(1 : ℝ)⁻¹ • Y N ω‖}) '' Ici 1) := by
    refine Set.image_congr fun N hN ↦ ?_
    have hne : N ≠ 0 := by have := Set.mem_Ici.mp hN; omega
    simp [Y, hne]
  rwa [himg]

end ModesOfConvergence

/-! ### 5. Mann–Wald Continuous Mapping Theorems -/

section ContinuousMapping

/-- **Continuous mapping theorem for almost sure convergence**: if `g : E₁ → E₂` is continuous at
every point of `D ⊆ E₁`, `μ {ω | X₀ ω ∉ D} = 0`, and `TendstoAE X X₀ μ`, then
`TendstoAE (fun N ω ↦ g (X N ω)) (fun ω ↦ g (X₀ ω)) μ`. -/
theorem tendstoAE_comp_of_continuousOn_ae {Ω E₁ E₂ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace E₁] [TopologicalSpace E₂] {D : Set E₁} {g : E₁ → E₂}
    {X : ℕ → Ω → E₁} {X₀ : Ω → E₁}
    (hg : ∀ x ∈ D, ContinuousAt g x) (hD : μ {ω | X₀ ω ∉ D} = 0)
    (hX : TendstoAE X X₀ μ) :
    TendstoAE (fun N ω ↦ g (X N ω)) (fun ω ↦ g (X₀ ω)) μ := by
  rw [tendstoAE_iff] at hX ⊢
  have hmem : ∀ᵐ ω ∂μ, X₀ ω ∈ D := by rw [ae_iff]; exact hD
  filter_upwards [hX, hmem] with ω hω hωD
  exact (hg (X₀ ω) hωD).tendsto.comp hω

/-- **Continuous mapping theorem for convergence in probability**: on a finite measure space, if
`g : E₁ → E₂` is Borel measurable and continuous at every point of `D ⊆ E₁` with
`μ {ω | X₀ ω ∉ D} = 0`, each `X N` is `μ`-almost everywhere measurable into a measurable
pseudometric space `E₁`, and `TendstoInProb X X₀ μ`, then
`TendstoInProb (fun N ω ↦ g (X N ω)) (fun ω ↦ g (X₀ ω)) μ`. -/
theorem tendstoInProb_comp_of_continuousOn_ae {Ω E₁ E₂ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [PseudoMetricSpace E₁] [MeasurableSpace E₁]
    [PseudoMetricSpace E₂] [SecondCountableTopology E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    {D : Set E₁} {g : E₁ → E₂} {X : ℕ → Ω → E₁} {X₀ : Ω → E₁}
    (hg_meas : Measurable g) (hg : ∀ x ∈ D, ContinuousAt g x) (hD : μ {ω | X₀ ω ∉ D} = 0)
    (hX_meas : ∀ N, AEMeasurable (X N) μ) (hX : TendstoInProb X X₀ μ) :
    TendstoInProb (fun N ω ↦ g (X N ω)) (fun ω ↦ g (X₀ ω)) μ := by
  rw [tendstoInProb_iff]
  intro ε hε
  refine Filter.tendsto_of_subseq_tendsto fun u hu ↦ ?_
  have htm_u : TendstoInMeasure μ (fun k ↦ X (u k)) atTop X₀ :=
    (tendstoInProb_iff_tendstoInMeasure.mp hX).comp hu
  obtain ⟨v, _, hv_ae⟩ := htm_u.exists_seq_tendsto_ae'
  have hg_ae : TendstoAE (fun m ω ↦ g (X (u (v m)) ω)) (fun ω ↦ g (X₀ ω)) μ :=
    tendstoAE_comp_of_continuousOn_ae hg hD (tendstoAE_iff.mpr hv_ae)
  have hg_prob : TendstoInProb (fun m ω ↦ g (X (u (v m)) ω)) (fun ω ↦ g (X₀ ω)) μ :=
    hg_ae.tendstoInProb fun m ↦ hg_meas.comp_aemeasurable (hX_meas (u (v m)))
  exact ⟨v, tendstoInProb_iff.mp hg_prob ε hε⟩

/-- **Mann–Wald continuous mapping theorem for convergence in distribution**: on pseudometric Borel
spaces `E₁` and `E₂`, if `g : E₁ → E₂` is Borel measurable and continuous at every point of
`D ⊆ E₁` with `μ₀ {ω₀ | X₀ ω₀ ∉ D} = 0`, and `X` converges in distribution to `X₀`, then
`fun N ω ↦ g (X N ω)` converges in distribution to `fun ω₀ ↦ g (X₀ ω₀)`. -/
theorem tendstoInDistribution_comp_of_continuousOn_ae {Ω Ω₀ E₁ E₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    [PseudoMetricSpace E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [PseudoMetricSpace E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    {D : Set E₁} {g : E₁ → E₂} {X : ℕ → Ω → E₁} {X₀ : Ω₀ → E₁}
    (hg_meas : Measurable g) (hg : ∀ x ∈ D, ContinuousAt g x) (hD : μ₀ {ω₀ | X₀ ω₀ ∉ D} = 0)
    (hX : TendstoInDistribution X atTop X₀ (fun _ ↦ μ) μ₀) :
    TendstoInDistribution (fun N ω ↦ g (X N ω)) atTop (fun ω₀ ↦ g (X₀ ω₀))
      (fun _ ↦ μ) μ₀ := by
  have hgX (N : ℕ) : AEMeasurable (fun ω ↦ g (X N ω)) μ :=
    hg_meas.comp_aemeasurable (hX.forall_aemeasurable N)
  have hgX₀ : AEMeasurable (fun ω₀ ↦ g (X₀ ω₀)) μ₀ :=
    hg_meas.comp_aemeasurable hX.aemeasurable_limit
  refine ⟨hgX, hgX₀, tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_⟩
  let C : Set E₁ := closure (g ⁻¹' F)
  have hC_sub : C ⊆ g ⁻¹' F ∪ Dᶜ := by
    intro x hx
    by_cases hxD : x ∈ D
    · left
      rw [← hF.closure_eq]
      exact mem_closure_iff_nhds.mpr fun V hV ↦ by
        obtain ⟨y, hyU, hyg⟩ := mem_closure_iff_nhds.mp hx (g ⁻¹' V) ((hg x hxD) hV)
        exact ⟨g y, hyU, hyg⟩
    · exact Or.inr hxD
  have hle_N (N : ℕ) : (μ.map (fun ω ↦ g (X N ω))) F ≤ (μ.map (X N)) C := by
    rw [Measure.map_apply_of_aemeasurable (hgX N) hF.measurableSet,
      Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable N) isClosed_closure.measurableSet]
    exact measure_mono fun ω (hω : g (X N ω) ∈ F) ↦ subset_closure hω
  have hlimsup₁ :
      (atTop.limsup fun N ↦ (μ.map (fun ω ↦ g (X N ω))) F) ≤
        atTop.limsup fun N ↦ (μ.map (X N)) C :=
    limsup_le_limsup (Eventually.of_forall hle_N) (by isBoundedDefault) (by isBoundedDefault)
  have hlimsup₂ : (atTop.limsup fun N ↦ (μ.map (X N)) C) ≤ (μ₀.map X₀) C :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto isClosed_closure
  have hlim_sub : (μ₀.map X₀) C ≤ (μ₀.map (fun ω₀ ↦ g (X₀ ω₀))) F := by
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable_limit isClosed_closure.measurableSet,
      Measure.map_apply_of_aemeasurable hgX₀ hF.measurableSet]
    have hpre : X₀ ⁻¹' C ⊆ {ω₀ | g (X₀ ω₀) ∈ F} ∪ {ω₀ | X₀ ω₀ ∉ D} :=
      fun ω₀ hω₀ ↦ hC_sub hω₀
    refine (measure_mono hpre).trans ((measure_union_le _ _).trans ?_)
    rw [hD, add_zero]
    exact le_rfl
  exact hlimsup₁.trans (hlimsup₂.trans hlim_sub)

end ContinuousMapping

/-! ### 6. Slutsky's Perturbation Theorems -/

section Slutsky

/-- **Slutsky's theorem for sums**: if `X N → X₀` in distribution and `Y N → c` in distribution
in a second-countable normed Borel group `E`, then `X N + Y N → X₀ + c` in distribution. -/
theorem tendstoInDistribution_add_of_tendstoInDistribution_const {Ω Ω₀ Ω₁ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X Y : ℕ → Ω → E} {X₀ : Ω₀ → E} {c : E}
    (hX : TendstoInDistribution X atTop X₀ (fun _ ↦ μ) μ₀)
    (hY : TendstoInDistribution Y atTop (fun _ ↦ c) (fun _ ↦ μ) μ₁) :
    TendstoInDistribution (fun N ω ↦ X N ω + Y N ω) atTop (fun ω₀ ↦ X₀ ω₀ + c)
      (fun _ ↦ μ) μ₀ :=
  hX.continuous_comp_prodMk_of_tendsto_measure_dist_ge continuous_add hY.forall_aemeasurable
    fun _ hε ↦ tendsto_measureReal_dist_const_of_tendstoInDistribution hY hε

/-- **Slutsky's theorem for scalar multiplication**: if `X N → X₀` in distribution in a
second-countable real normed Borel space `E` and `Y N → c` in distribution in `ℝ`, then
`Y N ω • X N ω → c • X₀ ω₀` in distribution. -/
theorem tendstoInDistribution_smul_of_tendstoInDistribution_const {Ω Ω₀ Ω₁ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ} {X₀ : Ω₀ → E} {c : ℝ}
    (hX : TendstoInDistribution X atTop X₀ (fun _ ↦ μ) μ₀)
    (hY : TendstoInDistribution Y atTop (fun _ ↦ c) (fun _ ↦ μ) μ₁) :
    TendstoInDistribution (fun N ω ↦ Y N ω • X N ω) atTop (fun ω₀ ↦ c • X₀ ω₀)
      (fun _ ↦ μ) μ₀ :=
  hX.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : E × ℝ ↦ p.2 • p.1) (continuous_snd.smul continuous_fst) hY.forall_aemeasurable
    fun _ hε ↦ tendsto_measureReal_dist_const_of_tendstoInDistribution hY hε

/-- **Slutsky's theorem for real products**: if real random variables satisfy `X N → X₀` in
distribution and `Y N → c` in distribution, then `X N ω * Y N ω → c * X₀ ω₀` in distribution. -/
theorem tendstoInDistribution_mul_of_tendstoInDistribution_const {Ω Ω₀ Ω₁ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {X Y : ℕ → Ω → ℝ} {X₀ : Ω₀ → ℝ} {c : ℝ}
    (hX : TendstoInDistribution X atTop X₀ (fun _ ↦ μ) μ₀)
    (hY : TendstoInDistribution Y atTop (fun _ ↦ c) (fun _ ↦ μ) μ₁) :
    TendstoInDistribution (fun N ω ↦ X N ω * Y N ω) atTop (fun ω₀ ↦ c * X₀ ω₀)
      (fun _ ↦ μ) μ₀ := by
  have h := tendstoInDistribution_smul_of_tendstoInDistribution_const hX hY
  simpa only [smul_eq_mul, mul_comm (Y _ _)] using h

/-- **Slutsky's theorem for inverse-scalar multiplication**: if `X N → X₀` in distribution in a
second-countable real normed Borel space `E` and `Y N → c` in distribution in `ℝ` with `c ≠ 0`,
then `(Y N ω)⁻¹ • X N ω → c⁻¹ • X₀ ω₀` in distribution. -/
theorem tendstoInDistribution_inv_smul_of_tendstoInDistribution_const {Ω Ω₀ Ω₁ E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ} {X₀ : Ω₀ → E} {c : ℝ}
    (hc : c ≠ 0) (hX : TendstoInDistribution X atTop X₀ (fun _ ↦ μ) μ₀)
    (hY : TendstoInDistribution Y atTop (fun _ ↦ c) (fun _ ↦ μ) μ₁) :
    TendstoInDistribution (fun N ω ↦ (Y N ω)⁻¹ • X N ω) atTop (fun ω₀ ↦ c⁻¹ • X₀ ω₀)
      (fun _ ↦ μ) μ₀ :=
  hX.inv_smul_of_tendsto_measure_abs_sub_ge hc hY.forall_aemeasurable fun _ hε ↦ by
    simpa only [Real.dist_eq] using tendsto_measureReal_dist_const_of_tendstoInDistribution hY hε

/-- **Slutsky's theorem for real quotients**: if real random variables satisfy `X N → X₀` in
distribution and `Y N → c` in distribution with `c ≠ 0`, then `X N ω / Y N ω → X₀ ω₀ / c` in
distribution. -/
theorem tendstoInDistribution_div_of_tendstoInDistribution_const {Ω Ω₀ Ω₁ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {X Y : ℕ → Ω → ℝ} {X₀ : Ω₀ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hX : TendstoInDistribution X atTop X₀ (fun _ ↦ μ) μ₀)
    (hY : TendstoInDistribution Y atTop (fun _ ↦ c) (fun _ ↦ μ) μ₁) :
    TendstoInDistribution (fun N ω ↦ X N ω / Y N ω) atTop (fun ω₀ ↦ X₀ ω₀ / c)
      (fun _ ↦ μ) μ₀ :=
  hX.div_of_tendsto_measure_abs_sub_ge hc hY.forall_aemeasurable fun _ hε ↦ by
    simpa only [Real.dist_eq] using tendsto_measureReal_dist_const_of_tendstoInDistribution hY hε

end Slutsky

/-! ### 7. Kolmogorov Strong Law, Distributional Squeeze, and Uniform Random Evaluation -/

section StrongLawSqueezeAndUniformEval

/-- **Kolmogorov's strong law of large numbers (1-indexed form)**: if `(X i)_{i ≥ 1}` are pairwise
independent, identically distributed integrable real random variables on `(Ω, μ)` with expectation
`m = ∫ ω, X 1 ω ∂μ`, then `(∑ i ∈ Finset.Icc 1 N, X i ω) / (N : ℝ)` converges almost surely to
`m`. -/
theorem tendstoAE_avg_of_iid {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {m : ℝ}
    (hint : Integrable (X 1) μ)
    (hindep : ∀ i j, 1 ≤ i → 1 ≤ j → i ≠ j → IndepFun (X i) (X j) μ)
    (hident : ∀ i ≥ 1, IdentDistrib (X i) (X 1) μ μ)
    (hm : ∫ ω, X 1 ω ∂μ = m) :
    TendstoAE (fun N ω ↦ (∑ i ∈ Finset.Icc 1 N, X i ω) / (N : ℝ)) (fun _ ↦ m) μ := by
  let Y : ℕ → Ω → ℝ := fun k ↦ X (k + 1)
  have hlln := strong_law_ae_real Y hint
    (fun a b hab ↦ hindep (a + 1) (b + 1) (by omega) (by omega) (by omega))
    (fun k ↦ hident (k + 1) (by omega))
  rw [show μ[Y 0] = m from hm, ← tendstoAE_iff] at hlln
  refine hlln.congr_eventually (ae_of_all _ fun ω ↦ Eventually.of_forall fun N ↦ ?_)
    EventuallyEq.rfl
  dsimp only [Y]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
      by have := Finset.mem_Icc.mp hi; omega⟩)
    (fun _ _ ↦ rfl)

/-- **Distributional squeeze theorem on `ℝ`**: if `Y₁ N → X₀` and `Y₂ N → X₀` in distribution,
each `X N` is `μ`-almost everywhere measurable, and `Y₁ N ω ≤ X N ω ≤ Y₂ N ω` holds `μ`-almost
everywhere for all `N ≥ 1`, then `X N → X₀` in distribution. -/
theorem tendstoInDistribution_of_le_of_le {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X Y₁ Y₂ : ℕ → Ω → ℝ} {X₀ : Ω₀ → ℝ}
    (hX_meas : ∀ N, AEMeasurable (X N) μ)
    (hY₁ : TendstoInDistribution Y₁ atTop X₀ (fun _ ↦ μ) μ₀)
    (hY₂ : TendstoInDistribution Y₂ atTop X₀ (fun _ ↦ μ) μ₀)
    (hle₁ : ∀ N ≥ 1, ∀ᵐ ω ∂μ, Y₁ N ω ≤ X N ω)
    (hle₂ : ∀ N ≥ 1, ∀ᵐ ω ∂μ, X N ω ≤ Y₂ N ω) :
    TendstoInDistribution X atTop X₀ (fun _ ↦ μ) μ₀ := by
  rw [tendstoInDistribution_iff_forall_continuousAt_tendsto_cdf hX_meas hY₁.aemeasurable_limit]
  intro x hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hY₂.tendsto_cdf_of_continuousAt hx) (hY₁.tendsto_cdf_of_continuousAt hx) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Measure.cdf_map μ (Y₂ N) (hY₂.forall_aemeasurable N), Measure.cdf_map μ (X N) (hX_meas N)]
    exact ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono_ae ((hle₂ N hN).mono fun _ hω hY₂x ↦ hω.trans hY₂x))
  · filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Measure.cdf_map μ (X N) (hX_meas N), Measure.cdf_map μ (Y₁ N) (hY₁.forall_aemeasurable N)]
    exact ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono_ae ((hle₁ N hN).mono fun _ hω hXx ↦ hω.trans hXx))

/-- **Almost sure convergence of a uniformly convergent random function at a convergent estimate**:
if `M N ω` converges uniformly on `D` to a deterministic function `M₀` continuous on `D` for
`μ`-almost every `ω`, `η_star ∈ D`, `η_hat N ω ∈ D` eventually almost surely, and
`TendstoAE η_hat (fun _ ↦ η_star) μ`, then `M N ω (η_hat N ω) → M₀ η_star` almost surely. -/
theorem tendstoAE_eval_of_uniform_tendstoAE {Ω α F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace α] [PseudoMetricSpace F] {D : Set α}
    {M : ℕ → Ω → α → F} {M₀ : α → F} {η_hat : ℕ → Ω → α} {η_star : α}
    (hunif : ∀ᵐ ω ∂μ, TendstoUniformlyOn (fun N η ↦ M N ω η) M₀ atTop D)
    (hM₀ : ContinuousOn M₀ D) (hη_star : η_star ∈ D)
    (hη_mem : ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, η_hat N ω ∈ D)
    (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) μ) :
    TendstoAE (fun N ω ↦ M N ω (η_hat N ω)) (fun _ ↦ M₀ η_star) μ := by
  rw [tendstoAE_iff] at hη_lim ⊢
  filter_upwards [hunif, hη_mem, hη_lim] with ω hω_unif hω_mem hω_lim
  have hM₀_lim : Tendsto (fun N ↦ M₀ (η_hat N ω)) atTop (𝓝 (M₀ η_star)) :=
    (hM₀ η_star hη_star).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hω_lim hω_mem)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hω_unif (ε / 2) (half_pos hε), hω_mem,
    Metric.tendsto_nhds.mp hM₀_lim (ε / 2) (half_pos hε)] with N hN_unif hN_mem hN_M₀
  have h1 : dist (M N ω (η_hat N ω)) (M₀ (η_hat N ω)) < ε / 2 := by
    rw [dist_comm]; exact hN_unif (η_hat N ω) hN_mem
  calc dist (M N ω (η_hat N ω)) (M₀ η_star)
      ≤ dist (M N ω (η_hat N ω)) (M₀ (η_hat N ω)) + dist (M₀ (η_hat N ω)) (M₀ η_star) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 hN_M₀
    _ = ε := add_halves ε

/-- Compact-domain supremum form of `FIRLeastSquares.tendstoAE_eval_of_uniform_tendstoAE`: on a
compact set `D`, if each `M N ω` is almost surely continuous on `D`, `M₀` is continuous on `D`, and
`sSup ((fun η ↦ dist (M N ω η) (M₀ η)) '' D) → 0` almost surely, then `M N ω (η_hat N ω)` converges
almost surely to `M₀ η_star`. -/
theorem tendstoAE_eval_of_sSup_dist_tendstoAE {Ω α F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [TopologicalSpace α] [PseudoMetricSpace F] {D : Set α}
    {M : ℕ → Ω → α → F} {M₀ : α → F} {η_hat : ℕ → Ω → α} {η_star : α}
    (hD : IsCompact D)
    (hM_cont : ∀ N ≥ 1, ∀ᵐ ω ∂μ, ContinuousOn (M N ω) D)
    (hM₀ : ContinuousOn M₀ D)
    (hsup : TendstoAE (fun N ω ↦ sSup ((fun η ↦ dist (M N ω η) (M₀ η)) '' D)) (fun _ ↦ 0) μ)
    (hη_star : η_star ∈ D)
    (hη_mem : ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, η_hat N ω ∈ D)
    (hη_lim : TendstoAE η_hat (fun _ ↦ η_star) μ) :
    TendstoAE (fun N ω ↦ M N ω (η_hat N ω)) (fun _ ↦ M₀ η_star) μ := by
  refine tendstoAE_eval_of_uniform_tendstoAE ?_ hM₀ hη_star hη_mem hη_lim
  have hall_cont : ∀ᵐ ω ∂μ, ∀ k : ℕ, ContinuousOn (M (k + 1) ω) D :=
    ae_all_iff.mpr fun k ↦ hM_cont (k + 1) (Nat.le_add_left 1 k)
  filter_upwards [hall_cont, tendstoAE_iff.mp hsup] with ω hω_cont hω_sup
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hω_sup).2 ε hε] with N hN1 hN_sup
  intro η hη
  have hMN_cont : ContinuousOn (M N ω) D := by
    simpa only [Nat.sub_add_cancel hN1] using hω_cont (N - 1)
  have hdist_cont : ContinuousOn (fun ξ ↦ dist (M N ω ξ) (M₀ ξ)) D :=
    continuous_dist.comp_continuousOn (hMN_cont.prodMk hM₀)
  have hbdd : BddAbove ((fun ξ ↦ dist (M N ω ξ) (M₀ ξ)) '' D) := hD.bddAbove_image hdist_cont
  rw [dist_comm]
  exact (le_csSup hbdd ⟨η, hη, rfl⟩).trans_lt hN_sup

end StrongLawSqueezeAndUniformEval

/-! ### 8. Convergence of Moments and Essential Boundedness -/

section MomentConvergenceAndBounds

/-- **Scalar moment convergence under distributional convergence and uniform $L^p$ boundedness**:
if `x N → x₀` in distribution and `x N ∈ L^p(μ)` with `∫ ω, |x N ω| ^ p ∂μ ≤ M` for all `N ≥ 1`,
then for every integer `r` with `0 < r` and `(r : ℝ) < p`, `x₀ ^ r` is integrable and
`∫ ω, x N ω ^ r ∂μ → ∫ ω₀, x₀ ω₀ ^ r ∂μ₀`. -/
theorem tendsto_integral_pow_of_tendstoInDistribution_of_bdd {Ω Ω₀ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {x : ℕ → Ω → ℝ} {x₀ : Ω₀ → ℝ} {r : ℕ} {p M : ℝ}
    (hr : 0 < r) (hrp : (r : ℝ) < p)
    (hdist : TendstoInDistribution x atTop x₀ (fun _ ↦ μ) μ₀)
    (hLp : ∀ N ≥ 1, MemLp (x N) (ENNReal.ofReal p) μ)
    (hbound : ∀ N ≥ 1, ∫ ω, |x N ω| ^ p ∂μ ≤ M) :
    Integrable (fun ω₀ ↦ x₀ ω₀ ^ r) μ₀ ∧
      Tendsto (fun N ↦ ∫ ω, x N ω ^ r ∂μ) atTop (𝓝 (∫ ω₀, x₀ ω₀ ^ r ∂μ₀)) := by
  have hp : 0 < p := (Nat.cast_pos.mpr hr).trans hrp
  refine tendsto_integral_pow_of_tendstoInDistribution hrp hdist ⟨M, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hm := (hLp N hN).norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hm
  exact ⟨by simpa only [Real.norm_eq_abs] using memLp_one_iff_integrable.mp hm, hbound N hN⟩

/-- **Multivariate expectation convergence under distributional convergence and $L^2$
boundedness**: if `X N → X₀` in distribution in `EuclideanSpace ℝ ι` and `∫ ω, ‖X N ω‖ ^ 2 ∂μ ≤ M₁`
for all `N ≥ 1`, then `X₀` is integrable and `∫ ω, X N ω ∂μ → ∫ ω₀, X₀ ω₀ ∂μ₀`. -/
theorem tendsto_integral_of_tendstoInDistribution_of_norm_sq_le {ι Ω Ω₀ : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω₀] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {X₀ : Ω₀ → EuclideanSpace ℝ ι} {M₁ : ℝ}
    (hdist : TendstoInDistribution X atTop X₀ (fun _ ↦ μ) μ₀)
    (hLp : ∀ N ≥ 1, MemLp (X N) 2 μ)
    (hbound : ∀ N ≥ 1, ∫ ω, ‖X N ω‖ ^ 2 ∂μ ≤ M₁) :
    Integrable X₀ μ₀ ∧
      Tendsto (fun N ↦ ∫ ω, X N ω ∂μ) atTop (𝓝 (∫ ω₀, X₀ ω₀ ∂μ₀)) := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hcoord (i : ι) : Integrable (fun ω₀ ↦ X₀ ω₀ i) μ₀ ∧
      Tendsto (fun N ↦ ∫ ω, X N ω i ∂μ) atTop (𝓝 (∫ ω₀, X₀ ω₀ i ∂μ₀)) := by
    have hproj_cont : Continuous (fun z : EuclideanSpace ℝ ι ↦ z i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hdist_i := hdist.continuous_comp hproj_cont
    have hLp_i (N : ℕ) (hN : 1 ≤ N) :
        MemLp (fun ω ↦ X N ω i) (ENNReal.ofReal 2) μ :=
      h2.symm ▸ (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hLp N hN)
    have hbd_i (N : ℕ) (hN : 1 ≤ N) : ∫ ω, |X N ω i| ^ (2 : ℝ) ∂μ ≤ M₁ := by
      refine (integral_mono
        (by simpa [Real.rpow_two, sq_abs] using
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hLp N hN)).integrable_sq)
        (hLp N hN).norm.integrable_sq fun ω ↦ ?_).trans (hbound N hN)
      dsimp only; rw [Real.rpow_two]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm (X N ω) i) 2
    simpa only [pow_one, Function.comp_def] using
      tendsto_integral_pow_of_tendstoInDistribution_of_bdd Nat.one_pos
        (by norm_num : ((1 : ℕ) : ℝ) < 2) hdist_i hLp_i hbd_i
  classical
  have hbasis (v : EuclideanSpace ℝ ι) :
      v = ∑ i : ι, v i • EuclideanSpace.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  have hX₀_int : Integrable X₀ μ₀ := by
    rw [show X₀ = fun ω₀ ↦ ∑ i : ι, X₀ ω₀ i • EuclideanSpace.single i (1 : ℝ) from
      funext fun ω₀ ↦ hbasis (X₀ ω₀)]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      ((hcoord i).1).smul_const (EuclideanSpace.single i (1 : ℝ))
  refine ⟨hX₀_int, ?_⟩
  have hlim_sum : ∫ ω₀, X₀ ω₀ ∂μ₀ =
      ∑ i : ι, (∫ ω₀, X₀ ω₀ i ∂μ₀) • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs =>
      rw [show X₀ = fun ω₀ ↦ ∑ i : ι, X₀ ω₀ i • EuclideanSpace.single i (1 : ℝ) from
        funext fun ω₀ ↦ hbasis (X₀ ω₀)]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      ((hcoord i).1).smul_const (EuclideanSpace.single i (1 : ℝ))]
    exact Finset.sum_congr rfl fun i _ ↦ integral_smul_const _ _
  rw [hlim_sum]
  refine (tendsto_finsetSum Finset.univ fun i _ ↦
    ((hcoord i).2).smul_const (EuclideanSpace.single i (1 : ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hint_Ni (i : ι) : Integrable (fun ω ↦ X N ω i) μ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hLp N hN)).integrable one_le_two
  symm
  conv_lhs =>
    rw [show X N = fun ω ↦ ∑ i : ι, X N ω i • EuclideanSpace.single i (1 : ℝ) from
      funext fun ω ↦ hbasis (X N ω)]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (hint_Ni i).smul_const (EuclideanSpace.single i (1 : ℝ))]
  exact Finset.sum_congr rfl fun i _ ↦ integral_smul_const _ _

/-- **Entrywise second-moment convergence under distributional convergence and $L^4$
boundedness**: if `X N → X₀` in distribution in `EuclideanSpace ℝ ι` and `∫ ω, ‖X N ω‖ ^ 4 ∂μ ≤ M`
for all `N ≥ 1`, then for all `i, j : ι`, `X₀ · i * X₀ · j` is integrable and
`∫ ω, X N ω i * X N ω j ∂μ → ∫ ω₀, X₀ ω₀ i * X₀ ω₀ j ∂μ₀`. -/
theorem tendsto_secondMoment_of_tendstoInDistribution_of_norm_pow_four_le {ι Ω Ω₀ : Type*}
    [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {X₀ : Ω₀ → EuclideanSpace ℝ ι} {M : ℝ}
    (hdist : TendstoInDistribution X atTop X₀ (fun _ ↦ μ) μ₀)
    (hLp : ∀ N ≥ 1, MemLp (X N) 4 μ)
    (hbound : ∀ N ≥ 1, ∫ ω, ‖X N ω‖ ^ 4 ∂μ ≤ M) (i j : ι) :
    Integrable (fun ω₀ ↦ X₀ ω₀ i * X₀ ω₀ j) μ₀ ∧
      Tendsto (fun N ↦ ∫ ω, X N ω i * X N ω j ∂μ) atTop
        (𝓝 (∫ ω₀, X₀ ω₀ i * X₀ ω₀ j ∂μ₀)) := by
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hg_cont : Continuous (fun z : EuclideanSpace ℝ ι ↦ z i * z j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
  have hdist_ij := hdist.continuous_comp hg_cont
  have hmul_le (N : ℕ) (ω : Ω) : |X N ω i * X N ω j| ≤ ‖X N ω‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (abs_coord_le_norm (X N ω) i) (abs_coord_le_norm (X N ω) j)
      (abs_nonneg _) (norm_nonneg _)
  have hLp_sq_norm (N : ℕ) (hN : 1 ≤ N) : MemLp (fun ω ↦ ‖X N ω‖ ^ 2) 2 μ := by
    have hm := memLp_one_iff_integrable.mp ((hLp N hN).norm_rpow (by norm_num) (by norm_num))
    have hint4 : Integrable (fun ω ↦ ‖‖X N ω‖ ^ 2‖ ^ 2) μ :=
      hm.congr (ae_of_all _ fun ω ↦ by
        dsimp only
        rw [show (4 : ℝ≥0∞).toReal = (4 : ℝ) by norm_num, Real.rpow_ofNat,
          Real.norm_of_nonneg (sq_nonneg _)]; ring)
    exact (memLp_two_iff_integrable_sq_norm ((hLp N hN).norm.aestronglyMeasurable.pow 2)).mpr hint4
  have hLp_ij (N : ℕ) (hN : 1 ≤ N) :
      MemLp (fun ω ↦ X N ω i * X N ω j) (ENNReal.ofReal 2) μ := by
    rw [h2]
    refine (hLp_sq_norm N hN).mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hLp N hN)).aestronglyMeasurable.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (hLp N hN)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs]; exact hmul_le N ω
  have hbd_ij (N : ℕ) (hN : 1 ≤ N) :
      ∫ ω, |X N ω i * X N ω j| ^ (2 : ℝ) ∂μ ≤ M := by
    have hint_norm4 : Integrable (fun ω ↦ ‖X N ω‖ ^ 4) μ := by
      simpa only [show ∀ ω : Ω, (‖X N ω‖ ^ 2) ^ 2 = ‖X N ω‖ ^ 4 from fun _ ↦ by ring] using
        (hLp_sq_norm N hN).integrable_sq
    have hint_ij : Integrable (fun ω ↦ |X N ω i * X N ω j| ^ (2 : ℝ)) μ :=
      ((h2 ▸ hLp_ij N hN).integrable_sq).congr
        (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
    refine (integral_mono hint_ij hint_norm4 fun ω ↦ ?_).trans (hbound N hN)
    dsimp only; rw [Real.rpow_two]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hmul_le N ω) 2).trans_eq (by ring)
  simpa only [pow_one, Function.comp_def] using
    tendsto_integral_pow_of_tendstoInDistribution_of_bdd Nat.one_pos
      (by norm_num : ((1 : ℕ) : ℝ) < 2) hdist_ij hLp_ij hbd_ij

/-- **Matrix second-moment convergence under distributional convergence and $L^4$ boundedness**:
matrix-valued counterpart of
`FIRLeastSquares.tendsto_secondMoment_of_tendstoInDistribution_of_norm_pow_four_le`. -/
theorem tendsto_matrix_secondMoment_of_tendstoInDistribution_of_norm_pow_four_le
    {ι Ω Ω₀ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {X₀ : Ω₀ → EuclideanSpace ℝ ι} {M : ℝ}
    (hdist : TendstoInDistribution X atTop X₀ (fun _ ↦ μ) μ₀)
    (hLp : ∀ N ≥ 1, MemLp (X N) 4 μ)
    (hbound : ∀ N ≥ 1, ∫ ω, ‖X N ω‖ ^ 4 ∂μ ≤ M) :
    Tendsto (fun N ↦ Matrix.of fun i j ↦ ∫ ω, X N ω i * X N ω j ∂μ) atTop
      (𝓝 (Matrix.of fun i j ↦ ∫ ω₀, X₀ ω₀ i * X₀ ω₀ j ∂μ₀)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    (tendsto_secondMoment_of_tendstoInDistribution_of_norm_pow_four_le hdist hLp hbound i j).2

/-- **Moment bound for essentially bounded nonnegative random variables**: on a probability space
`(Ω, μ)`, if `X N` is `μ`-almost everywhere measurable, almost surely nonnegative, and satisfies
`μ {ω | M < |X N ω|} = 0` for `M > 0`, then for every integer `k ≥ 1`, `X N ^ k` is integrable and
`∫ ω, X N ω ^ k ∂μ ≤ M ^ k`. -/
theorem integral_pow_le_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {N k : ℕ} {M : ℝ}
    (hX_meas : AEMeasurable (X N) μ)
    (hX_nn : ∀ᵐ ω ∂μ, 0 ≤ X N ω)
    (hM_null : μ {ω | M < |X N ω|} = 0)
    (hM : 0 < M) (hk : 1 ≤ k) :
    Integrable (fun ω ↦ X N ω ^ k) μ ∧ ∫ ω, X N ω ^ k ∂μ ≤ M ^ k := by
  have hM_ae : ∀ᵐ ω ∂μ, |X N ω| ≤ M := by
    rw [ae_iff]; convert hM_null using 2; ext ω; simp [not_le]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hk)
  have hint : Integrable (fun ω ↦ X N ω ^ k) μ := by
    refine Integrable.of_bound (hX_meas.pow_const k).aestronglyMeasurable (M ^ k) ?_
    filter_upwards [hM_ae] with ω hω_abs
    rw [Real.norm_eq_abs, abs_pow, ← abs_of_pos hM]
    exact pow_le_pow_left₀ (abs_nonneg _) (hω_abs.trans_eq (abs_of_pos hM).symm) k
  refine ⟨hint, ?_⟩
  have hpt : ∀ᵐ ω ∂μ, X N ω ^ k ≤ M ^ k := by
    filter_upwards [hX_nn, hM_ae] with ω hω_nn hω_abs
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow hω_nn ((le_abs_self _).trans hω_abs) hk_pos.le
  calc ∫ ω, X N ω ^ k ∂μ
      ≤ ∫ _, M ^ k ∂μ := integral_mono_ae hint (integrable_const (M ^ k)) hpt
    _ = M ^ k := by rw [integral_const, probReal_univ, one_smul]

end MomentConvergenceAndBounds

end Papers.arxiv_2112_10319.FIRLeastSquares
