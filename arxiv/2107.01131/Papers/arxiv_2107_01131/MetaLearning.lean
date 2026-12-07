module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Guo, Junya Chen, Dong Wang, Yuewei
   Yang, Xinwei Deng, Lawrence Carin, Fan Li, Jing Huang, Chenyang Tao, "Tight Mutual
   Information Estimation With Contrastive Fenchel-Legendre Optimization", arXiv:2107.01131
   (v1), https://arxiv.org/abs/2107.01131. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01131.Estimator
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.Moments.SubGaussian

import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Information-Theoretic Generalization Bounds and Meta-FLO Objective

Formalizes the statistical learning and meta-learning theory underlying `Meta-FLO`:

1. **Risk & utility–generalization decomposition**: population risk `trueRisk`, empirical risk
   `empiricalRisk`, the decomposition `riskUpperBound`, and unbiasedness and sub-Gaussianity of
   the empirical average under i.i.d. draws.
2. **Xu–Raginsky sub-Gaussian generalization bound**: proved directly from first principles via
   Donsker–Varadhan variational decoupling
   (`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`), `ProbabilityTheory.iIndepFun_pi`,
   `HasSubgaussianMGF.sum_of_iIndepFun`, Fubini product integration, and Hoeffding's bounded-loss
   lemma (`hasSubgaussianMGF_of_mem_Icc`).
3. **Meta-learning conditional mutual information & generalization bound**: `condMutualInfo` on
   general measurable spaces, its chain-rule identity via `TauCeti.klDiv_compProd_right`, exact
   equivalence with `InformationTheory.condMutualInfoRVReal` for discrete finite random variables,
   the conditional generalization bound `meta_generalization_bound`, and its asymptotic limit
   form.
4. **`Meta-FLO` surrogate objective**: `metaFLOObjective` and its proof that it lower-approximates
   `Rhat + λ √I` (tight at optimal Radon–Nikodym critics), documenting the paper's direction
   reversal in prose.
5. **Non-vacuity witnesses**: explicit bounded `[0, 1]` Bernoulli/Bool witnesses with strictly
   positive variance proxy, mutual information, conditional mutual information, and generalization
   gap.

## Main declarations

* Risk decomposition & empirical sub-Gaussianity:
  `Papers.arxiv_2107_01131.trueRisk`, `Papers.arxiv_2107_01131.empiricalRisk`,
  `Papers.arxiv_2107_01131.riskUpperBound`,
  `Papers.arxiv_2107_01131.trueRisk_le_empiricalRisk_add_abs_diff`,
  `Papers.arxiv_2107_01131.integral_empiricalRisk_pi`,
  `Papers.arxiv_2107_01131.hasSubgaussianMGF_empiricalRisk_sub_trueRisk`.
* Xu–Raginsky generalization theory:
  `Papers.arxiv_2107_01131.abs_integral_sub_le_sqrt_two_mul_klDiv`,
  `Papers.arxiv_2107_01131.xuRaginsky_generalization_bound`,
  `Papers.arxiv_2107_01131.xuRaginsky_generalization_bound_of_mem_Icc`.
* Conditional mutual information & meta-learning bound:
  `Papers.arxiv_2107_01131.condMutualInfo`,
  `Papers.arxiv_2107_01131.condMutualInfo_eq_klDiv_compProd`,
  `Papers.arxiv_2107_01131.toReal_condMutualInfo_eq_condMutualInfoRVReal_of_disintegrate`,
  `Papers.arxiv_2107_01131.toReal_condMutualInfo_condKernel_eq_condMutualInfoRVReal`,
  `Papers.arxiv_2107_01131.meta_generalization_bound_family`,
  `Papers.arxiv_2107_01131.meta_generalization_bound`,
  `Papers.arxiv_2107_01131.meta_generalization_bound_kernel_of_mem_Icc`,
  `Papers.arxiv_2107_01131.meta_generalization_bound_tendsto`.
* `Meta-FLO` surrogate & witnesses:
  `Papers.arxiv_2107_01131.metaFLOObjective`,
  `Papers.arxiv_2107_01131.metaFLOObjective_le_mutualInfo_bound`,
  `Papers.arxiv_2107_01131.metaFLOObjective_map_le_mutualInfo_bound`,
  `Papers.arxiv_2107_01131.metaFLOObjective_eq_mutualInfo_bound_of_rnDeriv`,
  `Papers.arxiv_2107_01131.expected_trueRisk_le_metaFLOObjective_of_rnDeriv`,
  `Papers.arxiv_2107_01131.xuRaginsky_bool_witness`,
  `Papers.arxiv_2107_01131.meta_bool_witness`,
  `Papers.arxiv_2107_01131.metaFLOObjective_bool_witness`.

## Source correspondence

`FLO-neurips-2022-camera-ready.tex`: Section 3 (lines 1349–1393,
Figure 6), Appendix L (``, ``, lines 2414–2450), and
Theorem 1 of Xu–Raginsky (2017) cited at line 1350.

## Formalization notes

At `FLO-neurips-2022-camera-ready.tex:1359` (`arXiv:2107.01131v3`),
the paper states that $\mathcal{L}_{\texttt{Meta-FLO}}(f)$ upper-bounds $R(f)$, whereas replacing
$I$ by the lower bound $I_{\mathrm{FLO}} \le I$ gives a lower approximation to
$\hat{R} + \lambda \sqrt{I}$ (`metaFLOObjective_le_mutualInfo_bound`,
`metaFLOObjective_bool_witness`) that strictly underestimates $\mathbb{E}[R]$ for suboptimal
critics even under all Xu–Raginsky Theorem 1 standing hypotheses
(`Papers.arxiv_2107_01131.metaflo_suboptimal_not_upper_bound`), and matches the theoretical upper
bound `expected_trueRisk_le_metaFLOObjective_of_rnDeriv` at optimal Radon–Nikodym critics.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2107_01131

section RiskDecomposition

variable {ℳ 𝒵 : Type*}

/-- Population risk $R_\mu(f) = \int \ell(f, z) \, \mathrm{d}\mu(z)$ of model $f$ under data
distribution $\mu$ and loss $\ell$. -/
noncomputable def trueRisk [MeasurableSpace 𝒵] (μ : Measure 𝒵)
    (ℓ : ℳ → 𝒵 → ℝ) (f : ℳ) : ℝ :=
  ∫ z, ℓ f z ∂μ

/-- Definitional unfolding of `trueRisk`. -/
theorem trueRisk_def [MeasurableSpace 𝒵] (μ : Measure 𝒵) (ℓ : ℳ → 𝒵 → ℝ) (f : ℳ) :
    trueRisk μ ℓ f = ∫ z, ℓ f z ∂μ := (rfl)

/-- Pointwise evaluation of `trueRisk`. -/
@[simp, grind =]
theorem trueRisk_apply [MeasurableSpace 𝒵] (μ : Measure 𝒵) (ℓ : ℳ → 𝒵 → ℝ) (f : ℳ) :
    trueRisk μ ℓ f = ∫ z, ℓ f z ∂μ := (rfl)

/-- Empirical risk $\hat{R}_S(f) = \frac{1}{m} \sum_{i=1}^m \ell(f, Z_i)$ over an $m$-sample
dataset $S$. -/
noncomputable def empiricalRisk (m : ℕ) (ℓ : ℳ → 𝒵 → ℝ) (f : ℳ) (S : Fin m → 𝒵) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ℓ f (S i)

/-- Definitional unfolding of `empiricalRisk`. -/
theorem empiricalRisk_def (m : ℕ) (ℓ : ℳ → 𝒵 → ℝ) (f : ℳ) (S : Fin m → 𝒵) :
    empiricalRisk m ℓ f S = (1 / (m : ℝ)) * ∑ i : Fin m, ℓ f (S i) := (rfl)

/-- Pointwise evaluation of `empiricalRisk`. -/
@[simp, grind =]
theorem empiricalRisk_apply (m : ℕ) (ℓ : ℳ → 𝒵 → ℝ) (f : ℳ) (S : Fin m → 𝒵) :
    empiricalRisk m ℓ f S = (1 / (m : ℝ)) * ∑ i : Fin m, ℓ f (S i) := (rfl)

/-- Utility–generalization upper bound $\mathcal{L}_{\mathrm{upper}} = \hat{R} + \mathrm{Gen}$. -/
noncomputable def riskUpperBound (Rhat Gen : ℝ) : ℝ :=
  Rhat + Gen

/-- Definitional unfolding of `riskUpperBound`. -/
theorem riskUpperBound_def (Rhat Gen : ℝ) :
    riskUpperBound Rhat Gen = Rhat + Gen := (rfl)

/-- Pointwise evaluation of `riskUpperBound`. -/
@[simp, grind =]
theorem riskUpperBound_apply (Rhat Gen : ℝ) :
    riskUpperBound Rhat Gen = Rhat + Gen := (rfl)

/-- Abstract utility–generalization inequality $R \le \hat{R} + |R - \hat{R}|$. -/
theorem le_riskUpperBound_abs_diff (R Rhat : ℝ) :
    R ≤ riskUpperBound Rhat |R - Rhat| := by
  rw [riskUpperBound_apply]
  linarith [le_abs_self (R - Rhat)]

/-- Population risk is bounded by empirical risk plus the absolute generalization gap. -/
theorem trueRisk_le_empiricalRisk_add_abs_diff [MeasurableSpace 𝒵]
    (μ : Measure 𝒵) (ℓ : ℳ → 𝒵 → ℝ) (f : ℳ) (m : ℕ) (S : Fin m → 𝒵) :
    trueRisk μ ℓ f ≤
      riskUpperBound (empiricalRisk m ℓ f S) |trueRisk μ ℓ f - empiricalRisk m ℓ f S| :=
  le_riskUpperBound_abs_diff _ _

/-- For a fixed hypothesis $f$, the empirical risk over $m \ge 1$ i.i.d. draws from $\mu$ is an
unbiased estimator of `trueRisk μ ℓ f`. -/
theorem integral_empiricalRisk_pi [MeasurableSpace 𝒵] (μ : Measure 𝒵)
    [IsProbabilityMeasure μ] (ℓ : ℳ → 𝒵 → ℝ) (f : ℳ) {m : ℕ} (hm : 0 < m)
    (hInt : Integrable (ℓ f) μ) :
    ∫ S : Fin m → 𝒵, empiricalRisk m ℓ f S ∂(Measure.pi fun _ : Fin m ↦ μ) =
      trueRisk μ ℓ f := by
  let μm := Measure.pi fun _ : Fin m ↦ μ
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hterm : ∀ i : Fin m, Integrable (fun S : Fin m → 𝒵 ↦ ℓ f (S i)) μm := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ μ) i
    have h' : Integrable (ℓ f) (μm.map (Function.eval i)) := by rwa [hmp.map_eq]
    exact (integrable_map_measure h'.aestronglyMeasurable hmp.measurable.aemeasurable).1 h'
  have hint_eval : ∀ i : Fin m,
      ∫ S : Fin m → 𝒵, ℓ f (S i) ∂μm = trueRisk μ ℓ f := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ μ) i
    have haes : AEStronglyMeasurable (ℓ f) (μm.map (Function.eval i)) := by
      rw [hmp.map_eq]
      exact hInt.aestronglyMeasurable
    rw [trueRisk_apply, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable haes]
  change ∫ S : Fin m → 𝒵, empiricalRisk m ℓ f S ∂μm = trueRisk μ ℓ f
  simp_rw [empiricalRisk_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm i]
  simp_rw [hint_eval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, one_div_mul_cancel hm_ne, one_mul]

/-- If the centered loss $\ell(f, \cdot) - R_\mu(f)$ is $v$-sub-Gaussian under $\mu$, then the
centered empirical risk $\hat{R}_S(f) - R_\mu(f)$ over $m \ge 1$ i.i.d. draws from $\mu$ is
$(v / m)$-sub-Gaussian under $\mu^{\otimes m}$. -/
theorem hasSubgaussianMGF_empiricalRisk_sub_trueRisk [MeasurableSpace 𝒵] (μ : Measure 𝒵)
    [IsProbabilityMeasure μ] (ℓ : ℳ → 𝒵 → ℝ) (f : ℳ) {m : ℕ} (hm : 0 < m) (v : ℝ≥0)
    (hSubG : HasSubgaussianMGF (fun z ↦ ℓ f z - trueRisk μ ℓ f) v μ) :
    HasSubgaussianMGF (fun S : Fin m → 𝒵 ↦ empiricalRisk m ℓ f S - trueRisk μ ℓ f)
      (v / (m : ℝ≥0)) (Measure.pi fun _ : Fin m ↦ μ) := by
  let μm := Measure.pi fun _ : Fin m ↦ μ
  let Y : 𝒵 → ℝ := fun z ↦ ℓ f z - trueRisk μ ℓ f
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hIndep : iIndepFun (fun i (S : Fin m → 𝒵) ↦ Y (S i)) μm :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ hSubG.aemeasurable
  have hEach : ∀ i : Fin m, HasSubgaussianMGF (fun S : Fin m → 𝒵 ↦ Y (S i)) v μm := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ μ) i
    have h1 : HasSubgaussianMGF (Y ∘ Function.eval i) v μm :=
      HasSubgaussianMGF.of_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hSubG)
    exact h1
  have hSum := HasSubgaussianMGF.sum_of_iIndepFun hIndep (s := Finset.univ) (fun i _ ↦ hEach i)
  have hScaled := hSum.const_mul (1 / (m : ℝ))
  have hfn : (fun S : Fin m → 𝒵 ↦ (1 / (m : ℝ)) * ∑ i : Fin m, Y (S i)) =
      fun S : Fin m → 𝒵 ↦ empiricalRisk m ℓ f S - trueRisk μ ℓ f := by
    ext S
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, empiricalRisk_apply]
    rw [← mul_assoc, one_div_mul_cancel hm_ne, one_mul]
  have hm_nn_ne : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsq_nn : (⟨(1 / (m : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = ((m : ℝ≥0) ^ 2)⁻¹ :=
    Subtype.ext (by simp [one_div, inv_pow])
  have hc : (⟨(1 / (m : ℝ)) ^ 2, sq_nonneg _⟩ * ∑ _ : Fin m, v : ℝ≥0) = v / (m : ℝ≥0) := by
    rw [hsq_nn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      pow_two, mul_inv, mul_assoc ((m : ℝ≥0)⁻¹), ← mul_assoc ((m : ℝ≥0)⁻¹) (m : ℝ≥0),
      inv_mul_cancel₀ hm_nn_ne, one_mul, div_eq_mul_inv, mul_comm]
  rw [hfn, hc] at hScaled
  exact hScaled

end RiskDecomposition

section XuRaginsky

/-- **Donsker–Varadhan sub-Gaussian decoupling lemma**: for probability measures $\mu, \nu$, if
$X - \mathbb{E}_\nu[X]$ is $v$-sub-Gaussian under $\nu$ and $X$ is integrable under both $\mu$ and
$\nu$, then $|\mathbb{E}_\mu[X] - \mathbb{E}_\nu[X]| \le \sqrt{2 v \, D(\mu \Vert \nu)}$. -/
theorem abs_integral_sub_le_sqrt_two_mul_klDiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : α → ℝ) (v : ℝ≥0)
    (hSubG : HasSubgaussianMGF (fun x ↦ X x - ∫ x', X x' ∂ν) v ν)
    (hXμ : Integrable X μ) (hXν : Integrable X ν) (hKL : klDiv μ ν ≠ ∞) :
    |∫ x, X x ∂μ - ∫ x, X x ∂ν| ≤ √(2 * (v : ℝ) * (klDiv μ ν).toReal) := by
  let mν : ℝ := ∫ x', X x' ∂ν
  let Y : α → ℝ := fun x ↦ X x - mν
  let δ : ℝ := ∫ x, X x ∂μ - mν
  let K : ℝ := (klDiv μ ν).toReal
  have _ : Integrable X ν := hXν
  have hY_int : Integrable Y μ := hXμ.sub (integrable_const mν)
  have hY_mean : ∫ x, Y x ∂μ = δ := by
    rw [integral_sub hXμ (integrable_const mν), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hbound : ∀ t : ℝ, t * δ - (v : ℝ) * t ^ 2 / 2 ≤ K := fun t ↦ by
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      (hY_int.const_mul t) (hSubG.integrable_exp_mul t)
    have hdv_real := (ENNReal.ofReal_le_iff_le_toReal hKL).1 hdv
    have hcgf : Real.log (∫ x, Real.exp (t * Y x) ∂ν) ≤ (v : ℝ) * t ^ 2 / 2 := by
      have hpos : 0 < ∫ x, Real.exp (t * Y x) ∂ν :=
        integral_exp_pos (hSubG.integrable_exp_mul t)
      calc Real.log (∫ x, Real.exp (t * Y x) ∂ν)
          ≤ Real.log (Real.exp ((v : ℝ) * t ^ 2 / 2)) :=
            Real.log_le_log hpos (hSubG.mgf_le t)
        _ = (v : ℝ) * t ^ 2 / 2 := Real.log_exp _
    rw [integral_const_mul, hY_mean] at hdv_real
    linarith
  by_cases hv : (v : ℝ) = 0
  · have hδ : δ = 0 := by
      by_contra hne
      have h1 := hbound ((K + 1) / δ)
      rw [hv, zero_mul, zero_div, sub_zero, div_mul_cancel₀ _ hne] at h1
      linarith
    rw [show |∫ x, X x ∂μ - ∫ x, X x ∂ν| = |δ| from rfl, hδ, abs_zero, hv, mul_zero,
      zero_mul, Real.sqrt_zero]
  · have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne v.coe_nonneg (Ne.symm hv)
    have hopt := hbound (δ / (v : ℝ))
    have hsq : δ ^ 2 / (2 * (v : ℝ)) ≤ K := by
      calc δ ^ 2 / (2 * (v : ℝ))
          = (δ / (v : ℝ)) * δ - (v : ℝ) * (δ / (v : ℝ)) ^ 2 / 2 := by
            field_simp
            ring
        _ ≤ K := hopt
    have hsq_le : δ ^ 2 ≤ 2 * (v : ℝ) * K := by
      rwa [div_le_iff₀ (mul_pos two_pos hv_pos), mul_comm K (2 * (v : ℝ))] at hsq
    calc |∫ x, X x ∂μ - ∫ x, X x ∂ν|
        = √(δ ^ 2) := (Real.sqrt_sq_eq_abs δ).symm
      _ ≤ √(2 * (v : ℝ) * K) := Real.sqrt_le_sqrt hsq_le

private lemma nonempty_of_isProb {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h
  have huniv : (Set.univ : Set α) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
  have h1 := measure_univ (μ := μ)
  rw [huniv, measure_empty] at h1
  exact zero_ne_one h1

private lemma measurable_trueRisk {𝓦 𝒵 : Type*} [MeasurableSpace 𝓦] [MeasurableSpace 𝒵]
    (μ : Measure 𝒵) [SFinite μ] (ℓ : 𝓦 → 𝒵 → ℝ)
    (hℓ : Measurable (Function.uncurry ℓ)) : Measurable (trueRisk μ ℓ) := by
  simp_rw [show trueRisk μ ℓ = fun w ↦ ∫ z, (Function.uncurry ℓ) (w, z) ∂μ from rfl]
  exact (StronglyMeasurable.integral_prod_right hℓ.stronglyMeasurable).measurable

private lemma measurable_empiricalRisk {𝓦 𝒵 : Type*} [MeasurableSpace 𝓦] [MeasurableSpace 𝒵]
    (m : ℕ) (ℓ : 𝓦 → 𝒵 → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (fun p : 𝓦 × (Fin m → 𝒵) ↦ empiricalRisk m ℓ p.1 p.2) := by
  simp_rw [empiricalRisk_apply]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  exact hℓ.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

private lemma abs_empiricalRisk_le_of_mem_Icc {𝓦 𝒵 : Type*} {m : ℕ} (hm : 0 < m)
    (ℓ : 𝓦 → 𝒵 → ℝ) {a b : ℝ} (hbd : ∀ w z, ℓ w z ∈ Set.Icc a b) (w : 𝓦)
    (S : Fin m → 𝒵) : |empiricalRisk m ℓ w S| ≤ max |a| |b| := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [empiricalRisk_apply, abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
  calc (1 / (m : ℝ)) * |∑ i : Fin m, ℓ w (S i)|
      ≤ (1 / (m : ℝ)) * ∑ i : Fin m, |ℓ w (S i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (m : ℝ)) * ∑ _ : Fin m, max |a| |b| := by
        gcongr with i
        exact abs_le_max_abs_abs (hbd w (S i)).1 (hbd w (S i)).2
    _ = max |a| |b| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, one_div_mul_cancel hm_pos.ne', one_mul]

private lemma abs_trueRisk_le_of_mem_Icc {𝓦 𝒵 : Type*} [MeasurableSpace 𝓦] [MeasurableSpace 𝒵]
    (μ : Measure 𝒵) [IsProbabilityMeasure μ] (ℓ : 𝓦 → 𝒵 → ℝ) {a b : ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (hbd : ∀ w z, ℓ w z ∈ Set.Icc a b) (w : 𝓦) :
    |trueRisk μ ℓ w| ≤ max |a| |b| := by
  rw [trueRisk_apply]
  calc |∫ z, ℓ w z ∂μ|
      ≤ ∫ z, |ℓ w z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, max |a| |b| ∂μ := by
        refine integral_mono ?_ (integrable_const _) fun z ↦
          abs_le_max_abs_abs (hbd w z).1 (hbd w z).2
        exact Integrable.abs (Integrable.of_mem_Icc a b
          (hℓ.comp (measurable_const.prodMk measurable_id)).aemeasurable
          (ae_of_all _ fun z ↦ hbd w z))
    _ = max |a| |b| := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma two_mul_half_norm_sub_sq_div {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    2 * ((‖b - a‖₊ / 2 : ℝ≥0) : ℝ) ^ 2 / (m : ℝ) = (b - a) ^ 2 / (2 * (m : ℝ)) := by
  have hba : (‖b - a‖₊ : ℝ) = b - a := by
    rw [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  simp only [NNReal.coe_div, NNReal.coe_ofNat, hba]
  ring

/-- **Xu–Raginsky sub-Gaussian generalization bound**: for any joint distribution $\rho$ on
$(\mathcal{W} \times \mathcal{Z}^m)$ whose data marginal is $\mu^{\otimes m}$, if the centered
loss $\ell(w, \cdot) - R_\mu(w)$ is $\sigma^2$-sub-Gaussian under $\mu$ for every $w$, then
$|\mathbb{E}_\rho[\hat{R}_S(W) - R_\mu(W)]| \le \sqrt{\frac{2\sigma^2}{m} I(W; S)}$. -/
theorem xuRaginsky_generalization_bound {𝓦 𝒵 : Type*} [MeasurableSpace 𝓦] [MeasurableSpace 𝒵]
    {m : ℕ} (ρ : Measure (𝓦 × (Fin m → 𝒵))) [IsProbabilityMeasure ρ]
    (μ : Measure 𝒵) [IsProbabilityMeasure μ] (ℓ : 𝓦 → 𝒵 → ℝ) (σ : ℝ≥0)
    (hm : 0 < m) (hsnd : ρ.snd = Measure.pi fun _ : Fin m ↦ μ)
    (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hSubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ w z - trueRisk μ ℓ w) (σ ^ 2) μ)
    (hDiffInt : Integrable (fun p : 𝓦 × (Fin m → 𝒵) ↦
      empiricalRisk m ℓ p.1 p.2 - trueRisk μ ℓ p.1) ρ)
    (hfin : mutualInfo ρ ≠ ⊤) :
    |∫ p : 𝓦 × (Fin m → 𝒵), (empiricalRisk m ℓ p.1 p.2 - trueRisk μ ℓ p.1) ∂ρ| ≤
      √(2 * (σ : ℝ) ^ 2 / (m : ℝ) * (mutualInfo ρ).toReal) := by
  let μm := Measure.pi fun _ : Fin m ↦ μ
  let ν : Measure (𝓦 × (Fin m → 𝒵)) := ρ.fst.prod ρ.snd
  let X : 𝓦 × (Fin m → 𝒵) → ℝ := fun p ↦ empiricalRisk m ℓ p.1 p.2 - trueRisk μ ℓ p.1
  have hX_meas : Measurable X :=
    (measurable_empiricalRisk m ℓ hℓ_meas).sub
      ((measurable_trueRisk μ ℓ hℓ_meas).comp measurable_fst)
  have hSubG_emp : ∀ w : 𝓦,
      HasSubgaussianMGF (fun S : Fin m → 𝒵 ↦ X (w, S)) (σ ^ 2 / (m : ℝ≥0)) μm := fun w ↦
    hasSubgaussianMGF_empiricalRisk_sub_trueRisk μ ℓ w hm (σ ^ 2) (hSubG w)
  have hℓ_int : ∀ w : 𝓦, Integrable (ℓ w) μ := fun w ↦
    (((hSubG w).integrable).add (integrable_const (trueRisk μ ℓ w))).congr
      (ae_of_all _ fun z ↦ sub_add_cancel _ _)
  have hslice_zero : ∀ w : 𝓦, ∫ S : Fin m → 𝒵, X (w, S) ∂μm = 0 := fun w ↦ by
    have hint_emp : Integrable (fun S : Fin m → 𝒵 ↦ empiricalRisk m ℓ w S) μm :=
      ((hSubG_emp w).integrable.add (integrable_const (trueRisk μ ℓ w))).congr
        (ae_of_all _ fun S ↦ sub_add_cancel _ _)
    simp only [X]
    rw [integral_sub hint_emp (integrable_const _), integral_empiricalRisk_pi μ ℓ w hm (hℓ_int w),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hexp_int : ∀ t : ℝ,
      Integrable (fun p : 𝓦 × (Fin m → 𝒵) ↦ Real.exp (t * X p)) (ρ.fst.prod μm) := by
    intro t
    have hexp_meas : Measurable (fun p : 𝓦 × (Fin m → 𝒵) ↦ Real.exp (t * X p)) :=
      (measurable_const.mul hX_meas).exp
    rw [integrable_prod_iff hexp_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun w ↦ (hSubG_emp w).integrable_exp_mul t, ?_⟩
    have hnorm_meas : Measurable (fun w : 𝓦 ↦
        ∫ S : Fin m → 𝒵, ‖Real.exp (t * X (w, S))‖ ∂μm) :=
      (StronglyMeasurable.integral_prod_right hexp_meas.norm.stronglyMeasurable).measurable
    refine Integrable.of_bound hnorm_meas.aestronglyMeasurable
      (Real.exp (((σ ^ 2 / (m : ℝ≥0) : ℝ≥0) : ℝ) * t ^ 2 / 2)) (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (hSubG_emp w).mgf_le t
  have hSubG_prod : HasSubgaussianMGF X (σ ^ 2 / (m : ℝ≥0)) (ρ.fst.prod μm) := by
    refine ⟨hexp_int, fun t ↦ ?_⟩
    rw [mgf, integral_prod _ (hexp_int t)]
    calc ∫ w : 𝓦, ∫ S : Fin m → 𝒵, Real.exp (t * X (w, S)) ∂μm ∂ρ.fst
        ≤ ∫ _ : 𝓦, Real.exp (((σ ^ 2 / (m : ℝ≥0) : ℝ≥0) : ℝ) * t ^ 2 / 2) ∂ρ.fst := by
          refine integral_mono (hexp_int t).integral_prod_left (integrable_const _) fun w ↦ ?_
          exact (hSubG_emp w).mgf_le t
      _ = Real.exp (((σ ^ 2 / (m : ℝ≥0) : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hSubG_ν : HasSubgaussianMGF X (σ ^ 2 / (m : ℝ≥0)) ν := by
    simpa only [ν, hsnd] using hSubG_prod
  have hXν : Integrable X ν := hSubG_ν.integrable
  have hmean_ν : ∫ p : 𝓦 × (Fin m → 𝒵), X p ∂ν = 0 := by
    have hprod_int : Integrable X (ρ.fst.prod μm) := by simpa only [ν, hsnd] using hXν
    rw [show ν = ρ.fst.prod μm from congrArg (ρ.fst.prod ·) hsnd, integral_prod _ hprod_int]
    simp_rw [hslice_zero, integral_zero]
  have hSubG_centered :
      HasSubgaussianMGF (fun p ↦ X p - ∫ p', X p' ∂ν) (σ ^ 2 / (m : ℝ≥0)) ν := by
    simpa only [hmean_ν, sub_zero] using hSubG_ν
  have hKL : klDiv ρ ν ≠ ∞ := by simpa only [mutualInfo_def] using hfin
  have hdec := abs_integral_sub_le_sqrt_two_mul_klDiv ρ ν X (σ ^ 2 / (m : ℝ≥0))
    hSubG_centered hDiffInt hXν hKL
  rw [hmean_ν, sub_zero] at hdec
  simpa only [ν, ← mutualInfo_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
    mul_div_assoc'] using hdec

/-- **Xu–Raginsky generalization bound** expressed as `|𝔼[R̂] - 𝔼[R]|` when empirical and true
risks are separately integrable under $\rho$. -/
theorem xuRaginsky_abs_sub_expected_risk_le {𝓦 𝒵 : Type*} [MeasurableSpace 𝓦]
    [MeasurableSpace 𝒵] {m : ℕ} (ρ : Measure (𝓦 × (Fin m → 𝒵))) [IsProbabilityMeasure ρ]
    (μ : Measure 𝒵) [IsProbabilityMeasure μ] (ℓ : 𝓦 → 𝒵 → ℝ) (σ : ℝ≥0)
    (hm : 0 < m) (hsnd : ρ.snd = Measure.pi fun _ : Fin m ↦ μ)
    (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hSubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ w z - trueRisk μ ℓ w) (σ ^ 2) μ)
    (hEmpInt : Integrable (fun p : 𝓦 × (Fin m → 𝒵) ↦ empiricalRisk m ℓ p.1 p.2) ρ)
    (hTrueInt : Integrable (fun p : 𝓦 × (Fin m → 𝒵) ↦ trueRisk μ ℓ p.1) ρ)
    (hfin : mutualInfo ρ ≠ ⊤) :
    |(∫ p : 𝓦 × (Fin m → 𝒵), empiricalRisk m ℓ p.1 p.2 ∂ρ) -
        (∫ p : 𝓦 × (Fin m → 𝒵), trueRisk μ ℓ p.1 ∂ρ)| ≤
      √(2 * (σ : ℝ) ^ 2 / (m : ℝ) * (mutualInfo ρ).toReal) := by
  rw [← integral_sub hEmpInt hTrueInt]
  exact xuRaginsky_generalization_bound ρ μ ℓ σ hm hsnd hℓ_meas hSubG (hEmpInt.sub hTrueInt) hfin

/-- **Bounded-loss Xu–Raginsky generalization bound** via Hoeffding's lemma: when
$\ell(w, z) \in [a, b]$ uniformly, the centered loss is $((b - a) / 2)^2$-sub-Gaussian and the
generalization gap is bounded by $\sqrt{\frac{(b - a)^2}{2m} I(W; S)}$ without extra
integrability assumptions. -/
theorem xuRaginsky_generalization_bound_of_mem_Icc {𝓦 𝒵 : Type*} [MeasurableSpace 𝓦]
    [MeasurableSpace 𝒵] {m : ℕ} (ρ : Measure (𝓦 × (Fin m → 𝒵))) [IsProbabilityMeasure ρ]
    (μ : Measure 𝒵) [IsProbabilityMeasure μ] (ℓ : 𝓦 → 𝒵 → ℝ) {a b : ℝ}
    (hm : 0 < m) (hsnd : ρ.snd = Measure.pi fun _ : Fin m ↦ μ)
    (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hbd : ∀ w z, ℓ w z ∈ Set.Icc a b) (hfin : mutualInfo ρ ≠ ⊤) :
    |∫ p : 𝓦 × (Fin m → 𝒵), (empiricalRisk m ℓ p.1 p.2 - trueRisk μ ℓ p.1) ∂ρ| ≤
      √((b - a) ^ 2 / (2 * (m : ℝ)) * (mutualInfo ρ).toReal) := by
  let σ : ℝ≥0 := ‖b - a‖₊ / 2
  obtain ⟨⟨w₀, _⟩⟩ := nonempty_of_isProb ρ
  obtain ⟨z₀⟩ := nonempty_of_isProb μ
  have hab : a ≤ b := (hbd w₀ z₀).1.trans (hbd w₀ z₀).2
  have hSubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ w z - trueRisk μ ℓ w) (σ ^ 2) μ := fun w ↦ by
    have hm_w : AEMeasurable (ℓ w) μ :=
      (hℓ_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
    simpa only [σ, trueRisk_apply] using
      hasSubgaussianMGF_of_mem_Icc hm_w (ae_of_all _ fun z ↦ hbd w z)
  let C : ℝ := max |a| |b|
  have hDiffMeas : Measurable (fun p : 𝓦 × (Fin m → 𝒵) ↦
      empiricalRisk m ℓ p.1 p.2 - trueRisk μ ℓ p.1) :=
    (measurable_empiricalRisk m ℓ hℓ_meas).sub
      ((measurable_trueRisk μ ℓ hℓ_meas).comp measurable_fst)
  have hDiffInt : Integrable (fun p : 𝓦 × (Fin m → 𝒵) ↦
      empiricalRisk m ℓ p.1 p.2 - trueRisk μ ℓ p.1) ρ := by
    refine Integrable.of_bound hDiffMeas.aestronglyMeasurable (2 * C) (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |empiricalRisk m ℓ p.1 p.2 - trueRisk μ ℓ p.1|
        ≤ |empiricalRisk m ℓ p.1 p.2| + |trueRisk μ ℓ p.1| := abs_sub _ _
      _ ≤ C + C := add_le_add (abs_empiricalRisk_le_of_mem_Icc hm ℓ hbd p.1 p.2)
          (abs_trueRisk_le_of_mem_Icc μ ℓ hℓ_meas hbd p.1)
      _ = 2 * C := (two_mul C).symm
  have hxr := xuRaginsky_generalization_bound ρ μ ℓ σ hm hsnd hℓ_meas hSubG hDiffInt hfin
  rwa [two_mul_half_norm_sub_sq_div hab m] at hxr

end XuRaginsky

section MetaLearningBound

/-- General conditional mutual information $I_\nu(\kappa) = \int_\Theta I(\kappa(\theta)) \,
\mathrm{d}\nu(\theta)$ of a family of conditional joint laws $\kappa : \Theta \to
\mathcal{P}(\mathcal{E} \times \mathcal{S})$ given meta-parameter law $\nu$ on $\Theta$. -/
noncomputable def condMutualInfo {Θ ℰ 𝒮 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace ℰ] [MeasurableSpace 𝒮]
    (ν : Measure Θ) (κ : Θ → Measure (ℰ × 𝒮)) : ℝ≥0∞ :=
  ∫⁻ θ, mutualInfo (κ θ) ∂ν

/-- Definitional unfolding of `condMutualInfo`. -/
theorem condMutualInfo_def {Θ ℰ 𝒮 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace ℰ] [MeasurableSpace 𝒮]
    (ν : Measure Θ) (κ : Θ → Measure (ℰ × 𝒮)) :
    condMutualInfo ν κ = ∫⁻ θ, mutualInfo (κ θ) ∂ν := (rfl)

/-- Pointwise evaluation of `condMutualInfo`. -/
@[simp, grind =]
theorem condMutualInfo_apply {Θ ℰ 𝒮 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace ℰ] [MeasurableSpace 𝒮]
    (ν : Measure Θ) (κ : Θ → Measure (ℰ × 𝒮)) :
    condMutualInfo ν κ = ∫⁻ θ, mutualInfo (κ θ) ∂ν := (rfl)

/-- Conditional mutual information under the zero meta-parameter measure vanishes. -/
theorem condMutualInfo_zero_measure {Θ ℰ 𝒮 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace ℰ] [MeasurableSpace 𝒮] (κ : Θ → Measure (ℰ × 𝒮)) :
    condMutualInfo (0 : Measure Θ) κ = 0 := by
  simp

/-- Conditional mutual information vanishes when every conditional law $\kappa(\theta)$ is a
product of probability measures. -/
theorem condMutualInfo_prod {Θ ℰ 𝒮 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace ℰ] [MeasurableSpace 𝒮] (ν : Measure Θ)
    (κ₁ : Θ → Measure ℰ) (κ₂ : Θ → Measure 𝒮)
    [∀ θ, IsProbabilityMeasure (κ₁ θ)] [∀ θ, IsProbabilityMeasure (κ₂ θ)] :
    condMutualInfo ν (fun θ ↦ (κ₁ θ).prod (κ₂ θ)) = 0 := by
  simp

/-- **Chain rule representation of conditional mutual information**: for any Markov kernel
$\kappa : \Theta \rightsquigarrow \mathcal{E} \times \mathcal{S}$ into a countably generated
(or from a countable) space and finite measure $\nu$ on $\Theta$,
$I_\nu(\kappa) = D(\nu \otimes \kappa \Vert \nu \otimes (\kappa_1 \times \kappa_2))$. -/
theorem condMutualInfo_eq_klDiv_compProd {Θ ℰ 𝒮 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace ℰ] [MeasurableSpace 𝒮]
    [MeasurableSpace.CountableOrCountablyGenerated Θ (ℰ × 𝒮)]
    (ν : Measure Θ) [IsFiniteMeasure ν]
    (κ : Kernel Θ (ℰ × 𝒮)) [IsMarkovKernel κ] :
    condMutualInfo ν κ = klDiv (ν ⊗ₘ κ) (ν ⊗ₘ (Kernel.fst κ ×ₖ Kernel.snd κ)) := by
  rw [condMutualInfo_def, TauCeti.klDiv_compProd_right]
  refine lintegral_congr fun θ ↦ ?_
  rw [Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply, mutualInfo_def]
  rfl

private lemma singleton_map_fst_eq_sum {X Y : Type*} [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) (x : X) :
    ρ.fst {x} = ∑ y : Y, ρ {(x, y)} := by
  rw [Measure.fst_apply (measurableSet_singleton x),
    show Prod.fst ⁻¹' ({x} : Set X) =
      ((({x} : Finset X) ×ˢ (Finset.univ : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
        ext ⟨a, b⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton]

private lemma singleton_map_snd_eq_sum {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) (y : Y) :
    ρ.snd {y} = ∑ x : X, ρ {(x, y)} := by
  rw [Measure.snd_apply (measurableSet_singleton y),
    show Prod.snd ⁻¹' ({y} : Set Y) =
      (((Finset.univ : Finset X) ×ˢ ({y} : Finset Y) : Finset (X × Y)) : Set (X × Y)) by
        ext ⟨a, b⟩; simp [eq_comm],
    ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton]

private lemma sum_negMulLog_div_eq {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (f : ι → ℝ) :
    c * ∑ i : ι, Real.negMulLog (f i / c) = ∑ i : ι, f i * Real.log (c / f i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hfi : f i = 0
  · simp [hfi]
  · rw [Real.negMulLog, Real.log_div hfi hc.ne', Real.log_div hc.ne' hfi]
    have hc' := hc.ne'
    field_simp
    ring

/-- On finite singleton spaces, `condMutualInfo` agrees with
`InformationTheory.condMutualInfoRVReal` for any family $\kappa : Z \to \mathcal{P}(X \times Y)$
disintegrating the joint pushforward law. -/
theorem toReal_condMutualInfo_eq_condMutualInfoRVReal_of_disintegrate
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (κ : Z → Measure (X × Y))
    (hκ_prob : ∀ w, (P.map W) {w} ≠ 0 → IsProbabilityMeasure (κ w))
    (hκ_eq : ∀ w, (P.map W) {w} ≠ 0 → ∀ x y,
      (κ w) {(x, y)} =
        ((P.map W) {w})⁻¹ * P.map (fun ω ↦ ((U ω, V ω), W ω)) {((x, y), w)}) :
    (condMutualInfo (P.map W) κ).toReal = condMutualInfoRVReal U V W P := by
  classical
  let ν := P.map W
  let μ := P.map fun ω ↦ ((U ω, V ω), W ω)
  let ρUW := P.map fun ω ↦ (U ω, W ω)
  let ρVW := P.map fun ω ↦ (V ω, W ω)
  have hcond_eq : condMutualInfo ν κ = ∑ w : Z, mutualInfo (κ w) * ν {w} := by
    rw [condMutualInfo_def, lintegral_fintype]
  have hterm_ne_top : ∀ w : Z, mutualInfo (κ w) * ν {w} ≠ ⊤ := fun w ↦ by
    by_cases hw : ν {w} = 0
    · simp [hw]
    · have _ := hκ_prob w hw
      exact ENNReal.mul_ne_top (mutualInfo_ne_top_of_fintype (κ w)) (measure_ne_top ν _)
  have hμ_snd : μ.snd = ν := Measure.snd_map_prodMk₀ (hU.prodMk hV) hW
  have hUW_snd : ρUW.snd = ν := Measure.snd_map_prodMk₀ hU hW
  have hVW_snd : ρVW.snd = ν := Measure.snd_map_prodMk₀ hV hW
  have hUW_marg : ∀ x w, ρUW.real {(x, w)} = ∑ y : Y, μ.real {((x, y), w)} := fun x w ↦ by
    let proj1 : (X × Y) × Z → X × Z := fun p ↦ (p.1.1, p.2)
    have hproj1 : Measurable proj1 := by fun_prop
    have hmap : ρUW = μ.map proj1 :=
      (AEMeasurable.map_map_of_aemeasurable hproj1.aemeasurable
        ((hU.prodMk hV).prodMk hW)).symm
    rw [hmap, Measure.real, Measure.map_apply hproj1 (measurableSet_singleton _)]
    have hpre : proj1 ⁻¹' {(x, w)} =
        ((Finset.univ.image fun y : Y ↦ ((x, y), w) : Finset ((X × Y) × Z)) :
          Set ((X × Y) × Z)) := by
      ext ⟨⟨a, b⟩, c⟩
      simp [proj1, Prod.ext_iff, eq_comm]
    rw [hpre, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _,
      Finset.sum_image (fun y₁ _ y₂ _ h ↦ by simpa using h)]
    rfl
  have hVW_marg : ∀ y w, ρVW.real {(y, w)} = ∑ x : X, μ.real {((x, y), w)} := fun y w ↦ by
    let proj2 : (X × Y) × Z → Y × Z := fun p ↦ (p.1.2, p.2)
    have hproj2 : Measurable proj2 := by fun_prop
    have hmap : ρVW = μ.map proj2 :=
      (AEMeasurable.map_map_of_aemeasurable hproj2.aemeasurable
        ((hU.prodMk hV).prodMk hW)).symm
    rw [hmap, Measure.real, Measure.map_apply hproj2 (measurableSet_singleton _)]
    have hpre : proj2 ⁻¹' {(y, w)} =
        ((Finset.univ.image fun x : X ↦ ((x, y), w) : Finset ((X × Y) × Z)) :
          Set ((X × Y) × Z)) := by
      ext ⟨⟨a, b⟩, c⟩
      simp [proj2, Prod.ext_iff, eq_comm]
    rw [hpre, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _,
      Finset.sum_image (fun x₁ _ x₂ _ h ↦ by simpa using h)]
    rfl
  have htoReal : (condMutualInfo ν κ).toReal =
      ∑ w : Z, (ν.real {w} * (if hw : ν {w} = 0 then 0 else (mutualInfo (κ w)).toReal)) := by
    rw [hcond_eq, ENNReal.toReal_sum fun w _ ↦ hterm_ne_top w]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : ν {w} = 0
    · simp [hw, Measure.real]
    · split_ifs
      simp [ENNReal.toReal_mul, Measure.real, mul_comm]
  rw [htoReal, condMutualInfoRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def]
  change (∑ w : Z, ν.real {w} * (if hw : ν {w} = 0 then 0 else (mutualInfo (κ w)).toReal)) =
    condEntropyReal ρUW + condEntropyReal ρVW - condEntropyReal μ
  rw [condEntropyReal_def, condEntropyReal_def, condEntropyReal_def, hUW_snd, hVW_snd, hμ_snd,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : ν {w} = 0
  · have hν0 : ν.real {w} = 0 := by simp [Measure.real, hw]
    have hμ0 : ∀ x y, μ.real {((x, y), w)} = 0 := fun x y ↦ by
      have hle : μ {((x, y), w)} ≤ μ.snd {w} := by
        rw [Measure.snd_apply (measurableSet_singleton w)]
        exact measure_mono fun z hz ↦ by simp only [Set.mem_singleton_iff] at hz; simp [hz]
      rw [hμ_snd, hw, nonpos_iff_eq_zero] at hle
      simp [Measure.real, hle]
    simp [hw, hν0, hUW_marg, hVW_marg, hμ0]
  · split_ifs
    have _ := hκ_prob w hw
    have hw_pos : 0 < ν.real {w} := ENNReal.toReal_pos hw (measure_ne_top ν _)
    have hκ_real : ∀ x y, (κ w).real {(x, y)} = μ.real {((x, y), w)} / ν.real {w} :=
      fun x y ↦ by
        rw [Measure.real, hκ_eq w hw x y, ENNReal.toReal_mul, ENNReal.toReal_inv,
          Measure.real, Measure.real, div_eq_mul_inv, mul_comm]
    have hκ_fst : ∀ x, (κ w).fst.real {x} = ρUW.real {(x, w)} / ν.real {w} := fun x ↦ by
      rw [Measure.real, singleton_map_fst_eq_sum (κ w) x,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
      simp_rw [← Measure.real_def, hκ_real, ← Finset.sum_div, hUW_marg]
    have hκ_snd : ∀ y, (κ w).snd.real {y} = ρVW.real {(y, w)} / ν.real {w} := fun y ↦ by
      rw [Measure.real, singleton_map_snd_eq_sum (κ w) y,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
      simp_rw [← Measure.real_def, hκ_real, ← Finset.sum_div, hVW_marg]
    rw [toReal_mutualInfo_eq (κ w), mul_sub, mul_add, shannonEntropyReal_def,
      shannonEntropyReal_def, shannonEntropyReal_def]
    simp_rw [hκ_fst, hκ_snd, hκ_real]
    rw [sum_negMulLog_div_eq hw_pos (fun x ↦ ρUW.real {(x, w)}),
      sum_negMulLog_div_eq hw_pos (fun y ↦ ρVW.real {(y, w)}),
      sum_negMulLog_div_eq hw_pos (fun p : X × Y ↦ μ.real {(p, w)}),
      Fintype.sum_prod_type]

/-- Exact equivalence of `condMutualInfo` using the regular conditional distribution `condKernel`
and `InformationTheory.condMutualInfoRVReal` on discrete finite standard Borel spaces. -/
theorem toReal_condMutualInfo_condKernel_eq_condMutualInfoRVReal
    {Ω X Y Z : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Fintype Z]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    (condMutualInfo (P.map W)
        (fun w ↦ (P.map fun ω ↦ (W ω, (U ω, V ω))).condKernel w)).toReal =
      condMutualInfoRVReal U V W P := by
  let ρ := P.map fun ω ↦ (W ω, (U ω, V ω))
  have _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hW.prodMk (hU.prodMk hV))).2 inferInstance
  have hfst : ρ.fst = P.map W := Measure.fst_map_prodMk₀ hW (hU.prodMk hV)
  refine toReal_condMutualInfo_eq_condMutualInfoRVReal_of_disintegrate hU hV hW ρ.condKernel
    (fun _ _ ↦ inferInstance) (fun w hw x y ↦ ?_)
  have hw_fst : ρ.fst {w} ≠ 0 := by rwa [hfst]
  rw [Measure.condKernel_apply_of_ne_zero hw_fst {(x, y)}, Set.singleton_prod_singleton, hfst]
  congr 1
  have hswap : P.map (fun ω ↦ ((U ω, V ω), W ω)) = ρ.map Prod.swap :=
    (AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
      (hW.prodMk (hU.prodMk hV))).symm
  rw [hswap, Measure.map_apply measurable_swap (measurableSet_singleton _)]
  congr 1
  ext ⟨a, b⟩
  simp [Prod.ext_iff, and_comm]

private lemma integrable_sqrt_of_nonneg {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) [IsFiniteMeasure ν] {g : Θ → ℝ}
    (hg_nn : ∀ θ, 0 ≤ g θ) (hg_int : Integrable g ν) :
    Integrable (fun θ ↦ √(g θ)) ν := by
  refine Integrable.mono' (hg_int.add (integrable_const 1))
    (Real.continuous_sqrt.comp_aestronglyMeasurable hg_int.aestronglyMeasurable)
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : (√(g θ)) ^ 2 ≤ (g θ + 1) ^ 2 := by
    rw [Real.sq_sqrt (hg_nn θ)]
    nlinarith [hg_nn θ]
  exact (abs_le_of_sq_le_sq' hsq (by linarith [hg_nn θ])).2

private lemma integral_sqrt_le_sqrt_integral {Θ : Type*} [MeasurableSpace Θ]
    (ν : Measure Θ) [IsProbabilityMeasure ν] {g : Θ → ℝ}
    (hg_nn : ∀ θ, 0 ≤ g θ) (hg_int : Integrable g ν) :
    ∫ θ, √(g θ) ∂ν ≤ √(∫ θ, g θ ∂ν) := by
  have hsqrt_int : Integrable (fun θ ↦ √(g θ)) ν :=
    integrable_sqrt_of_nonneg ν hg_nn hg_int
  set m : ℝ := ∫ θ, g θ ∂ν
  have hm_nn : 0 ≤ m := integral_nonneg hg_nn
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · have hae : g =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg_int).1 hm0.symm
    have hae_sqrt : (fun θ ↦ √(g θ)) =ᵐ[ν] fun _ ↦ 0 := by
      filter_upwards [hae] with θ hθ
      simp [hθ]
    rw [integral_congr_ae hae_sqrt, integral_zero, ← hm0, Real.sqrt_zero]
  · have hpt : ∀ θ, 2 * √m * √(g θ) ≤ g θ + m := fun θ ↦ by
      have hsq : 0 ≤ (√(g θ) - √m) ^ 2 := sq_nonneg _
      nlinarith [Real.sq_sqrt (hg_nn θ), Real.sq_sqrt hm_nn]
    have hint_mul : ∫ θ, (2 * √m * √(g θ)) ∂ν ≤ ∫ θ, (g θ + m) ∂ν :=
      integral_mono (hsqrt_int.const_mul _) (hg_int.add (integrable_const m)) hpt
    rw [integral_const_mul, integral_add hg_int (integrable_const m), integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hint_mul
    have h2 : 0 < 2 * √m := mul_pos two_pos (Real.sqrt_pos.mpr hm_pos)
    have hsq_m : √m * √m = m := Real.mul_self_sqrt hm_nn
    nlinarith

/-- **Meta-learning generalization bound (task-dependent data distributions)**: given a
meta-parameter law $\nu$ on $\Theta$ and conditional task laws $\kappa(\theta)$ on
$\mathcal{E} \times \mathcal{Z}^m$ with data marginals $\mu(\theta)^{\otimes m}$,
$|\mathbb{E}_\nu[\mathbb{E}_{\kappa(\theta)}[\hat{R}_\theta - R_\theta]]| \le
\sqrt{\frac{2\sigma^2}{m} I_\nu(\kappa)}$. -/
theorem meta_generalization_bound_family {Θ ℰ 𝒵 : Type*}
    [MeasurableSpace Θ] [MeasurableSpace ℰ] [MeasurableSpace 𝒵] {m : ℕ}
    (ν : Measure Θ) [IsProbabilityMeasure ν]
    (κ : Θ → Measure (ℰ × (Fin m → 𝒵))) (μ : Θ → Measure 𝒵)
    [∀ θ, IsProbabilityMeasure (κ θ)] [∀ θ, IsProbabilityMeasure (μ θ)]
    (ℓ : Θ → ℰ → 𝒵 → ℝ) (σ : ℝ≥0)
    (hm : 0 < m) (hsnd : ∀ θ, (κ θ).snd = Measure.pi fun _ : Fin m ↦ μ θ)
    (hℓ_meas : ∀ θ, Measurable (Function.uncurry (ℓ θ)))
    (hSubG : ∀ θ e, HasSubgaussianMGF (fun z ↦ ℓ θ e z - trueRisk (μ θ) (ℓ θ) e) (σ ^ 2) (μ θ))
    (hDiffInt : ∀ θ, Integrable (fun p : ℰ × (Fin m → 𝒵) ↦
      empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk (μ θ) (ℓ θ) p.1) (κ θ))
    (hOuterInt : Integrable (fun θ ↦ ∫ p : ℰ × (Fin m → 𝒵),
      (empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk (μ θ) (ℓ θ) p.1) ∂(κ θ)) ν)
    (hmi_meas : AEMeasurable (fun θ ↦ mutualInfo (κ θ)) ν)
    (hfin : condMutualInfo ν κ ≠ ⊤) :
    |∫ θ : Θ, (∫ p : ℰ × (Fin m → 𝒵),
        (empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk (μ θ) (ℓ θ) p.1) ∂(κ θ)) ∂ν| ≤
      √(2 * (σ : ℝ) ^ 2 / (m : ℝ) * (condMutualInfo ν κ).toReal) := by
  let c : ℝ := 2 * (σ : ℝ) ^ 2 / (m : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  let Δ : Θ → ℝ := fun θ ↦ ∫ p : ℰ × (Fin m → 𝒵),
    (empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk (μ θ) (ℓ θ) p.1) ∂(κ θ)
  let g : Θ → ℝ := fun θ ↦ c * (mutualInfo (κ θ)).toReal
  have hae_lt : ∀ᵐ θ ∂ν, mutualInfo (κ θ) < ⊤ :=
    ae_lt_top' hmi_meas (by simpa only [condMutualInfo_def] using hfin)
  have hg_int : Integrable g ν :=
    (integrable_toReal_of_lintegral_ne_top hmi_meas
      (by simpa only [condMutualInfo_def] using hfin)).const_mul c
  have hg_nn : ∀ θ, 0 ≤ g θ := fun θ ↦ mul_nonneg hc_nn ENNReal.toReal_nonneg
  have hsqrt_int : Integrable (fun θ ↦ √(g θ)) ν :=
    integrable_sqrt_of_nonneg ν hg_nn hg_int
  have hae_bound : ∀ᵐ θ ∂ν, |Δ θ| ≤ √(g θ) := by
    filter_upwards [hae_lt] with θ hθ_lt
    exact xuRaginsky_generalization_bound (κ θ) (μ θ) (ℓ θ) σ hm (hsnd θ) (hℓ_meas θ)
      (hSubG θ) (hDiffInt θ) hθ_lt.ne
  have hg_mean : ∫ θ, g θ ∂ν = c * (condMutualInfo ν κ).toReal := by
    simp only [g]
    rw [integral_const_mul, integral_toReal hmi_meas hae_lt, condMutualInfo_def]
  calc |∫ θ, Δ θ ∂ν|
      ≤ ∫ θ, |Δ θ| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ θ, √(g θ) ∂ν := integral_mono_ae hOuterInt.abs hsqrt_int hae_bound
    _ ≤ √(∫ θ, g θ ∂ν) := integral_sqrt_le_sqrt_integral ν hg_nn hg_int
    _ = √(2 * (σ : ℝ) ^ 2 / (m : ℝ) * (condMutualInfo ν κ).toReal) := by rw [hg_mean]

/-- **Meta-learning generalization bound** for fixed task-data marginal $\mu$ and conditional
adaptation law $\kappa(\theta)$ given meta-parameter $\theta \sim \nu$:
$|\mathbb{E}_\nu[\mathbb{E}_{\kappa(\theta)}[\hat{R}_\theta - R_\mu]]| \le
\sqrt{\frac{2\sigma^2}{m} I(E_t; \mathbb{S}_t \mid \Theta)}$. -/
theorem meta_generalization_bound {Θ ℰ 𝒵 : Type*}
    [MeasurableSpace Θ] [MeasurableSpace ℰ] [MeasurableSpace 𝒵] {m : ℕ}
    (ν : Measure Θ) [IsProbabilityMeasure ν]
    (κ : Θ → Measure (ℰ × (Fin m → 𝒵))) (μ : Measure 𝒵)
    [∀ θ, IsProbabilityMeasure (κ θ)] [IsProbabilityMeasure μ]
    (ℓ : Θ → ℰ → 𝒵 → ℝ) (σ : ℝ≥0)
    (hm : 0 < m) (hsnd : ∀ θ, (κ θ).snd = Measure.pi fun _ : Fin m ↦ μ)
    (hℓ_meas : ∀ θ, Measurable (Function.uncurry (ℓ θ)))
    (hSubG : ∀ θ e, HasSubgaussianMGF (fun z ↦ ℓ θ e z - trueRisk μ (ℓ θ) e) (σ ^ 2) μ)
    (hDiffInt : ∀ θ, Integrable (fun p : ℰ × (Fin m → 𝒵) ↦
      empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1) (κ θ))
    (hOuterInt : Integrable (fun θ ↦ ∫ p : ℰ × (Fin m → 𝒵),
      (empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1) ∂(κ θ)) ν)
    (hmi_meas : AEMeasurable (fun θ ↦ mutualInfo (κ θ)) ν)
    (hfin : condMutualInfo ν κ ≠ ⊤) :
    |∫ θ : Θ, (∫ p : ℰ × (Fin m → 𝒵),
        (empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1) ∂(κ θ)) ∂ν| ≤
      √(2 * (σ : ℝ) ^ 2 / (m : ℝ) * (condMutualInfo ν κ).toReal) :=
  meta_generalization_bound_family ν κ (fun _ ↦ μ) ℓ σ hm hsnd hℓ_meas hSubG hDiffInt
    hOuterInt hmi_meas hfin

/-- **Markov-kernel bounded-loss meta-learning generalization bound**: for a Markov kernel
$\kappa : \Theta \rightsquigarrow \mathcal{E} \times \mathcal{Z}^m$ into a countably generated
space and jointly measurable bounded loss $\ell(\theta, e, z) \in [a, b]$, measurability of
$\theta \mapsto I(\kappa(\theta))$, sub-Gaussianity, and both inner and outer integrability hold
automatically. -/
theorem meta_generalization_bound_kernel_of_mem_Icc {Θ ℰ 𝒵 : Type*}
    [MeasurableSpace Θ] [MeasurableSpace ℰ] [MeasurableSpace 𝒵] {m : ℕ}
    [MeasurableSpace.CountableOrCountablyGenerated Θ (ℰ × (Fin m → 𝒵))]
    (ν : Measure Θ) [IsProbabilityMeasure ν]
    (κ : Kernel Θ (ℰ × (Fin m → 𝒵))) [IsMarkovKernel κ]
    (μ : Measure 𝒵) [IsProbabilityMeasure μ]
    (ℓ : Θ → ℰ → 𝒵 → ℝ) {a b : ℝ}
    (hm : 0 < m) (hsnd : ∀ θ, (κ θ).snd = Measure.pi fun _ : Fin m ↦ μ)
    (hℓ_meas : Measurable fun p : (Θ × ℰ) × 𝒵 ↦ ℓ p.1.1 p.1.2 p.2)
    (hbd : ∀ θ e z, ℓ θ e z ∈ Set.Icc a b) (hfin : condMutualInfo ν κ ≠ ⊤) :
    |∫ θ : Θ, (∫ p : ℰ × (Fin m → 𝒵),
        (empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1) ∂(κ θ)) ∂ν| ≤
      √((b - a) ^ 2 / (2 * (m : ℝ)) * (condMutualInfo ν κ).toReal) := by
  obtain ⟨θ₀⟩ := nonempty_of_isProb ν
  obtain ⟨z₀⟩ := nonempty_of_isProb μ
  obtain ⟨⟨e₀, _⟩⟩ := nonempty_of_isProb (κ θ₀)
  have hab : a ≤ b := (hbd θ₀ e₀ z₀).1.trans (hbd θ₀ e₀ z₀).2
  let σ : ℝ≥0 := ‖b - a‖₊ / 2
  have hℓ_θ : ∀ θ, Measurable (Function.uncurry (ℓ θ)) := fun θ ↦
    hℓ_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hSubG : ∀ θ e, HasSubgaussianMGF (fun z ↦ ℓ θ e z - trueRisk μ (ℓ θ) e) (σ ^ 2) μ :=
    fun θ e ↦ by
      have hm_e : AEMeasurable (ℓ θ e) μ :=
        ((hℓ_θ θ).comp (measurable_const.prodMk measurable_id)).aemeasurable
      simpa only [σ, trueRisk_apply] using
        hasSubgaussianMGF_of_mem_Icc hm_e (ae_of_all _ fun z ↦ hbd θ e z)
  let C : ℝ := max |a| |b|
  have hdiff_bd : ∀ θ (p : ℰ × (Fin m → 𝒵)),
      |empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1| ≤ 2 * C := fun θ p ↦
    calc |empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1|
        ≤ |empiricalRisk m (ℓ θ) p.1 p.2| + |trueRisk μ (ℓ θ) p.1| := abs_sub _ _
      _ ≤ C + C := add_le_add (abs_empiricalRisk_le_of_mem_Icc hm (ℓ θ) (hbd θ) p.1 p.2)
          (abs_trueRisk_le_of_mem_Icc μ (ℓ θ) (hℓ_θ θ) (hbd θ) p.1)
      _ = 2 * C := (two_mul C).symm
  have hDiff_meas : Measurable (fun q : Θ × (ℰ × (Fin m → 𝒵)) ↦
      empiricalRisk m (ℓ q.1) q.2.1 q.2.2 - trueRisk μ (ℓ q.1) q.2.1) := by
    have hemp_q : Measurable (fun q : Θ × (ℰ × (Fin m → 𝒵)) ↦
        empiricalRisk m (ℓ q.1) q.2.1 q.2.2) := by
      simp_rw [empiricalRisk_apply]
      refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      exact hℓ_meas.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
    have htrue_q : Measurable (fun q : Θ × (ℰ × (Fin m → 𝒵)) ↦ trueRisk μ (ℓ q.1) q.2.1) := by
      have hm_te : Measurable (fun te : Θ × ℰ ↦ trueRisk μ (ℓ te.1) te.2) := by
        simp_rw [show (fun te : Θ × ℰ ↦ trueRisk μ (ℓ te.1) te.2) =
            fun te ↦ ∫ z, (fun p : (Θ × ℰ) × 𝒵 ↦ ℓ p.1.1 p.1.2 p.2) (te, z) ∂μ from rfl]
        exact (StronglyMeasurable.integral_prod_right hℓ_meas.stronglyMeasurable).measurable
      exact hm_te.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact hemp_q.sub htrue_q
  have hDiffInt : ∀ θ, Integrable (fun p : ℰ × (Fin m → 𝒵) ↦
      empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1) (κ θ) := fun θ ↦
    Integrable.of_bound
      (hDiff_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (2 * C) (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hdiff_bd θ p)
  have hOuterInt : Integrable (fun θ ↦ ∫ p : ℰ × (Fin m → 𝒵),
      (empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1) ∂(κ θ)) ν := by
    have houter_meas : Measurable (fun θ ↦ ∫ p : ℰ × (Fin m → 𝒵),
        (empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1) ∂(κ θ)) :=
      (StronglyMeasurable.integral_kernel_prod_right' hDiff_meas.stronglyMeasurable).measurable
    refine Integrable.of_bound houter_meas.aestronglyMeasurable (2 * C) (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∫ p : ℰ × (Fin m → 𝒵), (empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1) ∂(κ θ)|
        ≤ ∫ p : ℰ × (Fin m → 𝒵), |empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1| ∂(κ θ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, (2 * C) ∂(κ θ) :=
          integral_mono (hDiffInt θ).abs (integrable_const _) (hdiff_bd θ)
      _ = 2 * C := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hmi_meas : AEMeasurable (fun θ ↦ mutualInfo (κ θ)) ν := by
    have h_eq : (fun θ ↦ mutualInfo (κ θ)) =
        fun θ ↦ klDiv (κ θ) ((Kernel.fst κ ×ₖ Kernel.snd κ) θ) := funext fun θ ↦ by
      rw [mutualInfo_def, Kernel.prod_apply, Kernel.fst_apply, Kernel.snd_apply]
      rfl
    rw [h_eq]
    exact (ProbabilityTheory.Kernel.measurable_klDiv κ
      (Kernel.fst κ ×ₖ Kernel.snd κ)).aemeasurable
  have hmeta := meta_generalization_bound ν κ μ ℓ σ hm hsnd hℓ_θ hSubG hDiffInt hOuterInt
    hmi_meas hfin
  rwa [two_mul_half_norm_sub_sq_div hab m] at hmeta

/-- **Asymptotic $n \to \infty$ meta-learning generalization bound**: if finite-task-count
meta-generalization gaps `gap n` converge to $L$ and are asymptotically dominated by the
conditional within-task gap plus a vanishing cross-task error `rem n → 0`, then
$|L| \le \sqrt{\frac{2\sigma^2}{m} I_\nu(\kappa)}$. -/
theorem meta_generalization_bound_tendsto {Θ ℰ 𝒵 : Type*}
    [MeasurableSpace Θ] [MeasurableSpace ℰ] [MeasurableSpace 𝒵] {m : ℕ}
    (ν : Measure Θ) [IsProbabilityMeasure ν]
    (κ : Θ → Measure (ℰ × (Fin m → 𝒵))) (μ : Measure 𝒵)
    [∀ θ, IsProbabilityMeasure (κ θ)] [IsProbabilityMeasure μ]
    (ℓ : Θ → ℰ → 𝒵 → ℝ) (σ : ℝ≥0)
    (hm : 0 < m) (hsnd : ∀ θ, (κ θ).snd = Measure.pi fun _ : Fin m ↦ μ)
    (hℓ_meas : ∀ θ, Measurable (Function.uncurry (ℓ θ)))
    (hSubG : ∀ θ e, HasSubgaussianMGF (fun z ↦ ℓ θ e z - trueRisk μ (ℓ θ) e) (σ ^ 2) μ)
    (hDiffInt : ∀ θ, Integrable (fun p : ℰ × (Fin m → 𝒵) ↦
      empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1) (κ θ))
    (hOuterInt : Integrable (fun θ ↦ ∫ p : ℰ × (Fin m → 𝒵),
      (empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1) ∂(κ θ)) ν)
    (hmi_meas : AEMeasurable (fun θ ↦ mutualInfo (κ θ)) ν)
    (hfin : condMutualInfo ν κ ≠ ⊤)
    {gap rem : ℕ → ℝ} {L : ℝ}
    (hgap : Tendsto gap atTop (𝓝 L)) (hrem : Tendsto rem atTop (𝓝 0))
    (hdom : ∀ᶠ n in atTop, |gap n| ≤
      |∫ θ : Θ, (∫ p : ℰ × (Fin m → 𝒵),
        (empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1) ∂(κ θ)) ∂ν| + rem n) :
    |L| ≤ √(2 * (σ : ℝ) ^ 2 / (m : ℝ) * (condMutualInfo ν κ).toReal) := by
  let B := |∫ θ : Θ, (∫ p : ℰ × (Fin m → 𝒵),
    (empiricalRisk m (ℓ θ) p.1 p.2 - trueRisk μ (ℓ θ) p.1) ∂(κ θ)) ∂ν|
  have hlim_rhs : Tendsto (fun n ↦ B + rem n) atTop (𝓝 B) := by
    simpa only [add_zero] using tendsto_const_nhds.add hrem
  have hL_le_B : |L| ≤ B := le_of_tendsto_of_tendsto hgap.abs hlim_rhs hdom
  exact hL_le_B.trans
    (meta_generalization_bound ν κ μ ℓ σ hm hsnd hℓ_meas hSubG hDiffInt hOuterInt hmi_meas hfin)

end MetaLearningBound

section MetaFLOObjective

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- `Meta-FLO` regularized training objective $\mathcal{L}_{\texttt{Meta-FLO}} = \hat{R} +
\lambda \sqrt{\max(0, I_{\mathrm{FLO}}(\rho \mid g, u))}$, serving as a computationally tractable
lower surrogate for the information-theoretic generalization bound
$\hat{R} + \lambda \sqrt{I(\rho)}$. -/
noncomputable def metaFLOObjective (Rhat lam : ℝ) (ρ : Measure (α × β))
    (g u : α → β → ℝ) : ℝ :=
  Rhat + lam * √(max 0 (floLowerBound ρ g u))

/-- Definitional unfolding of `metaFLOObjective`. -/
theorem metaFLOObjective_def (Rhat lam : ℝ) (ρ : Measure (α × β)) (g u : α → β → ℝ) :
    metaFLOObjective Rhat lam ρ g u = Rhat + lam * √(max 0 (floLowerBound ρ g u)) := (rfl)

/-- Pointwise evaluation of `metaFLOObjective`. -/
@[simp, grind =]
theorem metaFLOObjective_apply (Rhat lam : ℝ) (ρ : Measure (α × β)) (g u : α → β → ℝ) :
    metaFLOObjective Rhat lam ρ g u = Rhat + lam * √(max 0 (floLowerBound ρ g u)) := (rfl)

/-- For $\lambda \ge 0$ and admissible critics $(g, u)$, `metaFLOObjective` lower-approximates the
information-theoretic bound $\hat{R} + \lambda \sqrt{I(\rho)}$. (See the module formalization
notes regarding the paper's prose upper-bound remark at line 1359.) -/
theorem metaFLOObjective_le_mutualInfo_bound (Rhat lam : ℝ) (hlam : 0 ≤ lam)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (g u : α → β → ℝ) (hg : Measurable (Function.uncurry g))
    (huInt : Integrable (fun z : α × β ↦
      u z.1 z.2 + Real.exp (-u z.1 z.2) * contrastNormalizer ρ.snd g z.1 z.2) ρ)
    (hgInt : Integrable (fun z : α × β ↦ g z.1 z.2) ρ)
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) ρ.snd)
    (hLogInt : Integrable (fun x : α ↦ Real.log (∫ y', Real.exp (g x y') ∂ρ.snd)) ρ.fst)
    (hfin : mutualInfo ρ ≠ ⊤) :
    metaFLOObjective Rhat lam ρ g u ≤ Rhat + lam * √((mutualInfo ρ).toReal) := by
  have hflo := floLowerBound_le_toReal_mutualInfo ρ g u hg huInt hgInt hExpInt hLogInt hfin
  have hmax : max 0 (floLowerBound ρ g u) ≤ (mutualInfo ρ).toReal :=
    max_le ENNReal.toReal_nonneg hflo
  rw [metaFLOObjective_apply]
  gcongr

/-- **Data-processed `Meta-FLO` bound**: evaluating `metaFLOObjective` on encoded representations
$(\hat{E}_t, \hat{\mathcal{D}}_t) = (\varphi(X), \psi(Y))$ remains upper-bounded by
$\hat{R} + \lambda \sqrt{I(\rho)}$. -/
theorem metaFLOObjective_map_le_mutualInfo_bound {γ δ : Type*}
    [MeasurableSpace γ] [MeasurableSpace δ] (Rhat lam : ℝ) (hlam : 0 ≤ lam)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {φ : α → γ} {ψ : β → δ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (g u : γ → δ → ℝ) (hg : Measurable (Function.uncurry g))
    (huInt : Integrable (fun z : γ × δ ↦
      u z.1 z.2 + Real.exp (-u z.1 z.2) *
        contrastNormalizer (ρ.map (Prod.map φ ψ)).snd g z.1 z.2) (ρ.map (Prod.map φ ψ)))
    (hgInt : Integrable (fun z : γ × δ ↦ g z.1 z.2) (ρ.map (Prod.map φ ψ)))
    (hExpInt : ∀ x, Integrable (fun y' ↦ Real.exp (g x y')) (ρ.map (Prod.map φ ψ)).snd)
    (hLogInt : Integrable (fun x : γ ↦
      Real.log (∫ y', Real.exp (g x y') ∂(ρ.map (Prod.map φ ψ)).snd))
      (ρ.map (Prod.map φ ψ)).fst)
    (hfin : mutualInfo ρ ≠ ⊤) :
    metaFLOObjective Rhat lam (ρ.map (Prod.map φ ψ)) g u ≤
      Rhat + lam * √((mutualInfo ρ).toReal) := by
  have hdpi : mutualInfo (ρ.map (Prod.map φ ψ)) ≤ mutualInfo ρ :=
    mutualInfo_map_prodMap_le ρ hφ hψ
  have hfin_map : mutualInfo (ρ.map (Prod.map φ ψ)) ≠ ⊤ :=
    (lt_of_le_of_lt hdpi (lt_top_iff_ne_top.mpr hfin)).ne
  have hmap := metaFLOObjective_le_mutualInfo_bound Rhat lam hlam (ρ.map (Prod.map φ ψ))
    g u hg huInt hgInt hExpInt hLogInt hfin_map
  have hle : (mutualInfo (ρ.map (Prod.map φ ψ))).toReal ≤ (mutualInfo ρ).toReal :=
    ENNReal.toReal_mono hfin hdpi
  exact hmap.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hlam) _)

/-- At optimal Radon–Nikodym critics $g^*(x, y) = \log r(x, y) + c(x)$ and
$u^*(x, y) = -\log r(x, y)$, `metaFLOObjective` attains exact equality with the theoretical
mutual-information bound $\hat{R} + \lambda \sqrt{I(\rho)}$. -/
theorem metaFLOObjective_eq_mutualInfo_bound_of_rnDeriv (Rhat lam : ℝ)
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    {r : α → β → ℝ} (hr_pos : ∀ x y, 0 < r x y)
    (hr_ae : ∀ᵐ z ∂(ρ.fst.prod ρ.snd), r z.1 z.2 = (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal)
    (c : α → ℝ) (hfin : mutualInfo ρ ≠ ⊤) :
    metaFLOObjective Rhat lam ρ
        (fun x y ↦ Real.log (r x y) + c x) (fun x y ↦ -Real.log (r x y)) =
      Rhat + lam * √((mutualInfo ρ).toReal) := by
  rw [metaFLOObjective_apply,
    floLowerBound_eq_toReal_mutualInfo_of_rnDeriv ρ hr_pos hr_ae c hfin,
    max_eq_right ENNReal.toReal_nonneg]

/-- When critics are optimal in the Radon–Nikodym sense and $\lambda = \sqrt{2\sigma^2 / m}$,
the expected population risk is upper-bounded by the expected `Meta-FLO` objective. -/
theorem expected_trueRisk_le_metaFLOObjective_of_rnDeriv {𝓦 𝒵 : Type*}
    [MeasurableSpace 𝓦] [MeasurableSpace 𝒵] {m : ℕ}
    (ρ : Measure (𝓦 × (Fin m → 𝒵))) [IsProbabilityMeasure ρ]
    (μ : Measure 𝒵) [IsProbabilityMeasure μ] (ℓ : 𝓦 → 𝒵 → ℝ) (σ : ℝ≥0)
    (hm : 0 < m) (hsnd : ρ.snd = Measure.pi fun _ : Fin m ↦ μ)
    (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hSubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ w z - trueRisk μ ℓ w) (σ ^ 2) μ)
    (hEmpInt : Integrable (fun p : 𝓦 × (Fin m → 𝒵) ↦ empiricalRisk m ℓ p.1 p.2) ρ)
    (hTrueInt : Integrable (fun p : 𝓦 × (Fin m → 𝒵) ↦ trueRisk μ ℓ p.1) ρ)
    {r : 𝓦 → (Fin m → 𝒵) → ℝ} (hr_pos : ∀ w S, 0 < r w S)
    (hr_ae : ∀ᵐ z ∂(ρ.fst.prod ρ.snd), r z.1 z.2 = (ρ.rnDeriv (ρ.fst.prod ρ.snd) z).toReal)
    (c : 𝓦 → ℝ) (hfin : mutualInfo ρ ≠ ⊤) :
    ∫ p : 𝓦 × (Fin m → 𝒵), trueRisk μ ℓ p.1 ∂ρ ≤
      metaFLOObjective (∫ p : 𝓦 × (Fin m → 𝒵), empiricalRisk m ℓ p.1 p.2 ∂ρ)
        (√(2 * (σ : ℝ) ^ 2 / (m : ℝ))) ρ
        (fun w S ↦ Real.log (r w S) + c w) (fun w S ↦ -Real.log (r w S)) := by
  have hxr := xuRaginsky_abs_sub_expected_risk_le ρ μ ℓ σ hm hsnd hℓ_meas hSubG
    hEmpInt hTrueInt hfin
  have hle_diff : (∫ p, trueRisk μ ℓ p.1 ∂ρ) - (∫ p, empiricalRisk m ℓ p.1 p.2 ∂ρ) ≤
      √(2 * (σ : ℝ) ^ 2 / (m : ℝ) * (mutualInfo ρ).toReal) := by
    calc (∫ p, trueRisk μ ℓ p.1 ∂ρ) - (∫ p, empiricalRisk m ℓ p.1 p.2 ∂ρ)
        ≤ |(∫ p, empiricalRisk m ℓ p.1 p.2 ∂ρ) - (∫ p, trueRisk μ ℓ p.1 ∂ρ)| := by
          rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ √(2 * (σ : ℝ) ^ 2 / (m : ℝ) * (mutualInfo ρ).toReal) := hxr
  rw [metaFLOObjective_eq_mutualInfo_bound_of_rnDeriv _ _ ρ hr_pos hr_ae c hfin,
    ← Real.sqrt_mul (by positivity)]
  linarith

end MetaFLOObjective

section Witnesses

/-- Binary $0$–$1$ classification loss on `Bool` taking values in $[0, 1]$. -/
def boolZeroOneLoss (w z : Bool) : ℝ :=
  if w = z then 0 else 1

/-- Definitional unfolding of `boolZeroOneLoss`. -/
theorem boolZeroOneLoss_def (w z : Bool) :
    boolZeroOneLoss w z = if w = z then 0 else 1 := (rfl)

/-- Pointwise evaluation of `boolZeroOneLoss`. -/
@[simp, grind =]
theorem boolZeroOneLoss_apply (w z : Bool) :
    boolZeroOneLoss w z = if w = z then 0 else 1 := (rfl)

/-- Diagonal coupling on `Bool × (Fin 1 → Bool)` lifting `diagonalBoolMeasure`. -/
noncomputable def diagonalFinOneBoolMeasure : Measure (Bool × (Fin 1 → Bool)) :=
  diagonalBoolMeasure.map (Prod.map id fun b _ ↦ b)

/-- Definitional unfolding of `diagonalFinOneBoolMeasure`. -/
theorem diagonalFinOneBoolMeasure_def :
    diagonalFinOneBoolMeasure = diagonalBoolMeasure.map (Prod.map id fun b _ ↦ b) := (rfl)

private instance instIsProbabilityMeasureDiagonalFinOneBoolMeasure :
    IsProbabilityMeasure diagonalFinOneBoolMeasure := by
  rw [diagonalFinOneBoolMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private lemma pi_fin_one_eq_map (ν : Measure Bool) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin 1 ↦ ν) = ν.map fun b (_ : Fin 1) ↦ b := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have hpre : (fun (b : Bool) (_ : Fin 1) ↦ b) ⁻¹' (Set.univ.pi s) = s 0 := by
    ext b
    simp [Fin.forall_fin_one]
  rw [hpre, Fin.prod_univ_one]

private lemma snd_diagonalFinOneBoolMeasure :
    diagonalFinOneBoolMeasure.snd = Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure := by
  rw [diagonalFinOneBoolMeasure_def, Measure.snd,
    Measure.map_map measurable_snd (by fun_prop),
    show (Prod.snd ∘ Prod.map (id : Bool → Bool) (fun (b : Bool) (_ : Fin 1) ↦ b)) =
      (fun b (_ : Fin 1) ↦ b) ∘ Prod.snd from rfl,
    ← Measure.map_map (by fun_prop) measurable_snd, ← Measure.snd, snd_diagonalBoolMeasure,
    pi_fin_one_eq_map]

private lemma mutualInfo_diagonalFinOneBoolMeasure :
    mutualInfo diagonalFinOneBoolMeasure = ENNReal.ofReal (Real.log 2) := by
  let e₁ : Bool ≃ᵐ Bool := MeasurableEquiv.refl Bool
  let e₂ : Bool ≃ᵐ (Fin 1 → Bool) := (MeasurableEquiv.funUnique (Fin 1) Bool).symm
  have hmap : diagonalFinOneBoolMeasure = diagonalBoolMeasure.map (Prod.map e₁ e₂) := by
    rw [diagonalFinOneBoolMeasure_def]
    rfl
  have hback :
      diagonalFinOneBoolMeasure.map (Prod.map e₁.symm e₂.symm) = diagonalBoolMeasure := by
    rw [hmap, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : Prod.map (⇑e₁.symm) (⇑e₂.symm) ∘ Prod.map (⇑e₁) (⇑e₂) = id := by
      ext z <;> simp [e₁, e₂]
    rw [hcomp, Measure.map_id]
  rw [← mutualInfo_diagonalBoolMeasure]
  refine le_antisymm ?_ ?_
  · rw [hmap]
    exact mutualInfo_map_prodMap_le diagonalBoolMeasure e₁.measurable e₂.measurable
  · rw [← hback]
    exact mutualInfo_map_prodMap_le diagonalFinOneBoolMeasure
      e₁.symm.measurable e₂.symm.measurable

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂uniformBoolMeasure = 2⁻¹ * f false + 2⁻¹ * f true := by
  rw [integral_fintype (μ := uniformBoolMeasure) .of_finite, Fintype.sum_bool, Measure.real,
    Measure.real, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  norm_num [smul_eq_mul]
  ring

private lemma integral_diagonalFinOneBoolMeasure (f : Bool × (Fin 1 → Bool) → ℝ) :
    ∫ p : Bool × (Fin 1 → Bool), f p ∂diagonalFinOneBoolMeasure =
      2⁻¹ * f (false, fun _ ↦ false) + 2⁻¹ * f (true, fun _ ↦ true) := by
  rw [diagonalFinOneBoolMeasure_def, integral_map (by fun_prop) (by fun_prop),
    diagonalBoolMeasure_def, integral_map (by fun_prop) (by fun_prop),
    integral_uniformBoolMeasure]
  rfl

private lemma trueRisk_boolZeroOneLoss (w : Bool) :
    trueRisk uniformBoolMeasure boolZeroOneLoss w = 2⁻¹ := by
  rw [trueRisk_apply, integral_uniformBoolMeasure]
  cases w <;> simp [boolZeroOneLoss_apply]

/-- Two-state conditional joint law on `Bool × (Fin 1 → Bool)` parameterized by $\theta \in
\mathrm{Bool}$: independent product for $\theta = \mathrm{true}$ and diagonal coupling for
$\theta = \mathrm{false}$. -/
noncomputable def metaBoolKernel (θ : Bool) : Measure (Bool × (Fin 1 → Bool)) :=
  cond θ (uniformBoolMeasure.prod (Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure))
    diagonalFinOneBoolMeasure

/-- Definitional unfolding of `metaBoolKernel`. -/
theorem metaBoolKernel_def (θ : Bool) :
    metaBoolKernel θ =
      cond θ (uniformBoolMeasure.prod (Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure))
        diagonalFinOneBoolMeasure := (rfl)

/-- Pointwise evaluation of `metaBoolKernel`. -/
@[simp, grind =]
theorem metaBoolKernel_apply (θ : Bool) :
    metaBoolKernel θ =
      cond θ (uniformBoolMeasure.prod (Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure))
        diagonalFinOneBoolMeasure := (rfl)

private instance instIsProbabilityMeasureMetaBoolKernel (θ : Bool) :
    IsProbabilityMeasure (metaBoolKernel θ) := by
  cases θ
  · rw [metaBoolKernel_apply, Bool.cond_false]
    infer_instance
  · rw [metaBoolKernel_apply, Bool.cond_true]
    infer_instance

/-- **Non-vacuity witness for Xu–Raginsky generalization**: on `diagonalFinOneBoolMeasure` with
$m = 1$, $0$–$1$ loss bounded in $[0, 1]$, and $\sigma = 1/2$, we have $\sigma > 0$,
$0 < I(\rho_0) = \log 2 < \infty$, generalization gap $|\mathbb{E}[\hat{R} - R]| = 1/2 > 0$, and
$1/2 \le \sqrt{2 \sigma^2 I(\rho_0)}$. -/
theorem xuRaginsky_bool_witness :
    let σ : ℝ≥0 := 1 / 2
    0 < (σ : ℝ) ∧
      0 < (mutualInfo diagonalFinOneBoolMeasure).toReal ∧
      mutualInfo diagonalFinOneBoolMeasure ≠ ⊤ ∧
      |∫ p : Bool × (Fin 1 → Bool),
          (empiricalRisk 1 boolZeroOneLoss p.1 p.2 -
            trueRisk uniformBoolMeasure boolZeroOneLoss p.1)
          ∂diagonalFinOneBoolMeasure| = 1 / 2 ∧
      |∫ p : Bool × (Fin 1 → Bool),
          (empiricalRisk 1 boolZeroOneLoss p.1 p.2 -
            trueRisk uniformBoolMeasure boolZeroOneLoss p.1)
          ∂diagonalFinOneBoolMeasure| ≤
        √(2 * (σ : ℝ) ^ 2 / (1 : ℝ) * (mutualInfo diagonalFinOneBoolMeasure).toReal) := by
  let σ : ℝ≥0 := 1 / 2
  have hmi_eq : (mutualInfo diagonalFinOneBoolMeasure).toReal = Real.log 2 := by
    rw [mutualInfo_diagonalFinOneBoolMeasure, ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  have hmi_ne : mutualInfo diagonalFinOneBoolMeasure ≠ ⊤ := by
    rw [mutualInfo_diagonalFinOneBoolMeasure]
    exact ENNReal.ofReal_ne_top
  have hgap :
      ∫ p : Bool × (Fin 1 → Bool),
          (empiricalRisk 1 boolZeroOneLoss p.1 p.2 -
            trueRisk uniformBoolMeasure boolZeroOneLoss p.1)
          ∂diagonalFinOneBoolMeasure = -(1 / 2 : ℝ) := by
    rw [integral_diagonalFinOneBoolMeasure]
    simp only [empiricalRisk_apply, Nat.cast_one, one_div, inv_one, one_mul,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, boolZeroOneLoss_apply,
      ↓reduceIte, trueRisk_boolZeroOneLoss]
    norm_num
  have hbd_thm := xuRaginsky_generalization_bound_of_mem_Icc
    diagonalFinOneBoolMeasure uniformBoolMeasure boolZeroOneLoss (a := 0) (b := 1)
    one_pos snd_diagonalFinOneBoolMeasure Measurable.of_discrete
    (fun w z ↦ by cases w <;> cases z <;> simp [boolZeroOneLoss_apply]) hmi_ne
  refine ⟨by norm_num [σ], ?_, hmi_ne, ?_, ?_⟩
  · rw [hmi_eq]
    exact Real.log_pos one_lt_two
  · rw [hgap, abs_neg, abs_of_pos (by positivity)]
  · convert hbd_thm using 2
    norm_num [σ]

/-- **Non-vacuity witness for meta-learning generalization**: on $\Theta = \mathrm{Bool}$ with
uniform prior and `metaBoolKernel`, we have $\sigma = 1/2 > 0$, $0 < I_\nu(\kappa) =
(\log 2)/2 < \infty$, expected generalization gap $1/4 > 0$, and the exact conditional bound
`meta_generalization_bound`. -/
theorem meta_bool_witness :
    let σ : ℝ≥0 := 1 / 2
    0 < (σ : ℝ) ∧
      0 < (condMutualInfo uniformBoolMeasure metaBoolKernel).toReal ∧
      condMutualInfo uniformBoolMeasure metaBoolKernel ≠ ⊤ ∧
      |∫ θ : Bool, (∫ p : Bool × (Fin 1 → Bool),
          (empiricalRisk 1 boolZeroOneLoss p.1 p.2 -
            trueRisk uniformBoolMeasure boolZeroOneLoss p.1)
          ∂(metaBoolKernel θ)) ∂uniformBoolMeasure| = 1 / 4 ∧
      |∫ θ : Bool, (∫ p : Bool × (Fin 1 → Bool),
          (empiricalRisk 1 boolZeroOneLoss p.1 p.2 -
            trueRisk uniformBoolMeasure boolZeroOneLoss p.1)
          ∂(metaBoolKernel θ)) ∂uniformBoolMeasure| ≤
        √(2 * (σ : ℝ) ^ 2 / (1 : ℝ) *
          (condMutualInfo uniformBoolMeasure metaBoolKernel).toReal) := by
  let σ : ℝ≥0 := 1 / 2
  have hcmi_eq : condMutualInfo uniformBoolMeasure metaBoolKernel =
      ENNReal.ofReal (Real.log 2 / 2) := by
    rw [condMutualInfo_def, lintegral_fintype, Fintype.sum_bool]
    simp only [metaBoolKernel_apply, Bool.cond_false, Bool.cond_true, mutualInfo_prod, zero_mul,
      zero_add, mutualInfo_diagonalFinOneBoolMeasure, uniformBoolMeasure_singleton]
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (Real.log_nonneg one_le_two), mul_one_div]
  have hcmi_ne : condMutualInfo uniformBoolMeasure metaBoolKernel ≠ ⊤ := by
    rw [hcmi_eq]
    exact ENNReal.ofReal_ne_top
  have hinner_true :
      ∫ p : Bool × (Fin 1 → Bool),
          (empiricalRisk 1 boolZeroOneLoss p.1 p.2 -
            trueRisk uniformBoolMeasure boolZeroOneLoss p.1)
          ∂(metaBoolKernel true) = 0 := by
    simp only [metaBoolKernel_apply, Bool.cond_true]
    rw [integral_prod _ .of_finite]
    have hslice : ∀ w : Bool, ∫ S : Fin 1 → Bool,
        (empiricalRisk 1 boolZeroOneLoss w S -
          trueRisk uniformBoolMeasure boolZeroOneLoss w)
        ∂(Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure) = 0 := fun w ↦ by
      rw [integral_sub .of_finite (integrable_const _),
        integral_empiricalRisk_pi uniformBoolMeasure boolZeroOneLoss w one_pos .of_finite,
        integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
    simp_rw [hslice, integral_zero]
  have hinner_false :
      ∫ p : Bool × (Fin 1 → Bool),
          (empiricalRisk 1 boolZeroOneLoss p.1 p.2 -
            trueRisk uniformBoolMeasure boolZeroOneLoss p.1)
          ∂(metaBoolKernel false) = -(1 / 2 : ℝ) := by
    simp only [metaBoolKernel_apply, Bool.cond_false]
    rw [integral_diagonalFinOneBoolMeasure]
    simp only [empiricalRisk_apply, Nat.cast_one, one_div, inv_one, one_mul,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, boolZeroOneLoss_apply,
      ↓reduceIte, trueRisk_boolZeroOneLoss]
    norm_num
  have hmeta_gap :
      ∫ θ : Bool, (∫ p : Bool × (Fin 1 → Bool),
          (empiricalRisk 1 boolZeroOneLoss p.1 p.2 -
            trueRisk uniformBoolMeasure boolZeroOneLoss p.1)
          ∂(metaBoolKernel θ)) ∂uniformBoolMeasure = -(1 / 4 : ℝ) := by
    rw [integral_uniformBoolMeasure, hinner_false, hinner_true]
    norm_num
  have hκ_snd : ∀ θ, (metaBoolKernel θ).snd = Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure := by
    intro θ
    cases θ
    · simpa only [metaBoolKernel_apply, Bool.cond_false] using snd_diagonalFinOneBoolMeasure
    · simp only [metaBoolKernel_apply, Bool.cond_true, Measure.snd_prod]
  let κKernel : Kernel Bool (Bool × (Fin 1 → Bool)) :=
    { toFun := metaBoolKernel
      measurable' := Measurable.of_discrete }
  have hκ_markov : IsMarkovKernel κKernel :=
    ⟨fun θ ↦ instIsProbabilityMeasureMetaBoolKernel θ⟩
  have hbd_thm := meta_generalization_bound_kernel_of_mem_Icc uniformBoolMeasure κKernel
    uniformBoolMeasure (fun _ w z ↦ boolZeroOneLoss w z) (a := 0) (b := 1) one_pos
    hκ_snd Measurable.of_discrete
    (fun _ w z ↦ by cases w <;> cases z <;> simp [boolZeroOneLoss_apply]) hcmi_ne
  change |∫ θ : Bool, (∫ p : Bool × (Fin 1 → Bool),
      (empiricalRisk 1 boolZeroOneLoss p.1 p.2 -
        trueRisk uniformBoolMeasure boolZeroOneLoss p.1)
      ∂(metaBoolKernel θ)) ∂uniformBoolMeasure| ≤
    √((1 - 0) ^ 2 / (2 * (1 : ℕ)) *
      (condMutualInfo uniformBoolMeasure metaBoolKernel).toReal) at hbd_thm
  refine ⟨by norm_num [σ], ?_, hcmi_ne, ?_, ?_⟩
  · rw [hcmi_eq, ENNReal.toReal_ofReal (by positivity)]
    exact div_pos (Real.log_pos one_lt_two) two_pos
  · rw [hmeta_gap, abs_neg, abs_of_pos (by positivity)]
  · convert hbd_thm using 2
    norm_num [σ]

/-- **Non-vacuity witness for `Meta-FLO`**: on `diagonalBoolMeasure` with the bilinear unit-sphere
critic `bilinearCritic diagonalBoolEncoder diagonalBoolEncoder (Real.log 3)` and positive
$\lambda$, `metaFLOObjective` is strictly below the information-theoretic bound
$\hat{R} + \lambda \sqrt{I(\rho_{\mathrm{diag}})}$. -/
theorem metaFLOObjective_bool_witness (Rhat : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Rhat < metaFLOObjective Rhat lam diagonalBoolMeasure
        (bilinearCritic diagonalBoolEncoder diagonalBoolEncoder (Real.log 3))
        (fun _ _ ↦ Real.log (2 / 3)) ∧
      metaFLOObjective Rhat lam diagonalBoolMeasure
          (bilinearCritic diagonalBoolEncoder diagonalBoolEncoder (Real.log 3))
          (fun _ _ ↦ Real.log (2 / 3)) <
        Rhat + lam * √((mutualInfo diagonalBoolMeasure).toReal) := by
  obtain ⟨⟨hpos, hlt⟩, _⟩ := exists_floLowerBound_pos_and_zero
  rw [metaFLOObjective_apply, max_eq_right hpos.le]
  refine ⟨?_, ?_⟩
  · linarith [mul_pos hlam (Real.sqrt_pos.mpr hpos)]
  · gcongr

end Witnesses

end Papers.arxiv_2107_01131
