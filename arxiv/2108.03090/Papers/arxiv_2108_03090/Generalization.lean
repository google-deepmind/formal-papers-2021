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

public import Papers.arxiv_2108_03090.TerminalLaw
public import Papers.arxiv_2108_03090.Rademacher
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Generalization Bounds and Agnostic PAC Learnability

Formalization of the uniform Rademacher generalization error bound (`Theorem 3.8`)
and agnostic PAC learnability via empirical risk minimization (`Corollary 3.10`)
from Bartolomaeus, Boutaib, Nestler, and Rauhut,
*Path classification by stochastic linear recurrent neural networks* (`arXiv:2108.03090v2`).

## Main declarations

* `Papers.arxiv_2108_03090.rnnParamSet`, `rnnHypothesisSet`.
* `Papers.arxiv_2108_03090.generalization_error_bound_rnn` (`Theorem 3.8`).
* `Papers.arxiv_2108_03090.pacSampleComplexity`, `exists_erm_rnn`,
  `agnostic_pac_learnability_rnn` (`Corollary 3.10`).

## Source correspondence

* `arXiv:2108.03090`
  `Path-classification-by-stochastic-linear-recurrent-neural-networks.tex`
  (`arXiv:2108.03090v2`), Section 3.3 (`Theorem 3.8`, `Corollary 3.10`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix RealInnerProductSpace BigOperators

namespace Papers.arxiv_2108_03090

/-! ### 1. Spectral Norm and Minimum Eigenvalue Helpers -/

section SpectralHelpers

private lemma norm_toLp_mulVec_le {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) :
    ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤ Matrix.spectralNorm M * ‖v‖ :=
  Matrix.norm_toEuclideanLin_le_spectralNorm M v

private lemma spectralNorm_one_le (n : ℕ) :
    Matrix.spectralNorm (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 := by
  rw [Matrix.spectralNorm_eq_l2OpNorm]
  open scoped Matrix.Norms.L2Operator in
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin]
  change ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖
  rw [h1, one_mul]

private lemma spectralNorm_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix.spectralNorm (A ^ k) ≤ Matrix.spectralNorm A ^ k := by
  induction k with
  | zero => simpa using spectralNorm_one_le n
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.spectralNorm_mul_le (A ^ k) A).trans
      (mul_le_mul_of_nonneg_right ih (Matrix.spectralNorm_nonneg A))

private lemma continuous_spectralNorm (n r : ℕ) :
    Continuous (Matrix.spectralNorm : Matrix (Fin n) (Fin r) ℝ → ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  rw [show (Matrix.spectralNorm : Matrix (Fin n) (Fin r) ℝ → ℝ) = norm from
    funext Matrix.spectralNorm_eq_l2OpNorm]
  exact continuous_norm

private lemma minEigenvalue_mul_norm_sq_le {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (y : EuclideanSpace ℝ (Fin n)) :
    hA.minEigenvalue * ‖y‖ ^ 2 ≤ y.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  have h1 : ‖y‖ ^ 2 = y.ofLp ⬝ᵥ y.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [h1]
  exact hA.minEigenvalue_mul_dotProduct_le y.ofLp

end SpectralHelpers

/-! ### 2. Hypothesis Classes & Uniform Rademacher Generalization (`Theorem 3.8`) -/

section UniformGeneralization

/-- Bounded parameter set `P_{Θ, Λ} = {(u, ω, b) : ‖ω‖₂ = 1, |b| ≤ Θ, ‖u‖ ≤ Λ}`. -/
def rnnParamSet (n r : ℕ) (Θ Λ : ℝ) :
    Set (Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :=
  {p | ‖p.2.1‖ = 1 ∧ |p.2.2| ≤ Θ ∧ Matrix.spectralNorm p.1 ≤ Λ}

/-- Definitional unfolding lemma for `rnnParamSet`. -/
theorem rnnParamSet_def (n r : ℕ) (Θ Λ : ℝ) :
    rnnParamSet n r Θ Λ = {p | ‖p.2.1‖ = 1 ∧ |p.2.2| ≤ Θ ∧ Matrix.spectralNorm p.1 ≤ Λ} := rfl

@[simp] theorem mem_rnnParamSet {n r : ℕ} {Θ Λ : ℝ}
    {p : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    p ∈ rnnParamSet n r Θ Λ ↔ ‖p.2.1‖ = 1 ∧ |p.2.2| ≤ Θ ∧ Matrix.spectralNorm p.1 ≤ Λ := Iff.rfl

/-- Global stochastic RNN hypothesis class `ℋ_{Θ, Λ} = {H_{u, ω, b} : (u, ω, b) ∈ P_{Θ, Λ}}`. -/
def rnnHypothesisSet {n r d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (hB : IsFilteredIndepPreBrownian ℱ B P) (T : ℝ) (hT : 0 ≤ T) (Θ Λ : ℝ) :
    Set (C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) → Ω → ℝ) :=
  (fun p ↦ globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2) '' rnnParamSet n r Θ Λ

private lemma continuous_standardGaussianCDF : Continuous standardGaussianCDF :=
  continuous_iff_continuousAt.mpr fun z ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).continuousAt

/-- Interval integrability of the matrix-exponential integrand defining `rnnMean`. -/
theorem integrable_exp_mul_pathExtend {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (u : Matrix (Fin n) (Fin r) ℝ) {T : ℝ}
    (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (i : Fin n) :
    IntervalIntegrable
      (fun s ↦ (NormedSpace.exp ((T - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i)
      volume 0 T := by
  by_cases hT : 0 ≤ T
  · let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s ↦ NormedSpace.exp ((T - s) • (W - 1))
    have hA : Continuous A := by
      open scoped Matrix.Norms.L2Operator in
      exact (differentiable_exp_smul_const ℝ (W - 1)).continuous.comp
        (continuous_const.sub continuous_id)
    let g : ℝ → ℝ := fun s ↦ (A s *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i
    have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
      rw [show g = fun s ↦ ∑ j : Fin n, A s i j *
          ∑ l : Fin r, u j l * (pathExtend x s).ofLp l by
        ext s; simp [g, Matrix.mulVec, dotProduct]]
      refine continuousOn_finsetSum Finset.univ fun j _ ↦
        (continuous_apply j |>.comp (continuous_apply i |>.comp hA)).continuousOn.mul
          (continuousOn_finsetSum Finset.univ fun l _ ↦ continuousOn_const.mul ?_)
      exact ((continuous_apply l).comp
        (PiLp.continuous_ofLp 2 fun _ : Fin r ↦ ℝ)).comp_continuousOn (continuousOn_pathExtend x)
    exact hg_cont.intervalIntegrable_of_Icc hT
  · have hzero : (fun s ↦
        (NormedSpace.exp ((T - s) • (W - 1)) *ᵥ (u *ᵥ (pathExtend x s).ofLp)) i) =
        fun _ ↦ (0 : ℝ) := by
      ext s
      have hs : s ∉ Set.Icc (0 : ℝ) T := fun h ↦ hT (h.1.trans h.2)
      simp [pathExtend_of_notMem x hs]
    rw [hzero]
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ))
      (Set.uIcc 0 T)).intervalIntegrable

private lemma norm_toLp_integral_le {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (g : Fin n → ℝ → ℝ) (hg : ∀ i : Fin n, IntervalIntegrable (g i) volume 0 T)
    {B : ℝ → ℝ} (hB_int : IntervalIntegrable B volume 0 T)
    (hpt : ∀ s ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (fun i ↦ g i s)‖ ≤ B s) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦ ∫ s in (0 : ℝ)..T, g i s)‖ ≤ ∫ s in (0 : ℝ)..T, B s := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ ∫ s in (0 : ℝ)..T, g i s)
  change ‖v‖ ≤ _
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact intervalIntegral.integral_nonneg hT fun s hs ↦ (norm_nonneg _).trans (hpt s hs)
  · let w : EuclideanSpace ℝ (Fin n) := (‖v‖)⁻¹ • v
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hv_eq : ‖v‖ = ⟪w, v⟫ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_eq_div,
        sq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hv)]
    have hint_w : IntervalIntegrable (fun s ↦ ∑ i : Fin n, w.ofLp i * g i s) volume 0 T := by
      convert IntervalIntegrable.sum Finset.univ fun i _ ↦ (hg i).const_mul (w.ofLp i) using 1
      ext s; simp [Finset.sum_apply]
    have hv_int : ⟪w, v⟫ = ∫ s in (0 : ℝ)..T, ∑ i : Fin n, w.ofLp i * g i s := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, v]
      rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hg i).const_mul (w.ofLp i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, ← intervalIntegral.integral_const_mul]
    rw [hv_eq, hv_int]
    refine intervalIntegral.integral_mono_on hT hint_w hB_int fun s hs ↦ ?_
    have hinner : (∑ i : Fin n, w.ofLp i * g i s) = ⟪WithLp.toLp 2 (fun i ↦ g i s), w⟫ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner]
    exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (by simpa [hw_norm] using hpt s hs)

private lemma norm_rnnMean_sub_le {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C_W : ℝ, 0 ≤ C_W ∧ ∀ (u₁ u₂ : Matrix (Fin n) (Fin r) ℝ)
      (x₁ x₂ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))),
      ‖rnnMean W u₁ T x₁ - rnnMean W u₂ T x₂‖ ≤
        C_W * (Matrix.spectralNorm u₁ * ‖x₁ - x₂‖ + Matrix.spectralNorm (u₁ - u₂) * ‖x₂‖) := by
  let W₀ : Matrix (Fin n) (Fin n) ℝ := W - 1
  let f : ℝ → ℝ := fun s ↦ Matrix.spectralNorm (NormedSpace.exp ((T - s) • W₀))
  have hf_cont : Continuous f :=
    (continuous_spectralNorm n n).comp (by
      open scoped Matrix.Norms.L2Operator in
      exact (differentiable_exp_smul_const ℝ W₀).continuous.comp
        (continuous_const.sub continuous_id))
  obtain ⟨M_W, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
  have hMW_nn : 0 ≤ M_W := by
    have h0 : ‖f 0‖ ≤ M_W := hMW 0 (left_mem_Icc.mpr hT)
    exact (Matrix.spectralNorm_nonneg _).trans ((le_abs_self _).trans h0)
  refine ⟨M_W * T, mul_nonneg hMW_nn hT, fun u₁ u₂ x₁ x₂ ↦ ?_⟩
  let g : Fin n → ℝ → ℝ := fun i s ↦
    (NormedSpace.exp ((T - s) • W₀) *ᵥ (u₁ *ᵥ (pathExtend x₁ s).ofLp)) i -
    (NormedSpace.exp ((T - s) • W₀) *ᵥ (u₂ *ᵥ (pathExtend x₂ s).ofLp)) i
  have hdiff_eq : rnnMean W u₁ T x₁ - rnnMean W u₂ T x₂ =
      WithLp.toLp 2 (fun i : Fin n ↦ ∫ s in (0 : ℝ)..T, g i s) := by
    ext i
    simp only [rnnMean_apply, PiLp.sub_apply, g]
    exact (intervalIntegral.integral_sub (integrable_exp_mul_pathExtend W u₁ x₁ i)
      (integrable_exp_mul_pathExtend W u₂ x₂ i)).symm
  have hg_int (i : Fin n) : IntervalIntegrable (g i) volume 0 T :=
    (integrable_exp_mul_pathExtend W u₁ x₁ i).sub (integrable_exp_mul_pathExtend W u₂ x₂ i)
  let B : ℝ := M_W * (Matrix.spectralNorm u₁ * ‖x₁ - x₂‖ + Matrix.spectralNorm (u₁ - u₂) * ‖x₂‖)
  have hB_nn : 0 ≤ B :=
    mul_nonneg hMW_nn (add_nonneg (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _))
      (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _)))
  have hpt : ∀ s ∈ Set.Icc 0 T, ‖WithLp.toLp 2 (fun i ↦ g i s)‖ ≤ B := fun s hs ↦ by
    have hsplit : WithLp.toLp 2 (fun i ↦ g i s) =
        WithLp.toLp 2 (NormedSpace.exp ((T - s) • W₀) *ᵥ
          (WithLp.toLp 2 (u₁ *ᵥ (pathExtend x₁ s - pathExtend x₂ s).ofLp)).ofLp) +
        WithLp.toLp 2 (NormedSpace.exp ((T - s) • W₀) *ᵥ
          (WithLp.toLp 2 ((u₁ - u₂) *ᵥ (pathExtend x₂ s).ofLp)).ofLp) := by
      ext i; simp [g, Matrix.mulVec_sub, Matrix.sub_mulVec]
    rw [hsplit]
    have h1 := (norm_toLp_mulVec_le (NormedSpace.exp ((T - s) • W₀))
      (WithLp.toLp 2 (u₁ *ᵥ (pathExtend x₁ s - pathExtend x₂ s).ofLp))).trans
      (mul_le_mul_of_nonneg_left ((norm_toLp_mulVec_le u₁ (pathExtend x₁ s - pathExtend x₂ s)).trans
        (mul_le_mul_of_nonneg_left (by
          simpa [pathExtend_of_mem _ hs] using ContinuousMap.norm_coe_le_norm (x₁ - x₂) ⟨s, hs⟩)
          (Matrix.spectralNorm_nonneg u₁))) (Matrix.spectralNorm_nonneg _))
    have h2 := (norm_toLp_mulVec_le (NormedSpace.exp ((T - s) • W₀))
      (WithLp.toLp 2 ((u₁ - u₂) *ᵥ (pathExtend x₂ s).ofLp))).trans
      (mul_le_mul_of_nonneg_left ((norm_toLp_mulVec_le (u₁ - u₂) (pathExtend x₂ s)).trans
        (mul_le_mul_of_nonneg_left (norm_pathExtend_le x₂ s) (Matrix.spectralNorm_nonneg _)))
        (Matrix.spectralNorm_nonneg _))
    have hf_le : f s ≤ M_W := (le_abs_self _).trans (hMW s hs)
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ f s * (Matrix.spectralNorm u₁ * ‖x₁ - x₂‖) +
            f s * (Matrix.spectralNorm (u₁ - u₂) * ‖x₂‖) :=
          add_le_add h1 h2
      _ = f s * (Matrix.spectralNorm u₁ * ‖x₁ - x₂‖ +
            Matrix.spectralNorm (u₁ - u₂) * ‖x₂‖) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_right hf_le (add_nonneg
          (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _))
          (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _)))
  have hB_int : IntervalIntegrable (fun _ : ℝ ↦ B) volume 0 T :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ B) (Set.uIcc 0 T)).intervalIntegrable
  rw [hdiff_eq]
  refine (norm_toLp_integral_le hT g hg_int hB_int hpt).trans_eq ?_
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, B]
  ring

private lemma continuous_rnnMean_eval {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    Continuous (fun p : Matrix (Fin n) (Fin r) ℝ ×
        C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) ↦ rnnMean W p.1 T p.2) := by
  obtain ⟨C_W, hCW_nn, hunif⟩ := norm_rnnMean_sub_le (r := r) W hT
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, x₀⟩
  change Tendsto (fun p : Matrix (Fin n) (Fin r) ℝ ×
      C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) ↦ rnnMean W p.1 T p.2)
    (𝓝 (u₀, x₀)) (𝓝 (rnnMean W u₀ T x₀))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu_bound : ∀ᶠ u in 𝓝 u₀, Matrix.spectralNorm u < Matrix.spectralNorm u₀ + 1 :=
    ((continuous_spectralNorm n r).tendsto u₀).eventually_lt tendsto_const_nhds (lt_add_one _)
  let d₁ : ℝ := C_W * ‖x₀‖ + 1
  have hd₁ : 0 < d₁ := add_pos_of_nonneg_of_pos (mul_nonneg hCW_nn (norm_nonneg _)) zero_lt_one
  have hu_diff : ∀ᶠ u in 𝓝 u₀, Matrix.spectralNorm (u - u₀) < (ε / 2) / d₁ := by
    have h0 : Matrix.spectralNorm (u₀ - u₀) = 0 := by
      rw [sub_self, Matrix.spectralNorm_zero]
    refine (((continuous_spectralNorm n r).comp
      (continuous_id.sub continuous_const)).tendsto u₀).eventually_lt tendsto_const_nhds ?_
    dsimp; rw [h0]; exact div_pos (half_pos hε) hd₁
  let d₂ : ℝ := C_W * (Matrix.spectralNorm u₀ + 1) + 1
  have hd₂ : 0 < d₂ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hCW_nn
      (add_pos_of_nonneg_of_pos (Matrix.spectralNorm_nonneg _) zero_lt_one).le) zero_lt_one
  have hx_diff : ∀ᶠ x in 𝓝 x₀, ‖x - x₀‖ < (ε / 2) / d₂ := by
    refine ((continuous_norm.comp
      (continuous_id.sub continuous_const)).tendsto x₀).eventually_lt tendsto_const_nhds ?_
    dsimp; rw [sub_self, norm_zero]; exact div_pos (half_pos hε) hd₂
  rw [nhds_prod_eq]
  filter_upwards [(hu_bound.and hu_diff).prod_mk hx_diff] with ⟨u, x⟩ ⟨⟨hu_b, hu_d⟩, hx_d⟩
  rw [dist_eq_norm]
  have h1 : C_W * (Matrix.spectralNorm u * ‖x - x₀‖) < ε / 2 := by
    have hle : C_W * (Matrix.spectralNorm u * ‖x - x₀‖) ≤ d₂ * ‖x - x₀‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hu_b.le hCW_nn).trans
        (le_add_of_le_of_nonneg le_rfl zero_le_one)) (norm_nonneg _)
    exact hle.trans_lt ((mul_lt_mul_of_pos_left hx_d hd₂).trans_eq (mul_div_cancel₀ _ hd₂.ne'))
  have h2 : C_W * (Matrix.spectralNorm (u - u₀) * ‖x₀‖) < ε / 2 := by
    have hle : C_W * (Matrix.spectralNorm (u - u₀) * ‖x₀‖) ≤ d₁ * Matrix.spectralNorm (u - u₀) := by
      rw [mul_comm (Matrix.spectralNorm (u - u₀)) ‖x₀‖, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg le_rfl zero_le_one)
        (Matrix.spectralNorm_nonneg _)
    exact hle.trans_lt ((mul_lt_mul_of_pos_left hu_d hd₁).trans_eq (mul_div_cancel₀ _ hd₁.ne'))
  refine (hunif u u₀ x x₀).trans_lt ?_
  rw [mul_add]; linarith

private lemma continuous_rnnMean_param {n r : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) :
    Continuous (fun u : Matrix (Fin n) (Fin r) ℝ ↦ rnnMean W u T x) :=
  (continuous_rnnMean_eval W hT).comp (continuous_id.prodMk continuous_const)

private lemma continuous_quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun ω : EuclideanSpace ℝ (Fin n) ↦ ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) := by
  have hrew : (fun ω : EuclideanSpace ℝ (Fin n) ↦ ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) =
      fun ω ↦ ∑ i : Fin n, ω.ofLp i * ∑ j : Fin n, A i j * ω.ofLp j := by
    ext ω; simp [dotProduct, Matrix.mulVec]
  rw [hrew]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hcoord : ∀ k : Fin n, Continuous (fun ω : EuclideanSpace ℝ (Fin n) ↦ ω.ofLp k) :=
    fun k ↦ (continuous_apply k).comp (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ)
  exact (hcoord i).mul (continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (hcoord j))

private lemma continuous_rnnLossFormula_on_space {n r : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (u : Matrix (Fin n) (Fin r) ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Continuous (fun z : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel ↦
      standardGaussianCDF (-z.2.1 * ((⟪rnnMean W u T z.1, ω⟫ + b) /
        Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)))) := by
  refine continuous_standardGaussianCDF.comp ?_
  have hv_cont : Continuous (fun z : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel ↦
      (-z.2.1 : ℝ)) :=
    continuous_neg.comp (continuous_subtype_val.comp continuous_snd)
  have hmean_x : Continuous (fun x : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) ↦
      rnnMean W u T x) :=
    (continuous_rnnMean_eval W hT).comp (continuous_const.prodMk continuous_id)
  have hnum_cont : Continuous
      (fun z : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel ↦
        (⟪rnnMean W u T z.1, ω⟫ + b) / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)) :=
    (((hmean_x.comp continuous_fst).inner continuous_const).add continuous_const).div_const _
  exact hv_cont.mul hnum_cont

private def matrixToOpEquiv (n r : ℕ) :
    Matrix (Fin n) (Fin r) ℝ ≃L[ℝ]
      (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  let OpSpace := EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n)
  let toOp : Matrix (Fin n) (Fin r) ℝ →L[ℝ] OpSpace :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M.toEuclideanLin.toContinuousLinearMap
        map_add' := fun A B ↦ by ext v i; simp [Matrix.toEuclideanLin, Matrix.toLpLin]
        map_smul' := fun c A ↦ by ext v i; simp [Matrix.toEuclideanLin, Matrix.toLpLin] }
  let fromOp : OpSpace →L[ℝ] Matrix (Fin n) (Fin r) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun T ↦ Matrix.of fun i j ↦ (T (EuclideanSpace.single j 1)).ofLp i
        map_add' := fun T₁ T₂ ↦ by ext i j; simp
        map_smul' := fun c T ↦ by ext i j; simp }
  have hleft : Function.LeftInverse fromOp toOp := fun M ↦ by
    ext i j
    change (M *ᵥ Pi.single j (1 : ℝ)) i = M i j
    rw [Matrix.mulVec_single_one]
    rfl
  have hright : Function.RightInverse fromOp toOp := fun T ↦ by
    ext v i
    have hv : v = ∑ c : Fin r, v.ofLp c • EuclideanSpace.single c (1 : ℝ) := by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]
    have hTv : T v = ∑ c : Fin r, v.ofLp c • T (EuclideanSpace.single c (1 : ℝ)) := by
      conv_lhs => rw [hv]
      simp [map_sum, map_smul]
    rw [hTv]
    simp [fromOp, toOp, Matrix.mulVec, dotProduct, mul_comm]
  { toLinearEquiv :=
      { toFun := toOp, invFun := fromOp, left_inv := hleft, right_inv := hright
        map_add' := toOp.map_add, map_smul' := toOp.map_smul }
    continuous_toFun := toOp.continuous
    continuous_invFun := fromOp.continuous }

private lemma norm_sum_rademacher_rnnMean_le {n r m : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) {T : ℝ} (hT : 0 ≤ T)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)))
    (u : Matrix (Fin n) (Fin r) ℝ) (ε : Fin m → ℤˣ) :
    ‖∑ i : Fin m, ((ε i : ℤ) : ℝ) • rnnMean W u T (x i)‖ ≤
      Matrix.spectralNorm u *
        Real.sqrt (∫ s in (0 : ℝ)..T,
          Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2) *
        Real.sqrt (∫ s in (0 : ℝ)..T,
          ‖∑ i : Fin m, ((ε i : ℤ) : ℝ) • pathExtend (x i) s‖ ^ 2) := by
  let W₀ : Matrix (Fin n) (Fin n) ℝ := W - 1
  let f : ℝ → ℝ := fun s ↦ Matrix.spectralNorm (NormedSpace.exp ((T - s) • W₀))
  have hf_cont : Continuous f :=
    (continuous_spectralNorm n n).comp (by
      open scoped Matrix.Norms.L2Operator in
      exact (differentiable_exp_smul_const ℝ W₀).continuous.comp
        (continuous_const.sub continuous_id))
  let x_rad : ℝ → EuclideanSpace ℝ (Fin r) := fun s ↦
    ∑ i : Fin m, ((ε i : ℤ) : ℝ) • pathExtend (x i) s
  have hrad_cont : ContinuousOn x_rad (Set.Icc 0 T) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ ((ε i : ℤ) : ℝ)) (Set.Icc 0 T)).smul
        (continuousOn_pathExtend (x i))
  have hx_rad_eq (s : ℝ) :
      NormedSpace.exp ((T - s) • W₀) *ᵥ (u *ᵥ (x_rad s).ofLp) =
      ∑ i : Fin m, ((ε i : ℤ) : ℝ) •
        (NormedSpace.exp ((T - s) • W₀) *ᵥ (u *ᵥ (pathExtend (x i) s).ofLp)) := by
    have hx_lp : (x_rad s).ofLp =
        ∑ i : Fin m, ((ε i : ℤ) : ℝ) • (pathExtend (x i) s).ofLp := by
      ext l; simp [x_rad]
    rw [hx_lp]
    simp_rw [Matrix.mulVec_sum, Matrix.mulVec_smul]
  let g : Fin n → ℝ → ℝ := fun j s ↦
    (NormedSpace.exp ((T - s) • W₀) *ᵥ (u *ᵥ (x_rad s).ofLp)) j
  have hg_int (j : Fin n) : IntervalIntegrable (g j) volume 0 T := by
    have hlin : g j = fun s ↦ ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
        (NormedSpace.exp ((T - s) • W₀) *ᵥ (u *ᵥ (pathExtend (x i) s).ofLp)) j := by
      ext s; simp only [g, hx_rad_eq s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlin]
    convert IntervalIntegrable.sum Finset.univ fun i _ ↦
      (integrable_exp_mul_pathExtend W u (x i) j).const_mul ((ε i : ℤ) : ℝ) using 1
    ext s; simp [W₀, Finset.sum_apply]
  have hsum_eq : (∑ i : Fin m, ((ε i : ℤ) : ℝ) • rnnMean W u T (x i)) =
      WithLp.toLp 2 (fun j : Fin n ↦ ∫ s in (0 : ℝ)..T, g j s) := by
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply]
    have hlin : g j = fun s ↦ ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
        (NormedSpace.exp ((T - s) • W₀) *ᵥ (u *ᵥ (pathExtend (x i) s).ofLp)) j := by
      ext s; simp only [g, hx_rad_eq s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlin, intervalIntegral.integral_finsetSum fun i _ ↦
      (integrable_exp_mul_pathExtend W u (x i) j).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ (intervalIntegral.integral_const_mul _ _).symm
  have hint_fg :
      IntervalIntegrable (fun s ↦ Matrix.spectralNorm u * (f s * ‖x_rad s‖)) volume 0 T :=
    ((hf_cont.continuousOn.mul hrad_cont.norm).const_mul
      (Matrix.spectralNorm u)).intervalIntegrable_of_Icc hT
  have hpt_s : ∀ s ∈ Set.Icc 0 T,
      ‖WithLp.toLp 2 (fun j ↦ g j s)‖ ≤ Matrix.spectralNorm u * (f s * ‖x_rad s‖) := fun s _ ↦ by
    have h1 := (norm_toLp_mulVec_le (NormedSpace.exp ((T - s) • W₀))
      (WithLp.toLp 2 (u *ᵥ (x_rad s).ofLp))).trans
      (mul_le_mul_of_nonneg_left (norm_toLp_mulVec_le u (x_rad s)) (Matrix.spectralNorm_nonneg _))
    exact h1.trans_eq (by simp only [f]; ring)
  have hcs := abs_intervalIntegral_mul_le_sqrt_mul_sqrt hT hf_cont.continuousOn hrad_cont.norm
  calc ‖∑ i : Fin m, ((ε i : ℤ) : ℝ) • rnnMean W u T (x i)‖
      = ‖WithLp.toLp 2 (fun j : Fin n ↦ ∫ s in (0 : ℝ)..T, g j s)‖ := by rw [hsum_eq]
    _ ≤ ∫ s in (0 : ℝ)..T, Matrix.spectralNorm u * (f s * ‖x_rad s‖) :=
        norm_toLp_integral_le hT g hg_int hint_fg hpt_s
    _ = Matrix.spectralNorm u * ∫ s in (0 : ℝ)..T, f s * ‖x_rad s‖ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ Matrix.spectralNorm u * |∫ s in (0 : ℝ)..T, f s * ‖x_rad s‖| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Matrix.spectralNorm_nonneg u)
    _ ≤ Matrix.spectralNorm u * (Real.sqrt (∫ s in (0 : ℝ)..T, f s ^ 2) *
          Real.sqrt (∫ s in (0 : ℝ)..T, ‖x_rad s‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (Matrix.spectralNorm_nonneg u)
    _ = Matrix.spectralNorm u * Real.sqrt (∫ s in (0 : ℝ)..T, f s ^ 2) *
          Real.sqrt (∫ s in (0 : ℝ)..T, ‖x_rad s‖ ^ 2) := by ring

private lemma sup_rademacher_rnn_le {n r m : ℕ} [NeZero n]
    (W : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    {T Θ Λ : ℝ} (hT : 0 ≤ T) (hΘ : 0 ≤ Θ) (hΛ : 0 ≤ Λ)
    (Z : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel)
    (δ : Fin m → ℤˣ) :
    let lamMin := hA.isHermitian.minEigenvalue
    sSup ((fun p : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
      ∑ i : Fin m, ((δ i : ℤ) : ℝ) *
        ((⟪rnnMean W p.1 T (Z i).1, p.2.1⟫ + p.2.2) /
          Real.sqrt (p.2.1.ofLp ⬝ᵥ A *ᵥ p.2.1.ofLp))) '' rnnParamSet n r Θ Λ) ≤
    (Real.sqrt lamMin)⁻¹ *
      (Θ * |∑ i : Fin m, ((δ i : ℤ) : ℝ)| +
        Λ * Real.sqrt (∫ s in (0 : ℝ)..T,
          Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2) *
        Real.sqrt (∫ s in (0 : ℝ)..T,
          ‖∑ i : Fin m, ((δ i : ℤ) : ℝ) • pathExtend (Z i).1 s‖ ^ 2)) := by
  intro lamMin
  have hlam_pos : 0 < lamMin := hA.minEigenvalue_pos
  let S_u : Set ℝ := (fun u : Matrix (Fin n) (Fin r) ℝ ↦
      ‖∑ i : Fin m, ((δ i : ℤ) : ℝ) • rnnMean W u T (Z i).1‖) ''
      {u | Matrix.spectralNorm u ≤ Λ}
  have hbdd_u : BddAbove S_u := by
    obtain ⟨C_W, hCW_nn, hunif⟩ := norm_rnnMean_sub_le (r := r) W hT
    refine ⟨∑ i : Fin m, C_W * (Λ * ‖(Z i).1‖), ?_⟩
    rintro _ ⟨u, huΛ, rfl⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, show ‖((δ i : ℤ) : ℝ)‖ = 1 by
      rcases Int.units_eq_one_or (δ i) with h | h <;> simp [h], one_mul]
    have h0 : rnnMean W (0 : Matrix (Fin n) (Fin r) ℝ) T
        (0 : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) = 0 := by
      ext j; simp [rnnMean_apply]
    have hs := hunif u 0 (Z i).1 0
    simp only [h0, sub_zero, norm_zero, mul_zero, add_zero] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right huΛ (norm_nonneg _)) hCW_nn)
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hne_p : (rnnParamSet n r Θ Λ).Nonempty :=
    ⟨⟨0, e0, 0⟩, ⟨he0, by simpa using hΘ, by simp [Matrix.spectralNorm_zero, hΛ]⟩⟩
  have hstep1 : sSup ((fun p : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
      ∑ i : Fin m, ((δ i : ℤ) : ℝ) *
        ((⟪rnnMean W p.1 T (Z i).1, p.2.1⟫ + p.2.2) /
          Real.sqrt (p.2.1.ofLp ⬝ᵥ A *ᵥ p.2.1.ofLp))) '' rnnParamSet n r Θ Λ) ≤
      (Real.sqrt lamMin)⁻¹ * (Θ * |∑ i : Fin m, ((δ i : ℤ) : ℝ)| + sSup S_u) := by
    refine csSup_le (hne_p.image _) ?_
    rintro _ ⟨⟨u, ω, b⟩, ⟨hω1, hbΘ, huΛ⟩, rfl⟩
    have hquad_ge : lamMin ≤ ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp := by
      simpa [lamMin, hω1] using minEigenvalue_mul_norm_sq_le hA.isHermitian ω
    have hsqrt_pos : 0 < Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) :=
      Real.sqrt_pos.mpr (hlam_pos.trans_le hquad_ge)
    have hsqrt_le : (Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ ≤ (Real.sqrt lamMin)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hlam_pos) (Real.sqrt_le_sqrt hquad_ge)
    have hsum_rew :
        (∑ i : Fin m, ((δ i : ℤ) : ℝ) *
          ((⟪rnnMean W u T (Z i).1, ω⟫ + b) / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))) =
        (Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ *
          (b * (∑ i : Fin m, ((δ i : ℤ) : ℝ)) +
            ⟪∑ i : Fin m, ((δ i : ℤ) : ℝ) • rnnMean W u T (Z i).1, ω⟫) := by
      have hinner_sum : ⟪∑ i : Fin m, ((δ i : ℤ) : ℝ) • rnnMean W u T (Z i).1, ω⟫ =
          ∑ i : Fin m, ((δ i : ℤ) : ℝ) * ⟪rnnMean W u T (Z i).1, ω⟫ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
      rw [hinner_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hnum_le :
        b * (∑ i : Fin m, ((δ i : ℤ) : ℝ)) +
          ⟪∑ i : Fin m, ((δ i : ℤ) : ℝ) • rnnMean W u T (Z i).1, ω⟫ ≤
        Θ * |∑ i : Fin m, ((δ i : ℤ) : ℝ)| + sSup S_u := by
      have hb_le : b * (∑ i : Fin m, ((δ i : ℤ) : ℝ)) ≤
          Θ * |∑ i : Fin m, ((δ i : ℤ) : ℝ)| :=
        calc b * (∑ i : Fin m, ((δ i : ℤ) : ℝ))
            ≤ |b * (∑ i : Fin m, ((δ i : ℤ) : ℝ))| := le_abs_self _
          _ = |b| * |∑ i : Fin m, ((δ i : ℤ) : ℝ)| := abs_mul _ _
          _ ≤ Θ * |∑ i : Fin m, ((δ i : ℤ) : ℝ)| :=
              mul_le_mul_of_nonneg_right hbΘ (abs_nonneg _)
      have hu_le : ⟪∑ i : Fin m, ((δ i : ℤ) : ℝ) • rnnMean W u T (Z i).1, ω⟫ ≤
          ‖∑ i : Fin m, ((δ i : ℤ) : ℝ) • rnnMean W u T (Z i).1‖ := by
        simpa [hω1] using (le_abs_self _).trans
          (abs_real_inner_le_norm (∑ i : Fin m, ((δ i : ℤ) : ℝ) • rnnMean W u T (Z i).1) ω)
      exact add_le_add hb_le (hu_le.trans (le_csSup hbdd_u ⟨u, huΛ, rfl⟩))
    change (∑ i : Fin m, ((δ i : ℤ) : ℝ) *
      ((⟪rnnMean W u T (Z i).1, ω⟫ + b) / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))) ≤ _
    rw [hsum_rew]
    have hnum_nn : 0 ≤ Θ * |∑ i : Fin m, ((δ i : ℤ) : ℝ)| + sSup S_u :=
      add_nonneg (mul_nonneg hΘ (abs_nonneg _))
        (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hsqrt_pos.le)).trans
      (mul_le_mul_of_nonneg_right hsqrt_le hnum_nn)
  have hsup_u_le : sSup S_u ≤
      Λ * Real.sqrt (∫ s in (0 : ℝ)..T,
        Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2) *
      Real.sqrt (∫ s in (0 : ℝ)..T,
        ‖∑ i : Fin m, ((δ i : ℤ) : ℝ) • pathExtend (Z i).1 s‖ ^ 2) := by
    have hne_u : ({u : Matrix (Fin n) (Fin r) ℝ | Matrix.spectralNorm u ≤ Λ}).Nonempty :=
      ⟨0, by simp [Matrix.spectralNorm_zero, hΛ]⟩
    refine csSup_le (hne_u.image _) ?_
    rintro _ ⟨u, huΛ, rfl⟩
    exact (norm_sum_rademacher_rnnMean_le W hT (fun i ↦ (Z i).1) u δ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right huΛ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  exact hstep1.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hsup_u_le) (inv_nonneg.mpr (Real.sqrt_nonneg _)))

private lemma empiricalRademacherComplexity_rnn_le {n r d m : ℕ} [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (hA : (rnnCov W Sigma T).PosDef)
    {Θ Λ R : ℝ} (hΘ : 0 ≤ Θ) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hm : 0 < m)
    (Z : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel)
    (hZ : ∀ i : Fin m, (Z i).1 ∈ pathL2Ball r T R) :
    empiricalRademacherComplexity
      ((fun p : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        fun z : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel ↦
          stochasticLoss P (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2 z.1) z.2) ''
        rnnParamSet n r Θ Λ) Z ≤
      (Real.sqrt (2 * Real.pi * m * hA.isHermitian.minEigenvalue))⁻¹ *
        (Θ + Λ * R * Real.sqrt (∫ s in (0 : ℝ)..T,
          Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2)) := by
  have := hB.isProbabilityMeasure
  let A : Matrix (Fin n) (Fin n) ℝ := rnnCov W Sigma T
  let lamMin : ℝ := hA.isHermitian.minEigenvalue
  have hlam_pos : 0 < lamMin := hA.minEigenvalue_pos
  let ℱ_lin : Set ((C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel) → ℝ) :=
    (fun p : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
      fun z : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel ↦
        -z.2.1 * ((⟪rnnMean W p.1 T z.1, p.2.1⟫ + p.2.2) /
          Real.sqrt (p.2.1.ofLp ⬝ᵥ A *ᵥ p.2.1.ofLp))) '' rnnParamSet n r Θ Λ
  have himg_eq :
      ((fun p : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
        fun z : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel ↦
          stochasticLoss P (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2 z.1) z.2) ''
        rnnParamSet n r Θ Λ) =
      (fun f z ↦ standardGaussianCDF (f z)) '' ℱ_lin := by
    have hker_unit : ∀ {ω : EuclideanSpace ℝ (Fin n)}, ‖ω‖ = 1 → A *ᵥ ω.ofLp ≠ 0 :=
      fun {ω} hω1 ↦ mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mp (by
        have hω_nz : ω ≠ 0 := fun h ↦ by simp [h] at hω1
        simpa [A] using (hA.dotProduct_mulVec_pos
          (fun h ↦ hω_nz (WithLp.ofLp_injective 2 h))).ne')
    ext g; simp only [Set.mem_image, ℱ_lin]
    constructor
    · rintro ⟨⟨u, ω, b⟩, hp, rfl⟩
      exact ⟨_, ⟨⟨u, ω, b⟩, hp, rfl⟩, funext fun ⟨x, v⟩ ↦
        (stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b x v
          (hker_unit hp.1)).symm⟩
    · rintro ⟨_, ⟨⟨u, ω, b⟩, hp, rfl⟩, rfl⟩
      exact ⟨⟨u, ω, b⟩, hp, funext fun ⟨x, v⟩ ↦
        stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b x v (hker_unit hp.1)⟩
  have hlin_bdd : ∃ C : ℝ, ∀ f ∈ ℱ_lin, ∀ i : Fin m, |f (Z i)| ≤ C := by
    obtain ⟨C_W, hCW_nn, hunif⟩ := norm_rnnMean_sub_le (r := r) W hT
    let M_x : ℝ := ∑ i : Fin m, ‖(Z i).1‖
    have hMx_nn : 0 ≤ M_x := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    have hMx_le (i : Fin m) : ‖(Z i).1‖ ≤ M_x :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (Z j).1) (Finset.mem_univ i)
    refine ⟨(Real.sqrt lamMin)⁻¹ * (C_W * (Λ * M_x) + Θ), ?_⟩
    rintro _ ⟨⟨u, ω, b⟩, ⟨hω1, hbΘ, huΛ⟩, rfl⟩ i
    have hquad_ge : lamMin ≤ ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp := by
      simpa [lamMin, hω1] using minEigenvalue_mul_norm_sq_le hA.isHermitian ω
    have hsqrt_le : (Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ ≤ (Real.sqrt lamMin)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hlam_pos) (Real.sqrt_le_sqrt hquad_ge)
    have hmean_le : ‖rnnMean W u T (Z i).1‖ ≤ C_W * (Λ * M_x) := by
      have h0 : rnnMean W (0 : Matrix (Fin n) (Fin r) ℝ) T
          (0 : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) = 0 := by
        ext j; simp [rnnMean_apply]
      have hstep := hunif u 0 (Z i).1 0
      simp only [h0, sub_zero, norm_zero, mul_zero, add_zero] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul huΛ (hMx_le i) (norm_nonneg _) hΛ) hCW_nn)
    have hnum_le : |⟪rnnMean W u T (Z i).1, ω⟫ + b| ≤ C_W * (Λ * M_x) + Θ := by
      calc |⟪rnnMean W u T (Z i).1, ω⟫ + b|
          ≤ |⟪rnnMean W u T (Z i).1, ω⟫| + |b| := abs_add_le _ _
        _ ≤ ‖rnnMean W u T (Z i).1‖ * ‖ω‖ + Θ :=
            add_le_add (abs_real_inner_le_norm _ _) hbΘ
        _ ≤ C_W * (Λ * M_x) + Θ := by
            rw [hω1, mul_one]; exact add_le_add hmean_le le_rfl
    have hunit1 : |-(Z i).2.1| = 1 := by
      rw [abs_neg]
      rcases (Z i).2.2 with h | h <;> simp [h]
    rw [abs_mul, hunit1, one_mul]
    calc |(⟪rnnMean W u T (Z i).1, ω⟫ + b) / Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp)|
        = |⟪rnnMean W u T (Z i).1, ω⟫ + b| * (Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))⁻¹ := by
          rw [div_eq_mul_inv, abs_mul,
            abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hlam_pos.trans_le hquad_ge)))]
      _ ≤ (C_W * (Λ * M_x) + Θ) * (Real.sqrt lamMin)⁻¹ :=
          mul_le_mul hnum_le hsqrt_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
            (add_nonneg (mul_nonneg hCW_nn (mul_nonneg hΛ hMx_nn)) hΘ)
      _ = (Real.sqrt lamMin)⁻¹ * (C_W * (Λ * M_x) + Θ) := mul_comm _ _
  have hcontr : empiricalRademacherComplexity
      ((fun f z ↦ standardGaussianCDF (f z)) '' ℱ_lin) Z ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * empiricalRademacherComplexity ℱ_lin Z :=
    empiricalRademacherComplexity_comp_lipschitz_le hlin_bdd
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) standardGaussianCDF
      lipschitzWith_standardGaussianCDF
  have hlin_rad_le : empiricalRademacherComplexity ℱ_lin Z ≤
      (Real.sqrt (m * lamMin))⁻¹ * (Θ + Λ * R * Real.sqrt (∫ s in (0 : ℝ)..T,
        Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2)) := by
    rw [empiricalRademacherComplexity_def, Fintype.card_fin]
    let signOfLabel (v : BinaryLabel) : ℤˣ := if v.1 = 1 then -1 else 1
    have hsign_coe (v : BinaryLabel) : ((signOfLabel v : ℤ) : ℝ) = -v.1 := by
      rcases v.2 with hv | hv
      · simp [signOfLabel, hv]
      · simp [signOfLabel, hv]; norm_num
    let eSign : (Fin m → ℤˣ) ≃ (Fin m → ℤˣ) :=
      { toFun := fun ε i ↦ signOfLabel (Z i).2 * ε i
        invFun := fun δ i ↦ signOfLabel (Z i).2 * δ i
        left_inv := fun ε ↦ by ext i; simp [← mul_assoc]
        right_inv := fun δ ↦ by ext i; simp [← mul_assoc] }
    have hrew_rad :
        (Finset.expect (@Finset.univ (Fin m → ℤˣ)
            (@Pi.instFintype _ _ (Classical.decEq (Fin m)) _ _))
          (fun ε ↦ sSup ((fun f :
              (C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel) → ℝ ↦
            (m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * f (Z i)) '' ℱ_lin))) =
        (m : ℝ)⁻¹ * 𝔼 δ : Fin m → ℤˣ, sSup ((fun p : Matrix (Fin n) (Fin r) ℝ ×
            EuclideanSpace ℝ (Fin n) × ℝ ↦
          ∑ i : Fin m, ((δ i : ℤ) : ℝ) *
            ((⟪rnnMean W p.1 T (Z i).1, p.2.1⟫ + p.2.2) /
              Real.sqrt (p.2.1.ofLp ⬝ᵥ A *ᵥ p.2.1.ofLp))) '' rnnParamSet n r Θ Λ) := by
      have hcard_eq :
          (@Finset.univ (Fin m → ℤˣ)
            (@Pi.instFintype _ _ (Classical.decEq (Fin m)) _ _)).card =
          (Finset.univ : Finset (Fin m → ℤˣ)).card :=
        @Fintype.card_congr _ _ (@Pi.instFintype _ _ (Classical.decEq (Fin m)) _ _) _
          (Equiv.refl _)
      simp only [Finset.expect, hcard_eq, NNRat.smul_def]
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_equiv eSign (fun ε ↦ by simp) fun ε _ ↦ ?_
      have hm_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
      let S_ε : Set ℝ := (fun p : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦
          ∑ i : Fin m, ((eSign ε i : ℤ) : ℝ) *
            ((⟪rnnMean W p.1 T (Z i).1, p.2.1⟫ + p.2.2) /
              Real.sqrt (p.2.1.ofLp ⬝ᵥ A *ᵥ p.2.1.ofLp))) '' rnnParamSet n r Θ Λ
      have himg2 :
          ((fun f : (C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel) → ℝ ↦
            (m : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * f (Z i)) '' ℱ_lin) =
          (fun t : ℝ ↦ (m : ℝ)⁻¹ • t) '' S_ε := by
        ext y; simp only [Set.mem_image, smul_eq_mul, ℱ_lin, S_ε]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [eSign, Equiv.coe_fn_mk, Units.val_mul, Int.cast_mul, hsign_coe]; ring
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [eSign, Equiv.coe_fn_mk, Units.val_mul, Int.cast_mul, hsign_coe]; ring
      rw [himg2, Set.image_smul, Real.sSup_smul_of_nonneg hm_nn, smul_eq_mul]
    let I_W : ℝ := Real.sqrt (∫ s in (0 : ℝ)..T,
      Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2)
    have hexp_rad :
        (𝔼 δ : Fin m → ℤˣ,
          (Θ * |∑ i : Fin m, ((δ i : ℤ) : ℝ)| +
            Λ * I_W * Real.sqrt (∫ s in (0 : ℝ)..T,
              ‖∑ i : Fin m, ((δ i : ℤ) : ℝ) • pathExtend (Z i).1 s‖ ^ 2))) ≤
        Real.sqrt m * (Θ + Λ * R * I_W) := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
      have h1 : (𝔼 δ : Fin m → ℤˣ, |∑ i : Fin m, ((δ i : ℤ) : ℝ)|) ≤ Real.sqrt m :=
        expect_abs_sum_rademacher_le_sqrt m
      have h2 : (𝔼 δ : Fin m → ℤˣ, Real.sqrt (∫ s in (0 : ℝ)..T,
          ‖∑ i : Fin m, ((δ i : ℤ) : ℝ) • pathExtend (Z i).1 s‖ ^ 2)) ≤ Real.sqrt m * R := by
        have hsq_sum : (∑ i : Fin m, ∫ s in (0 : ℝ)..T, ‖pathExtend (Z i).1 s‖ ^ 2) ≤
            (Real.sqrt m * R) ^ 2 := by
          have hi_sq (i : Fin m) : ∫ s in (0 : ℝ)..T, ‖pathExtend (Z i).1 s‖ ^ 2 ≤ R ^ 2 := by
            have hi := hZ i
            rw [mem_pathL2Ball] at hi
            calc ∫ s in (0 : ℝ)..T, ‖pathExtend (Z i).1 s‖ ^ 2
                = (Real.sqrt (∫ s in (0 : ℝ)..T, ‖pathExtend (Z i).1 s‖ ^ 2)) ^ 2 :=
                  (Real.sq_sqrt (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)).symm
              _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hi 2
          calc ∑ i : Fin m, ∫ s in (0 : ℝ)..T, ‖pathExtend (Z i).1 s‖ ^ 2
              ≤ ∑ _i : Fin m, R ^ 2 := Finset.sum_le_sum fun i _ ↦ hi_sq i
            _ = (m : ℝ) * R ^ 2 := by simp
            _ = (Real.sqrt m * R) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        exact (expect_rademacher_sqrt_integral_norm_sq_le hT
          (fun i s ↦ pathExtend (Z i).1 s) (fun i ↦ continuousOn_pathExtend (Z i).1)).trans
          (Real.sqrt_le_iff.mpr ⟨by positivity, hsq_sum⟩)
      calc Θ * (𝔼 δ : Fin m → ℤˣ, |∑ i : Fin m, ((δ i : ℤ) : ℝ)|) +
            Λ * I_W * (𝔼 δ : Fin m → ℤˣ, Real.sqrt (∫ s in (0 : ℝ)..T,
              ‖∑ i : Fin m, ((δ i : ℤ) : ℝ) • pathExtend (Z i).1 s‖ ^ 2))
          ≤ Θ * Real.sqrt m + Λ * I_W * (Real.sqrt m * R) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hΘ)
              (mul_le_mul_of_nonneg_left h2 (mul_nonneg hΛ (Real.sqrt_nonneg _)))
        _ = Real.sqrt m * (Θ + Λ * R * I_W) := by ring
    have hexp_sup :
        (𝔼 δ : Fin m → ℤˣ, sSup ((fun p : Matrix (Fin n) (Fin r) ℝ ×
            EuclideanSpace ℝ (Fin n) × ℝ ↦
          ∑ i : Fin m, ((δ i : ℤ) : ℝ) *
            ((⟪rnnMean W p.1 T (Z i).1, p.2.1⟫ + p.2.2) /
              Real.sqrt (p.2.1.ofLp ⬝ᵥ A *ᵥ p.2.1.ofLp))) '' rnnParamSet n r Θ Λ)) ≤
        (Real.sqrt lamMin)⁻¹ * (Real.sqrt m * (Θ + Λ * R * I_W)) := by
      have hle1 : (𝔼 δ : Fin m → ℤˣ, sSup ((fun p : Matrix (Fin n) (Fin r) ℝ ×
            EuclideanSpace ℝ (Fin n) × ℝ ↦
          ∑ i : Fin m, ((δ i : ℤ) : ℝ) *
            ((⟪rnnMean W p.1 T (Z i).1, p.2.1⟫ + p.2.2) /
              Real.sqrt (p.2.1.ofLp ⬝ᵥ A *ᵥ p.2.1.ofLp))) '' rnnParamSet n r Θ Λ)) ≤
          (Real.sqrt lamMin)⁻¹ * 𝔼 δ : Fin m → ℤˣ,
            (Θ * |∑ i : Fin m, ((δ i : ℤ) : ℝ)| +
              Λ * I_W * Real.sqrt (∫ s in (0 : ℝ)..T,
                ‖∑ i : Fin m, ((δ i : ℤ) : ℝ) • pathExtend (Z i).1 s‖ ^ 2)) := by
        rw [Finset.mul_expect]
        exact Finset.expect_le_expect fun δ _ ↦
          sup_rademacher_rnn_le W A hA hT hΘ hΛ Z δ
      exact hle1.trans (mul_le_mul_of_nonneg_left hexp_rad (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hinv_m : (m : ℝ)⁻¹ * Real.sqrt m = (Real.sqrt m)⁻¹ := by
      have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
      have hne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      field_simp [hm_pos.ne', hne]
      exact hsq
    have hsqrt_prod : (Real.sqrt (m * lamMin))⁻¹ = (Real.sqrt m)⁻¹ * (Real.sqrt lamMin)⁻¹ := by
      rw [Real.sqrt_mul hm_pos.le, mul_inv]
    rw [hrew_rad]
    calc (m : ℝ)⁻¹ * 𝔼 δ : Fin m → ℤˣ, sSup ((fun p : Matrix (Fin n) (Fin r) ℝ ×
            EuclideanSpace ℝ (Fin n) × ℝ ↦
          ∑ i : Fin m, ((δ i : ℤ) : ℝ) *
            ((⟪rnnMean W p.1 T (Z i).1, p.2.1⟫ + p.2.2) /
              Real.sqrt (p.2.1.ofLp ⬝ᵥ A *ᵥ p.2.1.ofLp))) '' rnnParamSet n r Θ Λ)
        ≤ (m : ℝ)⁻¹ * ((Real.sqrt lamMin)⁻¹ * (Real.sqrt m * (Θ + Λ * R * I_W))) :=
          mul_le_mul_of_nonneg_left hexp_sup (inv_nonneg.mpr hm_pos.le)
      _ = ((m : ℝ)⁻¹ * Real.sqrt m) * (Real.sqrt lamMin)⁻¹ * (Θ + Λ * R * I_W) := by ring
      _ = (Real.sqrt (m * lamMin))⁻¹ * (Θ + Λ * R * I_W) := by
          rw [hinv_m, ← hsqrt_prod]
  have hsqrt_all : (Real.sqrt (2 * Real.pi * m * lamMin))⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (m * lamMin))⁻¹ := by
    rw [show 2 * Real.pi * m * lamMin = (2 * Real.pi) * (m * lamMin) by ring,
      Real.sqrt_mul (by positivity), mul_inv]
  rw [himg_eq]
  refine hcontr.trans ?_
  calc (Real.sqrt (2 * Real.pi))⁻¹ * empiricalRademacherComplexity ℱ_lin Z
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((Real.sqrt (m * lamMin))⁻¹ * (Θ + Λ * R * Real.sqrt
          (∫ s in (0 : ℝ)..T, Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2))) :=
        mul_le_mul_of_nonneg_left hlin_rad_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = (Real.sqrt (2 * Real.pi * m * lamMin))⁻¹ * (Θ + Λ * R * Real.sqrt (∫ s in (0 : ℝ)..T,
          Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2)) := by
        rw [hsqrt_all, ← mul_assoc]

/-- Uniform Rademacher generalization error bound for continuous-time stochastic linear RNNs
(`Theorem 3.8`): under positive-definite terminal covariance `A = rnnCov W Sigma T`
(`0 < n`, `0 ≤ T`) and i.i.d. data `(X, V) ~ D^m` supported almost surely in `pathL2Ball r T R`,
with probability at least `1 - δ` over `(X, V) ~ D^m`, for every `(u, ω, b)` with `‖u‖ ≤ Λ`,
`‖ω‖₂ = 1`, and `|b| ≤ Θ`,
$$|R(H_{u, \omega, b}) - \widehat{R}_{(X, V)}(H_{u, \omega, b})| \le
  \frac{4}{\sqrt{2\pi m \lambda_{\min}(A)}} \left(\Theta + \Lambda R
    \left(\int_0^T \|e^{(W - I)(T - s)}\|^2\,\mathrm{d}s\right)^{1/2}\right)
  + \frac{2 + 5\sqrt{\log(2/\delta)/2}}{\sqrt{m}}.$$ -/
theorem generalization_error_bound_rnn {n r d m : ℕ} [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (hA : (rnnCov W Sigma T).PosDef)
    {Θ Λ R δ : ℝ} (hΘ : 0 ≤ Θ) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hm : 0 < m) (hδ : 0 < δ)
    (D : Measure (C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel))
    [IsProbabilityMeasure D] (hsupp : ∀ᵐ p ∂D, p.1 ∈ pathL2Ball r T R) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {Z : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel |
        ∀ u : Matrix (Fin n) (Fin r) ℝ, ∀ ω : EuclideanSpace ℝ (Fin n), ∀ b : ℝ,
          Matrix.spectralNorm u ≤ Λ → ‖ω‖ = 1 → |b| ≤ Θ →
          |generalizationRisk P D (globalClassifier W u Sigma hB T hT ω b) -
            empiricalRisk P (fun i ↦ (Z i).1) (fun i ↦ (Z i).2)
              (globalClassifier W u Sigma hB T hT ω b)| ≤
            4 / Real.sqrt (2 * Real.pi * m * hA.isHermitian.minEigenvalue) *
              (Θ + Λ * R * Real.sqrt (∫ s in (0 : ℝ)..T,
                Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2)) +
            (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m} := by
  have := hB.isProbabilityMeasure
  let A : Matrix (Fin n) (Fin n) ℝ := rnnCov W Sigma T
  let 𝒵 := C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel
  let lossFn (p : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ) (z : 𝒵) : ℝ :=
    stochasticLoss P (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2 z.1) z.2
  let 𝒢 : Set (𝒵 → ℝ) := lossFn '' rnnParamSet n r Θ Λ
  have hloss_eq : ∀ p : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ,
      p.2.1 ≠ 0 → ∀ z : 𝒵, lossFn p z =
        standardGaussianCDF (-z.2.1 * ((⟪rnnMean W p.1 T z.1, p.2.1⟫ + p.2.2) /
          Real.sqrt (p.2.1.ofLp ⬝ᵥ A *ᵥ p.2.1.ofLp))) := by
    rintro ⟨u, ω, b⟩ hω ⟨x, v⟩
    have hω_lp : ω.ofLp ≠ 0 := fun h ↦ hω (WithLp.ofLp_injective 2 h)
    have hker : A *ᵥ ω.ofLp ≠ 0 :=
      mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mp
        (by simpa [A] using (hA.dotProduct_mulVec_pos hω_lp).ne')
    exact stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b x v hker
  have hsep : HasCountablePointwiseDense 𝒢 := by
    let eOp := matrixToOpEquiv n r
    let OpSpace := EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n)
    let Θ_op := OpSpace × EuclideanSpace ℝ (Fin n) × ℝ
    let Φ_op : Θ_op → 𝒵 → ℝ := fun θ z ↦
      standardGaussianCDF (-z.2.1 * ((⟪rnnMean W (eOp.symm θ.1) T z.1, θ.2.1⟫ + θ.2.2) /
        Real.sqrt (θ.2.1.ofLp ⬝ᵥ A *ᵥ θ.2.1.ofLp)))
    let S_op : Set Θ_op :=
      {θ | ‖θ.2.1‖ = 1 ∧ |θ.2.2| ≤ Θ ∧ Matrix.spectralNorm (eOp.symm θ.1) ≤ Λ}
    obtain ⟨D_op, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense S_op
    refine ⟨Φ_op '' (Subtype.val '' D_op), ?_, (hD_cnt.image _).image Φ_op, ?_⟩
    · rintro g ⟨⟨T_op, ω, b⟩, hmem, hg_eq⟩
      obtain ⟨⟨⟨T_op', ω', b'⟩, hp⟩, _, hp_eq⟩ := hmem
      obtain ⟨rfl, h_eq⟩ := Prod.mk.inj hp_eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
      refine ⟨(eOp.symm T_op', ω', b'), ⟨hp.1, hp.2.1, hp.2.2⟩, funext fun z ↦ ?_⟩
      rw [← hg_eq]
      have hω_nz : ω' ≠ 0 := fun h ↦ by
        have h1 : ‖ω'‖ = 1 := hp.1
        simp [h] at h1
      exact hloss_eq (eOp.symm T_op', ω', b') hω_nz z
    · rintro g ⟨⟨u, ω, b⟩, ⟨hω1, hbΘ, huΛ⟩, hg_eq⟩
      have hp_mem : (⟨eOp u, ω, b⟩ : Θ_op) ∈ S_op :=
        ⟨hω1, hbΘ, by simpa [eOp.symm_apply_apply] using huΛ⟩
      obtain ⟨u_seq, hu_mem, hu_tend⟩ :=
        mem_closure_iff_seq_limit.mp (hD_dense ⟨⟨eOp u, ω, b⟩, hp_mem⟩)
      refine ⟨fun k ↦ Φ_op (u_seq k).1,
        fun k ↦ Set.mem_image_of_mem Φ_op (Set.mem_image_of_mem _ (hu_mem k)), fun ⟨x, v⟩ ↦ ?_⟩
      rw [← hg_eq]
      have hω_nz : ω ≠ 0 := fun h ↦ by simp [h] at hω1
      have hu_eq : eOp.symm (eOp u) = u := eOp.symm_apply_apply u
      have htarget : lossFn (u, ω, b) (x, v) = Φ_op (eOp u, ω, b) (x, v) := by
        rw [hloss_eq (u, ω, b) hω_nz (x, v)]
        simp only [Φ_op, hu_eq]
      rw [htarget]
      have hω_lp : ω.ofLp ≠ 0 := fun h ↦ hω_nz (WithLp.ofLp_injective 2 h)
      have hsqrt_ne : Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp) ≠ 0 :=
        (Real.sqrt_pos.mpr (by simpa [A] using hA.dotProduct_mulVec_pos hω_lp)).ne'
      have hu_cont : Continuous (fun q : Θ_op ↦ rnnMean W (eOp.symm q.1) T x) :=
        (continuous_rnnMean_param W hT x).comp (eOp.symm.continuous.comp continuous_fst)
      have hnum : ContinuousAt (fun q : Θ_op ↦ ⟪rnnMean W (eOp.symm q.1) T x, q.2.1⟫ + q.2.2)
          (eOp u, ω, b) :=
        ((hu_cont.inner (continuous_fst.comp continuous_snd)).add
          (continuous_snd.comp continuous_snd)).continuousAt
      have hden : ContinuousAt (fun q : Θ_op ↦ Real.sqrt (q.2.1.ofLp ⬝ᵥ A *ᵥ q.2.1.ofLp))
          (eOp u, ω, b) :=
        ((continuous_quadForm A).comp (continuous_fst.comp continuous_snd)).sqrt.continuousAt
      have hcontAt : ContinuousAt (fun q : Θ_op ↦ Φ_op q (x, v)) (eOp u, ω, b) :=
        continuous_standardGaussianCDF.continuousAt.comp
          (continuousAt_const.mul (hnum.div hden hsqrt_ne))
      exact hcontAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hu_tend)
  have hmeas : ∀ g ∈ 𝒢, Measurable g := by
    rintro g ⟨⟨u, ω, b⟩, ⟨hω1, _, _⟩, rfl⟩
    have hω_nz : ω ≠ 0 := fun h ↦ by simp [h] at hω1
    rw [show lossFn (u, ω, b) = fun z : 𝒵 ↦
        standardGaussianCDF (-z.2.1 * ((⟪rnnMean W u T z.1, ω⟫ + b) /
          Real.sqrt (ω.ofLp ⬝ᵥ A *ᵥ ω.ofLp))) from funext (hloss_eq _ hω_nz)]
    exact (continuous_rnnLossFormula_on_space W A hT u ω b).measurable
  have hbdd : ∀ g ∈ 𝒢, ∀ z : 𝒵, g z ∈ Set.Icc 0 1 := by
    rintro _ ⟨p, _, rfl⟩ z
    exact ⟨stochasticLoss_nonneg _ _ _, stochasticLoss_le_one _ _ _⟩
  have hrad_thm := rademacher_generalization_bound D 𝒢 hsep hmeas hbdd hm hδ
  let μ : Measure (Fin m → 𝒵) := Measure.pi fun _ : Fin m ↦ D
  have hsupp_pi : ∀ᵐ Z : Fin m → 𝒵 ∂μ, ∀ i : Fin m, (Z i).1 ∈ pathL2Ball r T R := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m ↦ D) i).ae hsupp
  have hsub_ae :
      {Z : Fin m → 𝒵 | empiricalSupDiscrepancy D 𝒢 Z ≤
        4 * empiricalRademacherComplexity 𝒢 Z +
          (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m} ∩
      {Z : Fin m → 𝒵 | ∀ i : Fin m, (Z i).1 ∈ pathL2Ball r T R} ⊆
      {Z : Fin m → 𝒵 |
        ∀ u : Matrix (Fin n) (Fin r) ℝ, ∀ ω : EuclideanSpace ℝ (Fin n), ∀ b : ℝ,
          Matrix.spectralNorm u ≤ Λ → ‖ω‖ = 1 → |b| ≤ Θ →
          |generalizationRisk P D (globalClassifier W u Sigma hB T hT ω b) -
            empiricalRisk P (fun i ↦ (Z i).1) (fun i ↦ (Z i).2)
              (globalClassifier W u Sigma hB T hT ω b)| ≤
            4 / Real.sqrt (2 * Real.pi * m * hA.isHermitian.minEigenvalue) *
              (Θ + Λ * R * Real.sqrt (∫ s in (0 : ℝ)..T,
                Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2)) +
            (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m} := by
    rintro Z ⟨hdisc, hZball⟩ u ω b huΛ hω1 hbΘ
    rw [Set.mem_ofPred_eq] at hdisc hZball
    have hg_mem : lossFn (u, ω, b) ∈ 𝒢 := ⟨(u, ω, b), ⟨hω1, hbΘ, huΛ⟩, rfl⟩
    have hbdd_disc : BddAbove ((fun g : 𝒵 → ℝ ↦
        |empiricalExpectation Z g - ∫ z, g z ∂D|) '' 𝒢) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      have hemp0 : 0 ≤ empiricalExpectation Z g := by
        rw [empiricalExpectation_def, Fintype.card_fin]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
          (Finset.sum_nonneg fun i _ ↦ (hbdd g hg (Z i)).1)
      have hemp1 : empiricalExpectation Z g ≤ 1 := by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        rw [empiricalExpectation_def, Fintype.card_fin]
        calc (m : ℝ)⁻¹ * ∑ i : Fin m, g (Z i)
            ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hbdd g hg (Z i)).2)
                (inv_nonneg.mpr hm_pos.le)
          _ = 1 := by simp [hm_pos.ne']
      have hint0 : 0 ≤ ∫ z, g z ∂D :=
        integral_nonneg fun z ↦ (hbdd g hg z).1
      have hint1 : ∫ z, g z ∂D ≤ 1 := by
        have hint_g : Integrable g D :=
          Integrable.of_bound (hmeas g hg).aestronglyMeasurable 1
            (ae_of_all D fun z ↦ (Real.norm_eq_abs _).trans_le
              (abs_le.mpr ⟨by linarith [(hbdd g hg z).1], (hbdd g hg z).2⟩))
        exact (integral_mono hint_g (integrable_const (1 : ℝ)) fun z ↦ (hbdd g hg z).2).trans_eq
          (by simp)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hdiff_le : |generalizationRisk P D (globalClassifier W u Sigma hB T hT ω b) -
        empiricalRisk P (fun i ↦ (Z i).1) (fun i ↦ (Z i).2)
          (globalClassifier W u Sigma hB T hT ω b)| ≤ empiricalSupDiscrepancy D 𝒢 Z := by
      rw [abs_sub_comm]
      change |empiricalExpectation Z (lossFn (u, ω, b)) - ∫ z, lossFn (u, ω, b) z ∂D| ≤
        empiricalSupDiscrepancy D 𝒢 Z
      exact abs_sub_le_empiricalSupDiscrepancy hbdd_disc hg_mem
    have hrad_le := empiricalRademacherComplexity_rnn_le W Sigma hB hB_cont hT hA
      hΘ hΛ hR hm Z hZball
    have hmul_le : 4 * empiricalRademacherComplexity 𝒢 Z ≤
        4 / Real.sqrt (2 * Real.pi * m * hA.isHermitian.minEigenvalue) *
          (Θ + Λ * R * Real.sqrt (∫ s in (0 : ℝ)..T,
            Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2)) := by
      rw [div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left hrad_le (by norm_num)
    linarith
  have hinter_eq :
      ({Z : Fin m → 𝒵 | empiricalSupDiscrepancy D 𝒢 Z ≤
        4 * empiricalRademacherComplexity 𝒢 Z +
          (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m} ∩
      {Z : Fin m → 𝒵 | ∀ i : Fin m, (Z i).1 ∈ pathL2Ball r T R} : Set (Fin m → 𝒵)) =ᵐ[μ]
      {Z : Fin m → 𝒵 | empiricalSupDiscrepancy D 𝒢 Z ≤
        4 * empiricalRademacherComplexity 𝒢 Z +
          (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m} := by
    filter_upwards [hsupp_pi] with Z hZ
    constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, hZ⟩
  calc 1 - δ
      ≤ μ.real {Z : Fin m → 𝒵 | empiricalSupDiscrepancy D 𝒢 Z ≤
          4 * empiricalRademacherComplexity 𝒢 Z +
            (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m} := hrad_thm
    _ = μ.real ({Z : Fin m → 𝒵 | empiricalSupDiscrepancy D 𝒢 Z ≤
          4 * empiricalRademacherComplexity 𝒢 Z +
            (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m} ∩
          {Z : Fin m → 𝒵 | ∀ i : Fin m, (Z i).1 ∈ pathL2Ball r T R}) :=
        (measureReal_congr hinter_eq).symm
    _ ≤ μ.real _ := measureReal_mono hsub_ae

end UniformGeneralization

/-! ### 3. Agnostic PAC Learnability via ERM (`Corollary 3.10`) -/

section AgnosticPAC

/-- Explicit sample-complexity threshold `m̃(ε, δ)` from `Corollary 3.10`. -/
def pacSampleComplexity {n : ℕ} [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (T Θ Λ R ε δ : ℝ) : ℕ :=
  Nat.ceil (4 / ε ^ 2 *
    (4 * (Θ + Λ * R * Real.sqrt (∫ s in (0 : ℝ)..T,
      Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2)) /
      Real.sqrt (2 * Real.pi * hA.isHermitian.minEigenvalue) +
      2 + 5 * Real.sqrt (Real.log (2 / δ))) ^ 2)

/-- Compactness of the bounded parameter set `rnnParamSet n r Θ Λ`. -/
theorem isCompact_rnnParamSet (n r : ℕ) (Θ Λ : ℝ) :
    IsCompact (rnnParamSet n r Θ Λ) := by
  let OpSpace := EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n)
  let eOp := matrixToOpEquiv n r
  have hS₁_cpt : IsCompact {u : Matrix (Fin n) (Fin r) ℝ | Matrix.spectralNorm u ≤ Λ} := by
    have hpre : {u : Matrix (Fin n) (Fin r) ℝ | Matrix.spectralNorm u ≤ Λ} =
        eOp.symm '' Metric.closedBall (0 : OpSpace) Λ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
      refine ⟨fun hu ↦ ⟨eOp u, hu, eOp.symm_apply_apply u⟩, fun ⟨T, hTΛ, hTu⟩ ↦ ?_⟩
      rw [← hTu]
      change ‖eOp (eOp.symm T)‖ ≤ Λ
      rw [eOp.apply_symm_apply]
      exact hTΛ
    exact hpre ▸ (isCompact_closedBall (0 : OpSpace) Λ).image eOp.symm.continuous
  have hS₂_cpt : IsCompact {ω : EuclideanSpace ℝ (Fin n) | ‖ω‖ = 1} := by
    simpa [Metric.sphere] using isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hS₃_cpt : IsCompact {b : ℝ | |b| ≤ Θ} := by
    simpa [Metric.closedBall, Real.norm_eq_abs] using isCompact_closedBall (0 : ℝ) Θ
  have hK_eq : rnnParamSet n r Θ Λ =
      {u | Matrix.spectralNorm u ≤ Λ} ×ˢ ({ω | ‖ω‖ = 1} ×ˢ {b | |b| ≤ Θ}) := by
    ext ⟨u, ω, b⟩; simp [rnnParamSet]; tauto
  rw [hK_eq]
  exact hS₁_cpt.prod (hS₂_cpt.prod hS₃_cpt)

/-- Existence of an empirical risk minimizer `(u, ω, b) ∈ rnnParamSet n r Θ Λ` for any
nonnegative bounds `0 ≤ Θ`, `0 ≤ Λ` (`0 < n`) and positive-definite covariance
`A = rnnCov W Sigma T`. -/
theorem exists_erm_rnn {n r d m : ℕ} [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (hA : (rnnCov W Sigma T).PosDef)
    {Θ Λ : ℝ} (hΘ : 0 ≤ Θ) (hΛ : 0 ≤ Λ)
    (x : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r))) (v : Fin m → BinaryLabel) :
    ∃ p₀ ∈ rnnParamSet n r Θ Λ, ∀ p ∈ rnnParamSet n r Θ Λ,
      empiricalRisk P x v (globalClassifier W p₀.1 Sigma hB T hT p₀.2.1 p₀.2.2) ≤
        empiricalRisk P x v (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2) := by
  have := hB.isProbabilityMeasure
  let A : Matrix (Fin n) (Fin n) ℝ := rnnCov W Sigma T
  have hK_cpt : IsCompact (rnnParamSet n r Θ Λ) := isCompact_rnnParamSet n r Θ Λ
  let F : Matrix (Fin n) (Fin r) ℝ × EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦
    (m : ℝ)⁻¹ * ∑ i : Fin m, standardGaussianCDF
      (-(v i).1 * ((⟪rnnMean W p.1 T (x i), p.2.1⟫ + p.2.2) /
        Real.sqrt (p.2.1.ofLp ⬝ᵥ A *ᵥ p.2.1.ofLp)))
  have hker_of_unit : ∀ {ω : EuclideanSpace ℝ (Fin n)}, ‖ω‖ = 1 → A *ᵥ ω.ofLp ≠ 0 := by
    intro ω hω1
    have hω_nz : ω ≠ 0 := fun h ↦ by simp [h] at hω1
    exact mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mp (by
      simpa [A] using
        (hA.dotProduct_mulVec_pos (fun h ↦ hω_nz (WithLp.ofLp_injective 2 h))).ne')
  have hF_cont : ContinuousOn F (rnnParamSet n r Θ Λ) := by
    refine continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuous_standardGaussianCDF.comp_continuousOn (continuousOn_const.mul (ContinuousOn.div
        ((((continuous_rnnMean_param W hT (x i)).comp continuous_fst).inner
          (continuous_fst.comp continuous_snd)).add
          (continuous_snd.comp continuous_snd)).continuousOn
        ((continuous_quadForm A).comp (continuous_fst.comp continuous_snd)).sqrt.continuousOn
        fun ⟨_, ω, _⟩ ⟨hω1, _, _⟩ ↦ (Real.sqrt_pos.mpr
          (lt_of_le_of_ne ((posSemidef_rnnCov W Sigma hT).dotProduct_mulVec_nonneg ω.ofLp)
            (Ne.symm (mt (ker_rnnCov_iff_quad_eq_zero W Sigma hT ω).mpr
              (hker_of_unit hω1))))).ne')))
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1
  have hne : (rnnParamSet n r Θ Λ).Nonempty :=
    ⟨⟨0, e0, 0⟩, ⟨by simp [e0], by simpa using hΘ, by simp [Matrix.spectralNorm_zero, hΛ]⟩⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hK_cpt.exists_isMinOn hne hF_cont
  have hF_eq : ∀ p ∈ rnnParamSet n r Θ Λ,
      empiricalRisk P x v (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2) = F p := by
    rintro ⟨u, ω, b⟩ ⟨hω1, _, _⟩
    rw [empiricalRisk_eq_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦
      stochasticLoss_globalClassifier_eq W u Sigma hB hB_cont hT ω b (x i) (v i) (hker_of_unit hω1)
  exact ⟨p₀, hp₀, fun p hp ↦ (hF_eq p₀ hp₀).symm ▸ (hF_eq p hp).symm ▸ hmin hp⟩

/-- Agnostic PAC learnability of `rnnHypothesisSet` via empirical risk minimization
(`Corollary 3.10`): for `ε, δ ∈ (0, 1)` and any sample size
`m ≥ pacSampleComplexity W (rnnCov W Sigma T) hA T Θ Λ R ε δ`, with probability at least `1 - δ`
over `(X, V) ~ D^m`, any empirical risk minimizer `(u₀, ω₀, b₀) ∈ rnnParamSet n r Θ Λ` satisfies
$$R(H_{u_0, \omega_0, b_0}) \le \inf_{H \in \mathcal{H}_{\Theta, \Lambda}} R(H) + \varepsilon.$$ -/
theorem agnostic_pac_learnability_rnn {n r d m : ℕ} [NeZero n]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (W : Matrix (Fin n) (Fin n) ℝ) (Sigma : Matrix (Fin n) (Fin d) ℝ)
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hB_cont : ∀ k, ∀ᵐ ω_p ∂P, Continuous (fun t ↦ B k t ω_p))
    {T : ℝ} (hT : 0 ≤ T) (hA : (rnnCov W Sigma T).PosDef)
    {Θ Λ R ε δ : ℝ} (hΘ : 0 ≤ Θ) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : pacSampleComplexity W (rnnCov W Sigma T) hA T Θ Λ R ε δ ≤ m)
    (D : Measure (C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel))
    [IsProbabilityMeasure D] (hsupp : ∀ᵐ p ∂D, p.1 ∈ pathL2Ball r T R) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
      {Z : Fin m → C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin r)) × BinaryLabel |
        ∀ u₀ : Matrix (Fin n) (Fin r) ℝ, ∀ ω₀ : EuclideanSpace ℝ (Fin n), ∀ b₀ : ℝ,
          (u₀, ω₀, b₀) ∈ rnnParamSet n r Θ Λ →
          (∀ u : Matrix (Fin n) (Fin r) ℝ, ∀ ω : EuclideanSpace ℝ (Fin n), ∀ b : ℝ,
            (u, ω, b) ∈ rnnParamSet n r Θ Λ →
            empiricalRisk P (fun i ↦ (Z i).1) (fun i ↦ (Z i).2)
              (globalClassifier W u₀ Sigma hB T hT ω₀ b₀) ≤
            empiricalRisk P (fun i ↦ (Z i).1) (fun i ↦ (Z i).2)
              (globalClassifier W u Sigma hB T hT ω b)) →
          generalizationRisk P D (globalClassifier W u₀ Sigma hB T hT ω₀ b₀) ≤
            sInf (generalizationRisk P D '' rnnHypothesisSet W Sigma hB T hT Θ Λ) + ε} := by
  let A : Matrix (Fin n) (Fin n) ℝ := rnnCov W Sigma T
  let lamMin : ℝ := hA.isHermitian.minEigenvalue
  have hlam_pos : 0 < lamMin := hA.minEigenvalue_pos
  let I_W : ℝ := Real.sqrt (∫ s in (0 : ℝ)..T,
    Matrix.spectralNorm (NormedSpace.exp ((T - s) • (W - 1))) ^ 2)
  let C_num : ℝ := 4 * (Θ + Λ * R * I_W) / Real.sqrt (2 * Real.pi * lamMin) +
    2 + 5 * Real.sqrt (Real.log (2 / δ))
  have hlog_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (hδ1.trans one_lt_two))
  have hC_pos : 2 ≤ C_num := by
    have h1 : 0 ≤ 4 * (Θ + Λ * R * I_W) / Real.sqrt (2 * Real.pi * lamMin) := by positivity
    have h2 : 0 ≤ 5 * Real.sqrt (Real.log (2 / δ)) := by positivity
    dsimp only [C_num]; linarith
  have hm_real : 4 / ε ^ 2 * C_num ^ 2 ≤ m :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hm_pos_real : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_real
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_real
  refine (generalization_error_bound_rnn W Sigma hB hB_cont hT hA hΘ hΛ hR hm_pos hδ0 D hsupp).trans
    (measureReal_mono fun Z hZ u₀ ω₀ b₀ hp₀ herm ↦ ?_)
  have hrate :
      4 / Real.sqrt (2 * Real.pi * m * lamMin) * (Θ + Λ * R * I_W) +
        (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m ≤ ε / 2 := by
    have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos_real
    have hrew_lhs :
        4 / Real.sqrt (2 * Real.pi * m * lamMin) * (Θ + Λ * R * I_W) +
          (2 + 5 * Real.sqrt (Real.log (2 / δ) / 2)) / Real.sqrt m ≤ C_num / Real.sqrt m := by
      rw [show Real.sqrt (2 * Real.pi * m * lamMin) =
          Real.sqrt (2 * Real.pi * lamMin) * Real.sqrt m by
        rw [show 2 * Real.pi * m * lamMin = (2 * Real.pi * lamMin) * m by ring,
          Real.sqrt_mul (by positivity)],
        show 4 / (Real.sqrt (2 * Real.pi * lamMin) * Real.sqrt m) * (Θ + Λ * R * I_W) =
          (4 * (Θ + Λ * R * I_W) / Real.sqrt (2 * Real.pi * lamMin)) / Real.sqrt m by ring,
        ← add_div]
      refine div_le_div_of_nonneg_right ?_ hsqrt_m_pos.le
      dsimp only [C_num]; linarith [Real.sqrt_le_sqrt (half_le_self hlog_pos.le)]
    exact hrew_lhs.trans (by
      rw [div_le_iff₀ hsqrt_m_pos, ← div_le_iff₀' (half_pos hε0)]
      exact Real.le_sqrt_of_sq_le (by rw [div_pow]; convert hm_real using 1; ring))
  have hunif : ∀ p ∈ rnnParamSet n r Θ Λ,
      |generalizationRisk P D (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2) -
        empiricalRisk P (fun i ↦ (Z i).1) (fun i ↦ (Z i).2)
          (globalClassifier W p.1 Sigma hB T hT p.2.1 p.2.2)| ≤ ε / 2 :=
    fun ⟨u, ω, b⟩ ⟨hω1, hbΘ, huΛ⟩ ↦ (hZ u ω b huΛ hω1 hbΘ).trans hrate
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨_, ⟨_, ⟨(u₀, ω₀, b₀), hp₀, rfl⟩, rfl⟩⟩ ?_
  rintro _ ⟨_, ⟨⟨u, ω, b⟩, hp, rfl⟩, rfl⟩
  linarith [(abs_sub_le_iff.mp (hunif _ hp₀)).1, herm u ω b hp, (abs_sub_le_iff.mp (hunif _ hp)).2]

end AgnosticPAC

end Papers.arxiv_2108_03090

end
