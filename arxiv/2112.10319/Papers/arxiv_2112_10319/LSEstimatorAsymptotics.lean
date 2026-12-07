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

public import Papers.arxiv_2112_10319.BuildingBlockCLT
public import Papers.arxiv_2112_10319.FIRWitnesses
public import Papers.arxiv_2112_10319.LSEstimatorConsistency
public import Papers.arxiv_2112_10319.MomentBoundsAndErgodic
public import Papers.arxiv_2112_10319.RegularizedLSAsymptotics
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Distributional Asymptotics, Boundedness in Probability, and Joint Witnesses for FIR LS

This module completes the formalization of Section II Theorems 2 and 3 of `arXiv:2112.10319v2`
under standard Lean axioms for both pre-windowed (`firDesignMatrix`) and stationary
(`stationaryDesignMatrix`) FIR models, and verifies all standing hypotheses across Theorems 1–7
jointly on non-degenerate Rademacher and Gaussian geometric-filter FIR models:

1. **Theorem 2 eq. (17) (`TheoremTwoDistribution`)**: joint convergence in distribution of
   $(\sqrt{N}(N(\Phi^\top \Phi)^{-1} - \Sigma^{-1}), \sqrt{N}(\hat{\theta}^{\mathrm{LS}} -
   \theta_0), \sqrt{N}(\widehat{\sigma^2} - \sigma^2))$ to $(-\Sigma^{-1} \Gamma \Sigma^{-1},
   \Sigma^{-1} \upsilon, \rho)$, in both parameterized `HasLaw` form and canonical
   `multivariateGaussian 0 Q_s` specialization.
2. **Theorem 3 eqs. (18a)–(18g) (`TheoremThreeBoundednessInProbability`)**: boundedness in
   probability `IsBigOP` (`O_p(N)` for $\Phi^\top \Phi$ and $V^\top V$, and
   `O_p(1 / √N)` for $\Phi^\top \Phi / N - \Sigma$, $\Phi^\top V / N$,
   $V^\top V / N - \sigma^2$, $\hat{\theta}^{\mathrm{LS}} - \theta_0$, and
   $\widehat{\sigma^2} - \sigma^2$).
3. **Joint non-degenerate geometric-filter FIR asymptotics witnesses
   (`JointGeometricFIRAsymptoticsWitnesses`)**:
   `exists_rademacher_geometric_fir_asymptotics_witness` and
   `exists_gaussian_geometric_fir_asymptotics_witness`.

## Source correspondence

- Section II, Theorem 2 (`\label{thm:properties of ls estimate}`, eq. (17), lines 361–365;
  Appendix A.2, lines 923–945).
- Section II, Theorem 3 (`\label{thm:boundedness in probability of ls estimate}`,
  eqs. (18a)–(18g), lines 373–392; Appendix A.3, line 949).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 1. Theorem 2 Eq. (17): Joint Distributional Convergence of LS Quantities -/

section TheoremTwoDistribution

private lemma measurable_matrix_mulVec_ls {m n : ℕ} :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin n → ℝ) ↦ p.1 *ᵥ p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply.comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd))

private lemma tendsto_nat_div_sub (n : ℕ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - (n : ℝ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (1 - (n : ℝ) * (N : ℝ)⁻¹)) atTop
      (𝓝 ((1 : ℝ) / (1 - (n : ℝ) * 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_nat))
      (by norm_num)
  norm_num at h1
  refine h1.congr' ((eventually_ge_atTop (n + 1)).mono fun N hN ↦ ?_)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]

private lemma tendsto_sqrt_mul_div_sub (n : ℕ) (σ_sq : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * (n : ℝ) * σ_sq / ((N : ℝ) - (n : ℝ)))
      atTop (𝓝 0) := by
  have hprod := (tendsto_inv_sqrt_nat.mul (tendsto_nat_div_sub n)).mul_const ((n : ℝ) * σ_sq)
  rw [zero_mul, zero_mul] at hprod
  refine hprod.congr' ((eventually_ge_atTop (n + 1)).mono fun N hN ↦ ?_)
  have hs0 : Real.sqrt (N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega))
  have hsq : (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt (N : ℝ) := by
    conv_lhs => rhs; rw [← Real.mul_self_sqrt (Nat.cast_nonneg N)]
    rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  calc (Real.sqrt (N : ℝ))⁻¹ * ((N : ℝ) / ((N : ℝ) - (n : ℝ))) * ((n : ℝ) * σ_sq)
      = ((Real.sqrt (N : ℝ))⁻¹ * (N : ℝ)) * ((n : ℝ) * σ_sq) / ((N : ℝ) - (n : ℝ)) := by ring
    _ = Real.sqrt (N : ℝ) * (n : ℝ) * σ_sq / ((N : ℝ) - (n : ℝ)) := by rw [hsq]; ring

private lemma continuous_sum_univ {α ι : Type*} [Fintype ι] [TopologicalSpace α]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hsum : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hsum Finset.univ

private theorem tendstoInDistribution_lsEstimator_tuple_of_blocks {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ}
    (M : (N : ℕ) → Ω → Matrix (Fin N) (Fin n) ℝ) (v : ℤ → Ω → ℝ) (θ₀ : Fin n → ℝ)
    {S₀ : Matrix (Fin n) (Fin n) ℝ} {σ_sq : ℝ}
    {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hM_meas : ∀ N : ℕ, AEMeasurable (M N) P)
    (hv_meas : ∀ N : ℕ, AEMeasurable (firNoiseVec N v) P)
    (hS₀_pos : S₀.PosDef)
    (hunit : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, IsUnit ((M N ω)ᵀ * M N ω).det)
    (hNinv : TendstoAE (fun (N : ℕ) ω ↦ (N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹) (fun _ ↦ S₀⁻¹) P)
    (hcross : TendstoAE (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ • ((M N ω)ᵀ *ᵥ firNoiseVec N v ω))
      (fun _ ↦ 0) P)
    (hblocks : TendstoInDistribution (fun (N : ℕ) ω ↦ buildingBlockVec
      (Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω) - S₀),
       Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ((M N ω)ᵀ *ᵥ firNoiseVec N v ω)),
       Real.sqrt (N : ℝ) * (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq)))
      atTop Z (fun _ ↦ P) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦
      (Real.sqrt (N : ℝ) • ((N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹ - S₀⁻¹),
       Real.sqrt (N : ℝ) • (lsEstimator (M N ω) (M N ω *ᵥ θ₀ + firNoiseVec N v ω) - θ₀),
       Real.sqrt (N : ℝ) * (lsNoiseVarEstimator (M N ω)
         (M N ω *ᵥ θ₀ + firNoiseVec N v ω) - σ_sq)))
      atTop (fun ω' ↦ let B := buildingBlockTuple (Z ω')
        (-(S₀⁻¹ * B.1 * S₀⁻¹), S₀⁻¹ *ᵥ B.2.1, B.2.2)) (fun _ ↦ P) P' := by
  let E := EuclideanSpace ℝ (BuildingBlockIdx n)
  let I := (Fin n × Fin n) ⊕ Fin n ⊕ Fin 2
  let E' := EuclideanSpace ℝ I
  let G_N (N : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ := (N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹
  let C_N (N : ℕ) (ω : Ω) : Fin n → ℝ := (N : ℝ)⁻¹ • ((M N ω)ᵀ *ᵥ firNoiseVec N v ω)
  let r_N (N : ℕ) : ℝ := (N : ℝ) / ((N : ℝ) - (n : ℝ))
  let δ_N (N : ℕ) : ℝ := Real.sqrt (N : ℝ) * (n : ℝ) * σ_sq / ((N : ℝ) - (n : ℝ))
  let W (N : ℕ) (ω : Ω) : E' := WithLp.toLp 2 fun idx : I ↦ match idx with
    | Sum.inl (i, j) => G_N N ω i j
    | Sum.inr (Sum.inl i) => C_N N ω i
    | Sum.inr (Sum.inr 0) => r_N N
    | Sum.inr (Sum.inr 1) => δ_N N
  let c : E' := WithLp.toLp 2 fun idx : I ↦ match idx with
    | Sum.inl (i, j) => S₀⁻¹ i j
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr 0) => 1
    | Sum.inr (Sum.inr 1) => 0
  have hG_meas (N : ℕ) : AEMeasurable (G_N N) P := by
    have htr : AEMeasurable (fun ω ↦ (M N ω)ᵀ) P :=
      (Continuous.matrix_transpose continuous_id).measurable.comp_aemeasurable (hM_meas N)
    have hgram : AEMeasurable (fun ω ↦ (M N ω)ᵀ * M N ω) P :=
      TauCeti.measurable_matrix_mul.comp_aemeasurable (htr.prodMk (hM_meas N))
    exact (TauCeti.measurable_matrix_inv.comp_aemeasurable hgram).const_smul (N : ℝ)
  have hC_meas (N : ℕ) : AEMeasurable (C_N N) P := by
    have htr : AEMeasurable (fun ω ↦ (M N ω)ᵀ) P :=
      (Continuous.matrix_transpose continuous_id).measurable.comp_aemeasurable (hM_meas N)
    exact (measurable_matrix_mulVec_ls.comp_aemeasurable
      (htr.prodMk (hv_meas N))).const_smul ((N : ℝ)⁻¹)
  have hW_meas (N : ℕ) : AEMeasurable (W N) P := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun idx ↦ ?_)
    rcases idx with ⟨i, j⟩ | i | k
    · exact Matrix.measurable_apply.comp_aemeasurable (hG_meas N)
    · exact (measurable_pi_apply i).comp_aemeasurable (hC_meas N)
    · fin_cases k <;> exact aemeasurable_const
  have hW_ae : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ W N ω) atTop (𝓝 c) := by
    rw [tendstoAE_iff] at hNinv hcross
    filter_upwards [hNinv, hcross] with ω hωG hωC
    refine ((PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).continuousAt.tendsto).comp
      (tendsto_pi_nhds.mpr fun idx ↦ ?_)
    rcases idx with ⟨i, j⟩ | i | k
    · exact ((Continuous.matrix_elem continuous_id i j).tendsto _).comp hωG
    · exact (continuous_apply i).continuousAt.tendsto.comp hωC
    · fin_cases k
      · exact tendsto_nat_div_sub n
      · exact tendsto_sqrt_mul_div_sub n σ_sq
  let B_vec (N : ℕ) (ω : Ω) : E := buildingBlockVec
    (Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω) - S₀),
     Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ((M N ω)ᵀ *ᵥ firNoiseVec N v ω)),
     Real.sqrt (N : ℝ) * (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq))
  let g : E × E' → E := fun zw ↦ buildingBlockVec
    (-(Matrix.of (fun i j ↦ zw.2 (Sum.inl (i, j))) * (buildingBlockTuple zw.1).1 * S₀⁻¹),
     Matrix.of (fun i j ↦ zw.2 (Sum.inl (i, j))) *ᵥ (buildingBlockTuple zw.1).2.1,
     zw.2 (Sum.inr (Sum.inr 0)) * (buildingBlockTuple zw.1).2.2 -
       zw.2 (Sum.inr (Sum.inr 0)) * dotProduct
         (Matrix.of (fun i j ↦ zw.2 (Sum.inl (i, j))) *ᵥ (buildingBlockTuple zw.1).2.1)
         (fun i ↦ zw.2 (Sum.inr (Sum.inl i))) +
       zw.2 (Sum.inr (Sum.inr 1)))
  have hg_cont : Continuous g := by
    have hB_c : Continuous (fun zw : E × E' ↦ buildingBlockTuple zw.1) := by
      have heq : (fun zw : E × E' ↦ buildingBlockTuple zw.1) =
          fun zw ↦ (buildingBlockEquiv n).symm zw.1 :=
        funext fun zw ↦ (buildingBlockEquiv_symm_apply n zw.1).symm
      rw [heq]; exact (buildingBlockEquiv n).symm.continuous.comp continuous_fst
    have hΓ_c : Continuous (fun zw : E × E' ↦ (buildingBlockTuple zw.1).1) :=
      continuous_fst.comp hB_c
    have hυ_c : Continuous (fun zw : E × E' ↦ (buildingBlockTuple zw.1).2.1) :=
      continuous_fst.comp (continuous_snd.comp hB_c)
    have hρ_c : Continuous (fun zw : E × E' ↦ (buildingBlockTuple zw.1).2.2) :=
      continuous_snd.comp (continuous_snd.comp hB_c)
    have hG_c : Continuous (fun zw : E × E' ↦ Matrix.of fun i j ↦ zw.2 (Sum.inl (i, j))) :=
      continuous_matrixOf.mpr (continuous_pi fun i ↦ continuous_pi fun j ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (i, j))).continuous.comp continuous_snd))
    have hC_c : Continuous (fun zw : E × E' ↦ fun i : Fin n ↦ zw.2 (Sum.inr (Sum.inl i))) :=
      continuous_pi fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl i))).continuous.comp continuous_snd
    have hr_c : Continuous (fun zw : E × E' ↦ zw.2 (Sum.inr (Sum.inr 0))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr 0))).continuous.comp continuous_snd
    have hδ_c : Continuous (fun zw : E × E' ↦ zw.2 (Sum.inr (Sum.inr 1))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inr 1))).continuous.comp continuous_snd
    have hmv_c : Continuous (fun zw : E × E' ↦
        Matrix.of (fun r s ↦ zw.2 (Sum.inl (r, s))) *ᵥ (buildingBlockTuple zw.1).2.1) :=
      continuous_pi fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_sum_univ fun k ↦
          (Continuous.matrix_elem hG_c i k).mul ((continuous_apply k).comp hυ_c)
    have hdot_c : Continuous (fun zw : E × E' ↦
        dotProduct (Matrix.of (fun r s ↦ zw.2 (Sum.inl (r, s))) *ᵥ
          (buildingBlockTuple zw.1).2.1) (fun k ↦ zw.2 (Sum.inr (Sum.inl k)))) := by
      simp only [dotProduct]
      exact continuous_sum_univ fun k ↦
        ((continuous_apply k).comp hmv_c).mul ((continuous_apply k).comp hC_c)
    have h1_c : Continuous (fun zw : E × E' ↦
        -(Matrix.of (fun r s ↦ zw.2 (Sum.inl (r, s))) *
          (buildingBlockTuple zw.1).1 * S₀⁻¹)) :=
      ((hG_c.mul hΓ_c).mul continuous_const).neg
    have h3_c : Continuous (fun zw : E × E' ↦ zw.2 (Sum.inr (Sum.inr 0)) *
        (buildingBlockTuple zw.1).2.2 - zw.2 (Sum.inr (Sum.inr 0)) * dotProduct
          (Matrix.of (fun r s ↦ zw.2 (Sum.inl (r, s))) *ᵥ (buildingBlockTuple zw.1).2.1)
          (fun k ↦ zw.2 (Sum.inr (Sum.inl k))) + zw.2 (Sum.inr (Sum.inr 1))) :=
      ((hr_c.mul hρ_c).sub (hr_c.mul hdot_c)).add hδ_c
    have htup_c := h1_c.prodMk (hmv_c.prodMk h3_c)
    simpa only [Function.comp_def, buildingBlockEquiv_apply] using
      (buildingBlockEquiv n).continuous.comp htup_c
  have hslut := hblocks.continuous_comp_prodMk_of_tendsto_measure_dist_ge hg_cont hW_meas
    (fun _ hε ↦ tendsto_measureReal_dist_ge_of_tendsto_ae hW_meas hW_ae hε)
  let T_N (N : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ :=
    (Real.sqrt (N : ℝ) • ((N : ℝ) • ((M N ω)ᵀ * M N ω)⁻¹ - S₀⁻¹),
     Real.sqrt (N : ℝ) • (lsEstimator (M N ω) (M N ω *ᵥ θ₀ + firNoiseVec N v ω) - θ₀),
     Real.sqrt (N : ℝ) * (lsNoiseVarEstimator (M N ω)
       (M N ω *ᵥ θ₀ + firNoiseVec N v ω) - σ_sq))
  let T_vec (N : ℕ) (ω : Ω) : E := buildingBlockVec (T_N N ω)
  have hT_meas (N : ℕ) : AEMeasurable (T_vec N) P := by
    have hY_meas : AEMeasurable (fun ω ↦ M N ω *ᵥ θ₀ + firNoiseVec N v ω) P :=
      (measurable_matrix_mulVec_ls.comp_aemeasurable
        ((hM_meas N).prodMk aemeasurable_const)).add (hv_meas N)
    have hT1 : AEMeasurable (fun ω ↦ (T_N N ω).1) P :=
      ((continuous_id.sub continuous_const).measurable.comp_aemeasurable
        (hG_meas N)).const_smul (Real.sqrt (N : ℝ))
    have hT2 : AEMeasurable (fun ω ↦ (T_N N ω).2.1) P :=
      ((aemeasurable_lsEstimator (hM_meas N) hY_meas).sub
        (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ θ₀) P)).const_smul (Real.sqrt (N : ℝ))
    have hT3 : AEMeasurable (fun ω ↦ (T_N N ω).2.2) P :=
      ((aemeasurable_lsNoiseVarEstimator (hM_meas N) hY_meas).sub
        (aemeasurable_const : AEMeasurable (fun _ : Ω ↦ σ_sq) P)).const_mul (Real.sqrt (N : ℝ))
    simpa only [Function.comp_def, buildingBlockEquiv_apply] using
      (buildingBlockEquiv n).continuous.measurable.comp_aemeasurable (hT1.prodMk (hT2.prodMk hT3))
  have hS₀_unit : IsUnit S₀.det := isUnit_iff_ne_zero.mpr hS₀_pos.det_pos.ne'
  have hT_eq : ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, T_vec N ω = g (B_vec N ω, W N ω) := by
    filter_upwards [hunit] with ω hω
    filter_upwards [hω, eventually_ge_atTop (n + 1)] with N hGram hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNn : (N : ℝ) - (n : ℝ) ≠ 0 := by
      have hlt : (n : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : n < N)
      linarith
    have hinv_A : ((N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω))⁻¹ = G_N N ω := by
      let : Invertible ((N : ℝ)⁻¹ : ℝ) := invertibleOfNonzero (inv_ne_zero hN0)
      rw [Matrix.inv_smul ((M N ω)ᵀ * M N ω) (N : ℝ)⁻¹ hGram]
      simp [G_N, invOf_eq_inv]
    have hA_unit : IsUnit (((N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω)).det) := by
      rw [Matrix.det_smul]
      exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hN0)).pow _).mul hGram
    have h1 : Real.sqrt (N : ℝ) • (G_N N ω - S₀⁻¹) =
        -(G_N N ω * (Real.sqrt (N : ℝ) • ((N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω) - S₀)) * S₀⁻¹) := by
      have hres := matrix_inv_sub_inv hS₀_unit hA_unit
      rw [hinv_A] at hres
      rw [hres, show S₀ - (N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω) =
          -((N : ℝ)⁻¹ • ((M N ω)ᵀ * M N ω) - S₀) by abel,
        Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_smul]
      simp only [Matrix.smul_mul]
    have h2 : Real.sqrt (N : ℝ) • (lsEstimator (M N ω) (M N ω *ᵥ θ₀ + firNoiseVec N v ω) - θ₀) =
        G_N N ω *ᵥ (Real.sqrt (N : ℝ) • C_N N ω) := by
      rw [lsEstimator_sub_true_eq (M N ω) θ₀ (firNoiseVec N v ω) hGram]
      dsimp only [G_N, C_N]
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul]
      congr 1; field_simp [hN0]
    have h3 : Real.sqrt (N : ℝ) * (lsNoiseVarEstimator (M N ω)
          (M N ω *ᵥ θ₀ + firNoiseVec N v ω) - σ_sq) =
        r_N N * (Real.sqrt (N : ℝ) *
            (dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq)) -
          r_N N * dotProduct (G_N N ω *ᵥ (Real.sqrt (N : ℝ) • C_N N ω)) (C_N N ω) + δ_N N := by
      rw [lsNoiseVarEstimator_def, olsObjective_lsEstimator_eq_sub_dotProduct (M N ω) θ₀
        (firNoiseVec N v ω) hGram, ← h2]
      have hdot : dotProduct (Real.sqrt (N : ℝ) • (lsEstimator (M N ω)
            (M N ω *ᵥ θ₀ + firNoiseVec N v ω) - θ₀)) (C_N N ω) =
          (Real.sqrt (N : ℝ) / (N : ℝ)) * dotProduct (lsEstimator (M N ω)
            (M N ω *ᵥ θ₀ + firNoiseVec N v ω) - θ₀) ((M N ω)ᵀ *ᵥ firNoiseVec N v ω) := by
        dsimp only [C_N]; rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [hdot]; dsimp only [r_N, δ_N]; field_simp [hN0, hNn]; ring
    change buildingBlockVec (T_N N ω) = g (B_vec N ω, W N ω)
    dsimp only [g]
    congr 1
    simp only [B_vec, buildingBlockTuple_buildingBlockVec]
    have hG_W : (Matrix.of fun i j : Fin n ↦ W N ω (Sum.inl (i, j))) = G_N N ω := by
      ext i j; simp [W]
    have hC_W : (fun i : Fin n ↦ W N ω (Sum.inr (Sum.inl i))) = C_N N ω := by
      ext i; simp [W]
    have hr_W : W N ω (Sum.inr (Sum.inr 0)) = r_N N := by simp [W]
    have hδ_W : W N ω (Sum.inr (Sum.inr 1)) = δ_N N := by simp [W]
    rw [hG_W, hC_W, hr_W, hδ_W]
    ext
    · exact congrFun (congrFun h1 _) _
    · exact congrFun h2 _
    · exact h3
  have hT_vec : TendstoInDistribution T_vec atTop (fun ω' ↦ g (Z ω', c)) (fun _ ↦ P) P' :=
    hslut.congr_ae_eventually_eq hT_meas hT_eq
  have hcomp := hT_vec.continuous_comp (buildingBlockEquiv n).symm.continuous
  refine hcomp.congr (fun _ ↦ .of_forall fun ω ↦ by
    simp only [Function.comp_def, T_vec, buildingBlockEquiv_symm_apply,
      buildingBlockTuple_buildingBlockVec]; rfl) (.of_forall fun ω' ↦ ?_)
  simp only [Function.comp_def, g, buildingBlockEquiv_symm_apply,
    buildingBlockTuple_buildingBlockVec]
  have hG_c : (Matrix.of fun i j : Fin n ↦ c (Sum.inl (i, j))) = S₀⁻¹ := by
    ext i j; simp [c]
  have hC_c : (fun i : Fin n ↦ c (Sum.inr (Sum.inl i))) = 0 := by
    ext i; simp [c]
  have hr_c : c (Sum.inr (Sum.inr 0)) = 1 := by simp [c]
  have hδ_c : c (Sum.inr (Sum.inr 1)) = 0 := by simp [c]
  rw [hG_c, hC_c, hr_c, hδ_c]
  simp

/-- **Joint distributional convergence of OLS quantities (stationary design, Theorem 2
eq. (17))**: for any $Z \sim \mathcal{N}(0, Q_s)$ and $(\Gamma, \upsilon, \rho) =
\mathrm{buildingBlockTuple}(Z)$,
$$\left(\sqrt{N}\left(N(\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}})^{-1} - \Sigma^{-1}\right),\;
\sqrt{N}(\hat{\theta}_{\mathrm{stat}}^{\mathrm{LS}} - \theta_0),\;
\sqrt{N}(\widehat{\sigma_{\mathrm{stat}}^2} - \sigma^2)\right)
\xrightarrow{d} \left(-\Sigma^{-1} \Gamma \Sigma^{-1},\; \Sigma^{-1} \upsilon,\; \rho\right).$$ -/
theorem tendstoInDistribution_stationary_lsEstimator_tuple {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq
      ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦
      (Real.sqrt (N : ℝ) • ((N : ℝ) •
          ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω)⁻¹ -
          (inputCovMatrix n σ_e_sq h)⁻¹),
       Real.sqrt (N : ℝ) • (lsEstimator (stationaryDesignMatrix n N u ω)
          (stationaryOutputVec n N u v θ₀ ω) - θ₀),
       Real.sqrt (N : ℝ) * (lsNoiseVarEstimator (stationaryDesignMatrix n N u ω)
          (stationaryOutputVec n N u v θ₀ ω) - σ_sq)))
      atTop (fun ω' ↦ let B := buildingBlockTuple (Z ω'); let S := inputCovMatrix n σ_e_sq h
        (-(S⁻¹ * B.1 * S⁻¹), S⁻¹ *ᵥ B.2.1, B.2.2)) (fun _ ↦ P) P' := by
  simpa only [stationaryOutputVec_def] using
    tendstoInDistribution_lsEstimator_tuple_of_blocks (fun N ω ↦ stationaryDesignMatrix n N u ω)
      v θ₀ (fun _ ↦ aemeasurable_stationaryDesignMatrix hu)
      (fun _ ↦ aemeasurable_firNoiseVec hv) hu.posDef_cov (eventually_isUnit_det_stationaryGram hu)
      (tendstoAE_N_mul_inv_stationaryGram hu) (tendstoAE_stationaryCross_div_N hu hv hind)
      (by simpa only [stationaryBuildingBlockSample_apply] using
        tendstoInDistribution_stationaryBuildingBlock_hasLaw hu hv hind hZ)

/-- **Joint distributional convergence of OLS quantities (pre-windowed FIR design, Theorem 2
eq. (17))**: for any $Z \sim \mathcal{N}(0, Q_s)$ and $(\Gamma, \upsilon, \rho) =
\mathrm{buildingBlockTuple}(Z)$,
$$\left(\sqrt{N}\left(N(\Phi^\top \Phi)^{-1} - \Sigma^{-1}\right),\;
\sqrt{N}(\hat{\theta}^{\mathrm{LS}} - \theta_0),\;
\sqrt{N}(\widehat{\sigma^2} - \sigma^2)\right)
\xrightarrow{d} \left(-\Sigma^{-1} \Gamma \Sigma^{-1},\; \Sigma^{-1} \upsilon,\; \rho\right).$$ -/
theorem tendstoInDistribution_lsEstimator_tuple {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P)
    {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq
      ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦
      (Real.sqrt (N : ℝ) • ((N : ℝ) • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω)⁻¹ -
          (inputCovMatrix n σ_e_sq h)⁻¹),
       Real.sqrt (N : ℝ) • (lsEstimator (firDesignMatrix n N u ω)
          (firOutputVec n N u v θ₀ ω) - θ₀),
       Real.sqrt (N : ℝ) * (lsNoiseVarEstimator (firDesignMatrix n N u ω)
          (firOutputVec n N u v θ₀ ω) - σ_sq)))
      atTop (fun ω' ↦ let B := buildingBlockTuple (Z ω'); let S := inputCovMatrix n σ_e_sq h
        (-(S⁻¹ * B.1 * S⁻¹), S⁻¹ *ᵥ B.2.1, B.2.2)) (fun _ ↦ P) P' := by
  simpa only [firOutputVec_def] using
    tendstoInDistribution_lsEstimator_tuple_of_blocks (fun N ω ↦ firDesignMatrix n N u ω)
      v θ₀ (fun _ ↦ aemeasurable_firDesignMatrix hu)
      (fun _ ↦ aemeasurable_firNoiseVec hv) hu.posDef_cov (eventually_isUnit_det_gram hu)
      (tendstoAE_N_mul_inv_gram hu) (tendstoAE_cross_div_N hu hv hind)
      (by simpa only [firBuildingBlockSample_apply] using
        tendstoInDistribution_firBuildingBlock_hasLaw hu hv hind hZ)

/-- Canonical `multivariateGaussian 0 Q_s` specialization of
`tendstoInDistribution_stationary_lsEstimator_tuple`. -/
theorem tendstoInDistribution_stationary_lsEstimator_tuple_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P) :
    TendstoInDistribution (fun (N : ℕ) ω ↦
      (Real.sqrt (N : ℝ) • ((N : ℝ) •
          ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω)⁻¹ -
          (inputCovMatrix n σ_e_sq h)⁻¹),
       Real.sqrt (N : ℝ) • (lsEstimator (stationaryDesignMatrix n N u ω)
          (stationaryOutputVec n N u v θ₀ ω) - θ₀),
       Real.sqrt (N : ℝ) * (lsNoiseVarEstimator (stationaryDesignMatrix n N u ω)
          (stationaryOutputVec n N u v θ₀ ω) - σ_sq)))
      atTop (fun z : EuclideanSpace ℝ (BuildingBlockIdx n) ↦
        let B := buildingBlockTuple z; let S := inputCovMatrix n σ_e_sq h
        (-(S⁻¹ * B.1 * S⁻¹), S⁻¹ *ᵥ B.2.1, B.2.2))
      (fun _ ↦ P) (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq
        ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h)) :=
  tendstoInDistribution_stationary_lsEstimator_tuple θ₀ hu hv hind HasLaw.id

/-- Canonical `multivariateGaussian 0 Q_s` specialization of
`tendstoInDistribution_lsEstimator_tuple`. -/
theorem tendstoInDistribution_lsEstimator_tuple_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P) :
    TendstoInDistribution (fun (N : ℕ) ω ↦
      (Real.sqrt (N : ℝ) • ((N : ℝ) • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω)⁻¹ -
          (inputCovMatrix n σ_e_sq h)⁻¹),
       Real.sqrt (N : ℝ) • (lsEstimator (firDesignMatrix n N u ω)
          (firOutputVec n N u v θ₀ ω) - θ₀),
       Real.sqrt (N : ℝ) * (lsNoiseVarEstimator (firDesignMatrix n N u ω)
          (firOutputVec n N u v θ₀ ω) - σ_sq)))
      atTop (fun z : EuclideanSpace ℝ (BuildingBlockIdx n) ↦
        let B := buildingBlockTuple z; let S := inputCovMatrix n σ_e_sq h
        (-(S⁻¹ * B.1 * S⁻¹), S⁻¹ *ᵥ B.2.1, B.2.2))
      (fun _ ↦ P) (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq
        ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h)) :=
  tendstoInDistribution_lsEstimator_tuple θ₀ hu hv hind HasLaw.id

end TheoremTwoDistribution

/-! ### 2. Theorem 3 Eqs. (18a)–(18g): Boundedness in Probability -/

section TheoremThreeBoundednessInProbability

open scoped Matrix.Norms.Frobenius

private lemma norm_toLp_matrix_eq_frobenius {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ‖WithLp.toLp 2 (fun p : Fin n × Fin n ↦ M p.1 p.2)‖ = ‖M‖ := by
  rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Fintype.sum_prod_type']
  simp [Real.norm_eq_abs, Real.sqrt_eq_rpow]

private lemma isBigOP_matrix_of_euclidean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ξ : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {a : ℕ → ℝ}
    (h : IsBigOP (fun N ω ↦ WithLp.toLp 2 (fun p : Fin n × Fin n ↦ ξ N ω p.1 p.2)) a P) :
    IsBigOP ξ a P := by
  rw [isBigOP_iff] at h ⊢
  intro ε hε
  obtain ⟨L, hL, hsup⟩ := h ε hε
  refine ⟨L, hL, ?_⟩
  have himg : ((fun N : ℕ ↦ P.real {ω | L < ‖(a N)⁻¹ • ξ N ω‖}) '' Ici 1) =
      ((fun N : ℕ ↦ P.real {ω | L <
        ‖(a N)⁻¹ • WithLp.toLp 2 (fun p : Fin n × Fin n ↦ ξ N ω p.1 p.2)‖}) '' Ici 1) := by
    refine Set.image_congr fun N _ ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
    have heq : WithLp.toLp 2 (fun p : Fin n × Fin n ↦ ((a N)⁻¹ • ξ N ω) p.1 p.2) =
        (a N)⁻¹ • WithLp.toLp 2 (fun p : Fin n × Fin n ↦ ξ N ω p.1 p.2) := by
      ext ⟨i, j⟩; rfl
    simp only [Set.mem_ofPred_eq, ← heq, norm_toLp_matrix_eq_frobenius]
  rwa [himg]

private lemma isBigOP_matrix_of_tendstoAE_smul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {ξ : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {a : ℕ → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hξ : ∀ N ≥ 1, AEMeasurable (ξ N) P)
    (hae : TendstoAE (fun (N : ℕ) ω ↦ (a N)⁻¹ • ξ N ω) (fun _ ↦ C) P) :
    IsBigOP ξ a P := by
  let vec : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n × Fin n) :=
    fun M ↦ WithLp.toLp 2 fun p ↦ M p.1 p.2
  have hvec_cont : Continuous vec := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
    Continuous.matrix_elem continuous_id p.1 p.2)
  exact isBigOP_matrix_of_euclidean <| isBigOP_of_tendstoAE_smul
    (fun N hN ↦ hvec_cont.measurable.comp_aemeasurable (hξ N hN)) aemeasurable_const
    ((tendstoAE_comp_of_continuousOn_ae (D := Set.univ) (fun _ _ ↦ hvec_cont.continuousAt)
      (by simp) hae).congr_eventually (ae_of_all _ fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      EventuallyEq.rfl)

/-- Boundedness in probability $\Phi^\top \Phi = O_p(N)$ (pre-windowed FIR design, Theorem 3
eq. (18a)). -/
theorem isBigOP_gram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    IsBigOP (fun (N : ℕ) ω ↦ (firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω)
      (fun N : ℕ ↦ (N : ℝ)) P := by
  refine isBigOP_matrix_of_tendstoAE_smul (fun N _ ↦ ?_) (tendstoAE_gram_div_N hu)
  exact TauCeti.measurable_matrix_mul.comp_aemeasurable
    (((Continuous.matrix_transpose continuous_id).measurable.comp_aemeasurable
      (aemeasurable_firDesignMatrix hu)).prodMk (aemeasurable_firDesignMatrix hu))

/-- Boundedness in probability $\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}} = O_p(N)$
(stationary FIR design, Theorem 3 eq. (18a)). -/
theorem isBigOP_stationaryGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u : ℤ → Ω → ℝ} {σ_e_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) :
    IsBigOP (fun (N : ℕ) ω ↦ (stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω)
      (fun N : ℕ ↦ (N : ℝ)) P := by
  refine isBigOP_matrix_of_tendstoAE_smul (fun N _ ↦ ?_) (tendstoAE_stationaryGram_div_N hu)
  exact TauCeti.measurable_matrix_mul.comp_aemeasurable
    (((Continuous.matrix_transpose continuous_id).measurable.comp_aemeasurable
      (aemeasurable_stationaryDesignMatrix hu)).prodMk (aemeasurable_stationaryDesignMatrix hu))

/-- Boundedness in probability $V^\top V = O_p(N)$ (Theorem 3 eq. (18b)). -/
theorem isBigOP_noise_dot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {v : ℤ → Ω → ℝ} {σ_sq : ℝ} (hv : IsFIRNoiseProcess v σ_sq P) :
    IsBigOP (fun (N : ℕ) ω ↦ dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω))
      (fun N : ℕ ↦ (N : ℝ)) P := by
  refine isBigOP_of_tendstoAE_smul (fun N _ ↦ ?_) aemeasurable_const
    ((tendstoAE_noise_sq_div_N hv).congr_eventually (ae_of_all _ fun _ ↦ Eventually.of_forall
      fun N ↦ by rw [smul_eq_mul, inv_mul_eq_div]) EventuallyEq.rfl)
  have hdot : Measurable (fun x : Fin N → ℝ ↦ dotProduct x x) := by
    simp only [dotProduct]; exact Finset.measurable_sum Finset.univ fun t _ ↦
      (measurable_pi_apply t).mul (measurable_pi_apply t)
  exact hdot.comp_aemeasurable (aemeasurable_firNoiseVec hv)

/-- Boundedness in probability $\Phi^\top \Phi / N - \Sigma = O_p(1 / \sqrt{N})$
(pre-windowed FIR design, Theorem 3 eq. (18c)). -/
theorem isBigOP_gram_div_N_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    IsBigOP (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) -
        inputCovMatrix n σ_e_sq h)
      (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P := by
  have hcont : Continuous (fun x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ ↦
      WithLp.toLp 2 fun p : Fin n × Fin n ↦ x.1 p.1 p.2) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
      Continuous.matrix_elem continuous_fst p.1 p.2)
  have hcomp :=
    (tendstoInDistribution_firBuildingBlockTuple hu hv hind HasLaw.id).continuous_comp hcont
  refine isBigOP_matrix_of_euclidean (isBigOP_of_tendstoInDistribution_smul (hcomp.congr
    (fun N ↦ .of_forall fun ω ↦ by
      ext ⟨i, j⟩; simp [firBuildingBlockSample_apply])
    (.of_forall fun _ ↦ rfl)))

/-- Boundedness in probability $\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}} / N - \Sigma =
O_p(1 / \sqrt{N})$ (stationary FIR design, Theorem 3 eq. (18c)). -/
theorem isBigOP_stationaryGram_div_N_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    IsBigOP (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ •
        ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
        inputCovMatrix n σ_e_sq h)
      (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P := by
  have hcont : Continuous (fun x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ ↦
      WithLp.toLp 2 fun p : Fin n × Fin n ↦ x.1 p.1 p.2) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
      Continuous.matrix_elem continuous_fst p.1 p.2)
  have hcomp :=
    (tendstoInDistribution_stationaryBuildingBlockTuple hu hv hind HasLaw.id).continuous_comp hcont
  refine isBigOP_matrix_of_euclidean (isBigOP_of_tendstoInDistribution_smul (hcomp.congr
    (fun N ↦ .of_forall fun ω ↦ by
      ext ⟨i, j⟩; simp [stationaryBuildingBlockSample_apply])
    (.of_forall fun _ ↦ rfl)))

/-- Boundedness in probability $\Phi^\top V / N = O_p(1 / \sqrt{N})$ (pre-windowed FIR design,
Theorem 3 eq. (18d)). -/
theorem isBigOP_cross_div_N {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    IsBigOP (fun (N : ℕ) ω ↦ WithLp.toLp 2
        ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)))
      (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P := by
  have hcont : Continuous
      (fun x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ ↦ WithLp.toLp 2 x.2.1) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_fst.comp continuous_snd)
  have hcomp :=
    (tendstoInDistribution_firBuildingBlockTuple hu hv hind HasLaw.id).continuous_comp hcont
  refine isBigOP_of_tendstoInDistribution_smul (hcomp.congr
    (fun N ↦ .of_forall fun ω ↦ by simp) (.of_forall fun _ ↦ rfl))

/-- Boundedness in probability $\Phi_{\mathrm{stat}}^\top V / N = O_p(1 / \sqrt{N})$
(stationary FIR design, Theorem 3 eq. (18d)). -/
theorem isBigOP_stationaryCross_div_N {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    IsBigOP (fun (N : ℕ) ω ↦ WithLp.toLp 2
        ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)))
      (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P := by
  have hcont : Continuous
      (fun x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ ↦ WithLp.toLp 2 x.2.1) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_fst.comp continuous_snd)
  have hcomp :=
    (tendstoInDistribution_stationaryBuildingBlockTuple hu hv hind HasLaw.id).continuous_comp
      hcont
  refine isBigOP_of_tendstoInDistribution_smul (hcomp.congr
    (fun N ↦ .of_forall fun ω ↦ by simp) (.of_forall fun _ ↦ rfl))

/-- Boundedness in probability $V^\top V / N - \sigma^2 = O_p(1 / \sqrt{N})$ (Theorem 3
eq. (18e)). -/
theorem isBigOP_noise_sq_div_N_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    IsBigOP (fun (N : ℕ) ω ↦ dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq)
      (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P := by
  have hcont : Continuous (fun x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ ↦ x.2.2) :=
    continuous_snd.comp continuous_snd
  have hcomp :=
    (tendstoInDistribution_stationaryBuildingBlockTuple hu hv hind HasLaw.id).continuous_comp hcont
  refine isBigOP_of_tendstoInDistribution_smul (hcomp.congr
    (fun N ↦ .of_forall fun ω ↦ by simp [smul_eq_mul]) (.of_forall fun _ ↦ rfl))

/-- Boundedness in probability $\hat{\theta}^{\mathrm{LS}} - \theta_0 = O_p(1 / \sqrt{N})$
(pre-windowed FIR design, Theorem 3 eq. (18f)). -/
theorem isBigOP_lsEstimator_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    IsBigOP (fun (N : ℕ) ω ↦ WithLp.toLp 2
        (lsEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) - θ₀))
      (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P := by
  have hcont : Continuous
      (fun x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ ↦ WithLp.toLp 2 x.2.1) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_fst.comp continuous_snd)
  have hcomp := (tendstoInDistribution_lsEstimator_tuple_gaussian θ₀ hu hv hind).continuous_comp
    hcont
  refine isBigOP_of_tendstoInDistribution_smul (hcomp.congr
    (fun N ↦ .of_forall fun ω ↦ by simp) (.of_forall fun _ ↦ rfl))

/-- Boundedness in probability $\hat{\theta}_{\mathrm{stat}}^{\mathrm{LS}} - \theta_0 =
O_p(1 / \sqrt{N})$ (stationary FIR design, Theorem 3 eq. (18f)). -/
theorem isBigOP_stationary_lsEstimator_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    IsBigOP (fun (N : ℕ) ω ↦ WithLp.toLp 2
        (lsEstimator (stationaryDesignMatrix n N u ω) (stationaryOutputVec n N u v θ₀ ω) - θ₀))
      (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P := by
  have hcont : Continuous
      (fun x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ ↦ WithLp.toLp 2 x.2.1) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_fst.comp continuous_snd)
  have hcomp :=
    (tendstoInDistribution_stationary_lsEstimator_tuple_gaussian θ₀ hu hv hind).continuous_comp
      hcont
  refine isBigOP_of_tendstoInDistribution_smul (hcomp.congr
    (fun N ↦ .of_forall fun ω ↦ by simp) (.of_forall fun _ ↦ rfl))

/-- Boundedness in probability $\widehat{\sigma^2} - \sigma^2 = O_p(1 / \sqrt{N})$
(pre-windowed FIR design, Theorem 3 eq. (18g)). -/
theorem isBigOP_lsNoiseVarEstimator_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    IsBigOP (fun (N : ℕ) ω ↦
        lsNoiseVarEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) - σ_sq)
      (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P := by
  have hcont : Continuous (fun x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ ↦ x.2.2) :=
    continuous_snd.comp continuous_snd
  have hcomp := (tendstoInDistribution_lsEstimator_tuple_gaussian θ₀ hu hv hind).continuous_comp
    hcont
  refine isBigOP_of_tendstoInDistribution_smul (hcomp.congr
    (fun N ↦ .of_forall fun ω ↦ by simp [smul_eq_mul]) (.of_forall fun _ ↦ rfl))

/-- Boundedness in probability $\widehat{\sigma_{\mathrm{stat}}^2} - \sigma^2 =
O_p(1 / \sqrt{N})$ (stationary FIR design, Theorem 3 eq. (18g)). -/
theorem isBigOP_stationary_lsNoiseVarEstimator_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    IsBigOP (fun (N : ℕ) ω ↦ lsNoiseVarEstimator (stationaryDesignMatrix n N u ω)
        (stationaryOutputVec n N u v θ₀ ω) - σ_sq)
      (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P := by
  have hcont : Continuous (fun x : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ ↦ x.2.2) :=
    continuous_snd.comp continuous_snd
  have hcomp :=
    (tendstoInDistribution_stationary_lsEstimator_tuple_gaussian θ₀ hu hv hind).continuous_comp
      hcont
  refine isBigOP_of_tendstoInDistribution_smul (hcomp.congr
    (fun N ↦ .of_forall fun ω ↦ by simp [smul_eq_mul]) (.of_forall fun _ ↦ rfl))

/-- **Theorem 3 (eqs. (18a)–(18g), pre-windowed FIR design)**: full bundle of all seven
boundedness-in-probability rates under Assumptions 1–3. -/
theorem lsEstimator_bounded_in_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) :
    IsBigOP (fun (N : ℕ) ω ↦ (firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω)
        (fun N : ℕ ↦ (N : ℝ)) P ∧
      IsBigOP (fun (N : ℕ) ω ↦ dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω))
        (fun N : ℕ ↦ (N : ℝ)) P ∧
      IsBigOP (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ •
          ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω) - inputCovMatrix n σ_e_sq h)
        (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P ∧
      IsBigOP (fun (N : ℕ) ω ↦ WithLp.toLp 2
          ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)))
        (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P ∧
      IsBigOP (fun (N : ℕ) ω ↦
          dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq)
        (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P ∧
      IsBigOP (fun (N : ℕ) ω ↦ WithLp.toLp 2
          (lsEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) - θ₀))
        (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P ∧
      IsBigOP (fun (N : ℕ) ω ↦
          lsNoiseVarEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) - σ_sq)
        (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P :=
  ⟨isBigOP_gram hu, isBigOP_noise_dot hv, isBigOP_gram_div_N_sub hu hv hind,
   isBigOP_cross_div_N hu hv hind, isBigOP_noise_sq_div_N_sub hu hv hind,
   isBigOP_lsEstimator_sub θ₀ hu hv hind, isBigOP_lsNoiseVarEstimator_sub θ₀ hu hv hind⟩

/-- **Theorem 3 (eqs. (18a)–(18g), stationary FIR design)**: full bundle of all seven
boundedness-in-probability rates under Assumptions 1–3. -/
theorem stationary_lsEstimator_bounded_in_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (θ₀ : Fin n → ℝ) (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P) :
    IsBigOP (fun (N : ℕ) ω ↦ (stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω)
        (fun N : ℕ ↦ (N : ℝ)) P ∧
      IsBigOP (fun (N : ℕ) ω ↦ dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω))
        (fun N : ℕ ↦ (N : ℝ)) P ∧
      IsBigOP (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ •
          ((stationaryDesignMatrix n N u ω)ᵀ * stationaryDesignMatrix n N u ω) -
          inputCovMatrix n σ_e_sq h)
        (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P ∧
      IsBigOP (fun (N : ℕ) ω ↦ WithLp.toLp 2
          ((N : ℝ)⁻¹ • ((stationaryDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω)))
        (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P ∧
      IsBigOP (fun (N : ℕ) ω ↦
          dotProduct (firNoiseVec N v ω) (firNoiseVec N v ω) / (N : ℝ) - σ_sq)
        (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P ∧
      IsBigOP (fun (N : ℕ) ω ↦ WithLp.toLp 2 (lsEstimator (stationaryDesignMatrix n N u ω)
          (stationaryOutputVec n N u v θ₀ ω) - θ₀))
        (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P ∧
      IsBigOP (fun (N : ℕ) ω ↦ lsNoiseVarEstimator (stationaryDesignMatrix n N u ω)
          (stationaryOutputVec n N u v θ₀ ω) - σ_sq)
        (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P :=
  ⟨isBigOP_stationaryGram hu, isBigOP_noise_dot hv,
   isBigOP_stationaryGram_div_N_sub hu hv hind,
   isBigOP_stationaryCross_div_N hu hv hind, isBigOP_noise_sq_div_N_sub hu hv hind,
   isBigOP_stationary_lsEstimator_sub θ₀ hu hv hind,
   isBigOP_stationary_lsNoiseVarEstimator_sub θ₀ hu hv hind⟩

end TheoremThreeBoundednessInProbability

/-! ### 3. Joint Non-Degenerate Geometric-Filter FIR Asymptotics Witnesses -/

section JointGeometricFIRAsymptoticsWitnesses

open scoped Matrix.Norms.Frobenius

/-- **Non-degenerate Rademacher geometric-filter witness instantiating Theorems 1–7 jointly**:
for every model order `n : ℕ` and true FIR parameter `θ₀ : Fin n → ℝ`, there exists a probability
space carrying unit-Rademacher innovations `e`, causal geometric-filtered input `u` with filter
`h(k) = (1 / 2)^k` (`Σ_{0, 1} = 2 / 3 ≠ 0` when `2 ≤ n`), and independent unit-Rademacher noise `v`
jointly satisfying Theorems 1–7 under standard Lean axioms. -/
theorem exists_rademacher_geometric_fir_asymptotics_witness (n : ℕ) (θ₀ : Fin n → ℝ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (h : ℕ → ℝ) (e u v : ℤ → Ω → ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      (∀ k : ℕ, h k = (1 / 2 : ℝ) ^ k) ∧
      @IsFIRInputProcess Ω mΩ n h e u 1 P ∧
      @IsFIRNoiseProcess Ω mΩ v 1 P ∧
      @IsIndependentFIRInputNoise Ω mΩ n u v P ∧
      @HasBoundedEighthMoments Ω mΩ e v P ∧
      @HasBoundedSixteenthMoments Ω mΩ e v P ∧
      (∀ t : ℤ, @HasLaw Ω ℝ mΩ _ (e t) TauCeti.Probability.rademacherMeasure P) ∧
      (∀ t : ℤ, @HasLaw Ω ℝ mΩ _ (v t) TauCeti.Probability.rademacherMeasure P) ∧
      (∀ hn : 2 ≤ n, inputCovMatrix n 1 h ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0) ∧
      (TendstoAE (fun (N : ℕ) ω ↦
          (N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω))
        (fun _ ↦ inputCovMatrix n 1 h) P) ∧
      (TendstoAE (fun (N : ℕ) ω ↦
          lsEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω))
        (fun _ ↦ θ₀) P) ∧
      (TendstoAE (fun (N : ℕ) ω ↦
          lsNoiseVarEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω))
        (fun _ ↦ 1) P) ∧
      (IsBigOP (fun (N : ℕ) ω ↦ WithLp.toLp 2
          (lsEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) - θ₀))
        (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P) ∧
      (∃ M > 0, ∀ N : ℕ, 1 ≤ N → ∫ ω, ‖WithLp.toLp 2
          ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω))‖ ^ 4 ∂P ≤
        (1 / (N : ℝ) ^ 2) * M) ∧
      (TendstoAE (fun (N : ℕ) ω ↦
          (rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) 1)⁻¹)
        (fun _ ↦ 1) P) := by
  obtain ⟨Ω, mΩ, P, h, e, u, v, hP, hh, hu, hv, hind, h8, h16, he_law, hv_law, hnd⟩ :=
    exists_rademacher_geometric_fir_witness n
  refine ⟨Ω, mΩ, P, h, e, u, v, hP, hh, hu, hv, hind, h8, h16, he_law, hv_law, hnd,
    tendstoAE_gram_div_N hu, tendstoAE_lsEstimator θ₀ hu hv hind,
    tendstoAE_lsNoiseVarEstimator θ₀ hu hv hind, isBigOP_lsEstimator_sub θ₀ hu hv hind,
    exists_fourthMoment_cross_div_N_bound hu hv hind, ?_⟩
  simpa only [inv_one] using tendstoAE_rlsHatS_inv θ₀ hu hv hind Matrix.PosDef.one

/-- **Non-degenerate Gaussian geometric-filter witness instantiating Theorems 1–7 jointly**:
for every model order `n : ℕ` and true FIR parameter `θ₀ : Fin n → ℝ`, there exists a probability
space carrying i.i.d. `N(0, 1)` innovations `e`, causal geometric-filtered input `u` with filter
`h(k) = (1 / 2)^k` (`Σ_{0, 1} = 2 / 3 ≠ 0` when `2 ≤ n`), and independent i.i.d. `N(0, 1)`
noise `v` jointly satisfying Theorems 1–7 under standard Lean axioms. -/
theorem exists_gaussian_geometric_fir_asymptotics_witness (n : ℕ) (θ₀ : Fin n → ℝ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (h : ℕ → ℝ) (e u v : ℤ → Ω → ℝ),
      @IsProbabilityMeasure Ω mΩ P ∧
      (∀ k : ℕ, h k = (1 / 2 : ℝ) ^ k) ∧
      @IsFIRInputProcess Ω mΩ n h e u 1 P ∧
      @IsFIRNoiseProcess Ω mΩ v 1 P ∧
      @IsIndependentFIRInputNoise Ω mΩ n u v P ∧
      @HasBoundedEighthMoments Ω mΩ e v P ∧
      @HasBoundedSixteenthMoments Ω mΩ e v P ∧
      (∀ t : ℤ, @HasLaw Ω ℝ mΩ _ (e t) (gaussianReal 0 1) P) ∧
      (∀ t : ℤ, @HasLaw Ω ℝ mΩ _ (v t) (gaussianReal 0 1) P) ∧
      (∀ hn : 2 ≤ n, inputCovMatrix n 1 h ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0) ∧
      (TendstoAE (fun (N : ℕ) ω ↦
          (N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ * firDesignMatrix n N u ω))
        (fun _ ↦ inputCovMatrix n 1 h) P) ∧
      (TendstoAE (fun (N : ℕ) ω ↦
          lsEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω))
        (fun _ ↦ θ₀) P) ∧
      (TendstoAE (fun (N : ℕ) ω ↦
          lsNoiseVarEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω))
        (fun _ ↦ 1) P) ∧
      (IsBigOP (fun (N : ℕ) ω ↦ WithLp.toLp 2
          (lsEstimator (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) - θ₀))
        (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) P) ∧
      (∃ M > 0, ∀ N : ℕ, 1 ≤ N → ∫ ω, ‖WithLp.toLp 2
          ((N : ℝ)⁻¹ • ((firDesignMatrix n N u ω)ᵀ *ᵥ firNoiseVec N v ω))‖ ^ 4 ∂P ≤
        (1 / (N : ℝ) ^ 2) * M) ∧
      (TendstoAE (fun (N : ℕ) ω ↦
          (rlsHatS (firDesignMatrix n N u ω) (firOutputVec n N u v θ₀ ω) 1)⁻¹)
        (fun _ ↦ 1) P) := by
  obtain ⟨Ω, mΩ, P, h, e, u, v, hP, hh, hu, hv, hind, h8, h16, he_law, hv_law, hnd⟩ :=
    exists_gaussian_geometric_fir_witness n
  refine ⟨Ω, mΩ, P, h, e, u, v, hP, hh, hu, hv, hind, h8, h16, he_law, hv_law, hnd,
    tendstoAE_gram_div_N hu, tendstoAE_lsEstimator θ₀ hu hv hind,
    tendstoAE_lsNoiseVarEstimator θ₀ hu hv hind, isBigOP_lsEstimator_sub θ₀ hu hv hind,
    exists_fourthMoment_cross_div_N_bound hu hv hind, ?_⟩
  simpa only [inv_one] using tendstoAE_rlsHatS_inv θ₀ hu hv hind Matrix.PosDef.one

end JointGeometricFIRAsymptoticsWitnesses

end Papers.arxiv_2112_10319.FIRLeastSquares
