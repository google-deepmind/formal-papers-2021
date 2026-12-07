module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Gallagher, Rebecca Killick, Robert
   Lund, Xueheng Shi, "Autocovariance Estimation in the Presence of Changepoints",
   arXiv:2102.10669v2, https://arxiv.org/abs/2102.10669. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10669.Asymptotics
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Repaired Asymptotic Normality for Yule–Walker Difference Estimators (Corollary 1)

This module formalizes the repaired version of Corollary 1 (``) from Section 4
of Gallagher–Killick–Lund–Shi (`arXiv:2102.10669v2`), proving that for a causal $\mathrm{AR}(p)$
process with innovation variance $\sigma^2 > 0$ contaminated by mean-shift changepoints satisfying
Assumption A.1 ($|\mu_{k+1} - \mu_k| \le B$) and repaired Assumption A.2 ($m(N)/\sqrt{N} \to 0$),
the Yule–Walker difference estimator satisfies
$$\sqrt{N}(\hat{\boldsymbol{\phi}}_N - \boldsymbol{\phi}) \xrightarrow{d}
\mathcal{N}_p\bigl(\mathbf{0}, (\mathbf{M}^{-1}\mathbf{D}\mathbf{J})\,\mathbf{W}_{p+1}\,
(\mathbf{M}^{-1}\mathbf{D}\mathbf{J})^\top\bigr),$$
where $\mathbf{D} = \text{repairedCor1D}(p, \boldsymbol{\phi})$ accounts for the dependence of
$\hat{\mathbf{M}}$ on $\hat{\boldsymbol{\rho}}_d$, and establishes nontrivial joint
changepoint-contaminated $\mathrm{AR}(1)$ and $\mathrm{AR}(2)$ asymptotic normality witnesses on
$\mathbb{Z} \to \mathrm{Bool}$. All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_10669.repairedCor1D`, `Papers.arxiv_2102_10669.repairedCor1D_def`,
  `Papers.arxiv_2102_10669.repairedCor1D_apply`, `Papers.arxiv_2102_10669.repairedCor1D_two`,
  `Papers.arxiv_2102_10669.repairedCor1D_mulVec_sub_eq`: exact linear Jacobian $\mathbf{D}$ of
  the Yule–Walker residual map $\mathbf{r}_d \mapsto \boldsymbol{\rho}_d(\mathbf{r}_d) -
  \mathbf{M}(\mathbf{r}_d)\boldsymbol{\phi}$.
- `Papers.arxiv_2102_10669.repairedCorollary1Cov`,
  `Papers.arxiv_2102_10669.repairedCorollary1Cov_def`,
  `Papers.arxiv_2102_10669.repairedCorollary1Cov_eq_conj`: repaired asymptotic covariance matrix
  $(\mathbf{M}^{-1}\mathbf{D}\mathbf{J})\,\mathbf{W}_{p+1}\,
  (\mathbf{M}^{-1}\mathbf{D}\mathbf{J})^\top$.
- `Papers.arxiv_2102_10669.repairedCorollary1`: repaired Corollary 1 (``) for
  all $\mathrm{AR}(p)$ orders $p \in \mathbb{N}$.
- `Papers.arxiv_2102_10669.exists_nontrivial_ar1_changepoint_asymptotic_witness`,
  `Papers.arxiv_2102_10669.exists_nontrivial_ar2_changepoint_asymptotic_witness`: joint
  non-vacuity witnesses for Theorem 1 and Corollary 1 on nontrivial changepoint processes.

## Source correspondence

Corresponds to `arxiv_temp.tex` (`arXiv:2102.10669v2`, Section 4):
- Lines 325–343 (`` and proof): `repairedCor1D`, `repairedCor1D_mulVec_sub_eq`,
  `repairedCorollary1Cov`, `repairedCorollary1`.

## Formalization Notes

- Corollary 1 (``, line 340) writes $\boldsymbol{\Sigma} =
  \mathbf{M}\mathbf{B}\mathbf{W}\mathbf{M}\mathbf{B}^\top$, which uses $\mathbf{M}$ instead of
  $\mathbf{M}^{-1}$, is non-conformable for $p \ge 2$, and omits the Jacobian $\mathbf{D}$ from
  the randomness of $\hat{\mathbf{M}}$ (`erratum_corollary1_p1_counterexample`,
  `erratum_corollary1_p2_jacobian_counterexample`). The repaired formula is
  $(\mathbf{M}^{-1}\mathbf{D}\mathbf{J})\,\mathbf{W}_{p+1}\,
  (\mathbf{M}^{-1}\mathbf{D}\mathbf{J})^\top$.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2102_10669

/-! ### 1. Private Probability, Continuity, and Witness Helpers -/

section PrivateHelpers

private lemma iid_isWhiteNoise_cor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0)
    (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ) :
    IsWhiteNoise Z σSq μ := by
  have hmem2 : ∀ t : ℤ, MemLp (Z t) 2 μ := fun t ↦
    ((hZ_ident t).symm.memLp_snd hZ_mem4).mono_exponent (by norm_num)
  exact ⟨hmem2, fun t ↦ (hZ_ident t).integral_eq.trans hZ_mean,
    fun t ↦ (hZ_ident t).variance_eq.trans hZ_var,
    fun t s hts ↦ (hZ_indep.indepFun hts).covariance_eq_zero (hmem2 t) (hmem2 s)⟩

private lemma tendsto_div_nat_of_div_sqrt_cor {m : ℕ → ℕ}
    (hm_sqrt : Tendsto (fun N : ℕ ↦ (m N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hprod : Tendsto (fun N : ℕ ↦ ((m N : ℝ) / Real.sqrt (N : ℝ)) * (Real.sqrt (N : ℝ))⁻¹)
      atTop (𝓝 (0 * 0)) := hm_sqrt.mul hinv
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hNpos.le, div_eq_mul_inv]

private lemma aemeasurable_sampleDiffCov_cor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ)
    {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ) (N h : ℕ) :
    AEMeasurable (fun ω ↦
      sampleDiffCov (fun t ↦ meanShiftProcess τ μSeg ε t ω) N h) μ := by
  have hX (t : ℤ) : AEMeasurable (fun ω ↦ meanShiftProcess τ μSeg ε t ω) μ := by
    simp only [meanShiftProcess_apply]
    exact aemeasurable_const.add (hε.memLp t).aestronglyMeasurable.aemeasurable
  have hd (t : ℤ) : AEMeasurable
      (fun ω ↦ diffSeries (fun s ↦ meanShiftProcess τ μSeg ε s ω) t) μ := by
    simp only [diffSeries_apply]
    exact (hX t).sub (hX (t - 1))
  have hmean : AEMeasurable
      (fun ω ↦ sampleDiffMean (fun s ↦ meanShiftProcess τ μSeg ε s ω) N) μ := by
    simp only [sampleDiffMean_def]
    exact (Finset.aemeasurable_fun_sum _ fun t _ ↦ hd t).const_mul _
  simp only [sampleDiffCov_def]
  exact (Finset.aemeasurable_fun_sum _ fun t _ ↦
    ((hd t).sub hmean).mul ((hd (t + (h : ℤ))).sub hmean)).const_mul _

private lemma aemeasurable_sampleDiffCorrInt_cor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ)
    {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ) (N : ℕ) (h : ℤ) :
    AEMeasurable (fun ω ↦
      sampleDiffCorrInt (fun t ↦ meanShiftProcess τ μSeg ε t ω) N h) μ := by
  by_cases h0 : h = 0
  · subst h0; simp [sampleDiffCorrInt_zero]
  · simp only [sampleDiffCorrInt_def, h0, ↓reduceIte, sampleDiffCorr_def]
    exact (aemeasurable_sampleDiffCov_cor hε τ μSeg N h.natAbs).div
      (aemeasurable_sampleDiffCov_cor hε τ μSeg N 0)

private lemma aemeasurable_matrix_of_entries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {A : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hA : ∀ r c : Fin p, AEMeasurable (fun ω ↦ A ω r c) μ) :
    AEMeasurable A μ := by
  have heq : (fun ω ↦ (TauCeti.matrixVecMeasurableEquiv (m := Fin p) (n := Fin p) (α := ℝ) 2).symm
      (WithLp.toLp 2 fun q : Fin p × Fin p ↦ A ω q.2 q.1)) = A := by
    ext ω i j; simp [TauCeti.matrixVecMeasurableEquiv_symm_apply]
  rw [← heq]
  exact (TauCeti.matrixVecMeasurableEquiv 2).symm.measurable.comp_aemeasurable
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun q ↦ hA q.2 q.1))

private lemma tendstoInMeasure_const_add_cor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure μ Y atTop (fun _ ↦ b)) :
    TendstoInMeasure μ (fun N ω ↦ X N ω + Y N ω) atTop (fun _ ↦ a + b) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hX hY ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
    (by simpa only [add_zero] using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  have hsub : {ω | ε ≤ dist (X N ω + Y N ω) (a + b)} ⊆
      {ω | ε / 2 ≤ dist (X N ω) a} ∪ {ω | ε / 2 ≤ dist (Y N ω) b} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    have htri := abs_add_le (X N ω - a) (Y N ω - b)
    rw [show (X N ω + Y N ω) - (a + b) = (X N ω - a) + (Y N ω - b) by ring] at hω
    linarith [hlt.1, hlt.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma tendstoInMeasure_const_mul_cor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure μ Y atTop (fun _ ↦ b)) :
    TendstoInMeasure μ (fun N ω ↦ X N ω * Y N ω) atTop (fun _ ↦ a * b) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hX hY ⊢
  intro ε hε
  let δ₁ : ℝ := min 1 (ε / (3 * (|b| + 1)))
  let δ₂ : ℝ := min 1 (ε / (3 * (|a| + 1)))
  have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  have hδ₂ : 0 < δ₂ := lt_min zero_lt_one (by positivity)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
    (by simpa only [add_zero] using (hX δ₁ hδ₁).add (hY δ₂ hδ₂))
  have hsub : {ω | ε ≤ dist (X N ω * Y N ω) (a * b)} ⊆
      {ω | δ₁ ≤ dist (X N ω) a} ∪ {ω | δ₂ ≤ dist (Y N ω) b} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    have hx1 : |X N ω - a| < 1 := hlt.1.trans_le (min_le_left _ _)
    have hx2 : |X N ω - a| < ε / (3 * (|b| + 1)) := hlt.1.trans_le (min_le_right _ _)
    have hy2 : |Y N ω - b| < ε / (3 * (|a| + 1)) := hlt.2.trans_le (min_le_right _ _)
    have h1 : |X N ω - a| * |Y N ω - b| < ε / 3 := by
      calc |X N ω - a| * |Y N ω - b| ≤ 1 * |Y N ω - b| :=
            mul_le_mul_of_nonneg_right hx1.le (abs_nonneg _)
        _ < ε / (3 * (|a| + 1)) := by linarith
        _ ≤ ε / 3 := div_le_div_of_nonneg_left hε.le (by positivity) (by linarith [abs_nonneg a])
    have h2 : |a| * |Y N ω - b| < ε / 3 := by
      calc |a| * |Y N ω - b| ≤ (|a| + 1) * |Y N ω - b| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (|a| + 1) * (ε / (3 * (|a| + 1))) := mul_lt_mul_of_pos_left hy2 (by positivity)
        _ = ε / 3 := by field_simp
    have h3 : |X N ω - a| * |b| < ε / 3 := by
      calc |X N ω - a| * |b| ≤ |X N ω - a| * (|b| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε / (3 * (|b| + 1))) * (|b| + 1) := mul_lt_mul_of_pos_right hx2 (by positivity)
        _ = ε / 3 := by field_simp
    have htri : |X N ω * Y N ω - a * b| ≤
        |X N ω - a| * |Y N ω - b| + |a| * |Y N ω - b| + |X N ω - a| * |b| := by
      rw [show X N ω * Y N ω - a * b =
          (X N ω - a) * (Y N ω - b) + a * (Y N ω - b) + (X N ω - a) * b by ring,
        ← abs_mul, ← abs_mul, ← abs_mul]
      calc |(X N ω - a) * (Y N ω - b) + a * (Y N ω - b) + (X N ω - a) * b|
          ≤ |(X N ω - a) * (Y N ω - b) + a * (Y N ω - b)| + |(X N ω - a) * b| := abs_add_le _ _
        _ ≤ (|(X N ω - a) * (Y N ω - b)| + |a * (Y N ω - b)|) + |(X N ω - a) * b| :=
            add_le_add_left (abs_add_le _ _) _
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma tendstoInMeasure_const_finset_sum_cor {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset ι)
    {X : ι → ℕ → Ω → ℝ} {a : ι → ℝ}
    (hX : ∀ i ∈ s, TendstoInMeasure μ (X i) atTop (fun _ ↦ a i)) :
    TendstoInMeasure μ (fun N ω ↦ ∑ i ∈ s, X i N ω) atTop (fun _ ↦ ∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [tendstoInMeasure_iff_measureReal_dist]; intro ε hε
    refine tendsto_const_nhds.congr fun _ ↦ by simp [not_le.mpr hε]
  | insert i s hi ih =>
    have hsum : (fun N ω ↦ ∑ j ∈ insert i s, X j N ω) =
        fun N ω ↦ X i N ω + ∑ j ∈ s, X j N ω := by ext N ω; exact Finset.sum_insert hi
    rw [hsum, Finset.sum_insert hi]
    exact tendstoInMeasure_const_add_cor (hX i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))

private lemma tendstoInMeasure_continuousAt_matrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ}
    {A : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} {A₀ : Matrix (Fin p) (Fin p) ℝ}
    (hA : ∀ r c : Fin p, TendstoInMeasure μ (fun N ω ↦ A N ω r c) atTop (fun _ ↦ A₀ r c))
    {F : Matrix (Fin p) (Fin p) ℝ → ℝ} (hF : ContinuousAt F A₀) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ μ.real {ω | ε ≤ |F (A N ω) - F A₀|}) atTop (𝓝 0) := by
  intro ε hε
  let φ : EuclideanSpace ℝ (Fin p × Fin p) → Matrix (Fin p) (Fin p) ℝ :=
    fun v ↦ Matrix.of fun i j ↦ v (i, j)
  have hφ : Continuous φ := continuous_matrix fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).continuous
  let v₀ : EuclideanSpace ℝ (Fin p × Fin p) := WithLp.toLp 2 fun q : Fin p × Fin p ↦ A₀ q.1 q.2
  have hφv₀ : φ v₀ = A₀ := by ext i j; rfl
  have hcont : ContinuousAt (fun v ↦ F (φ v)) v₀ := by
    change ContinuousAt (F ∘ φ) v₀
    exact (hφv₀ ▸ hF).comp hφ.continuousAt
  obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin p × Fin p) : ℝ) + 1 := by positivity
  let δ₁ : ℝ := δ / Real.sqrt ((Fintype.card (Fin p × Fin p) : ℝ) + 1)
  have hδ₁ : 0 < δ₁ := div_pos hδ (Real.sqrt_pos.mpr hcard_pos)
  have hsum_lim : Tendsto (fun N ↦ ∑ q : Fin p × Fin p,
      μ.real {ω | δ₁ ≤ dist (A N ω q.1 q.2) (A₀ q.1 q.2)}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const, nsmul_zero] using
      tendsto_finsetSum (Finset.univ : Finset (Fin p × Fin p)) fun q _ ↦
        (tendstoInMeasure_iff_measureReal_dist.mp (hA q.1 q.2)) δ₁ hδ₁
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hsum_lim
  have hsub : {ω | ε ≤ |F (A N ω) - F A₀|} ⊆
      ⋃ q : Fin p × Fin p, {ω | δ₁ ≤ dist (A N ω q.1 q.2) (A₀ q.1 q.2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hlt
    let v : EuclideanSpace ℝ (Fin p × Fin p) := WithLp.toLp 2 fun q ↦ A N ω q.1 q.2
    have hφv : φ v = A N ω := by ext i j; rfl
    have hsq : dist v v₀ ^ 2 < δ ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hsum : ∑ q : Fin p × Fin p, dist (v q) (v₀ q) ^ 2 ≤
          (Fintype.card (Fin p × Fin p) : ℝ) * δ₁ ^ 2 := by
        calc ∑ q : Fin p × Fin p, dist (v q) (v₀ q) ^ 2
            ≤ ∑ _ : Fin p × Fin p, δ₁ ^ 2 :=
              Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ dist_nonneg (hlt q).le 2
          _ = (Fintype.card (Fin p × Fin p) : ℝ) * δ₁ ^ 2 := by simp [nsmul_eq_mul]
      have hstrict : (Fintype.card (Fin p × Fin p) : ℝ) * δ₁ ^ 2 < δ ^ 2 := by
        dsimp only [δ₁]; rw [div_pow, Real.sq_sqrt hcard_pos.le, mul_div_assoc',
          div_lt_iff₀ hcard_pos]
        nlinarith [sq_pos_of_pos hδ]
      exact hsum.trans_lt hstrict
    have hlt_dist : dist v v₀ < δ := by nlinarith [dist_nonneg (x := v) (y := v₀)]
    have hres := hδ_map hlt_dist
    rw [Real.dist_eq, hφv, hφv₀] at hres
    exact not_le_of_gt hres hω
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

private lemma bartlettAutocorrCovMatrix_quad_form_ge_zero_term {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : Summable (fun h : ℤ ↦ ρ h ^ 2)) (x : Fin K → ℝ) :
    let w : Fin K → ℕ → ℝ := fun i u ↦
      ρ ((u : ℤ) + 1 + ((i : ℤ) + 1)) + ρ ((u : ℤ) + 1 - ((i : ℤ) + 1)) -
        2 * ρ ((i : ℤ) + 1) * ρ ((u : ℤ) + 1)
    (∑ i : Fin K, x i * w i 0) ^ 2 ≤
      dotProduct x ((bartlettAutocorrCovMatrix K ρ).mulVec x) := by
  intro w
  have hw_sq (i : Fin K) : Summable (fun u : ℕ ↦ w i u ^ 2) := by
    have h1 : Summable (fun u : ℕ ↦ ρ ((u : ℤ) + 1 + ((i : ℤ) + 1)) ^ 2) :=
      hρ.comp_injective fun u v h ↦ by omega
    have h2 : Summable (fun u : ℕ ↦ ρ ((u : ℤ) + 1 - ((i : ℤ) + 1)) ^ 2) :=
      hρ.comp_injective fun u v h ↦ by omega
    have hbase : Summable (fun u : ℕ ↦ ρ ((u : ℤ) + 1) ^ 2) :=
      hρ.comp_injective fun u v h ↦ by omega
    have h3 : Summable (fun u : ℕ ↦ (2 * ρ ((i : ℤ) + 1) * ρ ((u : ℤ) + 1)) ^ 2) :=
      (hbase.mul_left ((2 * ρ ((i : ℤ) + 1)) ^ 2)).congr fun u ↦ by ring
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun u ↦ ?_)
      (((h1.add h2).add h3).mul_left 3)
    dsimp only [w]
    nlinarith [sq_nonneg (ρ ((u : ℤ) + 1 + ((i : ℤ) + 1)) - ρ ((u : ℤ) + 1 - ((i : ℤ) + 1))),
      sq_nonneg (ρ ((u : ℤ) + 1 + ((i : ℤ) + 1)) + 2 * ρ ((i : ℤ) + 1) * ρ ((u : ℤ) + 1)),
      sq_nonneg (ρ ((u : ℤ) + 1 - ((i : ℤ) + 1)) + 2 * ρ ((i : ℤ) + 1) * ρ ((u : ℤ) + 1))]
  have hw_mul (i j : Fin K) : Summable (fun u : ℕ ↦ w i u * w j u) := by
    refine Summable.of_norm_bounded (((hw_sq i).add (hw_sq j)).mul_left (1 / 2)) fun u ↦ ?_
    rw [Real.norm_eq_abs]; rcases le_or_gt 0 (w i u * w j u) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (w i u - w j u)]
    · rw [abs_of_neg h]; nlinarith [sq_nonneg (w i u + w j u)]
  have hsum (i j : Fin K) :
      Summable (fun u : ℕ ↦ x i * (x j * (w i u * w j u))) :=
    ((hw_mul i j).mul_left (x j)).mul_left (x i)
  have hinner (i : Fin K) :
      (∑ j : Fin K, x j * ∑' u : ℕ, w i u * w j u) =
        ∑' u : ℕ, ∑ j : Fin K, x j * (w i u * w j u) := by
    have hmul (j : Fin K) : x j * ∑' u : ℕ, w i u * w j u =
        ∑' u : ℕ, x j * (w i u * w j u) := tsum_mul_left.symm
    simp_rw [hmul]
    exact (Summable.tsum_finsetSum fun j _ ↦ (hw_mul i j).mul_left (x j)).symm
  have hrew : dotProduct x ((bartlettAutocorrCovMatrix K ρ).mulVec x) =
      ∑' u : ℕ, (∑ i : Fin K, x i * w i u) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, bartlettAutocorrCovMatrix_apply]
    change ∑ i : Fin K, x i * ∑ j : Fin K, (∑' u : ℕ, w i u * w j u) * x j = _
    simp_rw [mul_comm _ (x _), hinner, ← tsum_mul_left, Finset.mul_sum]
    rw [← Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hsum i j]
    refine tsum_congr fun u ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]
  have hsumm_sq : Summable (fun u : ℕ ↦ (∑ i : Fin K, x i * w i u) ^ 2) := by
    have hconv : (fun u : ℕ ↦ (∑ i : Fin K, x i * w i u) ^ 2) =
        fun u ↦ ∑ i : Fin K, ∑ j : Fin K, x i * (x j * (w i u * w j u)) := by
      ext u; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hconv]
    exact summable_sum fun i _ ↦ summable_sum fun j _ ↦ hsum i j
  exact hsumm_sq.le_tsum 0 fun u _ ↦ sq_nonneg _

private lemma rademacherCoordProcess_iid_cor :
    let μrad := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    iIndepFun rademacherCoordProcess μrad ∧
      (∀ t : ℤ, IdentDistrib (rademacherCoordProcess t) (rademacherCoordProcess 0) μrad μrad) ∧
      (∫ ω, rademacherCoordProcess 0 ω ∂μrad = 0) ∧
      (Var[rademacherCoordProcess 0; μrad] = 1) ∧
      MemLp (rademacherCoordProcess 0) 4 μrad := by
  intro μrad
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ : Measurable φ := Measurable.of_discrete
  have hmeas (t : ℤ) : Measurable (rademacherCoordProcess t) := by
    rw [show rademacherCoordProcess t = fun ω ↦ φ (ω t) from by
      ext ω; simp [φ, rademacherCoordProcess_apply]]
    exact hφ.comp (measurable_pi_apply t)
  have hind : iIndepFun rademacherCoordProcess μrad := by
    have heq : rademacherCoordProcess = fun t (ω : ℤ → Bool) ↦ φ (ω t) := by
      ext t ω; simp [φ, rademacherCoordProcess_apply]
    change iIndepFun _ (Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure))
    rw [heq]
    exact iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairCoinMeasure)
      (X := fun (_ : ℤ) (b : Bool) ↦ φ b) (fun _ ↦ hφ)
  have hident (t : ℤ) :
      IdentDistrib (rademacherCoordProcess t) (rademacherCoordProcess 0) μrad μrad := by
    refine ⟨(hmeas t).aemeasurable, (hmeas 0).aemeasurable, ?_⟩
    have hcomp (s : ℤ) : μrad.map (rademacherCoordProcess s) = fairCoinMeasure.map φ := by
      rw [show rademacherCoordProcess s = φ ∘ fun ω : ℤ → Bool ↦ ω s from by
          ext ω; simp [φ, rademacherCoordProcess_apply],
        ← Measure.map_map hφ (measurable_pi_apply s),
        show μrad.map (fun ω : ℤ → Bool ↦ ω s) = fairCoinMeasure from
          Measure.infinitePi_map_eval (fun _ : ℤ ↦ fairCoinMeasure) s]
    rw [hcomp t, hcomp 0]
  have hmem4 : MemLp (rademacherCoordProcess 0) 4 μrad := by
    refine MemLp.of_bound (hmeas 0).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, rademacherCoordProcess_apply]; cases ω 0 <;> norm_num
  have hWN := isWhiteNoise_rademacherCoordProcess
  exact ⟨hind, hident, hWN.integral_eq_zero 0, hWN.variance_eq 0, hmem4⟩

end PrivateHelpers

/-! ### 2. Repaired Corollary 1 Jacobian and Covariance Matrix -/

section CorollaryJacobianAndCov

/-- Exact $p \times p$ linear Jacobian $\mathbf{D}$ of the Yule–Walker residual map
$\mathbf{r}_d \mapsto \boldsymbol{\rho}_d(\mathbf{r}_d) -
\mathbf{M}(\mathbf{r}_d)\boldsymbol{\phi}$ with respect to $\mathbf{r}_d =
(\rho_d(1), \dots, \rho_d(p))^\top$.
Row $0$ has entries $D_{0, j} = \mathbf{1}_{j=0} + \sum_{c = j + 2}^{p - 1} \phi_{c+1}$,
and row $i \ge 1$ has entries $D_{i, j} = \mathbf{1}_{j=i} - \sum_{c=0}^{p-1}
\mathbf{1}_{|i - c| = j + 1} \phi_{c+1}$. -/
noncomputable def repairedCor1D (p : ℕ) (ϕ : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun (i j : Fin p) ↦
    if i.1 = 0 then
      (if j.1 = 0 then 1 else 0) + ∑ c : Fin p, if j.1 + 2 ≤ c.1 then ϕ c else 0
    else
      (if j.1 = i.1 then 1 else 0) -
        ∑ c : Fin p, if ((i : ℤ) - (c : ℤ)).natAbs = j.1 + 1 then ϕ c else 0

/-- Definitional equality for `repairedCor1D`. -/
theorem repairedCor1D_def (p : ℕ) (ϕ : Fin p → ℝ) :
    repairedCor1D p ϕ =
      Matrix.of fun (i j : Fin p) ↦
        if i.1 = 0 then
          (if j.1 = 0 then 1 else 0) + ∑ c : Fin p, if j.1 + 2 ≤ c.1 then ϕ c else 0
        else
          (if j.1 = i.1 then 1 else 0) -
            ∑ c : Fin p, if ((i : ℤ) - (c : ℤ)).natAbs = j.1 + 1 then ϕ c else 0 := by
  rfl

/-- Entrywise evaluation of `repairedCor1D`. -/
@[simp, grind =]
theorem repairedCor1D_apply (p : ℕ) (ϕ : Fin p → ℝ) (i j : Fin p) :
    repairedCor1D p ϕ i j =
      if i.1 = 0 then
        (if j.1 = 0 then 1 else 0) + ∑ c : Fin p, if j.1 + 2 ≤ c.1 then ϕ c else 0
      else
        (if j.1 = i.1 then 1 else 0) -
          ∑ c : Fin p, if ((i : ℤ) - (c : ℤ)).natAbs = j.1 + 1 then ϕ c else 0 := by
  rfl

/-- Explicit $2 \times 2$ formula `repairedCor1D 2 ϕ = Matrix.of ![![1, 0], ![-ϕ 0, 1]]` matching
`erratum_corollary1_p2_jacobian_counterexample`. -/
theorem repairedCor1D_two (ϕ : Fin 2 → ℝ) :
    repairedCor1D 2 ϕ = Matrix.of ![![1, 0], ![-ϕ 0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- Exact affine linearization identity for the Yule–Walker difference residual
$(\boldsymbol{\rho}_d(\mathbf{r}) - \mathbf{M}(\mathbf{r})\boldsymbol{\phi}) -
(\boldsymbol{\rho}_d(\mathbf{r}_0) - \mathbf{M}(\mathbf{r}_0)\boldsymbol{\phi}) =
\mathbf{D}(\mathbf{r} - \mathbf{r}_0)$ for any normalized symmetric sequences `rd` and
`rd₀`. -/
theorem repairedCor1D_mulVec_sub_eq (p : ℕ) (ϕ : Fin p → ℝ) {rd rd₀ : ℤ → ℝ}
    (hrd0 : rd 0 = 1) (hrd0' : rd₀ 0 = 1)
    (hrd_neg : ∀ j : ℤ, rd (-j) = rd j) (hrd0_neg : ∀ j : ℤ, rd₀ (-j) = rd₀ j) :
    (yuleWalkerDiffRhs p rd - (yuleWalkerDiffMatrix p rd).mulVec ϕ) -
      (yuleWalkerDiffRhs p rd₀ - (yuleWalkerDiffMatrix p rd₀).mulVec ϕ) =
    (repairedCor1D p ϕ).mulVec (fun j : Fin p ↦ rd ((j.1 : ℤ) + 1) - rd₀ ((j.1 : ℤ) + 1)) := by
  ext i
  let diff : Fin p → ℝ := fun j ↦ rd ((j.1 : ℤ) + 1) - rd₀ ((j.1 : ℤ) + 1)
  change (yuleWalkerDiffRhs p rd i - ∑ c : Fin p, yuleWalkerDiffMatrix p rd i c * ϕ c) -
      (yuleWalkerDiffRhs p rd₀ i - ∑ c : Fin p, yuleWalkerDiffMatrix p rd₀ i c * ϕ c) =
    ∑ j : Fin p, repairedCor1D p ϕ i j * diff j
  by_cases hi : i.1 = 0
  · have hp_pos : 0 < p := Nat.zero_lt_of_lt i.isLt
    rw [yuleWalkerDiffRhs_zero rd i hi, yuleWalkerDiffRhs_zero rd₀ i hi]
    have hM (r : ℤ → ℝ) :
        ∑ c : Fin p, yuleWalkerDiffMatrix p r i c * ϕ c =
          (1 / 2 : ℝ) * ϕ ⟨0, hp_pos⟩ -
            ∑ c : Fin p, (if c.1 = 0 then (0 : ℝ) else
              1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), r (l : ℤ)) * ϕ c := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hp_pos⟩ : Fin p)),
        yuleWalkerDiffMatrix_zero_zero r i ⟨0, hp_pos⟩ hi rfl]
      congr 1
      have hsplit0 : (0 : ℝ) =
          (if (⟨0, hp_pos⟩ : Fin p).1 = 0 then (0 : ℝ) else
            1 / 2 + ∑ l ∈ Finset.Icc 1 ((⟨0, hp_pos⟩ : Fin p).1 - 1), r (l : ℤ)) *
            ϕ ⟨0, hp_pos⟩ := by simp
      calc ∑ c ∈ Finset.univ.erase (⟨0, hp_pos⟩ : Fin p), yuleWalkerDiffMatrix p r i c * ϕ c
          = ∑ c ∈ Finset.univ.erase (⟨0, hp_pos⟩ : Fin p),
              -((if c.1 = 0 then (0 : ℝ) else
                1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), r (l : ℤ)) * ϕ c) := by
            refine Finset.sum_congr rfl fun c hc ↦ ?_
            have hc0 : c.1 ≠ 0 := fun h0 ↦
              (Finset.mem_erase.mp hc).1 (Fin.ext h0)
            rw [yuleWalkerDiffMatrix_zero_succ r i c hi hc0]
            simp only [hc0, ↓reduceIte]; ring
        _ = -∑ c ∈ Finset.univ.erase (⟨0, hp_pos⟩ : Fin p),
              (if c.1 = 0 then (0 : ℝ) else
                1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), r (l : ℤ)) * ϕ c := by
                  rw [Finset.sum_neg_distrib]
        _ = -(∑ c : Fin p, (if c.1 = 0 then (0 : ℝ) else
                1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), r (l : ℤ)) * ϕ c) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hp_pos⟩ : Fin p)),
              ← hsplit0, zero_add]
    rw [hM rd, hM rd₀]
    have hdiff_c :
        (∑ c : Fin p, (if c.1 = 0 then (0 : ℝ) else
            1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), rd (l : ℤ)) * ϕ c) -
          (∑ c : Fin p, (if c.1 = 0 then (0 : ℝ) else
            1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), rd₀ (l : ℤ)) * ϕ c) =
        ∑ c : Fin p, ∑ j : Fin p, (if j.1 + 2 ≤ c.1 then ϕ c else 0) * diff j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hc0 : c.1 = 0
      · simp [hc0]
      · simp only [hc0, ↓reduceIte, ← sub_mul]
        rw [show (1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), rd (l : ℤ)) -
              (1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), rd₀ (l : ℤ)) =
            ∑ l ∈ Finset.Icc 1 (c.1 - 1), (rd (l : ℤ) - rd₀ (l : ℤ)) by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib], mul_comm _ (ϕ c), Finset.mul_sum]
        simp_rw [ite_mul, zero_mul, mul_comm _ (diff _)]
        rw [← Finset.sum_filter (p := fun j : Fin p ↦ j.1 + 2 ≤ c.1)
          (f := fun j : Fin p ↦ diff j * ϕ c)]
        refine Finset.sum_bij (fun l hl ↦ ⟨l - 1, by
            simp only [Finset.mem_Icc] at hl; omega⟩)
          (fun l hl ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun j hj ↦ ?_) (fun l hl ↦ ?_)
        · simp only [Finset.mem_Icc] at hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · simp only [Finset.mem_Icc] at ha hb
          have := congrArg Fin.val hab; dsimp at this; omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext rfl⟩
        · simp only [Finset.mem_Icc] at hl
          simp only [diff, show ((l - 1 : ℕ) : ℤ) + 1 = (l : ℤ) by omega]; ring
    have hdiag : rd 1 - rd₀ 1 =
        ∑ j : Fin p, (if j.1 = 0 then (1 : ℝ) else 0) * diff j := by
      rw [Finset.sum_eq_single (⟨0, hp_pos⟩ : Fin p)]
      · simp [diff]
      · intro j _ hj0; simp [show j.1 ≠ 0 from fun h ↦ hj0 (Fin.ext h)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hleft_eq :
        (rd 1 + 1 / 2 - ((1 / 2 : ℝ) * ϕ ⟨0, hp_pos⟩ -
            ∑ c : Fin p, (if c.1 = 0 then (0 : ℝ) else
              1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), rd (l : ℤ)) * ϕ c)) -
          (rd₀ 1 + 1 / 2 - ((1 / 2 : ℝ) * ϕ ⟨0, hp_pos⟩ -
            ∑ c : Fin p, (if c.1 = 0 then (0 : ℝ) else
              1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), rd₀ (l : ℤ)) * ϕ c)) =
        (rd 1 - rd₀ 1) +
          ((∑ c : Fin p, (if c.1 = 0 then (0 : ℝ) else
              1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), rd (l : ℤ)) * ϕ c) -
            (∑ c : Fin p, (if c.1 = 0 then (0 : ℝ) else
              1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), rd₀ (l : ℤ)) * ϕ c)) := by
      ring
    rw [hleft_eq, hdiff_c, Finset.sum_comm, hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    simp only [repairedCor1D_apply, hi, ↓reduceIte, add_mul]
  · rw [yuleWalkerDiffRhs_succ rd i hi, yuleWalkerDiffRhs_succ rd₀ i hi]
    simp_rw [yuleWalkerDiffMatrix_succ_apply _ i _ hi]
    have hterm_c :
        (∑ c : Fin p, rd ((i : ℤ) - (c : ℤ)) * ϕ c) -
          (∑ c : Fin p, rd₀ ((i : ℤ) - (c : ℤ)) * ϕ c) =
        ∑ j : Fin p, (∑ c : Fin p,
          if ((i : ℤ) - (c : ℤ)).natAbs = j.1 + 1 then ϕ c else 0) * diff j := by
      rw [← Finset.sum_sub_distrib]
      trans ∑ c : Fin p, ∑ j : Fin p,
          (if ((i : ℤ) - (c : ℤ)).natAbs = j.1 + 1 then ϕ c else 0) * diff j
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [← sub_mul]
        by_cases hci : c = i
        · subst hci; simp [sub_self, hrd0, hrd0']
        · let k : ℕ := ((i : ℤ) - (c : ℤ)).natAbs
          have hk_pos : 1 ≤ k := Int.natAbs_pos.mpr (sub_ne_zero.mpr fun h ↦
            hci (Fin.ext (by omega)).symm)
          have hk_lt : k - 1 < p := by
            have := i.isLt; have := c.isLt; dsimp only [k]; omega
          have heven (r : ℤ → ℝ) (hr : ∀ z : ℤ, r (-z) = r z) :
              r ((i : ℤ) - (c : ℤ)) = r (k : ℤ) := by
            rcases Int.natAbs_eq ((i : ℤ) - (c : ℤ)) with hpos | hneg
            · exact congrArg r hpos
            · rw [hneg, hr]
          rw [heven rd hrd_neg, heven rd₀ hrd0_neg]
          symm
          rw [Finset.sum_eq_single (⟨k - 1, hk_lt⟩ : Fin p)]
          · have hk_eq : (⟨k - 1, hk_lt⟩ : Fin p).1 + 1 = k := by dsimp; omega
            have hk_z : ((⟨k - 1, hk_lt⟩ : Fin p).1 : ℤ) + 1 = (k : ℤ) := by dsimp; omega
            have hk_self : ((i : ℤ) - (c : ℤ)).natAbs = k := rfl
            simp only [hk_eq, hk_self, ↓reduceIte, diff, hk_z]
            ring
          · intro j _ hj_ne
            have hj_k : k ≠ j.1 + 1 := fun heq ↦
              hj_ne (Fin.ext (by dsimp; omega))
            rw [ite_mul, zero_mul, ite_eq_right_iff]
            intro hjk; dsimp only [k] at hj_k; exact absurd hjk hj_k
          · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
    have hdiag : rd ((i.1 : ℤ) + 1) - rd₀ ((i.1 : ℤ) + 1) =
        ∑ j : Fin p, (if j.1 = i.1 then (1 : ℝ) else 0) * diff j := by
      rw [Finset.sum_eq_single i]
      · simp [diff]
      · intro j _ hj; simp [show j.1 ≠ i.1 from fun h ↦ hj (Fin.ext h)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hleft_eq :
        (rd ((i.1 : ℤ) + 1) - ∑ c : Fin p, rd ((i : ℤ) - (c : ℤ)) * ϕ c) -
          (rd₀ ((i.1 : ℤ) + 1) - ∑ c : Fin p, rd₀ ((i : ℤ) - (c : ℤ)) * ϕ c) =
        (rd ((i.1 : ℤ) + 1) - rd₀ ((i.1 : ℤ) + 1)) -
          ((∑ c : Fin p, rd ((i : ℤ) - (c : ℤ)) * ϕ c) -
            (∑ c : Fin p, rd₀ ((i : ℤ) - (c : ℤ)) * ϕ c)) := by ring
    rw [hleft_eq, hdiag, hterm_c, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [repairedCor1D_apply, hi, ↓reduceIte, sub_mul]

/-- Limiting covariance matrix
$(\mathbf{M}^{-1}\mathbf{D}\mathbf{J})\,\mathbf{W}_{p+1}\,
(\mathbf{M}^{-1}\mathbf{D}\mathbf{J})^\top$ appearing in repaired Corollary 1
(``). -/
noncomputable def repairedCorollary1Cov (p : ℕ) (ϕ : Fin p → ℝ) (ρε ρd : ℤ → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  ((yuleWalkerDiffMatrix p ρd)⁻¹ * repairedCor1D p ϕ *
      repairedTheorem1J p (fun h : ℕ ↦ ρε (h : ℤ))) *
    bartlettAutocorrCovMatrix (p + 1) ρε *
    ((yuleWalkerDiffMatrix p ρd)⁻¹ * repairedCor1D p ϕ *
      repairedTheorem1J p (fun h : ℕ ↦ ρε (h : ℤ)))ᵀ

/-- Definitional equality for `repairedCorollary1Cov`. -/
theorem repairedCorollary1Cov_def (p : ℕ) (ϕ : Fin p → ℝ) (ρε ρd : ℤ → ℝ) :
    repairedCorollary1Cov p ϕ ρε ρd =
      ((yuleWalkerDiffMatrix p ρd)⁻¹ * repairedCor1D p ϕ *
          repairedTheorem1J p (fun h : ℕ ↦ ρε (h : ℤ))) *
        bartlettAutocorrCovMatrix (p + 1) ρε *
        ((yuleWalkerDiffMatrix p ρd)⁻¹ * repairedCor1D p ϕ *
          repairedTheorem1J p (fun h : ℕ ↦ ρε (h : ℤ)))ᵀ := by
  rfl

/-- Factorization of `repairedCorollary1Cov` as conjugation of `repairedTheorem1Cov p ρε` by
$\mathbf{M}^{-1}\mathbf{D}$. -/
theorem repairedCorollary1Cov_eq_conj (p : ℕ) (ϕ : Fin p → ℝ) (ρε ρd : ℤ → ℝ) :
    repairedCorollary1Cov p ϕ ρε ρd =
      ((yuleWalkerDiffMatrix p ρd)⁻¹ * repairedCor1D p ϕ) * repairedTheorem1Cov p ρε *
        ((yuleWalkerDiffMatrix p ρd)⁻¹ * repairedCor1D p ϕ)ᵀ := by
  rw [repairedCorollary1Cov_def, repairedTheorem1Cov_def]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end CorollaryJacobianAndCov

/-! ### 3. Repaired Corollary 1 (``) -/

section RepairedCorollary1

/-- **Repaired Corollary 1 (``)**: for any causal $\mathrm{AR}(p)$ process
$\epsilon_t = \sum_{j=1}^p \phi_j \epsilon_{t-j} + Z_t$ driven by i.i.d. zero-mean
finite-fourth-moment innovations with variance $\sigma^2 > 0$, contaminated by mean-shift
changepoints satisfying Assumption A.1 ($|\mu_{k+1} - \mu_k| \le B$) and repaired Assumption A.2
($m(N)/\sqrt{N} \to 0$), the Yule–Walker difference estimator satisfies
$$\sqrt{N}(\hat{\boldsymbol{\phi}}_N - \boldsymbol{\phi}) \xrightarrow{d}
\mathcal{N}_p\bigl(\mathbf{0}, (\mathbf{M}^{-1}\mathbf{D}\mathbf{J})\,\mathbf{W}_{p+1}\,
(\mathbf{M}^{-1}\mathbf{D}\mathbf{J})^\top\bigr).$$ -/
theorem repairedCorollary1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    (hσ : 0 < σSq) {p : ℕ} {ϕ : Fin p → ℝ} (hϕ : IsCausalARPoly (arCharPoly ϕ))
    {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ} {μSeg : ∀ N, Fin (m N + 1) → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hτ : ∀ N, StrictMono (τ N))
    (hτ_bounds : ∀ N (i : Fin (m N)), 1 < τ N i ∧ τ N i ≤ N)
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_sqrt : Tendsto (fun N : ℕ ↦ (m N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → EuclideanSpace ℝ (Fin p)}
    (hW : HasLaw W (multivariateGaussian 0 (repairedCorollary1Cov p ϕ
      (fun h : ℤ ↦
        autocovariance (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z) μ h /
          autocovariance (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z) μ 0)
      (fun h : ℤ ↦
        autocovariance (diffSeries
          (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z)) μ h /
          autocovariance (diffSeries
            (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z)) μ 0))) P') :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    TendstoInDistribution (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun j : Fin p ↦
      yuleWalkerDiffEstimator p (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N j - ϕ j)
      atTop W (fun _ ↦ μ) P' := by
  intro ε
  by_cases hp0 : p = 0
  · subst hp0
    have hmap_aem (N : ℕ) : AEMeasurable (fun ω ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2
        fun j : Fin 0 ↦
          yuleWalkerDiffEstimator 0 (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N j - ϕ j)
        μ :=
      (aemeasurable_const :
        AEMeasurable (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 0))) μ).congr
          (.of_forall fun ω ↦ Subsingleton.elim _ _)
    have hW_aem : AEMeasurable W P' := hW.aemeasurable
    refine ⟨hmap_aem, hW_aem, tendsto_const_nhds.congr fun N ↦ ?_⟩
    refine (ProbabilityMeasure.toMeasure_injective (Measure.ext fun s _ ↦ ?_)).symm
    simp only [ProbabilityMeasure.coe_mk]
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ s
    · have hs : s = Set.univ := by ext x; simp [Subsingleton.elim x 0, h0]
      rw [hs, Measure.map_apply_of_aemeasurable (hmap_aem N) MeasurableSet.univ,
        Set.preimage_univ, measure_univ,
        Measure.map_apply_of_aemeasurable hW_aem MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    · have hs : s = ∅ := by ext x; simp [Subsingleton.elim x 0, h0]
      rw [hs, measure_empty, measure_empty]
  · have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
    have hWN := iid_isWhiteNoise_cor hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
    have hψ := hϕ.summable_abs_armaTransferCoeff 1
    have hε := hWN.isWeaklyStationary_causalLinearProcess hψ
    have hd := isWeaklyStationary_diffSeries hε
    have hγd0 : 0 < autocovariance (diffSeries ε) μ 0 := by
      rw [show diffSeries ε = fun t ω ↦ ε t ω - ε (t - 1) ω from by
        ext t ω; simp [diffSeries_apply]]
      exact hϕ.autocovariance_sub_lag_one_zero_pos hWN hσ
    let ρε : ℤ → ℝ := fun h ↦ autocovariance ε μ h / autocovariance ε μ 0
    let ρd : ℤ → ℝ := fun h ↦ autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0
    let M : Matrix (Fin p) (Fin p) ℝ := yuleWalkerDiffMatrix p ρd
    let D : Matrix (Fin p) (Fin p) ℝ := repairedCor1D p ϕ
    let S₁ : Matrix (Fin p) (Fin p) ℝ := repairedTheorem1Cov p ρε
    have hS₁_psd : S₁.PosSemidef := by
      dsimp only [S₁]
      rw [repairedTheorem1Cov_def]
      refine posSemidef_mul_mul_transpose (posSemidef_bartlettAutocorrCovMatrix (p + 1) ?_) _
      have hsq := summable_sq_autocovariance_causalLinearProcess hWN hψ
      have heq : (fun h : ℤ ↦ ρε h ^ 2) = fun h ↦ (autocovariance ε μ 0)⁻¹ ^ 2 *
          autocovariance ε μ h ^ 2 := by
        ext h; dsimp only [ρε]; rw [div_eq_inv_mul, mul_pow]
      rw [heq]; exact hsq.mul_left _
    let μT : Measure (EuclideanSpace ℝ (Fin p)) := multivariateGaussian 0 S₁
    let X : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun N ω ↦
      Real.sqrt (N : ℝ) • WithLp.toLp 2 fun h : Fin p ↦
        sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (h.1 + 1) -
          ρd ((h.1 : ℤ) + 1)
    have hT : TendstoInDistribution X atTop (id : EuclideanSpace ℝ (Fin p) → _) (fun _ ↦ μ) μT :=
      repairedTheorem1 hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hσ hϕ hB hτ hτ_bounds hjump
        hm_sqrt p HasLaw.id
    let Mhat : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun N ω ↦
      yuleWalkerDiffMatrix p (sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N)
    let A : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun N ω ↦ (Mhat N ω)⁻¹ * D
    let A₀ : Matrix (Fin p) (Fin p) ℝ := M⁻¹ * D
    have hMhat_aem (N : ℕ) : AEMeasurable (Mhat N) μ := by
      refine aemeasurable_matrix_of_entries fun r c ↦ ?_
      by_cases hr : r.1 = 0
      · by_cases hc : c.1 = 0
        · simp_rw [Mhat, yuleWalkerDiffMatrix_zero_zero _ r c hr hc]; exact aemeasurable_const
        · simp_rw [Mhat, yuleWalkerDiffMatrix_zero_succ _ r c hr hc]
          exact continuous_neg.measurable.comp_aemeasurable
            ((continuous_const_add (1 / 2 : ℝ)).measurable.comp_aemeasurable
              (Finset.aemeasurable_fun_sum _ fun l _ ↦
                aemeasurable_sampleDiffCorrInt_cor hε (τ N) (μSeg N) N (l : ℤ)))
      · simp_rw [Mhat, yuleWalkerDiffMatrix_succ_apply _ r c hr]
        exact aemeasurable_sampleDiffCorrInt_cor hε (τ N) (μSeg N) N ((r : ℤ) - (c : ℤ))
    have hA_aem (N : ℕ) : AEMeasurable (A N) μ :=
      (TauCeti.measurable_matrix_inv.comp_aemeasurable (hMhat_aem N)).mul aemeasurable_const
    have hrd0 : ρd 0 = 1 := div_self hγd0.ne'
    have hrd_neg : ∀ h : ℤ, ρd (-h) = ρd h := fun h ↦ by
      dsimp only [ρd]; rw [hd.autocovariance_neg h]
    have hM_unit : IsUnit M.det := isUnit_det_yuleWalkerDiffMatrix_of_posDef_toeplitz p hrd0 hrd_neg
      (by
        simp_rw [ρd, show diffSeries ε = fun t ω ↦ ε t ω - ε (t - 1) ω from by
          ext t ω; simp [diffSeries_apply]]
        exact hϕ.posDef_toeplitz_sub_lag_one_autocorrelation hWN hσ p)
    have hm_le : ∀ᶠ N in atTop, m N ≤ N :=
      Eventually.of_forall fun N ↦ card_le_of_strictMono_Ioc (hτ N) (hτ_bounds N)
    have hm_div := tendsto_div_nat_of_div_sqrt_cor hm_sqrt
    have hcorr_int (l : ℤ) : TendstoInMeasure μ (fun N ω ↦
        sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N l) atTop
        (fun _ ↦ ρd l) := by
      by_cases hl : l = 0
      · subst hl; rw [hrd0, tendstoInMeasure_iff_measureReal_dist]; intro α hα
        refine tendsto_const_nhds.congr fun N ↦ ?_
        simp [sampleDiffCorrInt_zero, not_le.mpr hα]
      · have hfun : (fun N ω ↦
            sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N l) =
            fun N ω ↦ sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N l.natAbs :=
          funext fun N ↦ funext fun ω ↦ by simp [sampleDiffCorrInt_def, hl]
        have hρl : ρd (l.natAbs : ℤ) = ρd l := by
          rcases Int.natAbs_eq l with hp_eq | hn_eq
          · exact congrArg ρd hp_eq.symm
          · calc ρd (l.natAbs : ℤ) = ρd (-(l.natAbs : ℤ)) := (hrd_neg _).symm
              _ = ρd l := congrArg ρd hn_eq.symm
        rw [hfun, ← hρl]
        exact tendstoInMeasure_sampleDiffCorr_ar hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hσ hϕ
          hB hτ hτ_bounds hjump hm_div l.natAbs
    have hMhat_lim (r c : Fin p) : TendstoInMeasure μ (fun N ω ↦ Mhat N ω r c) atTop
        (fun _ ↦ M r c) := by
      by_cases hr : r.1 = 0
      · by_cases hc : c.1 = 0
        · simp_rw [Mhat, yuleWalkerDiffMatrix_zero_zero _ r c hr hc,
            M, yuleWalkerDiffMatrix_zero_zero _ r c hr hc]
          rw [tendstoInMeasure_iff_measureReal_dist]; intro α hα
          exact tendsto_const_nhds.congr fun _ ↦ by simp [not_le.mpr hα]
        · simp_rw [Mhat, yuleWalkerDiffMatrix_zero_succ _ r c hr hc,
            M, yuleWalkerDiffMatrix_zero_succ _ r c hr hc]
          have hhalf : TendstoInMeasure μ (fun (_ : ℕ) (_ : Ω) ↦ (1 / 2 : ℝ))
              atTop (fun _ ↦ (1 / 2 : ℝ)) := by
            rw [tendstoInMeasure_iff_measureReal_dist]; intro α hα
            exact tendsto_const_nhds.congr fun _ ↦ by simp [not_le.mpr hα]
          have hadd := tendstoInMeasure_const_add_cor hhalf
            (tendstoInMeasure_const_finset_sum_cor (Finset.Icc 1 (c.1 - 1)) fun l _ ↦
              hcorr_int (l : ℤ))
          rw [tendstoInMeasure_iff_measureReal_dist] at hadd ⊢
          intro α hα; refine (hadd α hα).congr fun N ↦ ?_
          congr 1; ext ω; simp only [Set.mem_ofPred_eq, Real.dist_eq]
          rw [show -(1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1),
              sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (l : ℤ)) -
              -(1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), ρd (l : ℤ)) =
              -((1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1),
                sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (l : ℤ)) -
                (1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), ρd (l : ℤ))) by ring, abs_neg]
      · simp_rw [Mhat, yuleWalkerDiffMatrix_succ_apply _ r c hr,
          M, yuleWalkerDiffMatrix_succ_apply _ r c hr]
        exact hcorr_int ((r : ℤ) - (c : ℤ))
    have hInv_lim (r c : Fin p) : TendstoInMeasure μ (fun N ω ↦ (Mhat N ω)⁻¹ r c) atTop
        (fun _ ↦ M⁻¹ r c) := by
      rw [tendstoInMeasure_iff_measureReal_dist]
      intro α hα
      have hcont_inv : ContinuousAt (fun B : Matrix (Fin p) (Fin p) ℝ ↦ B⁻¹ r c) M :=
        ((continuous_id.matrix_elem r c).continuousAt).comp
          (continuousAt_matrix_inv M (by
            rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hM_unit)))
      refine (tendstoInMeasure_continuousAt_matrix hMhat_lim hcont_inv α hα).congr fun N ↦ ?_
      congr 1
    have hA_prob (r c : Fin p) (α : ℝ) (hα : 0 < α) :
        Tendsto (fun N ↦ μ.real {ω | α ≤ |A N ω r c - A₀ r c|}) atTop (𝓝 0) := by
      have hmul := tendstoInMeasure_const_finset_sum_cor (Finset.univ : Finset (Fin p)) fun k _ ↦
        tendstoInMeasure_const_mul_cor (hInv_lim r k) (by
          rw [tendstoInMeasure_iff_measureReal_dist]; intro η hη
          exact tendsto_const_nhds.congr fun _ ↦ by simp [not_le.mpr hη] :
          TendstoInMeasure μ (fun (_ : ℕ) (_ : Ω) ↦ D k c) atTop (fun _ ↦ D k c))
      refine ((tendstoInMeasure_iff_measureReal_dist.mp hmul) α hα).congr fun N ↦ ?_
      congr 1
    have hSlutsky0 := TendstoInDistribution.matrix_toEuclideanLin_of_tendsto_measure_entrywise
      hT hA_aem hA_prob
    have hmap_W : μT.map (fun z ↦ A₀.toEuclideanLin z) = P'.map W := by
      have heq0 : (fun z : EuclideanSpace ℝ (Fin p) ↦ A₀.toEuclideanLin z) =
          fun z ↦ A₀.toEuclideanLin z + 0 := funext fun _ ↦ (add_zero _).symm
      rw [heq0, TauCeti.Probability.map_affine_multivariateGaussian 0 hS₁_psd A₀ 0,
        map_zero, add_zero]
      have hcov : A₀ * S₁ * A₀ᵀ = repairedCorollary1Cov p ϕ ρε ρd := by
        rw [repairedCorollary1Cov_eq_conj]
      rw [hcov, hW.map_eq]
    have hSlutsky : TendstoInDistribution (fun N ω ↦ (A N ω).toEuclideanLin (X N ω))
        atTop W (fun _ ↦ μ) P' := by
      have hA₀_aem : AEMeasurable (fun ω' ↦ A₀.toEuclideanLin (id ω')) μT :=
        (LinearMap.continuous_of_finiteDimensional A₀.toEuclideanLin).measurable.aemeasurable
      have hW_aem : AEMeasurable W P' := hW.aemeasurable
      refine ⟨hSlutsky0.forall_aemeasurable, hW_aem, ?_⟩
      have hprob_eq :
          (⟨P'.map W, (Measure.isProbabilityMeasure_map_iff hW_aem).mpr inferInstance⟩ :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) =
          ⟨μT.map (fun ω' ↦ A₀.toEuclideanLin (id ω')),
            (Measure.isProbabilityMeasure_map_iff hA₀_aem).mpr inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective hmap_W.symm
      rw [hprob_eq]
      exact hSlutsky0.tendsto
    let Y : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun N ω ↦
      Real.sqrt (N : ℝ) • WithLp.toLp 2 fun j : Fin p ↦
        yuleWalkerDiffEstimator p (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N j - ϕ j
    have hY_aem (N : ℕ) : AEMeasurable (Y N) μ := by
      refine (measurable_const_smul (Real.sqrt (N : ℝ))).comp_aemeasurable ?_
      refine (EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.measurable.comp_aemeasurable ?_
      have hvec_aem : AEMeasurable (fun ω ↦ (Mhat N ω)⁻¹.mulVec
          (yuleWalkerDiffRhs p
            (sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N))) μ := by
        have hmulVec_eq : (fun ω ↦ (Mhat N ω)⁻¹.mulVec (yuleWalkerDiffRhs p
            (sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N))) =
            fun ω j ↦ ∑ c : Fin p, (Mhat N ω)⁻¹ j c * yuleWalkerDiffRhs p
              (sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N) c := by
          ext ω j; simp [Matrix.mulVec, dotProduct]
        rw [hmulVec_eq]
        refine aemeasurable_pi_iff.mpr fun j ↦ Finset.aemeasurable_fun_sum _ fun c _ ↦ ?_
        have hinv_rc : AEMeasurable (fun ω ↦ (Mhat N ω)⁻¹ j c) μ :=
          (Continuous.matrix_elem continuous_id j c).measurable.comp_aemeasurable
            (TauCeti.measurable_matrix_inv.comp_aemeasurable (hMhat_aem N))
        have hrhs_c : AEMeasurable (fun ω ↦ yuleWalkerDiffRhs p
            (sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N) c) μ := by
          by_cases hc : c.1 = 0
          · simp_rw [yuleWalkerDiffRhs_zero _ c hc]
            exact (aemeasurable_sampleDiffCorrInt_cor hε (τ N) (μSeg N) N 1).add_const _
          · simp_rw [yuleWalkerDiffRhs_succ _ c hc]
            exact aemeasurable_sampleDiffCorrInt_cor hε (τ N) (μSeg N) N ((c.1 : ℤ) + 1)
        exact hinv_rc.mul hrhs_c
      exact aemeasurable_pi_iff.mpr fun j ↦
        ((aemeasurable_pi_iff.mp hvec_aem j).congr (.of_forall fun ω ↦ by
          simp [yuleWalkerDiffEstimator_def, Mhat, Matrix.mulVec, dotProduct])).sub_const _
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hSlutsky hY_aem fun α hα ↦ ?_
    have hM_eq_ϕ : M.mulVec ϕ = yuleWalkerDiffRhs p ρd :=
      yuleWalkerDiffMatrix_mulVec_eq_rhs_causalAR hWN hσ hp hϕ
    have hdet_lim : Tendsto (fun N ↦ μ.real {ω | ¬ IsUnit (Mhat N ω).det}) atTop (𝓝 0) := by
      have hdet_pos : 0 < |M.det| / 2 := half_pos (abs_pos.mpr (isUnit_iff_ne_zero.mp hM_unit))
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono ?_)
        (tendstoInMeasure_continuousAt_matrix hMhat_lim
          (continuous_id.matrix_det.continuousAt) (|M.det| / 2) hdet_pos)
      intro ω hω
      simp only [Set.mem_ofPred_eq, isUnit_iff_ne_zero, not_not] at hω ⊢
      dsimp only [id]
      rw [hω, zero_sub, abs_neg]; linarith
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono ?_) hdet_lim
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hunit
    have heq : Y N ω = (A N ω).toEuclideanLin (X N ω) := by
      let xω := fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω
      let rdHat := sampleDiffCorrInt xω N
      have hrdHat0 : rdHat 0 = 1 := sampleDiffCorrInt_zero xω N
      have hrdHat_neg : ∀ l : ℤ, rdHat (-l) = rdHat l := fun l ↦ sampleDiffCorrInt_neg xω N l
      have hlin := repairedCor1D_mulVec_sub_eq p ϕ hrdHat0 hrd0 hrdHat_neg hrd_neg
      have hlin_zero : yuleWalkerDiffRhs p ρd - M.mulVec ϕ = 0 := sub_eq_zero.mpr hM_eq_ϕ.symm
      rw [hlin_zero, sub_zero] at hlin
      have hdiff_corr : (fun j : Fin p ↦ rdHat ((j.1 : ℤ) + 1) - ρd ((j.1 : ℤ) + 1)) =
          fun j : Fin p ↦ sampleDiffCorr xω N (j.1 + 1) - ρd ((j.1 : ℤ) + 1) := by
        ext j
        have hj0 : (j.1 : ℤ) + 1 ≠ 0 := by omega
        have hjabs : ((j.1 : ℤ) + 1).natAbs = j.1 + 1 := by omega
        simp [rdHat, sampleDiffCorrInt_def, hj0, hjabs]
      rw [hdiff_corr] at hlin
      have hinv_Mhat : (Mhat N ω)⁻¹ * Mhat N ω = 1 :=
        Matrix.nonsing_inv_mul _ hunit
      have hmul_D : ((Mhat N ω)⁻¹ * D).mulVec
          (fun j : Fin p ↦ sampleDiffCorr xω N (j.1 + 1) - ρd ((j.1 : ℤ) + 1)) =
          fun j : Fin p ↦ yuleWalkerDiffEstimator p xω N j - ϕ j := by
        rw [← Matrix.mulVec_mulVec, ← hlin, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hinv_Mhat,
          Matrix.one_mulVec]
        ext j
        simp [yuleWalkerDiffEstimator_def, Mhat, xω, rdHat]
      dsimp only [Y, X, A]
      rw [map_smul]
      ext j
      simp only [PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      exact congrArg (Real.sqrt (N : ℝ) * ·) (congrFun hmul_D j).symm
    change α ≤ dist (Y N ω) ((A N ω).toEuclideanLin (X N ω)) at hω
    rw [heq, dist_self] at hω
    exact absurd hω (not_le_of_gt hα)

end RepairedCorollary1

/-! ### 4. Joint Non-Vacuity Changepoint Witnesses (AR(1) and AR(2)) -/

section JointWitnesses

private lemma unit_changepoint_props :
    let m : ℕ → ℕ := fun N ↦ if N < 2 then 0 else 1
    let τ : ∀ N, Fin (m N) → ℕ := fun _ _ ↦ 2
    let μSeg : ∀ N, Fin (m N + 1) → ℝ := fun N i ↦ if i.1 = 0 then 0 else 1
    (∀ N, StrictMono (τ N)) ∧
      (∀ N (i : Fin (m N)), 1 < τ N i ∧ τ N i ≤ N) ∧
      (∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ (1 : ℝ)) ∧
      Tendsto (fun N : ℕ ↦ (m N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0) ∧
      (∀ N : ℕ, 2 ≤ N → ∃ hm : m N = 1,
        μSeg N ⟨1, by omega⟩ - μSeg N ⟨0, by omega⟩ = 1) := by
  intro m τ μSeg
  refine ⟨fun N i j hij ↦ ?_, fun N i ↦ ?_, fun N k ↦ ?_, ?_, fun N hN ↦ ?_⟩
  · dsimp only [m] at i j
    by_cases hN : N < 2
    · simp only [hN, ↓reduceIte] at i; exact absurd i.isLt (Nat.not_lt_zero _)
    · have hi := i.isLt; have hj := j.isLt
      simp only [hN, ↓reduceIte] at hi hj
      exact absurd hij (by omega)
  · dsimp only [m] at i; dsimp only [τ]
    by_cases hN : N < 2
    · simp only [hN, ↓reduceIte] at i; exact absurd i.isLt (Nat.not_lt_zero _)
    · exact ⟨by norm_num, by omega⟩
  · dsimp only [μSeg, Fin.val_succ, Fin.val_castSucc]
    have hk0 : k.1 = 0 := by
      dsimp only [m] at k
      by_cases hN : N < 2
      · simp only [hN, ↓reduceIte] at k; exact absurd k.isLt (Nat.not_lt_zero _)
      · have hk := k.isLt
        simp only [hN, ↓reduceIte] at hk
        omega
    simp [hk0]
  · have hsq : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
      simp_rw [one_div]
      exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_) hsq
    have hm1 : (m N : ℝ) ≤ 1 := by dsimp [m]; split_ifs <;> norm_num
    exact div_le_div_of_nonneg_right hm1 (Real.sqrt_nonneg _)
  · have hm : m N = 1 := by dsimp [m]; split_ifs <;> omega
    refine ⟨hm, ?_⟩
    dsimp only [μSeg]
    norm_num

private lemma ar1_half_autocorr_eval :
    let μrad := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    let ϕ : Fin 1 → ℝ := ![1 / 2]
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) rademacherCoordProcess
    let ρε : ℤ → ℝ := fun h ↦ autocovariance ε μrad h / autocovariance ε μrad 0
    let ρd : ℤ → ℝ := fun h ↦
      autocovariance (diffSeries ε) μrad h / autocovariance (diffSeries ε) μrad 0
    IsCausalARPoly (arCharPoly ϕ) ∧ 0 < autocovariance ε μrad 0 ∧
      ρε 0 = 1 ∧ ρε 1 = 1 / 2 ∧ ρε 2 = 1 / 4 ∧ ρε 3 = 1 / 8 ∧
      ρd 0 = 1 ∧ ρd 1 = -1 / 4 := by
  intro μrad ϕ ε ρε ρd
  have hWN := isWhiteNoise_rademacherCoordProcess
  have hchar : arCharPoly ϕ = 1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X := by
    rw [arCharPoly_def, Fin.sum_univ_one]; simp [ϕ]
  have hcausal : IsCausalARPoly (arCharPoly ϕ) := by
    rw [hchar]; exact isCausalARPoly_one_sub_C_mul_X (by norm_num)
  have hψ := hcausal.summable_abs_armaTransferCoeff 1
  have hε := hWN.isWeaklyStationary_causalLinearProcess hψ
  have hγd0 : 0 < autocovariance (diffSeries ε) μrad 0 := by
    rw [show diffSeries ε = fun t ω ↦ ε t ω - ε (t - 1) ω from by
      ext t ω; simp [diffSeries_apply]]
    exact hcausal.autocovariance_sub_lag_one_zero_pos hWN zero_lt_one
  have hγ0_pos : 0 < autocovariance ε μrad 0 := by
    have hv := variance_nonneg (ε 1 + ε 0) μrad
    rw [variance_add (hε.memLp 1) (hε.memLp 0),
      ← hε.autocovariance_zero_eq_variance 1, ← hε.autocovariance_zero_eq_variance 0,
      hε.cov_eq_autocovariance 1 0, sub_zero] at hv
    have hgd0_eq : autocovariance (diffSeries ε) μrad 0 =
        2 * autocovariance ε μrad 0 - 2 * autocovariance ε μrad 1 := by
      dsimp only [ε, μrad]
      rw [autocovariance_diffSeries_eq hε 0, zero_add, zero_sub, hε.autocovariance_neg 1]; ring
    linarith
  have hγ1 : autocovariance ε μrad 1 = (1 / 2 : ℝ) * autocovariance ε μrad 0 := by
    simpa [ε, ϕ] using hcausal.yuleWalker_autocovariance hWN le_rfl le_rfl
  have hrec (t : ℤ) (ht : 0 < t) :
      autocovariance ε μrad t = (1 / 2 : ℝ) * autocovariance ε μrad (t - 1) := by
    have hae : ε t =ᵐ[μrad] (fun ω ↦ (1 / 2 : ℝ) * ε (t - 1) ω) +
        rademacherCoordProcess t := by
      filter_upwards [hcausal.ar_recursion_ae hWN t] with ω hω
      simpa [ε, ϕ, Fin.sum_univ_one] using hω
    rw [autocovariance_apply, TauCeti.covariance_congr_ae hae EventuallyEq.rfl,
      covariance_add_left ((hε.memLp (t - 1)).const_mul _) (hWN.memLp t) (hε.memLp 0),
      covariance_const_mul_left, hε.cov_eq_autocovariance (t - 1) 0, sub_zero,
      hWN.cov_causalLinearProcess_eq_zero_of_lt hψ ht, add_zero]
  have hγ2 : autocovariance ε μrad 2 = (1 / 4 : ℝ) * autocovariance ε μrad 0 := by
    rw [hrec 2 (by norm_num), show (2 : ℤ) - 1 = 1 by decide, hγ1]; ring
  have hγ3 : autocovariance ε μrad 3 = (1 / 8 : ℝ) * autocovariance ε μrad 0 := by
    rw [hrec 3 (by norm_num), show (3 : ℤ) - 1 = 2 by decide, hγ2]; ring
  have hρε0 : ρε 0 = 1 := div_self hγ0_pos.ne'
  have hρε1 : ρε 1 = 1 / 2 := by
    dsimp only [ρε]; rw [hγ1, mul_div_cancel_right₀ _ hγ0_pos.ne']
  have hρε2 : ρε 2 = 1 / 4 := by
    dsimp only [ρε]; rw [hγ2, mul_div_cancel_right₀ _ hγ0_pos.ne']
  have hρε3 : ρε 3 = 1 / 8 := by
    dsimp only [ρε]; rw [hγ3, mul_div_cancel_right₀ _ hγ0_pos.ne']
  have hρd0 : ρd 0 = 1 := div_self hγd0.ne'
  have hρd1 : ρd 1 = -1 / 4 := by
    have hd1 : autocovariance (diffSeries ε) μrad 1 =
        2 * autocovariance ε μrad 1 - autocovariance ε μrad 2 - autocovariance ε μrad 0 := by
      rw [autocovariance_diffSeries_eq hε 1]; dsimp only [ε, μrad]; norm_num
    have hd0 : autocovariance (diffSeries ε) μrad 0 =
        2 * autocovariance ε μrad 0 - 2 * autocovariance ε μrad 1 := by
      rw [autocovariance_diffSeries_eq hε 0, zero_add, zero_sub, hε.autocovariance_neg 1]; ring
    dsimp only [ρd, ε, μrad]; rw [hd1, hd0, hγ1, hγ2]
    field_simp [hγ0_pos.ne']; ring
  exact ⟨hcausal, hγ0_pos, hρε0, hρε1, hρε2, hρε3, hρd0, hρd1⟩

/-- Joint non-vacuity witness for repaired Theorem 1 (`k = 2`) and repaired Corollary 1
(`p = 1`) on the nontrivial probability space `ℤ → Bool` for the causal $\mathrm{AR}(1)$ model
$\epsilon_t = \frac{1}{2}\epsilon_{t-1} + Z_t$ contaminated by a nonzero unit mean shift
($\Delta = 1$) at $t = 2$ for every $N \ge 2$. Both asymptotic covariance matrices are positive
semidefinite and strictly nonzero ($\Sigma_{1,00} \ge 9/16$ and $\Sigma_{2,00} \ge 9/4$). -/
theorem exists_nontrivial_ar1_changepoint_asymptotic_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (Z : ℤ → Ω → ℝ) (ϕ : Fin 1 → ℝ)
      (m : ℕ → ℕ) (τ : ∀ N, Fin (m N) → ℕ) (μSeg : ∀ N, Fin (m N + 1) → ℝ)
      (S₁ : Matrix (Fin 2) (Fin 2) ℝ) (S₂ : Matrix (Fin 1) (Fin 1) ℝ),
      Nontrivial Ω ∧
        iIndepFun Z μ ∧ (∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) ∧
        (∫ ω, Z 0 ω ∂μ = 0) ∧ Var[Z 0; μ] = 1 ∧ MemLp (Z 0) 4 μ ∧
        ϕ = ![1 / 2] ∧ IsCausalARPoly (arCharPoly ϕ) ∧
        (∀ N, StrictMono (τ N)) ∧
        (∀ N (i : Fin (m N)), 1 < τ N i ∧ τ N i ≤ N) ∧
        (∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ (1 : ℝ)) ∧
        Tendsto (fun N : ℕ ↦ (m N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0) ∧
        (∀ N : ℕ, 2 ≤ N → ∃ hm : m N = 1,
          μSeg N ⟨1, by omega⟩ - μSeg N ⟨0, by omega⟩ = 1) ∧
        S₁.PosSemidef ∧ S₁ ≠ 0 ∧ 9 / 16 ≤ S₁ 0 0 ∧
        S₂.PosSemidef ∧ S₂ ≠ 0 ∧ 9 / 4 ≤ S₂ 0 0 ∧
        (let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
         let ρd : ℤ → ℝ := fun h ↦
           autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0
         TendstoInDistribution
           (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun h : Fin 2 ↦
             sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (h.1 + 1) -
               ρd ((h.1 : ℤ) + 1)) atTop
           (id : EuclideanSpace ℝ (Fin 2) → _) (fun _ ↦ μ) (multivariateGaussian 0 S₁) ∧
         TendstoInDistribution
           (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun j : Fin 1 ↦
             yuleWalkerDiffEstimator 1 (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N j - ϕ j)
           atTop (id : EuclideanSpace ℝ (Fin 1) → _) (fun _ ↦ μ) (multivariateGaussian 0 S₂)) := by
  let μrad := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  rcases rademacherCoordProcess_iid_cor with ⟨hind, hident, hmean, hvar, hmem4⟩
  let ϕ : Fin 1 → ℝ := ![1 / 2]
  let m : ℕ → ℕ := fun N ↦ if N < 2 then 0 else 1
  let τ : ∀ N, Fin (m N) → ℕ := fun _ _ ↦ 2
  let μSeg : ∀ N, Fin (m N + 1) → ℝ := fun N i ↦ if i.1 = 0 then 0 else 1
  rcases unit_changepoint_props with ⟨hτ, hτ_bds, hjump, hm_sqrt, hm_nontriv⟩
  rcases ar1_half_autocorr_eval with ⟨hcausal, hγ0_pos, hρε0, hρε1, hρε2, hρε3, _, hρd1⟩
  have hWN := isWhiteNoise_rademacherCoordProcess
  have hψ := hcausal.summable_abs_armaTransferCoeff 1
  have hε := hWN.isWeaklyStationary_causalLinearProcess hψ
  let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) rademacherCoordProcess
  let ρε : ℤ → ℝ := fun h ↦ autocovariance ε μrad h / autocovariance ε μrad 0
  let ρd : ℤ → ℝ := fun h ↦
    autocovariance (diffSeries ε) μrad h / autocovariance (diffSeries ε) μrad 0
  have hρε_val0 : ρε 0 = 1 := by dsimp only [ρε, ε, ϕ]; exact hρε0
  have hρε_val1 : ρε 1 = 1 / 2 := by dsimp only [ρε, ε, ϕ]; exact hρε1
  have hρε_val2 : ρε 2 = 1 / 4 := by dsimp only [ρε, ε, ϕ]; exact hρε2
  have hρε_val3 : ρε 3 = 1 / 8 := by dsimp only [ρε, ε, ϕ]; exact hρε3
  have hρε_neg1 : ρε (-1) = 1 / 2 := by
    dsimp only [ρε, ε]
    rw [hε.autocovariance_neg 1]
    exact hρε_val1
  have hρε_sq : Summable (fun h : ℤ ↦ ρε h ^ 2) := by
    have hsq := summable_sq_autocovariance_causalLinearProcess hWN hψ
    have heq : (fun h : ℤ ↦ ρε h ^ 2) =
        fun h ↦ (autocovariance ε μrad 0)⁻¹ ^ 2 * autocovariance ε μrad h ^ 2 := by
      ext h; dsimp only [ρε]; rw [div_eq_inv_mul, mul_pow]
    rw [heq]; exact hsq.mul_left _
  let S₁ := repairedTheorem1Cov 2 ρε
  let S₂ := repairedCorollary1Cov 1 ϕ ρε ρd
  have hS₁_psd : S₁.PosSemidef := by
    dsimp only [S₁]
    rw [repairedTheorem1Cov_def]
    exact posSemidef_mul_mul_transpose (posSemidef_bartlettAutocorrCovMatrix 3 hρε_sq) _
  have hS₂_psd : S₂.PosSemidef := by
    dsimp only [S₂]
    rw [repairedCorollary1Cov_def]
    exact posSemidef_mul_mul_transpose (posSemidef_bartlettAutocorrCovMatrix 2 hρε_sq) _
  have hJ10 : repairedTheorem1J 2 (fun h : ℕ ↦ ρε (h : ℤ)) 0 0 = 3 / 2 ∧
      repairedTheorem1J 2 (fun h : ℕ ↦ ρε (h : ℤ)) 0 1 = -1 ∧
      repairedTheorem1J 2 (fun h : ℕ ↦ ρε (h : ℤ)) 0 2 = 0 := by
    simp only [repairedTheorem1J_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [hρε_val0, hρε_val1, hρε_val2]
    norm_num
  have hJ20 : repairedTheorem1J 1 (fun h : ℕ ↦ ρε (h : ℤ)) 0 0 = 3 / 2 ∧
      repairedTheorem1J 1 (fun h : ℕ ↦ ρε (h : ℤ)) 0 1 = -1 := by
    simp only [repairedTheorem1J_apply, Fin.val_zero, Fin.val_one, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [hρε_val0, hρε_val1, hρε_val2]
    norm_num
  have hS₁_00 : 9 / 16 ≤ S₁ 0 0 := by
    let e₀ : Fin 2 → ℝ := ![1, 0]
    let J₁ := repairedTheorem1J 2 (fun h : ℕ ↦ ρε (h : ℤ))
    let x : Fin 3 → ℝ := J₁ᵀ.mulVec e₀
    have hcov₁ : S₁ = J₁ * bartlettAutocorrCovMatrix 3 ρε * J₁ᵀ := by
      dsimp only [S₁, J₁]; rw [repairedTheorem1Cov_def]
    have hquad : S₁ 0 0 = dotProduct x ((bartlettAutocorrCovMatrix 3 ρε).mulVec x) := by
      have he : S₁ 0 0 = dotProduct e₀ (S₁.mulVec e₀) := by
        simp [e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [he, hcov₁, Matrix.mul_assoc J₁ (bartlettAutocorrCovMatrix 3 ρε) J₁ᵀ,
        ← Matrix.mulVec_mulVec _ J₁ (bartlettAutocorrCovMatrix 3 ρε * J₁ᵀ),
        ← Matrix.mulVec_mulVec _ (bartlettAutocorrCovMatrix 3 ρε) J₁ᵀ,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hx_val : x 0 = 3 / 2 ∧ x 1 = -1 ∧ x 2 = 0 := by
      simp only [x, J₁, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, e₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
        add_zero, hJ10.1, hJ10.2.1, hJ10.2.2, and_self]
    rw [hquad]
    have hge := bartlettAutocorrCovMatrix_quad_form_ge_zero_term (K := 3) hρε_sq x
    have hval : (∑ i : Fin 3, x i * (ρε (1 + ((i : ℤ) + 1)) + ρε (1 - ((i : ℤ) + 1)) -
        2 * ρε ((i : ℤ) + 1) * ρε 1)) ^ 2 = 9 / 16 := by
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hx_val.1, hx_val.2.1, hx_val.2.2,
        Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      norm_num [show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) + 2 = 3 by rfl,
        show (1 : ℤ) - 1 = 0 by rfl, show (1 : ℤ) - 2 = -1 by rfl]
      rw [hρε_val2, hρε_val0, hρε_val1, hρε_val3, hρε_neg1]
      norm_num
    simpa only [Nat.cast_zero, zero_add] using hval.symm.trans_le hge
  have hS₂_00 : 9 / 4 ≤ S₂ 0 0 := by
    have hM1 : yuleWalkerDiffMatrix 1 ρd = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
      ext i j; fin_cases i; fin_cases j; exact yuleWalkerDiffMatrix_zero_zero ρd 0 0 rfl rfl
    have hMinv : (yuleWalkerDiffMatrix 1 ρd)⁻¹ = Matrix.of fun _ _ ↦ (2 : ℝ) := by
      rw [hM1]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    have hD1 : repairedCor1D 1 ϕ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    let e₀ : Fin 1 → ℝ := ![1]
    let M₀ : Matrix (Fin 1) (Fin 2) ℝ :=
      (yuleWalkerDiffMatrix 1 ρd)⁻¹ * repairedCor1D 1 ϕ *
        repairedTheorem1J 1 (fun h : ℕ ↦ ρε (h : ℤ))
    let x : Fin 2 → ℝ := M₀ᵀ.mulVec e₀
    have hcov_eq : S₂ = M₀ * bartlettAutocorrCovMatrix 2 ρε * M₀ᵀ := by
      dsimp only [S₂, M₀]; rw [repairedCorollary1Cov_def]
    have hquad : S₂ 0 0 = dotProduct x ((bartlettAutocorrCovMatrix 2 ρε).mulVec x) := by
      have he : S₂ 0 0 = dotProduct e₀ (S₂.mulVec e₀) := by
        simp [e₀, dotProduct, Matrix.mulVec]
      rw [he, hcov_eq, Matrix.mul_assoc M₀ (bartlettAutocorrCovMatrix 2 ρε) M₀ᵀ,
        ← Matrix.mulVec_mulVec _ M₀ (bartlettAutocorrCovMatrix 2 ρε * M₀ᵀ),
        ← Matrix.mulVec_mulVec _ (bartlettAutocorrCovMatrix 2 ρε) M₀ᵀ,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hx_val : x 0 = 3 ∧ x 1 = -2 := by
      simp only [x, M₀, hMinv, hD1, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one, e₀,
        Matrix.cons_val_zero, mul_one, hJ20.1, hJ20.2]
      norm_num
    rw [hquad]
    have hge := bartlettAutocorrCovMatrix_quad_form_ge_zero_term (K := 2) hρε_sq x
    have hval : (∑ i : Fin 2, x i * (ρε (1 + ((i : ℤ) + 1)) + ρε (1 - ((i : ℤ) + 1)) -
        2 * ρε ((i : ℤ) + 1) * ρε 1)) ^ 2 = 9 / 4 := by
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one, hx_val.1, hx_val.2, Nat.cast_zero, Nat.cast_one]
      norm_num [show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) + 2 = 3 by rfl,
        show (1 : ℤ) - 1 = 0 by rfl, show (1 : ℤ) - 2 = -1 by rfl]
      rw [hρε_val2, hρε_val0, hρε_val1, hρε_val3, hρε_neg1]
      norm_num
    simpa only [Nat.cast_zero, zero_add] using hval.symm.trans_le hge
  have hS₁_ne : S₁ ≠ 0 := fun h ↦ by
    have h0 := hS₁_00.trans_eq (congrFun (congrFun h 0) 0); norm_num at h0
  have hS₂_ne : S₂ ≠ 0 := fun h ↦ by
    have h0 := hS₂_00.trans_eq (congrFun (congrFun h 0) 0); norm_num at h0
  refine ⟨ℤ → Bool, inferInstance, μrad, inferInstance, rademacherCoordProcess, ϕ, m, τ, μSeg,
    S₁, S₂, inferInstance, hind, hident, hmean, hvar, hmem4, rfl, hcausal, hτ, hτ_bds, hjump,
    hm_sqrt, hm_nontriv, hS₁_psd, hS₁_ne, hS₁_00, hS₂_psd, hS₂_ne, hS₂_00, ?_, ?_⟩
  · exact repairedTheorem1 hind hident hmean hvar hmem4 zero_lt_one hcausal
      (by norm_num : (0 : ℝ) ≤ 1) hτ hτ_bds hjump hm_sqrt 2 HasLaw.id
  · exact repairedCorollary1 hind hident hmean hvar hmem4 zero_lt_one hcausal
      (by norm_num : (0 : ℝ) ≤ 1) hτ hτ_bds hjump hm_sqrt HasLaw.id

/-- Joint non-vacuity witness for repaired Theorem 1 (`k = 2`) and repaired Corollary 1
(`p = 2`) on the nontrivial probability space `ℤ → Bool` for the causal $\mathrm{AR}(2)$ model
$\epsilon_t = \frac{1}{2}\epsilon_{t-1} + \frac{1}{4}\epsilon_{t-2} + Z_t$ contaminated by a
nonzero unit mean shift ($\Delta = 1$) at $t = 2$ for every $N \ge 2$, where the Jacobian matrix
$\mathbf{D} = \begin{pmatrix} 1 & 0 \\ -1/2 & 1 \end{pmatrix} \neq \mathbf{I}_2$. -/
theorem exists_nontrivial_ar2_changepoint_asymptotic_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (Z : ℤ → Ω → ℝ) (ϕ : Fin 2 → ℝ)
      (m : ℕ → ℕ) (τ : ∀ N, Fin (m N) → ℕ) (μSeg : ∀ N, Fin (m N + 1) → ℝ)
      (S₁ : Matrix (Fin 2) (Fin 2) ℝ) (S₂ : Matrix (Fin 2) (Fin 2) ℝ),
      Nontrivial Ω ∧
        iIndepFun Z μ ∧ (∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) ∧
        (∫ ω, Z 0 ω ∂μ = 0) ∧ Var[Z 0; μ] = 1 ∧ MemLp (Z 0) 4 μ ∧
        ϕ = ![1 / 2, 1 / 4] ∧ IsCausalARPoly (arCharPoly ϕ) ∧
        repairedCor1D 2 ϕ = Matrix.of ![![1, 0], ![-1 / 2, 1]] ∧
        repairedCor1D 2 ϕ ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        (∀ N, StrictMono (τ N)) ∧
        (∀ N (i : Fin (m N)), 1 < τ N i ∧ τ N i ≤ N) ∧
        (∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ (1 : ℝ)) ∧
        Tendsto (fun N : ℕ ↦ (m N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0) ∧
        (∀ N : ℕ, 2 ≤ N → ∃ hm : m N = 1,
          μSeg N ⟨1, by omega⟩ - μSeg N ⟨0, by omega⟩ = 1) ∧
        S₁.PosSemidef ∧ S₂.PosSemidef ∧
        (let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
         let ρd : ℤ → ℝ := fun h ↦
           autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0
         TendstoInDistribution
           (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun h : Fin 2 ↦
             sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (h.1 + 1) -
               ρd ((h.1 : ℤ) + 1)) atTop
           (id : EuclideanSpace ℝ (Fin 2) → _) (fun _ ↦ μ) (multivariateGaussian 0 S₁) ∧
         TendstoInDistribution
           (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun j : Fin 2 ↦
             yuleWalkerDiffEstimator 2 (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N j - ϕ j)
           atTop (id : EuclideanSpace ℝ (Fin 2) → _) (fun _ ↦ μ) (multivariateGaussian 0 S₂)) := by
  let μrad := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  rcases rademacherCoordProcess_iid_cor with ⟨hind, hident, hmean, hvar, hmem4⟩
  let ϕ : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  have hcausal : IsCausalARPoly (arCharPoly ϕ) := by
    rw [isCausalARPoly_iff]
    refine ⟨by simp [coeff_arCharPoly_zero], fun z hz ↦ ?_⟩
    by_contra! hle
    have hpoly : (1 : ℂ) - ((1 / 2 : ℂ) * z + (1 / 4 : ℂ) * z ^ 2) = 0 := by
      simpa [arCharPoly_def, Fin.sum_univ_two, ϕ, sub_add_eq_sub_sub] using hz
    have h1 : (1 : ℂ) = (1 / 2 : ℂ) * z + (1 / 4 : ℂ) * z ^ 2 := sub_eq_zero.mp hpoly
    have hnorm : (1 : ℝ) ≤ (1 / 2 : ℝ) * ‖z‖ + (1 / 4 : ℝ) * ‖z‖ ^ 2 := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
        _ = ‖(1 / 2 : ℂ) * z + (1 / 4 : ℂ) * z ^ 2‖ := by rw [← h1]
        _ ≤ ‖(1 / 2 : ℂ) * z‖ + ‖(1 / 4 : ℂ) * z ^ 2‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖z‖ + (1 / 4 : ℝ) * ‖z‖ ^ 2 := by
            rw [norm_mul, norm_mul, norm_pow]; norm_num
    nlinarith [sq_nonneg ‖z‖, norm_nonneg z]
  have hD_eq : repairedCor1D 2 ϕ = Matrix.of ![![1, 0], ![-1 / 2, 1]] := by
    rw [repairedCor1D_two]; simp [ϕ]; norm_num
  have hD_ne : repairedCor1D 2 ϕ ≠ (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun h ↦ by
    rw [hD_eq] at h
    have h10 := congrFun (congrFun h 1) 0
    norm_num at h10
  let m : ℕ → ℕ := fun N ↦ if N < 2 then 0 else 1
  let τ : ∀ N, Fin (m N) → ℕ := fun _ _ ↦ 2
  let μSeg : ∀ N, Fin (m N + 1) → ℝ := fun N i ↦ if i.1 = 0 then 0 else 1
  rcases unit_changepoint_props with ⟨hτ, hτ_bds, hjump, hm_sqrt, hm_nontriv⟩
  have hWN := isWhiteNoise_rademacherCoordProcess
  have hψ := hcausal.summable_abs_armaTransferCoeff 1
  let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) rademacherCoordProcess
  let ρε : ℤ → ℝ := fun h ↦ autocovariance ε μrad h / autocovariance ε μrad 0
  let ρd : ℤ → ℝ := fun h ↦
    autocovariance (diffSeries ε) μrad h / autocovariance (diffSeries ε) μrad 0
  have hρε_sq : Summable (fun h : ℤ ↦ ρε h ^ 2) := by
    have hsq := summable_sq_autocovariance_causalLinearProcess hWN hψ
    have heq : (fun h : ℤ ↦ ρε h ^ 2) =
        fun h ↦ (autocovariance ε μrad 0)⁻¹ ^ 2 * autocovariance ε μrad h ^ 2 := by
      ext h; dsimp only [ρε]; rw [div_eq_inv_mul, mul_pow]
    rw [heq]; exact hsq.mul_left _
  let S₁ := repairedTheorem1Cov 2 ρε
  let S₂ := repairedCorollary1Cov 2 ϕ ρε ρd
  have hS₁_psd : S₁.PosSemidef := by
    dsimp only [S₁]
    rw [repairedTheorem1Cov_def]
    exact posSemidef_mul_mul_transpose (posSemidef_bartlettAutocorrCovMatrix 3 hρε_sq) _
  have hS₂_psd : S₂.PosSemidef := by
    dsimp only [S₂]
    rw [repairedCorollary1Cov_def]
    exact posSemidef_mul_mul_transpose (posSemidef_bartlettAutocorrCovMatrix 3 hρε_sq) _
  refine ⟨ℤ → Bool, inferInstance, μrad, inferInstance, rademacherCoordProcess, ϕ, m, τ, μSeg,
    S₁, S₂, inferInstance, hind, hident, hmean, hvar, hmem4, rfl, hcausal, hD_eq, hD_ne,
    hτ, hτ_bds, hjump, hm_sqrt, hm_nontriv, hS₁_psd, hS₂_psd, ?_, ?_⟩
  · exact repairedTheorem1 hind hident hmean hvar hmem4 zero_lt_one hcausal
      (by norm_num : (0 : ℝ) ≤ 1) hτ hτ_bds hjump hm_sqrt 2 HasLaw.id
  · exact repairedCorollary1 hind hident hmean hvar hmem4 zero_lt_one hcausal
      (by norm_num : (0 : ℝ) ≤ 1) hτ hτ_bds hjump hm_sqrt HasLaw.id

end JointWitnesses

end Papers.arxiv_2102_10669
