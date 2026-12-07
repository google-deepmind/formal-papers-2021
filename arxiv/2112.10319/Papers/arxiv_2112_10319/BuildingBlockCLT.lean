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

public import Papers.arxiv_2112_10319.BuildingBlockAsymptotics
public import Papers.arxiv_2112_10319.BuildingBlockMoments

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Papers.arxiv_2112_10319.FilteredNoiseMoments
import Papers.arxiv_2112_10319.StochasticBounds
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Joint Building-Block Central Limit Theorem and Limit Gaussian Covariances

This module proves the joint Gaussian central limit theorem of Section II Theorem 1 (eq. (9)) and
Appendix A.1 of `arXiv:2112.10319v2` under standard Lean axioms, together with the covariance
identities (eqs. (10a)–(10f)) on any limit Gaussian random vector $Z \sim \mathcal{N}(0, Q_s)$:

1. **Joint Gaussian CLT (Theorem 1, eq. (9)) & positive semidefiniteness of $Q_s$**:
   `posSemidef_buildingBlockCovMatrix`, `tendstoInDistribution_stationaryBuildingBlock_prod`,
   `tendstoInDistribution_stationaryBuildingBlock`, `tendstoInDistribution_firBuildingBlock`,
   `tendstoInDistribution_stationaryBuildingBlock_hasLaw`,
   `tendstoInDistribution_stationaryBuildingBlockTuple`,
   `tendstoInDistribution_firBuildingBlock_hasLaw`, and
   `tendstoInDistribution_firBuildingBlockTuple`.
2. **Limit Gaussian covariance identities (eqs. (10a)–(10f))**:
   mean-zero, Kronecker, and cross-covariance identities on any `HasLaw Z (multivariateGaussian 0
   (buildingBlockCovMatrix ...)) P'`.

## Source correspondence

- Section II, Theorem 1 (`\label{thm:as and d convergence for terms of ls estimator}`, eq. (9)
  and eqs. (10a)–(10f), lines 309–329; Appendix A.1, lines 664–860).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal Kronecker Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2112_10319.FIRLeastSquares

/-! ### 3. Joint Gaussian CLT and Positive Semidefiniteness of $Q_s$ (Theorem 1 Eq. 9) -/

section JointCLT

private lemma sqrt_mul_inv_nat_eq (N : ℕ) :
    Real.sqrt (N : ℝ) * (N : ℝ)⁻¹ = (Real.sqrt (N : ℝ))⁻¹ := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  have hs := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  conv_lhs => rhs; rw [← Real.mul_self_sqrt (Nat.cast_nonneg N), mul_inv]
  rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]

private lemma inv_sqrt_mul_nat_eq (N : ℕ) :
    (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN; · simp
  have hs := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
  conv_lhs => rhs; rw [← Real.mul_self_sqrt (Nat.cast_nonneg N)]
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private lemma mul_sqrt_mul_sqrt_eq (a b : ℝ) (N : ℕ) :
    (Real.sqrt (N : ℝ) * a) * (Real.sqrt (N : ℝ) * b) = (N : ℝ) * (a * b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg N)]

private lemma rpow_le_one_add_rpow {y r p : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) (hrp : r ≤ p) :
    y ^ r ≤ 1 + y ^ p := by
  by_cases hy1 : y ≤ 1
  · linarith [Real.rpow_le_one hy hy1 hr, Real.rpow_nonneg hy p]
  · linarith [Real.rpow_le_rpow_of_exponent_le (not_le.mp hy1).le hrp]

private lemma isMDependentArray_congr {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {L : ℕ} {x y : ℕ → ℕ → Ω → E} {μ : Measure Ω}
    (hx : IsMDependentArray L x μ) (hxy : ∀ N t, t ∈ Finset.Icc 1 N → x N t =ᵐ[μ] y N t) :
    IsMDependentArray L y μ := by
  rw [isMDependentArray_iff] at hx ⊢; intro N s t hs hst ht hgap
  refine (hx N s t hs hst ht hgap).congr
    ((ae_all_iff.mpr fun (i : Icc 1 s) ↦
      hxy N i.1 (Finset.mem_Icc.mpr ⟨i.2.1, i.2.2.trans (hst.le.trans ht)⟩)).mono
        fun _ hω ↦ funext hω)
    ((ae_all_iff.mpr fun (j : Icc t N) ↦
      hxy N j.1 (Finset.mem_Icc.mpr ⟨(hs.trans hst.le).trans j.2.1, j.2.2⟩)).mono
        fun _ hω ↦ funext hω)

private def truncFilter (h : ℕ → ℝ) (M k : ℕ) : ℝ := if k ≤ M then h k else 0

private def tailFilter (h : ℕ → ℝ) (M k : ℕ) : ℝ := if M < k then h k else 0

private lemma causalLinearProcess_trunc_eq {Ω : Type*} (h : ℕ → ℝ) (M : ℕ)
    (x : ℤ → Ω → ℝ) (z : ℤ) (ω : Ω) :
    causalLinearProcess (truncFilter h M) x z ω =
      ∑ k : Fin (M + 1), h k.1 * x (z - (k.1 : ℤ)) ω := by
  rw [causalLinearProcess_apply, tsum_eq_sum (s := Finset.range (M + 1))]
  · have hsum_eq : (∑ k ∈ Finset.range (M + 1), truncFilter h M k * x (z - (k : ℤ)) ω) =
        ∑ k ∈ Finset.range (M + 1), h k * x (z - (k : ℤ)) ω :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [truncFilter, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    rw [hsum_eq]
    exact (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ h k * x (z - (k : ℤ)) ω) (M + 1)).symm
  · intro k hk; have : ¬ k ≤ M := by rw [Finset.mem_range] at hk; omega
    simp [truncFilter, this]

private lemma summable_abs_truncFilter {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|)) (M : ℕ) :
    Summable (fun k : ℕ ↦ |truncFilter h M k|) ∧
      ∑' k : ℕ, |truncFilter h M k| ≤ ∑' k : ℕ, |h k| := by
  have hle (k : ℕ) : |truncFilter h M k| ≤ |h k| := by dsimp [truncFilter]; split_ifs <;> simp
  have hs := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hh
  exact ⟨hs, Summable.tsum_le_tsum hle hs hh⟩

private lemma summable_abs_tailFilter {h : ℕ → ℝ} (hh : Summable (fun k : ℕ ↦ |h k|)) (M : ℕ) :
    Summable (fun k : ℕ ↦ |tailFilter h M k|) ∧
      ∑' k : ℕ, |tailFilter h M k| = ∑' k : ℕ, |h (k + (M + 1))| ∧
      ∑' k : ℕ, |tailFilter h M k| ≤ ∑' k : ℕ, |h k| := by
  have hle (k : ℕ) : |tailFilter h M k| ≤ |h k| := by dsimp [tailFilter]; split_ifs <;> simp
  have hhas : HasSum (fun k : ℕ ↦ |tailFilter h M k|) (∑' k : ℕ, |h (k + (M + 1))|) := by
    rw [← hasSum_nat_add_iff' (M + 1), Finset.sum_eq_zero fun i hi ↦ by
        have : ¬ M < i := by rw [Finset.mem_range] at hi; omega
        simp [tailFilter, this], sub_zero,
      show (fun k : ℕ ↦ |tailFilter h M (k + (M + 1))|) = fun k ↦ |h (k + (M + 1))| by
        ext k; simp [tailFilter, show M < k + (M + 1) by omega]]
    exact ((summable_nat_add_iff (M + 1)).mpr hh).hasSum
  exact ⟨hhas.summable, hhas.tsum_eq, Summable.tsum_le_tsum hle hhas.summable hh⟩

private lemma sum_Icc_nat_eq_int {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℤ → α) :
    (∑ t ∈ Finset.Icc 1 N, f (t : ℤ)) = ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), f t :=
  Finset.sum_bij (fun t _ ↦ (t : ℤ))
    (fun t ht ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
      by have := (Finset.mem_Icc.mp ht).2; omega⟩)
    (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    (fun k hk ↦ ⟨k.toNat, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hk; omega,
      by have := Finset.mem_Icc.mp hk; omega⟩, by have := Finset.mem_Icc.mp hk; omega⟩)
    fun _ _ ↦ rfl

private lemma memLp_toLp_two {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ WithLp.toLp 2 (fun i ↦ f i ω)) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm
    ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp_aestronglyMeasurable
      (aestronglyMeasurable_iff_aemeasurable.mpr
        (aemeasurable_pi_iff.mpr fun i ↦ (hf i).aemeasurable)))]
  simp_rw [fun ω ↦ show ‖WithLp.toLp 2 (fun i ↦ f i ω)‖ ^ 2 = ∑ i : ι, (f i ω) ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]; simp [sq]]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).integrable_sq

private lemma isIndependent_fst_prodNoiseLift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) {x₀ v : ℤ → Ω → ℝ}
    (hx₀ : ∀ t : ℤ, AEMeasurable (x₀ t) P) (hv : ∀ t : ℤ, AEMeasurable (v t) P) :
    IsIndependentFIRInputNoise n (fun t (p : Ω × Ω) ↦ x₀ t p.1) (prodNoiseLift v)
      (P.prod P) := fun N ↦
  indepFun_prod₀ (AEMeasurable.of_eval fun (i : Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1)) ↦ hx₀ i.1)
    (AEMeasurable.of_eval fun (j : Set.Icc (1 : ℤ) (N : ℤ)) ↦ hv j.1)

private lemma identDistrib_prodInputLift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℤ → Ω → ℝ} (hf : ∀ t : ℤ, AEMeasurable (f t) P) (t : ℤ) :
    IdentDistrib (prodInputLift f t) (f t) (P.prod P) P := by
  have hf' : AEMeasurable (f t) (Measure.map Prod.fst (P.prod P)) := by
    rw [measurePreserving_fst.map_eq]; exact hf t
  refine ⟨hf'.comp_measurable measurable_fst, hf t, ?_⟩
  rw [show prodInputLift f t = f t ∘ Prod.fst from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hf' measurable_fst.aemeasurable,
    measurePreserving_fst.map_eq]

private lemma identDistrib_prodNoiseLift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℤ → Ω → ℝ} (hv : ∀ t : ℤ, AEMeasurable (v t) P) (t : ℤ) :
    IdentDistrib (prodNoiseLift v t) (v t) (P.prod P) P := by
  have hv' : AEMeasurable (v t) (Measure.map Prod.snd (P.prod P)) := by
    rw [measurePreserving_snd.map_eq]; exact hv t
  refine ⟨hv'.comp_measurable measurable_snd, hv t, ?_⟩
  rw [show prodNoiseLift v t = v t ∘ Prod.snd from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hv' measurable_snd.aemeasurable,
    measurePreserving_snd.map_eq]

private lemma stationaryBuildingBlock_eq_sum {Ω : Type*} {n N : ℕ} (hN : 1 ≤ N)
    (x v : ℤ → Ω → ℝ) (σ_e_sq σ_sq : ℝ) (α : ℕ → ℝ) (ω : Ω) :
    buildingBlockVec (stationaryBuildingBlockSample n N x v σ_e_sq σ_sq α ω) =
      ∑ t ∈ Finset.Icc 1 N, (Real.sqrt (N : ℝ))⁻¹ • WithLp.toLp 2 fun idx ↦ match idx with
        | Sum.inl (i, j) =>
            x ((t : ℤ) - 1 - (i : ℤ)) ω * x ((t : ℤ) - 1 - (j : ℤ)) ω -
              inputCovMatrix n σ_e_sq α i j
        | Sum.inr (Sum.inl i) => x ((t : ℤ) - 1 - (i : ℤ)) ω * v (t : ℤ) ω
        | Sum.inr (Sum.inr ()) => v (t : ℤ) ω * v (t : ℤ) ω - σ_sq := by
  have hshift : ∀ k ∈ Finset.Icc 1 N, ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := fun k hk ↦ by
    have := (Finset.mem_Icc.mp hk).1; omega
  ext idx; symm; change (EuclideanSpace.proj (𝕜 := ℝ) idx) (∑ t ∈ Finset.Icc 1 N, _) = _
  rw [map_sum]
  have hproj (w : EuclideanSpace ℝ (BuildingBlockIdx n)) :
      (EuclideanSpace.proj (𝕜 := ℝ) idx) w = w idx := rfl
  simp_rw [hproj, PiLp.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  rcases idx with ⟨i, j⟩ | i | u
  · simp only [buildingBlockVec_apply_inl, stationaryBuildingBlockSample_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, stationaryDesignMatrix_apply,
      smul_eq_mul]
    rw [fin_sum_eq_Icc_nat N (fun r ↦ x ((r : ℤ) - (i : ℤ)) ω * x ((r : ℤ) - (j : ℤ)) ω)]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show N + 1 - 1 = N by omega, nsmul_eq_mul]
    have hsum_lhs : (∑ k ∈ Finset.Icc 1 N, x ((k : ℤ) - 1 - (i : ℤ)) ω *
        x ((k : ℤ) - 1 - (j : ℤ)) ω) =
        ∑ k ∈ Finset.Icc 1 N, x (((k - 1 : ℕ) : ℤ) - (i : ℤ)) ω *
          x (((k - 1 : ℕ) : ℤ) - (j : ℤ)) ω :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hshift k hk]
    rw [hsum_lhs, mul_sub, mul_sub, ← mul_assoc (Real.sqrt (N : ℝ))⁻¹, inv_sqrt_mul_nat_eq,
      ← mul_assoc (Real.sqrt (N : ℝ)), sqrt_mul_inv_nat_eq]
  · simp only [buildingBlockVec_apply_inr_inl, stationaryBuildingBlockSample_apply, Pi.smul_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, stationaryDesignMatrix_apply,
      firNoiseVec_apply, smul_eq_mul]
    rw [fin_sum_eq_Icc_nat N (fun r ↦ x ((r : ℤ) - (i : ℤ)) ω * v ((r : ℤ) + 1) ω),
      ← mul_assoc, sqrt_mul_inv_nat_eq]
    congr 1; exact Finset.sum_congr rfl fun k hk ↦ by rw [hshift k hk, sub_add_cancel]
  · cases u
    simp only [buildingBlockVec_apply_inr_inr, stationaryBuildingBlockSample_apply, dotProduct,
      firNoiseVec_apply]
    rw [fin_sum_eq_Icc_nat N (fun r ↦ v ((r : ℤ) + 1) ω * v ((r : ℤ) + 1) ω)]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show N + 1 - 1 = N by omega, nsmul_eq_mul]
    have hsum_lhs : (∑ k ∈ Finset.Icc 1 N, v (k : ℤ) ω * v (k : ℤ) ω) =
        ∑ k ∈ Finset.Icc 1 N, v (((k - 1 : ℕ) : ℤ) + 1) ω * v (((k - 1 : ℕ) : ℤ) + 1) ω :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hshift k hk, sub_add_cancel]
    rw [hsum_lhs, div_eq_inv_mul, mul_sub, mul_sub, ← mul_assoc (Real.sqrt (N : ℝ))⁻¹,
      inv_sqrt_mul_nat_eq, ← mul_assoc (Real.sqrt (N : ℝ)), sqrt_mul_inv_nat_eq]

private lemma tendsto_stationary_buildingBlock_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h α : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hα : Summable (fun k : ℕ ↦ |α k|)) (a b : BuildingBlockIdx n) :
    let P₂ := P.prod P
    let uα := causalLinearProcess α (prodInputLift e)
    let vL := prodNoiseLift v
    let Qα := buildingBlockCovMatrix n σ_e_sq ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2)
      σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) α
    Tendsto (fun N : ℕ ↦ ∫ p,
      buildingBlockVec (stationaryBuildingBlockSample n N uα vL σ_e_sq σ_sq α p) a *
      buildingBlockVec (stationaryBuildingBlockSample n N uα vL σ_e_sq σ_sq α p) b ∂P₂)
      atTop (𝓝 (Qα a b)) := by
  intro P₂ uα vL Qα
  have hu_prod := hu.prodLift; have hv_prod := hv.prodLift
  obtain ⟨_, _, huα_b⟩ := eLpNorm_causalLinearProcess_four_le hu_prod hα
  obtain ⟨_, _, huα₀_b⟩ := eLpNorm_causalLinearProcess_four_le hu hα
  have huα4 (z : ℤ) : MemLp (uα z) 4 P₂ := (huα_b z).2
  have huα_mean (z : ℤ) : ∫ p, uα z p ∂P₂ = 0 :=
    hu_prod.isWhiteNoise_innov.integral_causalLinearProcess_eq_zero hα z
  have hind := isIndependent_fst_prodNoiseLift n (fun z ↦ (huα₀_b z).2.aemeasurable)
    hv.aemeasurable_noise
  have hε_eq : (∫ p, (prodInputLift e 0 p) ^ 4 ∂P₂) / σ_e_sq ^ 2 =
      (∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2 := by
    congr 1; exact ((identDistrib_prodInputLift hu.aemeasurable_innov 0).comp
      (continuous_pow 4).measurable).integral_eq
  have hm4_eq : ∫ p, (vL 1 p) ^ 4 ∂P₂ = ∫ ω, (v 1 ω) ^ 4 ∂P :=
    ((identDistrib_prodNoiseLift hv.aemeasurable_noise 1).comp
      (continuous_pow 4).measurable).integral_eq
  have hxcov (t : ℤ) (i j : Fin n) :
      ∫ p, uα (t - (i : ℤ)) p * uα (t - (j : ℤ)) p ∂P₂ = inputCovMatrix n σ_e_sq α i j := by
    rw [show t - (j : ℤ) = (t - (i : ℤ)) + ((i : ℤ) - (j : ℤ)) by ring,
      integral_causalLinearProcess_mul_add_eq hu_prod.isWhiteNoise_innov hα]; rfl
  have hev {L : ℝ} (hL : ∀ N ≥ 1,
      ∫ p, buildingBlockVec (stationaryBuildingBlockSample n N uα vL σ_e_sq σ_sq α p) a *
        buildingBlockVec (stationaryBuildingBlockSample n N uα vL σ_e_sq σ_sq α p) b ∂P₂ = L) :
      Tendsto (fun N ↦ ∫ p,
        buildingBlockVec (stationaryBuildingBlockSample n N uα vL σ_e_sq σ_sq α p) a *
        buildingBlockVec (stationaryBuildingBlockSample n N uα vL σ_e_sq σ_sq α p) b ∂P₂)
        atTop (𝓝 L) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ (hL N hN).symm)
  have hcomm {f g : Ω × Ω → ℝ} : ∫ p, f p * g p ∂P₂ = ∫ p, g p * f p ∂P₂ :=
    integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hgram_coord (N : ℕ) (i₁ i₂ : Fin n) (p : Ω × Ω) :
      buildingBlockVec (stationaryBuildingBlockSample n N uα vL σ_e_sq σ_sq α p)
          (Sum.inl (i₁, i₂)) =
        Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ •
          ((stationaryDesignMatrix n N uα p)ᵀ * stationaryDesignMatrix n N uα p) -
          inputCovMatrix n σ_e_sq α) i₁ i₂ := by
    simp only [buildingBlockVec_apply_inl, stationaryBuildingBlockSample_apply, Matrix.smul_apply,
      smul_eq_mul]
  have hcross_coord (N : ℕ) (i : Fin n) (p : Ω × Ω) :
      buildingBlockVec (stationaryBuildingBlockSample n N uα vL σ_e_sq σ_sq α p)
          (Sum.inr (Sum.inl i)) =
        Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ •
          ((stationaryDesignMatrix n N uα p)ᵀ *ᵥ firNoiseVec N vL p)) i := by
    simp only [buildingBlockVec_apply_inr_inl, stationaryBuildingBlockSample_apply, Pi.smul_apply,
      smul_eq_mul]
  have hnoise_coord (N : ℕ) (p : Ω × Ω) :
      buildingBlockVec (stationaryBuildingBlockSample n N uα vL σ_e_sq σ_sq α p)
          (Sum.inr (Sum.inr ())) =
        Real.sqrt (N : ℝ) * (dotProduct (firNoiseVec N vL p) (firNoiseVec N vL p) /
          (N : ℝ) - σ_sq) := by
    simp only [buildingBlockVec_apply_inr_inr, stationaryBuildingBlockSample_apply]
  rcases a with ⟨i₁, i₂⟩ | i | u₁ <;> (try cases u₁) <;>
    rcases b with ⟨j₁, j₂⟩ | j | u₂ <;> (try cases u₂)
  · rw [show Qα (Sum.inl (i₁, i₂)) (Sum.inl (j₁, j₂)) =
        gramAsymptoticCov n σ_e_sq ((∫ p, (prodInputLift e 0 p) ^ 4 ∂P₂) / σ_e_sq ^ 2)
          α (i₁, j₁) (i₂, j₂) by simp only [Qα, buildingBlockCovMatrix_apply_inl_inl, hε_eq]]
    refine (tendsto_stationaryGram_entry_cov hu_prod hα i₁ i₂ j₁ j₂).congr'
      ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    have hinl (r₁ r₂ : Fin n) (p : Ω × Ω) :
        buildingBlockVec (stationaryBuildingBlockSample n N uα vL σ_e_sq σ_sq α p)
          (Sum.inl (r₁, r₂)) = (Real.sqrt (N : ℝ))⁻¹ * ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (uα (t - 1 - (r₁ : ℤ)) p * uα (t - 1 - (r₂ : ℤ)) p -
            inputCovMatrix n σ_e_sq α r₁ r₂) := by
      rw [stationaryBuildingBlock_eq_sum hN]
      change (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (r₁, r₂))) (∑ t ∈ Finset.Icc 1 N, _) = _
      rw [map_sum, ← sum_Icc_nat_eq_int, Finset.mul_sum]; rfl
    exact integral_congr_ae (ae_of_all _ fun p ↦
      congrArg₂ (· * ·) (hinl i₁ i₂ p).symm (hinl j₁ j₂ p).symm)
  · dsimp only [Qα]; rw [buildingBlockCovMatrix_apply_inl_inr]
    exact hev fun N _ ↦ by
      simp_rw [hgram_coord, hcross_coord, mul_sqrt_mul_sqrt_eq]; dsimp only [vL]
      rw [integral_const_mul, hcomm]
      exact stationaryCross_mul_gram_sub_eq_zero_of_indep (inputCovMatrix n σ_e_sq α)
        huα4 hv_prod hind j i₁ i₂
  · dsimp only [Qα]; rw [buildingBlockCovMatrix_apply_inl_inr]
    exact hev fun N _ ↦ by
      simp_rw [hgram_coord, hnoise_coord, mul_sqrt_mul_sqrt_eq]; dsimp only [vL]
      rw [integral_const_mul, hcomm]
      exact noise_sub_mul_stationaryGram_sub_eq_zero_of_indep (inputCovMatrix n σ_e_sq α)
        huα4 hv_prod hind i₁ i₂
  · dsimp only [Qα]; rw [buildingBlockCovMatrix_apply_inr_inl]
    exact hev fun N _ ↦ by
      simp_rw [hcross_coord, hgram_coord, mul_sqrt_mul_sqrt_eq]; dsimp only [vL]
      rw [integral_const_mul]
      exact stationaryCross_mul_gram_sub_eq_zero_of_indep (inputCovMatrix n σ_e_sq α)
        huα4 hv_prod hind i j₁ j₂
  · dsimp only [Qα]; rw [buildingBlockCovMatrix_apply_inr_inl_inr_inl]
    exact hev fun N hN ↦ by
      simp_rw [hcross_coord, mul_sqrt_mul_sqrt_eq]; dsimp only [vL]
      rw [integral_const_mul]
      exact cross_mul_transpose_stationary_of_indep hN (inputCovMatrix n σ_e_sq α)
        huα4 hv_prod hind hxcov i j
  · dsimp only [Qα]; rw [buildingBlockCovMatrix_apply_inr_inl_inr_inr]
    exact hev fun N _ ↦ by
      simp_rw [hcross_coord, hnoise_coord, mul_sqrt_mul_sqrt_eq]; dsimp only [vL]
      rw [integral_const_mul, hcomm]
      exact noise_sub_mul_stationaryCross_eq_zero_of_indep huα4 huα_mean hv_prod hind i
  · dsimp only [Qα]; rw [buildingBlockCovMatrix_apply_inr_inl]
    exact hev fun N _ ↦ by
      simp_rw [hnoise_coord, hgram_coord, mul_sqrt_mul_sqrt_eq]; dsimp only [vL]
      rw [integral_const_mul]
      exact noise_sub_mul_stationaryGram_sub_eq_zero_of_indep (inputCovMatrix n σ_e_sq α)
        huα4 hv_prod hind j₁ j₂
  · dsimp only [Qα]; rw [buildingBlockCovMatrix_apply_inr_inr_inr_inl]
    exact hev fun N _ ↦ by
      simp_rw [hnoise_coord, hcross_coord, mul_sqrt_mul_sqrt_eq]; dsimp only [vL]
      rw [integral_const_mul]
      exact noise_sub_mul_stationaryCross_eq_zero_of_indep huα4 huα_mean hv_prod hind j
  · dsimp only [Qα]; rw [buildingBlockCovMatrix_apply_inr_inr_inr_inr]
    exact hev fun N hN ↦ by
      simp_rw [hnoise_coord, mul_sqrt_mul_sqrt_eq, ← sq]; dsimp only [vL]
      rw [integral_const_mul, mul_integral_noise_sq_sub_sq hN hv_prod,
        show (∫ p, (prodNoiseLift v 1 p) ^ 4 ∂P₂) = ∫ ω, (v 1 ω) ^ 4 ∂P from hm4_eq]

private lemma stationary_clt_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P) (M : ℕ) :
    let P₂ := P.prod P
    let α := truncFilter h M
    let uM := causalLinearProcess α (prodInputLift e)
    let vL := prodNoiseLift v
    let Q_M := buildingBlockCovMatrix n σ_e_sq ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2)
      σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) α
    let Z_M : ℕ → Ω × Ω → EuclideanSpace ℝ (BuildingBlockIdx n) := fun N p ↦
      buildingBlockVec (stationaryBuildingBlockSample n N uM vL σ_e_sq σ_sq α p)
    Q_M.PosSemidef ∧
      TendstoInDistribution Z_M atTop id (fun _ ↦ P₂) (multivariateGaussian 0 Q_M) ∧
      (∀ a b, Tendsto (fun N ↦ ∫ p, Z_M N p a * Z_M N p b ∂P₂) atTop (𝓝 (Q_M a b))) := by
  intro P₂ α uM vL Q_M Z_M
  let eL := prodInputLift e; let c := inputCovMatrix n σ_e_sq α
  have hu_prod := hu.prodLift; have hv_prod := hv.prodLift
  obtain ⟨hα_sum, hα_tsum⟩ := summable_abs_truncFilter hu.summable_abs_filter M
  obtain ⟨_, _, huM_b⟩ := eLpNorm_causalLinearProcess_four_le hu_prod hα_sum
  obtain ⟨_, _, huM₀_b⟩ := eLpNorm_causalLinearProcess_four_le hu hα_sum
  have huM4 (z : ℤ) : MemLp (uM z) 4 P₂ := (huM_b z).2
  obtain ⟨hv4, hv2, _⟩ := memLp_four_noise hv_prod
  have hind_uv (z₁ z₂ : ℤ) : uM z₁ ⟂ᵢ[P₂] vL z₂ :=
    (indepFun_prod₀ (huM₀_b z₁).2.aemeasurable (hv.aemeasurable_noise z₂)).congr
      (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  let κ₀ (t : ℕ) : Ω × Ω → EuclideanSpace ℝ (BuildingBlockIdx n) := fun p ↦ WithLp.toLp 2
    fun idx ↦ match idx with
      | Sum.inl (i, j) => uM ((t : ℤ) - 1 - (i : ℤ)) p * uM ((t : ℤ) - 1 - (j : ℤ)) p - c i j
      | Sum.inr (Sum.inl i) => uM ((t : ℤ) - 1 - (i : ℤ)) p * vL (t : ℤ) p
      | Sum.inr (Sum.inr ()) => vL (t : ℤ) p * vL (t : ℤ) p - σ_sq
  let κ (N t : ℕ) (p : Ω × Ω) := (Real.sqrt (N : ℝ))⁻¹ • κ₀ t p
  let Z_sum (N : ℕ) (p : Ω × Ω) := ∑ t ∈ Finset.Icc 1 N, κ N t p
  have hZ_eq (N : ℕ) (p : Ω × Ω) : Z_M N p = Z_sum N p := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · ext idx; simp only [Z_M, Z_sum, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
      rcases idx with ⟨i, j⟩ | i | u <;> (try cases u) <;>
        simp [stationaryBuildingBlockSample_apply]
    · exact stationaryBuildingBlock_eq_sum hN uM vL σ_e_sq σ_sq α p
  let e' (z : ℤ) := (hu.aemeasurable_innov z).mk (e z)
  let v' (z : ℤ) := (hv.aemeasurable_noise z).mk (v z)
  let f : ℕ → ℕ → (Fin (M + n) → ℝ) × ℝ → EuclideanSpace ℝ (BuildingBlockIdx n) :=
    fun N _ pair ↦
      let uM_i (i : Fin n) := ∑ k : Fin (M + 1), h k.1 * pair.1 ⟨i.1 + k.1, by omega⟩
      (Real.sqrt (N : ℝ))⁻¹ • WithLp.toLp 2 fun idx ↦ match idx with
        | Sum.inl (i, j) => uM_i i * uM_i j - c i j
        | Sum.inr (Sum.inl i) => uM_i i * pair.2
        | Sum.inr (Sum.inr ()) => pair.2 * pair.2 - σ_sq
  have hf_meas (N t : ℕ) : Measurable (f N t) := by
    have hm (r : Fin n) : Measurable (fun pair : (Fin (M + n) → ℝ) × ℝ ↦
        ∑ k : Fin (M + 1), h k.1 * pair.1 ⟨r.1 + k.1, by omega⟩) :=
      Finset.measurable_sum _ fun _ _ ↦
        measurable_const.mul ((measurable_pi_apply _).comp measurable_fst)
    have hcomp : Measurable (fun pair : (Fin (M + n) → ℝ) × ℝ ↦
        (WithLp.toLp 2 fun idx : BuildingBlockIdx n ↦ match idx with
          | Sum.inl (i, j) => (∑ k : Fin (M + 1), h k.1 * pair.1 ⟨i.1 + k.1, by omega⟩) *
              (∑ k : Fin (M + 1), h k.1 * pair.1 ⟨j.1 + k.1, by omega⟩) - c i j
          | Sum.inr (Sum.inl i) =>
              (∑ k : Fin (M + 1), h k.1 * pair.1 ⟨i.1 + k.1, by omega⟩) * pair.2
          | Sum.inr (Sum.inr ()) => pair.2 * pair.2 - σ_sq :
            EuclideanSpace ℝ (BuildingBlockIdx n))) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun idx ↦ by
        rcases idx with ⟨i, j⟩ | i | u
        · exact ((hm i).mul (hm j)).sub measurable_const
        · exact (hm i).mul measurable_snd
        · cases u; exact (measurable_snd.mul measurable_snd).sub measurable_const)
    exact hcomp.const_smul (Real.sqrt (N : ℝ))⁻¹
  have hκ_dep : IsMDependentArray (M + n) κ P₂ := isMDependentArray_congr
    (isMDependentArray_prod_block (L := M + n) (-1)
      (fun z ↦ (hu.aemeasurable_innov z).measurable_mk)
      (fun z ↦ (hv.aemeasurable_noise z).measurable_mk)
      (hu.indep_innov.congr fun z ↦ (hu.aemeasurable_innov z).ae_eq_mk)
      (hv.indep_noise.congr fun z ↦ (hv.aemeasurable_noise z).ae_eq_mk) hf_meas fun _ _ _ _ ↦ rfl)
    fun N t _ ↦ by
      have hae_e (z : ℤ) : (fun p : Ω × Ω ↦ e' z p.1) =ᵐ[P₂] eL z :=
        measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp
          (hu.aemeasurable_innov z).ae_eq_mk.symm
      have hae_v : (fun p : Ω × Ω ↦ v' (t : ℤ) p.2) =ᵐ[P₂] vL (t : ℤ) :=
        measurePreserving_snd.quasiMeasurePreserving.ae_eq_comp
          (hv.aemeasurable_noise (t : ℤ)).ae_eq_mk.symm
      have hall_uM : ∀ᵐ p ∂P₂, ∀ i : Fin n,
          (∑ k : Fin (M + 1), h k.1 * e' ((t : ℤ) + (-1) - ((i.1 + k.1 : ℕ) : ℤ)) p.1) =
            uM ((t : ℤ) - 1 - (i : ℤ)) p := ae_all_iff.mpr fun i ↦ by
        have hae_ik : ∀ᵐ p ∂P₂, ∀ k : Fin (M + 1),
            e' ((t : ℤ) + (-1) - ((i.1 + k.1 : ℕ) : ℤ)) p.1 =
              eL ((t : ℤ) - 1 - (i : ℤ) - (k.1 : ℤ)) p := ae_all_iff.mpr fun k ↦ by
          rw [show (t : ℤ) + (-1) - ((i.1 + k.1 : ℕ) : ℤ) = (t : ℤ) - 1 - (i : ℤ) - (k.1 : ℤ) by
            push_cast; ring]
          exact hae_e _
        filter_upwards [hae_ik] with p hp
        change _ = causalLinearProcess (truncFilter h M) eL ((t : ℤ) - 1 - (i : ℤ)) p
        rw [causalLinearProcess_trunc_eq]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hp k]
      dsimp only [e', v'] at hall_uM hae_v
      filter_upwards [hall_uM, hae_v] with p hp_u hp_v
      ext idx; dsimp only [κ, κ₀, f]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rcases idx with ⟨i, j⟩ | i | u
      · dsimp only; rw [hp_u i, hp_u j]
      · dsimp only; rw [hp_u i, hp_v]
      · cases u; dsimp only; rw [hp_v]
  obtain ⟨δe, hδe, Ce, _, he_mom⟩ := hu_prod.bounded_moment_four_add
  obtain ⟨δv, hδv, Cv, _, hv_mom⟩ := hv_prod.bounded_moment_four_add
  let δ₀ := min δe δv; have hδ₀_pos : 0 < δ₀ := lt_min hδe hδv
  let η := δ₀ / 2; have hη_pos : 0 < η := half_pos hδ₀_pos
  have he_bdd₀ (z : ℤ) := memLp_mono_integral_rpow_le (r := 4 + δ₀) (by linarith)
    (by linarith [min_le_left δe δv]) (he_mom z).1 (he_mom z).2
  have hv_bdd₀ (z : ℤ) := memLp_mono_integral_rpow_le (r := 4 + δ₀) (by linarith)
    (by linarith [min_le_right δe δv]) (hv_mom z).1 (hv_mom z).2
  let Be := (1 + Ce) ^ (1 / (4 + δ₀)); let Bu := (∑' k : ℕ, |h k|) * Be
  have huM_bdd₀ (z : ℤ) : MemLp (uM z) (ENNReal.ofReal (4 + δ₀)) P₂ ∧
      ∫ p, |uM z p| ^ (4 + δ₀) ∂P₂ ≤ Bu ^ (4 + δ₀) := by
    have h4p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 + δ₀) :=
      ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
    have he_eLp (s : ℤ) := eLpNorm_rpow_le_of_integral_abs_rpow (by linarith) (he_bdd₀ s).1
      (he_bdd₀ s).2
    have hm := memLp_causalLinearProcess_of_eLpNorm_le h4p ENNReal.ofReal_ne_top hα_sum
      (fun s ↦ (he_bdd₀ s).1.aestronglyMeasurable) he_eLp z
    refine ⟨hm, integral_abs_rpow_le_of_eLpNorm_le (by linarith)
      (mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) (Real.rpow_nonneg (by positivity) _)) hm ?_⟩
    refine (eLpNorm_causalLinearProcess_le h4p hα_sum
      (fun s ↦ (he_bdd₀ s).1.aestronglyMeasurable) he_eLp z).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hα_sum,
      ← ENNReal.ofReal_mul (tsum_nonneg fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hα_tsum
      (Real.rpow_nonneg (by positivity) _))
  let C_mom := max (Bu ^ (4 + δ₀)) (1 + Cv)
  let mCard := Fintype.card (BuildingBlockIdx n); let eIdx := Fintype.equivFin (BuildingBlockIdx n)
  let C_unsc := 2 ^ (2 + η) * (mCard : ℝ) ^ (1 + δ₀ / 4) * Real.sqrt (C_mom * C_mom)
  have hκ₀_mom (t : ℕ) :
      MemLp (κ₀ t) (ENNReal.ofReal (2 + η)) P₂ ∧ ∫ p, ‖κ₀ t p‖ ^ (2 + η) ∂P₂ ≤ C_unsc := by
    let β : Fin mCard → Ω × Ω → ℝ := fun r p ↦ match eIdx.symm r with
      | Sum.inl (i, _) => uM ((t : ℤ) - 1 - (i : ℤ)) p
      | Sum.inr (Sum.inl i) => uM ((t : ℤ) - 1 - (i : ℤ)) p
      | Sum.inr (Sum.inr ()) => vL (t : ℤ) p
    let γ : Fin mCard → Ω × Ω → ℝ := fun r p ↦ match eIdx.symm r with
      | Sum.inl (_, j) => uM ((t : ℤ) - 1 - (j : ℤ)) p | Sum.inr (Sum.inl _) => vL (t : ℤ) p
      | Sum.inr (Sum.inr ()) => vL (t : ℤ) p
    let X₀ : Ω × Ω → EuclideanSpace ℝ (Fin mCard) :=
      fun p ↦ WithLp.toLp 2 fun r ↦ κ₀ t p (eIdx.symm r)
    have hβ_mem (r : Fin mCard) :
        MemLp (β r) (ENNReal.ofReal (4 + δ₀)) P₂ ∧ ∫ p, |β r p| ^ (4 + δ₀) ∂P₂ ≤ C_mom := by
      rcases hidx : eIdx.symm r with ⟨i, j⟩ | i | u
      · have hβ_eq : β r = uM ((t : ℤ) - 1 - (i : ℤ)) :=
          funext fun p ↦ by simp only [β, hidx]
        rw [hβ_eq]; exact ⟨(huM_bdd₀ _).1, (huM_bdd₀ _).2.trans (le_max_left _ _)⟩
      · have hβ_eq : β r = uM ((t : ℤ) - 1 - (i : ℤ)) :=
          funext fun p ↦ by simp only [β, hidx]
        rw [hβ_eq]; exact ⟨(huM_bdd₀ _).1, (huM_bdd₀ _).2.trans (le_max_left _ _)⟩
      · cases u
        have hβ_eq : β r = vL (t : ℤ) := funext fun p ↦ by simp only [β, hidx]
        rw [hβ_eq]; exact ⟨(hv_bdd₀ _).1, (hv_bdd₀ _).2.trans (le_max_right _ _)⟩
    have hγ_mem (r : Fin mCard) :
        MemLp (γ r) (ENNReal.ofReal (4 + δ₀)) P₂ ∧ ∫ p, |γ r p| ^ (4 + δ₀) ∂P₂ ≤ C_mom := by
      rcases hidx : eIdx.symm r with ⟨i, j⟩ | i | u
      · have hγ_eq : γ r = uM ((t : ℤ) - 1 - (j : ℤ)) :=
          funext fun p ↦ by simp only [γ, hidx]
        rw [hγ_eq]; exact ⟨(huM_bdd₀ _).1, (huM_bdd₀ _).2.trans (le_max_left _ _)⟩
      · have hγ_eq : γ r = vL (t : ℤ) := funext fun p ↦ by simp only [γ, hidx]
        rw [hγ_eq]; exact ⟨(hv_bdd₀ _).1, (hv_bdd₀ _).2.trans (le_max_right _ _)⟩
      · cases u
        have hγ_eq : γ r = vL (t : ℤ) := funext fun p ↦ by simp only [γ, hidx]
        rw [hγ_eq]; exact ⟨(hv_bdd₀ _).1, (hv_bdd₀ _).2.trans (le_max_right _ _)⟩
    obtain ⟨hX₀_lp, hX₀_bd⟩ := integral_norm_centered_prod_rpow_two_add_half_le
      (X := X₀) (C_β := C_mom) (C_γ := C_mom) hδ₀_pos (fun r ↦ (hβ_mem r).1)
      (fun r ↦ (hγ_mem r).1) (fun r ↦ (hβ_mem r).2) (fun r ↦ (hγ_mem r).2) fun p r ↦ by
        have hX₀_r : (X₀ p).ofLp r = (κ₀ t p).ofLp (eIdx.symm r) := rfl
        rw [hX₀_r]; dsimp only [κ₀, β, γ]
        rcases hidx : eIdx.symm r with ⟨i, j⟩ | i | u
        · dsimp only; congr 1; symm
          rw [show (t : ℤ) - 1 - (j : ℤ) = ((t : ℤ) - 1 - (i : ℤ)) + ((i : ℤ) - (j : ℤ)) by ring,
            integral_causalLinearProcess_mul_add_eq hu_prod.isWhiteNoise_innov hα_sum]; rfl
        · dsimp only
          rw [(hind_uv _ _).integral_fun_mul_eq_mul_integral (huM4 _).aestronglyMeasurable
            (hv2 _).aestronglyMeasurable, hv_prod.mean_zero_noise, mul_zero, sub_zero]
        · cases u; dsimp only
          rw [show ∫ p', vL (t : ℤ) p' * vL (t : ℤ) p' ∂P₂ = σ_sq by
            simpa only [sq] using hv_prod.sq_integral_noise (t : ℤ)]
    have hnorm_eq (p : Ω × Ω) : ‖κ₀ t p‖ = ‖X₀ p‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact (Fintype.sum_equiv eIdx.symm _ _ fun _ ↦ rfl).symm)
    have hκ₀_meas : AEStronglyMeasurable (κ₀ t) P₂ :=
      (PiLp.continuous_toLp 2 (fun _ : BuildingBlockIdx n ↦ ℝ)).comp_aestronglyMeasurable
        (aestronglyMeasurable_iff_aemeasurable.mpr (aemeasurable_pi_iff.mpr fun idx ↦ by
          rcases idx with ⟨i, j⟩ | i | u
          · exact ((huM4 _).aemeasurable.mul (huM4 _).aemeasurable).sub_const _
          · exact (huM4 _).aemeasurable.mul (hv4 _).aemeasurable
          · cases u; exact ((hv4 _).aemeasurable.mul (hv4 _).aemeasurable).sub_const _))
    refine ⟨hX₀_lp.mono hκ₀_meas (ae_of_all _ fun p ↦ (hnorm_eq p).le),
      by simpa only [hnorm_eq] using hX₀_bd⟩
  have hκ_lp (N t : ℕ) : MemLp (κ N t) (ENNReal.ofReal (2 + η)) P₂ := by
    change MemLp (fun p ↦ (Real.sqrt (N : ℝ))⁻¹ • κ₀ t p) (ENNReal.ofReal (2 + η)) P₂
    exact (hκ₀_mom t).1.const_smul (Real.sqrt (N : ℝ))⁻¹
  have hκ_mean (N t : ℕ) (_ : t ∈ Finset.Icc 1 N) : ∫ p, κ N t p ∂P₂ = 0 := by
    have hi : Integrable (κ N t) P₂ := (hκ_lp N t).integrable
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith))
    ext idx; change (EuclideanSpace.proj (𝕜 := ℝ) idx) (∫ p, κ N t p ∂P₂) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) idx).integral_comp_comm hi]
    have hproj (w : EuclideanSpace ℝ (BuildingBlockIdx n)) :
        (EuclideanSpace.proj (𝕜 := ℝ) idx) w = w idx := rfl
    dsimp only [κ, κ₀]; simp only [hproj, PiLp.smul_apply, smul_eq_mul, integral_const_mul]
    rcases idx with ⟨i, j⟩ | i | u
    · rw [integral_sub ((memLp_two_mul_of_memLp_four (huM4 _) (huM4 _)).integrable one_le_two)
        (integrable_const _),
        show (t : ℤ) - 1 - (j : ℤ) = ((t : ℤ) - 1 - (i : ℤ)) + ((i : ℤ) - (j : ℤ)) by ring,
        integral_causalLinearProcess_mul_add_eq hu_prod.isWhiteNoise_innov hα_sum,
        show inputAutocovariance σ_e_sq α ((i : ℤ) - (j : ℤ)) = c i j from rfl,
        integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
    · rw [(hind_uv _ _).integral_fun_mul_eq_mul_integral (huM4 _).aestronglyMeasurable
        (hv2 _).aestronglyMeasurable, hv_prod.mean_zero_noise, mul_zero, mul_zero]
    · cases u
      rw [integral_sub ((memLp_two_mul_of_memLp_four (hv4 _) (hv4 _)).integrable one_le_two)
        (integrable_const _), show (∫ p, vL (t : ℤ) p * vL (t : ℤ) p ∂P₂) = σ_sq by
          simpa only [sq] using hv_prod.sq_integral_noise (t : ℤ),
        integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
  have h2_bound : ∃ C₂ : ℝ, ∀ᶠ N in atTop, ∑ t ∈ Finset.Icc 1 N, ∫ p, ‖κ N t p‖ ^ 2 ∂P₂ ≤ C₂ := by
    refine ⟨1 + C_unsc, (eventually_ge_atTop 1).mono fun N hN1 ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have ht_le (t : ℕ) : ∫ p, ‖κ N t p‖ ^ 2 ∂P₂ ≤ (N : ℝ)⁻¹ * (1 + C_unsc) := by
      have h2m : MemLp (κ₀ t) 2 P₂ := (hκ₀_mom t).1.mono_exponent
        (by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
            exact ENNReal.ofReal_le_ofReal (by linarith))
      have hrm : Integrable (fun p ↦ ‖κ₀ t p‖ ^ (2 + η)) P₂ := by
        simpa only [norm_norm, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 + η)] using
          (hκ₀_mom t).1.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (by linarith)).ne'
            ENNReal.ofReal_ne_top
      have hm := integral_mono h2m.norm.integrable_sq ((integrable_const 1).fun_add hrm) fun p ↦ by
        simpa only [Real.rpow_two] using
          rpow_le_one_add_rpow (norm_nonneg (κ₀ t p)) (by norm_num) (by linarith : (2 : ℝ) ≤ 2 + η)
      rw [integral_add (integrable_const 1) hrm, integral_const, probReal_univ, smul_eq_mul,
        mul_one] at hm
      simp_rw [fun p ↦ show ‖κ N t p‖ ^ 2 = (N : ℝ)⁻¹ * ‖κ₀ t p‖ ^ 2 by
        change ‖(Real.sqrt (N : ℝ))⁻¹ • κ₀ t p‖ ^ 2 = _
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
          inv_pow, Real.sq_sqrt hN_pos.le], integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [(hκ₀_mom t).2]) (inv_nonneg.mpr hN_pos.le)
    refine (Finset.sum_le_sum fun t _ ↦ ht_le t).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hN_pos.ne', one_mul]
  have hmom_tendsto : Tendsto
      (fun N ↦ ∑ t ∈ Finset.Icc 1 N, ∫ p, ‖κ N t p‖ ^ (2 + η) ∂P₂) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_ (by
      simpa only [Real.zero_rpow hη_pos.ne', zero_mul] using
        (tendsto_inv_sqrt_nat.rpow_const (Or.inr hη_pos.le)).mul_const C_unsc)
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hs_pos : (0 : ℝ) < (Real.sqrt (N : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hN_pos)
    have hcoef : ((Real.sqrt (N : ℝ))⁻¹) ^ (2 + η) = (N : ℝ)⁻¹ * ((Real.sqrt (N : ℝ))⁻¹) ^ η := by
      rw [Real.rpow_add hs_pos, Real.rpow_two, inv_pow, Real.sq_sqrt hN_pos.le]
    have ht_le (t : ℕ) :
        ∫ p, ‖κ N t p‖ ^ (2 + η) ∂P₂ ≤ ((N : ℝ)⁻¹ * ((Real.sqrt (N : ℝ))⁻¹) ^ η) * C_unsc := by
      simp_rw [fun p ↦ show ‖κ N t p‖ ^ (2 + η) =
          ((Real.sqrt (N : ℝ))⁻¹) ^ (2 + η) * ‖κ₀ t p‖ ^ (2 + η) by
        change ‖(Real.sqrt (N : ℝ))⁻¹ • κ₀ t p‖ ^ (2 + η) = _
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, Real.mul_rpow hs_pos.le (norm_nonneg _)],
        integral_const_mul, ← hcoef]
      exact mul_le_mul_of_nonneg_left (hκ₀_mom t).2 (Real.rpow_nonneg hs_pos.le _)
    refine (Finset.sum_le_sum fun t _ ↦ ht_le t).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hcov : ∀ a b, Tendsto (fun N ↦ ∫ p, Z_M N p a * Z_M N p b ∂P₂) atTop (𝓝 (Q_M a b)) :=
    fun a b ↦ tendsto_stationary_buildingBlock_secondMoment hu hv hα_sum a b
  have hZ_fun : Z_M = Z_sum := funext fun N ↦ funext (hZ_eq N)
  obtain ⟨hQ_psd, hZ_dist⟩ := tendstoInDistribution_sum_mDependent_clt hη_pos hκ_dep
    (fun N t _ ↦ hκ_lp N t) hκ_mean h2_bound hmom_tendsto (hZ_fun ▸ hcov)
  exact ⟨hQ_psd, hZ_fun.symm ▸ hZ_dist, hcov⟩

private lemma memLp_stationaryBuildingBlock_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N : ℕ} {x v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ} {α : ℕ → ℝ}
    (hx : ∀ t : ℤ, MemLp (x t) 4 P) (hv : ∀ t : ℤ, MemLp (v t) 4 P) :
    MemLp (fun ω ↦
      buildingBlockVec (stationaryBuildingBlockSample n N x v σ_e_sq σ_sq α ω)) 2 P := by
  refine memLp_toLp_two fun idx ↦ ?_
  rcases idx with ⟨i, j⟩ | i | u
  · simpa only [buildingBlockVec_apply_inl, stationaryBuildingBlockSample_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, stationaryDesignMatrix_apply,
      smul_eq_mul] using
      (memLp_avg_mul_sub hx hx _ _ (inputCovMatrix n σ_e_sq α i j)).const_mul (Real.sqrt (N : ℝ))
  · simpa only [buildingBlockVec_apply_inr_inl, stationaryBuildingBlockSample_apply, Pi.smul_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, stationaryDesignMatrix_apply,
      firNoiseVec_apply, smul_eq_mul, sub_zero] using
      (memLp_avg_mul_sub hx hv _ _ 0).const_mul (Real.sqrt (N : ℝ))
  · cases u
    simpa only [buildingBlockVec_apply_inr_inr, stationaryBuildingBlockSample_apply, dotProduct,
      firNoiseVec_apply, div_eq_inv_mul] using
      (memLp_avg_mul_sub hv hv (fun t : Fin N ↦ (t : ℤ) + 1) (fun t : Fin N ↦ (t : ℤ) + 1)
        σ_sq).const_mul (Real.sqrt (N : ℝ))

private lemma stationaryBuildingBlock_prod_psd_and_clt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) :
    let Q := buildingBlockCovMatrix n σ_e_sq ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2)
      σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h
    Q.PosSemidef ∧
      TendstoInDistribution (fun N p ↦ buildingBlockVec
        (stationaryBuildingBlockSample n N (prodInputLift u) (prodNoiseLift v) σ_e_sq σ_sq h p))
        atTop id (fun _ ↦ P.prod P) (multivariateGaussian 0 Q) := by
  intro Q
  let P₂ := P.prod P; let eL := prodInputLift e; let uL := prodInputLift u
  let vL := prodNoiseLift v
  have hu_prod := hu.prodLift; have hv_prod := hv.prodLift
  obtain ⟨he_mem4, he_m4⟩ := memLp_four_innov hu_prod
  obtain ⟨hv4, hv2, _⟩ := memLp_four_noise hv_prod
  let Ce4 := ∫ p, (eL 0 p) ^ 4 ∂P₂; let H₁ := ∑' k : ℕ, |h k|
  have huL_eq (z : ℤ) (p : Ω × Ω) : uL z p = causalLinearProcess h eL z p := hu_prod.input_eq z p
  let S (N : ℕ) (p : Ω × Ω) :=
    buildingBlockVec (stationaryBuildingBlockSample n N uL vL σ_e_sq σ_sq h p)
  let Z (M N : ℕ) (p : Ω × Ω) := buildingBlockVec (stationaryBuildingBlockSample n N
    (causalLinearProcess (truncFilter h M) eL) vL σ_e_sq σ_sq (truncFilter h M) p)
  let X (M N : ℕ) (p : Ω × Ω) := S N p - Z M N p
  let Q_seq (M : ℕ) := buildingBlockCovMatrix n σ_e_sq ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2)
    σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) (truncFilter h M)
  let tailSum (M : ℕ) := ∑' k : ℕ, |tailFilter h M k|
  let C (M : ℕ) := ((n * n : ℕ) : ℝ) * (144 * H₁ ^ 2 * (tailSum M) ^ 2 * Ce4) +
    (n : ℝ) * ((tailSum M) ^ 2 * σ_e_sq * σ_sq)
  have hS_Lp (N : ℕ) : MemLp (S N) 2 P₂ := memLp_stationaryBuildingBlock_two hu_prod.memLp_four hv4
  have hZ_Lp (M N : ℕ) : MemLp (Z M N) 2 P₂ :=
    memLp_stationaryBuildingBlock_two (fun z ↦ (eLpNorm_causalLinearProcess_four_le hu_prod
      (summable_abs_truncFilter hu.summable_abs_filter M).1).choose_spec.2 z |>.2) hv4
  have htail_lim : Tendsto tailSum atTop (𝓝 0) := by
    have hsub : ∀ M, tailSum M = (∑' k : ℕ, |h k|) - ∑ i ∈ Finset.range (M + 1), |h i| := fun M ↦ by
      dsimp only [tailSum]; rw [(summable_abs_tailFilter hu.summable_abs_filter M).2.1]
      linarith [hu.summable_abs_filter.sum_add_tsum_nat_add (M + 1)]
    have htail_eq : tailSum = fun M ↦ (∑' k : ℕ, |h k|) - ∑ i ∈ Finset.range (M + 1), |h i| :=
      funext hsub
    rw [htail_eq]
    simpa only [Function.comp_def, sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, |h k|)).sub
        (hu.summable_abs_filter.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have hC_lim : Tendsto C atTop (𝓝 0) := by
    have hsq : Tendsto (fun M ↦ (tailSum M) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero] using htail_lim.pow 2
    have hC_eq : C = fun M ↦ ((n * n : ℕ) : ℝ) * (144 * H₁ ^ 2 * (tailSum M) ^ 2 * Ce4) +
        (n : ℝ) * ((tailSum M) ^ 2 * σ_e_sq * σ_sq) := rfl
    rw [hC_eq]
    simpa only [mul_zero, zero_mul, add_zero] using
      (((hsq.const_mul (144 * H₁ ^ 2)).mul_const Ce4).const_mul ((n * n : ℕ) : ℝ)).add
        (((hsq.mul_const σ_e_sq).mul_const σ_sq).const_mul (n : ℝ))
  have hX_bound (M : ℕ) (_ : 1 ≤ M) (N : ℕ) (hN : 1 ≤ N) :
      MemLp (X M N) 2 P₂ ∧ ∫ p, ‖X M N p‖ ^ 2 ∂P₂ ≤ C M := by
    refine ⟨(hS_Lp N).sub (hZ_Lp M N), ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let α := truncFilter h M; let β := tailFilter h M
    let uM := causalLinearProcess α eL; let uT := causalLinearProcess β eL
    obtain ⟨hα_sum, hα_le⟩ := summable_abs_truncFilter hu.summable_abs_filter M
    obtain ⟨hβ_sum, _, hβ_le⟩ := summable_abs_tailFilter hu.summable_abs_filter M
    obtain ⟨_, _, huM_b⟩ := eLpNorm_causalLinearProcess_four_le hu_prod hα_sum
    obtain ⟨_, _, huT_b⟩ := eLpNorm_causalLinearProcess_four_le hu_prod hβ_sum
    have hsplit (z : ℤ) : ∀ᵐ p ∂P₂, uL z p = uM z p + uT z p := by
      have hlin := causalLinearProcess_linear_ae he_mem4 (fun t ↦ (he_m4 t).le) 1 1 hα_sum hβ_sum z
      filter_upwards [hlin] with p hp
      rw [huL_eq z p, show h = fun k ↦ 1 * α k + 1 * β k from funext fun k ↦ by
        dsimp [α, β, truncFilter, tailFilter]; split_ifs with h1 h2 <;> [omega; ring; ring; omega],
        hp]; ring
    have hnorm_sum : ∫ p, ‖X M N p‖ ^ 2 ∂P₂ =
        ∑ idx : BuildingBlockIdx n, ∫ p, (X M N p idx) ^ 2 ∂P₂ := by
      simp_rw [fun p ↦ show ‖X M N p‖ ^ 2 = ∑ idx, (X M N p idx) ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]; simp [sq]]
      exact integral_finsetSum Finset.univ fun idx _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) idx).comp_memLp' ((hS_Lp N).sub (hZ_Lp M N))).integrable_sq
    rw [hnorm_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hinr_inr : ∑ u : Unit, ∫ p, (X M N p (Sum.inr (Sum.inr u))) ^ 2 ∂P₂ = 0 := by
      simp only [Fintype.sum_unique, PUnit.default_eq_unit]
      have h0 (p : Ω × Ω) : X M N p (Sum.inr (Sum.inr ())) = 0 := by
        simp [X, S, Z, stationaryBuildingBlockSample_apply]
      simp [h0]
    have hinr_inl (i : Fin n) : ∫ p, (X M N p (Sum.inr (Sum.inl i))) ^ 2 ∂P₂ ≤
        (tailSum M) ^ 2 * σ_e_sq * σ_sq := by
      have hae : ∀ᵐ p ∂P₂, (X M N p (Sum.inr (Sum.inl i))) ^ 2 =
          (N : ℝ)⁻¹ * (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
            causalLinearProcess (shiftFilter (i.1 + 1) β) eL t p * vL t p) ^ 2 := by
        filter_upwards [(eventually_all_finset _).mpr fun t (_ : t ∈ Finset.Icc (1 : ℤ) (N : ℤ)) ↦
            hsplit (t - 1 - (i : ℤ))] with p hp
        have hX_eq : X M N p (Sum.inr (Sum.inl i)) = (Real.sqrt (N : ℝ))⁻¹ *
            ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ),
              causalLinearProcess (shiftFilter (i.1 + 1) β) eL t p * vL t p := by
          dsimp only [X, S, Z]; rw [PiLp.sub_apply, stationaryBuildingBlock_eq_sum hN,
            stationaryBuildingBlock_eq_sum hN]
          change (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl i))) (∑ t ∈ Finset.Icc 1 N, _) -
            (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl i))) (∑ t ∈ Finset.Icc 1 N, _) = _
          rw [map_sum, map_sum]
          have hproj (w : EuclideanSpace ℝ (BuildingBlockIdx n)) :
              (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl i))) w =
                w (Sum.inr (Sum.inl i)) := rfl
          simp_rw [hproj, PiLp.smul_apply, smul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← sum_Icc_nat_eq_int,
            ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht_int : (t : ℤ) ∈ Finset.Icc (1 : ℤ) (N : ℤ) :=
            Finset.mem_Icc.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp ht).1,
              by exact_mod_cast (Finset.mem_Icc.mp ht).2⟩
          rw [← sub_mul, hp (t : ℤ) ht_int, add_sub_cancel_left, causalLinearProcess_shiftFilter_eq]
          congr 2; push_cast; ring
        rw [hX_eq, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le]
      rw [integral_congr_ae hae, integral_const_mul]
      obtain ⟨hβs_sum, hβs_tsum⟩ := summable_abs_shiftFilter (d := i.1 + 1) hβ_sum
      have hind_ev : IndepFun (fun p (t : ℤ) ↦ eL t p) (fun p (t : ℤ) ↦ vL t p) P₂ :=
        indepFun_prod₀ (AEMeasurable.of_eval hu.aemeasurable_innov)
          (AEMeasurable.of_eval hv.aemeasurable_noise)
      have hb := integral_sum_Icc_linearProcess_mul_noise_sq_le hv_prod.indep_noise
        hv_prod.mean_zero_noise (fun t ↦ (he_mem4 t).mono_exponent (by norm_num)) hv2
        (Cx2 := σ_e_sq) (Cw := σ_sq) (fun t ↦ (hu_prod.sq_integral_innov t).le)
        (fun t ↦ (hv_prod.sq_integral_noise t).le) hind_ev hβs_sum N
      rw [hβs_tsum] at hb
      refine (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
      dsimp only [tailSum]; field_simp [hN_pos.ne']
    have hinl (ij : Fin n × Fin n) : ∫ p, (X M N p (Sum.inl ij)) ^ 2 ∂P₂ ≤
        144 * H₁ ^ 2 * (tailSum M) ^ 2 * Ce4 := by
      rcases ij with ⟨i, j⟩
      let S1 (p : Ω × Ω) := ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), (uM (t - 1 - (i : ℤ)) p *
        uT (t - 1 - (j : ℤ)) p - ∫ p', uM (t - 1 - (i : ℤ)) p' * uT (t - 1 - (j : ℤ)) p' ∂P₂)
      let S2 (p : Ω × Ω) := ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), (uT (t - 1 - (i : ℤ)) p *
        uM (t - 1 - (j : ℤ)) p - ∫ p', uT (t - 1 - (i : ℤ)) p' * uM (t - 1 - (j : ℤ)) p' ∂P₂)
      let S3 (p : Ω × Ω) := ∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), (uT (t - 1 - (i : ℤ)) p *
        uT (t - 1 - (j : ℤ)) p - ∫ p', uT (t - 1 - (i : ℤ)) p' * uT (t - 1 - (j : ℤ)) p' ∂P₂)
      have hcov_diff (t : ℤ) : inputCovMatrix n σ_e_sq h i j - inputCovMatrix n σ_e_sq α i j =
          (∫ p', uM (t - 1 - (i : ℤ)) p' * uT (t - 1 - (j : ℤ)) p' ∂P₂) +
          (∫ p', uT (t - 1 - (i : ℤ)) p' * uM (t - 1 - (j : ℤ)) p' ∂P₂) +
          (∫ p', uT (t - 1 - (i : ℤ)) p' * uT (t - 1 - (j : ℤ)) p' ∂P₂) := by
        have h1 : inputCovMatrix n σ_e_sq h i j = ∫ p', uL (t - 1 - (i : ℤ)) p' *
            uL (t - 1 - (j : ℤ)) p' ∂P₂ := by
          rw [show t - 1 - (j : ℤ) = (t - 1 - (i : ℤ)) + ((i : ℤ) - (j : ℤ)) by ring,
            hu_prod.integral_input_mul_add_eq]; rfl
        have h2 : inputCovMatrix n σ_e_sq α i j = ∫ p', uM (t - 1 - (i : ℤ)) p' *
            uM (t - 1 - (j : ℤ)) p' ∂P₂ := by
          rw [show t - 1 - (j : ℤ) = (t - 1 - (i : ℤ)) + ((i : ℤ) - (j : ℤ)) by ring,
            integral_causalLinearProcess_mul_add_eq hu_prod.isWhiteNoise_innov hα_sum]; rfl
        have hiMT := (memLp_two_mul_of_memLp_four (huM_b (t - 1 - (i : ℤ))).2
          (huT_b (t - 1 - (j : ℤ))).2).integrable one_le_two
        have hiTM := (memLp_two_mul_of_memLp_four (huT_b (t - 1 - (i : ℤ))).2
          (huM_b (t - 1 - (j : ℤ))).2).integrable one_le_two
        have hiTT := (memLp_two_mul_of_memLp_four (huT_b (t - 1 - (i : ℤ))).2
          (huT_b (t - 1 - (j : ℤ))).2).integrable one_le_two
        rw [h1, h2, ← integral_sub
          ((memLp_two_mul_of_memLp_four (hu_prod.memLp_four (t - 1 - (i : ℤ)))
            (hu_prod.memLp_four (t - 1 - (j : ℤ)))).integrable one_le_two)
          ((memLp_two_mul_of_memLp_four (huM_b (t - 1 - (i : ℤ))).2
            (huM_b (t - 1 - (j : ℤ))).2).integrable one_le_two),
          ← integral_add hiMT hiTM, ← integral_add (hiMT.fun_add hiTM) hiTT]
        refine integral_congr_ae ?_
        filter_upwards [hsplit (t - 1 - (i : ℤ)), hsplit (t - 1 - (j : ℤ))] with p' hi' hj'
        dsimp only [uL, uM, uT, α, β] at hi' hj' ⊢; rw [hi', hj']; ring
      have hae : ∀ᵐ p ∂P₂, (X M N p (Sum.inl (i, j))) ^ 2 =
          (N : ℝ)⁻¹ * (S1 p + S2 p + S3 p) ^ 2 := by
        filter_upwards [(eventually_all_finset _).mpr fun t (_ : t ∈ Finset.Icc (1 : ℤ) (N : ℤ)) ↦
            (hsplit (t - 1 - (i : ℤ))).and (hsplit (t - 1 - (j : ℤ)))] with p hp
        have hX_eq : X M N p (Sum.inl (i, j)) = (Real.sqrt (N : ℝ))⁻¹ * (S1 p + S2 p + S3 p) := by
          dsimp only [X, S, Z]; rw [PiLp.sub_apply, stationaryBuildingBlock_eq_sum hN,
            stationaryBuildingBlock_eq_sum hN]
          change (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (i, j))) (∑ t ∈ Finset.Icc 1 N, _) -
            (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (i, j))) (∑ t ∈ Finset.Icc 1 N, _) = _
          rw [map_sum, map_sum]
          have hproj (w : EuclideanSpace ℝ (BuildingBlockIdx n)) :
              (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (i, j))) w = w (Sum.inl (i, j)) := rfl
          simp_rw [hproj, PiLp.smul_apply, smul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; dsimp only [S1, S2, S3]
          rw [← sum_Icc_nat_eq_int, ← sum_Icc_nat_eq_int, ← sum_Icc_nat_eq_int]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have ht_int : (t : ℤ) ∈ Finset.Icc (1 : ℤ) (N : ℤ) :=
            Finset.mem_Icc.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp ht).1,
              by exact_mod_cast (Finset.mem_Icc.mp ht).2⟩
          rw [(hp (t : ℤ) ht_int).1, (hp (t : ℤ) ht_int).2]
          linarith [hcov_diff (t : ℤ)]
        rw [hX_eq, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le]
      rw [integral_congr_ae hae, integral_const_mul]
      have hS1_lp : MemLp S1 2 P₂ := memLp_finsetSum _ fun t _ ↦
        (memLp_two_mul_of_memLp_four (huM_b (t - 1 - (i : ℤ))).2
          (huT_b (t - 1 - (j : ℤ))).2).sub (memLp_const _)
      have hS2_lp : MemLp S2 2 P₂ := memLp_finsetSum _ fun t _ ↦
        (memLp_two_mul_of_memLp_four (huT_b (t - 1 - (i : ℤ))).2
          (huM_b (t - 1 - (j : ℤ))).2).sub (memLp_const _)
      have hS3_lp : MemLp S3 2 P₂ := memLp_finsetSum _ fun t _ ↦
        (memLp_two_mul_of_memLp_four (huT_b (t - 1 - (i : ℤ))).2
          (huT_b (t - 1 - (j : ℤ))).2).sub (memLp_const _)
      have h3 : ∫ p, (S1 p + S2 p + S3 p) ^ 2 ∂P₂ ≤ 3 * ∫ p, (S1 p) ^ 2 ∂P₂ +
          3 * ∫ p, (S2 p) ^ 2 ∂P₂ + 3 * ∫ p, (S3 p) ^ 2 ∂P₂ := by
        have h12 := (hS1_lp.integrable_sq.const_mul 3).fun_add (hS2_lp.integrable_sq.const_mul 3)
        have h123 := h12.fun_add (hS3_lp.integrable_sq.const_mul 3)
        have hm := integral_mono ((hS1_lp.add hS2_lp).add hS3_lp).integrable_sq h123 fun p ↦
          show (S1 p + S2 p + S3 p) ^ 2 ≤ 3 * (S1 p) ^ 2 + 3 * (S2 p) ^ 2 + 3 * (S3 p) ^ 2 by
            nlinarith [sq_nonneg (S1 p - S2 p), sq_nonneg (S2 p - S3 p), sq_nonneg (S3 p - S1 p)]
        change _ ≤ ∫ p, 3 * (S1 p) ^ 2 + 3 * (S2 p) ^ 2 + 3 * (S3 p) ^ 2 ∂P₂ at hm
        rwa [integral_add h12 (hS3_lp.integrable_sq.const_mul 3),
          integral_add (hS1_lp.integrable_sq.const_mul 3) (hS2_lp.integrable_sq.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul] at hm
      have hCe4_nn : 0 ≤ Ce4 := integral_nonneg fun _ ↦ by positivity
      have hbd {φ ψ : ℕ → ℝ} (hφs : Summable fun k ↦ |φ k|) (hψs : Summable fun k ↦ |ψ k|)
          (hprod : (∑' k, |φ k|) ^ 2 * (∑' k, |ψ k|) ^ 2 ≤ H₁ ^ 2 * (tailSum M) ^ 2) :
          ∫ p, (∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), (causalLinearProcess φ eL (t - 1 - (i : ℤ)) p *
            causalLinearProcess ψ eL (t - 1 - (j : ℤ)) p - ∫ p',
              causalLinearProcess φ eL (t - 1 - (i : ℤ)) p' *
              causalLinearProcess ψ eL (t - 1 - (j : ℤ)) p' ∂P₂)) ^ 2 ∂P₂ ≤
            16 * H₁ ^ 2 * (tailSum M) ^ 2 * Ce4 * (N : ℝ) := by
        have hτ := integral_sum_Icc_linearProcess_mul_linearProcess_sub_sq_le hu_prod.indep_innov
          hu_prod.mean_zero_innov he_mem4 (fun t ↦ (he_m4 t).le) hφs hψs N
          (1 + (i : ℤ)) (1 + (j : ℤ))
        simp_rw [show ∀ t : ℤ, t - (1 + (i : ℤ)) = t - 1 - (i : ℤ) by intro; ring,
          show ∀ t : ℤ, t - (1 + (j : ℤ)) = t - 1 - (j : ℤ) by intro; ring] at hτ
        exact hτ.trans (by nlinarith [mul_nonneg hCe4_nn (Nat.cast_nonneg N)])
      have h1 := hbd hα_sum hβ_sum (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _) hα_le 2) (sq_nonneg _))
      have h2 := hbd hβ_sum hα_sum (by
        dsimp only [tailSum, β]
        rw [mul_comm (H₁ ^ 2)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _) hα_le 2) (sq_nonneg _))
      have h3' := hbd hβ_sum hβ_sum (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ abs_nonneg _) hβ_le 2) (sq_nonneg _))
      have hS123_le : 3 * ∫ p, (S1 p) ^ 2 ∂P₂ + 3 * ∫ p, (S2 p) ^ 2 ∂P₂ +
          3 * ∫ p, (S3 p) ^ 2 ∂P₂ ≤ 144 * H₁ ^ 2 * (tailSum M) ^ 2 * Ce4 * (N : ℝ) := by
        linarith
      refine (mul_le_mul_of_nonneg_left (h3.trans hS123_le)
        (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
      field_simp [hN_pos.ne']
    dsimp only [C]; rw [hinr_inr, add_zero]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_sum fun ij _ ↦ hinl ij).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    · refine (Finset.sum_le_sum fun i _ ↦ hinr_inl i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨Q_s, hQs_psd, _, hQs_cov, hS_dist⟩ :=
    tendstoInDistribution_sum_multivariateGaussian_of_l2_approx (S := S) (Z := Z) (X := X)
      (Q := Q_seq) (C := C) (hS_Lp 0).aemeasurable (fun _ _ _ _ p ↦ (add_sub_cancel _ _).symm)
      (fun N _ ↦ hZ_Lp 1 N) (fun M _ ↦ (stationary_clt_trunc hu hv M).1)
      (fun M _ ↦ (stationary_clt_trunc hu hv M).2.1)
      (fun M _ ↦ (stationary_clt_trunc hu hv M).2.2) hX_bound hC_lim
  have hQ_eq : Q_s = Q := by
    ext a b
    have hS_cov : Tendsto (fun N ↦ ∫ p, S N p a * S N p b ∂P₂) atTop (𝓝 (Q a b)) := by
      have hmom := tendsto_stationary_buildingBlock_secondMoment hu hv hu.summable_abs_filter a b
      rwa [show causalLinearProcess h eL = uL from
        funext fun z ↦ funext fun p ↦ (huL_eq z p).symm] at hmom
    exact tendsto_nhds_unique (hQs_cov a b) hS_cov
  exact ⟨hQ_eq ▸ hQs_psd, hQ_eq ▸ hS_dist⟩

/-- **Positive semidefiniteness of the joint building-block covariance matrix $Q_s$**
(`buildingBlockCovMatrix`), proved from the product-space joint Gaussian CLT. -/
theorem posSemidef_buildingBlockCovMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P) :
    (buildingBlockCovMatrix n σ_e_sq ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2)
      σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h).PosSemidef :=
  (stationaryBuildingBlock_prod_psd_and_clt hu hv).1

/-- **Product-space joint Gaussian CLT (stationary design)**: on $(\Omega \times \Omega, P \otimes
P)$, the vectorized stationary building-block triple converges in distribution to
$\mathcal{N}(0, Q_s)$. -/
theorem tendstoInDistribution_stationaryBuildingBlock_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) :
    TendstoInDistribution (fun N p ↦ buildingBlockVec
      (stationaryBuildingBlockSample n N (prodInputLift u) (prodNoiseLift v) σ_e_sq σ_sq h p))
      atTop id (fun _ ↦ P.prod P)
      (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq
        ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h)) :=
  (stationaryBuildingBlock_prod_psd_and_clt hu hv).2

/-- **Original-space joint Gaussian CLT (stationary design, Theorem 1 eq. (9))**:
$(\sqrt{N}(\Phi_{\mathrm{stat}}^\top \Phi_{\mathrm{stat}} / N - \Sigma),
\sqrt{N}(\Phi_{\mathrm{stat}}^\top V / N), \sqrt{N}(V^\top V / N - \sigma^2)) \xrightarrow{d}
\mathcal{N}(0, Q_s)$ on $(\Omega, P)$. -/
theorem tendstoInDistribution_stationaryBuildingBlock {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P) :
    TendstoInDistribution (fun N ω ↦ buildingBlockVec
      (stationaryBuildingBlockSample n N u v σ_e_sq σ_sq h ω))
      atTop id (fun _ ↦ P)
      (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq
        ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h)) := by
  have hprod := tendstoInDistribution_stationaryBuildingBlock_prod hu hv
  have hId (N : ℕ) : IdentDistrib
      (fun ω ↦ buildingBlockVec (stationaryBuildingBlockSample n N u v σ_e_sq σ_sq h ω))
      (fun p ↦ buildingBlockVec
        (stationaryBuildingBlockSample n N (prodInputLift u) (prodNoiseLift v) σ_e_sq σ_sq h p))
      P (P.prod P) := by
    let Iu := Set.Icc (1 - (n : ℤ)) ((N : ℤ) - 1); let Iv := Set.Icc (1 : ℤ) (N : ℤ)
    let G : (Iu → ℝ) × (Iv → ℝ) → EuclideanSpace ℝ (BuildingBlockIdx n) := fun fg ↦
      WithLp.toLp 2 fun idx ↦ match idx with
        | Sum.inl (i, j) => Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * (∑ t : Fin N,
            fg.1 ⟨(t : ℤ) - (i : ℤ), by have := i.isLt; omega, by have := t.isLt; omega⟩ *
            fg.1 ⟨(t : ℤ) - (j : ℤ), by have := j.isLt; omega, by have := t.isLt; omega⟩) -
            inputCovMatrix n σ_e_sq h i j)
        | Sum.inr (Sum.inl i) => Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * (∑ t : Fin N,
            fg.1 ⟨(t : ℤ) - (i : ℤ), by have := i.isLt; omega, by have := t.isLt; omega⟩ *
            fg.2 ⟨(t : ℤ) + 1, by omega, by have := t.isLt; omega⟩))
        | Sum.inr (Sum.inr ()) => Real.sqrt (N : ℝ) * ((∑ t : Fin N,
            fg.2 ⟨(t : ℤ) + 1, by omega, by have := t.isLt; omega⟩ *
            fg.2 ⟨(t : ℤ) + 1, by omega, by have := t.isLt; omega⟩) / (N : ℝ) - σ_sq)
    have hG : Measurable G := (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun idx ↦ by
        rcases idx with ⟨i, j⟩ | i | u <;> (try cases u) <;> fun_prop)
    have hcomp := (identDistrib_firWindow_prod (fun t ↦ (hu.memLp_four t).aemeasurable)
      hv.aemeasurable_noise hind N).comp hG
    have hG_fst : AEMeasurable (G ∘ fun ω ↦
        (fun (i : Iu) ↦ u i.1 ω, fun (j : Iv) ↦ v j.1 ω)) P :=
      hG.comp_aemeasurable ((aemeasurable_pi_iff.mpr fun (i : Iu) ↦
        (hu.memLp_four i.1).aemeasurable).prodMk
        (aemeasurable_pi_iff.mpr fun (j : Iv) ↦ hv.aemeasurable_noise j.1))
    have hG_snd : AEMeasurable (G ∘ fun p ↦
        (fun (i : Iu) ↦ prodInputLift u i.1 p, fun (j : Iv) ↦ prodNoiseLift v j.1 p))
        (P.prod P) :=
      hG.comp_aemeasurable ((aemeasurable_pi_iff.mpr fun (i : Iu) ↦
        (hu.prodLift.memLp_four i.1).aemeasurable).prodMk
        (aemeasurable_pi_iff.mpr fun (j : Iv) ↦ hv.prodLift.aemeasurable_noise j.1))
    refine (IdentDistrib.of_ae_eq hG_fst (.of_forall fun ω ↦ by
      ext idx; rcases idx with ⟨i, j⟩ | i | u <;> (try cases u) <;>
        simp [G, stationaryBuildingBlockSample_apply, Matrix.mul_apply, Matrix.mulVec,
          dotProduct])).symm.trans
      (hcomp.trans (IdentDistrib.of_ae_eq hG_snd (.of_forall fun p ↦ by
        ext idx; rcases idx with ⟨i, j⟩ | i | u <;> (try cases u) <;>
          simp [G, stationaryBuildingBlockSample_apply, Matrix.mul_apply, Matrix.mulVec,
            dotProduct])))
  refine ⟨fun N ↦ (hId N).aemeasurable_fst, hprod.aemeasurable_limit, ?_⟩
  have hmap :
      (fun N ↦ (⟨Measure.map (fun ω ↦ buildingBlockVec
        (stationaryBuildingBlockSample n N u v σ_e_sq σ_sq h ω)) P, inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (BuildingBlockIdx n)))) =
        fun N ↦ ⟨Measure.map (fun p ↦ buildingBlockVec (stationaryBuildingBlockSample n N
          (prodInputLift u) (prodNoiseLift v) σ_e_sq σ_sq h p)) (P.prod P), inferInstance⟩ :=
    funext fun N ↦ Subtype.ext (hId N).map_eq
  rw [hmap]
  exact hprod.tendsto

/-- **Joint Gaussian CLT (pre-windowed FIR design, Theorem 1 eq. (9))**:
$\mathrm{vec}(\sqrt{N}(\Phi^\top \Phi / N - \Sigma), \sqrt{N}(\Phi^\top V / N),
\sqrt{N}(V^\top V / N - \sigma^2)) \xrightarrow{d} \mathcal{N}(0, Q_s)$ on $(\Omega, P)$. -/
theorem tendstoInDistribution_firBuildingBlock {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ}
    {σ_e_sq σ_sq : ℝ} (hu : IsFIRInputProcess n h e u σ_e_sq P)
    (hv : IsFIRNoiseProcess v σ_sq P) (hind : IsIndependentFIRInputNoise n u v P) :
    TendstoInDistribution (fun N ω ↦ buildingBlockVec
      (firBuildingBlockSample n N u v σ_e_sq σ_sq h ω))
      atTop id (fun _ ↦ P)
      (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq
        ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h)) := by
  have hstat := tendstoInDistribution_stationaryBuildingBlock hu hv hind
  obtain ⟨hv4, _, _⟩ := memLp_four_noise hv
  let X (N : ℕ) (ω : Ω) :=
    buildingBlockVec (stationaryBuildingBlockSample n N u v σ_e_sq σ_sq h ω)
  let F (N : ℕ) (ω : Ω) :=
    buildingBlockVec (firBuildingBlockSample n N u v σ_e_sq σ_sq h ω)
  let D (N : ℕ) (ω : Ω) := F N ω - X N ω
  have hF_meas (N : ℕ) : AEMeasurable (F N) P := by
    have hFeq : F N = fun ω ↦ buildingBlockVec
        (stationaryBuildingBlockSample n N (prewindowedInput u) v σ_e_sq σ_sq h ω) := by
      ext ω idx; rcases idx with ⟨i, j⟩ | i | u <;> (try cases u) <;>
        simp [F, firBuildingBlockSample_apply, stationaryBuildingBlockSample_apply,
          firDesignMatrix_apply, stationaryDesignMatrix_apply, Matrix.mul_apply,
          Matrix.mulVec, dotProduct]
    rw [hFeq]
    exact (memLp_stationaryBuildingBlock_two
      (memLp_four_prewindowed hu.memLp_four) hv4).aemeasurable
  have hD_meas (N : ℕ) : AEMeasurable (D N) P := (hF_meas N).sub (hstat.forall_aemeasurable N)
  have hD_eq (N : ℕ) (ω : Ω) : D N ω = (Real.sqrt (N : ℝ))⁻¹ •
      buildingBlockVec (firGramBoundaryDiff n N u ω, firCrossBoundaryDiff n N u v ω, 0) := by
    ext idx; dsimp only [D, F, X]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rcases idx with ⟨i, j⟩ | i | u
    · simp only [buildingBlockVec_apply_inl, firBuildingBlockSample_apply,
        stationaryBuildingBlockSample_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      have hd := congrArg (fun M ↦ M i j) (transpose_mul_firDesignMatrix_sub_stationary n N u ω)
      simp only [Matrix.sub_apply] at hd
      rw [← mul_sub, show _ - _ = (N : ℝ)⁻¹ * firGramBoundaryDiff n N u ω i j by rw [← hd]; ring,
        ← mul_assoc, sqrt_mul_inv_nat_eq]
    · simp only [buildingBlockVec_apply_inr_inl, firBuildingBlockSample_apply,
        stationaryBuildingBlockSample_apply, Pi.smul_apply, smul_eq_mul]
      have hd := congrFun (transpose_firDesignMatrix_mulVec_sub_stationary n N u v ω) i
      simp only [Pi.sub_apply] at hd
      rw [← mul_sub, ← mul_sub, hd, ← mul_assoc, sqrt_mul_inv_nat_eq]
    · cases u
      simp [firBuildingBlockSample_apply, stationaryBuildingBlockSample_apply]
  have hD_ae : TendstoAE D (fun _ ↦ 0) P := by
    refine (tendstoAE_smul_const_after tendsto_inv_sqrt_nat (N₀ := n - 1)
      (f := fun N ω ↦ buildingBlockVec
        (firGramBoundaryDiff n N u ω, firCrossBoundaryDiff n N u v ω, 0))
      fun N hN ω ↦ by
        rw [firGramBoundaryDiff_eq_of_le hN, firCrossBoundaryDiff_eq_of_le hN]).congr_eventually
      (ae_of_all _ fun ω ↦ Eventually.of_forall fun N ↦ (hD_eq N ω).symm) (.of_forall fun _ ↦ rfl)
  have hD_dist : TendstoInDistribution D atTop
      (fun _ : Ω ↦ (0 : EuclideanSpace ℝ (BuildingBlockIdx n))) (fun _ ↦ P) P :=
    (tendstoInProb_const_iff_tendstoInDistribution hD_meas 0).mp (hD_ae.tendstoInProb hD_meas)
  exact (tendstoInDistribution_add_of_tendstoInDistribution_const hstat hD_dist).congr
    (fun N ↦ .of_forall fun ω ↦ add_sub_cancel (X N ω) (F N ω)) (.of_forall fun _ ↦ add_zero _)

/-- **Original-space joint Gaussian CLT (stationary design, parameterized `HasLaw` form,
Theorem 1 eq. (9))**: for any random vector $Z$ on $(\Omega', P')$ with law
$\mathcal{N}(0, Q_s)$, the vectorized stationary building-block triple converges in distribution to
$Z$. -/
theorem tendstoInDistribution_stationaryBuildingBlock_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq
      ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h)) P') :
    TendstoInDistribution (fun N ω ↦ buildingBlockVec
      (stationaryBuildingBlockSample n N u v σ_e_sq σ_sq h ω)) atTop Z (fun _ ↦ P) P' := by
  have hclt := tendstoInDistribution_stationaryBuildingBlock hu hv hind
  refine ⟨hclt.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  simpa only [Measure.map_id, ← hZ.map_eq] using hclt.tendsto

/-- **Un-vectorized joint Gaussian CLT (stationary design, Theorem 1 eq. (9))**: on
$\mathbb{R}^{n \times n} \times \mathbb{R}^n \times \mathbb{R}$, the stationary building-block
triple converges in distribution to $(\Gamma, \upsilon, \rho) = \mathrm{buildingBlockTuple}(Z)$ for
any $Z \sim \mathcal{N}(0, Q_s)$. -/
theorem tendstoInDistribution_stationaryBuildingBlockTuple {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq
      ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h)) P') :
    TendstoInDistribution (fun N ω ↦ stationaryBuildingBlockSample n N u v σ_e_sq σ_sq h ω)
      atTop (fun ω' ↦ buildingBlockTuple (Z ω')) (fun _ ↦ P) P' := by
  have hcomp :=
    (tendstoInDistribution_stationaryBuildingBlock_hasLaw hu hv hind hZ).continuous_comp
      (buildingBlockEquiv n).symm.continuous
  simpa only [Function.comp_def, buildingBlockEquiv_symm_apply,
    buildingBlockTuple_buildingBlockVec] using hcomp

/-- **Joint Gaussian CLT (parameterized `HasLaw` form, Theorem 1 eq. (9))**: for any random vector
$Z$ on $(\Omega', P')$ with law $\mathcal{N}(0, Q_s)$, the vectorized pre-windowed building-block
triple converges in distribution to $Z$. -/
theorem tendstoInDistribution_firBuildingBlock_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq
      ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h)) P') :
    TendstoInDistribution (fun N ω ↦ buildingBlockVec
      (firBuildingBlockSample n N u v σ_e_sq σ_sq h ω)) atTop Z (fun _ ↦ P) P' := by
  have hclt := tendstoInDistribution_firBuildingBlock hu hv hind
  refine ⟨hclt.forall_aemeasurable, hZ.aemeasurable, ?_⟩
  simpa only [Measure.map_id, ← hZ.map_eq] using hclt.tendsto

/-- **Un-vectorized joint Gaussian CLT (Theorem 1 eq. (9))**: on
$\mathbb{R}^{n \times n} \times \mathbb{R}^n \times \mathbb{R}$, the pre-windowed building-block
triple $(\sqrt{N}(\Phi^\top \Phi / N - \Sigma), \sqrt{N}(\Phi^\top V / N),
\sqrt{N}(V^\top V / N - \sigma^2))$ converges in distribution to $(\Gamma, \upsilon, \rho) =
\mathrm{buildingBlockTuple}(Z)$ for any $Z \sim \mathcal{N}(0, Q_s)$. -/
theorem tendstoInDistribution_firBuildingBlockTuple {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {n : ℕ} {h : ℕ → ℝ} {e u v : ℤ → Ω → ℝ} {σ_e_sq σ_sq : ℝ}
    (hu : IsFIRInputProcess n h e u σ_e_sq P) (hv : IsFIRNoiseProcess v σ_sq P)
    (hind : IsIndependentFIRInputNoise n u v P) {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq
      ((∫ ω, (e 0 ω) ^ 4 ∂P) / σ_e_sq ^ 2) σ_sq (∫ ω, (v 1 ω) ^ 4 ∂P) h)) P') :
    TendstoInDistribution (fun N ω ↦ firBuildingBlockSample n N u v σ_e_sq σ_sq h ω)
      atTop (fun ω' ↦ buildingBlockTuple (Z ω')) (fun _ ↦ P) P' := by
  have hcomp := (tendstoInDistribution_firBuildingBlock_hasLaw hu hv hind hZ).continuous_comp
    (buildingBlockEquiv n).symm.continuous
  simpa only [Function.comp_def, buildingBlockEquiv_symm_apply,
    buildingBlockTuple_buildingBlockVec] using hcomp

end JointCLT

/-! ### 4. Limit Gaussian Covariance Identities (Theorem 1 Eqs. 10a–10f) -/

section LimitGaussianMoments

private lemma memLp_coord_of_hasLaw_multivariateGaussian {ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω'] {P' : Measure Ω'} {Z : Ω' → EuclideanSpace ℝ ι} {Q : Matrix ι ι ℝ}
    (hZ : HasLaw Z (multivariateGaussian 0 Q) P') (a : ι) :
    MemLp (fun ω' ↦ Z ω' a) 2 P' :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hZ.hasGaussianLaw.memLp_two

/-- For any centered multivariate Gaussian random vector $Z \sim \mathcal{N}(0, Q)$ with $Q \succeq
0$, the coordinate second moments satisfy $\mathbb{E}[Z_a Z_b] = Q_{a, b}$. -/
theorem integral_mul_of_hasLaw_multivariateGaussian {ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ ι} {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) (hZ : HasLaw Z (multivariateGaussian 0 Q) P') (a b : ι) :
    ∫ ω', Z ω' a * Z ω' b ∂P' = Q a b := by
  have hZa : MemLp (fun ω' ↦ Z ω' a) 2 P' :=
    memLp_coord_of_hasLaw_multivariateGaussian hZ a
  have hZb : MemLp (fun ω' ↦ Z ω' b) 2 P' :=
    memLp_coord_of_hasLaw_multivariateGaussian hZ b
  have hmean (c : ι) : ∫ ω', Z ω' c ∂P' = 0 := by
    have h1 := hZ.integral_comp (f := fun x : EuclideanSpace ℝ ι ↦ x c)
      (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.aestronglyMeasurable
    simpa only [Function.comp_def, TauCeti.Probability.integral_eval_multivariateGaussian,
      PiLp.zero_apply] using h1
  have hcov := hZ.covariance_fun_comp (f := fun x : EuclideanSpace ℝ ι ↦ x a)
    (g := fun x : EuclideanSpace ℝ ι ↦ x b)
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.aemeasurable
    (EuclideanSpace.proj (𝕜 := ℝ) b).continuous.measurable.aemeasurable
  rw [covariance_eval_multivariateGaussian hQ a b, covariance_eq_sub hZa hZb] at hcov
  simpa only [Pi.mul_apply, hmean a, hmean b, mul_zero, sub_zero] using hcov

/-- **Limit Gaussian mean-zero identities (Theorem 1)**: for $Z \sim \mathcal{N}(0, Q_s)$ and
$(\Gamma, \upsilon, \rho) = \mathrm{buildingBlockTuple}(Z)$, $\mathbb{E}[\Gamma_{i,j}] = 0$,
$\mathbb{E}[\upsilon] = 0$, and $\mathbb{E}[\rho] = 0$. -/
theorem integral_limit_buildingBlock_eq_zero {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ} {σ_e_sq ε_e σ_sq m4_v : ℝ}
    {h : ℕ → ℝ} {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h)) P') :
    (∀ i j : Fin n, ∫ ω', (buildingBlockTuple (Z ω')).1 i j ∂P' = 0) ∧
      (∫ ω', (buildingBlockTuple (Z ω')).2.1 ∂P' = 0) ∧
      (∫ ω', (buildingBlockTuple (Z ω')).2.2 ∂P' = 0) := by
  have hcoord (c : BuildingBlockIdx n) : ∫ ω', Z ω' c ∂P' = 0 := by
    have h1 := hZ.integral_comp (f := fun x : EuclideanSpace ℝ (BuildingBlockIdx n) ↦ x c)
      (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.aestronglyMeasurable
    simpa only [Function.comp_def, TauCeti.Probability.integral_eval_multivariateGaussian,
      PiLp.zero_apply] using h1
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · simpa only [buildingBlockTuple_apply, Matrix.of_apply] using hcoord (Sum.inl (i, j))
  · have hi_lp (i : Fin n) : MemLp (fun ω' ↦ Z ω' (Sum.inr (Sum.inl i))) 2 P' :=
      memLp_coord_of_hasLaw_multivariateGaussian hZ (Sum.inr (Sum.inl i))
    have hint : Integrable (fun ω' ↦ (buildingBlockTuple (Z ω')).2.1) P' :=
      integrable_pi_iff.mpr fun i ↦ by
        simpa only [buildingBlockTuple_apply] using (hi_lp i).integrable one_le_two
    ext i
    have hi : (ContinuousLinearMap.proj (R := ℝ) i) (∫ ω', (buildingBlockTuple (Z ω')).2.1 ∂P') =
        0 := by
      rw [← (ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hint]
      simpa only [ContinuousLinearMap.proj_apply, buildingBlockTuple_apply] using
        hcoord (Sum.inr (Sum.inl i))
    simpa only [ContinuousLinearMap.proj_apply, Pi.zero_apply] using hi
  · simpa only [buildingBlockTuple_apply] using hcoord (Sum.inr (Sum.inr ()))

/-- **Limit Gaussian Gram Kronecker covariance (Theorem 1 eq. (10a))**:
$\mathbb{E}[\Gamma \otimes \Gamma] = C_\Gamma$. -/
theorem integral_limit_gamma_kronecker {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ} {σ_e_sq ε_e σ_sq m4_v : ℝ}
    {h : ℕ → ℝ} {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hQ : (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h).PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h)) P') :
    Matrix.of (fun p q : Fin n × Fin n ↦
      ∫ ω', ((buildingBlockTuple (Z ω')).1 ⊗ₖ (buildingBlockTuple (Z ω')).1) p q ∂P') =
      gramAsymptoticCov n σ_e_sq ε_e h := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simpa only [Matrix.of_apply, Matrix.kroneckerMap_apply, buildingBlockTuple_apply,
    buildingBlockCovMatrix_apply_inl_inl] using
    integral_mul_of_hasLaw_multivariateGaussian hQ hZ (Sum.inl (i₁, i₂)) (Sum.inl (j₁, j₂))

/-- **Limit Gaussian cross-product covariance (Theorem 1 eq. (10b))**:
$\mathbb{E}[\upsilon \upsilon^\top] = \sigma^2 \Sigma$. -/
theorem integral_limit_upsilon_mul_transpose {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ} {σ_e_sq ε_e σ_sq m4_v : ℝ}
    {h : ℕ → ℝ} {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hQ : (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h).PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h)) P') :
    Matrix.of (fun i j : Fin n ↦
      ∫ ω', (buildingBlockTuple (Z ω')).2.1 i * (buildingBlockTuple (Z ω')).2.1 j ∂P') =
      σ_sq • inputCovMatrix n σ_e_sq h := by
  ext i j
  simpa only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, buildingBlockTuple_apply,
    buildingBlockCovMatrix_apply_inr_inl_inr_inl] using
    integral_mul_of_hasLaw_multivariateGaussian hQ hZ (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))

/-- **Limit Gaussian noise-variance second moment (Theorem 1 eq. (10c))**:
$\mathbb{E}[\rho^2] = \mathbb{E}[v(1)^4] - \sigma^4$. -/
theorem integral_limit_rho_sq {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ} {σ_e_sq ε_e σ_sq m4_v : ℝ}
    {h : ℕ → ℝ} {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hQ : (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h).PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h)) P') :
    ∫ ω', ((buildingBlockTuple (Z ω')).2.2) ^ 2 ∂P' = m4_v - σ_sq ^ 2 := by
  simpa only [sq, buildingBlockTuple_apply, buildingBlockCovMatrix_apply_inr_inr_inr_inr] using
    integral_mul_of_hasLaw_multivariateGaussian hQ hZ (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))

/-- **Limit Gaussian uncorrelatedness of $\upsilon$ and $\Gamma$ (Theorem 1 eq. (10d))**:
$\mathbb{E}[\upsilon_{k_1} \Gamma_{k_2, l_2}] = 0$ (and $\mathbb{E}[\upsilon \otimes \Gamma] =
0$). -/
theorem integral_limit_upsilon_kronecker_gamma {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ} {σ_e_sq ε_e σ_sq m4_v : ℝ}
    {h : ℕ → ℝ} {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hQ : (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h).PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h)) P') :
    (∀ k₁ k₂ l₂ : Fin n,
      ∫ ω', (buildingBlockTuple (Z ω')).2.1 k₁ * (buildingBlockTuple (Z ω')).1 k₂ l₂ ∂P' = 0) ∧
    Matrix.of (fun (p : Fin n × Fin n) (q : Fin 1 × Fin n) ↦ ∫ ω',
      (Matrix.replicateCol (Fin 1) (buildingBlockTuple (Z ω')).2.1 ⊗ₖ
        (buildingBlockTuple (Z ω')).1) p q ∂P') = 0 := by
  have hentry (k₁ k₂ l₂ : Fin n) :
      ∫ ω', (buildingBlockTuple (Z ω')).2.1 k₁ * (buildingBlockTuple (Z ω')).1 k₂ l₂ ∂P' = 0 := by
    simpa only [buildingBlockTuple_apply, Matrix.of_apply, buildingBlockCovMatrix_apply_inr_inl]
      using integral_mul_of_hasLaw_multivariateGaussian hQ hZ (Sum.inr (Sum.inl k₁))
        (Sum.inl (k₂, l₂))
  refine ⟨hentry, ?_⟩
  ext ⟨k₁, k₂⟩ ⟨_, l₂⟩
  simpa only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.replicateCol_apply,
    Matrix.zero_apply] using hentry k₁ k₂ l₂

/-- **Limit Gaussian uncorrelatedness of $\rho$ and $\upsilon$ (Theorem 1 eq. (10e))**:
$\mathbb{E}[\rho \upsilon_i] = 0$ and $\mathbb{E}[\rho \upsilon] = 0$. -/
theorem integral_limit_rho_mul_upsilon {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ} {σ_e_sq ε_e σ_sq m4_v : ℝ}
    {h : ℕ → ℝ} {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hQ : (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h).PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h)) P') :
    (∀ i : Fin n,
      ∫ ω', (buildingBlockTuple (Z ω')).2.2 * (buildingBlockTuple (Z ω')).2.1 i ∂P' = 0) ∧
    (∫ ω', (buildingBlockTuple (Z ω')).2.2 • (buildingBlockTuple (Z ω')).2.1 ∂P' = 0) := by
  have hentry (i : Fin n) :
      ∫ ω', (buildingBlockTuple (Z ω')).2.2 * (buildingBlockTuple (Z ω')).2.1 i ∂P' = 0 := by
    simpa only [buildingBlockTuple_apply, buildingBlockCovMatrix_apply_inr_inr_inr_inl] using
      integral_mul_of_hasLaw_multivariateGaussian hQ hZ (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl i))
  refine ⟨hentry, ?_⟩
  have hρ_lp : MemLp (fun ω' ↦ Z ω' (Sum.inr (Sum.inr ()))) 2 P' :=
    memLp_coord_of_hasLaw_multivariateGaussian hZ (Sum.inr (Sum.inr ()))
  have hυ_lp (i : Fin n) : MemLp (fun ω' ↦ Z ω' (Sum.inr (Sum.inl i))) 2 P' :=
    memLp_coord_of_hasLaw_multivariateGaussian hZ (Sum.inr (Sum.inl i))
  have hint : Integrable (fun ω' ↦ (buildingBlockTuple (Z ω')).2.2 •
      (buildingBlockTuple (Z ω')).2.1) P' :=
    integrable_pi_iff.mpr fun i ↦ by
      simpa only [buildingBlockTuple_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_def] using
        hρ_lp.integrable_mul (hυ_lp i)
  ext i
  rw [show (∫ ω', (buildingBlockTuple (Z ω')).2.2 • (buildingBlockTuple (Z ω')).2.1 ∂P') i =
      (ContinuousLinearMap.proj (R := ℝ) i)
        (∫ ω', (buildingBlockTuple (Z ω')).2.2 • (buildingBlockTuple (Z ω')).2.1 ∂P') from rfl,
    ← (ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hint]
  simpa only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
    hentry i

/-- **Limit Gaussian uncorrelatedness of $\rho$ and $\Gamma$ (Theorem 1 eq. (10f))**:
$\mathbb{E}[\rho \Gamma_{i, j}] = 0$ (and $\mathbb{E}[\rho \Gamma] = 0$). -/
theorem integral_limit_rho_mul_gamma {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {n : ℕ} {σ_e_sq ε_e σ_sq m4_v : ℝ}
    {h : ℕ → ℝ} {Z : Ω' → EuclideanSpace ℝ (BuildingBlockIdx n)}
    (hQ : (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h).PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 (buildingBlockCovMatrix n σ_e_sq ε_e σ_sq m4_v h)) P') :
    (∀ i j : Fin n,
      ∫ ω', (buildingBlockTuple (Z ω')).2.2 * (buildingBlockTuple (Z ω')).1 i j ∂P' = 0) ∧
    Matrix.of (fun i j : Fin n ↦
      ∫ ω', (buildingBlockTuple (Z ω')).2.2 * (buildingBlockTuple (Z ω')).1 i j ∂P') = 0 := by
  have hentry (i j : Fin n) :
      ∫ ω', (buildingBlockTuple (Z ω')).2.2 * (buildingBlockTuple (Z ω')).1 i j ∂P' = 0 := by
    simpa only [buildingBlockTuple_apply, Matrix.of_apply, buildingBlockCovMatrix_apply_inr_inl]
      using integral_mul_of_hasLaw_multivariateGaussian hQ hZ (Sum.inr (Sum.inr ()))
        (Sum.inl (i, j))
  refine ⟨hentry, ?_⟩
  ext i j; simpa only [Matrix.of_apply, Matrix.zero_apply] using hentry i j

end LimitGaussianMoments

end Papers.arxiv_2112_10319.FIRLeastSquares
