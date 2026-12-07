module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidak Pal Singh, Gregor Bachmann, Thomas
   Hofmann, "Analytic Insights into Structure and Rank of Neural Network Hessian Maps",
   arXiv:2106.16225 (v2), https://arxiv.org/abs/2106.16225. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2106_16225.NonlinearJacobian
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Provable Hessian Degeneracy for One-Hidden-Layer Nonlinear Networks

This module formalizes empirical and population outer-product Hessian rank bounds (Theorem 9),
rank lower-semicontinuity under matrix limits, population input-covariance range reduction
(Remark R2), verified second-order Fréchet derivatives of the squared-loss gradient, interpolating
loss-Hessian rank bounds (Corollary 10), and parameter-redundancy and nullspace dimension lower
bounds (Fact 11) for one-hidden-layer nonlinear networks with $1$-homogeneous activations from
Section 7.1 and Appendix S6.3 of S. P. Singh, G. Bachmann, and T. Hofmann, *Analytic Insights into
Structure and Rank of Neural Network Hessian Maps* (`arXiv:2106.16225v2`) under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2106.16225».empiricalNonlinearOuterHessian`,
  `Papers.«arxiv-2106.16225».rank_empiricalNonlinearOuterHessian_preprocess_eq`,
  `Papers.«arxiv-2106.16225».rank_empiricalNonlinearOuterHessian_le`.
- `Papers.«arxiv-2106.16225».eventually_rank_le_of_tendsto`,
  `Papers.«arxiv-2106.16225».rank_le_of_tendsto`, `Papers.«arxiv-2106.16225».activeNeurons`,
  `Papers.«arxiv-2106.16225».populationInputCov`,
  `Papers.«arxiv-2106.16225».ae_mem_range_populationInputCov`,
  `Papers.«arxiv-2106.16225».populationNonlinearOuterHessian`,
  `Papers.«arxiv-2106.16225».rank_populationNonlinearOuterHessian_eq_of_ae_mem_range`,
  `Papers.«arxiv-2106.16225».rank_populationNonlinearOuterHessian_le`.
- `Papers.«arxiv-2106.16225».sampleNonlinearLossGrad`,
  `Papers.«arxiv-2106.16225».hasFDerivAt_toNonlinearDNN_sampleLoss`,
  `Papers.«arxiv-2106.16225».sampleNonlinearFunctionalHessian`,
  `Papers.«arxiv-2106.16225».hasFDerivAt_sampleNonlinearLossGrad`,
  `Papers.«arxiv-2106.16225».empiricalNonlinearLossHessian`,
  `Papers.«arxiv-2106.16225».rank_empiricalNonlinearLossHessian_le_of_zero_residual`,
  `Papers.«arxiv-2106.16225».populationNonlinearLossHessian`,
  `Papers.«arxiv-2106.16225».rank_populationNonlinearLossHessian_le_of_ae_zero_residual`.
- `Papers.«arxiv-2106.16225».nonlinearRankBound_eq_totalParams_sub`,
  `Papers.«arxiv-2106.16225».finrank_ker_populationNonlinearOuterHessian_ge`,
  `Papers.«arxiv-2106.16225».totalHiddenNeurons_le_finrank_ker_populationNonlinearOuterHessian`.

## Source correspondence

- Section 7.1 (`\label{sec:relu-bound}`, `main.tex:507-533`) and Appendix S6
  (`\label{supp:relu-rank}`, `supplementary.tex:1125-1128, 1250-1278`):
  - Remark R2 (`\label{remark:data}`, `supplementary.tex:1125-1128`):
    `rank_empiricalNonlinearOuterHessian_preprocess_eq`, `populationInputCov`,
    `ae_mem_range_populationInputCov`, `rank_populationNonlinearOuterHessian_eq_of_ae_mem_range`.
  - Theorem 9 (`\label{thm:relu-rank}`, `main.tex:507-513`, `supplementary.tex:1250-1259`):
    `empiricalNonlinearOuterHessian`, `rank_empiricalNonlinearOuterHessian_le`,
    `eventually_rank_le_of_tendsto`, `rank_le_of_tendsto`, `activeNeurons`,
    `populationNonlinearOuterHessian`, `rank_populationNonlinearOuterHessian_le`.
  - Corollary 10 (`\label{cor:relu-rank}`, `main.tex:516-519`, `supplementary.tex:1260-1274`):
    `sampleNonlinearLossGrad`, `hasFDerivAt_toNonlinearDNN_sampleLoss`,
    `sampleNonlinearFunctionalHessian`, `hasFDerivAt_sampleNonlinearLossGrad`,
    `empiricalNonlinearLossHessian`, `rank_empiricalNonlinearLossHessian_le_of_zero_residual`,
    `populationNonlinearLossHessian`, `rank_populationNonlinearLossHessian_le_of_ae_zero_residual`.
  - Fact 11 (`main.tex:528-532`): `nonlinearRankBound_eq_totalParams_sub`,
    `finrank_ker_populationNonlinearOuterHessian_ge`,
    `totalHiddenNeurons_le_finrank_ker_populationNonlinearOuterHessian`.
-/

@[expose] public section

namespace Papers.arxiv_2106_16225

open Matrix Filter MeasureTheory
open scoped Kronecker Matrix.Norms.Elementwise

/-! ### 1. Empirical outer-product Hessian, Remark R2 congruence, and Theorem 9 (empirical) -/

private lemma rank_smul_of_ne_zero {p q : Type*} [Fintype q] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix p q ℝ) : (c • A).rank = A.rank := by
  have hrange : LinearMap.range (c • A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, by simpa [Matrix.mulVec_smul] using hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨c⁻¹ • x, by simp [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, hx]⟩⟩
  rw [Matrix.rank, Matrix.rank, hrange]

/-- Empirical outer-product Hessian
$H_o^N = \frac{1}{N} \nabla_\theta F_\theta(X)^\top \nabla_\theta F_\theta(X)$. -/
noncomputable def empiricalNonlinearOuterHessian {d m K N : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) :
    Matrix (ParamIdx 2 ![d, m, K]) (ParamIdx 2 ![d, m, K]) ℝ :=
  (1 / (N : ℝ)) •
    (((toNonlinearDNN V W σ σ').datasetJacobian X)ᵀ * (toNonlinearDNN V W σ σ').datasetJacobian X)

/-- Definitional expansion of `empiricalNonlinearOuterHessian`. -/
theorem empiricalNonlinearOuterHessian_def {d m K N : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) :
    empiricalNonlinearOuterHessian V W σ σ' X =
      (1 / (N : ℝ)) •
        (((toNonlinearDNN V W σ σ').datasetJacobian X)ᵀ *
          (toNonlinearDNN V W σ σ').datasetJacobian X) := rfl

/-- Sample-average decomposition of `empiricalNonlinearOuterHessian`. -/
theorem empiricalNonlinearOuterHessian_eq_sum {d m K N : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) :
    empiricalNonlinearOuterHessian V W σ σ' X =
      (1 / (N : ℝ)) • ∑ s : Fin N,
        ((toNonlinearDNN V W σ σ').nonlinearFullJacobian (fun j ↦ X j s))ᵀ *
          (toNonlinearDNN V W σ σ').nonlinearFullJacobian (fun j ↦ X j s) := by
  rw [empiricalNonlinearOuterHessian_def]
  congr 1
  ext p q
  let X' : Matrix (Fin (![d, m, K] 0)) (Fin N) ℝ := X
  change (((toNonlinearDNN V W σ σ').datasetJacobian X')ᵀ *
      (toNonlinearDNN V W σ σ').datasetJacobian X') p q =
    (∑ s : Fin N,
      ((toNonlinearDNN V W σ σ').nonlinearFullJacobian (fun j ↦ X' j s))ᵀ *
        (toNonlinearDNN V W σ σ').nonlinearFullJacobian (fun j ↦ X' j s)) p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, NonlinearDNN.datasetJacobian_apply,
    Fintype.sum_prod_type, Matrix.sum_apply]

/-- For $N > 0$, `(empiricalNonlinearOuterHessian V W σ σ' X).rank` equals the dataset Jacobian
rank. -/
theorem rank_empiricalNonlinearOuterHessian_eq_rank_datasetJacobian {d m K N : ℕ} (hN : 0 < N)
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) :
    (empiricalNonlinearOuterHessian V W σ σ' X).rank =
      ((toNonlinearDNN V W σ σ').datasetJacobian X).rank := by
  rw [empiricalNonlinearOuterHessian_def,
    rank_smul_of_ne_zero (one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')), rank_transpose_mul_self]

/-- **Remark R2 (`\label{remark:data}`, empirical outer-product Hessian form)**: factoring
`X = C * Xr` with `C.rank = r` preserves the rank of `empiricalNonlinearOuterHessian`. -/
theorem rank_empiricalNonlinearOuterHessian_preprocess_eq {d r m K N : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    {C : Matrix (Fin d) (Fin r) ℝ} (hC : C.rank = r) (Xr : Matrix (Fin r) (Fin N) ℝ) :
    (empiricalNonlinearOuterHessian V W σ σ' (C * Xr)).rank =
      (empiricalNonlinearOuterHessian (V * C) W σ σ' Xr).rank := by
  let Jd : Matrix (Fin N × Fin K) (ParamIdx 2 ![d, m, K]) ℝ :=
    (toNonlinearDNN V W σ σ').datasetJacobian (C * Xr)
  let Jr : Matrix (Fin N × Fin K) (ParamIdx 2 ![r, m, K]) ℝ :=
    (toNonlinearDNN (V * C) W σ σ').datasetJacobian Xr
  let M := nonlinPreprocessParamMatrix m K C
  have hJ : Jd = Jr * M := datasetJacobian_toNonlinearDNN_mul V W σ σ' C Xr
  have hcongr : empiricalNonlinearOuterHessian V W σ σ' (C * Xr) =
      Mᵀ * empiricalNonlinearOuterHessian (V * C) W σ σ' Xr * M := by
    change (1 / (N : ℝ)) • (Jdᵀ * Jd) = Mᵀ * ((1 / (N : ℝ)) • (Jrᵀ * Jr)) * M
    rw [hJ, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [hcongr, rank_conj_nonlinPreprocessParamMatrix_eq _ hC]

private lemma rank_finset_sum_le {ι p q : Type*} [Fintype q] (s : Finset ι)
    (A : ι → Matrix p q ℝ) : (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma rank_empiricalNonlinearOuterHessian_le_dim {r m K N : ℕ} (hr : 1 ≤ r) (hK : 1 ≤ K)
    (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) {σ σ' : ℝ → ℝ}
    (hσ : IsHomogeneousActivation σ σ') (X : Matrix (Fin r) (Fin N) ℝ)
    (activeSet : Finset (Fin m))
    (hact : ∀ i : Fin m, i ∉ activeSet → sampleActDerivDiag V σ' X i = 0) :
    (empiricalNonlinearOuterHessian V W σ σ' X).rank ≤
      activeSet.card * r + activeSet.card * K - activeSet.card := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : empiricalNonlinearOuterHessian V W σ σ' X = 0 := by
      simp [empiricalNonlinearOuterHessian]
    rw [h0, Matrix.rank_zero]; exact Nat.zero_le _
  rw [rank_empiricalNonlinearOuterHessian_eq_rank_datasetJacobian hN,
    ← Matrix.rank_transpose ((toNonlinearDNN V W σ σ').datasetJacobian X),
    ← Matrix.rank_submatrix _ (hiddenUnitParamEquiv r m K) (Equiv.refl _)]
  have hsub : ((toNonlinearDNN V W σ σ').datasetJacobian X)ᵀ.submatrix
      (hiddenUnitParamEquiv r m K) (Equiv.refl _) =
      ∑ i ∈ activeSet, unitDatasetJacobianTranspose V W σ' X i := by
    change ((toNonlinearDNN V W σ σ').datasetJacobian X)ᵀ.submatrix
        (hiddenUnitParamEquiv r m K) id = _
    rw [← sum_unitDatasetJacobianTranspose_eq V W hσ X]
    exact (Finset.sum_subset (Finset.subset_univ activeSet) fun i _ hi ↦
      unitDatasetJacobianTranspose_eq_zero_of_sampleActDerivDiag_eq_zero (hact i hi)).symm
  rw [hsub]
  calc (∑ i ∈ activeSet, unitDatasetJacobianTranspose V W σ' X i).rank
      ≤ ∑ i ∈ activeSet, (unitDatasetJacobianTranspose V W σ' X i).rank :=
        rank_finset_sum_le activeSet _
    _ ≤ ∑ _ ∈ activeSet, (r + K - 1) :=
        Finset.sum_le_sum fun i _ ↦ rank_unitDatasetJacobianTranspose_le hr hK V W σ' X i
    _ = activeSet.card * r + activeSet.card * K - activeSet.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_sub, Nat.mul_add, mul_one]

private lemma nonlinearFullJacobian_zero_of_isHomogeneous {d m K : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) {σ σ' : ℝ → ℝ}
    (hσ : IsHomogeneousActivation σ σ') :
    (toNonlinearDNN V W σ σ').nonlinearFullJacobian (0 : Fin d → ℝ) = 0 := by
  have hσ0 : σ 0 = 0 := by rw [hσ 0, mul_zero]
  refine Matrix.ext fun (c : Fin K) p ↦ ?_
  obtain ⟨q, rfl⟩ := (hiddenUnitParamEquiv d m K).surjective p
  rcases q with ⟨i, j⟩ | ⟨i, c'⟩
  · have h : (toNonlinearDNN V W σ σ').nonlinearFullJacobian (0 : Fin d → ℝ) c ⟨0, (i, j)⟩ =
        W c i * σ' (V i ⬝ᵥ (0 : Fin d → ℝ)) * (0 : Fin d → ℝ) j :=
      toNonlinearDNN_layer0_apply V W σ σ' (0 : Fin d → ℝ) c (i, j)
    rw [hiddenUnitParamEquiv_inl]
    change (toNonlinearDNN V W σ σ').nonlinearFullJacobian (0 : Fin d → ℝ) c ⟨0, (i, j)⟩ = 0
    rw [h]; simp
  · have h : (toNonlinearDNN V W σ σ').nonlinearFullJacobian (0 : Fin d → ℝ) c ⟨1, (c', i)⟩ =
        (1 : Matrix (Fin K) (Fin K) ℝ) c c' * σ (V i ⬝ᵥ (0 : Fin d → ℝ)) :=
      toNonlinearDNN_layer1_apply V W σ σ' (0 : Fin d → ℝ) c (c', i)
    rw [hiddenUnitParamEquiv_inr, Prod.swap_prod_mk]
    change (toNonlinearDNN V W σ σ').nonlinearFullJacobian (0 : Fin d → ℝ) c ⟨1, (c', i)⟩ = 0
    rw [h]; simp [hσ0]

/-- **Empirical outer-product Hessian rank bound (Theorem 9, empirical form)** for ambient input
dimension `d` and effective data rank `r = X.rank ≤ d` via Remark R2. -/
theorem rank_empiricalNonlinearOuterHessian_le {d m K N : ℕ} (hK : 1 ≤ K)
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) {σ σ' : ℝ → ℝ}
    (hσ : IsHomogeneousActivation σ σ') (X : Matrix (Fin d) (Fin N) ℝ)
    (activeSet : Finset (Fin m))
    (hact : ∀ i : Fin m, i ∉ activeSet → sampleActDerivDiag V σ' X i = 0) :
    (empiricalNonlinearOuterHessian V W σ σ' X).rank ≤
      activeSet.card * X.rank + activeSet.card * K - activeSet.card := by
  rcases Nat.eq_zero_or_pos X.rank with hr0 | hr
  · have hrange : LinearMap.range X.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have hX0 : X = 0 := by
      ext j s
      have hs : X *ᵥ Pi.single s 1 = 0 := by
        change X.mulVecLin (Pi.single s 1) = 0
        rw [← Submodule.mem_bot ℝ, ← hrange]
        exact LinearMap.mem_range_self _ _
      simpa [Matrix.mulVec_single] using congr_fun hs j
    subst hX0
    have hJ0 : (toNonlinearDNN V W σ σ').datasetJacobian (0 : Matrix (Fin d) (Fin N) ℝ) = 0 :=
      Matrix.ext fun ⟨_, (c : Fin K)⟩ p ↦
        congr_fun (congr_fun (nonlinearFullJacobian_zero_of_isHomogeneous V W hσ) c) p
    have hH0 : empiricalNonlinearOuterHessian V W σ σ' (0 : Matrix (Fin d) (Fin N) ℝ) = 0 := by
      change (1 / (N : ℝ)) •
        (((toNonlinearDNN V W σ σ').datasetJacobian (0 : Matrix (Fin d) (Fin N) ℝ))ᵀ *
          (toNonlinearDNN V W σ σ').datasetJacobian (0 : Matrix (Fin d) (Fin N) ℝ)) = 0
      rw [hJ0, Matrix.transpose_zero, Matrix.zero_mul, smul_zero]
    rw [hH0, Matrix.rank_zero]; exact Nat.zero_le _
  · obtain ⟨C, Xr, hCX, hC_rk, _⟩ := exists_fullColRank_factorization X
    have hact' : ∀ i : Fin m, i ∉ activeSet → sampleActDerivDiag (V * C) σ' Xr i = 0 := by
      intro i hi
      calc sampleActDerivDiag (V * C) σ' Xr i
          = sampleActDerivDiag V σ' (C * Xr) i := (sampleActDerivDiag_mul_eq V C σ' Xr i).symm
        _ = sampleActDerivDiag V σ' X i := by rw [← hCX]
        _ = 0 := hact i hi
    calc (empiricalNonlinearOuterHessian V W σ σ' X).rank
        = (empiricalNonlinearOuterHessian V W σ σ' (C * Xr)).rank := by rw [← hCX]
      _ = (empiricalNonlinearOuterHessian (V * C) W σ σ' Xr).rank :=
          rank_empiricalNonlinearOuterHessian_preprocess_eq V W σ σ' hC_rk Xr
      _ ≤ activeSet.card * X.rank + activeSet.card * K - activeSet.card :=
          rank_empiricalNonlinearOuterHessian_le_dim hr hK (V * C) W hσ Xr activeSet hact'

/-! ### 2. Rank lower-semicontinuity, population input covariance, and Theorem 9 (population) -/

/-- **Lower-semicontinuity of matrix rank.** -/
theorem eventually_rank_le_of_tendsto {ι p q : Type*} [Finite p] [Fintype q] {fl : Filter ι}
    {H : ι → Matrix p q ℝ} {H_lim : Matrix p q ℝ} (hH : Tendsto H fl (nhds H_lim)) :
    ∀ᶠ N in fl, H_lim.rank ≤ (H N).rank := by
  have := Fintype.ofFinite p
  let b := Module.finBasis ℝ (LinearMap.range H_lim.mulVecLin)
  choose v hv using fun k : Fin H_lim.rank ↦ (b k).2
  let P : Matrix q (Fin H_lim.rank) ℝ := Matrix.of fun j k ↦ v k j
  have hinj : Function.Injective (H_lim * P).mulVec := by
    intro w₁ w₂ hw
    have h0 : H_lim *ᵥ (P *ᵥ (w₁ - w₂)) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_sub, hw, sub_self]
    have hPv : P *ᵥ (w₁ - w₂) = ∑ k : Fin H_lim.rank, (w₁ - w₂) k • v k := by
      ext j; simp [P, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hv' : ∀ k : Fin H_lim.rank, H_lim *ᵥ v k = (b k : p → ℝ) := hv
    have hsum : ∑ k : Fin H_lim.rank, (w₁ - w₂) k • b k = 0 := by
      apply Subtype.ext
      rw [hPv, Matrix.mulVec_sum] at h0
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Matrix.mulVec_smul, hv',
        Submodule.coe_zero] using h0
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum))
  have hrank : (H_lim * P).rank = Fintype.card (Fin H_lim.rank) :=
    ((H_lim * P).rank_eq_card_iff_mulVec_injective).mpr hinj
  have hunit : IsUnit (((H_lim * P)ᵀ * (H_lim * P)).det) := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card (H_lim * P)).mpr hrank
  have hcont : Continuous (fun A : Matrix p q ℝ ↦ ((A * P)ᵀ * (A * P)).det) :=
    ((continuous_id.matrix_mul continuous_const).matrix_transpose.matrix_mul
      (continuous_id.matrix_mul continuous_const)).matrix_det
  have hopen : IsOpen {z : ℝ | IsUnit z} := by simpa only [isUnit_iff_ne_zero] using isOpen_ne
  refine ((hcont.tendsto H_lim).comp hH).eventually (hopen.mem_nhds hunit) |>.mono fun N hN ↦ ?_
  have hN_rank : (H N * P).rank = H_lim.rank := by
    have h1 : (H N * P).rank = Fintype.card (Fin H_lim.rank) :=
      (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card (H N * P)).mp
        (by simpa only [conjTranspose_eq_transpose_of_trivial] using
          (Matrix.isUnit_iff_isUnit_det _).mpr hN)
    simpa using h1
  exact hN_rank ▸ Matrix.rank_mul_le_left (H N) P

/-- **Rank upper-bound preservation under matrix limits.** -/
theorem rank_le_of_tendsto {p q : Type*} [Finite p] [Fintype q]
    {H : ℕ → Matrix p q ℝ} {H_lim : Matrix p q ℝ} {B : ℕ}
    (hH : Tendsto H atTop (nhds H_lim)) (hB : ∀ᶠ N in atTop, (H N).rank ≤ B) :
    H_lim.rank ≤ B := by
  obtain ⟨_, h1, h2⟩ := ((eventually_rank_le_of_tendsto hH).and hB).exists
  exact h1.trans h2

/-- Set of active hidden neurons under input measure `μ`. -/
noncomputable def activeNeurons {d m : ℕ} (V : Matrix (Fin m) (Fin d) ℝ) (σ' : ℝ → ℝ)
    (μ : Measure (Fin d → ℝ)) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ μ {x | σ' (V i ⬝ᵥ x) ≠ 0} ≠ 0

@[simp, grind =]
theorem mem_activeNeurons {d m : ℕ} {V : Matrix (Fin m) (Fin d) ℝ} {σ' : ℝ → ℝ}
    {μ : Measure (Fin d → ℝ)} {i : Fin m} :
    i ∈ activeNeurons V σ' μ ↔ μ {x | σ' (V i ⬝ᵥ x) ≠ 0} ≠ 0 := by
  classical simp [activeNeurons]

private lemma matrix_integral_eq_of_pi {α m n : Type*} [MeasurableSpace α] [Fintype m] [Fintype n]
    (μ : Measure α) (A : α → Matrix m n ℝ) :
    ∫ x, A x ∂μ = Matrix.of (∫ x, (fun i j ↦ A x i j) ∂μ) := by
  ext i j
  exact (congr_fun (congr_fun (((Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv :
    (m → n → ℝ) ≃L[ℝ] Matrix m n ℝ).integral_comp_comm (fun x i' j' ↦ A x i' j')) i) j).symm

/-- Population second-moment / uncentered input covariance matrix
$\Sigma_{xx} = \int x x^\top \, d\mu(x)$. -/
noncomputable def populationInputCov {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∫ x, Matrix.vecMulVec x x ∂μ

/-- Definitional expansion of `populationInputCov`. -/
theorem populationInputCov_def {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    populationInputCov μ = ∫ x, Matrix.vecMulVec x x ∂μ := rfl

/-- `populationInputCov μ` is always symmetric. -/
theorem isSymm_populationInputCov {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    (populationInputCov μ).IsSymm := by
  let A : (Fin d → ℝ) → Fin d → Fin d → ℝ := fun x i j ↦ Matrix.vecMulVec x x i j
  by_cases hInt : Integrable A μ
  · let trMap : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → Fin d → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M i j ↦ M j i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have htr : trMap (∫ x, A x ∂μ) = ∫ x, A x ∂μ := by
      rw [← trMap.integral_comp_comm hInt]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      ext i j; simp [trMap, A, Matrix.vecMulVec_apply]; ring
    rw [populationInputCov_def, matrix_integral_eq_of_pi]
    ext i j; exact congr_fun (congr_fun htr i) j
  · rw [populationInputCov_def, matrix_integral_eq_of_pi, MeasureTheory.integral_undef hInt]
    exact Matrix.isSymm_zero

private lemma dotProduct_mulVec_of_isSymm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) (u v : Fin d → ℝ) :
    u ⬝ᵥ (S *ᵥ v) = (S *ᵥ u) ⬝ᵥ v := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have hij : S j i = S i j := congr_fun (congr_fun hS i) j
  rw [hij]; ring

private lemma dotProduct_self_eq_zero' {d : ℕ} {v : Fin d → ℝ} :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hsq : v i * v i = 0 := le_antisymm
    (calc v i * v i ≤ ∑ j : Fin d, v j * v j :=
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
      _ = 0 := h)
    (mul_self_nonneg (v i))
  exact mul_self_eq_zero.mp hsq

private lemma mem_range_mulVecLin_of_isSymm_of_ker_orth {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) {x : Fin d → ℝ} (hx : ∀ v ∈ LinearMap.ker S.mulVecLin, v ⬝ᵥ x = 0) :
    x ∈ LinearMap.range S.mulVecLin := by
  have hinf : LinearMap.range S.mulVecLin ⊓ LinearMap.ker S.mulVecLin = ⊥ := by
    rw [eq_bot_iff]; rintro z ⟨⟨y, rfl⟩, hker⟩
    have hker' : S *ᵥ (S *ᵥ y) = 0 := hker
    have hzz : (S *ᵥ y) ⬝ᵥ (S *ᵥ y) = 0 := by
      calc (S *ᵥ y) ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ (S *ᵥ y)) := (dotProduct_mulVec_of_isSymm hS y _).symm
        _ = 0 := by rw [hker', dotProduct_zero]
    exact dotProduct_self_eq_zero'.mp hzz
  have hsup : LinearMap.range S.mulVecLin ⊔ LinearMap.ker S.mulVecLin = ⊤ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range S.mulVecLin) (LinearMap.ker S.mulVecLin)
    have h2 := S.mulVecLin.finrank_range_add_finrank_ker
    rw [hinf, finrank_bot, add_zero] at h1
    exact Submodule.eq_top_of_finrank_eq (h1.trans h2)
  have hx_top : x ∈ LinearMap.range S.mulVecLin ⊔ LinearMap.ker S.mulVecLin :=
    hsup.symm ▸ Submodule.mem_top
  obtain ⟨u, ⟨y, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.mp hx_top
  have hvu : v ⬝ᵥ S.mulVecLin y = 0 := by
    change v ⬝ᵥ (S *ᵥ y) = 0
    rw [dotProduct_mulVec_of_isSymm hS v y, show S *ᵥ v = 0 from hv, zero_dotProduct]
  have hvv : v ⬝ᵥ v = 0 := by
    have h0 := hx v hv
    rw [dotProduct_add, hvu, zero_add] at h0
    exact h0
  rw [dotProduct_self_eq_zero'.mp hvv, add_zero]
  exact ⟨y, rfl⟩

/-- Whenever `x ↦ x xᵀ` is entrywise `μ`-integrable, `μ`-almost every input `x` lies in the
column space of `populationInputCov μ`. -/
theorem ae_mem_range_populationInputCov {d : ℕ} {μ : Measure (Fin d → ℝ)}
    (hSxx : ∀ i j : Fin d, Integrable (fun x : Fin d → ℝ ↦ Matrix.vecMulVec x x i j) μ) :
    ∀ᵐ x ∂μ, x ∈ LinearMap.range (populationInputCov μ).mulVecLin := by
  let S := populationInputCov μ
  let A : (Fin d → ℝ) → Fin d → Fin d → ℝ := fun x i j ↦ Matrix.vecMulVec x x i j
  have hInt : Integrable A μ := Integrable.of_eval fun i ↦ Integrable.of_eval (hSxx i)
  have hS_eq : S = Matrix.of (∫ x, A x ∂μ) := matrix_integral_eq_of_pi μ _
  have hae_vec : ∀ v ∈ LinearMap.ker S.mulVecLin, ∀ᵐ x ∂μ, v ⬝ᵥ x = 0 := fun v hv ↦ by
    let qMap : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ ∑ i : Fin d, ∑ j : Fin d, v i * v j * M i j,
          map_add' := fun M₁ M₂ ↦ by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib],
          map_smul' := fun c M ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring }
    have hq_eq : ∀ x : Fin d → ℝ, qMap (A x) = (v ⬝ᵥ x) ^ 2 := fun x ↦ by
      simp only [qMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        A, Matrix.vecMulVec_apply, dotProduct, sq, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    have hq_int : Integrable (fun x : Fin d → ℝ ↦ (v ⬝ᵥ x) ^ 2) μ := by
      simpa only [Function.comp_def, hq_eq] using qMap.integrable_comp hInt
    have hq_S : qMap (∫ x, A x ∂μ) = v ⬝ᵥ (S *ᵥ v) := by
      simp only [qMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        hS_eq, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    have hint0 : ∫ x, (v ⬝ᵥ x) ^ 2 ∂μ = 0 := by
      calc ∫ x, (v ⬝ᵥ x) ^ 2 ∂μ = ∫ x, qMap (A x) ∂μ := by simp only [hq_eq]
        _ = qMap (∫ x, A x ∂μ) := qMap.integral_comp_comm hInt
        _ = v ⬝ᵥ (S *ᵥ v) := hq_S
        _ = 0 := by rw [show S *ᵥ v = 0 from hv, dotProduct_zero]
    have hae_sq : (fun x : Fin d → ℝ ↦ (v ⬝ᵥ x) ^ 2) =ᵐ[μ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ sq_nonneg (v ⬝ᵥ x)) hq_int).mp hint0
    exact hae_sq.mono fun x hx ↦ sq_eq_zero_iff.mp hx
  let b := Module.finBasis ℝ ↥(LinearMap.ker S.mulVecLin)
  have hae_basis : ∀ᵐ x ∂μ, ∀ k : Fin (Module.finrank ℝ ↥(LinearMap.ker S.mulVecLin)),
      (b k : Fin d → ℝ) ⬝ᵥ x = 0 :=
    Filter.eventually_all.mpr fun k ↦ hae_vec (b k).1 (b k).2
  refine hae_basis.mono fun x hx ↦
    mem_range_mulVecLin_of_isSymm_of_ker_orth (isSymm_populationInputCov μ) fun v hv ↦ ?_
  have hrepr : ∑ k, b.repr ⟨v, hv⟩ k • (b k : Fin d → ℝ) = v := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
  rw [← hrepr, sum_dotProduct]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [smul_dotProduct, hx k, smul_zero]

/-- Population outer-product Hessian
$H_o = \int \nabla_\theta F_\theta(x)^\top \nabla_\theta F_\theta(x) \, d\mu(x)$. -/
noncomputable def populationNonlinearOuterHessian {d m K : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (μ : Measure (Fin d → ℝ)) :
    Matrix (ParamIdx 2 ![d, m, K]) (ParamIdx 2 ![d, m, K]) ℝ :=
  ∫ x, ((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *
    (toNonlinearDNN V W σ σ').nonlinearFullJacobian x ∂μ

/-- Definitional expansion of `populationNonlinearOuterHessian`. -/
theorem populationNonlinearOuterHessian_def {d m K : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (μ : Measure (Fin d → ℝ)) :
    populationNonlinearOuterHessian V W σ σ' μ =
      ∫ x, ((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *
        (toNonlinearDNN V W σ σ').nonlinearFullJacobian x ∂μ := rfl

/-- **Remark R2 (`\label{remark:data}`, population outer-product Hessian form)**: if `μ`-a.e. input
`x` lies in the column space of a full-column-rank matrix `C : Matrix (Fin d) (Fin r) ℝ`
(`C.rank = r`), `populationNonlinearOuterHessian V W σ σ' μ` has the same rank as the reduced
$r$-dimensional integral on `(V * C, W)` along `leftInverseOfFullColRank C *ᵥ x`. -/
theorem rank_populationNonlinearOuterHessian_eq_of_ae_mem_range {d r m K : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    {μ : Measure (Fin d → ℝ)} {C : Matrix (Fin d) (Fin r) ℝ} (hC : C.rank = r)
    (hae : ∀ᵐ x ∂μ, x ∈ LinearMap.range C.mulVecLin)
    (hInt : ∀ p q, Integrable (fun x : Fin d → ℝ ↦
      (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *
        (toNonlinearDNN V W σ σ').nonlinearFullJacobian x) p q) μ) :
    (populationNonlinearOuterHessian V W σ σ' μ).rank =
      (∫ x,
        ((toNonlinearDNN (V * C) W σ σ').nonlinearFullJacobian
          (leftInverseOfFullColRank C *ᵥ x))ᵀ *
        (toNonlinearDNN (V * C) W σ σ').nonlinearFullJacobian
          (leftInverseOfFullColRank C *ᵥ x) ∂μ).rank := by
  let L : Matrix (Fin r) (Fin d) ℝ := leftInverseOfFullColRank C
  let M : Matrix (ParamIdx 2 ![r, m, K]) (ParamIdx 2 ![d, m, K]) ℝ :=
    nonlinPreprocessParamMatrix m K C
  let R : Matrix (ParamIdx 2 ![d, m, K]) (ParamIdx 2 ![r, m, K]) ℝ :=
    nonlinPreprocessParamMatrix m K L
  have hLC : L * C = 1 :=
    leftInverseOfFullColRank_mul (by simpa using hC : C.rank = Fintype.card (Fin r))
  have hMR : M * R = 1 := nonlinPreprocessParamMatrix_mul_leftInverse m K hC
  have hRMt : Rᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMR, Matrix.transpose_one]
  let fd := fun x : Fin d → ℝ ↦
    ((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *
      (toNonlinearDNN V W σ σ').nonlinearFullJacobian x
  let fr := fun x : Fin d → ℝ ↦
    ((toNonlinearDNN (V * C) W σ σ').nonlinearFullJacobian (L *ᵥ x))ᵀ *
      (toNonlinearDNN (V * C) W σ σ').nonlinearFullJacobian (L *ᵥ x)
  let Pd := ParamIdx 2 ![d, m, K]
  let Pr := ParamIdx 2 ![r, m, K]
  have hae_x : ∀ᵐ x ∂μ, C *ᵥ (L *ᵥ x) = x := hae.mono fun x ⟨xr, hxr⟩ ↦ by
    rw [← hxr]; change C *ᵥ (L *ᵥ (C *ᵥ xr)) = C *ᵥ xr
    rw [Matrix.mulVec_mulVec xr L C, hLC, Matrix.one_mulVec]
  have hae_m : fd =ᵐ[μ] fun x ↦ Mᵀ * fr x * M := hae_x.mono fun x hx ↦ by
    let Jd : Matrix (Fin (![d, m, K] (Fin.last 2))) (ParamIdx 2 ![d, m, K]) ℝ :=
      (toNonlinearDNN V W σ σ').nonlinearFullJacobian x
    let Jr : Matrix (Fin (![r, m, K] (Fin.last 2))) (ParamIdx 2 ![r, m, K]) ℝ :=
      (toNonlinearDNN (V * C) W σ σ').nonlinearFullJacobian (L *ᵥ x)
    have hJ : Jd = Jr * M := by
      dsimp only [Jd, Jr, M]
      conv_lhs => rw [← hx]
      exact nonlinearFullJacobian_toNonlinearDNN_mulVec V W σ σ' C (L *ᵥ x)
    have hJt : Jdᵀ = Mᵀ * Jrᵀ := by
      rw [hJ]; exact Matrix.transpose_mul Jr M
    change Jdᵀ * Jd = Mᵀ * (Jrᵀ * Jr) * M
    rw [hJt, hJ]; calc
      (Mᵀ * Jrᵀ) * (Jr * M) = Mᵀ * (Jrᵀ * (Jr * M)) := Matrix.mul_assoc _ _ _
      _ = Mᵀ * ((Jrᵀ * Jr) * M) := by rw [← Matrix.mul_assoc Jrᵀ Jr M]
      _ = Mᵀ * (Jrᵀ * Jr) * M := (Matrix.mul_assoc _ _ _).symm
  have hae_r : fr =ᵐ[μ] fun x ↦ Rᵀ * fd x * R := hae_m.mono fun x hx ↦ by
    dsimp only; rw [hx]
    calc fr x = (Rᵀ * Mᵀ) * fr x * (M * R) := by rw [hRMt, hMR, Matrix.one_mul, Matrix.mul_one]
      _ = Rᵀ * (Mᵀ * fr x * M) * R := by simp only [Matrix.mul_assoc]
  let fdFun : (Fin d → ℝ) → Pd → Pd → ℝ := fun x p q ↦ fd x p q
  let frFun : (Fin d → ℝ) → Pr → Pr → ℝ := fun x p q ↦ fr x p q
  have hInt_d : Integrable fdFun μ := Integrable.of_eval fun p ↦ Integrable.of_eval (hInt p)
  let conjR : (Pd → Pd → ℝ) →L[ℝ] (Pr → Pr → ℝ) :=
    ({ toFun := fun A p q ↦ (Rᵀ * Matrix.of A * R) p q,
       map_add' := fun A₁ A₂ ↦ by
         ext p q; change (Rᵀ * (Matrix.of A₁ + Matrix.of A₂) * R) p q = _
         rw [Matrix.mul_add, Matrix.add_mul]; rfl,
       map_smul' := fun c A ↦ by
         ext p q; change (Rᵀ * (c • Matrix.of A) * R) p q = _
         rw [Matrix.mul_smul, Matrix.smul_mul]; rfl } :
      (Pd → Pd → ℝ) →ₗ[ℝ] (Pr → Pr → ℝ)).toContinuousLinearMap
  let conjM : (Pr → Pr → ℝ) →L[ℝ] (Pd → Pd → ℝ) :=
    ({ toFun := fun B p q ↦ (Mᵀ * Matrix.of B * M) p q,
       map_add' := fun B₁ B₂ ↦ by
         ext p q; change (Mᵀ * (Matrix.of B₁ + Matrix.of B₂) * M) p q = _
         rw [Matrix.mul_add, Matrix.add_mul]; rfl,
       map_smul' := fun c B ↦ by
         ext p q; change (Mᵀ * (c • Matrix.of B) * M) p q = _
         rw [Matrix.mul_smul, Matrix.smul_mul]; rfl } :
      (Pr → Pr → ℝ) →ₗ[ℝ] (Pd → Pd → ℝ)).toContinuousLinearMap
  have hae_rFun : frFun =ᵐ[μ] fun x ↦ conjR (fdFun x) := hae_r.mono fun x hx ↦ by
    ext p q; exact congr_fun (congr_fun hx p) q
  have hae_mFun : fdFun =ᵐ[μ] fun x ↦ conjM (frFun x) := hae_m.mono fun x hx ↦ by
    ext p q; exact congr_fun (congr_fun hx p) q
  have hInt_r : Integrable frFun μ :=
    (ContinuousLinearMap.integrable_comp conjR hInt_d).congr hae_rFun.symm
  have hcongr : populationNonlinearOuterHessian V W σ σ' μ =
      Mᵀ * (∫ x, fr x ∂μ) * M := by
    rw [populationNonlinearOuterHessian_def, matrix_integral_eq_of_pi,
      matrix_integral_eq_of_pi (A := fr)]
    have heq : ∫ x, fdFun x ∂μ = conjM (∫ x, frFun x ∂μ) := by
      calc ∫ x, fdFun x ∂μ = ∫ x, conjM (frFun x) ∂μ := MeasureTheory.integral_congr_ae hae_mFun
        _ = conjM (∫ x, frFun x ∂μ) := conjM.integral_comp_comm hInt_r
    rw [heq]; ext p q; rfl
  rw [hcongr, rank_conj_nonlinPreprocessParamMatrix_eq _ hC]
  rfl

private lemma integral_mem_submodule {α p : Type*} [MeasurableSpace α] [Fintype p]
    {μ : Measure α} (S : Submodule ℝ (p → ℝ)) {g : α → p → ℝ}
    (hg_mem : ∀ᵐ x ∂μ, g x ∈ S) : (∫ x, g x ∂μ) ∈ S := by
  by_cases hg : Integrable g μ
  · obtain ⟨T, hST⟩ := S.exists_isCompl
    have hcompl : IsCompl (LinearMap.range S.subtype) T := S.range_subtype.symm ▸ hST
    let proj : (p → ℝ) →ₗ[ℝ] S :=
      LinearMap.linearProjOfIsCompl T S.subtype S.injective_subtype hcompl
    let L : (p → ℝ) →L[ℝ] (p → ℝ) := (S.subtype.comp proj).toContinuousLinearMap
    have hae : (fun x ↦ L (g x)) =ᵐ[μ] g := hg_mem.mono fun x hx ↦
      congrArg Subtype.val
        (LinearMap.linearProjOfIsCompl_apply_left T S.subtype S.injective_subtype hcompl ⟨g x, hx⟩)
    have heq : ∫ x, g x ∂μ = L (∫ x, g x ∂μ) :=
      calc ∫ x, g x ∂μ = ∫ x, L (g x) ∂μ := (MeasureTheory.integral_congr_ae hae).symm
        _ = L (∫ x, g x ∂μ) := L.integral_comp_comm hg
    rw [heq]; exact (proj (∫ x, g x ∂μ)).2
  · rw [MeasureTheory.integral_undef hg]; exact S.zero_mem

private lemma finrank_biSup_le {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (s : Finset ι) (U : ι → Submodule ℝ V) :
    Module.finrank ℝ ↥(⨆ i ∈ s, U i) ≤ ∑ i ∈ s, Module.finrank ℝ ↥(U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (U a) (⨆ i ∈ s, U i)
    exact (by omega : Module.finrank ℝ ↥(U a ⊔ ⨆ i ∈ s, U i) ≤
      Module.finrank ℝ ↥(U a) + Module.finrank ℝ ↥(⨆ i ∈ s, U i)).trans (Nat.add_le_add_left ih _)

private def paramUnitFactor {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ)
    (W : Matrix (Fin K) (Fin m) ℝ) (i : Fin m) :
    Matrix (ParamIdx 2 ![r, m, K]) (Fin r × Fin K) ℝ :=
  Matrix.of fun p jc ↦ match (hiddenUnitParamEquiv r m K).symm p with
    | Sum.inl (i', j) =>
      if i' = i then unitKroneckerFactor V W i (Sum.inl (j, 0)) jc else 0
    | Sum.inr (i', c) =>
      if i' = i then unitKroneckerFactor V W i (Sum.inr (0, c)) jc else 0

private lemma rank_paramUnitFactor_le {r m K : ℕ} (hr : 1 ≤ r) (hK : 1 ≤ K)
    (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (i : Fin m) :
    (paramUnitFactor V W i).rank ≤ r + K - 1 := by
  have hker : LinearMap.ker (paramUnitFactor V W i).mulVecLin =
      LinearMap.ker (unitKroneckerFactor V W i).mulVecLin := by
    ext z; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
    refine ⟨fun hz q ↦ ?_, fun hz p ↦ ?_⟩
    · rcases q with ⟨j, u⟩ | ⟨u, c⟩ <;> rw [Subsingleton.elim u 0]
      · simpa [paramUnitFactor, Matrix.mulVec, dotProduct] using
          hz (hiddenUnitParamEquiv r m K (Sum.inl (i, j)))
      · simpa [paramUnitFactor, Matrix.mulVec, dotProduct] using
          hz (hiddenUnitParamEquiv r m K (Sum.inr (i, c)))
    · obtain ⟨q, rfl⟩ := (hiddenUnitParamEquiv r m K).surjective p
      rcases q with ⟨i', j⟩ | ⟨i', c⟩ <;> by_cases hi : i' = i
      · subst hi; simpa [paramUnitFactor, Matrix.mulVec, dotProduct] using hz (Sum.inl (j, 0))
      · simp [paramUnitFactor, Matrix.mulVec, dotProduct, hi]
      · subst hi; simpa [paramUnitFactor, Matrix.mulVec, dotProduct] using hz (Sum.inr (0, c))
      · simp [paramUnitFactor, Matrix.mulVec, dotProduct, hi]
  rw [rank_eq_of_ker_mulVecLin_eq hker]
  exact rank_unitKroneckerFactor_le hr hK V W i

private lemma transpose_nonlinearFullJacobian_mulVec_eq {r m K : ℕ}
    (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) {σ σ' : ℝ → ℝ}
    (hσ : IsHomogeneousActivation σ σ') (x : Fin r → ℝ) (u : Fin K → ℝ) :
    ((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *ᵥ u =
      ∑ i : Fin m, paramUnitFactor V W i *ᵥ
        (σ' (V i ⬝ᵥ x) • fun jc : Fin r × Fin K ↦ x jc.1 * u jc.2) := by
  ext p
  obtain ⟨q, rfl⟩ := (hiddenUnitParamEquiv r m K).surjective p
  rcases q with ⟨i, j⟩ | ⟨i, c'⟩
  · rw [Finset.sum_apply, Finset.sum_eq_single i]
    · have lhs_eq : (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *ᵥ u)
          (hiddenUnitParamEquiv r m K (Sum.inl (i, j))) =
          ∑ c : Fin K, W c i * σ' (V i ⬝ᵥ x) * x j * u c := by
        change ∑ c : Fin K,
            (toNonlinearDNN V W σ σ').nonlinearFullJacobian x c ⟨0, (i, j)⟩ * u c = _
        exact Finset.sum_congr rfl fun c _ ↦
          congrArg (· * u c) (toNonlinearDNN_layer0_apply V W σ σ' x c (i, j))
      have rhs_eq : ∀ d : ℝ,
          (paramUnitFactor V W i *ᵥ (d • fun jc : Fin r × Fin K ↦ x jc.1 * u jc.2))
            (hiddenUnitParamEquiv r m K (Sum.inl (i, j))) =
          ∑ c : Fin K, W c i * d * x j * u c := fun d ↦ by
        simp only [paramUnitFactor, Equiv.symm_apply_apply, ↓reduceIte, Matrix.mulVec, dotProduct,
          Matrix.of_apply, unitKroneckerFactor_def, Matrix.fromRows_apply_inl,
          Matrix.kroneckerMap_apply, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul,
          Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j]
        · simp only [Matrix.one_apply_eq, one_mul]
          exact Finset.sum_congr rfl fun c _ ↦ by ring
        · intro j' _ hj'; simp [Matrix.one_apply_ne hj'.symm]
        · simp
      exact lhs_eq.trans (rhs_eq (σ' (V i ⬝ᵥ x))).symm
    · intro i' _ hi'; simp [paramUnitFactor, Matrix.mulVec, dotProduct, hi'.symm]
    · simp
  · rw [Finset.sum_apply, Finset.sum_eq_single i]
    · have lhs_eq : (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *ᵥ u)
          (hiddenUnitParamEquiv r m K (Sum.inr (i, c'))) =
          σ (V i ⬝ᵥ x) * u c' := by
        have hsum : (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *ᵥ u)
            (hiddenUnitParamEquiv r m K (Sum.inr (i, c'))) =
            ∑ c : Fin K, (1 : Matrix (Fin K) (Fin K) ℝ) c c' * σ (V i ⬝ᵥ x) * u c := by
          change ∑ c : Fin K,
              (toNonlinearDNN V W σ σ').nonlinearFullJacobian x c ⟨1, (c', i)⟩ * u c = _
          exact Finset.sum_congr rfl fun c _ ↦
            congrArg (· * u c) (toNonlinearDNN_layer1_apply V W σ σ' x c (c', i))
        rw [hsum, Finset.sum_eq_single c']
        · simp
        · intro c _ hc; simp [Matrix.one_apply_ne hc]
        · simp
      refine lhs_eq.trans ?_
      rw [hσ (V i ⬝ᵥ x)]
      simp only [paramUnitFactor, Equiv.symm_apply_apply, ↓reduceIte, Matrix.mulVec, dotProduct,
        Matrix.of_apply, unitKroneckerFactor_def, Matrix.fromRows_apply_inr,
        Matrix.kroneckerMap_apply, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single c']
      · simp only [Matrix.one_apply_eq, mul_one, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · intro c _ hc; simp [Matrix.one_apply_ne hc.symm]
      · simp
    · intro i' _ hi'; simp [paramUnitFactor, Matrix.mulVec, dotProduct, hi'.symm]
    · simp

private lemma rank_integral_outerJacobian_le {α : Type*} [MeasurableSpace α] {r m K : ℕ}
    (hr : 1 ≤ r) (hK : 1 ≤ K) (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ)
    {σ σ' : ℝ → ℝ} (hσ : IsHomogeneousActivation σ σ') (μ : Measure α) (f : α → Fin r → ℝ)
    (activeSet : Finset (Fin m))
    (hae_zero : ∀ᵐ ω ∂μ, ∀ i : Fin m, i ∉ activeSet → σ' (V i ⬝ᵥ f ω) = 0) :
    (∫ ω, ((toNonlinearDNN V W σ σ').nonlinearFullJacobian (f ω))ᵀ *
      (toNonlinearDNN V W σ σ').nonlinearFullJacobian (f ω) ∂μ).rank ≤
      activeSet.card * r + activeSet.card * K - activeSet.card := by
  let P := ParamIdx 2 ![r, m, K]
  let J := fun ω : α ↦ (toNonlinearDNN V W σ σ').nonlinearFullJacobian (f ω)
  let HFun := ∫ ω, (fun p q : P ↦ ((J ω)ᵀ * J ω) p q) ∂μ
  have hH_eq : (∫ ω, (J ω)ᵀ * J ω ∂μ) = Matrix.of HFun := matrix_integral_eq_of_pi μ _
  rw [hH_eq]
  by_cases h0 : HFun = 0
  · rw [h0, Matrix.of_zero, Matrix.rank_zero]; exact Nat.zero_le _
  · have hInt : Integrable (fun ω p q ↦ ((J ω)ᵀ * J ω) p q) μ :=
      Integrable.of_integral_ne_zero h0
    let S : Submodule ℝ (P → ℝ) :=
      ⨆ i ∈ activeSet, LinearMap.range (paramUnitFactor V W i).mulVecLin
    have hcol_int : ∀ q₀ : P, (fun p₀ : P ↦ HFun p₀ q₀) ∈ S := fun q₀ ↦ by
      let colMap : (P → P → ℝ) →L[ℝ] (P → ℝ) :=
        ({ toFun := fun M p₀ ↦ M p₀ q₀, map_add' := fun _ _ ↦ rfl,
           map_smul' := fun _ _ ↦ rfl } : (P → P → ℝ) →ₗ[ℝ] (P → ℝ)).toContinuousLinearMap
      have hcomm : (fun p₀ : P ↦ HFun p₀ q₀) = ∫ ω, colMap (fun p₀ q₁ ↦ ((J ω)ᵀ * J ω) p₀ q₁) ∂μ :=
        (colMap.integral_comp_comm hInt).symm
      refine hcomm.symm ▸ integral_mem_submodule S (hae_zero.mono fun ω hω ↦ ?_)
      have hmem (u : Fin K → ℝ) :
          (∑ i : Fin m, paramUnitFactor V W i *ᵥ
            (σ' (V i ⬝ᵥ f ω) • fun jc : Fin r × Fin K ↦ f ω jc.1 * u jc.2)) ∈ S := by
        rw [← Finset.sum_subset (Finset.subset_univ activeSet) fun i _ hi ↦ by
          simp [hω i hi, Matrix.mulVec_zero]]
        exact S.sum_mem fun i hi ↦
          le_iSup₂ (f := fun i _ ↦ LinearMap.range (paramUnitFactor V W i).mulVecLin) i hi
            (LinearMap.mem_range_self _ _)
      have hcol : colMap (fun p₀ q₁ ↦ ((J ω)ᵀ * J ω) p₀ q₁) =
          ∑ i : Fin m, paramUnitFactor V W i *ᵥ
            (σ' (V i ⬝ᵥ f ω) • fun jc : Fin r × Fin K ↦ f ω jc.1 * J ω jc.2 q₀) := by
        refine Eq.trans ?_
          (transpose_nonlinearFullJacobian_mulVec_eq V W hσ (f ω) fun c ↦ J ω c q₀)
        ext p₀
        let x' : Fin (![r, m, K] 0) → ℝ := f ω
        change (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x')ᵀ *
            (toNonlinearDNN V W σ σ').nonlinearFullJacobian x') p₀ q₀ =
          (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x')ᵀ *ᵥ
            fun c ↦ (toNonlinearDNN V W σ σ').nonlinearFullJacobian x' c q₀) p₀
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      exact hcol ▸ hmem fun c ↦ J ω c q₀
    have hrange : LinearMap.range (Matrix.of HFun).mulVecLin ≤ S := by
      rintro _ ⟨w, rfl⟩
      have hlin : Matrix.of HFun *ᵥ w = ∑ q₀ : P, w q₀ • fun p₀ : P ↦ HFun p₀ q₀ := by
        ext p₀
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun q₀ _ ↦ mul_comm _ _
      rw [Matrix.mulVecLin_apply, hlin]
      exact S.sum_mem fun q₀ _ ↦ S.smul_mem (w q₀) (hcol_int q₀)
    calc (Matrix.of HFun).rank
        ≤ Module.finrank ℝ ↥S := Submodule.finrank_mono hrange
      _ ≤ ∑ i ∈ activeSet,
            Module.finrank ℝ ↥(LinearMap.range (paramUnitFactor V W i).mulVecLin) :=
          finrank_biSup_le _ _
      _ ≤ ∑ _ ∈ activeSet, (r + K - 1) :=
          Finset.sum_le_sum fun i _ ↦ rank_paramUnitFactor_le hr hK V W i
      _ = activeSet.card * r + activeSet.card * K - activeSet.card := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_sub, Nat.mul_add, mul_one]

/-- **Population outer-product Hessian rank bound (Theorem 9, population form)** for ambient input
dimension `d` and input covariance rank `r = (populationInputCov μ).rank ≤ d` via Remark R2. -/
theorem rank_populationNonlinearOuterHessian_le {d m K : ℕ} (hK : 1 ≤ K)
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) {σ σ' : ℝ → ℝ}
    (hσ : IsHomogeneousActivation σ σ') (μ : Measure (Fin d → ℝ))
    (hSxx : ∀ i j : Fin d, Integrable (fun x : Fin d → ℝ ↦ Matrix.vecMulVec x x i j) μ)
    (hInt : ∀ p q, Integrable (fun x : Fin d → ℝ ↦
      (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *
        (toNonlinearDNN V W σ σ').nonlinearFullJacobian x) p q) μ) :
    (populationNonlinearOuterHessian V W σ σ' μ).rank ≤
      (activeNeurons V σ' μ).card * (populationInputCov μ).rank +
        (activeNeurons V σ' μ).card * K - (activeNeurons V σ' μ).card := by
  let U := LinearMap.range (populationInputCov μ).mulVecLin
  have hae_U : ∀ᵐ x ∂μ, x ∈ U := ae_mem_range_populationInputCov hSxx
  rcases Nat.eq_zero_or_pos (populationInputCov μ).rank with hr0 | hr
  · have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have hzero : (toNonlinearDNN V W σ σ').nonlinearFullJacobian (0 : Fin d → ℝ) = 0 :=
      nonlinearFullJacobian_zero_of_isHomogeneous V W hσ
    have hae0 : (fun x : Fin d → ℝ ↦ fun p q ↦
        (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *
          (toNonlinearDNN V W σ σ').nonlinearFullJacobian x) p q) =ᵐ[μ] fun _ ↦ 0 :=
      hae_U.mono fun x hx ↦ by
        have hx0 : x = 0 := by simpa [hbot] using hx
        subst hx0
        have hzeroMat :
            ((toNonlinearDNN V W σ σ').nonlinearFullJacobian (0 : Fin d → ℝ))ᵀ *
              (toNonlinearDNN V W σ σ').nonlinearFullJacobian (0 : Fin d → ℝ) = 0 := by
          rw [hzero, Matrix.transpose_zero, Matrix.zero_mul]
        ext p q
        exact congr_fun (congr_fun hzeroMat p) q
    have hH0 : populationNonlinearOuterHessian V W σ σ' μ = 0 := by
      rw [populationNonlinearOuterHessian_def, matrix_integral_eq_of_pi,
        MeasureTheory.integral_congr_ae hae0, MeasureTheory.integral_zero, Matrix.of_zero]
    rw [hH0, Matrix.rank_zero]; exact Nat.zero_le _
  · let b : Module.Basis (Fin (populationInputCov μ).rank) ℝ U := Module.finBasis ℝ U
    let C : Matrix (Fin d) (Fin (populationInputCov μ).rank) ℝ :=
      Matrix.of fun j k ↦ (b k : Fin d → ℝ) j
    have hinj : Function.Injective C.mulVec := by
      intro w₁ w₂ hw
      have h0 : C *ᵥ (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, hw, sub_self]
      have hsum : ∑ k, (w₁ - w₂) k • b k = 0 := by
        apply Subtype.ext; ext j
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, C, Matrix.mulVec, dotProduct,
          Matrix.of_apply, mul_comm] using congr_fun h0 j
      exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum))
    have hC_rk : C.rank = (populationInputCov μ).rank := by
      simpa using (C.rank_eq_card_iff_mulVec_injective).mpr hinj
    have hae_C : ∀ᵐ x ∂μ, x ∈ LinearMap.range C.mulVecLin := hae_U.mono fun x hx ↦ by
      refine ⟨b.repr ⟨x, hx⟩, ?_⟩
      ext j
      have hrepr : ∑ k, b.repr ⟨x, hx⟩ k • (b k : Fin d → ℝ) = x := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      simpa only [C, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congr_fun hrepr j
    let L := leftInverseOfFullColRank C
    have hLC : L * C = 1 :=
      leftInverseOfFullColRank_mul
        (by simpa using hC_rk : C.rank = Fintype.card (Fin (populationInputCov μ).rank))
    have hae_x : ∀ᵐ x ∂μ, C *ᵥ (L *ᵥ x) = x := hae_C.mono fun x ⟨xr, hxr⟩ ↦ by
      rw [← hxr]; change C *ᵥ (L *ᵥ (C *ᵥ xr)) = C *ᵥ xr
      rw [Matrix.mulVec_mulVec xr L C, hLC, Matrix.one_mulVec]
    have hae_act : ∀ᵐ x ∂μ, ∀ i : Fin m, i ∉ activeNeurons V σ' μ → σ' (V i ⬝ᵥ x) = 0 := by
      refine Filter.eventually_all.mpr fun i ↦ ?_
      by_cases hi : i ∈ activeNeurons V σ' μ
      · exact Filter.Eventually.of_forall fun _ hni ↦ absurd hi hni
      · have hm0 : μ {x | σ' (V i ⬝ᵥ x) ≠ 0} = 0 := not_not.mp (mt mem_activeNeurons.mpr hi)
        exact (MeasureTheory.ae_iff.mpr (by simpa using hm0)).mono fun _ hx _ ↦ hx
    have hae_zero : ∀ᵐ x ∂μ, ∀ i : Fin m, i ∉ activeNeurons V σ' μ →
        σ' ((V * C) i ⬝ᵥ (L *ᵥ x)) = 0 :=
      (hae_x.and hae_act).mono fun x ⟨hx, hact⟩ i hi ↦ by
        rw [mul_row_dotProduct_mulVec, hx]; exact hact i hi
    rw [rank_populationNonlinearOuterHessian_eq_of_ae_mem_range V W σ σ' hC_rk hae_C hInt]
    exact rank_integral_outerJacobian_le hr hK (V * C) W hσ μ (fun x ↦ L *ᵥ x)
      (activeNeurons V σ' μ) hae_zero

/-! ### 3. Verified 2nd-order Fréchet derivative of squared loss, Corollary 10, and Fact 11 -/

/-- Full-parameter sample squared-loss gradient
$\nabla_\theta \ell_{x,y}(\theta) = \nabla_\theta F_\theta(x)^\top \delta_{x,y}$. -/
def sampleNonlinearLossGrad {d m K : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (x : Fin d → ℝ) (y : Fin K → ℝ) : ParamIdx 2 ![d, m, K] → ℝ :=
  ((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *ᵥ
    (toNonlinearDNN V W σ σ').sampleResidual x y

/-- **First-order Fréchet derivative of `sampleLoss`** with respect to `(V, W)`. -/
theorem hasFDerivAt_toNonlinearDNN_sampleLoss {d m K : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (x : Fin d → ℝ) (y : Fin K → ℝ)
    (hact : ∀ i : Fin m, HasDerivAt σ (σ' (V i ⬝ᵥ x)) (V i ⬝ᵥ x)) :
    HasFDerivAt
      (fun θ : ParamIdx 2 ![d, m, K] → ℝ ↦
        (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').sampleLoss x y)
      (({ toFun := fun dθ ↦ sampleNonlinearLossGrad V W σ σ' x y ⬝ᵥ dθ,
          map_add' := fun u v ↦ dotProduct_add _ u v,
          map_smul' := fun c u ↦ by
            simp [dotProduct_smul, smul_eq_mul] } :
        (ParamIdx 2 ![d, m, K] → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap)
      (weightsToParam V W) := by
  let θ₀ := weightsToParam V W
  have heval : HasFDerivAt
      (fun θ : ParamIdx 2 ![d, m, K] → ℝ ↦
        (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').eval x)
      (LinearMap.toContinuousLinearMap
        ((toNonlinearDNN V W σ σ').nonlinearFullJacobian x).mulVecLin) θ₀ :=
    hasFDerivAt_toNonlinearDNN_eval V W σ σ' x hact
  let J : Matrix (Fin K) (ParamIdx 2 ![d, m, K]) ℝ :=
    (toNonlinearDNN V W σ σ').nonlinearFullJacobian x
  let δ : Fin K → ℝ := (toNonlinearDNN V W σ σ').sampleResidual x y
  let Jc (c : Fin K) : (ParamIdx 2 ![d, m, K] → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) c).comp
      J.mulVecLin.toContinuousLinearMap
  have heval_c : ∀ c : Fin K, HasFDerivAt
      (fun θ : ParamIdx 2 ![d, m, K] → ℝ ↦
        (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').eval x c)
      (Jc c) θ₀ := fun c ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) c).hasFDerivAt.comp
      θ₀ heval).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hsum : HasFDerivAt
      (fun θ : ParamIdx 2 ![d, m, K] → ℝ ↦
        ∑ c ∈ Finset.univ,
          (y c - (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').eval x c) *
          (y c - (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').eval x c))
      (∑ c ∈ Finset.univ, ((2 : ℝ) * δ c) • Jc c) θ₀ := by
    refine HasFDerivAt.fun_sum fun c _ ↦ ?_
    have hc : HasFDerivAt
        (fun θ ↦ y c - (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').eval x c)
        (-Jc c) θ₀ :=
      ((hasFDerivAt_const (y c) θ₀).sub (heval_c c)).congr_fderiv (zero_sub (Jc c))
    have hval : y c - (toNonlinearDNN (paramToWeights θ₀).1 (paramToWeights θ₀).2 σ σ').eval x c =
        -δ c := by
      have hθ₀ : paramToWeights θ₀ = (V, W) := by ext <;> rfl
      rw [hθ₀]; change y c - (toNonlinearDNN V W σ σ').eval x c =
        -((toNonlinearDNN V W σ σ').eval x c - y c); ring
    refine (hc.mul hc).congr_fderiv ?_
    ext dθ
    simp only [hval, add_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  have hloss : HasFDerivAt
      (fun θ : ParamIdx 2 ![d, m, K] → ℝ ↦
        (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').sampleLoss x y)
      ((1 / 2 : ℝ) • ∑ c ∈ Finset.univ, ((2 : ℝ) * δ c) • Jc c) θ₀ :=
    (hsum.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ ↦ by
        change (1 / 2 : ℝ) * ∑ c : Fin K, _ = (1 / 2 : ℝ) * ∑ c : Fin K, _
        congr 1; exact Finset.sum_congr rfl fun c _ ↦ by rw [sq])
  refine hloss.congr_fderiv ?_
  ext dθ
  simp only [smul_apply, sum_apply, smul_eq_mul, Jc, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Finset.mul_sum]
  have hrhs : sampleNonlinearLossGrad V W σ σ' x y ⬝ᵥ dθ =
      ∑ c : Fin K, δ c * (J *ᵥ dθ) c := by
    simp only [sampleNonlinearLossGrad, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  change (∑ c : Fin K, 1 / 2 * (2 * δ c * (J *ᵥ dθ) c)) =
    sampleNonlinearLossGrad V W σ σ' x y ⬝ᵥ dθ
  rw [hrhs]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Sample functional Hessian $\sum_{c=1}^K \delta_{x,y,c} \nabla^2_\theta F^c_\theta(x)$ of the
squared loss for a $1$-hidden-layer nonlinear network, expressed via `deriv σ'`. -/
noncomputable def sampleNonlinearFunctionalHessian {d m K : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (x : Fin d → ℝ) (y : Fin K → ℝ) :
    Matrix (ParamIdx 2 ![d, m, K]) (ParamIdx 2 ![d, m, K]) ℝ :=
  let δ := (toNonlinearDNN V W σ σ').sampleResidual x y
  Matrix.of fun p q ↦ match (hiddenUnitParamEquiv d m K).symm p,
      (hiddenUnitParamEquiv d m K).symm q with
    | Sum.inl (i, j), Sum.inl (i', j') =>
      if i = i' then (∑ c : Fin K, δ c * W c i) * deriv σ' (V i ⬝ᵥ x) * x j * x j' else 0
    | Sum.inl (i, j), Sum.inr (i', c) =>
      if i = i' then δ c * σ' (V i ⬝ᵥ x) * x j else 0
    | Sum.inr (i', c), Sum.inl (i, j) =>
      if i = i' then δ c * σ' (V i ⬝ᵥ x) * x j else 0
    | Sum.inr _, Sum.inr _ => 0

/-- **Second-order Fréchet derivative verification (`H_L = H_o + H_f`)**: whenever `σ` has
derivative `σ'` and `σ'` is differentiable at every pre-activation `V i ⬝ᵥ x` (satisfied away from
$0$ by `relu` and `leakyRelu`), the Fréchet derivative of `sampleNonlinearLossGrad` equals
`((J x)ᵀ * J x + sampleNonlinearFunctionalHessian V W σ σ' x y).mulVecLin`. -/
theorem hasFDerivAt_sampleNonlinearLossGrad {d m K : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (x : Fin d → ℝ) (y : Fin K → ℝ)
    (hact : ∀ i : Fin m, HasDerivAt σ (σ' (V i ⬝ᵥ x)) (V i ⬝ᵥ x))
    (hact' : ∀ i : Fin m, DifferentiableAt ℝ σ' (V i ⬝ᵥ x)) :
    HasFDerivAt
      (fun θ : ParamIdx 2 ![d, m, K] → ℝ ↦
        sampleNonlinearLossGrad (paramToWeights θ).1 (paramToWeights θ).2 σ σ' x y)
      ((((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *
          (toNonlinearDNN V W σ σ').nonlinearFullJacobian x +
        sampleNonlinearFunctionalHessian V W σ σ' x y).mulVecLin.toContinuousLinearMap)
      (weightsToParam V W) := by
  let θ₀ := weightsToParam V W
  have hθ₀ : paramToWeights θ₀ = (V, W) := by ext <;> rfl
  let J : Matrix (Fin K) (ParamIdx 2 ![d, m, K]) ℝ :=
    (toNonlinearDNN V W σ σ').nonlinearFullJacobian x
  let δ : Fin K → ℝ := (toNonlinearDNN V W σ σ').sampleResidual x y
  let pV (i : Fin m) (j : Fin d) : (ParamIdx 2 ![d, m, K] → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (⟨0, (i, j)⟩ : ParamIdx 2 ![d, m, K])
  let pW (c : Fin K) (i : Fin m) : (ParamIdx 2 ![d, m, K] → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (⟨1, (c, i)⟩ : ParamIdx 2 ![d, m, K])
  let linPre (i : Fin m) : (ParamIdx 2 ![d, m, K] → ℝ) →L[ℝ] ℝ := ∑ j : Fin d, x j • pV i j
  have hpre_eq : ∀ (θ : ParamIdx 2 ![d, m, K] → ℝ) (i : Fin m),
      linPre i θ = (paramToWeights θ).1 i ⬝ᵥ x := fun θ i ↦ by
    simp only [linPre, pV, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      paramToWeights_fst_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hpre₀ : ∀ i : Fin m, linPre i θ₀ = V i ⬝ᵥ x := fun i ↦ by rw [hpre_eq, hθ₀]
  have heval : HasFDerivAt
      (fun θ : ParamIdx 2 ![d, m, K] → ℝ ↦
        (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').eval x)
      J.mulVecLin.toContinuousLinearMap θ₀ :=
    hasFDerivAt_toNonlinearDNN_eval V W σ σ' x hact
  let Jc (c : Fin K) : (ParamIdx 2 ![d, m, K] → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) c).comp
      J.mulVecLin.toContinuousLinearMap
  have hres_fd : ∀ c : Fin K, HasFDerivAt
      (fun θ : ParamIdx 2 ![d, m, K] → ℝ ↦
        (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').sampleResidual x y c)
      (Jc c) θ₀ := fun c ↦
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) c).hasFDerivAt.comp
      θ₀ heval).sub (hasFDerivAt_const (y c) θ₀)).congr_fderiv (sub_zero (Jc c))
  have hres₀ : ∀ c : Fin K,
      (toNonlinearDNN (paramToWeights θ₀).1 (paramToWeights θ₀).2 σ σ').sampleResidual x y c =
        δ c := fun c ↦ by rw [hθ₀]
  have hσ_fd : ∀ i : Fin m, HasFDerivAt (fun θ ↦ σ (linPre i θ))
      (σ' (V i ⬝ᵥ x) • linPre i) θ₀ := fun i ↦ by
    have hd : HasDerivAt σ (σ' (V i ⬝ᵥ x)) (linPre i θ₀) := hpre₀ i ▸ hact i
    exact (hd.hasFDerivAt.comp θ₀ (linPre i).hasFDerivAt).congr_fderiv (by ext dθ; simp [mul_comm])
  have hσ'_fd : ∀ i : Fin m, HasFDerivAt (fun θ ↦ σ' (linPre i θ))
      (deriv σ' (V i ⬝ᵥ x) • linPre i) θ₀ := fun i ↦ by
    have hd : HasDerivAt σ' (deriv σ' (V i ⬝ᵥ x)) (linPre i θ₀) :=
      hpre₀ i ▸ (hact' i).hasDerivAt
    exact (hd.hasFDerivAt.comp θ₀ (linPre i).hasFDerivAt).congr_fderiv (by ext dθ; simp [mul_comm])
  let coordCLM : ParamIdx 2 ![d, m, K] → ((ParamIdx 2 ![d, m, K] → ℝ) →L[ℝ] ℝ) := fun p ↦
    match (hiddenUnitParamEquiv d m K).symm p with
    | Sum.inl (i, j) =>
      x j • ((∑ c : Fin K, W c i * δ c) • (deriv σ' (V i ⬝ᵥ x) • linPre i) +
        σ' (V i ⬝ᵥ x) • ∑ c : Fin K, (W c i • Jc c + δ c • pW c i))
    | Sum.inr (i, c) =>
      σ (V i ⬝ᵥ x) • Jc c + δ c • (σ' (V i ⬝ᵥ x) • linPre i)
  have hpi : HasFDerivAt
      (fun θ : ParamIdx 2 ![d, m, K] → ℝ ↦
        sampleNonlinearLossGrad (paramToWeights θ).1 (paramToWeights θ).2 σ σ' x y)
      (ContinuousLinearMap.pi coordCLM) θ₀ := by
    refine hasFDerivAt_pi.mpr fun p ↦ ?_
    obtain ⟨u, rfl⟩ := (hiddenUnitParamEquiv d m K).surjective p
    rcases u with ⟨i, j⟩ | ⟨i, c⟩
    · have hsum_w : HasFDerivAt
          (fun θ : ParamIdx 2 ![d, m, K] → ℝ ↦ ∑ c ∈ Finset.univ, pW c i θ *
            (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').sampleResidual x y c)
          (∑ c ∈ Finset.univ, (W c i • Jc c + δ c • pW c i)) θ₀ :=
        HasFDerivAt.fun_sum fun c _ ↦
          ((pW c i).hasFDerivAt.mul (hres_fd c)).congr_fderiv
            (by ext dθ; rw [show pW c i θ₀ = W c i from rfl, hres₀ c])
      have hprod := ((hσ'_fd i).mul hsum_w).const_mul (x j)
      refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ ?_)).congr_fderiv ?_
      · rw [sampleNonlinearLossGrad, hiddenUnitParamEquiv_inl]
        dsimp only [Pi.mul_apply]
        symm
        rw [Matrix.mulVec, dotProduct, hpre_eq θ i, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        let Jθ :=
          (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').nonlinearFullJacobian x
        have h0 : Jθᵀ ⟨0, (i, j)⟩ c =
            (paramToWeights θ).2 c i * σ' ((paramToWeights θ).1 i ⬝ᵥ x) * x j :=
          toNonlinearDNN_layer0_apply (paramToWeights θ).1 (paramToWeights θ).2 σ σ' x c (i, j)
        change x j * (σ' ((paramToWeights θ).1 i ⬝ᵥ x) * (pW c i θ *
            (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').sampleResidual
              x y c)) =
          Jθᵀ ⟨0, (i, j)⟩ c *
            (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').sampleResidual x y c
        rw [h0]
        simp only [pW, ContinuousLinearMap.proj_apply, paramToWeights_snd_apply]
        ring
      · ext dθ
        simp only [coordCLM, Equiv.symm_apply_apply, hpre₀ i, hres₀,
          show ∀ c, pW c i θ₀ = W c i from fun _ ↦ rfl, smul_apply, add_apply, smul_eq_mul]
        ring
    · have hprod := (hσ_fd i).mul (hres_fd c)
      refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ ?_)).congr_fderiv ?_
      · rw [sampleNonlinearLossGrad, hiddenUnitParamEquiv_inr, Prod.swap_prod_mk]
        dsimp only [Pi.mul_apply]
        symm
        rw [Matrix.mulVec, dotProduct, hpre_eq θ i]
        let Jθ :=
          (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').nonlinearFullJacobian x
        let rθ := (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').sampleResidual
          x y
        change σ ((paramToWeights θ).1 i ⬝ᵥ x) * rθ c =
          ∑ c' : Fin K, Jθᵀ ⟨1, (c, i)⟩ c' * rθ c'
        symm
        rw [Finset.sum_eq_single c]
        · have h1 : Jθᵀ ⟨1, (c, i)⟩ c =
              (1 : Matrix (Fin K) (Fin K) ℝ) c c * σ ((paramToWeights θ).1 i ⬝ᵥ x) :=
            toNonlinearDNN_layer1_apply (paramToWeights θ).1 (paramToWeights θ).2 σ σ' x c (c, i)
          rw [h1]; simp
        · intro c' _ hc'
          have h1 : Jθᵀ ⟨1, (c, i)⟩ c' =
              (1 : Matrix (Fin K) (Fin K) ℝ) c' c * σ ((paramToWeights θ).1 i ⬝ᵥ x) :=
            toNonlinearDNN_layer1_apply (paramToWeights θ).1 (paramToWeights θ).2 σ σ' x c' (c, i)
          rw [h1]; simp [Matrix.one_apply_ne hc']
        · simp
      · ext dθ
        simp only [coordCLM, Equiv.symm_apply_apply, hpre₀ i, hres₀ c,
          add_apply, smul_apply, smul_eq_mul]
  refine hpi.congr_fderiv ?_
  ext dθ p
  obtain ⟨u, rfl⟩ := (hiddenUnitParamEquiv d m K).surjective p
  have hrhs_split :
      (LinearMap.toContinuousLinearMap
        (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *
          (toNonlinearDNN V W σ σ').nonlinearFullJacobian x +
          sampleNonlinearFunctionalHessian V W σ σ' x y).mulVecLin dθ)
        (hiddenUnitParamEquiv d m K u) =
      (∑ c : Fin K, J c (hiddenUnitParamEquiv d m K u) * (J *ᵥ dθ) c) +
      (∑ v : HiddenUnitParamIdx d m K,
        sampleNonlinearFunctionalHessian V W σ σ' x y
          (hiddenUnitParamEquiv d m K u) (hiddenUnitParamEquiv d m K v) *
          dθ (hiddenUnitParamEquiv d m K v)) := by
    change ((Jᵀ * J + sampleNonlinearFunctionalHessian V W σ σ' x y) *ᵥ dθ)
        (hiddenUnitParamEquiv d m K u) = _
    rw [Matrix.add_mulVec, Pi.add_apply]
    congr 1
    · simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    · simp only [Matrix.mulVec, dotProduct]
      exact (Equiv.sum_comp (hiddenUnitParamEquiv d m K) fun q ↦
        sampleNonlinearFunctionalHessian V W σ σ' x y
          (hiddenUnitParamEquiv d m K u) q * dθ q).symm
  rw [hrhs_split]
  rcases u with ⟨i, j⟩ | ⟨i, c⟩
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [coordCLM]
    rw [Equiv.symm_apply_apply]
    change (x j • ((∑ c : Fin K, W c i * δ c) • (deriv σ' (V i ⬝ᵥ x) • linPre i) +
        σ' (V i ⬝ᵥ x) • ∑ c : Fin K, (W c i • Jc c + δ c • pW c i))) dθ = _
    simp only [smul_apply, add_apply, sum_apply, smul_eq_mul, linPre, pV, pW, Jc,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    have hJ0 : ∑ c : Fin K, J c (hiddenUnitParamEquiv d m K (Sum.inl (i, j))) * (J *ᵥ dθ) c =
        x j * (σ' (V i ⬝ᵥ x) * ∑ c : Fin K, W c i * (J *ᵥ dθ) c) := by
      rw [hiddenUnitParamEquiv_inl, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _
      have h0 : J c ⟨0, (i, j)⟩ = W c i * σ' (V i ⬝ᵥ x) * x j :=
        toNonlinearDNN_layer0_apply V W σ σ' x c (i, j)
      change J c ⟨0, (i, j)⟩ * (J *ᵥ dθ) c = _
      rw [h0]; ring
    have hHf0 : (∑ v : HiddenUnitParamIdx d m K,
          sampleNonlinearFunctionalHessian V W σ σ' x y
            (hiddenUnitParamEquiv d m K (Sum.inl (i, j))) (hiddenUnitParamEquiv d m K v) *
            dθ (hiddenUnitParamEquiv d m K v)) =
        x j * ((∑ c : Fin K, W c i * δ c) *
          (deriv σ' (V i ⬝ᵥ x) * ∑ j' : Fin d, x j' * dθ ⟨0, (i, j')⟩) +
          σ' (V i ⬝ᵥ x) * ∑ c : Fin K, δ c * dθ ⟨1, (c, i)⟩) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [sampleNonlinearFunctionalHessian, Matrix.of_apply, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · simp only [↓reduceIte, hiddenUnitParamEquiv_inl, hiddenUnitParamEquiv_inr,
          Prod.swap_prod_mk, Finset.mul_sum]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro j' _
          have hsum_comm : (∑ c : Fin K, δ c * W c i) = ∑ c : Fin K, W c i * δ c :=
            Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
          dsimp only [δ] at hsum_comm ⊢
          rw [hsum_comm]; simp only [mul_assoc, mul_left_comm]; rfl
        · apply Finset.sum_congr rfl; intro c _; dsimp only [δ]
          simp only [mul_assoc, mul_left_comm]; rfl
      · intro i' _ hi'; simp [hi'.symm]
      · simp
      · intro i' _ hi'; simp [hi'.symm]
      · simp
    rw [hJ0, hHf0, Finset.sum_add_distrib]; dsimp only [δ]; ring
  · rw [ContinuousLinearMap.pi_apply]
    dsimp only [coordCLM]
    rw [Equiv.symm_apply_apply]
    change (σ (V i ⬝ᵥ x) • Jc c + δ c • (σ' (V i ⬝ᵥ x) • linPre i)) dθ = _
    simp only [add_apply, smul_apply, sum_apply, smul_eq_mul, linPre, pV, Jc,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    have hJ1 : ∑ c' : Fin K, J c' (hiddenUnitParamEquiv d m K (Sum.inr (i, c))) * (J *ᵥ dθ) c' =
        σ (V i ⬝ᵥ x) * (J *ᵥ dθ) c := by
      rw [hiddenUnitParamEquiv_inr, Prod.swap_prod_mk, Finset.sum_eq_single c]
      · have hc : J c ⟨1, (c, i)⟩ = (1 : Matrix (Fin K) (Fin K) ℝ) c c * σ (V i ⬝ᵥ x) :=
          toNonlinearDNN_layer1_apply V W σ σ' x c (c, i)
        change J c ⟨1, (c, i)⟩ * (J *ᵥ dθ) c = _
        rw [hc]; simp
      · intro c' _ hc'
        have hc'0 : J c' ⟨1, (c, i)⟩ = (1 : Matrix (Fin K) (Fin K) ℝ) c' c * σ (V i ⬝ᵥ x) :=
          toNonlinearDNN_layer1_apply V W σ σ' x c' (c, i)
        change J c' ⟨1, (c, i)⟩ * (J *ᵥ dθ) c' = 0
        rw [hc'0]; simp [Matrix.one_apply_ne hc']
      · simp
    have hHf1 : (∑ v : HiddenUnitParamIdx d m K,
          sampleNonlinearFunctionalHessian V W σ σ' x y
            (hiddenUnitParamEquiv d m K (Sum.inr (i, c))) (hiddenUnitParamEquiv d m K v) *
            dθ (hiddenUnitParamEquiv d m K v)) =
        δ c * (σ' (V i ⬝ᵥ x) * ∑ j : Fin d, x j * dθ ⟨0, (i, j)⟩) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [sampleNonlinearFunctionalHessian, Matrix.of_apply, Equiv.symm_apply_apply,
        zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, hiddenUnitParamEquiv_inl, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; dsimp only [δ]; simp only [mul_assoc]; rfl
      · intro i' _ hi'; simp [hi']
      · simp
    rw [hJ1, hHf1]

/-- Empirical functional Hessian $H_f^N$ over `(X, Y)`. -/
noncomputable def empiricalNonlinearFunctionalHessian {d m K N : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (Y : Matrix (Fin K) (Fin N) ℝ) :
    Matrix (ParamIdx 2 ![d, m, K]) (ParamIdx 2 ![d, m, K]) ℝ :=
  (1 / (N : ℝ)) • ∑ s : Fin N,
    sampleNonlinearFunctionalHessian V W σ σ' (fun j ↦ X j s) (fun c ↦ Y c s)

/-- Empirical full loss Hessian $H_{\mathcal{L}}^N = H_o^N + H_f^N$ over `(X, Y)`. -/
noncomputable def empiricalNonlinearLossHessian {d m K N : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (Y : Matrix (Fin K) (Fin N) ℝ) :
    Matrix (ParamIdx 2 ![d, m, K]) (ParamIdx 2 ![d, m, K]) ℝ :=
  empiricalNonlinearOuterHessian V W σ σ' X + empiricalNonlinearFunctionalHessian V W σ σ' X Y

/-- Population functional Hessian $H_f = \int H_{f,x,y}\, d\nu(x,y)$ over `ν`. -/
noncomputable def populationNonlinearFunctionalHessian {d m K : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (ν : Measure ((Fin d → ℝ) × (Fin K → ℝ))) :
    Matrix (ParamIdx 2 ![d, m, K]) (ParamIdx 2 ![d, m, K]) ℝ :=
  ∫ xy, sampleNonlinearFunctionalHessian V W σ σ' xy.1 xy.2 ∂ν

/-- Population full loss Hessian $H_{\mathcal{L}} = H_o + H_f$ over `ν`. -/
noncomputable def populationNonlinearLossHessian {d m K : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (ν : Measure ((Fin d → ℝ) × (Fin K → ℝ))) :
    Matrix (ParamIdx 2 ![d, m, K]) (ParamIdx 2 ![d, m, K]) ℝ :=
  populationNonlinearOuterHessian V W σ σ' (ν.map Prod.fst) +
    populationNonlinearFunctionalHessian V W σ σ' ν

private lemma sampleNonlinearFunctionalHessian_eq_zero_of_zero_residual {d m K : ℕ}
    {V : Matrix (Fin m) (Fin d) ℝ} {W : Matrix (Fin K) (Fin m) ℝ} {σ σ' : ℝ → ℝ}
    {x : Fin d → ℝ} {y : Fin K → ℝ}
    (hres : (toNonlinearDNN V W σ σ').sampleResidual x y = 0) :
    sampleNonlinearFunctionalHessian V W σ σ' x y = 0 := by
  have hδ : ∀ c : Fin K, (toNonlinearDNN V W σ σ').sampleResidual x y c = 0 := congr_fun hres
  ext p q
  obtain ⟨u, rfl⟩ := (hiddenUnitParamEquiv d m K).surjective p
  obtain ⟨v, rfl⟩ := (hiddenUnitParamEquiv d m K).surjective q
  rcases u with ⟨i, j⟩ | ⟨i, c⟩ <;> rcases v with ⟨i', j'⟩ | ⟨i', c'⟩ <;>
    simp [sampleNonlinearFunctionalHessian, hδ]

/-- **Empirical loss Hessian rank bound at an interpolating global minimum (Corollary 10,
empirical form)** for ambient input dimension `d` and effective data rank `r = X.rank ≤ d`. -/
theorem rank_empiricalNonlinearLossHessian_le_of_zero_residual {d m K N : ℕ}
    (hK : 1 ≤ K) (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ)
    {σ σ' : ℝ → ℝ} (hσ : IsHomogeneousActivation σ σ')
    (X : Matrix (Fin d) (Fin N) ℝ) (Y : Matrix (Fin K) (Fin N) ℝ)
    (activeSet : Finset (Fin m))
    (hact : ∀ i : Fin m, i ∉ activeSet → sampleActDerivDiag V σ' X i = 0)
    (hres : ∀ s : Fin N,
      (toNonlinearDNN V W σ σ').sampleResidual (fun j ↦ X j s) (fun c ↦ Y c s) = 0) :
    (empiricalNonlinearLossHessian V W σ σ' X Y).rank ≤
      activeSet.card * X.rank + activeSet.card * K - activeSet.card := by
  have hsum : (∑ s : Fin N,
      sampleNonlinearFunctionalHessian V W σ σ' (fun j ↦ X j s) (fun c ↦ Y c s)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ sampleNonlinearFunctionalHessian_eq_zero_of_zero_residual (hres s)
  have hHf : empiricalNonlinearFunctionalHessian V W σ σ' X Y = 0 := by
    rw [empiricalNonlinearFunctionalHessian, hsum, smul_zero]
  rw [empiricalNonlinearLossHessian, hHf, add_zero]
  exact rank_empiricalNonlinearOuterHessian_le hK V W hσ X activeSet hact

/-- **Population loss Hessian rank bound at a zero-residual minimum (Corollary 10, population
form)** for ambient input dimension `d` and input covariance rank
`r = (populationInputCov (ν.map Prod.fst)).rank ≤ d`. -/
theorem rank_populationNonlinearLossHessian_le_of_ae_zero_residual {d m K : ℕ}
    (hK : 1 ≤ K) (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ)
    {σ σ' : ℝ → ℝ} (hσ : IsHomogeneousActivation σ σ')
    (ν : Measure ((Fin d → ℝ) × (Fin K → ℝ)))
    (hSxx : ∀ i j : Fin d,
      Integrable (fun x : Fin d → ℝ ↦ Matrix.vecMulVec x x i j) (ν.map Prod.fst))
    (hInt : ∀ p q, Integrable (fun x : Fin d → ℝ ↦
      (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *
        (toNonlinearDNN V W σ σ').nonlinearFullJacobian x) p q) (ν.map Prod.fst))
    (hres : ∀ᵐ xy ∂ν, (toNonlinearDNN V W σ σ').sampleResidual xy.1 xy.2 = 0) :
    (populationNonlinearLossHessian V W σ σ' ν).rank ≤
      (activeNeurons V σ' (ν.map Prod.fst)).card *
          (populationInputCov (ν.map Prod.fst)).rank +
        (activeNeurons V σ' (ν.map Prod.fst)).card * K -
        (activeNeurons V σ' (ν.map Prod.fst)).card := by
  have hae : (fun xy : (Fin d → ℝ) × (Fin K → ℝ) ↦ fun p q ↦
      sampleNonlinearFunctionalHessian V W σ σ' xy.1 xy.2 p q) =ᵐ[ν] fun _ ↦ 0 :=
    hres.mono fun xy hxy ↦ by
      have h0 : sampleNonlinearFunctionalHessian V W σ σ' xy.1 xy.2 = 0 :=
        sampleNonlinearFunctionalHessian_eq_zero_of_zero_residual hxy
      ext p q; exact congr_fun (congr_fun h0 p) q
  have hHf : populationNonlinearFunctionalHessian V W σ σ' ν = 0 := by
    rw [populationNonlinearFunctionalHessian, matrix_integral_eq_of_pi,
      MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_zero, Matrix.of_zero]
  rw [populationNonlinearLossHessian, hHf, add_zero]
  exact rank_populationNonlinearOuterHessian_le hK V W hσ (ν.map Prod.fst) hSxx hInt

/-- **Parameter-redundancy decomposition of the nonlinear rank bound (Fact 11, algebraic form).** -/
theorem nonlinearRankBound_eq_totalParams_sub {d r m K : ℕ} (hrd : r ≤ d) :
    r * m + m * K - m =
      totalParams 2 ![d, m, K] - m * (d - r) - totalHiddenNeurons 2 ![d, m, K] := by
  have hp : totalParams 2 ![d, m, K] = m * d + m * K := by
    simp [totalParams_def, Fin.sum_univ_two, mul_comm K m]
  have hh : totalHiddenNeurons 2 ![d, m, K] = m := by simp [totalHiddenNeurons_def]
  rw [hp, hh, mul_comm r m, Nat.mul_sub]
  have hle : m * r ≤ m * d := Nat.mul_le_mul_left m hrd
  omega

/-- **Guaranteed flat-direction nullity of the population outer-product Hessian (Fact 11)**:
at least $M(d - r) + M$ parameter directions lie in the kernel of `populationNonlinearOuterHessian`,
where $r = \mathrm{rank}(\Sigma_{xx}) \le d$. -/
theorem finrank_ker_populationNonlinearOuterHessian_ge {d m K : ℕ}
    (hK : 1 ≤ K) (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ)
    {σ σ' : ℝ → ℝ} (hσ : IsHomogeneousActivation σ σ') (μ : Measure (Fin d → ℝ))
    (hSxx : ∀ i j : Fin d, Integrable (fun x : Fin d → ℝ ↦ Matrix.vecMulVec x x i j) μ)
    (hInt : ∀ p q, Integrable (fun x : Fin d → ℝ ↦
      (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *
        (toNonlinearDNN V W σ σ').nonlinearFullJacobian x) p q) μ) :
    m * (d - (populationInputCov μ).rank) + totalHiddenNeurons 2 ![d, m, K] ≤
      Module.finrank ℝ
        (LinearMap.ker (populationNonlinearOuterHessian V W σ σ' μ).mulVecLin) := by
  let r := (populationInputCov μ).rank
  have hrd : r ≤ d := by simpa [r] using (populationInputCov μ).rank_le_card_height
  have hnull := (populationNonlinearOuterHessian V W σ σ' μ).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, card_paramIdx] at hnull
  have hp : totalParams 2 ![d, m, K] = m * d + m * K := by
    simp [totalParams_def, Fin.sum_univ_two, mul_comm K m]
  have hh : totalHiddenNeurons 2 ![d, m, K] = m := by simp [totalHiddenNeurons_def]
  have hcard : (activeNeurons V σ' μ).card ≤ m := by
    simpa using (activeNeurons V σ' μ).card_le_univ
  have hbound : (populationNonlinearOuterHessian V W σ σ' μ).rank ≤
      (activeNeurons V σ' μ).card * r + (activeNeurons V σ' μ).card * K -
        (activeNeurons V σ' μ).card :=
    rank_populationNonlinearOuterHessian_le hK V W hσ μ hSxx hInt
  have hmono : (activeNeurons V σ' μ).card * r + (activeNeurons V σ' μ).card * K -
      (activeNeurons V σ' μ).card ≤ m * r + m * K - m := by
    simpa only [Nat.mul_sub, Nat.mul_add, mul_one] using
      Nat.mul_le_mul_right (r + K - 1) hcard
  have hmr_le : m * r ≤ m * d := Nat.mul_le_mul_left m hrd
  have hmK_ge : m ≤ m * K := by simpa using Nat.mul_le_mul_left m hK
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hm_le_bound : (populationNonlinearOuterHessian V W σ σ' μ).rank ≤ m * K - m := by
      simpa [hr0] using hbound.trans hmono
    rw [show (populationInputCov μ).rank = 0 from hr0, Nat.sub_zero]
    omega
  · have hm_le : m ≤ m * r := by simpa using Nat.mul_le_mul_left m hr_pos
    rw [Nat.mul_sub]; change m * d - m * r + totalHiddenNeurons 2 ![d, m, K] ≤ _
    omega

/-- Corollary of `finrank_ker_populationNonlinearOuterHessian_ge`: at least `totalHiddenNeurons`
flat directions exist even when input covariance has full rank $r = d$. -/
theorem totalHiddenNeurons_le_finrank_ker_populationNonlinearOuterHessian {d m K : ℕ}
    (hK : 1 ≤ K) (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ)
    {σ σ' : ℝ → ℝ} (hσ : IsHomogeneousActivation σ σ') (μ : Measure (Fin d → ℝ))
    (hSxx : ∀ i j : Fin d, Integrable (fun x : Fin d → ℝ ↦ Matrix.vecMulVec x x i j) μ)
    (hInt : ∀ p q, Integrable (fun x : Fin d → ℝ ↦
      (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x)ᵀ *
        (toNonlinearDNN V W σ σ').nonlinearFullJacobian x) p q) μ) :
    totalHiddenNeurons 2 ![d, m, K] ≤
      Module.finrank ℝ
        (LinearMap.ker (populationNonlinearOuterHessian V W σ σ' μ).mulVecLin) :=
  (Nat.le_add_left _ _).trans
    (finrank_ker_populationNonlinearOuterHessian_ge hK V W hσ μ hSxx hInt)

end Papers.arxiv_2106_16225
