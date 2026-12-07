module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_14840.BilevelHypergrad
public import Papers.arxiv_2104_14840.MinMaxSteps

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-!
# SBMA Carrier, Lemma 16, and Projected-SEMA Recursions

Formalizes the Frobenius-space matrix carrier, spectral-norm ball, SBMA trajectory
(`\label{eqn:sbo_proj}`), filtered oracle (`\label{ass:5_proj}`), Lemma 16
(`\label{lem:sbo_var_1_proj}`), and unified projected-SEMA one-step variance recursions from
Appendix I (`\label{section:sbo_alter}`) of Guo–Xu–Yin–Jin–Yang (`arXiv:2104.14840v7`).
Re-exported by `Papers.«arxiv-2104.14840».BilevelSBMA`.

## Main declarations

* **Frobenius matrix carrier**: `FrobMat`, `frobMatToCLM`, `clmToFrobMat`,
  `frobMatToCLM_clmToFrobMat`, `clmToFrobMat_frobMatToCLM`, `opNorm_frobMatToCLM_le`,
  `norm_clmToFrobMat_le`, `norm_clmToFrobMat_comp_le_left`, `norm_clmToFrobMat_comp_le_right`,
  `norm_clmToFrobMat_inv_sub_inv_le`, `opNormBall`, `nonempty_opNormBall`, `isClosed_opNormBall`,
  `convex_opNormBall`, `opNorm_metricProj_opNormBall_le`.
* **SBMA iteration & filtered oracle**: `sbmaDir`, `sbmaSeq`, `sbmaSeq_v_norm_le`,
  `sbmaSeq_V_opNorm_le`, `sbmaSeq_H_opNorm_le`, `sbmaSeq_y_mem`, `stronglyMeasurable_sbmaSeq`,
  `memLp_sbmaSeq`, `sbmaSeq_meas_and_memLp`, `memLp_sbmaDir`, `IsFilteredSbmaOracle`.
* **Lemma 16 & projected SEMA recursions**: `sbmaCu`, `sbmaCV`, `sbmaCH`, `sbmaCv`, `sbmaC5`,
  `sbma_var_decomp_le`, `sbma_var_decomp_paper_le`,
  `integral_clmToFrobMat_neumannInvEst_sub_sq_le`, `integral_proj_sema_step_le`,
  `integral_sbma_u_step_le`, `integral_sbma_v_step_le`, `integral_sbma_V_step_le`,
  `integral_sbma_H_step_le`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2104_14840

/-! ### Frobenius Hilbert-Space Matrix Carrier and Spectral-Norm Ball -/

section FrobMatCarrier

/-- `d × d'` real matrix space equipped with the Frobenius inner product and norm. -/
abbrev FrobMat (d d' : ℕ) := EuclideanSpace ℝ (Fin d × Fin d')

/-- Linear isomorphism sending `M : FrobMat d d'` to `v ↦ (i ↦ ∑ j, M (i, j) * v j)`. -/
def frobMatToCLM {d d' : ℕ} :
    FrobMat d d' →ₗ[ℝ] (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d)) where
  toFun M := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin d ↦ ∑ j : Fin d', M (i, j) * v j
      map_add' := fun u v ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext i; simp [mul_left_comm, Finset.mul_sum] }
  map_add' M N := by ext v i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c M := by ext v i; simp [mul_assoc, Finset.mul_sum]

/-- Entrywise evaluation of `frobMatToCLM`. -/
@[simp, grind =]
theorem frobMatToCLM_apply {d d' : ℕ} (M : FrobMat d d') (v : EuclideanSpace ℝ (Fin d'))
    (i : Fin d) : (frobMatToCLM M v) i = ∑ j : Fin d', M (i, j) * v j := rfl

/-- Linear isomorphism extracting matrix entries `(T (e_j)) i` of a continuous linear map. -/
def clmToFrobMat {d d' : ℕ} :
    (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] FrobMat d d' where
  toFun T := WithLp.toLp 2 fun p : Fin d × Fin d' ↦ (T (EuclideanSpace.single p.2 1)) p.1
  map_add' S T := by ext ⟨i, j⟩; simp
  map_smul' c T := by ext ⟨i, j⟩; simp

/-- Entrywise evaluation of `clmToFrobMat`. -/
@[simp, grind =]
theorem clmToFrobMat_apply {d d' : ℕ}
    (T : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d)) (i : Fin d) (j : Fin d') :
    (clmToFrobMat T) (i, j) = (T (EuclideanSpace.single j 1)) i := rfl

private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt; push Not at hlt; nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < a + b)]

private lemma euclideanSpace_eq_sum_single {d' : ℕ} (v : EuclideanSpace ℝ (Fin d')) :
    v = ∑ j : Fin d', v j • EuclideanSpace.single j (1 : ℝ) := by
  ext k; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]

/-- Right-inverse identity `frobMatToCLM (clmToFrobMat T) = T`. -/
@[simp, grind =]
theorem frobMatToCLM_clmToFrobMat {d d' : ℕ}
    (T : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    frobMatToCLM (clmToFrobMat T) = T := by
  ext v i
  conv_rhs => rw [euclideanSpace_eq_sum_single v, map_sum]
  simp only [frobMatToCLM_apply, clmToFrobMat_apply, map_smul, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Left-inverse identity `clmToFrobMat (frobMatToCLM M) = M`. -/
@[simp, grind =]
theorem clmToFrobMat_frobMatToCLM {d d' : ℕ} (M : FrobMat d d') :
    clmToFrobMat (frobMatToCLM M) = M := by
  ext ⟨i, j⟩; simp [clmToFrobMat_apply, frobMatToCLM_apply, EuclideanSpace.single,
    PiLp.single_apply]

/-- Operator norm is bounded by Frobenius norm: `‖frobMatToCLM M‖ ≤ ‖M‖`. -/
theorem opNorm_frobMatToCLM_le {d d' : ℕ} (M : FrobMat d d') : ‖frobMatToCLM M‖ ≤ ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦
    le_of_sq_le_sq (mul_nonneg (norm_nonneg M) (norm_nonneg v)) ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [frobMatToCLM_apply] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M (i, j)) (fun j ↦ v j)

/-- Frobenius norm is bounded by `√d' * ‖T‖`: `‖clmToFrobMat T‖ ≤ Real.sqrt d' * ‖T‖`. -/
theorem norm_clmToFrobMat_le {d d' : ℕ}
    (T : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖clmToFrobMat T‖ ≤ Real.sqrt d' * ‖T‖ := by
  refine le_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg d') (norm_nonneg T)) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d'), EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type, Finset.sum_comm]
  have hcol : ∀ j : Fin d', ∑ i : Fin d, ((clmToFrobMat T) (i, j)) ^ 2 ≤ ‖T‖ ^ 2 := fun j ↦ by
    have he : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
    have hbd := (ContinuousLinearMap.le_opNorm T (EuclideanSpace.single j 1)).trans_eq
      (by rw [he, mul_one])
    rw [show ∑ i : Fin d, ((clmToFrobMat T) (i, j)) ^ 2 = ‖T (EuclideanSpace.single j 1)‖ ^ 2
      from by rw [EuclideanSpace.real_norm_sq_eq]; rfl]
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  calc ∑ j : Fin d', ∑ i : Fin d, ((clmToFrobMat T) (i, j)) ^ 2
      ≤ ∑ _j : Fin d', ‖T‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (d' : ℝ) * ‖T‖ ^ 2 := by simp

/-- Left operator-norm submultiplicativity in Frobenius norm:
`‖clmToFrobMat (A.comp B)‖ ≤ ‖A‖ * ‖clmToFrobMat B‖`. -/
theorem norm_clmToFrobMat_comp_le_left {d d' m : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖clmToFrobMat (A.comp B)‖ ≤ ‖A‖ * ‖clmToFrobMat B‖ := by
  refine le_of_sq_le_sq (mul_nonneg (norm_nonneg A) (norm_nonneg (clmToFrobMat B))) ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  have hcol : ∀ j : Fin d', ∑ i : Fin m, ((clmToFrobMat (A.comp B)) (i, j)) ^ 2 ≤
      ‖A‖ ^ 2 * ∑ i : Fin d, ((clmToFrobMat B) (i, j)) ^ 2 := fun j ↦ by
    have h1 : ∑ i : Fin m, ((clmToFrobMat (A.comp B)) (i, j)) ^ 2 =
        ‖A (B (EuclideanSpace.single j 1))‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have h2 : ∑ i : Fin d, ((clmToFrobMat B) (i, j)) ^ 2 =
        ‖B (EuclideanSpace.single j 1)‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rw [h1, h2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm A _) 2
  calc ∑ j : Fin d', ∑ i : Fin m, ((clmToFrobMat (A.comp B)) (i, j)) ^ 2
      ≤ ∑ j : Fin d', ‖A‖ ^ 2 * ∑ i : Fin d, ((clmToFrobMat B) (i, j)) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ‖A‖ ^ 2 * ∑ i : Fin d, ∑ j : Fin d', ((clmToFrobMat B) (i, j)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

private lemma norm_clmToFrobMat_adjoint {d d' : ℕ}
    (A : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ‖clmToFrobMat (ContinuousLinearMap.adjoint A)‖ = ‖clmToFrobMat A‖ := by
  have hsq : ‖clmToFrobMat (ContinuousLinearMap.adjoint A)‖ ^ 2 = ‖clmToFrobMat A‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hent : ((ContinuousLinearMap.adjoint A) (EuclideanSpace.single i 1)) j =
        (A (EuclideanSpace.single j 1)) i := by
      have h1 : ((ContinuousLinearMap.adjoint A) (EuclideanSpace.single i 1)) j =
          ⟪(ContinuousLinearMap.adjoint A) (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ := by
        simp [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]
      have h2 : (A (EuclideanSpace.single j 1)) i =
          ⟪EuclideanSpace.single i 1, A (EuclideanSpace.single j 1)⟫_ℝ := by
        simp [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]
      rw [h1, h2, ContinuousLinearMap.adjoint_inner_left]
    simp only [clmToFrobMat_apply, hent]
  exact le_antisymm (le_of_sq_le_sq (norm_nonneg _) hsq.le)
    (le_of_sq_le_sq (norm_nonneg _) hsq.symm.le)

/-- Right operator-norm submultiplicativity in Frobenius norm:
`‖clmToFrobMat (A.comp B)‖ ≤ ‖clmToFrobMat A‖ * ‖B‖`. -/
theorem norm_clmToFrobMat_comp_le_right {d d' m : ℕ}
    (A : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d')) :
    ‖clmToFrobMat (A.comp B)‖ ≤ ‖clmToFrobMat A‖ * ‖B‖ := by
  have hadj_comp : ContinuousLinearMap.adjoint (A.comp B) =
      (ContinuousLinearMap.adjoint B).comp (ContinuousLinearMap.adjoint A) := by
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun w ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [← norm_clmToFrobMat_adjoint (A.comp B), hadj_comp]
  calc ‖clmToFrobMat ((ContinuousLinearMap.adjoint B).comp (ContinuousLinearMap.adjoint A))‖
      ≤ ‖ContinuousLinearMap.adjoint B‖ * ‖clmToFrobMat (ContinuousLinearMap.adjoint A)‖ :=
        norm_clmToFrobMat_comp_le_left _ _
    _ = ‖clmToFrobMat A‖ * ‖B‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map, norm_clmToFrobMat_adjoint, mul_comm]

/-- Dimension-free Frobenius resolvent Lipschitz perturbation bound:
`‖clmToFrobMat A_inv - clmToFrobMat B_inv‖ ≤ (1 / lam ^ 2) * ‖clmToFrobMat A - clmToFrobMat B‖`. -/
theorem norm_clmToFrobMat_inv_sub_inv_le {d' : ℕ}
    {A B A_inv B_inv : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d')}
    {lam C_A C_B : ℝ} (hA : IsLoewnerBounds A lam C_A) (hB : IsLoewnerBounds B lam C_B)
    (hlam : 0 < lam) (hA_right : A.comp A_inv = 1) (hA_left : A_inv.comp A = 1)
    (hB_right : B.comp B_inv = 1) :
    ‖clmToFrobMat A_inv - clmToFrobMat B_inv‖ ≤
      (1 / lam ^ 2) * ‖clmToFrobMat A - clmToFrobMat B‖ := by
  have hdiff : A_inv - B_inv = A_inv.comp ((B - A).comp B_inv) := by
    ext v
    have hB1 : B (B_inv v) = v := by
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun hB_right v
    have hA1 : A_inv (A (B_inv v)) = B_inv v := by
      simpa only [ContinuousLinearMap.comp_apply, one_apply_eq_self] using
        DFunLike.congr_fun hA_left (B_inv v)
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub, hB1, hA1]
  have hA_bd := opNorm_inv_le_of_isLoewnerBounds hA hlam hA_right
  have hB_bd := opNorm_inv_le_of_isLoewnerBounds hB hlam hB_right
  rw [← map_sub, hdiff]
  calc ‖clmToFrobMat (A_inv.comp ((B - A).comp B_inv))‖
      ≤ ‖A_inv‖ * ‖clmToFrobMat ((B - A).comp B_inv)‖ := norm_clmToFrobMat_comp_le_left _ _
    _ ≤ ‖A_inv‖ * (‖clmToFrobMat (B - A)‖ * ‖B_inv‖) :=
        mul_le_mul_of_nonneg_left (norm_clmToFrobMat_comp_le_right _ _) (norm_nonneg _)
    _ = ‖A_inv‖ * (‖clmToFrobMat A - clmToFrobMat B‖ * ‖B_inv‖) := by rw [map_sub, norm_sub_rev]
    _ ≤ lam⁻¹ * (‖clmToFrobMat A - clmToFrobMat B‖ * lam⁻¹) :=
        mul_le_mul hA_bd (mul_le_mul_of_nonneg_left hB_bd (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr hlam.le)
    _ = (1 / lam ^ 2) * ‖clmToFrobMat A - clmToFrobMat B‖ := by ring

/-- Operator-norm (spectral-norm) ball `{M : FrobMat d d' | ‖frobMatToCLM M‖ ≤ R}`. -/
def opNormBall (d d' : ℕ) (R : ℝ) : Set (FrobMat d d') :=
  {M : FrobMat d d' | ‖frobMatToCLM M‖ ≤ R}

/-- Defining set expression for `opNormBall`. -/
theorem opNormBall_def (d d' : ℕ) (R : ℝ) :
    opNormBall d d' R = {M : FrobMat d d' | ‖frobMatToCLM M‖ ≤ R} := rfl

/-- Membership characterization for `opNormBall`. -/
@[simp, grind =]
theorem mem_opNormBall_iff {d d' : ℕ} {R : ℝ} {M : FrobMat d d'} :
    M ∈ opNormBall d d' R ↔ ‖frobMatToCLM M‖ ≤ R := Iff.rfl

/-- `opNormBall d d' R` is nonempty whenever `0 ≤ R`. -/
theorem nonempty_opNormBall {d d' : ℕ} {R : ℝ} (hR : 0 ≤ R) : (opNormBall d d' R).Nonempty :=
  ⟨0, by simp [hR]⟩

/-- `opNormBall d d' R` is closed in `FrobMat d d'`. -/
theorem isClosed_opNormBall {d d' : ℕ} {R : ℝ} : IsClosed (opNormBall d d' R) :=
  isClosed_le (LinearMap.continuous_of_finiteDimensional (frobMatToCLM : FrobMat d d' →ₗ[ℝ] _)).norm
    continuous_const

/-- `opNormBall d d' R` is convex in `FrobMat d d'`. -/
theorem convex_opNormBall {d d' : ℕ} {R : ℝ} : Convex ℝ (opNormBall d d' R) := by
  intro M₁ hM₁ M₂ hM₂ a b ha hb hab
  rw [mem_opNormBall_iff] at hM₁ hM₂ ⊢
  rw [map_add, map_smul, map_smul]
  calc ‖a • frobMatToCLM M₁ + b • frobMatToCLM M₂‖
      ≤ ‖a • frobMatToCLM M₁‖ + ‖b • frobMatToCLM M₂‖ := norm_add_le _ _
    _ = a * ‖frobMatToCLM M₁‖ + b * ‖frobMatToCLM M₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * R + b * R :=
        add_le_add (mul_le_mul_of_nonneg_left hM₁ ha) (mul_le_mul_of_nonneg_left hM₂ hb)
    _ = R := by linear_combination R * hab

/-- Euclidean projection onto `opNormBall d d' R` has operator norm `≤ R` whenever `0 ≤ R`. -/
theorem opNorm_metricProj_opNormBall_le {d d' : ℕ} {R : ℝ} (hR : 0 ≤ R) (M : FrobMat d d') :
    ‖frobMatToCLM (Optimization.metricProj (opNormBall d d' R) M)‖ ≤ R :=
  Optimization.metricProj_mem (nonempty_opNormBall hR) isClosed_opNormBall convex_opNormBall M

end FrobMatCarrier

/-! ### SBMA Trajectory, Adaptedness, Integrability, and Filtered Bilevel Oracle -/

section SbmaTrajectory

variable {d d' : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d'))) (C_fy C_gxy lam C_gyy : ℝ) (k : ℕ)
  (u₀ : EuclideanSpace ℝ (Fin d)) (v₀ : EuclideanSpace ℝ (Fin d'))
  (V₀ : FrobMat d d') (H₀ : FrobMat d' d')
  (x₀ : EuclideanSpace ℝ (Fin d)) (y₀ : EuclideanSpace ℝ (Fin d'))
  (β η_x η_y : ℝ)
  (O_fx : ℕ → EuclideanSpace ℝ (Fin d)) (O_fy : ℕ → EuclideanSpace ℝ (Fin d'))
  (O_gxy : ℕ → FrobMat d d')
  (O_gyy : ℕ → ℕ → (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d')))
  (p : ℕ → ℕ) (O_gy : ℕ → EuclideanSpace ℝ (Fin d'))

/-- SBMA hypergradient estimator `u - (frobMatToCLM V) ((frobMatToCLM H) v)`. -/
def sbmaDir (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d'))
    (V : FrobMat d d') (H : FrobMat d' d') : EuclideanSpace ℝ (Fin d) :=
  u - (frobMatToCLM V) ((frobMatToCLM H) v)

/-- Defining formula for `Papers.«arxiv-2104.14840».sbmaDir`. -/
theorem sbmaDir_def (u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d'))
    (V : FrobMat d d') (H : FrobMat d' d') :
    sbmaDir u v V H = u - (frobMatToCLM V) ((frobMatToCLM H) v) := rfl

/-- Stochastic Bilevel Momentum Algorithm with projections (`eqn:sbo_proj`), returning
`(u_t, v_t, V_t, H_t, x_t, y_t)`. -/
def sbmaSeq :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d') × FrobMat d d' × FrobMat d' d' ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d')
  | 0 => (u₀, v₀, V₀, H₀, x₀, y₀)
  | t + 1 =>
    let st := sbmaSeq t
    let uNext := β • st.1 + (1 - β) • O_fx t
    let vNext := Optimization.metricProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d')) C_fy)
      (β • st.2.1 + (1 - β) • O_fy t)
    let VNext := Optimization.metricProj (opNormBall d d' C_gxy) (β • st.2.2.1 + (1 - β) • O_gxy t)
    let hEst := clmToFrobMat (neumannInvEst C_gyy k (p t) (O_gyy t))
    let HNext := Optimization.metricProj (opNormBall d' d' (1 / lam))
      (β • st.2.2.2.1 + (1 - β) • hEst)
    let zNext := sbmaDir uNext vNext VNext HNext
    (uNext, vNext, VNext, HNext, st.2.2.2.2.1 - η_x • zNext,
      Optimization.metricProj Y (st.2.2.2.2.2 - η_y • O_gy t))

/-- Defining recurrence for `Papers.«arxiv-2104.14840».sbmaSeq`. -/
theorem sbmaSeq_def (t : ℕ) :
    sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y O_fx O_fy O_gxy O_gyy p O_gy t =
      Nat.casesOn t (u₀, v₀, V₀, H₀, x₀, y₀) fun m ↦
        let st := sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
          O_fx O_fy O_gxy O_gyy p O_gy m
        let uNext := β • st.1 + (1 - β) • O_fx m
        let vNext := Optimization.metricProj
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d')) C_fy) (β • st.2.1 + (1 - β) • O_fy m)
        let VNext := Optimization.metricProj (opNormBall d d' C_gxy)
          (β • st.2.2.1 + (1 - β) • O_gxy m)
        let hEst := clmToFrobMat (neumannInvEst C_gyy k (p m) (O_gyy m))
        let HNext := Optimization.metricProj (opNormBall d' d' (1 / lam))
          (β • st.2.2.2.1 + (1 - β) • hEst)
        let zNext := sbmaDir uNext vNext VNext HNext
        (uNext, vNext, VNext, HNext, st.2.2.2.2.1 - η_x • zNext,
          Optimization.metricProj Y (st.2.2.2.2.2 - η_y • O_gy m)) := by cases t <;> rfl

/-- Initial state `(u₀, v₀, V₀, H₀, x₀, y₀)` of `sbmaSeq`. -/
@[simp, grind =]
theorem sbmaSeq_zero :
    sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
      O_fx O_fy O_gxy O_gyy p O_gy 0 = (u₀, v₀, V₀, H₀, x₀, y₀) := rfl

/-- Full one-step transition of `sbmaSeq`. -/
theorem sbmaSeq_succ (t : ℕ) :
    sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
        O_fx O_fy O_gxy O_gyy p O_gy (t + 1) =
      let st := sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
        O_fx O_fy O_gxy O_gyy p O_gy t
      let uNext := β • st.1 + (1 - β) • O_fx t
      let vNext := Optimization.metricProj
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d')) C_fy) (β • st.2.1 + (1 - β) • O_fy t)
      let VNext := Optimization.metricProj (opNormBall d d' C_gxy)
        (β • st.2.2.1 + (1 - β) • O_gxy t)
      let hEst := clmToFrobMat (neumannInvEst C_gyy k (p t) (O_gyy t))
      let HNext := Optimization.metricProj (opNormBall d' d' (1 / lam))
        (β • st.2.2.2.1 + (1 - β) • hEst)
      let zNext := sbmaDir uNext vNext VNext HNext
      (uNext, vNext, VNext, HNext, st.2.2.2.2.1 - η_x • zNext,
        Optimization.metricProj Y (st.2.2.2.2.2 - η_y • O_gy t)) := rfl

/-- Upper-level `x`-gradient momentum update `u_{t+1}` of `sbmaSeq`. -/
@[simp, grind =]
theorem sbmaSeq_succ_u (t : ℕ) :
    (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
        O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).1 =
      β • (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
        O_fx O_fy O_gxy O_gyy p O_gy t).1 + (1 - β) • O_fx t := rfl

/-- Projected upper-level `y`-gradient momentum update `v_{t+1}` of `sbmaSeq`. -/
@[simp, grind =]
theorem sbmaSeq_succ_v (t : ℕ) :
    (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
        O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).2.1 =
      Optimization.metricProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d')) C_fy)
        (β • (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
          O_fx O_fy O_gxy O_gyy p O_gy t).2.1 + (1 - β) • O_fy t) := rfl

/-- Projected cross-Hessian momentum update `V_{t+1}` of `sbmaSeq`. -/
@[simp, grind =]
theorem sbmaSeq_succ_V (t : ℕ) :
    (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
        O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).2.2.1 =
      Optimization.metricProj (opNormBall d d' C_gxy)
        (β • (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
          O_fx O_fy O_gxy O_gyy p O_gy t).2.2.1 + (1 - β) • O_gxy t) := rfl

/-- Projected inverse-Hessian momentum update `H_{t+1}` of `sbmaSeq`. -/
@[simp, grind =]
theorem sbmaSeq_succ_H (t : ℕ) :
    (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
        O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).2.2.2.1 =
      Optimization.metricProj (opNormBall d' d' (1 / lam))
        (β • (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
            O_fx O_fy O_gxy O_gyy p O_gy t).2.2.2.1 +
          (1 - β) • clmToFrobMat (neumannInvEst C_gyy k (p t) (O_gyy t))) := rfl

/-- Outer iterate update `x_{t+1} = x_t - η_x • sbmaDir u_{t+1} v_{t+1} V_{t+1} H_{t+1}`. -/
theorem sbmaSeq_x_succ (t : ℕ) :
    (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
        O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).2.2.2.2.1 =
      (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
          O_fx O_fy O_gxy O_gyy p O_gy t).2.2.2.2.1 -
        η_x • sbmaDir (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
            O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).1
          (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
            O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).2.1
          (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
            O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).2.2.1
          (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
            O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).2.2.2.1 := rfl

/-- Lower-level projected gradient descent update `y_{t+1}` of `sbmaSeq`. -/
@[simp, grind =]
theorem sbmaSeq_succ_y (t : ℕ) :
    (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
        O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).2.2.2.2.2 =
      Optimization.metricProj Y ((sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
        O_fx O_fy O_gxy O_gyy p O_gy t).2.2.2.2.2 - η_y • O_gy t) := rfl

/-- Norm bound `‖v (t + 1)‖ ≤ C_fy` along `sbmaSeq` whenever `0 ≤ C_fy`. -/
theorem sbmaSeq_v_norm_le {C_fy : ℝ} (hC : 0 ≤ C_fy) (t : ℕ) :
    ‖(sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
      O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).2.1‖ ≤ C_fy := by
  rw [sbmaSeq_succ_v]
  have hm := Optimization.metricProj_mem
    (⟨0, by simp [hC]⟩ : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d')) C_fy).Nonempty)
    Metric.isClosed_closedBall (convex_closedBall _ C_fy)
    (β • (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
      O_fx O_fy O_gxy O_gyy p O_gy t).2.1 + (1 - β) • O_fy t)
  rwa [Metric.mem_closedBall, dist_zero_right] at hm

/-- Operator-norm bound `‖frobMatToCLM (V (t + 1))‖ ≤ C_gxy` along `sbmaSeq` for `0 ≤ C_gxy`. -/
theorem sbmaSeq_V_opNorm_le {C_gxy : ℝ} (hC : 0 ≤ C_gxy) (t : ℕ) :
    ‖frobMatToCLM (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
      O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).2.2.1‖ ≤ C_gxy := by
  rw [sbmaSeq_succ_V]; exact opNorm_metricProj_opNormBall_le hC _

/-- Operator-norm bound `‖frobMatToCLM (H (t + 1))‖ ≤ 1 / lam` along `sbmaSeq` for `0 < lam`. -/
theorem sbmaSeq_H_opNorm_le {lam : ℝ} (hlam : 0 < lam) (t : ℕ) :
    ‖frobMatToCLM (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
      O_fx O_fy O_gxy O_gyy p O_gy (t + 1)).2.2.2.1‖ ≤ 1 / lam := by
  rw [sbmaSeq_succ_H]; exact opNorm_metricProj_opNormBall_le (by positivity) _

/-- Lower-level feasibility `y t ∈ Y` along `sbmaSeq` on nonempty closed convex `Y`. -/
theorem sbmaSeq_y_mem {Y : Set (EuclideanSpace ℝ (Fin d'))}
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {y₀ : EuclideanSpace ℝ (Fin d')} (hy₀ : y₀ ∈ Y) (t : ℕ) :
    (sbmaSeq Y C_fy C_gxy lam C_gyy k u₀ v₀ V₀ H₀ x₀ y₀ β η_x η_y
      O_fx O_fy O_gxy O_gyy p O_gy t).2.2.2.2.2 ∈ Y := by
  cases t with
  | zero => exact hy₀
  | succ _ => rw [sbmaSeq_succ_y]; exact Optimization.metricProj_mem hYne hYcl hYconv _

end SbmaTrajectory

section SbmaMeasAndOracle

private lemma memLp_sbma_metricProj {Ω K : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {P : Measure Ω} [IsFiniteMeasure P] (C : Set K) {z : Ω → K} (hz : MemLp z 2 P) :
    MemLp (fun ω ↦ Optimization.metricProj C (z ω)) 2 P := by
  refine ((memLp_const ‖Optimization.metricProj C 0‖).add hz.norm).mono'
    ((Optimization.continuous_metricProj C).comp_aestronglyMeasurable hz.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hl := (Optimization.lipschitzWith_one_metricProj C).dist_le_mul (z ω) 0
  simp only [dist_eq_norm, NNReal.coe_one, one_mul, sub_zero] at hl
  change ‖Optimization.metricProj C (z ω)‖ ≤ ‖Optimization.metricProj C 0‖ + ‖z ω‖
  linarith [norm_le_insert' (Optimization.metricProj C (z ω)) (Optimization.metricProj C 0)]

private lemma stronglyMeasurable_frobMat_apply_apply {Ω : Type*} {m : MeasurableSpace Ω}
    {d d' : ℕ} {V : Ω → FrobMat d d'} {H : Ω → FrobMat d' d'}
    {v : Ω → EuclideanSpace ℝ (Fin d')} (hV : StronglyMeasurable[m] V)
    (hH : StronglyMeasurable[m] H) (hv : StronglyMeasurable[m] v) :
    StronglyMeasurable[m] (fun ω ↦ (frobMatToCLM (V ω)) ((frobMatToCLM (H ω)) (v ω))) := by
  have hV_op : Continuous (frobMatToCLM : FrobMat d d' →ₗ[ℝ] _) :=
    LinearMap.continuous_of_finiteDimensional _
  have hH_op : Continuous (frobMatToCLM : FrobMat d' d' →ₗ[ℝ] _) :=
    LinearMap.continuous_of_finiteDimensional _
  have happ_H : Continuous fun q : (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d')) ×
      EuclideanSpace ℝ (Fin d') ↦ q.1 q.2 := isBoundedBilinearMap_apply.continuous
  have happ_V : Continuous fun q : (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d') ↦ q.1 q.2 := isBoundedBilinearMap_apply.continuous
  have hHv : StronglyMeasurable[m] (fun ω ↦ (frobMatToCLM (H ω)) (v ω)) :=
    happ_H.comp_stronglyMeasurable ((hH_op.comp_stronglyMeasurable hH).prodMk hv)
  exact happ_V.comp_stronglyMeasurable ((hV_op.comp_stronglyMeasurable hV).prodMk hHv)

/-- Square-integrability (`L²(P)`) of `sbmaDir u v V H` under uniform bounds on `v, V, H`. -/
theorem memLp_sbmaDir {Ω : Type*} [MeasurableSpace Ω] {d d' : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {C_fy C_gxy lam : ℝ}
    {u : Ω → EuclideanSpace ℝ (Fin d)} {v : Ω → EuclideanSpace ℝ (Fin d')}
    {V : Ω → FrobMat d d'} {H : Ω → FrobMat d' d'} (hlam : 0 < lam) (hC_gxy : 0 ≤ C_gxy)
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) (hV : MemLp V 2 P) (hH : MemLp H 2 P)
    (hfeas : ∀ ω, ‖v ω‖ ≤ C_fy ∧ ‖frobMatToCLM (V ω)‖ ≤ C_gxy ∧ ‖frobMatToCLM (H ω)‖ ≤ 1 / lam) :
    MemLp (fun ω ↦ sbmaDir (u ω) (v ω) (V ω) (H ω)) 2 P := by
  have hV_op : Continuous (frobMatToCLM : FrobMat d d' →ₗ[ℝ] _) :=
    LinearMap.continuous_of_finiteDimensional _
  have hH_op : Continuous (frobMatToCLM : FrobMat d' d' →ₗ[ℝ] _) :=
    LinearMap.continuous_of_finiteDimensional _
  have happ_H : Continuous fun q : (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d')) ×
      EuclideanSpace ℝ (Fin d') ↦ q.1 q.2 := isBoundedBilinearMap_apply.continuous
  have happ_V : Continuous fun q : (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d') ↦ q.1 q.2 := isBoundedBilinearMap_apply.continuous
  have hHv : AEStronglyMeasurable (fun ω ↦ (frobMatToCLM (H ω)) (v ω)) P :=
    happ_H.comp_aestronglyMeasurable
      ((hH_op.comp_aestronglyMeasurable hH.aestronglyMeasurable).prodMk hv.aestronglyMeasurable)
  refine hu.sub ((memLp_const (C_gxy * ((1 / lam) * C_fy))).mono' (happ_V.comp_aestronglyMeasurable
      ((hV_op.comp_aestronglyMeasurable hV.aestronglyMeasurable).prodMk hHv))
    (Eventually.of_forall fun ω ↦ ?_))
  obtain ⟨hvw, hVw, hHw⟩ := hfeas ω
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hVw
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hHw hvw (norm_nonneg _) (by positivity))) (norm_nonneg _) hC_gxy)

/-- Adaptedness (`ℱ t`-strong measurability) of the stochastic `sbmaSeq` trajectory. -/
theorem stronglyMeasurable_sbmaSeq {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {ℱ : Filtration ℕ m} {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {C_fy C_gxy lam C_gyy : ℝ} {k : ℕ}
    {u₀ : Ω → EuclideanSpace ℝ (Fin d)} {v₀ : Ω → EuclideanSpace ℝ (Fin d')}
    {V₀ : Ω → FrobMat d d'} {H₀ : Ω → FrobMat d' d'}
    {x₀ : Ω → EuclideanSpace ℝ (Fin d)} {y₀ : Ω → EuclideanSpace ℝ (Fin d')}
    {β η_x η_y : ℝ}
    {O_fx : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {O_fy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {O_gxy : ℕ → Ω → FrobMat d d'}
    {O_gyy : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {p : ℕ → Ω → ℕ} {O_gy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    (hu₀ : StronglyMeasurable[ℱ 0] u₀) (hv₀ : StronglyMeasurable[ℱ 0] v₀)
    (hV₀ : StronglyMeasurable[ℱ 0] V₀) (hH₀ : StronglyMeasurable[ℱ 0] H₀)
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hy₀ : StronglyMeasurable[ℱ 0] y₀)
    (hOfx : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_fx t))
    (hOfy : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_fy t))
    (hOgxy : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_gxy t))
    (hhEst : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ clmToFrobMat (neumannInvEst C_gyy k (p t ω) (fun i ↦ O_gyy t i ω))))
    (hOgy : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_gy t)) (t : ℕ) :
    let seq := fun ω ↦ sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ ω) (v₀ ω) (V₀ ω) (H₀ ω) (x₀ ω) (y₀ ω)
      β η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
      (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) t
    StronglyMeasurable[ℱ t] (fun ω ↦ (seq ω).1) ∧
      StronglyMeasurable[ℱ t] (fun ω ↦ (seq ω).2.1) ∧
      StronglyMeasurable[ℱ t] (fun ω ↦ (seq ω).2.2.1) ∧
      StronglyMeasurable[ℱ t] (fun ω ↦ (seq ω).2.2.2.1) ∧
      StronglyMeasurable[ℱ t] (fun ω ↦ (seq ω).2.2.2.2.1) ∧
      StronglyMeasurable[ℱ t] (fun ω ↦ (seq ω).2.2.2.2.2) := by
  let seq : ℕ → Ω → _ := fun s ω ↦ sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ ω) (v₀ ω) (V₀ ω)
    (H₀ ω) (x₀ ω) (y₀ ω) β η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
    (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) s
  change StronglyMeasurable[ℱ t] (fun ω ↦ (seq t ω).1) ∧
    StronglyMeasurable[ℱ t] (fun ω ↦ (seq t ω).2.1) ∧
    StronglyMeasurable[ℱ t] (fun ω ↦ (seq t ω).2.2.1) ∧
    StronglyMeasurable[ℱ t] (fun ω ↦ (seq t ω).2.2.2.1) ∧
    StronglyMeasurable[ℱ t] (fun ω ↦ (seq t ω).2.2.2.2.1) ∧
    StronglyMeasurable[ℱ t] (fun ω ↦ (seq t ω).2.2.2.2.2)
  induction t with
  | zero => exact ⟨hu₀, hv₀, hV₀, hH₀, hx₀, hy₀⟩
  | succ t ih =>
    have hle := ℱ.mono (Nat.le_succ t)
    have huN : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (seq (t + 1) ω).1) :=
      ((ih.1.mono hle).const_smul β).add ((hOfx t).const_smul (1 - β))
    have hvN : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (seq (t + 1) ω).2.1) :=
      (Optimization.continuous_metricProj _).comp_stronglyMeasurable
        (((ih.2.1.mono hle).const_smul β).add ((hOfy t).const_smul (1 - β)))
    have hVN : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (seq (t + 1) ω).2.2.1) :=
      (Optimization.continuous_metricProj _).comp_stronglyMeasurable
        (((ih.2.2.1.mono hle).const_smul β).add ((hOgxy t).const_smul (1 - β)))
    have hHN : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ (seq (t + 1) ω).2.2.2.1) :=
      (Optimization.continuous_metricProj _).comp_stronglyMeasurable
        (((ih.2.2.2.1.mono hle).const_smul β).add ((hhEst t).const_smul (1 - β)))
    have hprod := stronglyMeasurable_frobMat_apply_apply hVN hHN hvN
    refine ⟨huN, hvN, hVN, hHN,
      (ih.2.2.2.2.1.mono hle).sub ((huN.sub hprod).const_smul η_x),
      (Optimization.continuous_metricProj Y).comp_stronglyMeasurable
        ((ih.2.2.2.2.2.mono hle).sub ((hOgy t).const_smul η_y))⟩

/-- Square-integrability (`L²(P)`) of the stochastic `sbmaSeq` trajectory when `0 ≤ C_fy`,
`0 ≤ C_gxy`, and `0 < lam`. -/
theorem memLp_sbmaSeq {Ω : Type*} [MeasurableSpace Ω] {d d' : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {C_fy C_gxy lam C_gyy : ℝ} {k : ℕ} (hC_fy : 0 ≤ C_fy) (hC_gxy : 0 ≤ C_gxy) (hlam : 0 < lam)
    {u₀ : Ω → EuclideanSpace ℝ (Fin d)} {v₀ : Ω → EuclideanSpace ℝ (Fin d')}
    {V₀ : Ω → FrobMat d d'} {H₀ : Ω → FrobMat d' d'}
    {x₀ : Ω → EuclideanSpace ℝ (Fin d)} {y₀ : Ω → EuclideanSpace ℝ (Fin d')}
    {β η_x η_y : ℝ}
    {O_fx : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {O_fy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {O_gxy : ℕ → Ω → FrobMat d d'}
    {O_gyy : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {p : ℕ → Ω → ℕ} {O_gy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    (hu₀ : MemLp u₀ 2 P) (hv₀ : MemLp v₀ 2 P) (hV₀ : MemLp V₀ 2 P)
    (hH₀ : MemLp H₀ 2 P) (hx₀ : MemLp x₀ 2 P) (hy₀ : MemLp y₀ 2 P)
    (hOfx : ∀ t, MemLp (O_fx t) 2 P) (hOfy : ∀ t, MemLp (O_fy t) 2 P)
    (hOgxy : ∀ t, MemLp (O_gxy t) 2 P)
    (hhEst : ∀ t, MemLp
      (fun ω ↦ clmToFrobMat (neumannInvEst C_gyy k (p t ω) (fun i ↦ O_gyy t i ω))) 2 P)
    (hOgy : ∀ t, MemLp (O_gy t) 2 P) (t : ℕ) :
    let seq := fun ω ↦ sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ ω) (v₀ ω) (V₀ ω) (H₀ ω) (x₀ ω) (y₀ ω)
      β η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
      (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) t
    MemLp (fun ω ↦ (seq ω).1) 2 P ∧ MemLp (fun ω ↦ (seq ω).2.1) 2 P ∧
      MemLp (fun ω ↦ (seq ω).2.2.1) 2 P ∧ MemLp (fun ω ↦ (seq ω).2.2.2.1) 2 P ∧
      MemLp (fun ω ↦ (seq ω).2.2.2.2.1) 2 P ∧ MemLp (fun ω ↦ (seq ω).2.2.2.2.2) 2 P := by
  let seq : ℕ → Ω → _ := fun s ω ↦ sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ ω) (v₀ ω) (V₀ ω)
    (H₀ ω) (x₀ ω) (y₀ ω) β η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
    (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) s
  change MemLp (fun ω ↦ (seq t ω).1) 2 P ∧ MemLp (fun ω ↦ (seq t ω).2.1) 2 P ∧
    MemLp (fun ω ↦ (seq t ω).2.2.1) 2 P ∧ MemLp (fun ω ↦ (seq t ω).2.2.2.1) 2 P ∧
    MemLp (fun ω ↦ (seq t ω).2.2.2.2.1) 2 P ∧ MemLp (fun ω ↦ (seq t ω).2.2.2.2.2) 2 P
  induction t with
  | zero => exact ⟨hu₀, hv₀, hV₀, hH₀, hx₀, hy₀⟩
  | succ t ih =>
    have huN : MemLp (fun ω ↦ (seq (t + 1) ω).1) 2 P :=
      (ih.1.const_smul β).add ((hOfx t).const_smul (1 - β))
    have hvN : MemLp (fun ω ↦ (seq (t + 1) ω).2.1) 2 P :=
      memLp_sbma_metricProj _ ((ih.2.1.const_smul β).add ((hOfy t).const_smul (1 - β)))
    have hVN : MemLp (fun ω ↦ (seq (t + 1) ω).2.2.1) 2 P :=
      memLp_sbma_metricProj _ ((ih.2.2.1.const_smul β).add ((hOgxy t).const_smul (1 - β)))
    have hHN : MemLp (fun ω ↦ (seq (t + 1) ω).2.2.2.1) 2 P :=
      memLp_sbma_metricProj _ ((ih.2.2.2.1.const_smul β).add ((hhEst t).const_smul (1 - β)))
    have hdir := memLp_sbmaDir hlam hC_gxy huN hvN hVN hHN fun ω ↦
      ⟨sbmaSeq_v_norm_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC_fy t,
       sbmaSeq_V_opNorm_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC_gxy t,
       sbmaSeq_H_opNorm_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlam t⟩
    refine ⟨huN, hvN, hVN, hHN, ih.2.2.2.2.1.sub (hdir.const_smul η_x),
      memLp_sbma_metricProj Y (ih.2.2.2.2.2.sub ((hOgy t).const_smul η_y))⟩

/-- Unpacks coordinatewise equalities, adaptedness, and `L²(P)` membership for trajectories
satisfying `hseq : ∀ t ω, (u t ω, v t ω, V t ω, H t ω, x t ω, y t ω) = sbmaSeq ... t`. -/
theorem sbmaSeq_meas_and_memLp {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m} {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {C_fy C_gxy lam C_gyy : ℝ} {k : ℕ} (hC_fy : 0 ≤ C_fy) (hC_gxy : 0 ≤ C_gxy) (hlam : 0 < lam)
    {u₀ x₀ u x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {v₀ y₀ v y : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {V₀ V : ℕ → Ω → FrobMat d d'} {H₀ H : ℕ → Ω → FrobMat d' d'} {β η_x η_y : ℝ}
    {O_fx : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {O_fy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {O_gxy : ℕ → Ω → FrobMat d d'}
    {O_gyy : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {p : ℕ → Ω → ℕ} {O_gy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    (hu₀_m : StronglyMeasurable[ℱ 0] (u₀ 0)) (hv₀_m : StronglyMeasurable[ℱ 0] (v₀ 0))
    (hV₀_m : StronglyMeasurable[ℱ 0] (V₀ 0)) (hH₀_m : StronglyMeasurable[ℱ 0] (H₀ 0))
    (hx₀_m : StronglyMeasurable[ℱ 0] (x₀ 0)) (hy₀_m : StronglyMeasurable[ℱ 0] (y₀ 0))
    (hOfx_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_fx t))
    (hOfy_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_fy t))
    (hOgxy_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_gxy t))
    (hhEst_m : ∀ t, StronglyMeasurable[ℱ (t + 1)]
      (fun ω ↦ clmToFrobMat (neumannInvEst C_gyy k (p t ω) (fun i ↦ O_gyy t i ω))))
    (hOgy_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O_gy t))
    (hu₀_2 : MemLp (u₀ 0) 2 P) (hv₀_2 : MemLp (v₀ 0) 2 P)
    (hV₀_2 : MemLp (V₀ 0) 2 P) (hH₀_2 : MemLp (H₀ 0) 2 P)
    (hx₀_2 : MemLp (x₀ 0) 2 P) (hy₀_2 : MemLp (y₀ 0) 2 P)
    (hOfx_2 : ∀ t, MemLp (O_fx t) 2 P) (hOfy_2 : ∀ t, MemLp (O_fy t) 2 P)
    (hOgxy_2 : ∀ t, MemLp (O_gxy t) 2 P)
    (hhEst_2 : ∀ t, MemLp
      (fun ω ↦ clmToFrobMat (neumannInvEst C_gyy k (p t ω) (fun i ↦ O_gyy t i ω))) 2 P)
    (hOgy_2 : ∀ t, MemLp (O_gy t) 2 P)
    (hseq : ∀ t ω, (u t ω, v t ω, V t ω, H t ω, x t ω, y t ω) =
      sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω) (V₀ 0 ω) (H₀ 0 ω) (x₀ 0 ω) (y₀ 0 ω)
        β η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω) (fun j ↦ O_gxy j ω)
        (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) t) :
    (∀ t, StronglyMeasurable[ℱ t] (u t) ∧ StronglyMeasurable[ℱ t] (v t) ∧
      StronglyMeasurable[ℱ t] (V t) ∧ StronglyMeasurable[ℱ t] (H t) ∧
      StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (y t)) ∧
    (∀ t, MemLp (u t) 2 P ∧ MemLp (v t) 2 P ∧ MemLp (V t) 2 P ∧
      MemLp (H t) 2 P ∧ MemLp (x t) 2 P ∧ MemLp (y t) 2 P) := by
  let seq : ℕ → Ω → _ := fun t ω ↦ sbmaSeq Y C_fy C_gxy lam C_gyy k (u₀ 0 ω) (v₀ 0 ω)
    (V₀ 0 ω) (H₀ 0 ω) (x₀ 0 ω) (y₀ 0 ω) β η_x η_y (fun j ↦ O_fx j ω) (fun j ↦ O_fy j ω)
    (fun j ↦ O_gxy j ω) (fun j i ↦ O_gyy j i ω) (fun j ↦ p j ω) (fun j ↦ O_gy j ω) t
  have hu_eq : ∀ t, u t = fun ω ↦ (seq t ω).1 := fun t ↦ funext fun ω ↦ congrArg Prod.fst (hseq t ω)
  have hv_eq : ∀ t, v t = fun ω ↦ (seq t ω).2.1 :=
    fun t ↦ funext fun ω ↦ congrArg (·.2.1) (hseq t ω)
  have hV_eq : ∀ t, V t = fun ω ↦ (seq t ω).2.2.1 :=
    fun t ↦ funext fun ω ↦ congrArg (·.2.2.1) (hseq t ω)
  have hH_eq : ∀ t, H t = fun ω ↦ (seq t ω).2.2.2.1 :=
    fun t ↦ funext fun ω ↦ congrArg (·.2.2.2.1) (hseq t ω)
  have hx_eq : ∀ t, x t = fun ω ↦ (seq t ω).2.2.2.2.1 :=
    fun t ↦ funext fun ω ↦ congrArg (·.2.2.2.2.1) (hseq t ω)
  have hy_eq : ∀ t, y t = fun ω ↦ (seq t ω).2.2.2.2.2 :=
    fun t ↦ funext fun ω ↦ congrArg (·.2.2.2.2.2) (hseq t ω)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hu_eq t, hv_eq t, hV_eq t, hH_eq t, hx_eq t, hy_eq t]
    exact stronglyMeasurable_sbmaSeq hu₀_m hv₀_m hV₀_m hH₀_m hx₀_m hy₀_m
      hOfx_m hOfy_m hOgxy_m hhEst_m hOgy_m t
  · rw [hu_eq t, hv_eq t, hV_eq t, hH_eq t, hx_eq t, hy_eq t]
    exact memLp_sbmaSeq hC_fy hC_gxy hlam hu₀_2 hv₀_2 hV₀_2 hH₀_2 hx₀_2 hy₀_2
      hOfx_2 hOfy_2 hOgxy_2 hhEst_2 hOgy_2 t

/-- Filtered stochastic bilevel oracle (`ass:5_proj`): unbiased first- and second-order oracles
`O_fx, O_fy, O_gy, O_gxy` with conditional variance `≤ σ ^ 2`, together with the randomized
Neumann inverse-Hessian estimator `h_est t ω = clmToFrobMat (neumannInvEst ...)` satisfying the
Lemma 14 bias bound `≤ √d' * lam⁻¹ * (1 - lam / C_gyy) ^ k` and second-moment bound `≤ C_5`. -/
def IsFilteredSbmaOracle {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    (P : Measure Ω) (ℱ : Filtration ℕ m)
    (gx_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d))
    (gy_f gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d'))
    (Gxy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Gyy_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d')))
    (x O_fx : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (y O_fy O_gy : ℕ → Ω → EuclideanSpace ℝ (Fin d'))
    (O_gxy : ℕ → Ω → FrobMat d d')
    (O_gyy : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d')))
    (p : ℕ → Ω → ℕ) (C_gyy lam σ C_5 : ℝ) (k : ℕ) : Prop :=
  0 ≤ σ ∧ 0 ≤ C_5 ∧ ∀ t : ℕ,
      let h_est : Ω → FrobMat d' d' :=
        fun ω ↦ clmToFrobMat (neumannInvEst C_gyy k (p t ω) (fun i ↦ O_gyy t i ω))
      MemLp (O_fx t) 2 P ∧ MemLp (O_fy t) 2 P ∧ MemLp (O_gy t) 2 P ∧
      MemLp (O_gxy t) 2 P ∧ MemLp h_est 2 P ∧
      (P[O_fx t | ℱ t] =ᵐ[P] fun ω ↦ gx_f (x t ω) (y t ω)) ∧
      (P[O_fy t | ℱ t] =ᵐ[P] fun ω ↦ gy_f (x t ω) (y t ω)) ∧
      (P[O_gy t | ℱ t] =ᵐ[P] fun ω ↦ gy (x t ω) (y t ω)) ∧
      (P[O_gxy t | ℱ t] =ᵐ[P] fun ω ↦ clmToFrobMat (Gxy (x t ω) (y t ω))) ∧
      (P[fun ω ↦ ‖O_fx t ω - gx_f (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
      (P[fun ω ↦ ‖O_fy t ω - gy_f (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
      (P[fun ω ↦ ‖O_gy t ω - gy (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
      (P[fun ω ↦ ‖O_gxy t ω - clmToFrobMat (Gxy (x t ω) (y t ω))‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
      (∀ᵐ ω ∂P, ‖P[h_est | ℱ t] ω - clmToFrobMat (Gyy_inv (x t ω) (y t ω))‖ ≤
        Real.sqrt d' * (lam⁻¹ * (1 - lam / C_gyy) ^ k)) ∧
      (P[fun ω ↦ ‖h_est ω - P[h_est | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ C_5)

/-- Characterization of `Papers.«arxiv-2104.14840».IsFilteredSbmaOracle`. -/
@[simp, grind =]
theorem isFilteredSbmaOracle_iff {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} {ℱ : Filtration ℕ m}
    {gx_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {gy_f gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {Gxy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Gyy_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {x O_fx : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y O_fy O_gy : ℕ → Ω → EuclideanSpace ℝ (Fin d')}
    {O_gxy : ℕ → Ω → FrobMat d d'}
    {O_gyy : ℕ → ℕ → Ω → (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {p : ℕ → Ω → ℕ} {C_gyy lam σ C_5 : ℝ} {k : ℕ} :
    IsFilteredSbmaOracle P ℱ gx_f gy_f gy Gxy Gyy_inv
      x O_fx y O_fy O_gy O_gxy O_gyy p C_gyy lam σ C_5 k ↔
      0 ≤ σ ∧ 0 ≤ C_5 ∧ ∀ t : ℕ,
          let h_est : Ω → FrobMat d' d' :=
            fun ω ↦ clmToFrobMat (neumannInvEst C_gyy k (p t ω) (fun i ↦ O_gyy t i ω))
          MemLp (O_fx t) 2 P ∧ MemLp (O_fy t) 2 P ∧ MemLp (O_gy t) 2 P ∧
          MemLp (O_gxy t) 2 P ∧ MemLp h_est 2 P ∧
          (P[O_fx t | ℱ t] =ᵐ[P] fun ω ↦ gx_f (x t ω) (y t ω)) ∧
          (P[O_fy t | ℱ t] =ᵐ[P] fun ω ↦ gy_f (x t ω) (y t ω)) ∧
          (P[O_gy t | ℱ t] =ᵐ[P] fun ω ↦ gy (x t ω) (y t ω)) ∧
          (P[O_gxy t | ℱ t] =ᵐ[P] fun ω ↦ clmToFrobMat (Gxy (x t ω) (y t ω))) ∧
          (P[fun ω ↦ ‖O_fx t ω - gx_f (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
          (P[fun ω ↦ ‖O_fy t ω - gy_f (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
          (P[fun ω ↦ ‖O_gy t ω - gy (x t ω) (y t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ σ ^ 2) ∧
          (P[fun ω ↦ ‖O_gxy t ω - clmToFrobMat (Gxy (x t ω) (y t ω))‖ ^ 2 | ℱ t] ≤ᵐ[P]
            fun _ ↦ σ ^ 2) ∧
          (∀ᵐ ω ∂P, ‖P[h_est | ℱ t] ω - clmToFrobMat (Gyy_inv (x t ω) (y t ω))‖ ≤
            Real.sqrt d' * (lam⁻¹ * (1 - lam / C_gyy) ^ k)) ∧
          (P[fun ω ↦ ‖h_est ω - P[h_est | ℱ t] ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ C_5) := Iff.rfl

end SbmaMeasAndOracle

/-! ### Lemma 16 (`lem:sbo_var_1_proj`): Hypergradient Approximation Decomposition -/

section LemmaSixteen

/-- Leading variance-decomposition weight `C₁ = 2` for `u` in Lemma 16 (`lem:sbo_var_1_proj`). -/
def sbmaCu : ℝ := 2

/-- Defining formula for `Papers.«arxiv-2104.14840».sbmaCu`. -/
theorem sbmaCu_def : sbmaCu = 2 := rfl

/-- Variance-decomposition weight `C₂ = 6 C_{fy}² / λ²` for `V` in Lemma 16
(`lem:sbo_var_1_proj`). -/
def sbmaCV (C_fy lam : ℝ) : ℝ := 6 * C_fy ^ 2 / lam ^ 2

/-- Defining formula for `Papers.«arxiv-2104.14840».sbmaCV`. -/
theorem sbmaCV_def (C_fy lam : ℝ) : sbmaCV C_fy lam = 6 * C_fy ^ 2 / lam ^ 2 := rfl

/-- Variance-decomposition weight `C₃ = 6 C_{gxy}² C_{fy}²` for `H` in Lemma 16. -/
def sbmaCH (C_fy C_gxy : ℝ) : ℝ := 6 * C_gxy ^ 2 * C_fy ^ 2

/-- Defining formula for `Papers.«arxiv-2104.14840».sbmaCH`. -/
theorem sbmaCH_def (C_fy C_gxy : ℝ) : sbmaCH C_fy C_gxy = 6 * C_gxy ^ 2 * C_fy ^ 2 := rfl

/-- Variance-decomposition weight `C₄ = 6 C_{gxy}² / λ²` for `v` in Lemma 16
(`lem:sbo_var_1_proj`). -/
def sbmaCv (C_gxy lam : ℝ) : ℝ := 6 * C_gxy ^ 2 / lam ^ 2

/-- Defining formula for `Papers.«arxiv-2104.14840».sbmaCv`. -/
theorem sbmaCv_def (C_gxy lam : ℝ) : sbmaCv C_gxy lam = 6 * C_gxy ^ 2 / lam ^ 2 := rfl

/-- Variance bound `C₅ = 2 d' (k² / C_{gyy}² + 1 / λ²)` for the Frobenius-norm randomized Neumann
estimator `h_est` around `G_{yy}⁻¹` (without the extraneous `γ²` factor of line 2204). -/
def sbmaC5 (d' : ℕ) (C_gyy lam : ℝ) (k : ℕ) : ℝ :=
  2 * (d' : ℝ) * ((k : ℝ) ^ 2 / C_gyy ^ 2 + 1 / lam ^ 2)

/-- Defining formula for `Papers.«arxiv-2104.14840».sbmaC5`. -/
theorem sbmaC5_def (d' : ℕ) (C_gyy lam : ℝ) (k : ℕ) :
    sbmaC5 d' C_gyy lam k = 2 * (d' : ℝ) * ((k : ℝ) ^ 2 / C_gyy ^ 2 + 1 / lam ^ 2) := rfl

/-- Nonnegativity of `sbmaCV`. -/
theorem sbmaCV_nonneg (C_fy lam : ℝ) : 0 ≤ sbmaCV C_fy lam := by rw [sbmaCV]; positivity

/-- Nonnegativity of `sbmaCH`. -/
theorem sbmaCH_nonneg (C_fy C_gxy : ℝ) : 0 ≤ sbmaCH C_fy C_gxy := by rw [sbmaCH]; positivity

/-- Nonnegativity of `sbmaCv`. -/
theorem sbmaCv_nonneg (C_gxy lam : ℝ) : 0 ≤ sbmaCv C_gxy lam := by rw [sbmaCv]; positivity

/-- Nonnegativity of `sbmaC5`. -/
theorem sbmaC5_nonneg (d' : ℕ) (C_gyy lam : ℝ) (k : ℕ) : 0 ≤ sbmaC5 d' C_gyy lam k := by
  rw [sbmaC5]; positivity

private lemma sbma_norm_sub_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma sbma_norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (by linarith [norm_add_le (a + b) c, norm_add_le a b] : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

/-- **Tight Lemma 16 (`lem:sbo_var_1_proj`, lines 2135–2148):** squared error of
`sbmaDir u v V H` around `bilevelHypergrad ... yStar x`. -/
theorem sbma_var_decomp_le {d d' : ℕ}
    {gx_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {gy_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {Gxy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Gyy Gyy_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {yStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d')}
    {C_fy C_gxy lam C_gyy : ℝ} (hlam : 0 < lam)
    (hGyy_loew : ∀ x y, IsLoewnerBounds (Gyy x y) lam C_gyy)
    (hGyy_right : ∀ x y, (Gyy x y).comp (Gyy_inv x y) = 1)
    (hC_gxy : ∀ x y, ‖Gxy x y‖ ≤ C_gxy)
    {u : EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d')}
    {V : FrobMat d d'} {H : FrobMat d' d'}
    (hv : ‖v‖ ≤ C_fy) (hH : ‖frobMatToCLM H‖ ≤ 1 / lam) (x : EuclideanSpace ℝ (Fin d)) :
    ‖sbmaDir u v V H - bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x‖ ^ 2 ≤
      sbmaCu * ‖u - gx_f x (yStar x)‖ ^ 2 +
        sbmaCV C_fy lam * ‖V - clmToFrobMat (Gxy x (yStar x))‖ ^ 2 +
        sbmaCH C_fy C_gxy * ‖H - clmToFrobMat (Gyy_inv x (yStar x))‖ ^ 2 +
        sbmaCv C_gxy lam * ‖v - gy_f x (yStar x)‖ ^ 2 := by
  set Vop := frobMatToCLM V; set Hop := frobMatToCLM H
  set Mstar := Gxy x (yStar x); set Hstar := Gyy_inv x (yStar x)
  have hC_gxy_nn : 0 ≤ C_gxy := (norm_nonneg Mstar).trans (hC_gxy x (yStar x))
  have hHstar_bd : ‖Hstar‖ ≤ lam⁻¹ :=
    opNorm_inv_le_of_isLoewnerBounds (hGyy_loew x (yStar x)) hlam (hGyy_right x (yStar x))
  have hrew : sbmaDir u v V H - bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x =
      (u - gx_f x (yStar x)) - ((Vop - Mstar) (Hop v) + Mstar ((Hop - Hstar) v) +
          Mstar (Hstar (v - gy_f x (yStar x)))) := by
    simp only [sbmaDir_def, bilevelHypergrad_def, bilevelApproxGrad_def,
      sub_apply, map_sub, Vop, Hop, Mstar, Hstar]; abel
  have ht1 : ‖(Vop - Mstar) (Hop v)‖ ^ 2 ≤ (C_fy ^ 2 / lam ^ 2) * ‖V - clmToFrobMat Mstar‖ ^ 2 := by
    have hV_diff : ‖Vop - Mstar‖ ≤ ‖V - clmToFrobMat Mstar‖ := by
      rw [show Vop - Mstar = frobMatToCLM (V - clmToFrobMat Mstar) by
        rw [map_sub, frobMatToCLM_clmToFrobMat]]
      exact opNorm_frobMatToCLM_le _
    have hn : ‖(Vop - Mstar) (Hop v)‖ ≤ (C_fy / lam) * ‖V - clmToFrobMat Mstar‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans <| (mul_le_mul hV_diff
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hH hv (norm_nonneg v) (by positivity)))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    simpa only [mul_pow, div_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have ht2 : ‖Mstar ((Hop - Hstar) v)‖ ^ 2 ≤
      (C_gxy ^ 2 * C_fy ^ 2) * ‖H - clmToFrobMat Hstar‖ ^ 2 := by
    have hH_diff : ‖Hop - Hstar‖ ≤ ‖H - clmToFrobMat Hstar‖ := by
      rw [show Hop - Hstar = frobMatToCLM (H - clmToFrobMat Hstar) by
        rw [map_sub, frobMatToCLM_clmToFrobMat]]
      exact opNorm_frobMatToCLM_le _
    have hn : ‖Mstar ((Hop - Hstar) v)‖ ≤ (C_gxy * C_fy) * ‖H - clmToFrobMat Hstar‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans <| (mul_le_mul (hC_gxy x (yStar x))
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hH_diff hv (norm_nonneg v) (norm_nonneg _)))
        (norm_nonneg _) hC_gxy_nn).trans_eq (by ring)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have ht3 : ‖Mstar (Hstar (v - gy_f x (yStar x)))‖ ^ 2 ≤
      (C_gxy ^ 2 / lam ^ 2) * ‖v - gy_f x (yStar x)‖ ^ 2 := by
    have hn : ‖Mstar (Hstar (v - gy_f x (yStar x)))‖ ≤ (C_gxy / lam) * ‖v - gy_f x (yStar x)‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans <| (mul_le_mul (hC_gxy x (yStar x))
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hHstar_bd (norm_nonneg _)))
        (norm_nonneg _) hC_gxy_nn).trans_eq (by ring)
    simpa only [mul_pow, div_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have h1 := sbma_norm_sub_sq_le_two (u - gx_f x (yStar x))
    ((Vop - Mstar) (Hop v) + Mstar ((Hop - Hstar) v) + Mstar (Hstar (v - gy_f x (yStar x))))
  have h2 := sbma_norm_add_three_sq_le ((Vop - Mstar) (Hop v))
    (Mstar ((Hop - Hstar) v)) (Mstar (Hstar (v - gy_f x (yStar x))))
  rw [hrew, sbmaCu, sbmaCV, sbmaCH, sbmaCv]
  linarith [show 6 * (C_fy ^ 2 / lam ^ 2 * ‖V - clmToFrobMat Mstar‖ ^ 2) =
      6 * C_fy ^ 2 / lam ^ 2 * ‖V - clmToFrobMat Mstar‖ ^ 2 by ring,
    show 6 * (C_gxy ^ 2 * C_fy ^ 2 * ‖H - clmToFrobMat Hstar‖ ^ 2) =
      6 * C_gxy ^ 2 * C_fy ^ 2 * ‖H - clmToFrobMat Hstar‖ ^ 2 by ring,
    show 6 * (C_gxy ^ 2 / lam ^ 2 * ‖v - gy_f x (yStar x)‖ ^ 2) =
      6 * C_gxy ^ 2 / lam ^ 2 * ‖v - gy_f x (yStar x)‖ ^ 2 by ring]

/-- **Lemma 16 (`lem:sbo_var_1_proj`, lines 2105–2107) with `2 * C_0 * ‖y - yStar x‖ ^ 2`
and outer factor `2`.** -/
theorem sbma_var_decomp_paper_le {d d' : ℕ}
    {gx_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {gy_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {Gxy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Gyy Gyy_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {yStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d')}
    {L_fx L_fy L_gxy L_gyy C_fy C_gxy lam C_gyy : ℝ} (hlam : 0 < lam)
    (hGyy_loew : ∀ x y, IsLoewnerBounds (Gyy x y) lam C_gyy)
    (hGyy_right : ∀ x y, (Gyy x y).comp (Gyy_inv x y) = 1)
    (hC_gxy : ∀ x y, ‖Gxy x y‖ ≤ C_gxy)
    {u : EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d')}
    {V : FrobMat d d'} {H : FrobMat d' d'}
    (hv : ‖v‖ ≤ C_fy) (hH : ‖frobMatToCLM H‖ ≤ 1 / lam)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d')) :
    ‖sbmaDir u v V H - bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x‖ ^ 2 ≤
      2 * bilevelC0 L_fx L_fy L_gxy L_gyy C_fy C_gxy lam * ‖y - yStar x‖ ^ 2 +
        2 * sbmaCu * ‖u - gx_f x (yStar x)‖ ^ 2 +
        2 * sbmaCV C_fy lam * ‖V - clmToFrobMat (Gxy x (yStar x))‖ ^ 2 +
        2 * sbmaCH C_fy C_gxy * ‖H - clmToFrobMat (Gyy_inv x (yStar x))‖ ^ 2 +
        2 * sbmaCv C_gxy lam * ‖v - gy_f x (yStar x)‖ ^ 2 := by
  have htight := sbma_var_decomp_le (u := u) (V := V) (yStar := yStar)
    (gx_f := gx_f) (gy_f := gy_f) hlam hGyy_loew hGyy_right hC_gxy hv hH x
  linarith [sq_nonneg (‖sbmaDir u v V H - bilevelHypergrad gx_f gy_f Gxy Gyy_inv yStar x‖),
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (bilevelC0_nonneg L_fx L_fy L_gxy L_gyy
      C_fy C_gxy lam)) (sq_nonneg ‖y - yStar x‖)]

/-- Frobenius-norm second-moment bound `E‖h_est - E[h_est | ℱ t]‖ ^ 2 ≤ sbmaC5 d' C_gyy lam k`
for the randomized Neumann estimator when `0 ≤ O_gyy i ⪯ C_gyy I` and `p < k` a.s. -/
theorem integral_clmToFrobMat_neumannInvEst_sub_sq_le {Ω : Type*} {m : MeasurableSpace Ω} {d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {t : ℕ}
    {Gyy Gyy_inv : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d')}
    {lam C_gyy : ℝ} {k : ℕ}
    {O_gyy : ℕ → Ω → (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {p : Ω → ℕ} (hlam : 0 < lam) (hlamC : lam ≤ C_gyy)
    (hGyy : IsLoewnerBounds Gyy lam C_gyy) (hinv : Gyy.comp Gyy_inv = 1)
    (hbd : ∀ᵐ ω ∂P, ∀ i < k, IsLoewnerBounds (O_gyy i ω) 0 C_gyy)
    (hp : ∀ᵐ ω ∂P, p ω ≤ k)
    (hh_L2 : MemLp (fun ω ↦ clmToFrobMat (neumannInvEst C_gyy k (p ω) (fun i ↦ O_gyy i ω))) 2 P) :
    let h_est : Ω → FrobMat d' d' :=
      fun ω ↦ clmToFrobMat (neumannInvEst C_gyy k (p ω) (fun i ↦ O_gyy i ω))
    ∫ ω, ‖h_est ω - P[h_est | ℱ t] ω‖ ^ 2 ∂P ≤ sbmaC5 d' C_gyy lam k := by
  intro h_est
  have hC_pos : 0 < C_gyy := hlam.trans_le hlamC
  have horth := integral_sq_add_smul_eq (ℱ := ℱ) (t := t) (c := (1 : ℝ))
    (A := fun ω ↦ P[h_est | ℱ t] ω - clmToFrobMat Gyy_inv) (O := h_est) (g := P[h_est | ℱ t])
    (stronglyMeasurable_condExp.sub stronglyMeasurable_const)
    ((hh_L2.condExp one_le_two).sub (memLp_const _))
    stronglyMeasurable_condExp (hh_L2.condExp one_le_two) hh_L2 (EventuallyEq.of_eq rfl)
  simp_rw [fun ω ↦ show (P[h_est | ℱ t] ω - clmToFrobMat Gyy_inv) +
      (1 : ℝ) • (h_est ω - P[h_est | ℱ t] ω) = h_est ω - clmToFrobMat Gyy_inv by
    rw [one_smul]; abel] at horth
  have hle_const : ∫ ω, ‖h_est ω - clmToFrobMat Gyy_inv‖ ^ 2 ∂P ≤ sbmaC5 d' C_gyy lam k := by
    have hae : (fun ω ↦ ‖h_est ω - clmToFrobMat Gyy_inv‖ ^ 2) ≤ᵐ[P]
        fun _ ↦ sbmaC5 d' C_gyy lam k := by
      filter_upwards [hbd, hp] with ω hω hpω
      have hop := opNorm_inv_sub_neumannInvEst_le (k := k) hGyy hlam hinv hC_pos
        fun i hi ↦ hω i (hi.trans_le hpω)
      have hfrob : ‖h_est ω - clmToFrobMat Gyy_inv‖ ≤ Real.sqrt d' * (lam⁻¹ + (k : ℝ) / C_gyy) := by
        rw [← map_sub, ← neg_sub, map_neg, norm_neg]
        exact (norm_clmToFrobMat_le _).trans (mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg d'))
      have hsq1 : ‖h_est ω - clmToFrobMat Gyy_inv‖ ^ 2 ≤ (d' : ℝ) * (lam⁻¹ + (k : ℝ) / C_gyy) ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hfrob 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d')])
      have hsq2 : (lam⁻¹ + (k : ℝ) / C_gyy) ^ 2 ≤ 2 * ((k : ℝ) ^ 2 / C_gyy ^ 2 + 1 / lam ^ 2) := by
        have hid : 2 * ((k : ℝ) ^ 2 / C_gyy ^ 2 + 1 / lam ^ 2) - (lam⁻¹ + (k : ℝ) / C_gyy) ^ 2 =
            (lam⁻¹ - (k : ℝ) / C_gyy) ^ 2 := by field_simp [hlam.ne', hC_pos.ne']; ring
        linarith [sq_nonneg (lam⁻¹ - (k : ℝ) / C_gyy)]
      rw [sbmaC5]
      calc ‖h_est ω - clmToFrobMat Gyy_inv‖ ^ 2 ≤ (d' : ℝ) * (lam⁻¹ + (k : ℝ) / C_gyy) ^ 2 := hsq1
        _ ≤ (d' : ℝ) * (2 * ((k : ℝ) ^ 2 / C_gyy ^ 2 + 1 / lam ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq2 (Nat.cast_nonneg d')
        _ = 2 * (d' : ℝ) * ((k : ℝ) ^ 2 / C_gyy ^ 2 + 1 / lam ^ 2) := by ring
    have hm := integral_mono_ae ((hh_L2.sub (memLp_const _)).integrable_norm_pow (by norm_num))
      (integrable_const _) hae
    rwa [integral_const, probReal_univ, one_smul] at hm
  linarith [show 0 ≤ ∫ ω, ‖P[h_est | ℱ t] ω - clmToFrobMat Gyy_inv‖ ^ 2 ∂P from
    integral_nonneg fun _ ↦ sq_nonneg _]

end LemmaSixteen

/-! ### Unified Projected-SEMA Recursion and Four Variance Bounds -/

section ProjectedSema

private lemma proj_sema_scalar_bounds {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2) :
    (1 + γ) * ((1 + γ / 2) * (1 - γ) ^ 2) ≤ 1 - γ / 2 ∧
    (1 + γ) * ((1 + (γ / 2)⁻¹) * γ ^ 2) ≤ 4 * γ ∧
    (1 + γ) * γ ^ 2 ≤ 2 * γ ^ 2 ∧
    (1 + γ⁻¹) * (1 - γ) ^ 2 ≤ 2 / γ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hdiff : (1 - γ / 2) - (1 + γ) * ((1 + γ / 2) * (1 - γ) ^ 2) =
        (γ ^ 2 / 2) * (3 - γ - γ ^ 2) := by ring
    linarith [mul_nonneg (by positivity : 0 ≤ γ ^ 2 / 2)
      (by nlinarith [sq_nonneg γ] : 0 ≤ 3 - γ - γ ^ 2)]
  · have heq : (1 + γ) * ((1 + (γ / 2)⁻¹) * γ ^ 2) = (1 + γ) * (γ ^ 2 + 2 * γ) := by
      have hinv : (γ / 2)⁻¹ * γ ^ 2 = 2 * γ := by field_simp [hγ_pos.ne']
      calc (1 + γ) * ((1 + (γ / 2)⁻¹) * γ ^ 2) = (1 + γ) * (γ ^ 2 + (γ / 2)⁻¹ * γ ^ 2) := by ring
        _ = (1 + γ) * (γ ^ 2 + 2 * γ) := by rw [hinv]
    rw [heq]; nlinarith [sq_nonneg γ]
  · nlinarith [sq_nonneg γ]
  · rw [le_div_iff₀ hγ_pos]
    rw [show (1 + γ⁻¹) * (1 - γ) ^ 2 * γ = (γ + 1) * (1 - γ) ^ 2 by field_simp [hγ_pos.ne']]
    nlinarith [sq_nonneg γ, sq_nonneg (1 - γ)]

/-- **Unified Projected-SEMA one-step variance recursion** on any real Hilbert space `K` and
nonempty closed convex set `C ⊆ K` (`0 < γ ≤ 1 / 2`). -/
theorem integral_proj_sema_step_le {Ω K : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {t : ℕ}
    {C : Set K} (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    {γ V : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2) (hV : 0 ≤ V)
    {Z_curr Z_next O_curr B_curr g_prev g_curr : Ω → K}
    (hg_prev_mem : ∀ ω, g_prev ω ∈ C) (hg_curr_mem : ∀ ω, g_curr ω ∈ C)
    (hZ_curr_meas : StronglyMeasurable[ℱ t] Z_curr) (hB_meas : StronglyMeasurable[ℱ t] B_curr)
    (hg_prev_meas : StronglyMeasurable[ℱ t] g_prev) (hg_curr_meas : StronglyMeasurable[ℱ t] g_curr)
    (hZ_curr_2 : MemLp Z_curr 2 P) (hO_2 : MemLp O_curr 2 P)
    (hB_2 : MemLp B_curr 2 P) (hg_prev_2 : MemLp g_prev 2 P) (hg_curr_2 : MemLp g_curr 2 P)
    (hO_cond : P[O_curr | ℱ t] =ᵐ[P] B_curr) (hO_var : ∫ ω, ‖O_curr ω - B_curr ω‖ ^ 2 ∂P ≤ V)
    (hZ_next : Z_next =ᵐ[P] fun ω ↦ Optimization.metricProj C ((1 - γ) • Z_curr ω + γ • O_curr ω)) :
    ∫ ω, ‖Z_next ω - g_curr ω‖ ^ 2 ∂P ≤ (1 - γ / 2) * ∫ ω, ‖Z_curr ω - g_prev ω‖ ^ 2 ∂P +
        4 * γ * ∫ ω, ‖B_curr ω - g_curr ω‖ ^ 2 ∂P +
        2 * γ ^ 2 * V + (2 / γ) * ∫ ω, ‖g_curr ω - g_prev ω‖ ^ 2 ∂P := by
  let e : Ω → K := fun ω ↦ (1 - γ) • (g_curr ω - g_prev ω)
  let D : Ω → K := fun ω ↦ Z_curr ω - g_prev ω
  let R : Ω → K := fun ω ↦ B_curr ω - g_curr ω
  let A : Ω → K := fun ω ↦ (1 - γ) • D ω + γ • R ω
  have he_2 : MemLp e 2 P := (hg_curr_2.sub hg_prev_2).const_smul (1 - γ)
  have hD_2 : MemLp D 2 P := hZ_curr_2.sub hg_prev_2
  have hR_2 : MemLp R 2 P := hB_2.sub hg_curr_2
  have hA_2 : MemLp A 2 P := (hD_2.const_smul (1 - γ)).add (hR_2.const_smul γ)
  have hA_meas : StronglyMeasurable[ℱ t] A :=
    ((hZ_curr_meas.sub hg_prev_meas).const_smul (1 - γ)).add
      ((hB_meas.sub hg_curr_meas).const_smul γ)
  have hZ_next_2 : MemLp Z_next 2 P :=
    (memLp_sbma_metricProj C ((hZ_curr_2.const_smul (1 - γ)).add (hO_2.const_smul γ))).ae_eq
      hZ_next.symm
  have hstep1 : ∫ ω, ‖Z_next ω - g_curr ω + e ω‖ ^ 2 ∂P ≤
      (1 + γ / 2) * (1 - γ) ^ 2 * ∫ ω, ‖D ω‖ ^ 2 ∂P +
        (1 + (γ / 2)⁻¹) * γ ^ 2 * ∫ ω, ‖R ω‖ ^ 2 ∂P + γ ^ 2 * V := by
    have hae : (fun ω ↦ ‖Z_next ω - g_curr ω + e ω‖ ^ 2) ≤ᵐ[P]
        fun ω ↦ ‖A ω + γ • (O_curr ω - B_curr ω)‖ ^ 2 := by
      filter_upwards [hZ_next] with ω hω
      have hconv_mem : g_curr ω - e ω ∈ C := by
        rw [show g_curr ω - e ω = (1 - γ) • g_prev ω + γ • g_curr ω by dsimp only [e]; module]
        exact hC_conv (hg_prev_mem ω) (hg_curr_mem ω) (by linarith) hγ_pos.le (by ring)
      set z : K := (1 - γ) • Z_curr ω + γ • O_curr ω
      set p : K := Optimization.metricProj C z
      set y : K := g_curr ω - e ω
      have hvi : ⟪z - p, y - p⟫_ℝ ≤ 0 :=
        Optimization.inner_sub_metricProj_le_zero hC_ne hC_cl hC_conv z hconv_mem
      have hsq : ‖z - y‖ ^ 2 = ‖z - p‖ ^ 2 + 2 * ⟪z - p, p - y⟫_ℝ + ‖p - y‖ ^ 2 := by
        rw [show z - y = (z - p) + (p - y) by abel, norm_add_sq_real]
      have hneg : ⟪z - p, p - y⟫_ℝ = -⟪z - p, y - p⟫_ℝ := by
        rw [show p - y = -(y - p) by abel, inner_neg_right]
      have hle : ‖p - y‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by nlinarith [sq_nonneg ‖z - p‖]
      have hpy : Z_next ω - g_curr ω + e ω = p - y := by rw [hω]; dsimp only [p, y]; abel
      have hzy : z - y = A ω + γ • (O_curr ω - B_curr ω) := by
        dsimp only [z, y, A, D, R, e]; module
      rwa [hpy, ← hzy]
    have hm := integral_mono_ae
      (((hZ_next_2.sub hg_curr_2).add he_2).integrable_norm_pow (by norm_num))
      ((hA_2.add ((hO_2.sub hB_2).const_smul γ)).integrable_norm_pow (by norm_num)) hae
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hm
    rw [integral_sq_add_smul_eq hA_meas hA_2 hB_meas hB_2 hO_2 hO_cond] at hm
    have hy := integral_sq_add_young_le (half_pos hγ_pos)
      (hD_2.const_smul (1 - γ)) (hR_2.const_smul γ)
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hy
    rw [integral_const_mul, integral_const_mul] at hy
    nlinarith [mul_le_mul_of_nonneg_left hO_var (sq_nonneg γ)]
  have hy2 := integral_sq_add_young_le hγ_pos ((hZ_next_2.sub hg_curr_2).add he_2) he_2.neg
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, norm_neg, add_neg_cancel_right] at hy2
  have he_int : ∫ ω, ‖e ω‖ ^ 2 ∂P = (1 - γ) ^ 2 * ∫ ω, ‖g_curr ω - g_prev ω‖ ^ 2 ∂P := by
    rw [show (fun ω ↦ ‖e ω‖ ^ 2) = fun ω ↦ (1 - γ) ^ 2 * ‖g_curr ω - g_prev ω‖ ^ 2 from
      funext fun ω ↦ by dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs],
      integral_const_mul]
  obtain ⟨hc1, hc2, hc3, hc4⟩ := proj_sema_scalar_bounds hγ_pos hγ_le
  have hD_nn : 0 ≤ ∫ ω, ‖D ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hR_nn : 0 ≤ ∫ ω, ‖R ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hg_nn : 0 ≤ ∫ ω, ‖g_curr ω - g_prev ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [he_int] at hy2
  have hmul1 := mul_le_mul_of_nonneg_left hstep1 (by linarith : 0 ≤ 1 + γ)
  nlinarith [mul_le_mul_of_nonneg_right hc1 hD_nn, mul_le_mul_of_nonneg_right hc2 hR_nn,
    mul_le_mul_of_nonneg_right hc3 hV, mul_le_mul_of_nonneg_right hc4 hg_nn]

private lemma memLp_lip_pair {Ω E H K : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup H] [NormedAddCommGroup K]
    {P : Measure Ω} [IsFiniteMeasure P] {g : E → H → K} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x₁ x₂ y₁ y₂, ‖g x₁ y₁ - g x₂ y₂‖ ^ 2 ≤ L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {x : Ω → E} {y : Ω → H} (hx : MemLp x 2 P) (hy : MemLp y 2 P) :
    MemLp (fun ω ↦ g (x ω) (y ω)) 2 P := by
  refine memLp_uncurry_of_lipschitz hL (fun x₁ x₂ y ↦ ?_) (fun x y₁ y₂ ↦ ?_) hx hy
  · have hsq := hlip x₁ x₂ y y; rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    nlinarith [norm_nonneg (g x₁ y - g x₂ y), mul_nonneg hL (norm_nonneg (x₁ - x₂))]
  · have hsq := hlip x x y₁ y₂; rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
    nlinarith [norm_nonneg (g x y₁ - g x y₂), mul_nonneg hL (norm_nonneg (y₁ - y₂))]

private lemma cont_lip_pair {E H K : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup H] [NormedAddCommGroup K]
    {g : E → H → K} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x₁ x₂ y₁ y₂, ‖g x₁ y₁ - g x₂ y₂‖ ^ 2 ≤ L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :
    Continuous (Function.uncurry g) := by
  refine continuous_uncurry_of_lipschitz hL (fun x₁ x₂ y ↦ ?_) (fun x y₁ y₂ ↦ ?_)
  · have hsq := hlip x₁ x₂ y y; rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    nlinarith [norm_nonneg (g x₁ y - g x₂ y), mul_nonneg hL (norm_nonneg (x₁ - x₂))]
  · have hsq := hlip x x y₁ y₂; rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
    nlinarith [norm_nonneg (g x y₁ - g x y₂), mul_nonneg hL (norm_nonneg (y₁ - y₂))]

private lemma memLp_lip_unary {Ω E H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup H] {P : Measure Ω} [IsFiniteMeasure P]
    {f : E → H} {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x₁ x₂, ‖f x₁ - f x₂‖ ≤ L * ‖x₁ - x₂‖)
    {x : Ω → E} (hx : MemLp x 2 P) : MemLp (fun ω ↦ f (x ω)) 2 P := by
  have hcont : Continuous f := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun a b ↦ by
    simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using hlip a b).continuous
  refine ((memLp_const ‖f 0‖).add (hx.norm.const_mul L)).mono'
    (hcont.comp_aestronglyMeasurable hx.aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
  have h0 := hlip (x ω) 0; rw [sub_zero] at h0
  change ‖f (x ω)‖ ≤ ‖f 0‖ + L * ‖x ω‖
  linarith [norm_le_insert' (f (x ω)) (f 0)]

private lemma integral_lip_y_yStar_sq_le {Ω E H K : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup H] [NormedAddCommGroup K]
    {P : Measure Ω} {G : E → H → K} {yStar : E → H} {L : ℝ}
    (hlip : ∀ x₁ x₂ y₁ y₂, ‖G x₁ y₁ - G x₂ y₂‖ ^ 2 ≤ L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    {x y : Ω → E × H}
    (hyc : MemLp (fun ω ↦ (y ω).2) 2 P) (hyS : MemLp (fun ω ↦ yStar (x ω).1) 2 P)
    (hBc : MemLp (fun ω ↦ G (x ω).1 (y ω).2) 2 P)
    (hgc : MemLp (fun ω ↦ G (x ω).1 (yStar (x ω).1)) 2 P) :
    ∫ ω, ‖G (x ω).1 (y ω).2 - G (x ω).1 (yStar (x ω).1)‖ ^ 2 ∂P ≤
      L ^ 2 * ∫ ω, ‖(y ω).2 - yStar (x ω).1‖ ^ 2 ∂P := by
  have hm := integral_mono ((hBc.sub hgc).integrable_norm_pow (by norm_num))
    (((hyc.sub hyS).integrable_norm_pow (by norm_num)).const_mul (L ^ 2)) fun ω ↦ by
      have h1 := hlip (x ω).1 (x ω).1 (y ω).2 (yStar (x ω).1)
      rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at h1; exact h1
  rwa [integral_const_mul] at hm

private lemma integral_lip_yStar_step_sq_le {Ω E H K : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup H] [NormedAddCommGroup K]
    {P : Measure Ω} {G : E → H → K} {yStar : E → H} {L L_y : ℝ}
    (hlip : ∀ x₁ x₂ y₁ y₂, ‖G x₁ y₁ - G x₂ y₂‖ ^ 2 ≤ L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hLy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    {x_prev x_curr : Ω → E} (hx_prev : MemLp x_prev 2 P) (hx_curr : MemLp x_curr 2 P)
    (hgp : MemLp (fun ω ↦ G (x_prev ω) (yStar (x_prev ω))) 2 P)
    (hgc : MemLp (fun ω ↦ G (x_curr ω) (yStar (x_curr ω))) 2 P) :
    ∫ ω, ‖G (x_curr ω) (yStar (x_curr ω)) - G (x_prev ω) (yStar (x_prev ω))‖ ^ 2 ∂P ≤
      L ^ 2 * (1 + L_y ^ 2) * ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P := by
  have hm := integral_mono ((hgc.sub hgp).integrable_norm_pow (by norm_num))
    (((hx_curr.sub hx_prev).integrable_norm_pow (by norm_num)).const_mul (L ^ 2 * (1 + L_y ^ 2)))
    fun ω ↦ by
      simp only [Pi.sub_apply]
      have h1 := hlip (x_curr ω) (x_prev ω) (yStar (x_curr ω)) (yStar (x_prev ω))
      have h2 : ‖yStar (x_curr ω) - yStar (x_prev ω)‖ ^ 2 ≤
          L_y ^ 2 * ‖x_curr ω - x_prev ω‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hLy _ _) 2
      nlinarith [sq_nonneg L]
  simp only [Pi.sub_apply] at hm
  rwa [integral_const_mul] at hm

private lemma integral_sbma_lip_sema_step_le {Ω E H K : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {t : ℕ}
    {C : Set K} (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C)
    {γ L L_y σ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2) (hL : 0 ≤ L) (hL_y : 0 ≤ L_y)
    {G : E → H → K} {yStar : E → H} (hG_mem : ∀ x y, G x y ∈ C)
    (hlip : ∀ x₁ x₂ y₁ y₂, ‖G x₁ y₁ - G x₂ y₂‖ ^ 2 ≤ L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hLy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    {x_prev x_curr : Ω → E} {y_curr : Ω → H} {Z_curr Z_next O_curr : Ω → K}
    (hx_prev_m : StronglyMeasurable[ℱ t] x_prev) (hx_curr_m : StronglyMeasurable[ℱ t] x_curr)
    (hZ_curr_m : StronglyMeasurable[ℱ t] Z_curr) (hy_curr_m : StronglyMeasurable[ℱ t] y_curr)
    (hx_prev_2 : MemLp x_prev 2 P) (hx_curr_2 : MemLp x_curr 2 P)
    (hZ_curr_2 : MemLp Z_curr 2 P) (hy_curr_2 : MemLp y_curr 2 P) (hO_2 : MemLp O_curr 2 P)
    (hO_cond : P[O_curr | ℱ t] =ᵐ[P] fun ω ↦ G (x_curr ω) (y_curr ω))
    (hO_var : ∫ ω, ‖O_curr ω - G (x_curr ω) (y_curr ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hZ_next : Z_next =ᵐ[P] fun ω ↦ Optimization.metricProj C ((1 - γ) • Z_curr ω + γ • O_curr ω)) :
    ∫ ω, ‖Z_next ω - G (x_curr ω) (yStar (x_curr ω))‖ ^ 2 ∂P ≤
      (1 - γ / 2) * ∫ ω, ‖Z_curr ω - G (x_prev ω) (yStar (x_prev ω))‖ ^ 2 ∂P +
        4 * γ * L ^ 2 * ∫ ω, ‖y_curr ω - yStar (x_curr ω)‖ ^ 2 ∂P +
        2 * γ ^ 2 * σ ^ 2 +
        (2 * L ^ 2 * (1 + L_y ^ 2) / γ) * ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P := by
  have hcont_yS : Continuous yStar := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_y)
    fun a b ↦ by simpa only [dist_eq_norm, Real.coe_toNNReal L_y hL_y] using hLy a b).continuous
  have hcont_G := cont_lip_pair hL hlip
  have hyS_curr_2 := memLp_lip_unary hL_y hLy hx_curr_2
  have hB_2 := memLp_lip_pair hL hlip hx_curr_2 hy_curr_2
  have hgp_2 := memLp_lip_pair hL hlip hx_prev_2 (memLp_lip_unary hL_y hLy hx_prev_2)
  have hgc_2 := memLp_lip_pair hL hlip hx_curr_2 hyS_curr_2
  have hstep := integral_proj_sema_step_le (B_curr := fun ω ↦ G (x_curr ω) (y_curr ω))
    (g_prev := fun ω ↦ G (x_prev ω) (yStar (x_prev ω)))
    (g_curr := fun ω ↦ G (x_curr ω) (yStar (x_curr ω)))
    hC_ne hC_cl hC_conv hγ_pos hγ_le (sq_nonneg σ) (fun ω ↦ hG_mem _ _) (fun ω ↦ hG_mem _ _)
    hZ_curr_m (hcont_G.comp_stronglyMeasurable (hx_curr_m.prodMk hy_curr_m))
    (hcont_G.comp_stronglyMeasurable
      (hx_prev_m.prodMk (hcont_yS.comp_stronglyMeasurable hx_prev_m)))
    (hcont_G.comp_stronglyMeasurable
      (hx_curr_m.prodMk (hcont_yS.comp_stronglyMeasurable hx_curr_m)))
    hZ_curr_2 hO_2 hB_2 hgp_2 hgc_2 hO_cond hO_var hZ_next
  have hB_bd := integral_lip_y_yStar_sq_le hlip (x := fun ω ↦ (x_curr ω, y_curr ω))
    (y := fun ω ↦ (x_curr ω, y_curr ω)) hy_curr_2 hyS_curr_2 hB_2 hgc_2
  have hg_bd := integral_lip_yStar_step_sq_le hlip hLy hx_prev_2 hx_curr_2 hgp_2 hgc_2
  have h1 := mul_le_mul_of_nonneg_left hB_bd (by positivity : 0 ≤ 4 * γ)
  have h2 := mul_le_mul_of_nonneg_left hg_bd (by positivity : 0 ≤ 2 / γ)
  nlinarith [show 4 * γ * (L ^ 2 * ∫ ω, ‖y_curr ω - yStar (x_curr ω)‖ ^ 2 ∂P) =
      4 * γ * L ^ 2 * ∫ ω, ‖y_curr ω - yStar (x_curr ω)‖ ^ 2 ∂P by ring,
    show 2 / γ * (L ^ 2 * (1 + L_y ^ 2) * ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P) =
      2 * L ^ 2 * (1 + L_y ^ 2) / γ * ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P by ring]

/-- One-step expectation recursion for `u` (lines 2266–2273) via `integral_proj_sema_step_le`. -/
theorem integral_sbma_u_step_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {t : ℕ}
    {γ L_fx L_y σ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2) (hL_fx : 0 ≤ L_fx) (hL_y : 0 ≤ L_y)
    {gx_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d)}
    {yStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d')}
    (hlip_fx : ∀ x₁ x₂ y₁ y₂,
      ‖gx_f x₁ y₁ - gx_f x₂ y₂‖ ^ 2 ≤ L_fx ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hLy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    {x_prev x_curr u_curr u_next O_fx : Ω → EuclideanSpace ℝ (Fin d)}
    {y_curr : Ω → EuclideanSpace ℝ (Fin d')}
    (hx_prev_m : StronglyMeasurable[ℱ t] x_prev) (hx_curr_m : StronglyMeasurable[ℱ t] x_curr)
    (hu_curr_m : StronglyMeasurable[ℱ t] u_curr) (hy_curr_m : StronglyMeasurable[ℱ t] y_curr)
    (hx_prev_2 : MemLp x_prev 2 P) (hx_curr_2 : MemLp x_curr 2 P)
    (hu_curr_2 : MemLp u_curr 2 P) (hy_curr_2 : MemLp y_curr 2 P) (hOfx_2 : MemLp O_fx 2 P)
    (hOfx_cond : P[O_fx | ℱ t] =ᵐ[P] fun ω ↦ gx_f (x_curr ω) (y_curr ω))
    (hOfx_var : ∫ ω, ‖O_fx ω - gx_f (x_curr ω) (y_curr ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hu_next : u_next =ᵐ[P] fun ω ↦ (1 - γ) • u_curr ω + γ • O_fx ω) :
    ∫ ω, ‖u_next ω - gx_f (x_curr ω) (yStar (x_curr ω))‖ ^ 2 ∂P ≤
      (1 - γ / 2) * ∫ ω, ‖u_curr ω - gx_f (x_prev ω) (yStar (x_prev ω))‖ ^ 2 ∂P +
        4 * γ * L_fx ^ 2 * ∫ ω, ‖y_curr ω - yStar (x_curr ω)‖ ^ 2 ∂P +
        2 * γ ^ 2 * σ ^ 2 +
        (2 * L_fx ^ 2 * (1 + L_y ^ 2) / γ) * ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P :=
  integral_sbma_lip_sema_step_le Set.univ_nonempty isClosed_univ convex_univ hγ_pos hγ_le hL_fx
    hL_y (fun _ _ ↦ Set.mem_univ _) hlip_fx hLy hx_prev_m hx_curr_m hu_curr_m hy_curr_m
    hx_prev_2 hx_curr_2 hu_curr_2 hy_curr_2 hOfx_2 hOfx_cond hOfx_var
    (by
      filter_upwards [hu_next] with ω hω
      rw [hω, Optimization.metricProj_eq_self (Set.mem_univ _)])

/-- One-step expectation recursion for projected `v` (line 2281). -/
theorem integral_sbma_v_step_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {t : ℕ}
    {γ C_fy L_fy L_y σ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2)
    (hC_fy : 0 ≤ C_fy) (hL_fy : 0 ≤ L_fy) (hL_y : 0 ≤ L_y)
    {gy_f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin d')}
    {yStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d')}
    (hC_fy_bd : ∀ x y, ‖gy_f x y‖ ≤ C_fy)
    (hlip_fy : ∀ x₁ x₂ y₁ y₂,
      ‖gy_f x₁ y₁ - gy_f x₂ y₂‖ ^ 2 ≤ L_fy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hLy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    {x_prev x_curr : Ω → EuclideanSpace ℝ (Fin d)}
    {v_curr v_next O_fy y_curr : Ω → EuclideanSpace ℝ (Fin d')}
    (hx_prev_m : StronglyMeasurable[ℱ t] x_prev) (hx_curr_m : StronglyMeasurable[ℱ t] x_curr)
    (hv_curr_m : StronglyMeasurable[ℱ t] v_curr) (hy_curr_m : StronglyMeasurable[ℱ t] y_curr)
    (hx_prev_2 : MemLp x_prev 2 P) (hx_curr_2 : MemLp x_curr 2 P)
    (hv_curr_2 : MemLp v_curr 2 P) (hy_curr_2 : MemLp y_curr 2 P) (hOfy_2 : MemLp O_fy 2 P)
    (hOfy_cond : P[O_fy | ℱ t] =ᵐ[P] fun ω ↦ gy_f (x_curr ω) (y_curr ω))
    (hOfy_var : ∫ ω, ‖O_fy ω - gy_f (x_curr ω) (y_curr ω)‖ ^ 2 ∂P ≤ σ ^ 2)
    (hv_next : v_next =ᵐ[P] fun ω ↦
      Optimization.metricProj (Metric.closedBall 0 C_fy) ((1 - γ) • v_curr ω + γ • O_fy ω)) :
    ∫ ω, ‖v_next ω - gy_f (x_curr ω) (yStar (x_curr ω))‖ ^ 2 ∂P ≤
      (1 - γ / 2) * ∫ ω, ‖v_curr ω - gy_f (x_prev ω) (yStar (x_prev ω))‖ ^ 2 ∂P +
        4 * γ * L_fy ^ 2 * ∫ ω, ‖y_curr ω - yStar (x_curr ω)‖ ^ 2 ∂P +
        2 * γ ^ 2 * σ ^ 2 +
        (2 * L_fy ^ 2 * (1 + L_y ^ 2) / γ) * ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P :=
  integral_sbma_lip_sema_step_le ⟨0, by simp [hC_fy]⟩ Metric.isClosed_closedBall
    (convex_closedBall 0 C_fy) hγ_pos hγ_le hL_fy hL_y
    (fun _ _ ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hC_fy_bd _ _) hlip_fy hLy
    hx_prev_m hx_curr_m hv_curr_m hy_curr_m hx_prev_2 hx_curr_2 hv_curr_2 hy_curr_2
    hOfy_2 hOfy_cond hOfy_var hv_next

/-- One-step expectation recursion for projected `V` (line 2282). -/
theorem integral_sbma_V_step_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {t : ℕ}
    {γ C_gxy L_gxy L_y σ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2)
    (hC_gxy : 0 ≤ C_gxy) (hL_gxy : 0 ≤ L_gxy) (hL_y : 0 ≤ L_y)
    {Gxy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {yStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d')}
    (hC_gxy_bd : ∀ x y, ‖Gxy x y‖ ≤ C_gxy)
    (hlip_gxy : ∀ x₁ x₂ y₁ y₂, ‖clmToFrobMat (Gxy x₁ y₁) - clmToFrobMat (Gxy x₂ y₂)‖ ^ 2 ≤
      L_gxy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hLy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    {x_prev x_curr : Ω → EuclideanSpace ℝ (Fin d)} {y_curr : Ω → EuclideanSpace ℝ (Fin d')}
    {V_curr V_next O_gxy : Ω → FrobMat d d'}
    (hx_prev_m : StronglyMeasurable[ℱ t] x_prev) (hx_curr_m : StronglyMeasurable[ℱ t] x_curr)
    (hV_curr_m : StronglyMeasurable[ℱ t] V_curr) (hy_curr_m : StronglyMeasurable[ℱ t] y_curr)
    (hx_prev_2 : MemLp x_prev 2 P) (hx_curr_2 : MemLp x_curr 2 P)
    (hV_curr_2 : MemLp V_curr 2 P) (hy_curr_2 : MemLp y_curr 2 P) (hOgxy_2 : MemLp O_gxy 2 P)
    (hOgxy_cond : P[O_gxy | ℱ t] =ᵐ[P] fun ω ↦ clmToFrobMat (Gxy (x_curr ω) (y_curr ω)))
    (hOgxy_var : ∫ ω, ‖O_gxy ω - clmToFrobMat (Gxy (x_curr ω) (y_curr ω))‖ ^ 2 ∂P ≤ σ ^ 2)
    (hV_next : V_next =ᵐ[P] fun ω ↦
      Optimization.metricProj (opNormBall d d' C_gxy) ((1 - γ) • V_curr ω + γ • O_gxy ω)) :
    ∫ ω, ‖V_next ω - clmToFrobMat (Gxy (x_curr ω) (yStar (x_curr ω)))‖ ^ 2 ∂P ≤
      (1 - γ / 2) * ∫ ω, ‖V_curr ω - clmToFrobMat (Gxy (x_prev ω) (yStar (x_prev ω)))‖ ^ 2 ∂P +
        4 * γ * L_gxy ^ 2 * ∫ ω, ‖y_curr ω - yStar (x_curr ω)‖ ^ 2 ∂P +
        2 * γ ^ 2 * σ ^ 2 +
        (2 * L_gxy ^ 2 * (1 + L_y ^ 2) / γ) * ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P :=
  integral_sbma_lip_sema_step_le (nonempty_opNormBall hC_gxy) isClosed_opNormBall
    convex_opNormBall hγ_pos hγ_le hL_gxy hL_y
    (fun x y ↦ by rw [mem_opNormBall_iff, frobMatToCLM_clmToFrobMat]; exact hC_gxy_bd x y)
    hlip_gxy hLy hx_prev_m hx_curr_m hV_curr_m hy_curr_m hx_prev_2 hx_curr_2 hV_curr_2
    hy_curr_2 hOgxy_2 hOgxy_cond hOgxy_var hV_next

/-- One-step expectation recursion for projected biased inverse-Hessian momentum `H`
(lines 2214–2229). -/
theorem integral_sbma_H_step_le {Ω : Type*} {m : MeasurableSpace Ω} {d d' : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {t : ℕ}
    {γ lam C_gyy L_gyy L_y C_5 : ℝ} {k : ℕ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 2)
    (hlam : 0 < lam) (hlamC : lam ≤ C_gyy) (hL_gyy : 0 ≤ L_gyy) (hL_y : 0 ≤ L_y) (hC5 : 0 ≤ C_5)
    {Gyy Gyy_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') →
      (EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d'))}
    {yStar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d')}
    (hGyy_loew : ∀ x y, IsLoewnerBounds (Gyy x y) lam C_gyy)
    (hGyy_right : ∀ x y, (Gyy x y).comp (Gyy_inv x y) = 1)
    (hGyy_left : ∀ x y, (Gyy_inv x y).comp (Gyy x y) = 1)
    (hlip_gyy : ∀ x₁ x₂ y₁ y₂, ‖clmToFrobMat (Gyy x₁ y₁) - clmToFrobMat (Gyy x₂ y₂)‖ ^ 2 ≤
      L_gyy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hLy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ L_y * ‖x₁ - x₂‖)
    {x_prev x_curr : Ω → EuclideanSpace ℝ (Fin d)} {y_curr : Ω → EuclideanSpace ℝ (Fin d')}
    {H_curr H_next h_est : Ω → FrobMat d' d'}
    (hx_prev_m : StronglyMeasurable[ℱ t] x_prev) (hx_curr_m : StronglyMeasurable[ℱ t] x_curr)
    (hH_curr_m : StronglyMeasurable[ℱ t] H_curr)
    (hx_prev_2 : MemLp x_prev 2 P) (hx_curr_2 : MemLp x_curr 2 P)
    (hH_curr_2 : MemLp H_curr 2 P) (hy_curr_2 : MemLp y_curr 2 P) (hh_2 : MemLp h_est 2 P)
    (hh_bias : ∀ᵐ ω ∂P, ‖P[h_est | ℱ t] ω - clmToFrobMat (Gyy_inv (x_curr ω) (y_curr ω))‖ ≤
      Real.sqrt d' * (lam⁻¹ * (1 - lam / C_gyy) ^ k))
    (hh_var : ∫ ω, ‖h_est ω - P[h_est | ℱ t] ω‖ ^ 2 ∂P ≤ C_5)
    (hH_next : H_next =ᵐ[P] fun ω ↦
      Optimization.metricProj (opNormBall d' d' (1 / lam)) ((1 - γ) • H_curr ω + γ • h_est ω)) :
    ∫ ω, ‖H_next ω - clmToFrobMat (Gyy_inv (x_curr ω) (yStar (x_curr ω)))‖ ^ 2 ∂P ≤
      (1 - γ / 2) * ∫ ω, ‖H_curr ω - clmToFrobMat (Gyy_inv (x_prev ω) (yStar (x_prev ω)))‖ ^ 2 ∂P +
        8 * γ * (L_gyy ^ 2 / lam ^ 4) * ∫ ω, ‖y_curr ω - yStar (x_curr ω)‖ ^ 2 ∂P +
        8 * γ * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) + 2 * γ ^ 2 * C_5 +
        (2 * (L_gyy ^ 2 / lam ^ 4) * (1 + L_y ^ 2) / γ) * ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P := by
  let HinvF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d') → FrobMat d' d' :=
    fun x y ↦ clmToFrobMat (Gyy_inv x y)
  have hL_inv : 0 ≤ L_gyy / lam ^ 2 := by positivity
  have hlip_inv : ∀ x₁ x₂ y₁ y₂, ‖HinvF x₁ y₁ - HinvF x₂ y₂‖ ^ 2 ≤
        (L_gyy / lam ^ 2) ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
    intro x₁ x₂ y₁ y₂
    have h1 := norm_clmToFrobMat_inv_sub_inv_le (hGyy_loew x₁ y₁) (hGyy_loew x₂ y₂) hlam
      (hGyy_right x₁ y₁) (hGyy_left x₁ y₁) (hGyy_right x₂ y₂)
    have h2 : ‖HinvF x₁ y₁ - HinvF x₂ y₂‖ ^ 2 ≤
        (1 / lam ^ 2) ^ 2 * ‖clmToFrobMat (Gyy x₁ y₁) - clmToFrobMat (Gyy x₂ y₂)‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ‖HinvF x₁ y₁ - HinvF x₂ y₂‖ ^ 2
        ≤ (1 / lam ^ 2) ^ 2 * (L_gyy ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :=
          h2.trans (mul_le_mul_of_nonneg_left (hlip_gyy x₁ x₂ y₁ y₂) (sq_nonneg _))
      _ = (L_gyy / lam ^ 2) ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by ring
  have hcont_yS : Continuous yStar := (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L_y)
    fun a b ↦ by simpa only [dist_eq_norm, Real.coe_toNNReal L_y hL_y] using hLy a b).continuous
  have hcont_Hinv := cont_lip_pair hL_inv hlip_inv
  have hyS_curr_2 := memLp_lip_unary hL_y hLy hx_curr_2
  have hHc_2 := memLp_lip_pair hL_inv hlip_inv hx_curr_2 hy_curr_2
  have hgp_2 := memLp_lip_pair hL_inv hlip_inv hx_prev_2 (memLp_lip_unary hL_y hLy hx_prev_2)
  have hgc_2 := memLp_lip_pair hL_inv hlip_inv hx_curr_2 hyS_curr_2
  have hmem_ball : ∀ x y, HinvF x y ∈ opNormBall d' d' (1 / lam) := fun x y ↦ by
    rw [mem_opNormBall_iff]; dsimp only [HinvF]; rw [frobMatToCLM_clmToFrobMat, one_div]
    exact opNorm_inv_le_of_isLoewnerBounds (hGyy_loew x y) hlam (hGyy_right x y)
  have hstep := integral_proj_sema_step_le (B_curr := P[h_est | ℱ t])
    (g_prev := fun ω ↦ HinvF (x_prev ω) (yStar (x_prev ω)))
    (g_curr := fun ω ↦ HinvF (x_curr ω) (yStar (x_curr ω)))
    (nonempty_opNormBall (by positivity : (0 : ℝ) ≤ 1 / lam)) isClosed_opNormBall convex_opNormBall
    hγ_pos hγ_le hC5 (fun ω ↦ hmem_ball _ _) (fun ω ↦ hmem_ball _ _)
    hH_curr_m stronglyMeasurable_condExp
    (hcont_Hinv.comp_stronglyMeasurable
      (hx_prev_m.prodMk (hcont_yS.comp_stronglyMeasurable hx_prev_m)))
    (hcont_Hinv.comp_stronglyMeasurable
      (hx_curr_m.prodMk (hcont_yS.comp_stronglyMeasurable hx_curr_m)))
    hH_curr_2 hh_2 (hh_2.condExp one_le_two) hgp_2 hgc_2 (EventuallyEq.of_eq rfl) hh_var hH_next
  have hbias_int : ∫ ω, ‖P[h_est | ℱ t] ω - HinvF (x_curr ω) (y_curr ω)‖ ^ 2 ∂P ≤
      ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) := by
    have hC_pos : 0 < C_gyy := hlam.trans_le hlamC
    have hae : (fun ω ↦ ‖P[h_est | ℱ t] ω - HinvF (x_curr ω) (y_curr ω)‖ ^ 2) ≤ᵐ[P]
        fun _ ↦ ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) := by
      filter_upwards [hh_bias] with ω hω
      calc ‖P[h_est | ℱ t] ω - HinvF (x_curr ω) (y_curr ω)‖ ^ 2
          ≤ (Real.sqrt d' * (lam⁻¹ * (1 - lam / C_gyy) ^ k)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hω 2
        _ = ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d'), mul_pow, ← pow_mul, mul_comm k 2]; ring
    have hm := integral_mono_ae
      (((hh_2.condExp one_le_two).sub hHc_2).integrable_norm_pow (by norm_num))
      (integrable_const _) hae
    rwa [integral_const, probReal_univ, one_smul] at hm
  have hB_bd : ∫ ω, ‖P[h_est | ℱ t] ω - HinvF (x_curr ω) (yStar (x_curr ω))‖ ^ 2 ∂P ≤
      2 * (((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k)) +
        2 * ((L_gyy ^ 2 / lam ^ 4) * ∫ ω, ‖y_curr ω - yStar (x_curr ω)‖ ^ 2 ∂P) := by
    have hy := integral_sq_add_young_le one_pos
      ((hh_2.condExp (m := ℱ t) one_le_two).sub hHc_2) (hHc_2.sub hgc_2)
    simp only [Pi.sub_apply, sub_add_sub_cancel, inv_one] at hy
    have hlip_int := integral_lip_y_yStar_sq_le hlip_inv (x := fun ω ↦ (x_curr ω, y_curr ω))
      (y := fun ω ↦ (x_curr ω, y_curr ω)) hy_curr_2 hyS_curr_2 hHc_2 hgc_2
    rw [show (L_gyy / lam ^ 2) ^ 2 = L_gyy ^ 2 / lam ^ 4 by ring] at hlip_int
    linarith
  have hg_bd := integral_lip_yStar_step_sq_le hlip_inv hLy hx_prev_2 hx_curr_2 hgp_2 hgc_2
  rw [show (L_gyy / lam ^ 2) ^ 2 = L_gyy ^ 2 / lam ^ 4 by ring] at hg_bd
  have h1 := mul_le_mul_of_nonneg_left hB_bd (by positivity : 0 ≤ 4 * γ)
  have h2 := mul_le_mul_of_nonneg_left hg_bd (by positivity : 0 ≤ 2 / γ)
  linarith [show 4 * γ * (2 * ((d' : ℝ) / lam ^ 2 * (1 - lam / C_gyy) ^ (2 * k)) +
      2 * (L_gyy ^ 2 / lam ^ 4 * ∫ ω, ‖y_curr ω - yStar (x_curr ω)‖ ^ 2 ∂P)) =
      8 * γ * (L_gyy ^ 2 / lam ^ 4) * ∫ ω, ‖y_curr ω - yStar (x_curr ω)‖ ^ 2 ∂P +
      8 * γ * ((d' : ℝ) / lam ^ 2) * (1 - lam / C_gyy) ^ (2 * k) by ring,
    show 2 / γ * (L_gyy ^ 2 / lam ^ 4 * (1 + L_y ^ 2) * ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P) =
      2 * (L_gyy ^ 2 / lam ^ 4) * (1 + L_y ^ 2) / γ * ∫ ω, ‖x_curr ω - x_prev ω‖ ^ 2 ∂P by ring]

end ProjectedSema

end Papers.arxiv_2104_14840

end
