module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Yu, Purnanand Elango, Ufuk Topcu,
   Behçet Açıkmeşe, "Proportional-Integral Projected Gradient Method for Conic Optimization",
   arXiv:2108.10260, https://arxiv.org/abs/2108.10260. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10260.OptimalControl

import Mathlib.Analysis.Normed.Field.Instances

/-!
# Formalization Notes Counterexamples

Compiling counterexamples on genuine canonical carriers for mathematical discrepancies identified in
*Proportional-Integral Projected Gradient Method for Conic Optimization* (`arXiv:2108.10260v2`).

## Main declarations

- `Papers.arxiv_2108_10260.erratum_stronglyConvex_gap_nonnegOrthant`: concrete `ConicProblem` on
  `EuclideanSpace ℝ (Fin 1)` with `K = ProperCone.nonnegOrthant (Fin 1)`, `D = Set.univ`, `μ = 1`,
  `λ = 70`, `σ = 2 > ‖H‖² = 1`, satisfying `Assumptions`, where at `k = 25` the `(j + 2)`-weighted
  primal-dual gap `L(z̄^{25}, 0) - L(0, w̄^{25})` strictly exceeds `4 λ V^1(0, 0) / (μ k (k + 5))`
  (`V^1(0, 0) = 0`), disproving the `(j + 2)`-weighted claim in `Theorem \ref{thm: strongly convex}`
  (`method/method.tex:137, 144–145`, `appendix/thm2.tex:39`).
- `Papers.arxiv_2108_10260.erratum_stronglyConvex_gap_bot`: concrete `ConicProblem` on
  `EuclideanSpace ℝ (Fin 1)` with equality cone `K = ⊥`, `D = Set.univ`, `μ = 1`, `λ = 50`,
  `σ = 2 > ‖H‖² = 1`, satisfying `Assumptions`, where at `k = 23` the `(j + 2)`-weighted
  primal-dual gap `L(z̄^{23}, 0) - L(0, w̄^{23})` strictly exceeds `4 λ V^1(0, 0) / (μ k (k + 5))`.
- `Papers.arxiv_2108_10260.erratum_appendix_mpc_quadratic_mismatch`: concrete `τ = 1`,
  `n_x = n_u = 1` optimal control tracking example demonstrating that the condensed objective
  `f(z) = (1/2) zᵀ P z + ⟨p, z⟩` with `p = [x̂_1ᵀ ... x̂_τᵀ û_1ᵀ ... û_τᵀ]ᵀ` stated in
  `Appendix \ref{app: matrices}` (`appendix/matrix.tex:11, 16–18`) differs from `\eqref{mpc: cost}`
  (`experiment/experiment.tex:33`) in sign/weighting (`-P ẑ` vs `+ẑ`), input reference indexing
  (`û_0,...,û_{τ-1}` vs `û_1,...,û_τ`), constant offset `(1/2) ‖ẑ‖_P²`, and minimizers.

## Source correspondence

- `method/method.tex:131–149` and `appendix/thm2.tex:36–43`: `Theorem \ref{thm: strongly convex}`.
- `experiment/experiment.tex:31–42` (`\eqref{mpc: cost}`) vs `appendix/matrix.tex:6–18`.

## Formalization Notes

All declarations in this file document and disprove specific statements from `arXiv:2108.10260v2`.
-/

@[expose] public section

namespace Papers.arxiv_2108_10260

open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### Erratum 1: `(j + 2)`-weighted primal-dual gap in `Theorem \ref{thm: strongly convex}` -/

section StronglyConvexErratum

private def fin1Vec (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ x

private lemma fin1Vec_apply (x : ℝ) (i : Fin 1) : (fin1Vec x).ofLp i = x := rfl

private lemma fin1Vec_add (x y : ℝ) : fin1Vec (x + y) = fin1Vec x + fin1Vec y := by
  ext i; rfl

private lemma fin1Vec_smul (c x : ℝ) : fin1Vec (c * x) = c • fin1Vec x := by
  ext i; rfl

private lemma inner_fin1Vec (x y : ℝ) : ⟪fin1Vec x, fin1Vec y⟫_ℝ = x * y := by
  simp [PiLp.inner_apply, fin1Vec, mul_comm]

private lemma proj_nonnegOrthant_fin1 (x : ℝ) :
    (ProperCone.nonnegOrthant (Fin 1)).polar.proj (fin1Vec x) = fin1Vec (min 0 x) := by
  symm
  rw [ProperCone.eq_proj_iff_inner_le_zero]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [ProperCone.mem_polar_iff]
    intro v hv
    have hv_eq : v = fin1Vec (v.ofLp 0) := by ext i; fin_cases i; rfl
    rw [hv_eq, inner_fin1Vec]
    have hv0 : 0 ≤ v.ofLp 0 := hv 0
    exact mul_nonpos_of_nonneg_of_nonpos hv0 (min_le_left 0 x)
  · have hy_eq : y = fin1Vec (y.ofLp 0) := by ext i; fin_cases i; rfl
    have hsub : fin1Vec x - fin1Vec (min 0 x) = fin1Vec (x - min 0 x) := by ext i; rfl
    have hsub2 : y - fin1Vec (min 0 x) = fin1Vec (y.ofLp 0 - min 0 x) := by
      rw [hy_eq]; ext i; rfl
    rw [hsub, hsub2, inner_fin1Vec]
    rcases le_total 0 x with hx | hx
    · rw [min_eq_left hx, sub_zero, sub_zero]
      have hy0 : y.ofLp 0 ≤ 0 := by
        have hpol := ProperCone.mem_polar_iff.mp hy (fin1Vec 1) (fun _ ↦ zero_le_one)
        rw [hy_eq, inner_fin1Vec, one_mul] at hpol
        exact hpol
      exact mul_nonpos_of_nonneg_of_nonpos hx hy0
    · rw [min_eq_right hx, sub_self, zero_mul]

private lemma proj_bot_fin1 (x : ℝ) :
    (⊥ : ProperCone ℝ (EuclideanSpace ℝ (Fin 1))).polar.proj (fin1Vec x) = fin1Vec x := by
  rw [ProperCone.polar_bot]
  exact ProperCone.proj_of_mem trivial

private noncomputable def ceProblem (b : ℝ) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin 1))) :
    ConicProblem (Fin 1) (Fin 1) where
  obj := fun z ↦ (1 / 2 : ℝ) * z.ofLp 0 ^ 2 + b * z.ofLp 0
  grad := fun z ↦ fin1Vec (z.ofLp 0 + b)
  constraintMatrix := 1
  constraintVec := fin1Vec (-1)
  domain := Set.univ
  cone := K

private lemma ceProblem_applyMatrix (b : ℝ) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)))
    (z : EuclideanSpace ℝ (Fin 1)) :
    (ceProblem b K).applyMatrix z = z := by
  ext i
  fin_cases i
  simp [ceProblem, ConicProblem.applyMatrix_apply, Matrix.one_mulVec]

private lemma ceProblem_applyMatrixTranspose (b : ℝ) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)))
    (w : EuclideanSpace ℝ (Fin 1)) :
    (ceProblem b K).applyMatrixTranspose w = w := by
  ext i
  fin_cases i
  simp [ceProblem, ConicProblem.applyMatrixTranspose_apply]

private lemma ceProblem_norm_constraintMatrix (b : ℝ)
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin 1))) :
    ‖(ceProblem b K).constraintMatrix‖ ^ 2 < (2 : ℝ) := by
  have h1 : (ceProblem b K).constraintMatrix = 1 := rfl
  rw [h1, show (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ 1) by
    ext i j; fin_cases i; fin_cases j; simp, Matrix.l2_opNorm_diagonal]
  have hn : ‖(fun _ : Fin 1 ↦ (1 : ℝ))‖ = 1 := by
    rw [Pi.norm_def]
    simp
  rw [hn]
  norm_num

private lemma ceProblem_assumptions (b lam : ℝ) (hlam : 1 ≤ lam)
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)))
    (hw_mem : fin1Vec (1 - b) ∈ (ceProblem b K).polarCone) :
    (ceProblem b K).Assumptions 1 lam (fin1Vec (-1)) (fin1Vec (1 - b)) := by
  let P := ceProblem b K
  have hdiff : ∀ z, HasGradientAt P.obj (P.grad z) z := by
    intro z
    rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL,
      hasFDerivAt_iff_tendsto]
    have hid : ∀ y : EuclideanSpace ℝ (Fin 1),
        P.obj y - P.obj z - (innerSL ℝ (P.grad z)) (y - z) =
          (1 / 2 : ℝ) * (y.ofLp 0 - z.ofLp 0) ^ 2 := by
      intro y
      simp only [P, ceProblem, innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_one,
        RCLike.inner_apply, RCLike.conj_to_real, WithLp.ofLp_sub, Pi.sub_apply, fin1Vec_apply]
      ring
    simp_rw [hid]
    have hbd : ∀ y : EuclideanSpace ℝ (Fin 1),
        ‖y - z‖⁻¹ * ‖(1 / 2 : ℝ) * (y.ofLp 0 - z.ofLp 0) ^ 2‖ ≤ ‖y - z‖ := by
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rcases eq_or_ne y z with rfl | hne
      · simp
      · have hpos : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hsq : (y.ofLp 0 - z.ofLp 0) ^ 2 = ‖y - z‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
          simp [Real.norm_eq_abs]
        rw [inv_mul_le_iff₀ hpos, hsq]
        nlinarith [sq_nonneg ‖y - z‖]
    have htend : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y - z‖) (nhds z) (nhds 0) := by
      simpa using (continuous_id.sub (continuous_const :
        Continuous fun _ : EuclideanSpace ℝ (Fin 1) ↦ z)).norm.tendsto z
    refine squeeze_zero_norm' ?_ htend
    filter_upwards with y
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbd y
  have hcont : Continuous P.grad := by
    let A : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun z ↦ fin1Vec (z.ofLp 0)
        map_add' := fun x y ↦ by ext i; simp [fin1Vec]
        map_smul' := fun c x ↦ by ext i; simp [fin1Vec] }
    have hA : Continuous A := A.continuous_of_finiteDimensional
    have heq : P.grad = fun z ↦ A z + fin1Vec b := by
      funext z
      ext i
      simp [P, ceProblem, A, fin1Vec]
    rw [heq]
    exact hA.add continuous_const
  have hbreg : ∀ z z' : EuclideanSpace ℝ (Fin 1),
      bregman P.obj P.grad z z' = (1 / 2 : ℝ) * ‖z - z'‖ ^ 2 := by
    intro z z'
    have hsq : (z.ofLp 0 - z'.ofLp 0) ^ 2 = ‖z - z'‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp [Real.norm_eq_abs]
    rw [bregman_def, ← hsq]
    simp only [P, ceProblem, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
      RCLike.conj_to_real, WithLp.ofLp_sub, Pi.sub_apply, fin1Vec_apply]
    ring
  have hsc : IsStronglyConvex P.obj P.grad 1 :=
    ⟨zero_le_one, fun z z' ↦ (hbreg z z').ge⟩
  have hsm : IsSmooth P.obj P.grad lam :=
    ⟨by linarith, fun z z' ↦ by
      rw [hbreg]
      nlinarith [sq_nonneg ‖z - z'‖]⟩
  have hsaddle : P.IsSaddlePoint (fin1Vec (-1)) (fin1Vec (1 - b)) := by
    refine ⟨Set.mem_univ _, hw_mem, fun z _ w hw ↦ ⟨?_, ?_⟩⟩
    · have hz0 : P.applyMatrix (fin1Vec (-1)) - P.constraintVec = 0 := by
        rw [ceProblem_applyMatrix]
        exact sub_self _
      simp [ConicProblem.lagrangian_def, hz0]
    · have hz0 : P.applyMatrix (fin1Vec (-1)) - P.constraintVec = 0 := by
        rw [ceProblem_applyMatrix]
        exact sub_self _
      have hL1 : P.lagrangian (fin1Vec (-1)) (fin1Vec (1 - b)) = 1 / 2 - b := by
        rw [ConicProblem.lagrangian_def, hz0, inner_zero_left, add_zero]
        simp [P, ceProblem, fin1Vec_apply]
        ring
      have hL2 : P.lagrangian z (fin1Vec (1 - b)) =
          (1 / 2 : ℝ) * z.ofLp 0 ^ 2 + b * z.ofLp 0 + (z.ofLp 0 + 1) * (1 - b) := by
        rw [ConicProblem.lagrangian_def, ceProblem_applyMatrix]
        simp only [P, ceProblem, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
          RCLike.conj_to_real, WithLp.ofLp_sub, Pi.sub_apply, fin1Vec_apply]
        ring
      rw [hL1, hL2]
      nlinarith [sq_nonneg (z.ofLp 0 + 1)]
  exact ⟨hdiff, hcont, zero_le_one, hlam, hsc, hsm, isClosed_univ, convex_univ, hsaddle⟩

private lemma ceProblem_pipgStep_eq (b lam : ℝ) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)))
    (projFun : ℝ → ℝ)
    (hproj : ∀ x : ℝ, K.polar.proj (fin1Vec x) = fin1Vec (projFun x))
    (j : ℕ) (z v : ℝ) :
    let alpha := 2 / (((j + 2 : ℕ) : ℝ) + 2 * lam)
    let beta := ((j + 2 : ℕ) : ℝ) / 4
    let w := projFun (v + beta * (z + 1))
    let zNext := z - alpha * (z + b + w)
    let vNext := w + beta * (zNext - z)
    (ceProblem b K).pipgStep alpha beta ⟨fin1Vec z, fin1Vec v, fin1Vec v⟩ =
      ⟨fin1Vec zNext, fin1Vec vNext, fin1Vec w⟩ := by
  intro alpha beta w zNext vNext
  rw [ConicProblem.pipgStep_def]
  have hHz : (ceProblem b K).applyMatrix (fin1Vec z) - (ceProblem b K).constraintVec =
      fin1Vec (z + 1) := by
    rw [ceProblem_applyMatrix]
    ext i
    simp [ceProblem, fin1Vec]
  have hw_eq : (ceProblem b K).polarCone.proj
      (fin1Vec v + beta • ((ceProblem b K).applyMatrix (fin1Vec z) -
        (ceProblem b K).constraintVec)) = fin1Vec w := by
    rw [hHz, ConicProblem.polarCone_def, ← fin1Vec_smul, ← fin1Vec_add]
    exact hproj _
  have hz_eq : Optimization.metricProj (ceProblem b K).domain
      (fin1Vec z - alpha • ((ceProblem b K).grad (fin1Vec z) +
        (ceProblem b K).applyMatrixTranspose (fin1Vec w))) = fin1Vec zNext := by
    have hdom : (ceProblem b K).domain = Set.univ := rfl
    rw [hdom, Optimization.metricProj_eq_self (Set.mem_univ _), ceProblem_applyMatrixTranspose]
    ext i
    simp [ceProblem, fin1Vec, zNext]
    ring
  have hv_eq : fin1Vec w + beta • (ceProblem b K).applyMatrix (fin1Vec zNext - fin1Vec z) =
      fin1Vec vNext := by
    rw [ceProblem_applyMatrix]
    ext i
    simp [fin1Vec, vNext]
  dsimp only
  rw [hw_eq, hz_eq, hv_eq]

private lemma ceProblem_pipgIter_eq (b lam : ℝ) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)))
    (projFun : ℝ → ℝ) (hproj : ∀ x : ℝ, K.polar.proj (fin1Vec x) = fin1Vec (projFun x))
    (zSeq vSeq wSeq : ℕ → ℝ)
    (hz0 : zSeq 0 = 0) (hv0 : vSeq 0 = 0)
    (hrec : ∀ j : ℕ,
      let alpha := 2 / (((j + 2 : ℕ) : ℝ) + 2 * lam)
      let beta := ((j + 2 : ℕ) : ℝ) / 4
      wSeq j = projFun (vSeq j + beta * (zSeq j + 1)) ∧
      zSeq (j + 1) = zSeq j - alpha * (zSeq j + b + wSeq j) ∧
      vSeq (j + 1) = wSeq j + beta * (zSeq (j + 1) - zSeq j)) :
    let alpha : ℕ → ℝ := fun j ↦ 2 / (((j + 2 : ℕ) : ℝ) + 2 * lam)
    let beta : ℕ → ℝ := fun j ↦ ((j + 2 : ℕ) : ℝ) / 4
    let traj := (ceProblem b K).pipgIter alpha beta 0 0
    ∀ j : ℕ,
      (traj j).z = fin1Vec (zSeq j) ∧
      (traj j).v = fin1Vec (vSeq j) ∧
      (j > 0 → (traj j).w = fin1Vec (wSeq (j - 1))) := by
  intro alpha beta traj j
  induction j with
  | zero =>
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = fin1Vec 0 := by ext i; rfl
    simp [traj, h0, hz0, hv0]
  | succ j ih =>
    rcases ih with ⟨ihz, ihv, _⟩
    have hstep : traj (j + 1) = (ceProblem b K).pipgStep (alpha j) (beta j) (traj j) := rfl
    have hstep_eq : (ceProblem b K).pipgStep (alpha j) (beta j) (traj j) =
        (ceProblem b K).pipgStep (alpha j) (beta j)
          ⟨fin1Vec (zSeq j), fin1Vec (vSeq j), fin1Vec (vSeq j)⟩ := by
      simp only [ConicProblem.pipgStep_def]
      rw [ihz, ihv]
    rw [hstep, hstep_eq]
    have hrec_j := hrec j
    have hpe := ceProblem_pipgStep_eq b lam K projFun hproj j (zSeq j) (vSeq j)
    dsimp only at hrec_j hpe
    rcases hrec_j with ⟨hw_def, hz_def, hv_def⟩
    rw [← hw_def, ← hz_def, ← hv_def] at hpe
    rw [hpe]
    exact ⟨rfl, rfl, fun _ ↦ rfl⟩

private lemma ceProblem_lagrangian_gap_eval (b : ℝ)
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin 1))) (z w : ℝ) :
    (ceProblem b K).lagrangian (fin1Vec z) 0 - (ceProblem b K).lagrangian 0 (fin1Vec w) =
      (1 / 2 : ℝ) * z ^ 2 + b * z - w := by
  have h1 : (ceProblem b K).lagrangian (fin1Vec z) 0 =
      (1 / 2 : ℝ) * z ^ 2 + b * z := by
    rw [ConicProblem.lagrangian_def, inner_zero_right, add_zero]
    simp [ceProblem, fin1Vec_apply]
  have h2 : (ceProblem b K).lagrangian 0 (fin1Vec w) = w := by
    rw [ConicProblem.lagrangian_def]
    have h0 : (ceProblem b K).obj 0 = 0 := by simp [ceProblem]
    have hHz0 : (ceProblem b K).applyMatrix 0 - (ceProblem b K).constraintVec = fin1Vec 1 := by
      rw [ceProblem_applyMatrix]
      ext i
      simp [ceProblem, fin1Vec]
    rw [h0, zero_add, hHz0, inner_fin1Vec, one_mul]
  rw [h1, h2]

private lemma ceProblem_lagrangian_weighted_avg (b : ℝ)
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)))
    (zSeq wSeq : ℕ → ℝ) (zT wT : ℕ → EuclideanSpace ℝ (Fin 1))
    (hzT : ∀ j : ℕ, zT j = fin1Vec (zSeq (j + 1)))
    (hwT : ∀ j : ℕ, wT j = fin1Vec (wSeq j)) (k : ℕ) :
    let zBar : EuclideanSpace ℝ (Fin 1) :=
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) • ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) • zT j
    let wBar : EuclideanSpace ℝ (Fin 1) :=
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) • ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) • wT j
    (ceProblem b K).lagrangian zBar 0 - (ceProblem b K).lagrangian 0 wBar =
      (1 / 2 : ℝ) * ((2 / ((k : ℝ) * ((k : ℝ) + 5))) *
          ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) * zSeq (j + 1)) ^ 2 +
        b * ((2 / ((k : ℝ) * ((k : ℝ) + 5))) *
          ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) * zSeq (j + 1)) -
        (2 / ((k : ℝ) * ((k : ℝ) + 5))) *
          ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) * wSeq j := by
  intro zBar wBar
  have hzBar0 : zBar.ofLp 0 =
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) *
        ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) * zSeq (j + 1) := by
    simp only [zBar, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply, hzT, fin1Vec_apply]
  have hwBar0 : wBar.ofLp 0 =
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) *
        ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) * wSeq j := by
    simp only [wBar, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      Finset.sum_apply, hwT, fin1Vec_apply]
  have hz_eq : zBar = fin1Vec (zBar.ofLp 0) := by ext i; fin_cases i; rfl
  have hw_eq : wBar = fin1Vec (wBar.ofLp 0) := by ext i; fin_cases i; rfl
  rw [hz_eq, hw_eq, ceProblem_lagrangian_gap_eval, hzBar0, hwBar0]

private lemma zv_next_bounds_step {zl zu zl1 zu1 vl1 vu1 wl wu : ℤ}
    {z w : ℝ} {lam b j : ℕ}
    (hz : (zl : ℝ) / 10000 ≤ z ∧ z ≤ (zu : ℝ) / 10000)
    (hw : (wl : ℝ) / 10000 ≤ w ∧ w ≤ (wu : ℝ) / 10000)
    (hzl1 : zl1 * ((j : ℤ) + 2 + 2 * (lam : ℤ)) ≤
      (((j : ℤ) + 2 * (lam : ℤ)) * zl - 2 * (b : ℤ) * 10000 - 2 * wu))
    (hzu1 : (((j : ℤ) + 2 * (lam : ℤ)) * zu - 2 * (b : ℤ) * 10000 - 2 * wl ≤
      zu1 * ((j : ℤ) + 2 + 2 * (lam : ℤ))))
    (hvl1 : vl1 * (2 * ((j : ℤ) + 2 + 2 * (lam : ℤ))) ≤
      ((2 * ((j : ℤ) + 2 + 2 * (lam : ℤ)) - ((j : ℤ) + 2)) * wl -
        ((j : ℤ) + 2) * zu - ((j : ℤ) + 2) * (b : ℤ) * 10000))
    (hvu1 : ((2 * ((j : ℤ) + 2 + 2 * (lam : ℤ)) - ((j : ℤ) + 2)) * wu -
      ((j : ℤ) + 2) * zl - ((j : ℤ) + 2) * (b : ℤ) * 10000 ≤
      vu1 * (2 * ((j : ℤ) + 2 + 2 * (lam : ℤ))))) :
    let a : ℝ := 2 / (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ))
    let bt : ℝ := ((j + 2 : ℕ) : ℝ) / 4
    let zn : ℝ := z - a * (z + (b : ℝ) + w)
    let vn : ℝ := w + bt * (zn - z)
    ((zl1 : ℝ) / 10000 ≤ zn ∧ zn ≤ (zu1 : ℝ) / 10000) ∧
    ((vl1 : ℝ) / 10000 ≤ vn ∧ vn ≤ (vu1 : ℝ) / 10000) := by
  intro a bt zn vn
  have hbt_pos : (0 : ℝ) < bt := by dsimp [bt]; positivity
  have ha_pos : (0 : ℝ) < a := by dsimp [a]; positivity
  have ha_le1 : a ≤ 1 := by
    dsimp [a]
    rw [div_le_one (by positivity)]
    norm_cast
    omega
  have hden_pos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ) := by positivity
  have hzn_eq : zn = (1 - a) * z - a * (b : ℝ) - a * w := by ring
  have hvn_eq : vn = (1 - a * bt) * w - a * bt * z - a * bt * (b : ℝ) := by
    dsimp [vn]
    rw [hzn_eq]
    ring
  have hab_lt1 : a * bt ≤ 1 := by
    dsimp [a, bt]
    rw [div_mul_div_comm, div_le_one (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (j + 2 : ℕ) by positivity,
      show (0 : ℝ) ≤ (lam : ℝ) by positivity]
  have hzn_lo : (zl1 : ℝ) / 10000 ≤ zn := by
    rw [hzn_eq]
    have h1 : (1 - a) * ((zl : ℝ) / 10000) - a * (b : ℝ) - a * ((wu : ℝ) / 10000) ≤
        (1 - a) * z - a * (b : ℝ) - a * w := by
      have t1 := mul_le_mul_of_nonneg_left hz.1 (sub_nonneg.mpr ha_le1)
      have t2 := mul_le_mul_of_nonneg_left hw.2 ha_pos.le
      linarith
    have hc : (zl1 : ℝ) * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ)) ≤
        (((j + 2 : ℕ) : ℝ) - 2 + 2 * (lam : ℝ)) * (zl : ℝ) -
          2 * (b : ℝ) * 10000 - 2 * (wu : ℝ) := by
      have h' : (zl1 : ℝ) * ((j : ℝ) + 2 + 2 * (lam : ℝ)) ≤
          (((j : ℝ) + 2 * (lam : ℝ)) * (zl : ℝ) - 2 * (b : ℝ) * 10000 - 2 * (wu : ℝ)) := by
        exact_mod_cast hzl1
      push_cast
      linarith
    have hid : (1 - a) * ((zl : ℝ) / 10000) - a * (b : ℝ) - a * ((wu : ℝ) / 10000) -
        (zl1 : ℝ) / 10000 =
        ((((j + 2 : ℕ) : ℝ) - 2 + 2 * (lam : ℝ)) * (zl : ℝ) -
          2 * (b : ℝ) * 10000 - 2 * (wu : ℝ) -
          (zl1 : ℝ) * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ))) /
          (10000 * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ))) := by
      dsimp [a]
      field_simp [hden_pos.ne']
      ring
    have hdiff_nn : 0 ≤ (1 - a) * ((zl : ℝ) / 10000) - a * (b : ℝ) -
        a * ((wu : ℝ) / 10000) - (zl1 : ℝ) / 10000 := by
      rw [hid]
      exact div_nonneg (sub_nonneg.mpr hc) (by positivity)
    linarith
  have hzn_hi : zn ≤ (zu1 : ℝ) / 10000 := by
    rw [hzn_eq]
    have h1 : (1 - a) * z - a * (b : ℝ) - a * w ≤
        (1 - a) * ((zu : ℝ) / 10000) - a * (b : ℝ) - a * ((wl : ℝ) / 10000) := by
      have t1 := mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr ha_le1)
      have t2 := mul_le_mul_of_nonneg_left hw.1 ha_pos.le
      linarith
    have hc : (((j + 2 : ℕ) : ℝ) - 2 + 2 * (lam : ℝ)) * (zu : ℝ) -
        2 * (b : ℝ) * 10000 - 2 * (wl : ℝ) ≤
        (zu1 : ℝ) * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ)) := by
      have h' : ((j : ℝ) + 2 * (lam : ℝ)) * (zu : ℝ) - 2 * (b : ℝ) * 10000 - 2 * (wl : ℝ) ≤
          (zu1 : ℝ) * ((j : ℝ) + 2 + 2 * (lam : ℝ)) := by
        exact_mod_cast hzu1
      push_cast
      linarith
    have hid : (zu1 : ℝ) / 10000 -
        ((1 - a) * ((zu : ℝ) / 10000) - a * (b : ℝ) - a * ((wl : ℝ) / 10000)) =
        ((zu1 : ℝ) * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ)) -
          ((((j + 2 : ℕ) : ℝ) - 2 + 2 * (lam : ℝ)) * (zu : ℝ) -
            2 * (b : ℝ) * 10000 - 2 * (wl : ℝ))) /
          (10000 * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ))) := by
      dsimp [a]
      field_simp [hden_pos.ne']
      ring
    have hdiff_nn : 0 ≤ (zu1 : ℝ) / 10000 -
        ((1 - a) * ((zu : ℝ) / 10000) - a * (b : ℝ) - a * ((wl : ℝ) / 10000)) := by
      rw [hid]
      exact div_nonneg (sub_nonneg.mpr hc) (by positivity)
    linarith
  have hvn_lo : (vl1 : ℝ) / 10000 ≤ vn := by
    rw [hvn_eq]
    have h1 : (1 - a * bt) * ((wl : ℝ) / 10000) - a * bt * ((zu : ℝ) / 10000) -
        a * bt * (b : ℝ) ≤ (1 - a * bt) * w - a * bt * z - a * bt * (b : ℝ) := by
      have t1 := mul_le_mul_of_nonneg_left hw.1 (sub_nonneg.mpr hab_lt1)
      have t2 := mul_le_mul_of_nonneg_left hz.2 (mul_nonneg ha_pos.le hbt_pos.le)
      linarith
    have hc : (vl1 : ℝ) * (2 * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ))) ≤
        (2 * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ)) - ((j + 2 : ℕ) : ℝ)) * (wl : ℝ) -
          ((j + 2 : ℕ) : ℝ) * (zu : ℝ) - ((j + 2 : ℕ) : ℝ) * (b : ℝ) * 10000 := by
      have h' : (vl1 : ℝ) * (2 * ((j : ℝ) + 2 + 2 * (lam : ℝ))) ≤
          (2 * ((j : ℝ) + 2 + 2 * (lam : ℝ)) - ((j : ℝ) + 2)) * (wl : ℝ) -
            ((j : ℝ) + 2) * (zu : ℝ) - ((j : ℝ) + 2) * (b : ℝ) * 10000 := by
        exact_mod_cast hvl1
      push_cast
      linarith
    have hid : (1 - a * bt) * ((wl : ℝ) / 10000) - a * bt * ((zu : ℝ) / 10000) -
        a * bt * (b : ℝ) - (vl1 : ℝ) / 10000 =
        ((2 * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ)) - ((j + 2 : ℕ) : ℝ)) * (wl : ℝ) -
          ((j + 2 : ℕ) : ℝ) * (zu : ℝ) - ((j + 2 : ℕ) : ℝ) * (b : ℝ) * 10000 -
          (vl1 : ℝ) * (2 * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ)))) /
          (20000 * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ))) := by
      dsimp [a, bt]
      field_simp [hden_pos.ne']
      ring
    have hdiff_nn : 0 ≤ (1 - a * bt) * ((wl : ℝ) / 10000) - a * bt * ((zu : ℝ) / 10000) -
        a * bt * (b : ℝ) - (vl1 : ℝ) / 10000 := by
      rw [hid]
      exact div_nonneg (sub_nonneg.mpr hc) (by positivity)
    linarith
  have hvn_hi : vn ≤ (vu1 : ℝ) / 10000 := by
    rw [hvn_eq]
    have h1 : (1 - a * bt) * w - a * bt * z - a * bt * (b : ℝ) ≤
        (1 - a * bt) * ((wu : ℝ) / 10000) - a * bt * ((zl : ℝ) / 10000) -
          a * bt * (b : ℝ) := by
      have t1 := mul_le_mul_of_nonneg_left hw.2 (sub_nonneg.mpr hab_lt1)
      have t2 := mul_le_mul_of_nonneg_left hz.1 (mul_nonneg ha_pos.le hbt_pos.le)
      linarith
    have hc : (2 * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ)) - ((j + 2 : ℕ) : ℝ)) * (wu : ℝ) -
        ((j + 2 : ℕ) : ℝ) * (zl : ℝ) - ((j + 2 : ℕ) : ℝ) * (b : ℝ) * 10000 ≤
        (vu1 : ℝ) * (2 * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ))) := by
      have h' : (2 * ((j : ℝ) + 2 + 2 * (lam : ℝ)) - ((j : ℝ) + 2)) * (wu : ℝ) -
          ((j : ℝ) + 2) * (zl : ℝ) - ((j : ℝ) + 2) * (b : ℝ) * 10000 ≤
          (vu1 : ℝ) * (2 * ((j : ℝ) + 2 + 2 * (lam : ℝ))) := by
        exact_mod_cast hvu1
      push_cast
      linarith
    have hid : (vu1 : ℝ) / 10000 - ((1 - a * bt) * ((wu : ℝ) / 10000) -
        a * bt * ((zl : ℝ) / 10000) - a * bt * (b : ℝ)) =
        ((vu1 : ℝ) * (2 * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ))) -
          ((2 * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ)) - ((j + 2 : ℕ) : ℝ)) * (wu : ℝ) -
            ((j + 2 : ℕ) : ℝ) * (zl : ℝ) - ((j + 2 : ℕ) : ℝ) * (b : ℝ) * 10000)) /
          (20000 * (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ))) := by
      dsimp [a, bt]
      field_simp [hden_pos.ne']
      ring
    have hdiff_nn : 0 ≤ (vu1 : ℝ) / 10000 - ((1 - a * bt) * ((wu : ℝ) / 10000) -
        a * bt * ((zl : ℝ) / 10000) - a * bt * (b : ℝ)) := by
      rw [hid]
      exact div_nonneg (sub_nonneg.mpr hc) (by positivity)
    linarith
  exact ⟨⟨hzn_lo, hzn_hi⟩, ⟨hvn_lo, hvn_hi⟩⟩

private lemma nnZv_bounds_step {zl zu vl vu zl1 zu1 vl1 vu1 wl wu : ℤ}
    {z v : ℝ} {lam b : ℕ} {j : ℕ}
    (hz : (zl : ℝ) / 10000 ≤ z ∧ z ≤ (zu : ℝ) / 10000)
    (hv : (vl : ℝ) / 10000 ≤ v ∧ v ≤ (vu : ℝ) / 10000)
    (hstep :
      (wl ≤ 0 ∧ wl * 4 ≤ vl * 4 + ((j : ℤ) + 2) * (zl + 10000)) ∧
      (0 ≤ wu ∨ vu * 4 + ((j : ℤ) + 2) * (zu + 10000) ≤ wu * 4) ∧
      zl1 * ((j : ℤ) + 2 + 2 * (lam : ℤ)) ≤
        (((j : ℤ) + 2 * (lam : ℤ)) * zl - 2 * (b : ℤ) * 10000 - 2 * wu) ∧
      (((j : ℤ) + 2 * (lam : ℤ)) * zu - 2 * (b : ℤ) * 10000 - 2 * wl ≤
        zu1 * ((j : ℤ) + 2 + 2 * (lam : ℤ))) ∧
      vl1 * (2 * ((j : ℤ) + 2 + 2 * (lam : ℤ))) ≤
        ((2 * ((j : ℤ) + 2 + 2 * (lam : ℤ)) - ((j : ℤ) + 2)) * wl -
          ((j : ℤ) + 2) * zu - ((j : ℤ) + 2) * (b : ℤ) * 10000) ∧
      ((2 * ((j : ℤ) + 2 + 2 * (lam : ℤ)) - ((j : ℤ) + 2)) * wu -
        ((j : ℤ) + 2) * zl - ((j : ℤ) + 2) * (b : ℤ) * 10000 ≤
        vu1 * (2 * ((j : ℤ) + 2 + 2 * (lam : ℤ))))) :
    let a : ℝ := 2 / (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ))
    let bt : ℝ := ((j + 2 : ℕ) : ℝ) / 4
    let w : ℝ := min 0 (v + bt * (z + 1))
    let zn : ℝ := z - a * (z + (b : ℝ) + w)
    let vn : ℝ := w + bt * (zn - z)
    ((wl : ℝ) / 10000 ≤ w ∧ w ≤ (wu : ℝ) / 10000) ∧
    ((zl1 : ℝ) / 10000 ≤ zn ∧ zn ≤ (zu1 : ℝ) / 10000) ∧
    ((vl1 : ℝ) / 10000 ≤ vn ∧ vn ≤ (vu1 : ℝ) / 10000) := by
  intro a bt w zn vn
  rcases hstep with ⟨⟨hwl0, hwl_le⟩, hwu_or, hzl1, hzu1, hvl1, hvu1⟩
  have hj_nn : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by positivity
  have hw_lo : (wl : ℝ) / 10000 ≤ w := by
    refine le_min (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hwl0) (by norm_num)) ?_
    have hc : (wl : ℝ) * 4 ≤ (vl : ℝ) * 4 + ((j + 2 : ℕ) : ℝ) * ((zl : ℝ) + 10000) := by
      have h' : (wl : ℝ) * 4 ≤ (vl : ℝ) * 4 + ((j : ℝ) + 2) * ((zl : ℝ) + 10000) := by
        exact_mod_cast hwl_le
      push_cast
      linarith
    have hmul : ((j + 2 : ℕ) : ℝ) * ((zl : ℝ) / 10000 + 1) ≤ ((j + 2 : ℕ) : ℝ) * (z + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hz.1]) hj_nn
    dsimp [w, bt]
    linarith [hv.1, hmul]
  have hw_hi : w ≤ (wu : ℝ) / 10000 := by
    rcases hwu_or with hwu0 | hwu_ge
    · exact (min_le_left _ _).trans (div_nonneg (by exact_mod_cast hwu0) (by norm_num))
    · have hc : (vu : ℝ) * 4 + ((j + 2 : ℕ) : ℝ) * ((zu : ℝ) + 10000) ≤ (wu : ℝ) * 4 := by
        have h' : (vu : ℝ) * 4 + ((j : ℝ) + 2) * ((zu : ℝ) + 10000) ≤ (wu : ℝ) * 4 := by
          exact_mod_cast hwu_ge
        push_cast
        linarith
      have hmul : ((j + 2 : ℕ) : ℝ) * (z + 1) ≤ ((j + 2 : ℕ) : ℝ) * ((zu : ℝ) / 10000 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hz.2]) hj_nn
      refine (min_le_right _ _).trans ?_
      dsimp [bt]
      linarith [hv.2, hmul]
  exact ⟨⟨hw_lo, hw_hi⟩, zv_next_bounds_step hz ⟨hw_lo, hw_hi⟩ hzl1 hzu1 hvl1 hvu1⟩

private lemma botZv_bounds_step {zl zu vl vu zl1 zu1 vl1 vu1 wl wu : ℤ}
    {z v : ℝ} {lam b : ℕ} {j : ℕ}
    (hz : (zl : ℝ) / 10000 ≤ z ∧ z ≤ (zu : ℝ) / 10000)
    (hv : (vl : ℝ) / 10000 ≤ v ∧ v ≤ (vu : ℝ) / 10000)
    (hstep :
      (wl * 4 ≤ vl * 4 + ((j : ℤ) + 2) * (zl + 10000)) ∧
      (vu * 4 + ((j : ℤ) + 2) * (zu + 10000) ≤ wu * 4) ∧
      zl1 * ((j : ℤ) + 2 + 2 * (lam : ℤ)) ≤
        (((j : ℤ) + 2 * (lam : ℤ)) * zl - 2 * (b : ℤ) * 10000 - 2 * wu) ∧
      (((j : ℤ) + 2 * (lam : ℤ)) * zu - 2 * (b : ℤ) * 10000 - 2 * wl ≤
        zu1 * ((j : ℤ) + 2 + 2 * (lam : ℤ))) ∧
      vl1 * (2 * ((j : ℤ) + 2 + 2 * (lam : ℤ))) ≤
        ((2 * ((j : ℤ) + 2 + 2 * (lam : ℤ)) - ((j : ℤ) + 2)) * wl -
          ((j : ℤ) + 2) * zu - ((j : ℤ) + 2) * (b : ℤ) * 10000) ∧
      ((2 * ((j : ℤ) + 2 + 2 * (lam : ℤ)) - ((j : ℤ) + 2)) * wu -
        ((j : ℤ) + 2) * zl - ((j : ℤ) + 2) * (b : ℤ) * 10000 ≤
        vu1 * (2 * ((j : ℤ) + 2 + 2 * (lam : ℤ))))) :
    let a : ℝ := 2 / (((j + 2 : ℕ) : ℝ) + 2 * (lam : ℝ))
    let bt : ℝ := ((j + 2 : ℕ) : ℝ) / 4
    let w : ℝ := v + bt * (z + 1)
    let zn : ℝ := z - a * (z + (b : ℝ) + w)
    let vn : ℝ := w + bt * (zn - z)
    ((wl : ℝ) / 10000 ≤ w ∧ w ≤ (wu : ℝ) / 10000) ∧
    ((zl1 : ℝ) / 10000 ≤ zn ∧ zn ≤ (zu1 : ℝ) / 10000) ∧
    ((vl1 : ℝ) / 10000 ≤ vn ∧ vn ≤ (vu1 : ℝ) / 10000) := by
  intro a bt w zn vn
  rcases hstep with ⟨hwl_le, hwu_ge, hzl1, hzu1, hvl1, hvu1⟩
  have hj_nn : (0 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by positivity
  have hw_lo : (wl : ℝ) / 10000 ≤ w := by
    have hc : (wl : ℝ) * 4 ≤ (vl : ℝ) * 4 + ((j + 2 : ℕ) : ℝ) * ((zl : ℝ) + 10000) := by
      have h' : (wl : ℝ) * 4 ≤ (vl : ℝ) * 4 + ((j : ℝ) + 2) * ((zl : ℝ) + 10000) := by
        exact_mod_cast hwl_le
      push_cast
      linarith
    have hmul : ((j + 2 : ℕ) : ℝ) * ((zl : ℝ) / 10000 + 1) ≤ ((j + 2 : ℕ) : ℝ) * (z + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hz.1]) hj_nn
    dsimp [w, bt]
    linarith [hv.1, hmul]
  have hw_hi : w ≤ (wu : ℝ) / 10000 := by
    have hc : (vu : ℝ) * 4 + ((j + 2 : ℕ) : ℝ) * ((zu : ℝ) + 10000) ≤ (wu : ℝ) * 4 := by
      have h' : (vu : ℝ) * 4 + ((j : ℝ) + 2) * ((zu : ℝ) + 10000) ≤ (wu : ℝ) * 4 := by
        exact_mod_cast hwu_ge
      push_cast
      linarith
    have hmul : ((j + 2 : ℕ) : ℝ) * (z + 1) ≤ ((j + 2 : ℕ) : ℝ) * ((zu : ℝ) / 10000 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hz.2]) hj_nn
    dsimp [w, bt]
    linarith [hv.2, hmul]
  exact ⟨⟨hw_lo, hw_hi⟩, zv_next_bounds_step hz ⟨hw_lo, hw_hi⟩ hzl1 hzu1 hvl1 hvu1⟩

private def nnZvList : List (ℤ × ℤ × ℤ × ℤ) := [
  (0, 0, 0, 0), (-2817, -2816, -1409, -1408), (-5575, -5573, -2069, -2068),
  (-8276, -8273, -2701, -2700), (-10914, -10909, -3843, -3837), (-13433, -13427, -8993, -8978),
  (-15768, -15761, -19087, -19060), (-17845, -17836, -34775, -34734),
  (-19588, -19577, -56346, -56284), (-20924, -20911, -83653, -83565),
  (-21792, -21777, -116076, -115955), (-22147, -22129, -152509, -152348),
  (-21966, -21944, -191388, -191175), (-21253, -21226, -230760, -230481),
  (-20043, -20010, -268402, -268037), (-18401, -18361, -301980, -301506),
  (-16421, -16373, -329237, -328624), (-14222, -14164, -348192, -347406),
  (-11941, -11869, -357349, -356346), (-9721, -9632, -355872, -354589),
  (-7704, -7594, -343710, -342067), (-6019, -5881, -321666, -319562),
  (-4769, -4596, -291393, -288688), (-4025, -3808, -255280, -251798),
  (-3818, -3544, -216290, -211800), (-4136, -3789, -177701, -171899)
]

private def nnWList : List (ℤ × ℤ) := [
  (0, 0), (0, 0), (0, 0), (-546, -541), (-5214, -5200), (-15001, -14975), (-30623, -30582),
  (-52427, -52365), (-80316, -80226), (-113694, -113570), (-151452, -151286), (-191987, -191767),
  (-233269, -232979), (-272959, -272578), (-308574, -308077), (-337685, -337040),
  (-358132, -357302), (-368247, -367185), (-367054, -365691), (-354408, -352657),
  (-331082, -328834), (-298776, -295877), (-260007, -256264), (-217937, -213098),
  (-176107, -169836)
]

private def botZvList : List (ℤ × ℤ × ℤ × ℤ) := [
  (0, 0, 0, 0), (-2059, -2058, 3970, 3971), (-4154, -4152, 8354, 8358),
  (-6271, -6268, 12083, 12090), (-8376, -8372, 14113, 14125), (-10418, -10413, 13487, 13505),
  (-12332, -12325, 9407, 9435), (-14045, -14036, 1320, 1361), (-15481, -15470, -11010, -10949),
  (-16570, -16557, -27432, -27346), (-17256, -17240, -47381, -47262),
  (-17502, -17483, -69879, -69719), (-17298, -17275, -93586, -93374),
  (-16665, -16636, -116894, -116617), (-15654, -15618, -138072, -137708),
  (-14347, -14302, -155426, -154950), (-12850, -12794, -167494, -166870),
  (-11286, -11215, -173218, -172403), (-9783, -9693, -172099, -171032),
  (-8462, -8347, -164289, -162890), (-7427, -7279, -150613, -148772),
  (-6752, -6561, -132519, -130088), (-6475, -6229, -111936, -108717),
  (-6595, -6277, -91075, -86810)
]

private def botWList : List (ℤ × ℤ) := [
  (5000, 5000), (9925, 9928), (14200, 14206), (16744, 16755), (16549, 16567), (12755, 12783),
  (4743, 4785), (-7782, -7720), (-24713, -24624), (-45500, -45377), (-69149, -68982),
  (-94261, -94038), (-119129, -118836), (-141888, -141502), (-160688, -160180),
  (-173901, -173233), (-180319, -179443), (-179327, -178174), (-171014, -169497),
  (-156215, -154211), (-136462, -133806), (-113843, -110313), (-90786, -86091)
]

private def checkNNStepBool (j : ℕ) : Bool :=
  let (zl, zu, vl, vu) := nnZvList.getD j (0, 0, 0, 0)
  let (zl1, zu1, vl1, vu1) := nnZvList.getD (j + 1) (0, 0, 0, 0)
  let (wl, wu) := nnWList.getD j (0, 0)
  (wl ≤ 0) &&
  (wl * 4 ≤ vl * 4 + ((j : ℤ) + 2) * (zl + 10000)) &&
  (0 ≤ wu || vu * 4 + ((j : ℤ) + 2) * (zu + 10000) ≤ wu * 4) &&
  (zl1 * ((j : ℤ) + 142) ≤ ((j : ℤ) + 140) * zl - 400000 - 2 * wu) &&
  (((j : ℤ) + 140) * zu - 400000 - 2 * wl ≤ zu1 * ((j : ℤ) + 142)) &&
  (vl1 * (2 * ((j : ℤ) + 142)) ≤
    (2 * ((j : ℤ) + 142) - ((j : ℤ) + 2)) * wl -
      ((j : ℤ) + 2) * zu - ((j : ℤ) + 2) * 200000) &&
  ((2 * ((j : ℤ) + 142) - ((j : ℤ) + 2)) * wu -
    ((j : ℤ) + 2) * zl - ((j : ℤ) + 2) * 200000 ≤
    vu1 * (2 * ((j : ℤ) + 142)))

private def checkBotStepBool (j : ℕ) : Bool :=
  let (zl, zu, vl, vu) := botZvList.getD j (0, 0, 0, 0)
  let (zl1, zu1, vl1, vu1) := botZvList.getD (j + 1) (0, 0, 0, 0)
  let (wl, wu) := botWList.getD j (0, 0)
  (wl * 4 ≤ vl * 4 + ((j : ℤ) + 2) * (zl + 10000)) &&
  (vu * 4 + ((j : ℤ) + 2) * (zu + 10000) ≤ wu * 4) &&
  (zl1 * ((j : ℤ) + 102) ≤ ((j : ℤ) + 100) * zl - 200000 - 2 * wu) &&
  (((j : ℤ) + 100) * zu - 200000 - 2 * wl ≤ zu1 * ((j : ℤ) + 102)) &&
  (vl1 * (2 * ((j : ℤ) + 102)) ≤
    (2 * ((j : ℤ) + 102) - ((j : ℤ) + 2)) * wl -
      ((j : ℤ) + 2) * zu - ((j : ℤ) + 2) * 100000) &&
  ((2 * ((j : ℤ) + 102) - ((j : ℤ) + 2)) * wu -
    ((j : ℤ) + 2) * zl - ((j : ℤ) + 2) * 100000 ≤
    vu1 * (2 * ((j : ℤ) + 102)))

private lemma nnSteps_all_true : (List.range 25).all checkNNStepBool = true := by decide
private lemma botSteps_all_true : (List.range 23).all checkBotStepBool = true := by decide

private def nnZSumLo : ℤ :=
  (List.range 25).foldl
    (fun (acc : ℤ) (j : ℕ) ↦ acc + ((j : ℤ) + 3) * (nnZvList.getD (j + 1) (0, 0, 0, 0)).1) 0

private def nnWSumHi : ℤ :=
  (List.range 25).foldl
    (fun (acc : ℤ) (j : ℕ) ↦ acc + ((j : ℤ) + 3) * (nnWList.getD j (0, 0)).2) 0

private def botZSumLo : ℤ :=
  (List.range 23).foldl
    (fun (acc : ℤ) (j : ℕ) ↦ acc + ((j : ℤ) + 3) * (botZvList.getD (j + 1) (0, 0, 0, 0)).1) 0

private def botWSumHi : ℤ :=
  (List.range 23).foldl
    (fun (acc : ℤ) (j : ℕ) ↦ acc + ((j : ℤ) + 3) * (botWList.getD j (0, 0)).2) 0

private lemma nn_gap_cert_pos :
    ((nnZSumLo + 20 * 375 * 10000) ≥ 0) ∧
    (0 < nnZSumLo ^ 2 + 40 * (375 * 10000) * nnZSumLo - 2 * 375 * 10000 * nnWSumHi) := by
  dsimp [nnZSumLo, nnWSumHi, nnZvList, nnWList]
  decide

private lemma bot_gap_cert_pos :
    ((botZSumLo + 10 * 322 * 10000) ≥ 0) ∧
    (0 < botZSumLo ^ 2 + 20 * (322 * 10000) * botZSumLo - 2 * 322 * 10000 * botWSumHi) := by
  dsimp [botZSumLo, botWSumHi, botZvList, botWList]
  decide

private lemma foldl_add_sum (k : ℕ) (f : ℕ → ℤ) :
    (List.range k).foldl (fun acc j ↦ acc + f j) 0 = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]

private noncomputable def nnPairSeq : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | m + 1 =>
    let acc := nnPairSeq m
    let a := 2 / (((m + 2 : ℕ) : ℝ) + 140)
    let bt := ((m + 2 : ℕ) : ℝ) / 4
    let w := min 0 (acc.2 + bt * (acc.1 + 1))
    let zn := acc.1 - a * (acc.1 + 20 + w)
    let vn := w + bt * (zn - acc.1)
    (zn, vn)

private noncomputable def botPairSeq : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | m + 1 =>
    let acc := botPairSeq m
    let a := 2 / (((m + 2 : ℕ) : ℝ) + 100)
    let bt := ((m + 2 : ℕ) : ℝ) / 4
    let w := acc.2 + bt * (acc.1 + 1)
    let zn := acc.1 - a * (acc.1 + 10 + w)
    let vn := w + bt * (zn - acc.1)
    (zn, vn)

private lemma nnPairSeq_bounds : ∀ j : ℕ, j ≤ 25 →
    ((nnZvList.getD j (0, 0, 0, 0)).1 : ℝ) / 10000 ≤ (nnPairSeq j).1 ∧
    (nnPairSeq j).1 ≤ ((nnZvList.getD j (0, 0, 0, 0)).2.1 : ℝ) / 10000 ∧
    ((nnZvList.getD j (0, 0, 0, 0)).2.2.1 : ℝ) / 10000 ≤ (nnPairSeq j).2 ∧
    (nnPairSeq j).2 ≤ ((nnZvList.getD j (0, 0, 0, 0)).2.2.2 : ℝ) / 10000 := by
  intro j hj
  induction j with
  | zero => norm_num [nnPairSeq, nnZvList]
  | succ j ih =>
    have hprev := ih (Nat.le_of_succ_le hj)
    have hbool : checkNNStepBool j = true :=
      List.all_eq_true.mp nnSteps_all_true j (List.mem_range.mpr hj)
    dsimp only [checkNNStepBool] at hbool
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbool
    rcases hbool with ⟨⟨⟨⟨⟨⟨hwl0, hwl_le⟩, hwu_or⟩, hzl1⟩, hzu1⟩, hvl1⟩, hvu1⟩
    have hstep := nnZv_bounds_step
      (zl1 := (nnZvList.getD (j + 1) (0, 0, 0, 0)).1)
      (zu1 := (nnZvList.getD (j + 1) (0, 0, 0, 0)).2.1)
      (vl1 := (nnZvList.getD (j + 1) (0, 0, 0, 0)).2.2.1)
      (vu1 := (nnZvList.getD (j + 1) (0, 0, 0, 0)).2.2.2)
      (wl := (nnWList.getD j (0, 0)).1) (wu := (nnWList.getD j (0, 0)).2)
      (lam := 70) (b := 20) (j := j)
      ⟨hprev.1, hprev.2.1⟩ ⟨hprev.2.2.1, hprev.2.2.2⟩
      ⟨⟨hwl0, hwl_le⟩, hwu_or,
        le_trans (le_of_eq (by push_cast; ring)) (hzl1.trans (le_of_eq (by push_cast; ring))),
        le_trans (le_of_eq (by push_cast; ring)) (hzu1.trans (le_of_eq (by push_cast; ring))),
        le_trans (le_of_eq (by push_cast; ring)) (hvl1.trans (le_of_eq (by push_cast; ring))),
        le_trans (le_of_eq (by push_cast; ring)) (hvu1.trans (le_of_eq (by push_cast; ring)))⟩
    dsimp only at hstep
    have hz_eq : (nnPairSeq (j + 1)).1 =
        (nnPairSeq j).1 - 2 / (((j + 2 : ℕ) : ℝ) + 2 * (70 : ℕ)) *
          ((nnPairSeq j).1 + (20 : ℕ) +
            min 0 ((nnPairSeq j).2 + ((j + 2 : ℕ) : ℝ) / 4 * ((nnPairSeq j).1 + 1))) := by
      simp only [nnPairSeq]; ring_nf
    have hv_eq : (nnPairSeq (j + 1)).2 =
        min 0 ((nnPairSeq j).2 + ((j + 2 : ℕ) : ℝ) / 4 * ((nnPairSeq j).1 + 1)) +
          ((j + 2 : ℕ) : ℝ) / 4 * ((nnPairSeq (j + 1)).1 - (nnPairSeq j).1) := by
      simp only [nnPairSeq]
    rw [hv_eq, hz_eq]
    exact ⟨hstep.2.1.1, hstep.2.1.2, hstep.2.2.1, hstep.2.2.2⟩

private lemma nnW_bound (j : ℕ) (hj : j < 25) :
    min 0 ((nnPairSeq j).2 + (((j + 2 : ℕ) : ℝ) / 4) * ((nnPairSeq j).1 + 1)) ≤
      ((nnWList.getD j (0, 0)).2 : ℝ) / 10000 := by
  have hprev := nnPairSeq_bounds j hj.le
  have hbool : checkNNStepBool j = true :=
    List.all_eq_true.mp nnSteps_all_true j (List.mem_range.mpr hj)
  dsimp only [checkNNStepBool] at hbool
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hbool
  rcases hbool with ⟨⟨⟨⟨⟨⟨hwl0, hwl_le⟩, hwu_or⟩, hzl1⟩, hzu1⟩, hvl1⟩, hvu1⟩
  have hstep := nnZv_bounds_step
    (zl1 := (nnZvList.getD (j + 1) (0, 0, 0, 0)).1)
    (zu1 := (nnZvList.getD (j + 1) (0, 0, 0, 0)).2.1)
    (vl1 := (nnZvList.getD (j + 1) (0, 0, 0, 0)).2.2.1)
    (vu1 := (nnZvList.getD (j + 1) (0, 0, 0, 0)).2.2.2)
    (wl := (nnWList.getD j (0, 0)).1) (wu := (nnWList.getD j (0, 0)).2)
    (lam := 70) (b := 20) (j := j)
    ⟨hprev.1, hprev.2.1⟩ ⟨hprev.2.2.1, hprev.2.2.2⟩
    ⟨⟨hwl0, hwl_le⟩, hwu_or,
      le_trans (le_of_eq (by push_cast; ring)) (hzl1.trans (le_of_eq (by push_cast; ring))),
      le_trans (le_of_eq (by push_cast; ring)) (hzu1.trans (le_of_eq (by push_cast; ring))),
      le_trans (le_of_eq (by push_cast; ring)) (hvl1.trans (le_of_eq (by push_cast; ring))),
      le_trans (le_of_eq (by push_cast; ring)) (hvu1.trans (le_of_eq (by push_cast; ring)))⟩
  exact hstep.1.2

private lemma botPairSeq_bounds : ∀ j : ℕ, j ≤ 23 →
    ((botZvList.getD j (0, 0, 0, 0)).1 : ℝ) / 10000 ≤ (botPairSeq j).1 ∧
    (botPairSeq j).1 ≤ ((botZvList.getD j (0, 0, 0, 0)).2.1 : ℝ) / 10000 ∧
    ((botZvList.getD j (0, 0, 0, 0)).2.2.1 : ℝ) / 10000 ≤ (botPairSeq j).2 ∧
    (botPairSeq j).2 ≤ ((botZvList.getD j (0, 0, 0, 0)).2.2.2 : ℝ) / 10000 := by
  intro j hj
  induction j with
  | zero => norm_num [botPairSeq, botZvList]
  | succ j ih =>
    have hprev := ih (Nat.le_of_succ_le hj)
    have hbool : checkBotStepBool j = true :=
      List.all_eq_true.mp botSteps_all_true j (List.mem_range.mpr hj)
    dsimp only [checkBotStepBool] at hbool
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbool
    rcases hbool with ⟨⟨⟨⟨⟨hwl_le, hwu_ge⟩, hzl1⟩, hzu1⟩, hvl1⟩, hvu1⟩
    have hstep := botZv_bounds_step
      (zl1 := (botZvList.getD (j + 1) (0, 0, 0, 0)).1)
      (zu1 := (botZvList.getD (j + 1) (0, 0, 0, 0)).2.1)
      (vl1 := (botZvList.getD (j + 1) (0, 0, 0, 0)).2.2.1)
      (vu1 := (botZvList.getD (j + 1) (0, 0, 0, 0)).2.2.2)
      (wl := (botWList.getD j (0, 0)).1) (wu := (botWList.getD j (0, 0)).2)
      (lam := 50) (b := 10) (j := j)
      ⟨hprev.1, hprev.2.1⟩ ⟨hprev.2.2.1, hprev.2.2.2⟩
      ⟨hwl_le, hwu_ge,
        le_trans (le_of_eq (by push_cast; ring)) (hzl1.trans (le_of_eq (by push_cast; ring))),
        le_trans (le_of_eq (by push_cast; ring)) (hzu1.trans (le_of_eq (by push_cast; ring))),
        le_trans (le_of_eq (by push_cast; ring)) (hvl1.trans (le_of_eq (by push_cast; ring))),
        le_trans (le_of_eq (by push_cast; ring)) (hvu1.trans (le_of_eq (by push_cast; ring)))⟩
    dsimp only at hstep
    have hz_eq : (botPairSeq (j + 1)).1 =
        (botPairSeq j).1 - 2 / (((j + 2 : ℕ) : ℝ) + 2 * (50 : ℕ)) *
          ((botPairSeq j).1 + (10 : ℕ) +
            ((botPairSeq j).2 + ((j + 2 : ℕ) : ℝ) / 4 * ((botPairSeq j).1 + 1))) := by
      simp only [botPairSeq]; ring_nf
    have hv_eq : (botPairSeq (j + 1)).2 =
        ((botPairSeq j).2 + ((j + 2 : ℕ) : ℝ) / 4 * ((botPairSeq j).1 + 1)) +
          ((j + 2 : ℕ) : ℝ) / 4 * ((botPairSeq (j + 1)).1 - (botPairSeq j).1) := by
      simp only [botPairSeq]
    rw [hv_eq, hz_eq]
    exact ⟨hstep.2.1.1, hstep.2.1.2, hstep.2.2.1, hstep.2.2.2⟩

private lemma botW_bound (j : ℕ) (hj : j < 23) :
    (botPairSeq j).2 + (((j + 2 : ℕ) : ℝ) / 4) * ((botPairSeq j).1 + 1) ≤
      ((botWList.getD j (0, 0)).2 : ℝ) / 10000 := by
  have hprev := botPairSeq_bounds j hj.le
  have hbool : checkBotStepBool j = true :=
    List.all_eq_true.mp botSteps_all_true j (List.mem_range.mpr hj)
  dsimp only [checkBotStepBool] at hbool
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbool
  rcases hbool with ⟨⟨⟨⟨⟨hwl_le, hwu_ge⟩, hzl1⟩, hzu1⟩, hvl1⟩, hvu1⟩
  have hstep := botZv_bounds_step
    (zl1 := (botZvList.getD (j + 1) (0, 0, 0, 0)).1)
    (zu1 := (botZvList.getD (j + 1) (0, 0, 0, 0)).2.1)
    (vl1 := (botZvList.getD (j + 1) (0, 0, 0, 0)).2.2.1)
    (vu1 := (botZvList.getD (j + 1) (0, 0, 0, 0)).2.2.2)
    (wl := (botWList.getD j (0, 0)).1) (wu := (botWList.getD j (0, 0)).2)
    (lam := 50) (b := 10) (j := j)
    ⟨hprev.1, hprev.2.1⟩ ⟨hprev.2.2.1, hprev.2.2.2⟩
    ⟨hwl_le, hwu_ge,
      le_trans (le_of_eq (by push_cast; ring)) (hzl1.trans (le_of_eq (by push_cast; ring))),
      le_trans (le_of_eq (by push_cast; ring)) (hzu1.trans (le_of_eq (by push_cast; ring))),
      le_trans (le_of_eq (by push_cast; ring)) (hvl1.trans (le_of_eq (by push_cast; ring))),
      le_trans (le_of_eq (by push_cast; ring)) (hvu1.trans (le_of_eq (by push_cast; ring)))⟩
  exact hstep.1.2

/-- Counterexample with `K = ProperCone.nonnegOrthant (Fin 1)` to the `(j + 2)`-weighted
arbitrary-`(z, w)` primal-dual gap bound for strongly convex PIPG: on `EuclideanSpace ℝ (Fin 1)`
with `D = Set.univ`, `f(z) = (1/2) z² + 20 z`, `H = I₁`, `g = -1`, `μ = 1`, `λ = 70`, and
`σ = 2 > ‖H‖² = 1`, initializing PIPG at `(z¹, v¹) = (0, 0) ∈ D × K°`, at `k = 25` the `(j + 2)`-
weighted primal-dual averages `(z̄²⁵, w̄²⁵) ∈ D × K°` satisfy
`L(z̄²⁵, 0) - L(0, w̄²⁵) > 0 = 4 λ V¹(0, 0) / (μ k (k + 5))`. -/
theorem erratum_stronglyConvex_gap_nonnegOrthant :
    let P : ConicProblem (Fin 1) (Fin 1) :=
      { obj := fun z ↦ (1 / 2 : ℝ) * z.ofLp 0 ^ 2 + 20 * z.ofLp 0
        grad := fun z ↦ WithLp.toLp 2 fun _ ↦ z.ofLp 0 + 20
        constraintMatrix := 1
        constraintVec := WithLp.toLp 2 fun _ ↦ -1
        domain := Set.univ
        cone := ProperCone.nonnegOrthant (Fin 1) }
    let zStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -1
    let wStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -19
    let mu : ℝ := 1
    let lam : ℝ := 70
    let sigma : ℝ := 2
    let alpha : ℕ → ℝ := fun j ↦ 2 / (((j + 2 : ℕ) : ℝ) * mu + 2 * lam)
    let beta : ℕ → ℝ := fun j ↦ ((j + 2 : ℕ) : ℝ) * mu / (2 * sigma)
    let k : ℕ := 25
    let traj := P.pipgIter alpha beta 0 0
    let zBar : EuclideanSpace ℝ (Fin 1) :=
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) •
        ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) • (traj (j + 1)).z
    let wBar : EuclideanSpace ℝ (Fin 1) :=
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) •
        ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) • (traj (j + 1)).w
    let V1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun z w ↦ ((mu + 2 * lam) / 4) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - z‖ ^ 2 +
        (sigma / mu) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - w‖ ^ 2
    P.Assumptions mu lam zStar wStar ∧
      0 < mu ∧
      ‖P.constraintMatrix‖ ^ 2 < sigma ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ P.domain ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ P.polarCone ∧
      zBar ∈ P.domain ∧
      wBar ∈ P.polarCone ∧
      4 * lam * V1 0 0 / (mu * (k : ℝ) * ((k : ℝ) + 5)) <
        P.lagrangian zBar 0 - P.lagrangian 0 wBar := by
  intro P zStar wStar mu lam sigma alpha beta k traj zBar wBar V1
  have hP_eq : P = ceProblem 20 (ProperCone.nonnegOrthant (Fin 1)) := rfl
  have hwStar_mem : fin1Vec (1 - 20) ∈
      (ceProblem 20 (ProperCone.nonnegOrthant (Fin 1))).polarCone := by
    rw [ConicProblem.polarCone_def, ProperCone.mem_polar_iff]
    intro y hy
    have hy_eq : y = fin1Vec (y.ofLp 0) := by ext i; fin_cases i; rfl
    rw [hy_eq, inner_fin1Vec]
    have hy0 : 0 ≤ y.ofLp 0 := hy 0
    linarith
  have hasp : P.Assumptions mu lam zStar wStar :=
    by simpa only [show zStar = fin1Vec (-1) from rfl,
      show wStar = fin1Vec (1 - 20) by ext i; norm_num [wStar, fin1Vec],
      show mu = 1 from rfl, show lam = 70 from rfl, hP_eq] using
      ceProblem_assumptions 20 70 (by norm_num)
        (ProperCone.nonnegOrthant (Fin 1)) hwStar_mem
  have hsigma : ‖P.constraintMatrix‖ ^ 2 < sigma := ceProblem_norm_constraintMatrix 20 _
  have hwBar_mem : wBar ∈ P.polarCone := by
    have hcoeff : (0 : ℝ) ≤ 2 / ((k : ℝ) * ((k : ℝ) + 5)) := by positivity
    refine P.polarCone.smul_mem (P.polarCone.sum_mem fun j _ ↦ ?_) hcoeff
    exact P.polarCone.smul_mem (P.pipgIter_succ_w_mem alpha beta 0 0 j) (by positivity)
  let zSeq : ℕ → ℝ := fun j ↦ (nnPairSeq j).1
  let vSeq : ℕ → ℝ := fun j ↦ (nnPairSeq j).2
  let wSeq : ℕ → ℝ := fun j ↦
    min 0 (vSeq j + (((j + 2 : ℕ) : ℝ) / 4) * (zSeq j + 1))
  have htraj_eq : ∀ j : ℕ,
      (traj j).z = fin1Vec (zSeq j) ∧
      (traj j).v = fin1Vec (vSeq j) ∧
      (j > 0 → (traj j).w = fin1Vec (wSeq (j - 1))) := by
    have hstep_eq : traj = (ceProblem 20 (ProperCone.nonnegOrthant (Fin 1))).pipgIter
        (fun j ↦ 2 / (((j + 2 : ℕ) : ℝ) + 2 * 70))
        (fun j ↦ ((j + 2 : ℕ) : ℝ) / 4) 0 0 := by
      dsimp only [traj, alpha, beta, mu, lam, sigma]
      rw [hP_eq]
      congr 1 <;> funext j <;> ring
    rw [hstep_eq]
    refine ceProblem_pipgIter_eq 20 70 (ProperCone.nonnegOrthant (Fin 1)) (fun x ↦ min 0 x)
      proj_nonnegOrthant_fin1 zSeq vSeq wSeq rfl rfl fun j ↦ ?_
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only [zSeq, vSeq, wSeq, nnPairSeq]; ring
    · simp only [vSeq, zSeq, nnPairSeq]; rfl
  have hsum_z_lo : (nnZSumLo : ℝ) / 10000 ≤
      ∑ j ∈ Finset.range 25, ((j + 3 : ℕ) : ℝ) * zSeq (j + 1) := by
    rw [show (nnZSumLo : ℝ) / 10000 =
        ∑ j ∈ Finset.range 25,
          (((j : ℝ) + 3) * ((nnZvList.getD (j + 1) (0, 0, 0, 0)).1 : ℝ)) / 10000 by
      dsimp only [nnZSumLo]
      rw [foldl_add_sum, ← Finset.sum_div]
      push_cast
      rfl]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hmem := nnPairSeq_bounds (j + 1) (Finset.mem_range.mp hj)
    have hpos : (0 : ℝ) ≤ (j : ℝ) + 3 := by positivity
    rw [div_eq_mul_inv, mul_assoc]
    have hj3 : ((j + 3 : ℕ) : ℝ) = (j : ℝ) + 3 := by push_cast; ring
    rw [hj3, mul_comm ((j : ℝ) + 3) (zSeq (j + 1)), mul_comm ((j : ℝ) + 3) _]
    exact mul_le_mul_of_nonneg_right (by linarith [hmem.1]) hpos
  have hsum_w_hi : ∑ j ∈ Finset.range 25, ((j + 3 : ℕ) : ℝ) * wSeq j ≤
      (nnWSumHi : ℝ) / 10000 := by
    rw [show (nnWSumHi : ℝ) / 10000 =
        ∑ j ∈ Finset.range 25,
          (((j : ℝ) + 3) * ((nnWList.getD j (0, 0)).2 : ℝ)) / 10000 by
      dsimp only [nnWSumHi]
      rw [foldl_add_sum, ← Finset.sum_div]
      push_cast
      rfl]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hmem := nnW_bound j (Finset.mem_range.mp hj)
    have hpos : (0 : ℝ) ≤ (j : ℝ) + 3 := by positivity
    have hj3 : ((j + 3 : ℕ) : ℝ) = (j : ℝ) + 3 := by push_cast; ring
    rw [hj3, div_eq_mul_inv, mul_assoc]
    dsimp only [wSeq, vSeq, zSeq] at *
    exact mul_le_mul_of_nonneg_left (by linarith [hmem]) hpos
  have hgap_eval : P.lagrangian zBar 0 - P.lagrangian 0 wBar =
      (1 / 2 : ℝ) * ((1 / 375 : ℝ) *
          ∑ j ∈ Finset.range 25, ((j + 3 : ℕ) : ℝ) * zSeq (j + 1)) ^ 2 +
        20 * ((1 / 375 : ℝ) *
          ∑ j ∈ Finset.range 25, ((j + 3 : ℕ) : ℝ) * zSeq (j + 1)) -
        (1 / 375 : ℝ) *
          ∑ j ∈ Finset.range 25, ((j + 3 : ℕ) : ℝ) * wSeq j := by
    have h1 := ceProblem_lagrangian_weighted_avg 20 (ProperCone.nonnegOrthant (Fin 1))
      zSeq wSeq (fun j ↦ (traj (j + 1)).z) (fun j ↦ (traj (j + 1)).w)
      (fun j ↦ (htraj_eq (j + 1)).1) (fun j ↦ (htraj_eq (j + 1)).2.2 (Nat.succ_pos j)) 25
    dsimp only at h1
    have hc : (2 : ℝ) / (((25 : ℕ) : ℝ) * (((25 : ℕ) : ℝ) + 5)) = 1 / 375 := by norm_num
    rw [hP_eq]
    dsimp only [zBar, wBar, k]
    rw [hc] at h1 ⊢
    exact h1
  have hV1 : 4 * lam * V1 0 0 / (mu * (k : ℝ) * ((k : ℝ) + 5)) = 0 := by
    simp [V1]
  have hpos_gap : 0 < P.lagrangian zBar 0 - P.lagrangian 0 wBar := by
    rw [hgap_eval]
    set S_z := ∑ j ∈ Finset.range 25, ((j + 3 : ℕ) : ℝ) * zSeq (j + 1)
    set S_w := ∑ j ∈ Finset.range 25, ((j + 3 : ℕ) : ℝ) * wSeq j
    have h1 : ((nnZSumLo : ℝ) / 10000) / 375 + 20 ≥ 0 := by
      have hc : 0 ≤ nnZSumLo + 20 * 375 * 10000 := nn_gap_cert_pos.1
      have hcr : (0 : ℝ) ≤ (nnZSumLo : ℝ) + 20 * 375 * 10000 := by exact_mod_cast hc
      linarith
    have hquad_mono :
        (1 / 2 : ℝ) * ((1 / 375 : ℝ) * ((nnZSumLo : ℝ) / 10000)) ^ 2 +
          20 * ((1 / 375 : ℝ) * ((nnZSumLo : ℝ) / 10000)) ≤
        (1 / 2 : ℝ) * ((1 / 375 : ℝ) * S_z) ^ 2 + 20 * ((1 / 375 : ℝ) * S_z) := by
      have hle : (1 / 375 : ℝ) * ((nnZSumLo : ℝ) / 10000) ≤ (1 / 375 : ℝ) * S_z := by
        linarith
      have hdiff_id : (1 / 2 : ℝ) * ((1 / 375 : ℝ) * S_z) ^ 2 + 20 * ((1 / 375 : ℝ) * S_z) -
          ((1 / 2 : ℝ) * ((1 / 375 : ℝ) * ((nnZSumLo : ℝ) / 10000)) ^ 2 +
            20 * ((1 / 375 : ℝ) * ((nnZSumLo : ℝ) / 10000))) =
          ((1 / 375 : ℝ) * S_z - (1 / 375 : ℝ) * ((nnZSumLo : ℝ) / 10000)) *
            ((1 / 2 : ℝ) * ((1 / 375 : ℝ) * S_z + (1 / 375 : ℝ) * ((nnZSumLo : ℝ) / 10000)) +
              20) := by
        ring
      have hf2 : 0 ≤ (1 / 2 : ℝ) * ((1 / 375 : ℝ) * S_z +
          (1 / 375 : ℝ) * ((nnZSumLo : ℝ) / 10000)) + 20 := by
        linarith
      linarith [mul_nonneg (sub_nonneg.mpr hle) hf2]
    have hcert : 0 < (1 / 2 : ℝ) * ((1 / 375 : ℝ) * ((nnZSumLo : ℝ) / 10000)) ^ 2 +
        20 * ((1 / 375 : ℝ) * ((nnZSumLo : ℝ) / 10000)) -
        (1 / 375 : ℝ) * ((nnWSumHi : ℝ) / 10000) := by
      have hc : (0 : ℝ) < (nnZSumLo : ℝ) ^ 2 + 40 * (375 * 10000) * (nnZSumLo : ℝ) -
          2 * 375 * 10000 * (nnWSumHi : ℝ) := by
        exact_mod_cast nn_gap_cert_pos.2
      have heq : (1 / 2 : ℝ) * ((1 / 375 : ℝ) * ((nnZSumLo : ℝ) / 10000)) ^ 2 +
          20 * ((1 / 375 : ℝ) * ((nnZSumLo : ℝ) / 10000)) -
          (1 / 375 : ℝ) * ((nnWSumHi : ℝ) / 10000) =
          ((nnZSumLo : ℝ) ^ 2 + 40 * (375 * 10000) * (nnZSumLo : ℝ) -
            2 * 375 * 10000 * (nnWSumHi : ℝ)) / (2 * (375 * 10000) ^ 2) := by
        ring
      rw [heq]
      exact div_pos hc (by positivity)
    linarith
  refine ⟨hasp, one_pos, hsigma, Set.mem_univ _, P.polarCone.zero_mem,
    Set.mem_univ _, hwBar_mem, ?_⟩
  rwa [hV1]

/-- Counterexample with equality cone `K = ⊥` to the `(j + 2)`-weighted arbitrary-`(z, w)`
primal-dual gap bound for strongly convex PIPG: on `EuclideanSpace ℝ (Fin 1)` with `D = Set.univ`,
`f(z) = (1/2) z² + 10 z`, `H = I₁`, `g = -1`, `μ = 1`, `λ = 50`, and `σ = 2 > ‖H‖² = 1`,
initializing PIPG at `(z¹, v¹) = (0, 0) ∈ D × K°`, at `k = 23` the `(j + 2)`-weighted primal-dual
averages `(z̄²³, w̄²³) ∈ D × K°` satisfy
`L(z̄²³, 0) - L(0, w̄²³) > 0 = 4 λ V¹(0, 0) / (μ k (k + 5))`. -/
theorem erratum_stronglyConvex_gap_bot :
    let P : ConicProblem (Fin 1) (Fin 1) :=
      { obj := fun z ↦ (1 / 2 : ℝ) * z.ofLp 0 ^ 2 + 10 * z.ofLp 0
        grad := fun z ↦ WithLp.toLp 2 fun _ ↦ z.ofLp 0 + 10
        constraintMatrix := 1
        constraintVec := WithLp.toLp 2 fun _ ↦ -1
        domain := Set.univ
        cone := ⊥ }
    let zStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -1
    let wStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -9
    let mu : ℝ := 1
    let lam : ℝ := 50
    let sigma : ℝ := 2
    let alpha : ℕ → ℝ := fun j ↦ 2 / (((j + 2 : ℕ) : ℝ) * mu + 2 * lam)
    let beta : ℕ → ℝ := fun j ↦ ((j + 2 : ℕ) : ℝ) * mu / (2 * sigma)
    let k : ℕ := 23
    let traj := P.pipgIter alpha beta 0 0
    let zBar : EuclideanSpace ℝ (Fin 1) :=
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) •
        ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) • (traj (j + 1)).z
    let wBar : EuclideanSpace ℝ (Fin 1) :=
      (2 / ((k : ℝ) * ((k : ℝ) + 5))) •
        ∑ j ∈ Finset.range k, ((j + 3 : ℕ) : ℝ) • (traj (j + 1)).w
    let V1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun z w ↦ ((mu + 2 * lam) / 4) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - z‖ ^ 2 +
        (sigma / mu) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - w‖ ^ 2
    P.Assumptions mu lam zStar wStar ∧
      0 < mu ∧
      ‖P.constraintMatrix‖ ^ 2 < sigma ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ P.domain ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ P.polarCone ∧
      zBar ∈ P.domain ∧
      wBar ∈ P.polarCone ∧
      4 * lam * V1 0 0 / (mu * (k : ℝ) * ((k : ℝ) + 5)) <
        P.lagrangian zBar 0 - P.lagrangian 0 wBar := by
  intro P zStar wStar mu lam sigma alpha beta k traj zBar wBar V1
  have hP_eq : P = ceProblem 10 ⊥ := rfl
  have hwStar_mem : fin1Vec (1 - 10) ∈ (ceProblem 10 ⊥).polarCone := by
    rw [ConicProblem.polarCone_def, show (ceProblem 10 ⊥).cone = ⊥ from rfl, ProperCone.polar_bot]
    trivial
  have hasp : P.Assumptions mu lam zStar wStar :=
    by simpa only [show zStar = fin1Vec (-1) from rfl,
      show wStar = fin1Vec (1 - 10) by ext i; norm_num [wStar, fin1Vec],
      show mu = 1 from rfl, show lam = 50 from rfl, hP_eq] using
      ceProblem_assumptions 10 50 (by norm_num) ⊥ hwStar_mem
  have hsigma : ‖P.constraintMatrix‖ ^ 2 < sigma := ceProblem_norm_constraintMatrix 10 _
  have hwBar_mem : wBar ∈ P.polarCone := by
    rw [ConicProblem.polarCone_def, show P.cone = ⊥ from rfl, ProperCone.polar_bot]
    trivial
  let zSeq : ℕ → ℝ := fun j ↦ (botPairSeq j).1
  let vSeq : ℕ → ℝ := fun j ↦ (botPairSeq j).2
  let wSeq : ℕ → ℝ := fun j ↦
    vSeq j + (((j + 2 : ℕ) : ℝ) / 4) * (zSeq j + 1)
  have htraj_eq : ∀ j : ℕ,
      (traj j).z = fin1Vec (zSeq j) ∧
      (traj j).v = fin1Vec (vSeq j) ∧
      (j > 0 → (traj j).w = fin1Vec (wSeq (j - 1))) := by
    have hstep_eq : traj = (ceProblem 10 ⊥).pipgIter
        (fun j ↦ 2 / (((j + 2 : ℕ) : ℝ) + 2 * 50))
        (fun j ↦ ((j + 2 : ℕ) : ℝ) / 4) 0 0 := by
      dsimp only [traj, alpha, beta, mu, lam, sigma]
      rw [hP_eq]
      congr 1 <;> funext j <;> ring
    rw [hstep_eq]
    refine ceProblem_pipgIter_eq 10 50 ⊥ (fun x ↦ x)
      proj_bot_fin1 zSeq vSeq wSeq rfl rfl fun j ↦ ?_
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only [zSeq, vSeq, wSeq, botPairSeq]; ring
    · simp only [vSeq, zSeq, botPairSeq]; rfl
  have hsum_z_lo : (botZSumLo : ℝ) / 10000 ≤
      ∑ j ∈ Finset.range 23, ((j + 3 : ℕ) : ℝ) * zSeq (j + 1) := by
    rw [show (botZSumLo : ℝ) / 10000 =
        ∑ j ∈ Finset.range 23,
          (((j : ℝ) + 3) * ((botZvList.getD (j + 1) (0, 0, 0, 0)).1 : ℝ)) / 10000 by
      dsimp only [botZSumLo]
      rw [foldl_add_sum, ← Finset.sum_div]
      push_cast
      rfl]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hmem := botPairSeq_bounds (j + 1) (Finset.mem_range.mp hj)
    have hpos : (0 : ℝ) ≤ (j : ℝ) + 3 := by positivity
    rw [div_eq_mul_inv, mul_assoc]
    have hj3 : ((j + 3 : ℕ) : ℝ) = (j : ℝ) + 3 := by push_cast; ring
    rw [hj3, mul_comm ((j : ℝ) + 3) (zSeq (j + 1)), mul_comm ((j : ℝ) + 3) _]
    exact mul_le_mul_of_nonneg_right (by linarith [hmem.1]) hpos
  have hsum_w_hi : ∑ j ∈ Finset.range 23, ((j + 3 : ℕ) : ℝ) * wSeq j ≤
      (botWSumHi : ℝ) / 10000 := by
    rw [show (botWSumHi : ℝ) / 10000 =
        ∑ j ∈ Finset.range 23,
          (((j : ℝ) + 3) * ((botWList.getD j (0, 0)).2 : ℝ)) / 10000 by
      dsimp only [botWSumHi]
      rw [foldl_add_sum, ← Finset.sum_div]
      push_cast
      rfl]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hmem := botW_bound j (Finset.mem_range.mp hj)
    have hpos : (0 : ℝ) ≤ (j : ℝ) + 3 := by positivity
    have hj3 : ((j + 3 : ℕ) : ℝ) = (j : ℝ) + 3 := by push_cast; ring
    rw [hj3, div_eq_mul_inv, mul_assoc]
    dsimp only [wSeq, vSeq, zSeq] at *
    exact mul_le_mul_of_nonneg_left (by linarith [hmem]) hpos
  have hgap_eval : P.lagrangian zBar 0 - P.lagrangian 0 wBar =
      (1 / 2 : ℝ) * ((1 / 322 : ℝ) *
          ∑ j ∈ Finset.range 23, ((j + 3 : ℕ) : ℝ) * zSeq (j + 1)) ^ 2 +
        10 * ((1 / 322 : ℝ) *
          ∑ j ∈ Finset.range 23, ((j + 3 : ℕ) : ℝ) * zSeq (j + 1)) -
        (1 / 322 : ℝ) *
          ∑ j ∈ Finset.range 23, ((j + 3 : ℕ) : ℝ) * wSeq j := by
    have h1 := ceProblem_lagrangian_weighted_avg 10 ⊥
      zSeq wSeq (fun j ↦ (traj (j + 1)).z) (fun j ↦ (traj (j + 1)).w)
      (fun j ↦ (htraj_eq (j + 1)).1) (fun j ↦ (htraj_eq (j + 1)).2.2 (Nat.succ_pos j)) 23
    dsimp only at h1
    have hc : (2 : ℝ) / (((23 : ℕ) : ℝ) * (((23 : ℕ) : ℝ) + 5)) = 1 / 322 := by norm_num
    rw [hP_eq]
    dsimp only [zBar, wBar, k]
    rw [hc] at h1 ⊢
    exact h1
  have hV1 : 4 * lam * V1 0 0 / (mu * (k : ℝ) * ((k : ℝ) + 5)) = 0 := by
    simp [V1]
  have hpos_gap : 0 < P.lagrangian zBar 0 - P.lagrangian 0 wBar := by
    rw [hgap_eval]
    set S_z := ∑ j ∈ Finset.range 23, ((j + 3 : ℕ) : ℝ) * zSeq (j + 1)
    set S_w := ∑ j ∈ Finset.range 23, ((j + 3 : ℕ) : ℝ) * wSeq j
    have h1 : ((botZSumLo : ℝ) / 10000) / 322 + 10 ≥ 0 := by
      have hc : 0 ≤ botZSumLo + 10 * 322 * 10000 := bot_gap_cert_pos.1
      have hcr : (0 : ℝ) ≤ (botZSumLo : ℝ) + 10 * 322 * 10000 := by exact_mod_cast hc
      linarith
    have hquad_mono :
        (1 / 2 : ℝ) * ((1 / 322 : ℝ) * ((botZSumLo : ℝ) / 10000)) ^ 2 +
          10 * ((1 / 322 : ℝ) * ((botZSumLo : ℝ) / 10000)) ≤
        (1 / 2 : ℝ) * ((1 / 322 : ℝ) * S_z) ^ 2 + 10 * ((1 / 322 : ℝ) * S_z) := by
      have hle : (1 / 322 : ℝ) * ((botZSumLo : ℝ) / 10000) ≤ (1 / 322 : ℝ) * S_z := by
        linarith
      have hdiff_id : (1 / 2 : ℝ) * ((1 / 322 : ℝ) * S_z) ^ 2 + 10 * ((1 / 322 : ℝ) * S_z) -
          ((1 / 2 : ℝ) * ((1 / 322 : ℝ) * ((botZSumLo : ℝ) / 10000)) ^ 2 +
            10 * ((1 / 322 : ℝ) * ((botZSumLo : ℝ) / 10000))) =
          ((1 / 322 : ℝ) * S_z - (1 / 322 : ℝ) * ((botZSumLo : ℝ) / 10000)) *
            ((1 / 2 : ℝ) * ((1 / 322 : ℝ) * S_z + (1 / 322 : ℝ) * ((botZSumLo : ℝ) / 10000)) +
              10) := by
        ring
      have hf2 : 0 ≤ (1 / 2 : ℝ) * ((1 / 322 : ℝ) * S_z +
          (1 / 322 : ℝ) * ((botZSumLo : ℝ) / 10000)) + 10 := by
        linarith
      linarith [mul_nonneg (sub_nonneg.mpr hle) hf2]
    have hcert : 0 < (1 / 2 : ℝ) * ((1 / 322 : ℝ) * ((botZSumLo : ℝ) / 10000)) ^ 2 +
        10 * ((1 / 322 : ℝ) * ((botZSumLo : ℝ) / 10000)) -
        (1 / 322 : ℝ) * ((botWSumHi : ℝ) / 10000) := by
      have hc : (0 : ℝ) < (botZSumLo : ℝ) ^ 2 + 20 * (322 * 10000) * (botZSumLo : ℝ) -
          2 * 322 * 10000 * (botWSumHi : ℝ) := by
        exact_mod_cast bot_gap_cert_pos.2
      have heq : (1 / 2 : ℝ) * ((1 / 322 : ℝ) * ((botZSumLo : ℝ) / 10000)) ^ 2 +
          10 * ((1 / 322 : ℝ) * ((botZSumLo : ℝ) / 10000)) -
          (1 / 322 : ℝ) * ((botWSumHi : ℝ) / 10000) =
          ((botZSumLo : ℝ) ^ 2 + 20 * (322 * 10000) * (botZSumLo : ℝ) -
            2 * 322 * 10000 * (botWSumHi : ℝ)) / (2 * (322 * 10000) ^ 2) := by
        ring
      rw [heq]
      exact div_pos hc (by positivity)
    linarith
  refine ⟨hasp, one_pos, hsigma, Set.mem_univ _, P.polarCone.zero_mem,
    Set.mem_univ _, hwBar_mem, ?_⟩
  rwa [hV1]

end StronglyConvexErratum

/-! ### Erratum 2: Condensed quadratic cost vector `p` in `Appendix \ref{app: matrices}` -/

section AppendixMatrixErratum

open scoped Matrix Kronecker

private lemma scalarMat_posDef {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
  refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm], fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := by
    intro h0
    exact hx (Finsupp.ext fun i ↦ by fin_cases i; exact h0)
  have hsupp : x.support = {0} := by
    ext i
    fin_cases i
    simp [hx0]
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j * xj) = c * (x 0) ^ 2 := by
    simp only [Finsupp.sum, hsupp, Finset.sum_singleton, star_trivial,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    ring
  rw [hsum]
  exact mul_pos hc (sq_pos_of_ne_zero hx0)

/-- Counterexample on genuine `MPCProblem` and `ConicProblem` carriers (`τ = 1`,
`n_x = n_u = p_x = p_u = 1`, `Q = 2 I₁ ≻ 0`, `R = 3 I₁ ≻ 0`, `x₀ = 0`, dynamics `x₁ = u₀`, and
constant reference `x̂₁ = 1, û_t ≡ 1`): `(x₁, u₀) = (1, 1)` uniquely minimizes `M.mpcObj` and the
repaired reduction `M.toConicProblem` with optimal value `0`, whereas the unadjusted condensed
`ConicProblem` `P_raw` with `f_raw(z) = (1/2) ⟪z, P z⟫ + ⟪p_raw, z⟫` and
`p_raw = M.refStackedVec = [1, 1]` evaluates to `9/2` at `(1, 1)` and attains its global
constrained minimum at `(-2/5, -2/5)` with value `-2/5 < 9/2`, so `(1, 1)` is not optimal for
`P_raw`. -/
theorem erratum_appendix_mpc_quadratic_mismatch :
    let v1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 fun _ ↦ r
    let M : MPCProblem (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 :=
      { stateMat := 0
        inputMat := 1
        affineVec := fun _ ↦ 0
        initState := 0
        stateWeight := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
        inputWeight := (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
        refState := fun _ ↦ v1 1
        refInput := fun _ ↦ v1 1
        inputRateBound := 0
        stateConMat := fun _ ↦ 0
        stateConVec := fun _ ↦ 0
        inputConMat := fun _ ↦ 0
        inputConVec := fun _ ↦ 0
        stateSet := Set.univ
        inputSet := Set.univ }
    let pRaw : EuclideanSpace ℝ (MPCProblem.PrimalIdx (Fin 1) (Fin 1) 1) := M.refStackedVec
    let P_raw : ConicProblem
        (MPCProblem.PrimalIdx (Fin 1) (Fin 1) 1)
        (MPCProblem.DualIdx (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1) :=
      { obj := fun z ↦
          (1 / 2 : ℝ) * ⟪z, WithLp.toLp 2 (M.condensedHessian *ᵥ z.ofLp)⟫_ℝ + ⟪pRaw, z⟫_ℝ
        grad := fun z ↦ WithLp.toLp 2 (M.condensedHessian *ᵥ z.ofLp) + pRaw
        constraintMatrix := M.condensedConstraintMatrix
        constraintVec := M.condensedConstraintVec
        domain := M.condensedDomain
        cone := MPCProblem.condensedCone (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 }
    let zStarMPC : EuclideanSpace ℝ (MPCProblem.PrimalIdx (Fin 1) (Fin 1) 1) :=
      MPCProblem.packPrimal (fun _ ↦ v1 1) (fun _ ↦ v1 1)
    let zStarApp : EuclideanSpace ℝ (MPCProblem.PrimalIdx (Fin 1) (Fin 1) 1) :=
      MPCProblem.packPrimal (fun _ ↦ v1 (-2 / 5)) (fun _ ↦ v1 (-2 / 5))
    M.stateWeight.PosDef ∧
      M.inputWeight.PosDef ∧
      M.IsMPCOptimal (fun _ ↦ v1 1) (fun _ ↦ v1 1) ∧
      M.toConicProblem.IsOptimal zStarMPC ∧
      M.toConicProblem.obj zStarMPC = 0 ∧
      P_raw.obj zStarMPC = 9 / 2 ∧
      P_raw.IsOptimal zStarApp ∧
      ¬ P_raw.IsOptimal zStarMPC := by
  intro v1 M pRaw P_raw zStarMPC zStarApp
  have hQpos : M.stateWeight.PosDef := scalarMat_posDef (by norm_num)
  have hRpos : M.inputWeight.PosDef := scalarMat_posDef (by norm_num)
  have hfeas_pair : ∀ r : ℝ, M.IsMPCFeasible (fun _ ↦ v1 r) (fun _ ↦ v1 r) := by
    intro r
    refine ⟨fun t ↦ ?_, fun t ↦ Fin.elim0 t, fun _ _ ↦ by simp [M], fun _ _ ↦ by simp [M],
      fun _ ↦ trivial, fun _ ↦ trivial⟩
    fin_cases t
    ext i
    fin_cases i
    simp [M, v1]
  have hfeas_eq : ∀ z : EuclideanSpace ℝ (MPCProblem.PrimalIdx (Fin 1) (Fin 1) 1),
      P_raw.IsFeasible z →
      z.ofLp (Sum.inl (0, 0)) = z.ofLp (Sum.inr (0, 0)) := by
    intro z hz
    have hzM : M.toConicProblem.IsFeasible z := hz
    rw [M.isFeasible_toConicProblem_iff] at hzM
    have hdyn := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) (hzM.1 0)
    simpa [M] using hdyn
  have hobj_mpc_zero : M.mpcObj (fun _ ↦ v1 1) (fun _ ↦ v1 1) = 0 := by
    simp [MPCProblem.mpcObj_def, M]
  have hopt_mpc : M.IsMPCOptimal (fun _ ↦ v1 1) (fun _ ↦ v1 1) := by
    refine ⟨hfeas_pair 1, fun x u _ ↦ ?_⟩
    rw [hobj_mpc_zero, MPCProblem.mpcObj_def]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ add_nonneg ?_ ?_)
    · simp only [M, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, RCLike.conj_to_real,
        Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      nlinarith [sq_nonneg ((x t - v1 1).ofLp 0)]
    · simp only [M, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, RCLike.conj_to_real,
        Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      nlinarith [sq_nonneg ((u t - v1 1).ofLp 0)]
  have hopt_toConic : M.toConicProblem.IsOptimal zStarMPC := by
    rw [M.isOptimal_toConicProblem_iff hQpos.isHermitian.isSymm hRpos.isHermitian.isSymm]
    simpa only [zStarMPC, MPCProblem.unpackState_packPrimal_eq,
      MPCProblem.unpackInput_packPrimal_eq] using hopt_mpc
  have htoConic_zero : M.toConicProblem.obj zStarMPC = 0 := by
    rw [M.toConicProblem_obj_eq_mpcObj hQpos.isHermitian.isSymm hRpos.isHermitian.isSymm]
    simpa only [zStarMPC, MPCProblem.unpackState_packPrimal_eq,
      MPCProblem.unpackInput_packPrimal_eq] using hobj_mpc_zero
  have hraw_eval : ∀ z : EuclideanSpace ℝ (MPCProblem.PrimalIdx (Fin 1) (Fin 1) 1),
      P_raw.obj z =
        (1 / 2 : ℝ) * (2 * z.ofLp (Sum.inl (0, 0)) ^ 2 + 3 * z.ofLp (Sum.inr (0, 0)) ^ 2) +
          z.ofLp (Sum.inl (0, 0)) + z.ofLp (Sum.inr (0, 0)) := by
    intro z
    dsimp only [P_raw, pRaw]
    rw [MPCProblem.refStackedVec_def, MPCProblem.condensedHessian_def]
    simp [M, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, v1,
      Matrix.mulVec, dotProduct]
    ring
  have hraw_zStarMPC : P_raw.obj zStarMPC = 9 / 2 := by
    rw [hraw_eval]
    norm_num [zStarMPC, v1]
  have hraw_zStarApp : P_raw.obj zStarApp = -2 / 5 := by
    rw [hraw_eval]
    norm_num [zStarApp, v1]
  have hfeas_app : P_raw.IsFeasible zStarApp := by
    change M.toConicProblem.IsFeasible zStarApp
    rw [M.isFeasible_toConicProblem_iff]
    simpa only [zStarApp, MPCProblem.unpackState_packPrimal_eq,
      MPCProblem.unpackInput_packPrimal_eq] using hfeas_pair (-2 / 5)
  have hopt_raw : P_raw.IsOptimal zStarApp := by
    rw [ConicProblem.isOptimal_iff]
    refine ⟨hfeas_app, fun z hz ↦ ?_⟩
    have heq := hfeas_eq z hz
    rw [hraw_zStarApp, hraw_eval z, heq]
    nlinarith [sq_nonneg (z.ofLp (Sum.inr (0, 0)) + 2 / 5)]
  have hnot_opt : ¬ P_raw.IsOptimal zStarMPC := by
    intro hopt
    rw [ConicProblem.isOptimal_iff] at hopt
    have hle := hopt.2 zStarApp hfeas_app
    rw [hraw_zStarMPC, hraw_zStarApp] at hle
    linarith
  exact ⟨hQpos, hRpos, hopt_mpc, hopt_toConic, htoConic_zero, hraw_zStarMPC, hopt_raw, hnot_opt⟩

end AppendixMatrixErratum

end Papers.arxiv_2108_10260
