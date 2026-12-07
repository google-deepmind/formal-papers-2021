module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Don Estep, Trevor
   Giannini, Zachary Stevens, Simon Tavener, "Error estimation for the time to a threshold value
   in evolutionary partial differential equations", arXiv:2111.09834v3,
   https://arxiv.org/abs/2111.09834, DOI: https://doi.org/10.1007/s10543-023-00947-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09834.ThresholdQoI
public import Papers.arxiv_2111_09834.VariationalFormulation

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Error Representation for Time-to-Threshold Quantities of Interest

Formalization of Section 3.1 (`\S 3.1`) and its pointwise reaction/remainder machinery from
Chaudhry, Estep, Giannini, Stevens, and Tavener, *"Error estimation for the time to a threshold
value in evolutionary partial differential equations"*
(`PDE_NSQOI_BIT.tex`).

## Main declarations

* **Reaction Jacobian and Taylor remainders**: `reactionJacobian`,
  `reactionJacobian_euclideanSpace_coord`, `inner_reactionJacobian_adjoint_euclideanSpace`,
  `norm_reactionTaylorRem_pointwise_le`, `isBigO_reactionTaylorRem_pointwise`, `reactionLp`,
  `reactionLp_of_state_indep`, `temporalTaylorRem`, `norm_temporalTaylorRem_le`,
  `isBigO_temporalTaylorRem`, `reactionTaylorRem`, `norm_reactionTaylorRem_le`,
  `jacobianAdjointLp`, `spatialInner_jacobianAdjointLp`, `spatialInner_reactionLp_expand`.
* **Section 3.1 (`thm:NS_error_rep`, `cor:lin_err`)**: `wQoI`, `wQoI_sub_eq_zero_of_crossing`,
  `rearrange_taylor_qoi_eq_zero`, `qoiError_eq_neg_div_ut`, `errorRepDenom`,
  `spatialInner_ut_eq_neg_errorRepDenom_sub_rem`, `qoiError_mul_denom_eq`, `qoiError_eq_err_rep`,
  `ns_error_rep`, `qoiError_eq_err_rep_linear`.

## Source correspondence

`PDE_NSQOI_BIT.tex`: `\S 3.1`.

## Formalization Notes

**Missing transversality guard in Eq. (15) and Eq. (21)** (`Theorem 3.1` and `Corollary 1`):
both formulas divide by `D(U, t_c) - (w, R_2)` without assuming it nonzero; we supply both the
unconditional product identity `qoiError_mul_denom_eq` and the `≠ 0`-guarded division identities
`qoiError_eq_err_rep` and `qoiError_eq_err_rep_linear` (with compiling counterexample and repair in
`Errata.lean` and `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_09834

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

private theorem dite_toLp_coeFn {α H : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup H] {g : α → H} (h : MemLp g 2 ν) :
    ((by classical exact if hm : MemLp g 2 ν then hm.toLp g else 0 : Lp H 2 ν) : α → H) =ᵐ[ν]
      g := by
  classical
  split_ifs
  exact h.coeFn_toLp

private theorem dite_toLp_of_zero {α H : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup H] {g : α → H} (hg : g = 0) :
    (by classical exact if hm : MemLp g 2 ν then hm.toLp g else 0 : Lp H 2 ν) = 0 :=
  Lp.ext ((dite_toLp_coeFn (by rw [hg]; exact MemLp.zero)).trans
    (by rw [hg]; exact (Lp.coeFn_zero H 2 ν).symm))

private theorem norm_le_half_mul_sq_of_right_deriv {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {h h' : ℝ → H} {a b M : ℝ} (hab : a ≤ b) (hc : ContinuousOn h (Set.Icc a b))
    (hd : ∀ s ∈ Set.Ico a b, HasDerivWithinAt h (h' s) (Set.Ici s) s) (ha : h a = 0)
    (hbd : ∀ s ∈ Set.Ico a b, ‖h' s‖ ≤ M * (s - a)) : ‖h b‖ ≤ (1 / 2) * M * (b - a) ^ 2 := by
  let B : ℝ → ℝ := fun s ↦ (1 / 2) * M * (s - a) ^ 2
  have hB : ∀ s : ℝ, HasDerivAt B (M * (s - a)) s := fun s ↦ by
    have hd1 := ((hasDerivAt_id s).sub_const a).pow 2 |>.const_mul ((1 / 2) * M)
    dsimp only [id_eq] at hd1
    convert hd1 using 1
    ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hc hd (by simp [ha, B]) hB hbd
    (right_mem_Icc.mpr hab)

/-! ### 1. Pointwise Reaction, Jacobian, and Taylor Remainders -/

section PointwiseJacobian

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise Fréchet Jacobian `D_u f(z, x, t) : F →L[ℝ] F` in the state variable. -/
def reactionJacobian (f : F → E → ℝ → F) (z : F) (x : E) (t : ℝ) : F →L[ℝ] F :=
  fderiv ℝ (fun y ↦ f y x t) z

theorem reactionJacobian_def (f : F → E → ℝ → F) (z : F) (x : E) (t : ℝ) :
    reactionJacobian f z x t = fderiv ℝ (fun y ↦ f y x t) z := by rfl

@[simp]
theorem reactionJacobian_of_state_indep (g : E → ℝ → F) (z : F) (x : E) (t : ℝ) :
    reactionJacobian (fun _ ↦ g) z x t = 0 := by simp [reactionJacobian_def]

/-- Entrywise partial derivative characterization of `reactionJacobian` on `EuclideanSpace`. -/
theorem reactionJacobian_euclideanSpace_coord {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → E → ℝ → EuclideanSpace ℝ (Fin m))
    {z : EuclideanSpace ℝ (Fin m)} {x : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f y x t) z) (i j : Fin m) :
    reactionJacobian f z x t (EuclideanSpace.basisFun (Fin m) ℝ j) i =
      deriv (fun s : ℝ ↦ f (z + s • EuclideanSpace.basisFun (Fin m) ℝ j) x t i) 0 := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let P : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : HasFDerivAt (fun y ↦ P (f y x t)) (P.comp (reactionJacobian f z x t))
      (z + (0 : ℝ) • b j) := by
    rw [zero_smul, add_zero]
    exact P.hasFDerivAt.comp z hf.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • b j) (b j) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (b j)).const_add z
    dsimp only [id_eq] at h1
    exact h1.congr_deriv (one_smul ℝ (b j))
  exact (hcomp.comp_hasDerivAt 0 hline).deriv.symm

/-- On `EuclideanSpace ℝ (Fin m)`, `⟪(reactionJacobian f z x t).adjoint w_x, e_x⟫_ℝ` equals
`(Jᵀ *ᵥ w_x.ofLp) ⬝ᵥ e_x.ofLp` with entries `J i j = ∂f_i/∂u_j`. -/
theorem inner_reactionJacobian_adjoint_euclideanSpace {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → E → ℝ → EuclideanSpace ℝ (Fin m))
    {z : EuclideanSpace ℝ (Fin m)} {x : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f y x t) z) (w_x e_x : EuclideanSpace ℝ (Fin m)) :
    let J : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
      deriv (fun s : ℝ ↦ f (z + s • EuclideanSpace.basisFun (Fin m) ℝ j) x t i) 0
    ⟪(reactionJacobian f z x t).adjoint w_x, e_x⟫_ℝ = (Jᵀ *ᵥ w_x.ofLp) ⬝ᵥ e_x.ofLp := by
  intro J
  have hcoord : ∀ j : Fin m, ((reactionJacobian f z x t).adjoint w_x) j = (Jᵀ *ᵥ w_x.ofLp) j :=
    fun j ↦ by
      rw [← EuclideanSpace.basisFun_inner (Fin m) ℝ ((reactionJacobian f z x t).adjoint w_x) j,
        ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
      dsimp only [J]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [reactionJacobian_euclideanSpace_coord f hf i j, mul_comm]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j, mul_comm]

/-- Pointwise quadratic remainder bound for `C¹` reactions with `K`-Lipschitz Jacobian. -/
theorem norm_reactionTaylorRem_pointwise_le {f : F → E → ℝ → F} {u_x U_x : F} {x : E} {t : ℝ}
    {K : NNReal} (hc : ContDiff ℝ 1 (fun z ↦ f z x t))
    (hlip : LipschitzWith K (fun z ↦ reactionJacobian f z x t)) :
    ‖f u_x x t - f U_x x t - reactionJacobian f U_x x t (u_x - U_x)‖ ≤
      (1 / 2) * (K : ℝ) * ‖u_x - U_x‖ ^ 2 := by
  let g : ℝ → F := fun s ↦
    f (U_x + s • (u_x - U_x)) x t - f U_x x t - s • reactionJacobian f U_x x t (u_x - U_x)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (((hc.differentiable one_ne_zero).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub continuous_const).sub
      (continuous_id.smul continuous_const) |>.continuousOn
  have hg_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt g
      ((reactionJacobian f (U_x + s • (u_x - U_x)) x t -
        reactionJacobian f U_x x t) (u_x - U_x)) (Set.Ici s) s := fun s _ ↦ by
    have hz : HasDerivAt (fun r : ℝ ↦ U_x + r • (u_x - U_x)) (u_x - U_x) s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const (u_x - U_x)).const_add U_x
    have h2 : HasDerivAt (fun r : ℝ ↦ r • reactionJacobian f U_x x t (u_x - U_x))
        (reactionJacobian f U_x x t (u_x - U_x)) s := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const _
    have h1 : HasDerivAt (fun r : ℝ ↦ f (U_x + r • (u_x - U_x)) x t - f U_x x t)
        (reactionJacobian f (U_x + s • (u_x - U_x)) x t (u_x - U_x)) s :=
      ((hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hz).sub_const _
    simpa only [sub_apply] using (h1.fun_sub h2).hasDerivWithinAt
  have hres := norm_le_half_mul_sq_of_right_deriv zero_le_one hg_cont hg_deriv (by simp [g])
    fun s hs ↦ by
      have h2 := hlip.dist_le_mul (U_x + s • (u_x - U_x)) U_x
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs.1] at h2
      calc _ ≤ ‖reactionJacobian f (U_x + s • (u_x - U_x)) x t - reactionJacobian f U_x x t‖ *
            ‖u_x - U_x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((K : ℝ) * (s * ‖u_x - U_x‖)) * ‖u_x - U_x‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = (K : ℝ) * ‖u_x - U_x‖ ^ 2 * (s - 0) := by ring
  simpa [g] using hres.trans_eq (by ring)

/-- Asymptotic pointwise quadratic bound `R₂(u_x) = O((u_x - U_x)²)`
as `u_x → U_x` for `C¹` reactions with `K`-Lipschitz Jacobian. -/
theorem isBigO_reactionTaylorRem_pointwise {f : F → E → ℝ → F} {U_x : F} {x : E} {t : ℝ}
    {K : NNReal} (hc : ContDiff ℝ 1 (fun z ↦ f z x t))
    (hlip : LipschitzWith K (fun z ↦ reactionJacobian f z x t)) :
    (fun u_x : F ↦
      f u_x x t - f U_x x t - reactionJacobian f U_x x t (u_x - U_x)) =O[𝓝 U_x]
      fun u_x ↦ ‖u_x - U_x‖ ^ 2 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(1 / 2) * (K : ℝ), Filter.Eventually.of_forall fun u_x ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_reactionTaylorRem_pointwise_le hc hlip

end PointwiseJacobian

section PointwiseOps

variable {E F W : Type*} [MeasurableSpace E] [TopologicalSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Lift `x ↦ f (ι v x) x t` into `Lp F 2 (μ.restrict Ω)`, defaulting to `0` if not in `L²`. -/
def reactionLp (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (v : W) (t : ℝ) : Lp F 2 (μ.restrict Ω) := by
  classical
  exact if h : MemLp (fun x ↦ f (ι v x) x t) 2 (μ.restrict Ω) then h.toLp _ else 0

theorem reactionLp_def (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (v : W) (t : ℝ) : reactionLp μ Ω ι f v t =
      (by classical exact (if h : MemLp (fun x ↦ f (ι v x) x t) 2 (μ.restrict Ω) then
        h.toLp _ else 0)) := by rfl

/-- Almost-everywhere representative of `reactionLp μ Ω ι f v t` under `MemLp`. -/
theorem coeFn_reactionLp (μ : Measure E) (Ω : Opens E) {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)}
    {f : F → E → ℝ → F} {v : W} {t : ℝ} (h : MemLp (fun x ↦ f (ι v x) x t) 2 (μ.restrict Ω)) :
    reactionLp μ Ω ι f v t =ᵐ[μ.restrict Ω] fun x ↦ f (ι v x) x t := by
  rw [reactionLp_def]
  exact dite_toLp_coeFn h

/-- For state-independent `Lp` forcing `g : ℝ → Lp F 2 (μ.restrict Ω)`, `reactionLp` is `g t`. -/
theorem reactionLp_of_state_indep (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (g : ℝ → Lp F 2 (μ.restrict Ω)) (v : W) (t : ℝ) :
    reactionLp μ Ω ι (fun _ x t ↦ g t x) v t = g t :=
  Lp.ext ((coeFn_reactionLp μ Ω (Lp.memLp (g t))).trans .rfl)

/-- Temporal Taylor remainder `R₁ = ι(u(t_t)) - ι(u(t_c)) - (t_t - t_c) • ι(u_t(t_c))`. -/
def temporalTaylorRem {μ : Measure E} {Ω : Opens E} (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (u u_t : ℝ → W) (t_c t_t : ℝ) : Lp F 2 (μ.restrict Ω) :=
  ι (u t_t) - ι (u t_c) - (t_t - t_c) • ι (u_t t_c)

theorem temporalTaylorRem_def {μ : Measure E} {Ω : Opens E} (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (u u_t : ℝ → W) (t_c t_t : ℝ) :
    temporalTaylorRem ι u u_t t_c t_t = ι (u t_t) - ι (u t_c) - (t_t - t_c) • ι (u_t t_c) := by rfl

/-- Quadratic bound `‖temporalTaylorRem ι u u_t t_c t_t‖ ≤ (1 / 2) * M * (t_t - t_c) ^ 2`. -/
theorem norm_temporalTaylorRem_le {μ : Measure E} {Ω : Opens E}
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {u u_t : ℝ → W} {t_c t_t M : ℝ}
    (hderiv : ∀ s ∈ Set.uIcc t_c t_t,
      HasDerivWithinAt (fun r ↦ ι (u r)) (ι (u_t s)) (Set.uIcc t_c t_t) s)
    (hlip : ∀ s ∈ Set.uIcc t_c t_t, ‖ι (u_t s) - ι (u_t t_c)‖ ≤ M * |s - t_c|) :
    ‖temporalTaylorRem ι u u_t t_c t_t‖ ≤ (1 / 2) * M * (t_t - t_c) ^ 2 := by
  rw [temporalTaylorRem_def]
  let h : ℝ → Lp F 2 (μ.restrict Ω) := fun s ↦ ι (u s) - ι (u t_c) - (s - t_c) • ι (u_t t_c)
  have hh : ∀ s ∈ Set.uIcc t_c t_t,
      HasDerivWithinAt h (ι (u_t s) - ι (u_t t_c)) (Set.uIcc t_c t_t) s := fun s hs ↦ by
    have h1 := ((hasDerivAt_id s).sub_const t_c).smul_const (ι (u_t t_c))
    dsimp only [id_eq] at h1
    rw [one_smul] at h1
    exact ((hderiv s hs).sub_const _).sub h1.hasDerivWithinAt
  rcases lt_trichotomy t_c t_t with hlt | rfl | hgt
  · rw [Set.uIcc_of_le hlt.le] at hh hlip
    exact norm_le_half_mul_sq_of_right_deriv hlt.le (fun s hs ↦ (hh s hs).continuousWithinAt)
      (fun s hs ↦ (hh s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Set.Ici s) (isOpen_Iio.mem_nhds hs.2))
        fun r hr ↦ ⟨hs.1.trans hr.1, hr.2.le⟩)) (by simp [h]) fun s hs ↦ by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hs.1)] using hlip s ⟨hs.1, hs.2.le⟩
  · simp
  · rw [Set.uIcc_of_ge hgt.le] at hh hlip
    let k : ℝ → Lp F 2 (μ.restrict Ω) := fun r ↦ h (t_c - r)
    have hk_d : ∀ r ∈ Set.Ico (0 : ℝ) (t_c - t_t),
        HasDerivWithinAt k (-(ι (u_t (t_c - r)) - ι (u_t t_c))) (Set.Ici r) r := fun r hr ↦ by
      have hcomp : HasDerivWithinAt k ((-1 : ℝ) • (ι (u_t (t_c - r)) - ι (u_t t_c)))
          (Set.Icc 0 (t_c - t_t)) r :=
        (hh (t_c - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩).scomp r
          ((hasDerivAt_id r).const_sub t_c).hasDerivWithinAt
          fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [neg_one_smul] at hcomp
      exact hcomp.mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin (Set.Ici r) (isOpen_Iio.mem_nhds hr.2))
        fun y hy ↦ ⟨hr.1.trans hy.1, hy.2.le⟩)
    have h_cont : ContinuousOn h (Set.Icc t_t t_c) := fun s hs ↦ (hh s hs).continuousWithinAt
    have hk_cont : ContinuousOn k (Set.Icc 0 (t_c - t_t)) :=
      h_cont.comp (by fun_prop : Continuous fun r : ℝ ↦ t_c - r).continuousOn
        fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hres := norm_le_half_mul_sq_of_right_deriv (sub_pos.mpr hgt).le hk_cont hk_d
      (by simp [k, h]) fun r hr ↦ by
        rw [norm_neg]
        simpa [sub_sub_cancel_left, abs_neg, abs_of_nonneg hr.1] using
          hlip (t_c - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hk_end : k (t_c - t_t) = ι (u t_t) - ι (u t_c) - (t_t - t_c) • ι (u_t t_c) := by
      dsimp only [k, h]
      rw [sub_sub_cancel]
    exact (hres.trans_eq (by ring)).trans_eq' (congrArg norm hk_end)

/-- Asymptotic bound `temporalTaylorRem ι u u_t t_c t =O[𝓝 t_c] (t - t_c) ^ 2`. -/
theorem isBigO_temporalTaylorRem {μ : Measure E} {Ω : Opens E}
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {u u_t : ℝ → W} {t_c : ℝ}
    (hd : ∀ᶠ s in 𝓝 t_c, HasDerivAt (fun r ↦ ι (u r)) (ι (u_t s)) s)
    (hlip : (fun s ↦ ι (u_t s) - ι (u_t t_c)) =O[𝓝 t_c] fun s ↦ s - t_c) :
    (fun t ↦ temporalTaylorRem ι u u_t t_c t) =O[𝓝 t_c] fun t ↦ (t - t_c) ^ 2 := by
  rw [Asymptotics.isBigO_iff] at hlip ⊢
  obtain ⟨M, hM⟩ := hlip
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp (hd.and hM)
  refine ⟨(1 / 2) * |M|, Filter.eventually_of_mem (Metric.ball_mem_nhds t_c hδpos) fun t ht ↦ ?_⟩
  have huIcc : Set.uIcc t_c t ⊆ Metric.ball t_c δ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
    rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] at ht ⊢ <;>
      constructor <;> linarith
  refine (norm_temporalTaylorRem_le (fun s hs ↦ (hδ (huIcc hs)).1.hasDerivWithinAt)
    (fun s hs ↦ by simpa only [Real.norm_eq_abs] using (hδ (huIcc hs)).2)).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (t - t_c))]
  gcongr
  exact le_abs_self M

/-- Reaction Taylor remainder `R₂ = f(ι u x, x, t) - f(ι U x, x, t) -
D_u f(ι U x, x, t)(ι(u - U) x)` in `Lp F 2 (μ.restrict Ω)`. -/
def reactionTaylorRem (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (u_val U_val : W) (t : ℝ) : Lp F 2 (μ.restrict Ω) := by
  classical
  exact (if h : MemLp (fun x ↦ f (ι u_val x) x t - f (ι U_val x) x t -
    reactionJacobian f (ι U_val x) x t (ι (u_val - U_val) x)) 2 (μ.restrict Ω) then h.toLp _ else 0)

theorem reactionTaylorRem_def (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (u_val U_val : W) (t : ℝ) :
    reactionTaylorRem μ Ω ι f u_val U_val t = (by
      classical exact (if h : MemLp (fun x ↦ f (ι u_val x) x t - f (ι U_val x) x t -
        reactionJacobian f (ι U_val x) x t (ι (u_val - U_val) x)) 2 (μ.restrict Ω) then h.toLp _
      else 0)) := by rfl

/-- Almost-everywhere representative of `reactionTaylorRem` under `MemLp`. -/
theorem coeFn_reactionTaylorRem (μ : Measure E) (Ω : Opens E)
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {f : F → E → ℝ → F} {u_val U_val : W} {t : ℝ}
    (h : MemLp (fun x ↦ f (ι u_val x) x t - f (ι U_val x) x t -
      reactionJacobian f (ι U_val x) x t (ι (u_val - U_val) x)) 2 (μ.restrict Ω)) :
    reactionTaylorRem μ Ω ι f u_val U_val t =ᵐ[μ.restrict Ω] fun x ↦ f (ι u_val x) x t -
      f (ι U_val x) x t - reactionJacobian f (ι U_val x) x t (ι (u_val - U_val) x) := by
  rw [reactionTaylorRem_def]
  exact dite_toLp_coeFn h

@[simp]
theorem reactionTaylorRem_of_state_indep (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (g : E → ℝ → F) (u_val U_val : W) (t : ℝ) :
    reactionTaylorRem μ Ω ι (fun _ ↦ g) u_val U_val t = 0 := by
  rw [reactionTaylorRem_def]
  exact dite_toLp_of_zero (by ext x; simp)

/-- Global `L²(Ω)` quadratic bound on `reactionTaylorRem` when `‖ι(u_val - U_val) x‖ ≤ B` a.e. -/
theorem norm_reactionTaylorRem_le (μ : Measure E) (Ω : Opens E)
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {f : F → E → ℝ → F} {u_val U_val : W} {t B : ℝ}
    {K : NNReal}
    (hmeas : AEStronglyMeasurable (fun x ↦ f (ι u_val x) x t - f (ι U_val x) x t -
      reactionJacobian f (ι U_val x) x t (ι (u_val - U_val) x)) (μ.restrict Ω))
    (hc : ∀ᵐ x ∂μ.restrict Ω, ContDiff ℝ 1 (fun z ↦ f z x t))
    (hlip : ∀ᵐ x ∂μ.restrict Ω, LipschitzWith K (fun z ↦ reactionJacobian f z x t))
    (hB : ∀ᵐ x ∂μ.restrict Ω, ‖ι (u_val - U_val) x‖ ≤ B) :
    ‖reactionTaylorRem μ Ω ι f u_val U_val t‖ ≤ (1 / 2) * (K : ℝ) * B * ‖ι (u_val - U_val)‖ := by
  let R₂ : E → F := fun x ↦ f (ι u_val x) x t - f (ι U_val x) x t -
    reactionJacobian f (ι U_val x) x t (ι (u_val - U_val) x)
  rcases lt_or_ge B 0 with hBneg | hBnn
  · have hfalse : ∀ᵐ (_ : E) ∂μ.restrict Ω, False :=
      hB.mono fun x hx ↦ by linarith [norm_nonneg (ι (u_val - U_val) x)]
    have hzero : ∀ g : Lp F 2 (μ.restrict Ω), g = 0 :=
      fun g ↦ Lp.ext (hfalse.mono fun _ h ↦ False.elim h)
    rw [hzero (reactionTaylorRem μ Ω ι f u_val U_val t), hzero (ι (u_val - U_val))]
    simp
  · let c : ℝ := (1 / 2) * (K : ℝ) * B
    have hc_nn : 0 ≤ c := by positivity
    have h_ae : ∀ᵐ x ∂μ.restrict Ω, ‖R₂ x‖ ≤ ‖(c • ι (u_val - U_val)) x‖ := by
      filter_upwards [hc, hlip, hB, (ι.map_sub u_val U_val ▸ Lp.coeFn_sub (ι u_val) (ι U_val)),
        Lp.coeFn_smul c (ι (u_val - U_val))] with x hcx hlx hBx hsub hxsmul
      have hpt := norm_reactionTaylorRem_pointwise_le hcx hlx (u_x := ι u_val x) (U_x := ι U_val x)
      rw [show ι u_val x - ι U_val x = ι (u_val - U_val) x by simpa [map_sub] using hsub.symm]
        at hpt
      rw [hxsmul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn]
      calc ‖R₂ x‖ ≤ (1 / 2) * (K : ℝ) * (‖ι (u_val - U_val) x‖ * ‖ι (u_val - U_val) x‖) := by
            simpa [sq, R₂] using hpt
        _ ≤ (1 / 2) * (K : ℝ) * (B * ‖ι (u_val - U_val) x‖) := by gcongr
        _ = c * ‖ι (u_val - U_val) x‖ := by ring
    have hm : MemLp R₂ 2 (μ.restrict Ω) := (Lp.memLp (c • ι (u_val - U_val))).of_le hmeas h_ae
    rw [reactionTaylorRem_def]
    classical
    split_ifs with hm'
    · rw [Lp.norm_toLp R₂ hm']
      calc ENNReal.toReal (eLpNorm R₂ 2 (μ.restrict Ω))
          ≤ ENNReal.toReal (eLpNorm (⇑(c • ι (u_val - U_val))) 2 (μ.restrict Ω)) :=
            ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae hmeas h_ae)
        _ = ‖c • ι (u_val - U_val)‖ := (Lp.norm_def _).symm
        _ = c * ‖ι (u_val - U_val)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nn]
    · exact absurd hm hm'

section CompleteF

variable [CompleteSpace F]

/-- Pointwise adjoint Jacobian action `x ↦ (D_u f(ι U_val x, x, t))* (w_lp x)` in `L²(Ω)`. -/
def jacobianAdjointLp (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (U_val : W) (w_lp : Lp F 2 (μ.restrict Ω)) (t : ℝ) :
    Lp F 2 (μ.restrict Ω) := by
  classical
  exact (if h : MemLp (fun x ↦ (reactionJacobian f (ι U_val x) x t).adjoint (w_lp x)) 2
    (μ.restrict Ω) then h.toLp _ else 0)

theorem jacobianAdjointLp_def (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (f : F → E → ℝ → F) (U_val : W) (w_lp : Lp F 2 (μ.restrict Ω)) (t : ℝ) :
    jacobianAdjointLp μ Ω ι f U_val w_lp t = (by
      classical exact (if h : MemLp (fun x ↦ (reactionJacobian f (ι U_val x) x t).adjoint
        (w_lp x)) 2 (μ.restrict Ω) then h.toLp _ else 0)) := by rfl

/-- Almost-everywhere representative of `jacobianAdjointLp` under `MemLp`. -/
theorem coeFn_jacobianAdjointLp (μ : Measure E) (Ω : Opens E)
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {f : F → E → ℝ → F} {U_val : W}
    {w_lp : Lp F 2 (μ.restrict Ω)} {t : ℝ}
    (h : MemLp (fun x ↦ (reactionJacobian f (ι U_val x) x t).adjoint (w_lp x)) 2
      (μ.restrict Ω)) : jacobianAdjointLp μ Ω ι f U_val w_lp t =ᵐ[μ.restrict Ω]
      fun x ↦ (reactionJacobian f (ι U_val x) x t).adjoint (w_lp x) := by
  rw [jacobianAdjointLp_def]
  exact dite_toLp_coeFn h

/-- Adjoint pairing `(∇_u f^⊤(U, ·, t) w, d) = ∫_Ω ⟪w(x), D_u f(U(x), x, t) d(x)⟫`. -/
theorem spatialInner_jacobianAdjointLp (μ : Measure E) (Ω : Opens E)
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {f : F → E → ℝ → F} {U_val : W}
    {w_lp d : Lp F 2 (μ.restrict Ω)} {t : ℝ}
    (h : MemLp (fun x ↦ (reactionJacobian f (ι U_val x) x t).adjoint (w_lp x)) 2
      (μ.restrict Ω)) : spatialInner μ Ω (jacobianAdjointLp μ Ω ι f U_val w_lp t) d =
      ∫ x in (Ω : Set E), ⟪w_lp x, reactionJacobian f (ι U_val x) x t (d x)⟫_ℝ ∂μ := by
  rw [spatialInner_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_jacobianAdjointLp μ Ω h] with x hx
  rw [hx, ContinuousLinearMap.adjoint_inner_left]

@[simp]
theorem jacobianAdjointLp_of_state_indep (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (g : E → ℝ → F) (U_val : W)
    (w_lp : Lp F 2 (μ.restrict Ω)) (t : ℝ) :
    jacobianAdjointLp μ Ω ι (fun _ ↦ g) U_val w_lp t = 0 := by
  rw [jacobianAdjointLp_def]
  exact dite_toLp_of_zero (by ext x; simp)

/-- Reaction Taylor expansion. -/
theorem spatialInner_reactionLp_expand (μ : Measure E) (Ω : Opens E)
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {f : F → E → ℝ → F} {w u_val U_val : W} {t : ℝ}
    (hu : MemLp (fun x ↦ f (ι u_val x) x t) 2 (μ.restrict Ω))
    (hU : MemLp (fun x ↦ f (ι U_val x) x t) 2 (μ.restrict Ω))
    (hJ : MemLp (fun x ↦ reactionJacobian f (ι U_val x) x t (ι (u_val - U_val) x)) 2
      (μ.restrict Ω))
    (hJadj : MemLp (fun x ↦ (reactionJacobian f (ι U_val x) x t).adjoint (ι w x)) 2
      (μ.restrict Ω)) :
    spatialInner μ Ω (ι w) (reactionLp μ Ω ι f u_val t) =
      spatialInner μ Ω (ι w) (reactionLp μ Ω ι f U_val t) +
        spatialInner μ Ω (jacobianAdjointLp μ Ω ι f U_val (ι w) t) (ι (u_val - U_val)) +
        spatialInner μ Ω (ι w) (reactionTaylorRem μ Ω ι f u_val U_val t) := by
  rw [spatialInner_eq_setIntegral, spatialInner_eq_setIntegral, spatialInner_eq_setIntegral,
    spatialInner_eq_setIntegral, ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _),
    ← integral_add ((L2.integrable_inner _ _).add (L2.integrable_inner _ _))
      (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_reactionLp μ Ω hu, coeFn_reactionLp μ Ω hU,
    coeFn_jacobianAdjointLp μ Ω hJadj, coeFn_reactionTaylorRem μ Ω ((hu.sub hU).sub hJ)]
    with x hxu hxU hxJ hxR
  rw [hxu, hxU, hxJ, hxR, ContinuousLinearMap.adjoint_inner_left, ← inner_add_right,
    ← inner_add_right]
  congr 1
  abel

end CompleteF

end PointwiseOps

/-! ### 2. Error Representation for Time to an Event (`thm:NS_error_rep`, `cor:lin_err`) -/

section EventErrorRep

variable {E F G W : Type*} [MeasurableSpace E] [TopologicalSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Linear spatial functional `G(u; t) = (ι w, ι (u t))` on `W`-valued trajectories. -/
def wQoI (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (w : W)
    (u : ℝ → W) (t : ℝ) : ℝ := linearQoI (ι w) (fun s ↦ ι (u s)) t

theorem wQoI_def (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (w : W)
    (u : ℝ → W) (t : ℝ) : wQoI μ Ω ι w u t = linearQoI (ι w) (fun s ↦ ι (u s)) t := by rfl

@[simp, grind =]
theorem wQoI_eq_spatialInner (μ : Measure E) (Ω : Opens E)
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (w : W) (u : ℝ → W) (t : ℝ) :
    wQoI μ Ω ι w u t = spatialInner μ Ω (ι w) (ι (u t)) := by
  rw [wQoI_def, linearQoI_def, spatialInner_def]

/-- Threshold equality `(ι w, ι(u(t_t)) - ι(U(t_c))) = 0`. -/
theorem wQoI_sub_eq_zero_of_crossing (μ : Measure E) (Ω : Opens E)
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {w : W} {u U : ℝ → W} {R τ T t_t t_c : ℝ}
    (ht_t : t_t ∈ crossingSet (wQoI μ Ω ι w) u R τ T)
    (ht_c : t_c ∈ crossingSet (wQoI μ Ω ι w) U R τ T) :
    spatialInner μ Ω (ι w) (ι (u t_t) - ι (U t_c)) = 0 := by
  rw [spatialInner_sub_right, ← wQoI_eq_spatialInner, ← wQoI_eq_spatialInner,
    ((mem_crossingSet_iff _ _ _ _ _ _).mp ht_t).2.2,
    ((mem_crossingSet_iff _ _ _ _ _ _).mp ht_c).2.2, sub_self]

/-- Temporal Taylor expansion of `(ι w, ι(u(t_t)) - ι(U(t_c))) = 0`.
-/
theorem rearrange_taylor_qoi_eq_zero (μ : Measure E) (Ω : Opens E)
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {w : W} {u u_t U : ℝ → W} {R τ T t_t t_c : ℝ}
    (ht_t : t_t ∈ crossingSet (wQoI μ Ω ι w) u R τ T)
    (ht_c : t_c ∈ crossingSet (wQoI μ Ω ι w) U R τ T) :
    spatialInner μ Ω (ι w) (ι (u t_c - U t_c)) + (t_t - t_c) *
      spatialInner μ Ω (ι w) (ι (u_t t_c)) +
      spatialInner μ Ω (ι w) (temporalTaylorRem ι u u_t t_c t_t) = 0 := by
  have h0 := wQoI_sub_eq_zero_of_crossing μ Ω ht_t ht_c
  have hdecomp : ι (u t_t) - ι (U t_c) = ι (u t_c - U t_c) +
      ((t_t - t_c) • ι (u_t t_c) + temporalTaylorRem ι u u_t t_c t_t) := by
    rw [temporalTaylorRem_def, ι.map_sub]
    abel
  rw [hdecomp, spatialInner_comm μ Ω, spatialInner_add_left, spatialInner_add_left,
    spatialInner_smul_left, spatialInner_comm μ Ω (ι (u t_c - U t_c)), spatialInner_comm μ Ω
    (ι (u_t t_c)), spatialInner_comm μ Ω (temporalTaylorRem ι u u_t t_c t_t)] at h0
  linarith

/-- Intermediate QoI error division formula. -/
theorem qoiError_eq_neg_div_ut (μ : Measure E) (Ω : Opens E) {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)}
    {w : W} {u u_t U : ℝ → W} {R τ T t_t t_c : ℝ}
    (ht_t : t_t ∈ crossingSet (wQoI μ Ω ι w) u R τ T)
    (ht_c : t_c ∈ crossingSet (wQoI μ Ω ι w) U R τ T)
    (hut : spatialInner μ Ω (ι w) (ι (u_t t_c)) ≠ 0) :
    qoiError t_t t_c = -(spatialInner μ Ω (ι w) (ι (u t_c - U t_c)) +
      spatialInner μ Ω (ι w) (temporalTaylorRem ι u u_t t_c t_t)) /
      spatialInner μ Ω (ι w) (ι (u_t t_c)) := by
  have h0 := rearrange_taylor_qoi_eq_zero μ Ω (u_t := u_t) ht_t ht_c
  rw [qoiError_def]
  exact eq_div_of_mul_eq hut (by linarith)

section CompleteF

variable [CompleteSpace F]

/-- Denominator `D(U, t_c) = (L₂ w, L₁ U(t_c)) - (w, f(U, ·, t_c)) -
(∇_u f^⊤(U, ·, t_c) w, e(t_c)) + (L₂ w, L₁ e(t_c))`. -/
def errorRepDenom (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (f : F → E → ℝ → F) (w : W) (u U : ℝ → W)
    (t_c : ℝ) : ℝ :=
  spatialInner μ Ω (L₂ w) (L₁ (U t_c)) -
    spatialInner μ Ω (ι w) (reactionLp μ Ω ι f (U t_c) t_c) -
    spatialInner μ Ω (jacobianAdjointLp μ Ω ι f (U t_c) (ι w) t_c) (ι (u t_c - U t_c)) +
    spatialInner μ Ω (L₂ w) (L₁ (u t_c - U t_c))

theorem errorRepDenom_def (μ : Measure E) (Ω : Opens E) (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (f : F → E → ℝ → F) (w : W) (u U : ℝ → W)
    (t_c : ℝ) : errorRepDenom μ Ω ι L₁ L₂ f w u U t_c = spatialInner μ Ω (L₂ w) (L₁ (U t_c)) -
      spatialInner μ Ω (ι w) (reactionLp μ Ω ι f (U t_c) t_c) -
      spatialInner μ Ω (jacobianAdjointLp μ Ω ι f (U t_c) (ι w) t_c) (ι (u t_c - U t_c)) +
      spatialInner μ Ω (L₂ w) (L₁ (u t_c - U t_c)) := by rfl

variable (μ : Measure E) (Ω : Opens E)
variable {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)}
variable {f : F → E → ℝ → F}

/-- Weak PDE substitution + reaction Taylor expansion. -/
theorem spatialInner_ut_eq_neg_errorRepDenom_sub_rem {T t_c : ℝ} {w : W} {u u_t U : ℝ → W}
    (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι f)) (htc : t_c ∈ Set.Ioc 0 T)
    (hu_mem : MemLp (fun x ↦ f (ι (u t_c) x) x t_c) 2 (μ.restrict Ω))
    (hU_mem : MemLp (fun x ↦ f (ι (U t_c) x) x t_c) 2 (μ.restrict Ω))
    (hJ_mem : MemLp (fun x ↦ reactionJacobian f (ι (U t_c) x) x t_c (ι (u t_c - U t_c) x)) 2
      (μ.restrict Ω))
    (hJadj_mem : MemLp (fun x ↦ (reactionJacobian f (ι (U t_c) x) x t_c).adjoint
      (ι w x)) 2 (μ.restrict Ω)) :
    spatialInner μ Ω (ι w) (ι (u_t t_c)) = -(errorRepDenom μ Ω ι L₁ L₂ f w u U t_c -
      spatialInner μ Ω (ι w) (reactionTaylorRem μ Ω ι f (u t_c) (U t_c) t_c)) := by
  have hweak := hw.inner_eq htc w
  have hu_split : L₁ (u t_c) = L₁ (U t_c) + L₁ (u t_c - U t_c) := by
    rw [← L₁.map_add, add_sub_cancel]
  rw [hu_split, spatialInner_add_left, spatialInner_comm μ Ω (ι (u_t t_c)) (ι w),
    spatialInner_comm μ Ω (reactionLp μ Ω ι f (u t_c) t_c) (ι w)] at hweak
  have hexp := spatialInner_reactionLp_expand μ Ω hu_mem hU_mem hJ_mem hJadj_mem (w := w)
  rw [errorRepDenom_def]
  linarith [spatialInner_comm μ Ω (L₁ (U t_c)) (L₂ w),
    spatialInner_comm μ Ω (L₁ (u t_c - U t_c)) (L₂ w)]

private theorem crossing_mem_Ioc_zero {V : Type*} {G : (ℝ → V) → ℝ → ℝ} {u : ℝ → V}
    {R τ T t : ℝ} (hτ : 0 ≤ τ) (ht : t ∈ crossingSet G u R τ T) : t ∈ Set.Ioc 0 T := by
  rcases (mem_crossingSet_iff G u R τ T t).mp ht with ⟨h1, h2, -⟩
  exact ⟨lt_of_le_of_lt hτ h1, h2⟩

/-- Unconditional product form of the QoI error representation without transversality division. -/
theorem qoiError_mul_denom_eq {R τ T : ℝ} {w : W} {u u_t U : ℝ → W} (hτ : 0 ≤ τ)
    (ht_t : thresholdTime (wQoI μ Ω ι w) u R τ T ∈ crossingSet (wQoI μ Ω ι w) u R τ T)
    (ht_c : thresholdTime (wQoI μ Ω ι w) U R τ T ∈ crossingSet (wQoI μ Ω ι w) U R τ T)
    (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι f))
    (hu_mem : MemLp (fun x ↦ f (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)) 2 (μ.restrict Ω))
    (hU_mem : MemLp (fun x ↦ f (ι (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)) 2 (μ.restrict Ω))
    (hJ_mem : MemLp (fun x ↦ reactionJacobian f
      (ι (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)
      (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
        U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x)) 2 (μ.restrict Ω))
    (hJadj_mem : MemLp (fun x ↦ (reactionJacobian f
      (ι (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)).adjoint (ι w x)) 2 (μ.restrict Ω)) :
    qoiError (thresholdTime (wQoI μ Ω ι w) u R τ T)
        (thresholdTime (wQoI μ Ω ι w) U R τ T) *
        (errorRepDenom μ Ω ι L₁ L₂ f w u U (thresholdTime (wQoI μ Ω ι w) U R τ T) -
          spatialInner μ Ω (ι w) (reactionTaylorRem μ Ω ι f
            (u (thresholdTime (wQoI μ Ω ι w) U R τ T))
            (U (thresholdTime (wQoI μ Ω ι w) U R τ T))
            (thresholdTime (wQoI μ Ω ι w) U R τ T))) =
      spatialInner μ Ω (ι w) (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
        U (thresholdTime (wQoI μ Ω ι w) U R τ T))) +
        spatialInner μ Ω (ι w) (temporalTaylorRem ι u u_t
          (thresholdTime (wQoI μ Ω ι w) U R τ T)
          (thresholdTime (wQoI μ Ω ι w) u R τ T)) := by
  have h0 := rearrange_taylor_qoi_eq_zero μ Ω (u_t := u_t) ht_t ht_c
  have hut := spatialInner_ut_eq_neg_errorRepDenom_sub_rem μ Ω hw
    (crossing_mem_Ioc_zero hτ ht_c) hu_mem hU_mem hJ_mem hJadj_mem
  rw [hut] at h0
  rw [qoiError_def]
  linarith

/-- Repaired QoI error representation guarded by `MemLp` and nonzero
denominator transversality. -/
theorem qoiError_eq_err_rep {R τ T : ℝ} {w : W} {u u_t U : ℝ → W} (hτ : 0 ≤ τ)
    (ht_t : thresholdTime (wQoI μ Ω ι w) u R τ T ∈ crossingSet (wQoI μ Ω ι w) u R τ T)
    (ht_c : thresholdTime (wQoI μ Ω ι w) U R τ T ∈ crossingSet (wQoI μ Ω ι w) U R τ T)
    (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι f))
    (hu_mem : MemLp (fun x ↦ f (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)) 2 (μ.restrict Ω))
    (hU_mem : MemLp (fun x ↦ f (ι (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)) 2 (μ.restrict Ω))
    (hJ_mem : MemLp (fun x ↦ reactionJacobian f
      (ι (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)
      (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
        U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x)) 2 (μ.restrict Ω))
    (hJadj_mem : MemLp (fun x ↦ (reactionJacobian f
      (ι (U (thresholdTime (wQoI μ Ω ι w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω ι w) U R τ T)).adjoint (ι w x)) 2 (μ.restrict Ω))
    (hdenom : errorRepDenom μ Ω ι L₁ L₂ f w u U (thresholdTime (wQoI μ Ω ι w) U R τ T) -
      spatialInner μ Ω (ι w) (reactionTaylorRem μ Ω ι f
        (u (thresholdTime (wQoI μ Ω ι w) U R τ T))
        (U (thresholdTime (wQoI μ Ω ι w) U R τ T))
        (thresholdTime (wQoI μ Ω ι w) U R τ T)) ≠ 0) :
    qoiError (thresholdTime (wQoI μ Ω ι w) u R τ T)
        (thresholdTime (wQoI μ Ω ι w) U R τ T) =
      (spatialInner μ Ω (ι w) (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
          U (thresholdTime (wQoI μ Ω ι w) U R τ T))) +
        spatialInner μ Ω (ι w) (temporalTaylorRem ι u u_t
          (thresholdTime (wQoI μ Ω ι w) U R τ T)
          (thresholdTime (wQoI μ Ω ι w) u R τ T))) /
      (errorRepDenom μ Ω ι L₁ L₂ f w u U (thresholdTime (wQoI μ Ω ι w) U R τ T) -
        spatialInner μ Ω (ι w) (reactionTaylorRem μ Ω ι f
          (u (thresholdTime (wQoI μ Ω ι w) U R τ T))
          (U (thresholdTime (wQoI μ Ω ι w) U R τ T))
          (thresholdTime (wQoI μ Ω ι w) U R τ T))) :=
  eq_div_of_mul_eq hdenom
    (qoiError_mul_denom_eq μ Ω hτ ht_t ht_c hw hu_mem hU_mem hJ_mem hJadj_mem)

/-- Repaired QoI error representation for linear PDEs. -/
theorem qoiError_eq_err_rep_linear {f₀ : ℝ → Lp F 2 (μ.restrict Ω)} {R τ T : ℝ} {w : W}
    {u u_t U : ℝ → W} (hτ : 0 ≤ τ)
    (ht_t : thresholdTime (wQoI μ Ω ι w) u R τ T ∈ crossingSet (wQoI μ Ω ι w) u R τ T)
    (ht_c : thresholdTime (wQoI μ Ω ι w) U R τ T ∈ crossingSet (wQoI μ Ω ι w) U R τ T)
    (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (fun _ t ↦ f₀ t))
    (hdenom : spatialInner μ Ω (L₂ w) (L₁ (U (thresholdTime (wQoI μ Ω ι w) U R τ T))) -
      spatialInner μ Ω (ι w) (f₀ (thresholdTime (wQoI μ Ω ι w) U R τ T)) +
      spatialInner μ Ω (L₂ w) (L₁ (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
        U (thresholdTime (wQoI μ Ω ι w) U R τ T))) ≠ 0) :
    qoiError (thresholdTime (wQoI μ Ω ι w) u R τ T)
        (thresholdTime (wQoI μ Ω ι w) U R τ T) =
      (spatialInner μ Ω (ι w) (ι (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
          U (thresholdTime (wQoI μ Ω ι w) U R τ T))) +
        spatialInner μ Ω (ι w) (temporalTaylorRem ι u u_t
          (thresholdTime (wQoI μ Ω ι w) U R τ T)
          (thresholdTime (wQoI μ Ω ι w) u R τ T))) /
      (spatialInner μ Ω (L₂ w) (L₁ (U (thresholdTime (wQoI μ Ω ι w) U R τ T))) -
        spatialInner μ Ω (ι w) (f₀ (thresholdTime (wQoI μ Ω ι w) U R τ T)) +
        spatialInner μ Ω (L₂ w) (L₁ (u (thresholdTime (wQoI μ Ω ι w) U R τ T) -
          U (thresholdTime (wQoI μ Ω ι w) U R τ T)))) := by
  let g : F → E → ℝ → F := fun _ x t ↦ f₀ t x
  let t_c := thresholdTime (wQoI μ Ω ι w) U R τ T
  have hflp : reactionLp μ Ω ι g = fun _ t ↦ f₀ t :=
    funext₂ fun v t ↦ reactionLp_of_state_indep μ Ω ι f₀ v t
  have hw' : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t (reactionLp μ Ω ι g) := by
    rw [hflp]
    exact hw
  have h_eq : errorRepDenom μ Ω ι L₁ L₂ g w u U t_c -
      spatialInner μ Ω (ι w) (reactionTaylorRem μ Ω ι g (u t_c) (U t_c) t_c) =
      spatialInner μ Ω (L₂ w) (L₁ (U t_c)) - spatialInner μ Ω (ι w) (f₀ t_c) +
        spatialInner μ Ω (L₂ w) (L₁ (u t_c - U t_c)) := by
    rw [errorRepDenom_def,
      jacobianAdjointLp_of_state_indep μ Ω ι (fun x t ↦ f₀ t x) (U t_c) (ι w) t_c,
      reactionTaylorRem_of_state_indep μ Ω ι (fun x t ↦ f₀ t x) (u t_c) (U t_c) t_c, hflp,
      spatialInner_zero_left, spatialInner_zero_right]
    ring
  have hrep := qoiError_eq_err_rep μ Ω hτ ht_t ht_c hw' (Lp.memLp (f₀ t_c))
    (Lp.memLp (f₀ t_c)) (by simp only [g, reactionJacobian_of_state_indep, zero_apply]; exact .zero)
    (by simp only [g, reactionJacobian_of_state_indep, map_zero, zero_apply]; exact .zero)
    (by rwa [h_eq])
  rwa [h_eq] at hrep

end CompleteF

end EventErrorRep

end Papers.arxiv_2111_09834

end
