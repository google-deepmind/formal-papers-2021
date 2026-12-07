module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shushan He, Hongyuan Zha, Xiaojing Ye,
   "Influence Estimation and Maximization via Neural Mean-Field Dynamics", arXiv:2106.02608
   (v1), https://arxiv.org/abs/2106.02608. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02608.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid

/-!
# Delay-Differential ODE Reductions for Neural Mean-Field Dynamics

Formalization under standard Lean axioms of Section 2.3 and Appendix A.3 of He, Zha, and Ye
(*Influence Estimation and Maximization via Neural Mean-Field Dynamics*), covering the Volterra
convolution delay-differential reduction (`prop:rnn`, `eq:xh`, `eq:dde_init`, `eq:g`):

- `convIntegral_hasDerivAt`, `convIntegral_hasDerivAt_of_zero`, and `prop_rnn_equiv_general`:
  exact Leibniz differentiation rule for matrix-vector Volterra convolutions with boundary term
  `K t *ᵥ x 0`, and full equivalence with the repaired coupled `(x, h)` system.
- `prop_rnn_boundary_counterexample`: concrete `Fin 2` counterexample with nonzero transmission
  matrix `A` and nonempty seed set `S` refuting literal `eq:xh_h` at every `t : ℝ`.
- `expKernel_hasDerivAt`, `expKernel_ode_iff`, `expSumKernel_mode_hasDerivAt`,
  `expSumKernel_hasDerivAt`, `nmf_dde_iff_ode`, and `nmf_multimode_dde_iff_ode`:
  unconditional single-mode and multi-mode commuting exponential-sum kernel ODE reductions and
  equivalences with the non-delay coupled NMF systems.
- `prop_rnn_multimode_counterexample`: concrete non-degenerate `Fin 2` counterexample with
  nonzero transmission matrix `A` refuting the literal single-variable multi-mode ODE in
  `prop:rnn` when `L ≥ 2`.
- `delayReduction_nonvacuity`: concrete non-degenerate `Fin 2` witness instantiating
  `nmf_dde_iff_ode`.
-/

namespace Papers.arxiv_2106_02608

open scoped Matrix

public section

section MatrixExpHelpers

open scoped Matrix.Norms.Operator

private lemma toCLM_toLin'_exp {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    (Matrix.toLin' (NormedSpace.exp M)).toContinuousLinearMap =
      NormedSpace.exp ((Matrix.toLin' M).toContinuousLinearMap) := by
  let e : Matrix V V ℝ →ₐ[ℝ] ((V → ℝ) →L[ℝ] (V → ℝ)) :=
    (Module.End.toContinuousLinearMap (V → ℝ)).toAlgHom.comp
      (Matrix.toLinAlgEquiv' (n := V) (R := ℝ)).toAlgHom
  have he_cont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hexp : e (NormedSpace.exp M) = NormedSpace.exp (e M) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) e he_cont M
      ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix V V ℝ)).symm ▸ edist_lt_top _ _)
  have he_apply : ∀ X : Matrix V V ℝ, e X = (Matrix.toLin' X).toContinuousLinearMap := fun _ ↦ rfl
  simpa [he_apply] using hexp

end MatrixExpHelpers

section DelayReductionPropRNN

variable {V : Type*} [Fintype V]

private lemma mulVec_continuous {K : ℝ → Matrix V V ℝ} (hK : Continuous K)
    {y : ℝ → (V → ℝ)} (hy : Continuous y) :
    Continuous (fun t : ℝ ↦ K t *ᵥ y t) := by
  refine continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact ((continuous_apply j).comp ((continuous_apply i).comp hK)).mul
    ((continuous_apply j).comp hy)

private lemma matrix_mulVec_continuous_nhds_bound
    {K : ℝ → Matrix V V ℝ} (hK : Continuous K) (t : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ r in nhds t, ∀ v : V → ℝ, ‖K r *ᵥ v‖ ≤ M * ‖v‖ := by
  let M : ℝ := (∑ i : V, ∑ j : V, |K t i j|) + 1
  have hM_pos : 0 < M :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) one_pos
  have hsum_cont : Continuous (fun r : ℝ ↦ ∑ i : V, ∑ j : V, |K r i j|) := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((continuous_apply j).comp ((continuous_apply i).comp hK)).abs
  have hK_nhds : ∀ᶠ r in nhds t, ∑ i : V, ∑ j : V, |K r i j| ≤ M :=
    hsum_cont.continuousAt.eventually (Iic_mem_nhds (lt_add_one _))
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [hK_nhds] with r hr v
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM_pos.le (norm_nonneg v))]
  intro i
  simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc
    |∑ j : V, K r i j * v j|
      ≤ ∑ j : V, |K r i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : V, |K r i j| * ‖v j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, Real.norm_eq_abs]
    _ ≤ ∑ j : V, |K r i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : V, |K r i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : V, ∑ j : V, |K r i' j|) * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        exact Finset.single_le_sum
          (fun i' _ ↦ show 0 ≤ ∑ j : V, |K r i' j| from
            Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
          (Finset.mem_univ i)
    _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg v)

private lemma setIntegral_conv_hasDerivAt {K : ℝ → Matrix V V ℝ} (hK : Continuous K)
    {x x' : ℝ → (V → ℝ)} (hx : ∀ s, HasDerivAt x (x' s) s) (hx' : Continuous x')
    (a b t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ u in Set.Ioc a b, K u *ᵥ x (t - u))
      (∫ u in Set.Ioc a b, K u *ᵥ x' (t₀ - u)) t₀ := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc a b)
  let F : ℝ → ℝ → (V → ℝ) := fun t u ↦ K u *ᵥ x (t - u)
  let F' : ℝ → ℝ → (V → ℝ) := fun t u ↦ K u *ᵥ x' (t - u)
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hx s).continuousAt
  have hF_cont : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) := by
    refine continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((continuous_apply j).comp ((continuous_apply i).comp (hK.comp continuous_snd))).mul
      ((continuous_apply j).comp (hx_cont.comp (continuous_fst.sub continuous_snd)))
  have hF'_cont : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2) := by
    refine continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((continuous_apply j).comp ((continuous_apply i).comp (hK.comp continuous_snd))).mul
      ((continuous_apply j).comp (hx'.comp (continuous_fst.sub continuous_snd)))
  have hF_meas : ∀ᶠ t in nhds t₀, MeasureTheory.AEStronglyMeasurable (F t) μ :=
    Filter.Eventually.of_forall fun t ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F t₀) μ :=
    (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' t₀) μ :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hcomp_set : IsCompact (Metric.closedBall t₀ 1 ×ˢ Set.Icc a b) :=
    (isCompact_closedBall t₀ 1).prod isCompact_Icc
  have hbound_coord : ∀ i : V, ∃ Cᵢ : ℝ, ∀ p ∈ Metric.closedBall t₀ 1 ×ˢ Set.Icc a b,
      ‖F' p.1 p.2 i‖ ≤ Cᵢ := by
    intro i
    have hci : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2 i) := (continuous_apply i).comp hF'_cont
    exact hcomp_set.exists_bound_of_continuousOn hci.continuousOn
  choose C_fn hC_fn using hbound_coord
  let C : ℝ := ∑ i : V, max (C_fn i) 0
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have h_bound : ∀ᵐ u ∂μ, ∀ t ∈ Metric.ball t₀ 1, ‖F' t u‖ ≤ C := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun u hu t ht ↦ ?_
    have hmem : (t, u) ∈ Metric.closedBall t₀ 1 ×ˢ Set.Icc a b :=
      ⟨Metric.ball_subset_closedBall ht, Set.Ioc_subset_Icc_self hu⟩
    rw [pi_norm_le_iff_of_nonneg hC_nonneg]
    intro i
    exact (hC_fn i (t, u) hmem).trans
      ((le_max_left (C_fn i) 0).trans
        (Finset.single_le_sum (fun j _ ↦ le_max_right (C_fn j) 0) (Finset.mem_univ i)))
  have hbound_int : MeasureTheory.Integrable (fun _ : ℝ ↦ C) μ :=
    MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h_diff : ∀ᵐ u ∂μ, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (fun r ↦ F r u) (F' t u) t := by
    classical
    refine Filter.Eventually.of_forall fun u t _ ↦ ?_
    let L_u : (V → ℝ) →L[ℝ] (V → ℝ) := (Matrix.toLin' (K u)).toContinuousLinearMap
    have hsub : HasDerivAt (fun r : ℝ ↦ r - u) 1 t := (hasDerivAt_id t).sub_const u
    have hcomp : HasDerivAt (fun r : ℝ ↦ x (r - u)) (x' (t - u)) t :=
      ((hx (t - u)).scomp t hsub).congr_deriv (one_smul ℝ _)
    have happ := L_u.hasFDerivAt.comp_hasDerivAt t hcomp
    have happ_eq : L_u (x' (t - u)) = F' t u := by
      simp [F', L_u, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
    exact happ.congr_deriv happ_eq
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ one_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

/-- Exact Leibniz differentiation rule for matrix-vector Volterra convolutions (`prop:rnn` repair):
if `K` is continuous and `x` is `C¹` with derivative `x'`, then
`h(t) = ∫ s in 0..t, K (t - s) *ᵥ x s` satisfies
`HasDerivAt h (K t *ᵥ x 0 + ∫ s in 0..t, K (t - s) *ᵥ x' s) t`. -/
theorem convIntegral_hasDerivAt {K : ℝ → Matrix V V ℝ} (hK : Continuous K)
    {x x' : ℝ → (V → ℝ)} (hx : ∀ s, HasDerivAt x (x' s) s) (hx' : Continuous x') (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, K (u - s) *ᵥ x s)
      (K t *ᵥ x 0 + ∫ s in (0 : ℝ)..t, K (t - s) *ᵥ x' s) t := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hx s).continuousAt
  have hrew : (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, K (u - s) *ᵥ x s) =
      fun u : ℝ ↦
        (∫ r in (0 : ℝ)..t, K r *ᵥ x (u - r)) + ∫ r in t..u, K r *ᵥ x (u - r) := by
    funext u
    have hc : Continuous (fun r : ℝ ↦ K r *ᵥ x (u - r)) :=
      mulVec_continuous hK (hx_cont.comp (continuous_const.sub continuous_id))
    calc
      ∫ s in (0 : ℝ)..u, K (u - s) *ᵥ x s
        = ∫ r in (0 : ℝ)..u, K r *ᵥ x (u - r) := by
          have hsub := intervalIntegral.integral_comp_sub_left
            (a := (0 : ℝ)) (b := u) (fun r ↦ K r *ᵥ x (u - r)) u
          simpa [sub_sub_cancel] using hsub
      _ = (∫ r in (0 : ℝ)..t, K r *ᵥ x (u - r)) + ∫ r in t..u, K r *ᵥ x (u - r) := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t u)]
  have hA : HasDerivAt (fun u : ℝ ↦ ∫ r in (0 : ℝ)..t, K r *ᵥ x (u - r))
      (∫ r in (0 : ℝ)..t, K r *ᵥ x' (t - r)) t := by
    by_cases h0t : 0 ≤ t
    · have h1 := setIntegral_conv_hasDerivAt hK hx hx' 0 t t
      have heq : (fun u : ℝ ↦ ∫ r in (0 : ℝ)..t, K r *ᵥ x (u - r)) =
          fun u : ℝ ↦ ∫ r in Set.Ioc 0 t, K r *ᵥ x (u - r) := by
        funext u
        exact intervalIntegral.integral_of_le h0t
      rw [heq, intervalIntegral.integral_of_le h0t]
      exact h1
    · have ht0 : t ≤ 0 := le_of_not_ge h0t
      have h2 := (setIntegral_conv_hasDerivAt hK hx hx' t 0 t).neg
      have heq : (fun u : ℝ ↦ ∫ r in (0 : ℝ)..t, K r *ᵥ x (u - r)) =
          fun u : ℝ ↦ -∫ r in Set.Ioc t 0, K r *ᵥ x (u - r) := by
        funext u
        exact intervalIntegral.integral_of_ge ht0
      rw [heq, intervalIntegral.integral_of_ge ht0]
      exact h2
  have hA_rew : ∫ r in (0 : ℝ)..t, K r *ᵥ x' (t - r) = ∫ s in (0 : ℝ)..t, K (t - s) *ᵥ x' s := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := t) (fun r ↦ K r *ᵥ x' (t - r)) t
    simpa [sub_sub_cancel] using hsub.symm
  rw [hA_rew] at hA
  have hB0 : HasDerivAt (fun u : ℝ ↦ ∫ r in t..u, K r *ᵥ x 0) (K t *ᵥ x 0) t := by
    have hc : Continuous (fun r : ℝ ↦ K r *ᵥ x 0) :=
      mulVec_continuous hK continuous_const
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hB_diff : HasDerivAt (fun u : ℝ ↦
      (∫ r in t..u, K r *ᵥ x (u - r)) - ∫ r in t..u, K r *ᵥ x 0) 0 t := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨M, hM_pos, hK_nhds⟩ := matrix_mulVec_continuous_nhds_bound hK t
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hK_nhds
    have hx0_norm : ‖x 0 - x 0‖ < c / M := by
      simpa using div_pos hc hM_pos
    have hx_nhds : ∀ᶠ y in nhds (0 : ℝ), ‖x y - x 0‖ ≤ c / M :=
      (hx_cont.continuousAt.sub continuousAt_const).norm.eventually (Iic_mem_nhds hx0_norm)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hx_nhds
    have hmem : Metric.ball (0 : ℝ) (min δ₁ δ₂) ∈ nhds (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (lt_min hδ₁_pos hδ₂_pos)
    filter_upwards [hmem] with h hh
    have hh_abs : |h| < min δ₁ δ₂ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hh1 : |h| < δ₁ := lt_of_lt_of_le hh_abs (min_le_left _ _)
    have hh2 : |h| < δ₂ := lt_of_lt_of_le hh_abs (min_le_right _ _)
    have hc1 : Continuous (fun r : ℝ ↦ K r *ᵥ x (t + h - r)) :=
      mulVec_continuous hK (hx_cont.comp (continuous_const.sub continuous_id))
    have hc2 : Continuous (fun r : ℝ ↦ K r *ᵥ x 0) :=
      mulVec_continuous hK continuous_const
    have hsub_int : (∫ r in t..(t + h), K r *ᵥ x (t + h - r)) -
        ∫ r in t..(t + h), K r *ᵥ x 0 =
        ∫ r in t..(t + h), K r *ᵥ (x (t + h - r) - x 0) := by
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable t (t + h))
        (hc2.intervalIntegrable t (t + h))]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp [Matrix.mulVec_sub]
    have hsub_self : (∫ r in t..t, K r *ᵥ x (t - r)) - ∫ r in t..t, K r *ᵥ x 0 = 0 := by simp
    simp only [sub_zero, hsub_self, hsub_int, smul_zero]
    have hnorm_bound : ∀ r ∈ Set.uIcc t (t + h),
        ‖K r *ᵥ (x (t + h - r) - x 0)‖ ≤ c := by
      intro r hr
      have hr_dist : dist r t ≤ |h| := by
        rcases Set.mem_uIcc.mp hr with ⟨hrt, hrth⟩ | ⟨hrth, hrt⟩
        · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrt)]
          linarith [le_abs_self h]
        · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hrt)]
          linarith [neg_le_abs h]
      have hK_bd := hδ₁ (lt_of_le_of_lt hr_dist hh1) (x (t + h - r) - x 0)
      have hdiff_dist : dist (t + h - r) 0 ≤ |h| := by
        rw [dist_zero_right, Real.norm_eq_abs]
        rcases Set.mem_uIcc.mp hr with ⟨hrt, hrth⟩ | ⟨hrth, hrt⟩
        · rw [abs_of_nonneg (by linarith)]
          linarith [le_abs_self h]
        · rw [abs_of_nonpos (by linarith)]
          linarith [neg_le_abs h]
      have hx_bd : ‖x (t + h - r) - x 0‖ ≤ c / M := hδ₂ (lt_of_le_of_lt hdiff_dist hh2)
      calc
        ‖K r *ᵥ (x (t + h - r) - x 0)‖
          ≤ M * ‖x (t + h - r) - x 0‖ := hK_bd
        _ ≤ M * (c / M) := mul_le_mul_of_nonneg_left hx_bd hM_pos.le
        _ = c := mul_div_cancel₀ c hM_pos.ne'
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r hr ↦ hnorm_bound r (Set.uIoc_subset_uIcc hr))
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using hnorm
  have hB : HasDerivAt (fun u : ℝ ↦ ∫ r in t..u, K r *ᵥ x (u - r)) (K t *ᵥ x 0) t := by
    convert hB_diff.add hB0 using 1
    · funext u
      simp
    · rw [zero_add]
  rw [hrew, add_comm (K t *ᵥ x 0)]
  exact hA.add hB

/-- When `x 0 = 0`, the boundary term `K t *ᵥ x 0` vanishes, recovering `eq:xh_h`. -/
theorem convIntegral_hasDerivAt_of_zero {K : ℝ → Matrix V V ℝ} (hK : Continuous K)
    {x x' : ℝ → (V → ℝ)} (hx : ∀ s, HasDerivAt x (x' s) s) (hx' : Continuous x')
    (hx0 : x 0 = 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, K (u - s) *ᵥ x s)
      (∫ s in (0 : ℝ)..t, K (t - s) *ᵥ x' s) t := by
  simpa [hx0] using convIntegral_hasDerivAt hK hx hx' t

/-- Equivalence (`prop:rnn` repaired) between the convolution delay differential equation
`eq:dde` (`x'(t) = f_tilde (x t) (∫₀ᵗ K(t - s) x(s) ds)`) and the repaired coupled `(x, h)`
system with boundary term `K t *ᵥ sourceIndicator S`. -/
theorem prop_rnn_equiv_general {K : ℝ → Matrix V V ℝ} (hK : Continuous K)
    (f_tilde : (V → ℝ) → (V → ℝ) → (V → ℝ)) (S : Finset V) (x : ℝ → (V → ℝ)) :
    (x 0 = sourceIndicator S ∧
      (∀ t, HasDerivAt x (f_tilde (x t) (∫ s in (0 : ℝ)..t, K (t - s) *ᵥ x s)) t) ∧
      Continuous (fun t ↦ f_tilde (x t) (∫ s in (0 : ℝ)..t, K (t - s) *ᵥ x s))) ↔
    ∃ h : ℝ → (V → ℝ),
      h 0 = 0 ∧
      x 0 = sourceIndicator S ∧
      Continuous (fun t ↦ f_tilde (x t) (h t)) ∧
      (∀ t, HasDerivAt x (f_tilde (x t) (h t)) t) ∧
      (∀ t, HasDerivAt h
        (K t *ᵥ sourceIndicator S +
          ∫ s in (0 : ℝ)..t, K (t - s) *ᵥ f_tilde (x s) (h s)) t) := by
  constructor
  · rintro ⟨hx0, hx_ode, hx'_cont⟩
    refine ⟨fun t ↦ ∫ s in (0 : ℝ)..t, K (t - s) *ᵥ x s, ?_, hx0, hx'_cont, hx_ode, ?_⟩
    · simp
    · intro t
      simpa [hx0] using convIntegral_hasDerivAt hK hx_ode hx'_cont t
  · rintro ⟨h, hh0, hx0, hf_cont, hx_ode, hh_ode⟩
    let h_conv : ℝ → (V → ℝ) := fun t ↦ ∫ s in (0 : ℝ)..t, K (t - s) *ᵥ x s
    have hh_conv_ode : ∀ t, HasDerivAt h_conv
        (K t *ᵥ sourceIndicator S +
          ∫ s in (0 : ℝ)..t, K (t - s) *ᵥ f_tilde (x s) (h s)) t := by
      intro t
      simpa [hx0] using convIntegral_hasDerivAt hK hx_ode hf_cont t
    have hdiff_zero : ∀ t, deriv (fun s ↦ h s - h_conv s) t = 0 := by
      intro t
      have hd : HasDerivAt (fun s ↦ h s - h_conv s) 0 t := by
        convert (hh_ode t).sub (hh_conv_ode t) using 1
        exact (sub_self _).symm
      exact hd.deriv
    have hdiff : Differentiable ℝ (fun s ↦ h s - h_conv s) := fun t ↦
      ((hh_ode t).sub (hh_conv_ode t)).differentiableAt
    have h_eq : ∀ t, h t = h_conv t := by
      intro t
      have hc := is_const_of_deriv_eq_zero hdiff hdiff_zero t 0
      have h0 : h 0 - h_conv 0 = 0 := by simp [h_conv, hh0]
      exact sub_eq_zero.mp (hc.trans h0)
    have hx_dde : ∀ t, HasDerivAt x (f_tilde (x t) (h_conv t)) t := by
      intro t
      simpa [h_eq t] using hx_ode t
    have hcont_dde : Continuous (fun t ↦ f_tilde (x t) (h_conv t)) := by
      simpa [funext h_eq] using hf_cont
    exact ⟨hx0, hx_dde, hcont_dde⟩

private def chain2A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

private def chain2S : Finset (Fin 2) := {0}

private noncomputable def chain2X : ℝ → Fin 2 → ℝ := fun t ↦ ![1, 1 - Real.exp (-t)]

private lemma chain2A_isTransmission : IsTransmissionMatrix chain2A := by
  rw [isTransmissionMatrix_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> simp [chain2A]
  · fin_cases i <;> fin_cases j <;> norm_num [chain2A]

private lemma chain2A_ne_zero : chain2A ≠ 0 := by
  intro h0
  have := congr_fun (congr_fun h0 1) 0
  simp [chain2A] at this

private lemma chain2X_zero : chain2X 0 = sourceIndicator chain2S := by
  ext i
  fin_cases i
  · dsimp
    rw [sourceIndicator_mem (show (0 : Fin 2) ∈ chain2S from Finset.mem_singleton_self 0)]
    simp [chain2X]
  · dsimp; rw [sourceIndicator_notMem (by simp [chain2S])]; simp [chain2X]

private lemma chain2X_continuous : Continuous chain2X := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · simpa [chain2X] using (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
  · have hc : Continuous fun t : ℝ ↦ (1 : ℝ) - Real.exp (-t) :=
      continuous_const.sub (Real.continuous_exp.comp continuous_neg)
    simpa [chain2X] using hc

private lemma chain2X_hasDerivAt :
    ∀ t, HasDerivAt chain2X (fun i ↦ meanFieldDrift chain2A (chain2X t) i) t := by
  intro t
  have hcomp0 : HasDerivAt (fun s : ℝ ↦ chain2X s 0) (meanFieldDrift chain2A (chain2X t) 0) t := by
    have hm : meanFieldDrift chain2A (chain2X t) 0 = 0 := by
      simp only [meanFieldDrift_def, Matrix.mulVec, dotProduct, chain2A, chain2X, Fin.sum_univ_two]
      norm_num
    rw [hm]
    simpa [chain2X] using hasDerivAt_const t (1 : ℝ)
  have hcomp1 : HasDerivAt (fun s : ℝ ↦ chain2X s 1) (meanFieldDrift chain2A (chain2X t) 1) t := by
    have hm : meanFieldDrift chain2A (chain2X t) 1 = Real.exp (-t) := by
      simp only [meanFieldDrift_def, Matrix.mulVec, dotProduct, chain2A, chain2X, Fin.sum_univ_two]
      norm_num
    rw [hm]
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - Real.exp (-s)) (Real.exp (-t)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub hexp using 1
      ring
    simpa [chain2X] using h1
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hcomp0
  · exact hcomp1

/-- Counterexample disproving the literal printed equation `eq:xh_h` in `prop:rnn` at every
`t : ℝ` when `S.Nonempty` (so `x 0 = sourceIndicator S ≠ 0`), on a nonzero 2-node transmission
network with constant identity kernel `K(t) = 1`. -/
theorem prop_rnn_boundary_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (S : Finset (Fin 2)) (x h : ℝ → Fin 2 → ℝ),
      IsTransmissionMatrix A ∧
      A ≠ 0 ∧
      S.Nonempty ∧
      x 0 = sourceIndicator S ∧
      h 0 = 0 ∧
      (h = fun t ↦ ∫ s in (0 : ℝ)..t, (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x s) ∧
      (∀ t, HasDerivAt x (fun i ↦ meanFieldDrift A (x t) i) t) ∧
      (∀ t, HasDerivAt h
        (sourceIndicator S +
          ∫ s in (0 : ℝ)..t, (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ meanFieldDrift A (x s)) t) ∧
      ∀ t : ℝ, ¬ HasDerivAt h
        (∫ s in (0 : ℝ)..t, (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ meanFieldDrift A (x s)) t := by
  let h : ℝ → Fin 2 → ℝ :=
    fun t ↦ ∫ s in (0 : ℝ)..t, (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ chain2X s
  have hS : chain2S.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hh0 : h 0 = 0 := by simp [h]
  have hx'_cont : Continuous (fun t ↦ meanFieldDrift chain2A (chain2X t)) := by
    refine continuous_pi fun i ↦ ?_
    simp only [meanFieldDrift_def]
    have hmul : Continuous (fun t ↦ (chain2A *ᵥ chain2X t) i) := by
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
      exact continuous_const.mul ((continuous_apply j).comp chain2X_continuous)
    exact hmul.sub (((continuous_apply i).comp chain2X_continuous).mul hmul)
  have hh_ode : ∀ t, HasDerivAt h
      (sourceIndicator chain2S +
        ∫ s in (0 : ℝ)..t,
          (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ meanFieldDrift chain2A (chain2X s)) t := by
    intro t
    have hleib := convIntegral_hasDerivAt (K := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      continuous_const chain2X_hasDerivAt hx'_cont t
    simpa [h, chain2X_zero] using hleib
  have hnot : ∀ t : ℝ, ¬ HasDerivAt h
      (∫ s in (0 : ℝ)..t,
        (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ meanFieldDrift chain2A (chain2X s)) t := by
    intro t hbad
    have heq := (hh_ode t).unique hbad
    have heq0 := congr_fun heq 0
    simp only [Pi.add_apply] at heq0
    rw [sourceIndicator_mem (show (0 : Fin 2) ∈ chain2S from Finset.mem_singleton_self 0)] at heq0
    linarith
  exact ⟨chain2A, chain2S, chain2X, h, chain2A_isTransmission, chain2A_ne_zero, hS, chain2X_zero,
    hh0, rfl, chain2X_hasDerivAt, hh_ode, hnot⟩

section ExponentialKernels

variable [DecidableEq V]

private lemma toCLM_exp_smul_eq (C : Matrix V V ℝ) (s : ℝ) :
    (Matrix.toLin' (NormedSpace.exp (s • C))).toContinuousLinearMap =
      NormedSpace.exp (s • (Matrix.toLin' C).toContinuousLinearMap) := by
  simpa [LinearMap.map_smul] using toCLM_toLin'_exp (s • C)

private lemma continuous_exp_smul_mulVec (C : Matrix V V ℝ) {x : ℝ → (V → ℝ)}
    (hx : Continuous x) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • C) *ᵥ x s) := by
  let C_op : (V → ℝ) →L[ℝ] (V → ℝ) := (Matrix.toLin' C).toContinuousLinearMap
  have heq : (fun s : ℝ ↦ NormedSpace.exp (s • C) *ᵥ x s) =
      fun s : ℝ ↦ NormedSpace.exp (s • C_op) (x s) := by
    funext s
    rw [← Matrix.toLin'_apply, ← LinearMap.coe_toContinuousLinearMap', toCLM_exp_smul_eq]
  rw [heq]
  exact (differentiable_exp_smul_const ℝ C_op).continuous.clm_apply hx

private lemma continuous_exp_neg_sub_mulVec (B C : Matrix V V ℝ) {x : ℝ → (V → ℝ)}
    (hx : Continuous x) (u : ℝ) :
    Continuous (fun s : ℝ ↦ (B * NormedSpace.exp ((-(u - s)) • C)) *ᵥ x s) := by
  let B_op : (V → ℝ) →L[ℝ] (V → ℝ) := (Matrix.toLin' B).toContinuousLinearMap
  let C_op : (V → ℝ) →L[ℝ] (V → ℝ) := (Matrix.toLin' C).toContinuousLinearMap
  have heq : (fun s : ℝ ↦ (B * NormedSpace.exp ((-(u - s)) • C)) *ᵥ x s) =
      fun s : ℝ ↦ B_op (NormedSpace.exp ((-(u - s)) • C_op) (x s)) := by
    funext s
    rw [← Matrix.mulVec_mulVec]
    change B_op (NormedSpace.exp ((-(u - s)) • C) *ᵥ x s) = _
    rw [← Matrix.toLin'_apply, ← LinearMap.coe_toContinuousLinearMap', toCLM_exp_smul_eq]
  rw [heq]
  have hexp_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-(u - s)) • C_op)) :=
    (differentiable_exp_smul_const ℝ C_op).continuous.comp
      (continuous_const.sub continuous_id).neg
  exact B_op.continuous.comp (hexp_cont.clm_apply hx)

private lemma expSumKernel_integral_eq_sum {ι : Type*} [Fintype ι]
    (B C : ι → Matrix V V ℝ) {x : ℝ → (V → ℝ)} (hx : Continuous x) (u : ℝ) :
    (∫ s in (0 : ℝ)..u, expSumKernel B C (u - s) *ᵥ x s) =
      ∑ l : ι, ∫ s in (0 : ℝ)..u, (B l * NormedSpace.exp ((-(u - s)) • C l)) *ᵥ x s := by
  have hcongr :
      (fun s : ℝ ↦ expSumKernel B C (u - s) *ᵥ x s) =
        fun s : ℝ ↦ ∑ l : ι, (B l * NormedSpace.exp ((-(u - s)) • C l)) *ᵥ x s := by
    funext s
    rw [expSumKernel_def, Matrix.sum_mulVec]
  rw [hcongr, intervalIntegral.integral_finsetSum]
  intro l _
  exact (continuous_exp_neg_sub_mulVec (B l) (C l) hx u).intervalIntegrable 0 u

/-- Single-mode commuting exponential memory kernel (`K(t) = B exp(-t C)` with `B * C = C * B`):
the convolution integral `h(t) = ∫ s in 0..t, (B * exp(-(t - s) • C)) *ᵥ x s` unconditionally
satisfies `HasDerivAt h (B *ᵥ x t - C *ᵥ h t) t` (even when `x 0 ≠ 0`). -/
theorem expKernel_hasDerivAt (B C : Matrix V V ℝ) (hBC : B * C = C * B)
    {x : ℝ → (V → ℝ)} (hx : Continuous x) (t : ℝ) :
    let h : ℝ → (V → ℝ) :=
      fun u ↦ ∫ s in (0 : ℝ)..u, (B * NormedSpace.exp ((-(u - s)) • C)) *ᵥ x s
    HasDerivAt h (B *ᵥ x t - C *ᵥ h t) t := by
  intro h
  let u : ℝ → (V → ℝ) := fun r ↦ ∫ s in (0 : ℝ)..r, NormedSpace.exp (s • C) *ᵥ x s
  have hu_deriv : HasDerivAt u (NormedSpace.exp (t • C) *ᵥ x t) t := by
    have hc : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • C) *ᵥ x s) :=
      continuous_exp_smul_mulVec C hx
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hsplit : ∀ r : ℝ, h r = (B * NormedSpace.exp ((-r) • C)) *ᵥ u r := by
    intro r
    have hcomm_int :
        (Matrix.toLin' (B * NormedSpace.exp ((-r) • C))).toContinuousLinearMap (u r) =
          ∫ s in (0 : ℝ)..r,
            (Matrix.toLin' (B * NormedSpace.exp ((-r) • C))).toContinuousLinearMap
              (NormedSpace.exp (s • C) *ᵥ x s) := by
      have hc : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • C) *ᵥ x s) :=
        continuous_exp_smul_mulVec C hx
      exact (ContinuousLinearMap.intervalIntegral_comp_comm _
        (hc.intervalIntegrable 0 r)).symm
    have hker : ∀ s : ℝ,
        (B * NormedSpace.exp ((-(r - s)) • C)) *ᵥ x s =
          (B * NormedSpace.exp ((-r) • C)) *ᵥ (NormedSpace.exp (s • C) *ᵥ x s) := by
      intro s
      have hcomm : Commute ((-r) • C) (s • C) :=
        (Commute.refl C).smul_left (-r) |>.smul_right s
      have hexp : NormedSpace.exp ((-(r - s)) • C) =
          NormedSpace.exp ((-r) • C) * NormedSpace.exp (s • C) := by
        have harg : (-(r - s)) • C = (-r) • C + s • C := by
          rw [← add_smul]
          ring_nf
        rw [harg, Matrix.exp_add_of_commute _ _ hcomm]
      rw [hexp, ← Matrix.mul_assoc, Matrix.mulVec_mulVec]
    calc
      h r = ∫ s in (0 : ℝ)..r,
            (B * NormedSpace.exp ((-r) • C)) *ᵥ (NormedSpace.exp (s • C) *ᵥ x s) := by
          refine intervalIntegral.integral_congr fun s _ ↦ hker s
      _ = (B * NormedSpace.exp ((-r) • C)) *ᵥ u r := by
          simpa [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
            Matrix.mul_assoc] using hcomm_int.symm
  let B_op : (V → ℝ) →L[ℝ] (V → ℝ) := (Matrix.toLin' B).toContinuousLinearMap
  let C_op : (V → ℝ) →L[ℝ] (V → ℝ) := (Matrix.toLin' C).toContinuousLinearMap
  let E_op : ℝ → ((V → ℝ) →L[ℝ] (V → ℝ)) := fun r ↦ NormedSpace.exp (r • C_op)
  let L_op : ℝ → ((V → ℝ) →L[ℝ] (V → ℝ)) := fun r ↦ B_op * E_op (-r)
  have hBC_op : B_op * C_op = C_op * B_op := by
    ext v i
    have hmul : (Matrix.toLin' (B * C)).toContinuousLinearMap =
        (Matrix.toLin' (C * B)).toContinuousLinearMap := by
      rw [hBC]
    have hmul' := congr_fun (DFunLike.congr_fun hmul v) i
    simpa [B_op, C_op, ContinuousLinearMap.mul_def, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, Matrix.mulVec_mulVec] using hmul'
  have hL_deriv : HasDerivAt L_op (-(C_op * L_op t)) t := by
    have hneg : HasDerivAt (fun r : ℝ ↦ -r) (-1) t := (hasDerivAt_id t).neg
    have hexp : HasDerivAt (fun r : ℝ ↦ E_op (-r))
        ((-1 : ℝ) • (C_op * E_op (-t))) t :=
      (hasDerivAt_exp_smul_const' C_op (-t)).scomp t hneg
    have hmul := (hasDerivAt_const t B_op).mul hexp
    convert hmul using 1
    simp only [L_op, zero_mul, zero_add, neg_smul, one_smul, mul_neg, neg_inj, ← mul_assoc]
    rw [hBC_op]
  have happ := hL_deriv.clm_apply hu_deriv
  have hfun : (fun r : ℝ ↦ L_op r (u r)) = h := by
    funext r
    have hL_eq :
        L_op r = (Matrix.toLin' (B * NormedSpace.exp ((-r) • C))).toContinuousLinearMap := by
      ext v i
      simp [L_op, B_op, C_op, E_op, ContinuousLinearMap.mul_def,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, ← toCLM_exp_smul_eq,
        Matrix.mulVec_mulVec]
    rw [hL_eq]
    simpa [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using (hsplit r).symm
  rw [hfun] at happ
  convert happ using 1
  have hexp_inv : NormedSpace.exp ((-t) • C) * NormedSpace.exp (t • C) = 1 := by
    have hcomm : Commute ((-t) • C) (t • C) :=
      (Commute.refl C).smul_left (-t) |>.smul_right t
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  have h1 : (-(C_op * L_op t)) (u t) = -(C *ᵥ h t) := by
    have hL_eq : L_op t (u t) = h t := congr_fun hfun t
    simp only [neg_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [hL_eq]
    simp [C_op, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
  have h2 : L_op t (NormedSpace.exp (t • C) *ᵥ x t) = B *ᵥ x t := by
    have hL_eq : L_op t =
        (Matrix.toLin' (B * NormedSpace.exp ((-t) • C))).toContinuousLinearMap := by
      ext v i
      simp [L_op, B_op, C_op, E_op, ContinuousLinearMap.mul_def,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, ← toCLM_exp_smul_eq,
        Matrix.mulVec_mulVec]
    rw [hL_eq, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hexp_inv, Matrix.mul_one]
  rw [h1, h2]
  abel

/-- Equivalence between the single-mode commuting exponential memory convolution and the
non-delay ODE `h' = B x - C h` with `h 0 = 0`. -/
theorem expKernel_ode_iff (B C : Matrix V V ℝ) (hBC : B * C = C * B)
    {x : ℝ → (V → ℝ)} (hx : Continuous x) (h : ℝ → (V → ℝ)) :
    (∀ t, h t = ∫ s in (0 : ℝ)..t, (B * NormedSpace.exp ((-(t - s)) • C)) *ᵥ x s) ↔
      (h 0 = 0 ∧ ∀ t, HasDerivAt h (B *ᵥ x t - C *ᵥ h t) t) := by
  constructor
  · intro hh
    have hh_eq : h = fun u ↦ ∫ s in (0 : ℝ)..u, (B * NormedSpace.exp ((-(u - s)) • C)) *ᵥ x s :=
      funext hh
    refine ⟨by simp [hh 0], fun t ↦ ?_⟩
    rw [hh_eq]
    exact expKernel_hasDerivAt B C hBC hx t
  · rintro ⟨hh0, hh_ode⟩ t
    let h_conv : ℝ → (V → ℝ) :=
      fun u ↦ ∫ s in (0 : ℝ)..u, (B * NormedSpace.exp ((-(u - s)) • C)) *ᵥ x s
    have hconv_ode : ∀ s, HasDerivAt h_conv (B *ᵥ x s - C *ᵥ h_conv s) s :=
      fun s ↦ expKernel_hasDerivAt B C hBC hx s
    let d : ℝ → (V → ℝ) := fun s ↦ h s - h_conv s
    have hd_ode : ∀ s, HasDerivAt d (-(C *ᵥ d s)) s := by
      intro s
      have hs := (hh_ode s).sub (hconv_ode s)
      convert hs using 1
      simp [d, Matrix.mulVec_sub]
    let C_op : (V → ℝ) →L[ℝ] (V → ℝ) := (Matrix.toLin' C).toContinuousLinearMap
    let E_op : ℝ → ((V → ℝ) →L[ℝ] (V → ℝ)) := fun s ↦ NormedSpace.exp (s • C_op)
    have hE_deriv : ∀ s, HasDerivAt E_op (E_op s * C_op) s :=
      fun s ↦ hasDerivAt_exp_smul_const C_op s
    let w : ℝ → (V → ℝ) := fun s ↦ E_op s (d s)
    have hw_deriv : ∀ s, HasDerivAt w 0 s := by
      intro s
      have happ := (hE_deriv s).clm_apply (hd_ode s)
      convert happ using 1
      have hmul : (E_op s * C_op) (d s) = E_op s (C *ᵥ d s) := by
        simp [C_op, ContinuousLinearMap.mul_def, LinearMap.coe_toContinuousLinearMap',
          Matrix.toLin'_apply]
      rw [hmul, map_neg]
      abel
    have hw_diff : Differentiable ℝ w := fun s ↦ (hw_deriv s).differentiableAt
    have hw_eq : w t = w 0 := is_const_of_deriv_eq_zero hw_diff (fun s ↦ (hw_deriv s).deriv) t 0
    have hw0 : w 0 = 0 := by
      simp [w, E_op, d, hh0, h_conv]
    have hEt : NormedSpace.exp (t • C) *ᵥ d t = 0 := by
      have hE_eq : E_op t = (Matrix.toLin' (NormedSpace.exp (t • C))).toContinuousLinearMap :=
        (toCLM_exp_smul_eq C t).symm
      have hwt0 := hw_eq.trans hw0
      dsimp [w] at hwt0
      rw [hE_eq, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] at hwt0
      exact hwt0
    have hexp_inv : NormedSpace.exp ((-t) • C) * NormedSpace.exp (t • C) = 1 := by
      have hcomm : Commute ((-t) • C) (t • C) :=
        (Commute.refl C).smul_left (-t) |>.smul_right t
      rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero]
    have hd_zero : d t = 0 := by
      calc
        d t = (1 : Matrix V V ℝ) *ᵥ d t := (Matrix.one_mulVec (d t)).symm
        _ = (NormedSpace.exp ((-t) • C) * NormedSpace.exp (t • C)) *ᵥ d t := by rw [hexp_inv]
        _ = NormedSpace.exp ((-t) • C) *ᵥ (NormedSpace.exp (t • C) *ᵥ d t) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = NormedSpace.exp ((-t) • C) *ᵥ 0 := by rw [hEt]
        _ = 0 := Matrix.mulVec_zero _
    exact sub_eq_zero.mp hd_zero

/-- Mode-by-mode ODE for an exponential-sum kernel `K(t) = ∑ l, B_l exp(-t C_l)` with
`∀ l, B_l * C_l = C_l * B_l`: each mode memory `h_l(t) = ∫₀ᵗ B_l exp(-(t-s) C_l) x(s) ds`
satisfies `h_l'(t) = B_l *ᵥ x t - C_l *ᵥ h_l t`. -/
theorem expSumKernel_mode_hasDerivAt {ι : Type*}
    (B C : ι → Matrix V V ℝ) (hBC : ∀ l, B l * C l = C l * B l)
    {x : ℝ → (V → ℝ)} (hx : Continuous x) (l : ι) (t : ℝ) :
    let hMode : ι → ℝ → (V → ℝ) :=
      fun k u ↦ ∫ s in (0 : ℝ)..u, (B k * NormedSpace.exp ((-(u - s)) • C k)) *ᵥ x s
    HasDerivAt (hMode l) (B l *ᵥ x t - C l *ᵥ hMode l t) t :=
  expKernel_hasDerivAt (B l) (C l) (hBC l) hx t

/-- Exact coupled ODE for the total exponential-sum memory `h(t) = ∫₀ᵗ K(t-s) x(s) ds`:
`h'(t) = ∑ l, (B_l *ᵥ x t - C_l *ᵥ h_l t)` (repairing the literal `h' = ∑ l, (B_l x - C_l h)`
printed in `prop:rnn` when `L ≥ 2`). -/
theorem expSumKernel_hasDerivAt {ι : Type*} [Fintype ι]
    (B C : ι → Matrix V V ℝ) (hBC : ∀ l, B l * C l = C l * B l)
    {x : ℝ → (V → ℝ)} (hx : Continuous x) (t : ℝ) :
    let hMode : ι → ℝ → (V → ℝ) :=
      fun k u ↦ ∫ s in (0 : ℝ)..u, (B k * NormedSpace.exp ((-(u - s)) • C k)) *ᵥ x s
    HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, expSumKernel B C (u - s) *ᵥ x s)
      (∑ l : ι, (B l *ᵥ x t - C l *ᵥ hMode l t)) t := by
  intro hMode
  have hsum_eq :
      (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, expSumKernel B C (u - s) *ᵥ x s) =
        fun u : ℝ ↦ ∑ l : ι, hMode l u :=
    funext fun u ↦ expSumKernel_integral_eq_sum B C hx u
  rw [hsum_eq]
  exact HasDerivAt.fun_sum fun l _ ↦ expSumKernel_mode_hasDerivAt B C hBC hx l t

/-- Full equivalence (`eq:dde`, `eq:dde_init`, `prop:rnn`, `eq:g`) for the single-mode commuting
kernel `K(t) = B * exp(-t C)`: `x` solves the NMF delay differential equation with memory
convolution `h(t) = ∫₀ᵗ K(t-s) x(s) ds` iff `(x, h)` solves the non-delay coupled ODE
`nmfVectorField eps A B C eta (x t, h t)` with initial state `(sourceIndicator S, 0)`. -/
theorem nmf_dde_iff_ode {Θ : Type*} (eps : (V → ℝ) → (V → ℝ) → Θ → (V → ℝ))
    (A B C : Matrix V V ℝ) (hBC : B * C = C * B) (eta : Θ) (S : Finset V)
    {x : ℝ → (V → ℝ)} (hx : Continuous x) :
    (x 0 = sourceIndicator S ∧
      ∀ t, HasDerivAt x
        (fun i ↦ meanFieldDrift A (x t) i +
          eps (x t) (∫ s in (0 : ℝ)..t, (B * NormedSpace.exp ((-(t - s)) • C)) *ᵥ x s) eta i)
        t) ↔
    ∃ h : ℝ → (V → ℝ),
      x 0 = sourceIndicator S ∧ h 0 = 0 ∧
      (∀ t, HasDerivAt x (nmfVectorField eps A B C eta (x t, h t)).1 t) ∧
      (∀ t, HasDerivAt h (nmfVectorField eps A B C eta (x t, h t)).2 t) := by
  constructor
  · rintro ⟨hx0, hx_ode⟩
    let h : ℝ → (V → ℝ) :=
      fun u ↦ ∫ s in (0 : ℝ)..u, (B * NormedSpace.exp ((-(u - s)) • C)) *ᵥ x s
    have hh_ode := (expKernel_ode_iff B C hBC hx h).mp (fun _ ↦ rfl)
    refine ⟨h, hx0, hh_ode.1, fun t ↦ ?_, fun t ↦ ?_⟩
    · simpa only [nmfVectorField_fst] using hx_ode t
    · simpa only [nmfVectorField_snd] using hh_ode.2 t
  · rintro ⟨h, hx0, hh0, hx_ode, hh_ode⟩
    have hh_ode' : ∀ t, HasDerivAt h (B *ᵥ x t - C *ᵥ h t) t := fun t ↦ by
      simpa only [nmfVectorField_snd] using hh_ode t
    have hconv := (expKernel_ode_iff B C hBC hx h).mpr ⟨hh0, hh_ode'⟩
    refine ⟨hx0, fun t ↦ ?_⟩
    simpa only [nmfVectorField_fst, hconv t] using hx_ode t

end ExponentialKernels

/-- Full equivalence (`prop:rnn` multi-mode repair) for a general commuting exponential-sum
kernel `K(t) = ∑ l, B_l * exp(-t C_l)`: `x` solves the NMF delay differential equation with
memory convolution `∫₀ᵗ K(t-s) x(s) ds` iff there exist mode memories `hMode : ι → ℝ → (V → ℝ)`
satisfying `hMode l 0 = 0`, `hMode l' = B l *ᵥ x - C l *ᵥ hMode l`, and the coupled `x`-ODE
driven by `∑ l, hMode l t`. -/
theorem nmf_multimode_dde_iff_ode {ι Θ : Type*} [Fintype ι]
    (eps : (V → ℝ) → (V → ℝ) → Θ → (V → ℝ))
    (A : Matrix V V ℝ) (B C : ι → Matrix V V ℝ)
    (hBC : ∀ l, B l * C l = C l * B l) (eta : Θ) (S : Finset V)
    {x : ℝ → (V → ℝ)} (hx : Continuous x) :
    (x 0 = sourceIndicator S ∧
      ∀ t, HasDerivAt x
        (fun i ↦ meanFieldDrift A (x t) i +
          eps (x t) (∫ s in (0 : ℝ)..t, expSumKernel B C (t - s) *ᵥ x s) eta i) t) ↔
    ∃ hMode : ι → ℝ → (V → ℝ),
      x 0 = sourceIndicator S ∧
      (∀ l, hMode l 0 = 0) ∧
      (∀ l t, HasDerivAt (hMode l) (B l *ᵥ x t - C l *ᵥ hMode l t) t) ∧
      (∀ t, HasDerivAt x
        (fun i ↦ meanFieldDrift A (x t) i + eps (x t) (∑ l : ι, hMode l t) eta i) t) := by
  classical
  constructor
  · rintro ⟨hx0, hx_ode⟩
    let hMode : ι → ℝ → (V → ℝ) :=
      fun l u ↦ ∫ s in (0 : ℝ)..u, (B l * NormedSpace.exp ((-(u - s)) • C l)) *ᵥ x s
    refine ⟨hMode, hx0, fun l ↦ by simp [hMode],
      fun l t ↦ expSumKernel_mode_hasDerivAt B C hBC hx l t, fun t ↦ ?_⟩
    simpa only [expSumKernel_integral_eq_sum B C hx t] using hx_ode t
  · rintro ⟨hMode, hx0, hh0, hh_ode, hx_ode⟩
    have hmode_eq : ∀ l t,
        hMode l t = ∫ s in (0 : ℝ)..t, (B l * NormedSpace.exp ((-(t - s)) • C l)) *ᵥ x s :=
      fun l ↦ (expKernel_ode_iff (B l) (C l) (hBC l) hx (hMode l)).mpr ⟨hh0 l, hh_ode l⟩
    refine ⟨hx0, fun t ↦ ?_⟩
    have hsum : (∑ l : ι, hMode l t) = ∫ s in (0 : ℝ)..t, expSumKernel B C (t - s) *ᵥ x s := by
      rw [expSumKernel_integral_eq_sum B C hx t]
      exact Finset.sum_congr rfl fun l _ ↦ hmode_eq l t
    simpa only [hsum] using hx_ode t

/-- Counterexample disproving the literal multi-mode ODE claim `h' = ∑ l, (B_l x - C_l h)` in
`prop:rnn` (`nmf_arxiv.tex:331`) on a non-degenerate 2-node transmission network (`A ≠ 0`,
`S = {0}` proper nonempty) with `L = Fin 2`, `B 0 = B 1 = 1`, `C 0 = 0`, `C 1 = 1` (commuting):
at `t = 1` and coordinate `0`, the true derivative is `1 + exp(-1)`, whereas the literal formula
gives `exp(-1)`. -/
theorem prop_rnn_multimode_counterexample :
    ∃ (B C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (S : Finset (Fin 2))
      (A : Matrix (Fin 2) (Fin 2) ℝ) (x h : ℝ → Fin 2 → ℝ),
      IsTransmissionMatrix A ∧
      A ≠ 0 ∧
      S.Nonempty ∧
      S ≠ Finset.univ ∧
      (∀ l, B l * C l = C l * B l) ∧
      x 0 = sourceIndicator S ∧
      h 0 = 0 ∧
      (h = fun t ↦ ∫ s in (0 : ℝ)..t, expSumKernel B C (t - s) *ᵥ x s) ∧
      (∀ t, HasDerivAt x (fun i ↦ meanFieldDrift A (x t) i) t) ∧
      ¬ HasDerivAt h (∑ l : Fin 2, (B l *ᵥ x 1 - C l *ᵥ h 1)) 1 := by
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![0, 1]
  let h : ℝ → Fin 2 → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, expSumKernel B C (t - s) *ᵥ chain2X s
  have hS : chain2S.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hS_ne_univ : chain2S ≠ Finset.univ := by
    intro hU
    have h1 : (1 : Fin 2) ∈ chain2S := hU.symm ▸ Finset.mem_univ 1
    simp [chain2S] at h1
  have hBC : ∀ l, B l * C l = C l * B l := fun l ↦ by simp [B]
  have hh0 : h 0 = 0 := by simp [h]
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  have h0_eval : ∀ u : ℝ,
      (∫ s in (0 : ℝ)..u, (B 0 * NormedSpace.exp ((-(u - s)) • C 0)) *ᵥ chain2X s) 0 = u := by
    intro u
    have hc := continuous_exp_neg_sub_mulVec (B 0) (C 0) chain2X_continuous u
    have heval := p0.intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
    change p0 (∫ s in (0 : ℝ)..u, (B 0 * NormedSpace.exp ((-(u - s)) • C 0)) *ᵥ chain2X s) = u
    rw [← heval]
    have hcongr : (fun s : ℝ ↦
        p0 ((B 0 * NormedSpace.exp ((-(u - s)) • C 0)) *ᵥ chain2X s)) = fun _ ↦ (1 : ℝ) := by
      funext s
      simp [p0, B, C, chain2X, NormedSpace.exp_zero]
    rw [hcongr]
    simp [intervalIntegral.integral_const]
  have h1_eval : ∀ u : ℝ,
      (∫ s in (0 : ℝ)..u, (B 1 * NormedSpace.exp ((-(u - s)) • C 1)) *ᵥ chain2X s) 0 =
        1 - Real.exp (-u) := by
    intro u
    have hexp1 : ∀ r : ℝ, NormedSpace.exp (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        Matrix.diagonal (fun _ : Fin 2 ↦ Real.exp r) := by
      intro r
      have hdiag : r • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ r) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [hdiag, Matrix.exp_diagonal]
      congr 1
      funext i
      rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
    have hc := continuous_exp_neg_sub_mulVec (B 1) (C 1) chain2X_continuous u
    have heval := p0.intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
    change p0 (∫ s in (0 : ℝ)..u, (B 1 * NormedSpace.exp ((-(u - s)) • C 1)) *ᵥ chain2X s) =
      1 - Real.exp (-u)
    rw [← heval]
    have hcongr : (fun s : ℝ ↦
        p0 ((B 1 * NormedSpace.exp ((-(u - s)) • C 1)) *ᵥ chain2X s)) =
        fun s : ℝ ↦ Real.exp (s - u) := by
      funext s
      have hC1 : C 1 = 1 := rfl
      simp only [p0, ContinuousLinearMap.proj_apply, hC1, hexp1]
      simp [B, chain2X, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hcongr]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun r : ℝ ↦ Real.exp (r - u))
        (Real.exp (s - u)) s := by
      intro s _
      simpa using ((hasDerivAt_id s).sub_const u).exp
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).intervalIntegrable
        (μ := MeasureTheory.volume) 0 u)
    simpa [sub_self, Real.exp_zero, zero_sub] using hint
  have h_true_deriv := expSumKernel_hasDerivAt B C hBC chain2X_continuous 1
  have hnot : ¬ HasDerivAt h (∑ l : Fin 2, (B l *ᵥ chain2X 1 - C l *ᵥ h 1)) 1 := by
    intro hbad
    have heq := h_true_deriv.unique hbad
    have heq0 := congr_fun heq 0
    have htot1 : h 1 0 = 2 - Real.exp (-1) := by
      have hsum := expSumKernel_integral_eq_sum B C chain2X_continuous 1
      change (∫ s in (0 : ℝ)..1, expSumKernel B C (1 - s) *ᵥ chain2X s) 0 = 2 - Real.exp (-1)
      rw [hsum, Fin.sum_univ_two, Pi.add_apply, h0_eval 1, h1_eval 1]
      ring
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply] at heq0
    have hB0 : (B 0 *ᵥ chain2X 1) 0 = 1 := by simp [B, chain2X]
    have hB1 : (B 1 *ᵥ chain2X 1) 0 = 1 := by simp [B, chain2X]
    have hC0 : ∀ v : Fin 2 → ℝ, (C 0 *ᵥ v) 0 = 0 := fun v ↦ by simp [C]
    have hC1 : ∀ v : Fin 2 → ℝ, (C 1 *ᵥ v) 0 = v 0 := fun v ↦ by
      have : C 1 = 1 := rfl
      rw [this, Matrix.one_mulVec]
    simp only [hB0, hB1, hC0, hC1, h1_eval 1, htot1] at heq0
    linarith
  exact ⟨B, C, chain2S, chain2A, chain2X, h, chain2A_isTransmission, chain2A_ne_zero, hS,
    hS_ne_univ, hBC, chain2X_zero, hh0, rfl, chain2X_hasDerivAt, hnot⟩

end DelayReductionPropRNN

section NonVacuity

/-- Concrete non-vacuity witness on `Fin 2` instantiating `nmf_dde_iff_ode` (with `eps = 0`)
for a nonzero transmission matrix `A`, nonzero commuting memory matrices `B, C`, and a
non-trivial trajectory `x` starting from `sourceIndicator {0} ≠ 0`. -/
theorem delayReduction_nonvacuity :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ) (S : Finset (Fin 2)) (x h : ℝ → Fin 2 → ℝ),
      IsTransmissionMatrix A ∧
      A ≠ 0 ∧
      B ≠ 0 ∧
      C ≠ 0 ∧
      B * C = C * B ∧
      x 0 = sourceIndicator S ∧
      x 0 ≠ 0 ∧
      h 0 = 0 ∧
      (∀ t, HasDerivAt x
        (fun i ↦ meanFieldDrift A (x t) i +
          (fun (_ _ : Fin 2 → ℝ) (_ : ℝ) ↦ (0 : Fin 2 → ℝ))
            (x t) (∫ s in (0 : ℝ)..t, (B * NormedSpace.exp ((-(t - s)) • C)) *ᵥ x s) 0 i) t) ∧
      (∀ t, HasDerivAt x
        (nmfVectorField (fun _ _ (_ : ℝ) ↦ 0) A B C 0 (x t, h t)).1 t) ∧
      (∀ t, HasDerivAt h
        (nmfVectorField (fun _ _ (_ : ℝ) ↦ 0) A B C 0 (x t, h t)).2 t) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let eps : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ _ ↦ 0
  have hB_ne : B ≠ 0 := one_ne_zero
  have hC_ne : C ≠ 0 := by
    intro h0
    have h00 : C 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := congr_fun (congr_fun h0 0) 0
    simp only [C, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.zero_apply] at h00
    norm_num at h00
  have hBC : B * C = C * B := by simp [B, C]
  have hx0_ne : chain2X 0 ≠ 0 := by
    intro h0
    have h00 := congr_fun h0 0
    simp [chain2X] at h00
  have hx_dde : ∀ t, HasDerivAt chain2X
      (fun i ↦ meanFieldDrift chain2A (chain2X t) i +
        eps (chain2X t)
          (∫ s in (0 : ℝ)..t, (B * NormedSpace.exp ((-(t - s)) • C)) *ᵥ chain2X s) 0 i) t := by
    intro t
    simpa [eps] using chain2X_hasDerivAt t
  obtain ⟨h, -, hh0, hx_ode, hh_ode⟩ :=
    (nmf_dde_iff_ode eps chain2A B C hBC 0 chain2S chain2X_continuous).mp ⟨chain2X_zero, hx_dde⟩
  exact ⟨chain2A, B, C, chain2S, chain2X, h, chain2A_isTransmission, chain2A_ne_zero,
    hB_ne, hC_ne, hBC, chain2X_zero, hx0_ne, hh0, hx_dde, hx_ode, hh_ode⟩

end NonVacuity

end

end Papers.arxiv_2106_02608
