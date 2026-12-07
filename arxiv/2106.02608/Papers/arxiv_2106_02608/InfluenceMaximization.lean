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

public import PaperLib.Optimization.BoxProjection.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2106_02608.Defs
public import Papers.arxiv_2106_02608.OptimalControl

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Relaxation Influence Maximization via Neural Mean-Field Dynamics

Formalization of Sections 1.4 and 3 (and Appendix A.5) of He, Zha, and Ye
(`arXiv:2106.02608v1`) under standard Lean axioms.

## Main results

- `Papers.arxiv_2106_02608.ceFlow`, `Papers.arxiv_2106_02608.ceJacGx`,
  `Papers.arxiv_2106_02608.thm_infmax_grad_counterexample`,
  `Papers.arxiv_2106_02608.thm_infmax_grad_counterexample_nonvacuity`:
  Standard-Lean-axioms counterexample refuting the literal forward-ODE gradient claim in
  `thm:infmax-grad` (`eq:infmax-NMF`) on the 2-node directed cascade `0 → 1`.
- `Papers.arxiv_2106_02608.infmax_grad_repaired`,
  `Papers.arxiv_2106_02608.infmax_grad_repaired_nonvacuity`:
  Exact gradient formula via the full-state backward adjoint ODE `(p_x, p_h)` and its
  2-node non-vacuity witness.
- `Papers.arxiv_2106_02608.infmax_grad_constant_decoupled_eq_forward`:
  Decoupled constant-Jacobian regime where the forward sensitivity ODE agrees with `p_x(0)`.
- `Papers.arxiv_2106_02608.cappedSimplex`,
  `Papers.arxiv_2106_02608.infmaxRegularizer`,
  `Papers.arxiv_2106_02608.hasGradientAt_infmaxRegularizer`,
  `Papers.arxiv_2106_02608.discrete_infmax_le_neg_relaxed`:
  Capped-simplex relaxation set `U` (reusing `BoxProjection.uniformBoxSimplexSet 0 1 n₀`),
  binary-encouraging regularizer `R(u) = ∑ i, u_i (1 - u_i)`, and exact relaxation inequality
  between the discrete influence maximization problem (`eq:im`, `eq:im_control`) and the
  continuous relaxation (`eq:im_relax`).
- `Papers.arxiv_2106_02608.cappedSimplex_convex`,
  `Papers.arxiv_2106_02608.cappedSimplex_isBounded`,
  `Papers.arxiv_2106_02608.cappedSimplex_isCompact`,
  `Papers.arxiv_2106_02608.cappedSimplex_nonempty_iff`,
  `Papers.arxiv_2106_02608.exists_unique_cappedSimplex_proj`,
  `Papers.arxiv_2106_02608.cappedSimplexProj`,
  `Papers.arxiv_2106_02608.cappedSimplexProj_eq_boxSimplexProj`,
  `Papers.arxiv_2106_02608.cappedSimplexProj_nonexpansive`,
  `Papers.arxiv_2106_02608.infmaxPGDStep`,
  `Papers.arxiv_2106_02608.infmaxPGDStep_fixedPoint_iff`:
  Convexity, boundedness, compactness, canonical `Optimization.metricProj` and
  `BoxProjection.boxSimplexProj` QP orthogonal projection (`eq:im_qp`), and KKT fixed-point
  characterization for projected gradient descent (`alg:nmf_infmax`).

## Source correspondence

- Discrete influence maximization (`eq:im`, `eq:im_control`), continuous relaxation
  (`eq:im_relax`), QP projection (`eq:im_qp`), `thm:infmax-grad` (`eq:infmax-NMF`), and
  `alg:nmf_infmax`: `nmf_arxiv.tex` §1.4, §3, and Appendix A.5.
- Source statement discrepancy and repair for `thm:infmax-grad`:
  `Papers/arxiv_2106_02608/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2106_02608

open Filter MeasureTheory Set
open scoped InnerProduct InnerProductSpace Interval RealInnerProductSpace Topology

public section

section NMF2Helpers

private noncomputable def nmf2 (a b : ℝ) : NMFState (Fin 2) :=
  WithLp.toLp 2 (WithLp.toLp 2 ![a, b], (0 : EuclideanSpace ℝ (Fin 2)))

private lemma nmf2_ext {z w : NMFState (Fin 2)}
    (h0 : z.fst 0 = w.fst 0) (h1 : z.fst 1 = w.fst 1) (hs : z.snd = w.snd) : z = w := by
  apply WithLp.ofLp_injective; ext1
  · apply WithLp.ofLp_injective; ext i; fin_cases i <;> assumption
  · exact hs

private lemma euclid2_hasDerivAt {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s]) (WithLp.toLp 2 ![d₀, d₁]) t :=
  ((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2 ![f₀ t, f₁ t]).comp_hasDerivAt t
    (hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption)).congr_deriv rfl

private lemma nmf2_hasDerivAt {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun s ↦ nmf2 (f₀ s) (f₁ s)) (nmf2 d₀ d₁) t :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((euclid2_hasDerivAt h₀ h₁).prodMk (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))))

end NMF2Helpers

section InfluenceMaximization

/-- Explicit exact solution `m(t; u) = (x(t; u), 0)` to the 2-node directed NMF ODE
`m'(t) = nmfFieldHilbert 0 ceTransMatrix 0 0 () (m t)` with `m(0) = (u, 0)`. -/
noncomputable def ceFlow (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : NMFState (Fin 2) :=
  WithLp.toLp 2
    (WithLp.toLp 2 ![u 0, 1 - (1 - u 1) * Real.exp (-u 0 * t)],
      (0 : EuclideanSpace ℝ (Fin 2)))

lemma ceFlow_def (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ceFlow u t =
    WithLp.toLp 2 (WithLp.toLp 2 ![u 0, 1 - (1 - u 1) * Real.exp (-u 0 * t)],
      (0 : EuclideanSpace ℝ (Fin 2))) := by unfold ceFlow; rfl

@[simp]
lemma ceFlow_fst (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (ceFlow u t).fst i = (![u 0, 1 - (1 - u 1) * Real.exp (-u 0 * t)] : Fin 2 → ℝ) i := by
  unfold ceFlow; rfl

@[simp]
lemma ceFlow_snd (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : (ceFlow u t).snd = 0 := by
  unfold ceFlow; rfl

@[simp]
lemma ceFlow_zero (u : EuclideanSpace ℝ (Fin 2)) : ceFlow u 0 = WithLp.toLp 2 (u, 0) :=
  nmf2_ext (by simp) (by simp) (by simp)

lemma ceFlow_hasDerivAt (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (ceFlow u)
      (nmfFieldHilbert (fun _ _ (_ : ℝ) _ ↦ 0) ceTransMatrix 0 0 0 (ceFlow u t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-u 0 * s)) (Real.exp (-u 0 * t) * (-u 0)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-u 0)).exp
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - (1 - u 1) * Real.exp (-u 0 * s))
      (u 0 * ((1 - u 1) * Real.exp (-u 0 * t))) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hexp.const_mul (1 - u 1))).congr_deriv (by ring)
  refine (nmf2_hasDerivAt (hasDerivAt_const t (u 0)) h1).congr_deriv ?_
  exact nmf2_ext (by simp [meanFieldDrift_ceTransMatrix_0, nmf2])
    (by simp [meanFieldDrift_ceTransMatrix_1, nmf2]) (by simp [nmf2])

/-- Exact spatial Jacobian `D_x g_x(x, h)` for the 2-node directed NMF drift `ceTransMatrix`. -/
noncomputable def ceJacGx (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![0, (1 - x 1) * v 0 - x 0 * v 1]
  map_add' v w := by apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp; ring
  map_smul' c v := by apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp; ring
  cont := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp <|
    continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
          (continuous_const.mul (PiLp.continuous_apply 2 _ 1))

@[simp]
lemma ceJacGx_apply (x v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ceJacGx x v i = (![0, (1 - x 1) * v 0 - x 0 * v 1] : Fin 2 → ℝ) i := by unfold ceJacGx; rfl

lemma hasFDerivAt_ceGx (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (nmfFieldHilbert (fun _ _ (_ : ℝ) _ ↦ 0)
      ceTransMatrix 0 0 0 (WithLp.toLp 2 (z, 0))).fst) (ceJacGx x) x := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * (1 - z 1))
      (((1 - x 1) : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 -
        (x 0 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x := by
    refine ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0).mul
      ((hasFDerivAt_const (1 : ℝ) x).sub (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1))).congr_fderiv
      ?_
    ext v; simp [smul_eq_mul]; ring
  have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ![0, z 0 * (1 - z 1)])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then 0 else
        ((1 - x 1) : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 -
          (x 0 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hasFDerivAt_const (0 : ℝ) x
      · exact h1
  have hcomp := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2 _).comp x hpi
  refine (hcomp.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
  · ext v i; fin_cases i <;> simp [smul_eq_mul]
  · apply WithLp.ofLp_injective; ext i
    fin_cases i <;> simp [meanFieldDrift_ceTransMatrix_0, meanFieldDrift_ceTransMatrix_1]

@[simp]
lemma adjoint_ceJacGx_apply (x s : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ((ceJacGx x)†) s i = (![(1 - x 1) * s 1, -x 0 * s 1] : Fin 2 → ℝ) i := by
  have hadj : ((ceJacGx x)†) s = WithLp.toLp 2 ![(1 - x 1) * s 1, -x 0 * s 1] := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  rw [hadj]

private lemma ce_exp_ineq : Real.exp (-1) < (1 - Real.exp (-2)) / 2 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  have he1 : Real.exp (-1) = Real.exp 1 / Real.exp 2 := by
    rw [Real.exp_neg, eq_div_iff hpos.ne', hexp2, ← mul_assoc,
      inv_mul_cancel₀ (Real.exp_pos 1).ne', one_mul]
  rw [he1, Real.exp_neg, ← one_div, div_lt_div_iff₀ hpos (by norm_num)]
  have hdiv : 2 * Real.exp 1 < (1 - 1 / Real.exp 2) * Real.exp 2 := by
    have h2 : 1 + 2 * Real.exp 1 < Real.exp 2 := by nlinarith
    calc 2 * Real.exp 1 < Real.exp 2 - 1 := by linarith
      _ = (1 - 1 / Real.exp 2) * Real.exp 2 := by field_simp [hpos.ne']
  linarith

private noncomputable def ceForwardS (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 + (1 - Real.exp (-t)) / 2, Real.exp (-t / 2)]

private lemma ceForwardS_zero : ceForwardS 0 = WithLp.toLp 2 ![1, 1] := by
  apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp [ceForwardS]

private lemma ceForwardS_ode (u₀ : EuclideanSpace ℝ (Fin 2))
    (hu₀ : u₀ = WithLp.toLp 2 ![1 / 2, 1 / 2]) (t : ℝ) :
    HasDerivAt ceForwardS (((ceJacGx (ceFlow u₀ t).fst)†) (ceForwardS t)) t := by
  have hexp0 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have h0 : HasDerivAt (fun r : ℝ ↦ 1 + (1 - Real.exp (-r)) / 2) (Real.exp (-t) / 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_const t (1 : ℝ)).sub
      hexp0).div_const 2)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r / 2)) (-(1 / 2) * Real.exp (-t / 2)) t :=
    (((hasDerivAt_id t).neg.div_const 2).exp).congr_deriv (by dsimp; ring)
  refine (euclid2_hasDerivAt h0 h1).congr_deriv ?_
  apply WithLp.ofLp_injective; ext i; fin_cases i
  · have hexp : Real.exp (-u₀ 0 * t) * Real.exp (-t / 2) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; simp [hu₀]; ring
    simp only [ceForwardS, adjoint_ceJacGx_apply, ceFlow_fst, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hu1 : u₀ 1 = 1 / 2 := by simp [hu₀]
    rw [hu1, show (1 : ℝ) - (1 - (1 - 1 / 2) * Real.exp (-u₀ 0 * t)) =
      (1 / 2 : ℝ) * Real.exp (-u₀ 0 * t) by ring]
    calc Real.exp (-t) / 2
        = (1 / 2 : ℝ) * Real.exp (-t) := by ring
      _ = (1 / 2 : ℝ) * (Real.exp (-u₀ 0 * t) * Real.exp (-t / 2)) := by rw [hexp]
      _ = (1 / 2 : ℝ) * Real.exp (-u₀ 0 * t) * Real.exp (-t / 2) := by ring
  · simp [ceForwardS, hu₀]

/-- Explicit counterexample refuting the literal statement of `thm:infmax-grad` (`eq:infmax-NMF`)
on the canonical 2-node directed cascade `0 → 1` (`ceTransMatrix`) with `eps = 0`, `B = C = 0`,
seed `u₀ = (1/2, 1/2) ∈ cappedSimplex (Fin 2) 1`, and horizon `T = 2`:
for **every** solution `s` of the paper's forward ODE `s'(t) = (∇_x g_x(m(t)))† s(t)` with
`s(0) = 1` and **every** regularizer `R` differentiable at `u₀`, `∇_u L(u₀) ≠ ∇_u R(u₀) - s(T)`. -/
theorem thm_infmax_grad_counterexample (R : EuclideanSpace ℝ (Fin 2) → ℝ)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : u₀ = WithLp.toLp 2 ![1 / 2, 1 / 2])
    (hR : DifferentiableAt ℝ R u₀) (s : ℝ → EuclideanSpace ℝ (Fin 2))
    (hs0 : s 0 = WithLp.toLp 2 ![1, 1]) (hs_ode : ∀ t ∈ Icc (0 : ℝ) 2,
      HasDerivAt s (((fderiv ℝ (fun z ↦ (nmfFieldHilbert (fun _ _ (_ : ℝ) _ ↦ 0)
        ceTransMatrix 0 0 0 (WithLp.toLp 2 (z, (ceFlow u₀ t).snd))).fst)
        (ceFlow u₀ t).fst)†) (s t)) t) :
    ¬ HasGradientAt (fun u ↦ R u - ∑ i : Fin 2, (ceFlow u 2).fst i) (gradient R u₀ - s 2) u₀ := by
  have hs_ode' : ∀ t ∈ Icc (0 : ℝ) 2, HasDerivAt s (((ceJacGx (ceFlow u₀ t).fst)†) (s t)) t :=
    fun t ht ↦ by simpa [(hasFDerivAt_ceGx (ceFlow u₀ t).fst).fderiv] using hs_ode t ht
  have huniq : EqOn s ceForwardS (Icc (0 : ℝ) 2) := by
    refine ODE_solution_unique_of_mem_Icc_right (K := 1)
      (v := fun t w ↦ ((ceJacGx (ceFlow u₀ t).fst)†) w) (s := fun _ ↦ Set.univ)
      ?_ (fun t ht ↦ (hs_ode' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hs_ode' t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ ↦ trivial)
      (fun t _ ↦ (ceForwardS_ode u₀ hu₀ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (ceForwardS_ode u₀ hu₀ t).hasDerivWithinAt) (fun _ _ ↦ trivial)
      (hs0.trans ceForwardS_zero.symm)
    intro t ht
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; set d := w₁ - w₂
    have hsq : ‖((ceJacGx (ceFlow u₀ t).fst)†) d‖ ^ 2 ≤ (1 : ℝ) ^ 2 * ‖d‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_two, adjoint_ceJacGx_apply, ceFlow_fst, hu₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_sub_cancel, Real.norm_eq_abs, sq_abs]
      have hle1 : |Real.exp (-(1 / 2 : ℝ) * t)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [ht.1]
      have hsq_e : (Real.exp (-(1 / 2 : ℝ) * t)) ^ 2 ≤ 1 := by
        nlinarith [sq_abs (Real.exp (-(1 / 2 : ℝ) * t)), abs_nonneg (Real.exp (-(1 / 2 : ℝ) * t))]
      nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    simpa [NNReal.coe_one] using show ‖((ceJacGx (ceFlow u₀ t).fst)†) d‖ ≤ 1 * ‖d‖ by
      nlinarith [norm_nonneg (((ceJacGx (ceFlow u₀ t).fst)†) d), norm_nonneg d]
  have hs2 : s 2 = ceForwardS 2 := huniq ⟨by norm_num, le_rfl⟩
  have htrue_sum :
      HasGradientAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 2, (ceFlow u 2).fst i)
        (WithLp.toLp 2 ![1 + Real.exp (-1), Real.exp (-1)]) u₀ := by
    have h0 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 u₀ 0
    have h1 := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 u₀ 1
    have hneg : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ -u 0 * 2)
        ((-2 : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) u₀ := by
      refine ((h0.neg).mul_const (2 : ℝ)).congr_fderiv ?_; ext v; simp [smul_eq_mul]
    have hexp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-u 0 * 2))
        ((-2 * Real.exp (-u₀ 0 * 2)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) u₀ := by
      refine ((Real.hasDerivAt_exp (-u₀ 0 * 2)).comp_hasFDerivAt u₀ hneg).congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    have htot := h0.add ((hasFDerivAt_const (1 : ℝ) u₀).sub
      (((hasFDerivAt_const (1 : ℝ) u₀).sub h1).mul hexp))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (htot.congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp [ceFlow_fst, Fin.sum_univ_two])
    ext v
    simp only [hu₀, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
      sub_apply, zero_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num; ring
  intro hfalse
  have htrue_L : HasGradientAt (fun u ↦ R u - ∑ i : Fin 2, (ceFlow u 2).fst i)
      (gradient R u₀ - WithLp.toLp 2 ![1 + Real.exp (-1), Real.exp (-1)]) u₀ :=
    hasGradientAt_iff_hasFDerivAt.mpr
      ((hR.hasGradientAt.hasFDerivAt.sub htrue_sum.hasFDerivAt).congr_fderiv (by simp [map_sub]))
  have hs_eq : s 2 = WithLp.toLp 2 ![1 + Real.exp (-1), Real.exp (-1)] :=
    sub_right_inj.mp (hfalse.unique htrue_L)
  have hcomp0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hs2.symm.trans hs_eq)
  simp only [ceForwardS, PiLp.toLp_apply, Matrix.cons_val_zero] at hcomp0
  linarith [ce_exp_ineq]

/-- Repaired general influence-maximization gradient theorem (`thm:infmax-grad` repair):
when `m(v, t)` solves `m'(t) = g(m(t))` with initial value `m(v, 0) = (v, 0)` and
`p(t) = (p_x(t), p_h(t))` solves the **full-state backward adjoint ODE**
`p'(t) = -((D_m g(m(u, t)))† (p t))` with terminal condition `p(T) = (1, 0)`,
the relaxed influence-maximization objective `L(v) = R(v) - ∑ i, (m v T).fst i` satisfies
`HasGradientAt L (∇ R(u) - (p 0).fst) u`. -/
theorem infmax_grad_repaired {V : Type*} [Fintype V] {T : ℝ} (hT : 0 ≤ T)
    {g : NMFState V → NMFState V} {m : EuclideanSpace ℝ V → ℝ → NMFState V}
    {R : EuclideanSpace ℝ V → ℝ} {u gradR : EuclideanSpace ℝ V}
    {U₀ : Set (EuclideanSpace ℝ V)} (hU₀ : U₀ ∈ 𝓝 u)
    (hm0 : ∀ v ∈ U₀, m v 0 = WithLp.toLp 2 (v, 0))
    (hm_ode : ∀ v ∈ U₀, ∀ t ∈ Icc 0 T, HasDerivAt (m v) (g (m v t)) t)
    (hm_cd : ContDiffOn ℝ 1 (Function.uncurry m) (U₀ ×ˢ [[0, T]]))
    (hg_cd : ContDiff ℝ 1 g) (hR : HasGradientAt R gradR u)
    {p : ℝ → NMFState V} (hpT : p T = nmfTerminalCostate V) (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_ode : ∀ t ∈ Ioo 0 T, HasDerivAt p (-(((fderiv ℝ g (m u t))†) (p t))) t) :
    HasGradientAt (fun v ↦ R v - ∑ i : V, (m v T).fst i) (gradR - (p 0).fst) u := by
  obtain ⟨U', hU'_sub, hU'_open, hu_mem⟩ := _root_.mem_nhds_iff.1 hU₀
  have hm_cd' := hm_cd.mono (Set.prod_mono_left hU'_sub)
  let D₀ : EuclideanSpace ℝ V →L[ℝ] NMFState V :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ V)
      (EuclideanSpace ℝ V)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)).prod 0)
  have hinit : HasFDerivAt (fun v ↦ WithLp.toLp 2 (v, (0 : EuclideanSpace ℝ V))) D₀ u :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ V)
      (EuclideanSpace ℝ V)).symm.toContinuousLinearMap.hasFDerivAt.comp u
        ((hasFDerivAt_id u).prodMk (hasFDerivAt_const (0 : EuclideanSpace ℝ V) u))
  have hflow := flow_fderiv_integral_ode hT hU'_open hu_mem (fun v hv ↦ hm0 v (hU'_sub hv))
    hinit (fun v hv ↦ hm_ode v (hU'_sub hv)) hm_cd' (hg_cd.comp_contDiffOn hm_cd')
  let yOp : ℝ → EuclideanSpace ℝ V →L[ℝ] NMFState V := fun t ↦ fderiv ℝ (fun v ↦ m v t) u
  have hy0_op : yOp 0 = D₀ := by
    rw [show yOp 0 = fderiv ℝ (fun v ↦ m v 0) u from rfl,
      (Filter.eventuallyEq_of_mem hU₀ hm0).fderiv_eq, hinit.fderiv]
  have hy_ode : ∀ ζ : EuclideanSpace ℝ V, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ yOp s ζ) (fderiv ℝ g (m u t) (yOp t ζ)) t := fun ζ t ht ↦ by
    have hderiv := hflow.2.2 ζ t ht
    have hcomp : HasFDerivAt (fun ϑ ↦ g (m ϑ t)) ((fderiv ℝ g (m u t)).comp (yOp t)) u :=
      ((hg_cd.differentiable one_ne_zero) (m u t)).hasFDerivAt.comp u
        (hflow.1 t (Ioo_subset_Icc_self ht)).hasFDerivAt
    rwa [hcomp.fderiv] at hderiv
  have hterm : HasFDerivAt (fun v ↦ ⟪nmfTerminalCostate V, m v T⟫_ℝ)
      ((innerSL ℝ (nmfTerminalCostate V)).comp (yOp T)) u :=
    (innerSL ℝ (nmfTerminalCostate V)).hasFDerivAt.comp u (hflow.1 T ⟨hT, le_rfl⟩).hasFDerivAt
  have htot : HasGradientAt (fun v ↦ ⟪nmfTerminalCostate V, m v T⟫_ℝ) (p 0).fst u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hterm.congr_fderiv ?_
    ext ζ
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply]
    have hy_cont : ContinuousOn (fun t ↦ yOp t ζ) (Icc 0 T) :=
      (ContinuousLinearMap.apply ℝ (NMFState V) ζ).continuous.comp_continuousOn hflow.2.1
    have hconst_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ ⟪p s, yOp s ζ⟫_ℝ) 0 t := fun t ht ↦ by
      convert (hp_ode t ht).inner ℝ (hy_ode ζ t ht) using 1
      simp only [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (hp_cont.inner hy_cont)
      hconst_deriv IntervalIntegrable.zero
    rw [intervalIntegral.integral_zero] at hftc
    have heq := (eq_of_sub_eq_zero hftc.symm).symm
    have hy0_val : yOp 0 ζ = WithLp.toLp 2 (ζ, 0) := by rw [hy0_op]; rfl
    rw [hpT, hy0_val, WithLp.prod_inner_apply] at heq
    simpa using heq.symm
  have hsum_grad := htot.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v ↦ (inner_nmfTerminalCostate_left (m v T)).symm)
  exact hasGradientAt_iff_hasFDerivAt.mpr
    ((hR.hasFDerivAt.sub hsum_grad.hasFDerivAt).congr_fderiv (by simp [map_sub]))

/-- Decoupled constant-Jacobian specialization of `thm:infmax-grad`:
when `g_x` has constant spatial Jacobian `M` and decouples from `h` (so `p_h ≡ 0` and
`p_x'(t) = -((M†) (p_x t))` with `p_x T = 1`), the forward ODE `s'(t) = M† (s t), s(0) = 1`
satisfies `s T = p_x 0` (by time reversal `t ↦ s (T - t)` and ODE uniqueness). -/
theorem infmax_grad_constant_decoupled_eq_forward {V : Type*} [Fintype V]
    {T : ℝ} (hT : 0 ≤ T) (M : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
    {px s : ℝ → EuclideanSpace ℝ V}
    (hpxT : px T = WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))) (hpx_cont : ContinuousOn px (Icc 0 T))
    (hpx_ode : ∀ t ∈ Icc 0 T, HasDerivAt px (-((M†) (px t))) t)
    (hs0 : s 0 = WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))) (hs_cont : ContinuousOn s (Icc 0 T))
    (hs_ode : ∀ t ∈ Icc 0 T, HasDerivAt s ((M†) (s t)) t) : px 0 = s T := by
  let q : ℝ → EuclideanSpace ℝ V := fun t ↦ s (T - t)
  have hq_cont : ContinuousOn q (Icc 0 T) := hs_cont.comp (continuous_const.sub
    continuous_id).continuousOn fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  have hq_ode : ∀ t ∈ Ioc 0 T, HasDerivWithinAt q (-((M†) (q t))) (Iic t) t := fun t ht ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ T - r) (-1) t :=
      ((hasDerivAt_id t).const_sub T).congr_deriv (by ring)
    exact ((hs_ode (T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1.le⟩).scomp
      t hsub).hasDerivWithinAt.congr_deriv (by simp [q])
  have huniq : EqOn px q (Icc 0 T) := by
    refine ODE_solution_unique_of_mem_Icc_left (K := ‖M†‖₊)
      (v := fun _ w ↦ -((M†) w)) (s := fun _ ↦ Set.univ) ?_ hpx_cont
      (fun t ht ↦ (hpx_ode t (Ioc_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ ↦ trivial)
      hq_cont hq_ode (fun _ _ ↦ trivial) (hpxT.trans (by simp [q, hs0]))
    intro t _
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev ((M†) w₂),
      ← map_sub]
    simpa using (M†).le_opNorm (w₁ - w₂)
  exact huniq ⟨le_rfl, hT⟩ |>.trans (by simp [q])

/-- End-to-end `thm:infmax-grad` (`eq:infmax-NMF`) in the decoupled constant-`x`-Jacobian regime:
when `g (x, h) = (M x + c, g₂ h)` with `g₂` of class `C¹`, the forward sensitivity ODE
`s'(t) = M† (s t)` with `s(0) = 1` gives the exact gradient `∇ L(u) = ∇ R(u) - s(T)`. -/
theorem infmax_grad_constant_decoupled {V : Type*} [Fintype V] {T : ℝ} (hT : 0 ≤ T)
    (M : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (c : EuclideanSpace ℝ V)
    {g₂ : EuclideanSpace ℝ V → EuclideanSpace ℝ V} (hg₂ : ContDiff ℝ 1 g₂)
    {m : EuclideanSpace ℝ V → ℝ → NMFState V}
    {R : EuclideanSpace ℝ V → ℝ} {u gradR : EuclideanSpace ℝ V}
    {U₀ : Set (EuclideanSpace ℝ V)} (hU₀ : U₀ ∈ 𝓝 u)
    (hm0 : ∀ v ∈ U₀, m v 0 = WithLp.toLp 2 (v, 0))
    (hm_ode : ∀ v ∈ U₀, ∀ t ∈ Icc 0 T,
      HasDerivAt (m v) (WithLp.toLp 2 (M (m v t).fst + c, g₂ (m v t).snd)) t)
    (hm_cd : ContDiffOn ℝ 1 (Function.uncurry m) (U₀ ×ˢ [[0, T]]))
    (hR : HasGradientAt R gradR u)
    {s : ℝ → EuclideanSpace ℝ V}
    (hs0 : s 0 = WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))) (hs_cont : ContinuousOn s (Icc 0 T))
    (hs_ode : ∀ t ∈ Icc 0 T, HasDerivAt s ((M†) (s t)) t) :
    HasGradientAt (fun v ↦ R v - ∑ i : V, (m v T).fst i) (gradR - s T) u := by
  let g : NMFState V → NMFState V := fun z ↦ WithLp.toLp 2 (M z.fst + c, g₂ z.snd)
  let fstL : NMFState V →L[ℝ] EuclideanSpace ℝ V :=
    WithLp.fstL 2 ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V)
  let sndL : NMFState V →L[ℝ] EuclideanSpace ℝ V :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V)
  let eL := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ V)
    (EuclideanSpace ℝ V)).symm.toContinuousLinearMap
  have hg_cd : ContDiff ℝ 1 g :=
    eL.contDiff.comp (((M.comp fstL).contDiff.add contDiff_const).prodMk (hg₂.comp sndL.contDiff))
  let px : ℝ → EuclideanSpace ℝ V := fun t ↦ s (T - t)
  have hpxT : px T = WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)) := by simp [px, hs0]
  have hpx_cont : ContinuousOn px (Icc 0 T) := hs_cont.comp (continuous_const.sub
    continuous_id).continuousOn fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  have hpx_ode : ∀ t ∈ Icc 0 T, HasDerivAt px (-((M†) (px t))) t := fun t ht ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ T - r) (-1) t :=
      ((hasDerivAt_id t).const_sub T).congr_deriv (by ring)
    exact ((hs_ode (T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩).scomp t hsub).congr_deriv
      (by simp [px])
  let p : ℝ → NMFState V := fun t ↦ WithLp.toLp 2 (px t, (0 : EuclideanSpace ℝ V))
  have hpT : p T = nmfTerminalCostate V := by
    dsimp [p]
    rw [nmfTerminalCostate_def, hpxT]
  have hp_cont : ContinuousOn p (Icc 0 T) :=
    eL.continuous.comp_continuousOn (hpx_cont.prodMk continuousOn_const)
  have hp_ode : ∀ t ∈ Ioo 0 T, HasDerivAt p (-(((fderiv ℝ g (m u t))†) (p t))) t := by
    intro t ht
    have hDg : HasFDerivAt g
        (eL.comp ((M.comp fstL).prod ((fderiv ℝ g₂ (m u t).snd).comp sndL))) (m u t) := by
      refine eL.hasFDerivAt.comp (m u t) ((((M.comp fstL).hasFDerivAt.add
        (hasFDerivAt_const c (m u t))).congr_fderiv (add_zero _)).prodMk ?_)
      exact ((hg₂.differentiable one_ne_zero) (m u t).snd).hasFDerivAt.comp (m u t)
        sndL.hasFDerivAt
    have hadj : ((fderiv ℝ g (m u t))†) (p t) =
        WithLp.toLp 2 ((M†) (px t), (0 : EuclideanSpace ℝ V)) := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, hDg.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, eL, fstL, sndL,
        WithLp.prod_inner_apply, inner_zero_left, add_zero, p,
        ContinuousLinearMap.adjoint_inner_left]
      rfl
    have hd : HasDerivAt p (WithLp.toLp 2 (-((M†) (px t)), (0 : EuclideanSpace ℝ V))) t :=
      eL.hasFDerivAt.comp_hasDerivAt t
        ((hpx_ode t (Ioo_subset_Icc_self ht)).prodMk (hasDerivAt_const t _))
    refine hd.congr_deriv ?_
    rw [hadj]
    apply WithLp.ofLp_injective; ext1 <;> simp
  have hrep := infmax_grad_repaired hT hU₀ hm0 hm_ode hm_cd hg_cd hR hpT hp_cont hp_ode
  simpa [p, px] using hrep

end InfluenceMaximization

section CappedSimplex

variable {V : Type*} [Fintype V]

/-- Continuous capped-simplex relaxation set `U = {u ∈ [0, 1]^V | ∑_{i ∈ V} u_i = n₀}`
in `EuclideanSpace ℝ V` (`eq:im_relax`), reusing `BoxProjection.uniformBoxSimplexSet`. -/
abbrev cappedSimplex (n₀ : ℝ) : Set (EuclideanSpace ℝ V) :=
  BoxProjection.uniformBoxSimplexSet 0 1 n₀

lemma cappedSimplex_def (n₀ : ℝ) :
    cappedSimplex (V := V) n₀ =
      {u | (∀ i : V, 0 ≤ u i ∧ u i ≤ 1) ∧ ∑ i : V, u i = n₀} := rfl

lemma mem_cappedSimplex_iff {n₀ : ℝ} {u : EuclideanSpace ℝ V} :
    u ∈ cappedSimplex (V := V) n₀ ↔
      (∀ i : V, 0 ≤ u i ∧ u i ≤ 1) ∧ ∑ i : V, u i = n₀ := Iff.rfl

/-- Regularizer `R(u) = ∑ i, u i * (1 - u i)` from `eq:im_relax`. -/
def infmaxRegularizer (u : EuclideanSpace ℝ V) : ℝ := ∑ i : V, u i * (1 - u i)

lemma infmaxRegularizer_def :
    infmaxRegularizer (V := V) = fun u ↦ ∑ i : V, u i * (1 - u i) := by
  ext u; unfold infmaxRegularizer; rfl

@[simp]
lemma infmaxRegularizer_apply (u : EuclideanSpace ℝ V) :
    infmaxRegularizer u = ∑ i : V, u i * (1 - u i) := by unfold infmaxRegularizer; rfl

/-- Nonnegativity of `infmaxRegularizer u` on `[0, 1]^V`. -/
lemma infmaxRegularizer_nonneg {u : EuclideanSpace ℝ V} (hu : ∀ i : V, 0 ≤ u i ∧ u i ≤ 1) :
    0 ≤ infmaxRegularizer u := by
  rw [infmaxRegularizer_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i).1 (sub_nonneg.mpr (hu i).2)

/-- `infmaxRegularizer u = 0` on `[0, 1]^V` iff `u` is binary (`u_i ∈ {0, 1}`). -/
theorem infmaxRegularizer_eq_zero_iff {u : EuclideanSpace ℝ V}
    (hu : ∀ i : V, 0 ≤ u i ∧ u i ≤ 1) :
    infmaxRegularizer u = 0 ↔ ∀ i : V, u i = 0 ∨ u i = 1 := by
  rw [infmaxRegularizer_apply,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hu i).1 (sub_nonneg.mpr (hu i).2)]
  refine forall_congr' fun i ↦ ?_
  have hs : u i = 0 ∨ 1 = u i ↔ u i = 0 ∨ u i = 1 :=
    or_congr_right eq_comm
  simpa [mul_eq_zero, sub_eq_zero] using hs

/-- For every discrete seed set `S`, `infmaxRegularizer` vanishes on `χ_S`. -/
lemma infmaxRegularizer_sourceIndicator (S : Finset V) :
    infmaxRegularizer (WithLp.toLp 2 (sourceIndicator S)) = 0 := by
  rw [infmaxRegularizer_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp [sourceIndicator_mem hi]
  · simp [sourceIndicator_notMem hi]

/-- Every seed set `S` of cardinality `n₀` embeds as a binary vector `χ_S ∈ cappedSimplex V n₀`. -/
lemma sourceIndicator_mem_cappedSimplex {S : Finset V} {n₀ : ℕ} (hcard : S.card = n₀) :
    WithLp.toLp 2 (sourceIndicator S) ∈ cappedSimplex (V := V) (n₀ : ℝ) := by
  classical
  rw [mem_cappedSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ S
    · rw [PiLp.toLp_apply, sourceIndicator_mem hi]; exact ⟨zero_le_one, le_rfl⟩
    · rw [PiLp.toLp_apply, sourceIndicator_notMem hi]; exact ⟨le_rfl, zero_le_one⟩
  · change (∑ i : V, sourceIndicator S i) = (n₀ : ℝ)
    simp_rw [sourceIndicator_apply]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]

/-- Relaxed continuous influence-maximization objective `L(u) = R(u) - ∑ i, x_i(T; u)`
from `eq:im_relax`. -/
def relaxedInfmaxLoss (R : EuclideanSpace ℝ V → ℝ)
    (xFlow : EuclideanSpace ℝ V → ℝ → V → ℝ) (T : ℝ) (u : EuclideanSpace ℝ V) : ℝ :=
  R u - ∑ i : V, xFlow u T i

lemma relaxedInfmaxLoss_def (R : EuclideanSpace ℝ V → ℝ)
    (xFlow : EuclideanSpace ℝ V → ℝ → V → ℝ) (T : ℝ) :
    relaxedInfmaxLoss R xFlow T = fun u ↦ R u - ∑ i : V, xFlow u T i := by
  unfold relaxedInfmaxLoss; rfl

@[simp]
lemma relaxedInfmaxLoss_apply (R : EuclideanSpace ℝ V → ℝ)
    (xFlow : EuclideanSpace ℝ V → ℝ → V → ℝ) (T : ℝ) (u : EuclideanSpace ℝ V) :
    relaxedInfmaxLoss R xFlow T u = R u - ∑ i : V, xFlow u T i := by
  unfold relaxedInfmaxLoss; rfl

/-- On any binary seed indicator `χ_S`, the regularized objective with `R = infmaxRegularizer`
equals the exact negative discrete influence `-σ(T; χ_S)` (`eq:im`, `eq:im_control`). -/
lemma relaxedInfmaxLoss_sourceIndicator (xFlow : EuclideanSpace ℝ V → ℝ → V → ℝ)
    (T : ℝ) (S : Finset V) :
    relaxedInfmaxLoss infmaxRegularizer xFlow T (WithLp.toLp 2 (sourceIndicator S)) =
      -∑ i : V, xFlow (WithLp.toLp 2 (sourceIndicator S)) T i := by
  rw [relaxedInfmaxLoss_apply, infmaxRegularizer_sourceIndicator, zero_sub]

/-- Continuous-relaxation bound (`eq:im` vs `eq:im_relax`): if `uStar ∈ cappedSimplex V n₀`
minimizes `relaxedInfmaxLoss infmaxRegularizer xFlow T` over `cappedSimplex V n₀`, then every
discrete seed set `S` of size `n₀` has influence at most `-L(uStar)`. -/
theorem discrete_infmax_le_neg_relaxed (xFlow : EuclideanSpace ℝ V → ℝ → V → ℝ)
    (T : ℝ) {n₀ : ℕ} {uStar : EuclideanSpace ℝ V}
    (huStar : ∀ u ∈ cappedSimplex (V := V) (n₀ : ℝ),
      relaxedInfmaxLoss infmaxRegularizer xFlow T uStar ≤
        relaxedInfmaxLoss infmaxRegularizer xFlow T u)
    {S : Finset V} (hS : S.card = n₀) :
    ∑ i : V, xFlow (WithLp.toLp 2 (sourceIndicator S)) T i ≤
      -relaxedInfmaxLoss infmaxRegularizer xFlow T uStar := by
  have hmem := sourceIndicator_mem_cappedSimplex (V := V) hS
  have hmin := huStar _ hmem
  rw [relaxedInfmaxLoss_sourceIndicator] at hmin
  linarith

/-- Gradient of `infmaxRegularizer`: `∇ R(u) = (1 - 2 u_i)_i`. -/
theorem hasGradientAt_infmaxRegularizer (u : EuclideanSpace ℝ V) :
    HasGradientAt (infmaxRegularizer (V := V)) (WithLp.toLp 2 fun i ↦ 1 - 2 * u i) u := by
  have hterm : ∀ i : V, HasFDerivAt (fun v : EuclideanSpace ℝ V ↦ v i * (1 - v i))
      (((1 - 2 * u i) : ℝ) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : V ↦ ℝ) i) u := fun i ↦ by
    have hi := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 u i
    refine (hi.mul ((hasFDerivAt_const (1 : ℝ) u).sub hi)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).congr_fderiv ?_)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by simp [infmaxRegularizer_apply])
  ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]

/-- Non-vacuity witness for `thm_infmax_grad_counterexample` inside `cappedSimplex (Fin 2) 1`
with `R = infmaxRegularizer` and `s = ceForwardS`. -/
theorem thm_infmax_grad_counterexample_nonvacuity :
    ∃ u₀ ∈ cappedSimplex (V := Fin 2) 1, ∃ s : ℝ → EuclideanSpace ℝ (Fin 2),
      s 0 = WithLp.toLp 2 ![1, 1] ∧
      (∀ t ∈ Icc (0 : ℝ) 2, HasDerivAt s (((fderiv ℝ (fun z ↦ (nmfFieldHilbert
        (fun _ _ (_ : ℝ) _ ↦ 0) ceTransMatrix 0 0 0
        (WithLp.toLp 2 (z, (ceFlow u₀ t).snd))).fst) (ceFlow u₀ t).fst)†) (s t)) t) ∧
      ¬ HasGradientAt (fun u ↦ infmaxRegularizer u - ∑ i : Fin 2, (ceFlow u 2).fst i)
        (gradient infmaxRegularizer u₀ - s 2) u₀ := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hu₀_mem : u₀ ∈ cappedSimplex (V := Fin 2) 1 := mem_cappedSimplex_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [u₀], by simp [u₀, Fin.sum_univ_two]; norm_num⟩
  have hs_ode : ∀ t ∈ Icc (0 : ℝ) 2, HasDerivAt ceForwardS (((fderiv ℝ (fun z ↦ (nmfFieldHilbert
      (fun _ _ (_ : ℝ) _ ↦ 0) ceTransMatrix 0 0 0
      (WithLp.toLp 2 (z, (ceFlow u₀ t).snd))).fst) (ceFlow u₀ t).fst)†) (ceForwardS t)) t :=
    fun t _ ↦ by simpa [(hasFDerivAt_ceGx (ceFlow u₀ t).fst).fderiv] using ceForwardS_ode u₀ rfl t
  exact ⟨u₀, hu₀_mem, ceForwardS, ceForwardS_zero, hs_ode,
    thm_infmax_grad_counterexample infmaxRegularizer rfl
      (hasGradientAt_infmaxRegularizer u₀).differentiableAt ceForwardS ceForwardS_zero hs_ode⟩

/-- Non-vacuity witness for `infmax_grad_repaired` on the 2-node directed cascade `0 → 1`
with `u₀ = (1/2, 1/2)`, `T = 2`, `R = infmaxRegularizer`, and the exact backward adjoint
`p(t) = ((1 + (2 - t) * exp(-1) / 2, exp((t - 2) / 2)), 0)`, yielding
`HasGradientAt L (∇ R(u₀) - (1 + exp(-1), exp(-1))) u₀`. -/
theorem infmax_grad_repaired_nonvacuity :
    let g : NMFState (Fin 2) → NMFState (Fin 2) :=
      fun m ↦ nmfFieldHilbert (fun _ _ (_ : ℝ) _ ↦ 0) ceTransMatrix 0 0 0 m
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let p : ℝ → NMFState (Fin 2) := fun t ↦ WithLp.toLp 2
      (WithLp.toLp 2 ![1 + (2 - t) * Real.exp (-1) / 2, Real.exp ((t - 2) / 2)],
        (0 : EuclideanSpace ℝ (Fin 2)))
    (∀ v t, HasDerivAt (ceFlow v) (g (ceFlow v t)) t) ∧
      HasGradientAt (fun v ↦ infmaxRegularizer v - ∑ i : Fin 2, (ceFlow v 2).fst i)
        (WithLp.toLp 2 (fun i : Fin 2 ↦ 1 - 2 * u₀ i) - (p 0).fst) u₀ ∧
      (p 0).fst = WithLp.toLp 2 ![1 + Real.exp (-1), Real.exp (-1)] := by
  intro g u₀ p
  have hg_formula : ∀ z : NMFState (Fin 2), g z = nmf2 0 (z.fst 0 * (1 - z.fst 1)) := by
    intro z
    refine nmf2_ext ?_ ?_ (by simp [g, nmf2])
    · simp [g, meanFieldDrift_ceTransMatrix_0, nmf2]
    · simp [g, meanFieldDrift_ceTransMatrix_1, nmf2]
  have hm0 : ∀ v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ceFlow v 0 = WithLp.toLp 2 (v, 0) := fun v _ ↦ ceFlow_zero v
  have hm_ode : ∀ v ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), ∀ t ∈ Icc (0 : ℝ) 2,
      HasDerivAt (ceFlow v) (g (ceFlow v t)) t := fun v _ t _ ↦ ceFlow_hasDerivAt v t
  have hm_cd : ContDiffOn ℝ 1 (Function.uncurry ceFlow)
      ((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ [[(0 : ℝ), 2]]) := by
    have hv0 : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.1 0) :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
        (.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).contDiff
    have hv1 : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.1 1) :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
        (.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).contDiff
    have hcd : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        nmf2 (q.1 0) (1 - (1 - q.1 1) * Real.exp (-q.1 0 * q.2))) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
        (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
          (contDiff_pi.mpr fun i ↦ by
            fin_cases i
            · exact hv0
            · exact contDiff_const.sub
                ((contDiff_const.sub hv1).mul (hv0.neg.mul contDiff_snd).exp))).prodMk
          contDiff_const)
    have hfun : Function.uncurry ceFlow = fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        nmf2 (q.1 0) (1 - (1 - q.1 1) * Real.exp (-q.1 0 * q.2)) := by
      ext q; rfl
    rw [hfun]; exact hcd.contDiffOn
  have hg_cd : ContDiff ℝ 1 g := by
    have h0 : ContDiff ℝ 1 (fun z : NMFState (Fin 2) ↦ z.fst 0) :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
        (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))).contDiff
    have h1 : ContDiff ℝ 1 (fun z : NMFState (Fin 2) ↦ z.fst 1) :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
        (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))).contDiff
    have hcd : ContDiff ℝ 1 (fun z : NMFState (Fin 2) ↦ nmf2 0 (z.fst 0 * (1 - z.fst 1))) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
        (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
          (contDiff_pi.mpr fun i ↦ by
            fin_cases i
            · exact contDiff_const
            · exact h0.mul (contDiff_const.sub h1))).prodMk contDiff_const)
    rw [show g = fun z ↦ nmf2 0 (z.fst 0 * (1 - z.fst 1)) from funext hg_formula]
    exact hcd
  have hpT : p 2 = nmfTerminalCostate (Fin 2) := by
    apply nmf2_ext <;> simp [p, nmfTerminalCostate_fst, nmfTerminalCostate_snd]
  have hp_cont : ContinuousOn p (Icc 0 2) := by
    have h0 : Continuous fun t : ℝ ↦ 1 + (2 - t) * Real.exp (-1) / 2 := by fun_prop
    have h1 : Continuous fun t : ℝ ↦ Real.exp ((t - 2) / 2) := by fun_prop
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i <;> assumption)).prodMk
        continuous_const)).continuousOn
  have hfderiv_g : ∀ (t : ℝ) (v : NMFState (Fin 2)),
      fderiv ℝ g (ceFlow u₀ t) v =
        nmf2 0 ((1 / 2 : ℝ) * Real.exp (-t / 2) * v.fst 0 - (1 / 2 : ℝ) * v.fst 1) := by
    intro t v
    have hc1 : HasFDerivAt (fun z : NMFState (Fin 2) ↦ z.fst 0 * (1 - z.fst 1))
        (((1 - (ceFlow u₀ t).fst 1) : ℝ) • nmfXCoord (Fin 2) 0 -
          ((ceFlow u₀ t).fst 0 : ℝ) • nmfXCoord (Fin 2) 1) (ceFlow u₀ t) := by
      have hmul := (nmfXCoord (Fin 2) 0).hasFDerivAt.mul
        ((hasFDerivAt_const (1 : ℝ) (ceFlow u₀ t)).sub (nmfXCoord (Fin 2) 1).hasFDerivAt)
      have hmul' : HasFDerivAt (fun z : NMFState (Fin 2) ↦ z.fst 0 * (1 - z.fst 1)) _
          (ceFlow u₀ t) :=
        hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by simp [nmfXCoord_apply])
      refine hmul'.congr_fderiv ?_
      ext w; simp [nmfXCoord_apply, smul_eq_mul]; ring
    have hpi : HasFDerivAt (fun z : NMFState (Fin 2) ↦ ![0, z.fst 0 * (1 - z.fst 1)])
        (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then 0 else
          (((1 - (ceFlow u₀ t).fst 1) : ℝ) • nmfXCoord (Fin 2) 0 -
            ((ceFlow u₀ t).fst 0 : ℝ) • nmfXCoord (Fin 2) 1)) (ceFlow u₀ t) :=
      hasFDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · exact hasFDerivAt_const (0 : ℝ) (ceFlow u₀ t)
        · exact hc1
    have hL := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2
      ![(0 : ℝ), (ceFlow u₀ t).fst 0 * (1 - (ceFlow u₀ t).fst 1)]).comp (ceFlow u₀ t) hpi
    have hnmf := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.hasFDerivAt.comp (ceFlow u₀ t)
      (hL.prodMk (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) (ceFlow u₀ t)))
    have hD := hnmf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ hg_formula z)
    rw [hD.fderiv]
    refine nmf2_ext ?_ ?_ rfl
    · simp [nmf2]
    · have hu0 : u₀ 0 = 1 / 2 := by simp [u₀]
      have hu1 : u₀ 1 = 1 / 2 := by simp [u₀]
      simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, ceFlow_fst, hu0, one_div, hu1,
        neg_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_sub_cancel,
        Matrix.cons_val_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_pi', ContinuousLinearEquiv.coe_coe,
        PiLp.continuousLinearEquiv_symm_apply, zero_apply,
        WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.toLp_fst, one_ne_zero, ↓reduceIte,
        sub_apply, smul_apply, nmfXCoord_apply, smul_eq_mul, nmf2, sub_left_inj]
      rw [show (1 - (2⁻¹ : ℝ)) = 2⁻¹ by norm_num, show -(2⁻¹ * t) = -t / 2 by ring]
  have hp_ode : ∀ t ∈ Ioo (0 : ℝ) 2,
      HasDerivAt p (-(((fderiv ℝ g (ceFlow u₀ t))†) (p t))) t := by
    intro t _
    have h0 : HasDerivAt (fun s : ℝ ↦ 1 + (2 - s) * Real.exp (-1) / 2)
        (-(1 / 2 : ℝ) * Real.exp (-1)) t := by
      have hd := (hasDerivAt_const t (1 : ℝ)).add
        ((((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).mul_const
          (Real.exp (-1))).div_const 2)
      exact hd.congr_deriv (by ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp ((s - 2) / 2))
        ((1 / 2 : ℝ) * Real.exp ((t - 2) / 2)) t :=
      ((((hasDerivAt_id t).sub_const 2).div_const 2).exp).congr_deriv (by dsimp; ring)
    refine (nmf2_hasDerivAt h0 h1).congr_deriv ?_
    have hadj : ((fderiv ℝ g (ceFlow u₀ t))†) (p t) =
        nmf2 ((1 / 2 : ℝ) * Real.exp (-1)) (-(1 / 2 : ℝ) * Real.exp ((t - 2) / 2)) := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, hfderiv_g]
      have hexp : Real.exp ((t - 2) / 2) * Real.exp (-t / 2) = Real.exp (-1) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [WithLp.fst]
      simp only [WithLp.prod_inner_apply, inner_zero_left, add_zero, PiLp.inner_apply,
        Fin.sum_univ_two, p, nmf2, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      linear_combination ((v.ofLp.1.ofLp 0) * (1 / 2 : ℝ)) * hexp
    rw [hadj]
    exact nmf2_ext (by simp [nmf2]) (by simp [nmf2]) (by simp [nmf2])
  refine ⟨ceFlow_hasDerivAt, infmax_grad_repaired (by norm_num) Filter.univ_mem hm0 hm_ode hm_cd
    hg_cd (hasGradientAt_infmaxRegularizer u₀) hpT hp_cont hp_ode, ?_⟩
  apply WithLp.ofLp_injective; ext i; fin_cases i <;> simp [p]

theorem cappedSimplex_convex (n₀ : ℝ) : Convex ℝ (cappedSimplex (V := V) n₀) :=
  BoxProjection.convex_boxSimplexSet _ _ n₀

theorem cappedSimplex_isClosed (n₀ : ℝ) : IsClosed (cappedSimplex (V := V) n₀) :=
  BoxProjection.isClosed_boxSimplexSet _ _ n₀

theorem cappedSimplex_isComplete (n₀ : ℝ) : IsComplete (cappedSimplex (V := V) n₀) :=
  BoxProjection.isComplete_boxSimplexSet _ _ n₀

theorem cappedSimplex_isBounded (n₀ : ℝ) : Bornology.IsBounded (cappedSimplex (V := V) n₀) :=
  BoxProjection.isBounded_boxSimplexSet _ _ n₀

theorem cappedSimplex_isCompact (n₀ : ℝ) : IsCompact (cappedSimplex (V := V) n₀) :=
  BoxProjection.isCompact_boxSimplexSet _ _ n₀

theorem cappedSimplex_nonempty_of_nat {n₀ : ℕ} (hn : n₀ ≤ Fintype.card V) :
    (cappedSimplex (V := V) (n₀ : ℝ)).Nonempty := by
  obtain ⟨S, -, hcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ) (by simpa using hn)
  exact ⟨WithLp.toLp 2 (sourceIndicator S), sourceIndicator_mem_cappedSimplex hcard⟩

theorem cappedSimplex_nonempty_iff {n₀ : ℝ} :
    (cappedSimplex (V := V) n₀).Nonempty ↔ 0 ≤ n₀ ∧ n₀ ≤ Fintype.card V := by
  change (BoxProjection.boxSimplexSet (fun _ : V ↦ (0 : ℝ)) (fun _ ↦ 1) n₀).Nonempty ↔ _
  rw [BoxProjection.boxSimplexSet_nonempty_iff]
  simp [zero_le_one]

/-- Canonical orthogonal projection `Π_U` onto the capped simplex `U = cappedSimplex V n₀`
solving the quadratic program in `eq:im_qp` and `alg:nmf_infmax`, defined via
`Optimization.metricProj`. -/
noncomputable def cappedSimplexProj (n₀ : ℝ) (z : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  Optimization.metricProj (cappedSimplex (V := V) n₀) z

lemma cappedSimplexProj_def (n₀ : ℝ) :
    cappedSimplexProj (V := V) n₀ = Optimization.metricProj (cappedSimplex (V := V) n₀) := by
  ext z; unfold cappedSimplexProj; rfl

@[simp]
lemma cappedSimplexProj_apply (n₀ : ℝ) (z : EuclideanSpace ℝ V) :
    cappedSimplexProj (V := V) n₀ z = Optimization.metricProj (cappedSimplex (V := V) n₀) z := by
  unfold cappedSimplexProj; rfl

/-- On nonempty capped simplices `0 ≤ n₀ ≤ Fintype.card V`, `cappedSimplexProj` coincides with
`BoxProjection.boxSimplexProj (fun _ ↦ 0) (fun _ ↦ 1) n₀`. -/
theorem cappedSimplexProj_eq_boxSimplexProj {n₀ : ℝ}
    (hn0 : 0 ≤ n₀) (hn1 : n₀ ≤ Fintype.card V) (z : EuclideanSpace ℝ V) :
    cappedSimplexProj (V := V) n₀ z =
      BoxProjection.boxSimplexProj (fun _ : V ↦ (0 : ℝ)) (fun _ ↦ 1) n₀ z := by
  have hne : (cappedSimplex (V := V) n₀).Nonempty :=
    (cappedSimplex_nonempty_iff (V := V)).mpr ⟨hn0, hn1⟩
  rw [cappedSimplexProj_apply,
    Optimization.metricProj_eq_hilbertProjection hne
      (cappedSimplex_isClosed n₀) (cappedSimplex_convex n₀)]
  exact (BoxProjection.boxSimplexProj_eq_hilbertProjection hne z).symm

lemma cappedSimplexProj_mem {n₀ : ℝ} (hn0 : 0 ≤ n₀) (hn1 : n₀ ≤ Fintype.card V)
    (z : EuclideanSpace ℝ V) :
    cappedSimplexProj (V := V) n₀ z ∈ cappedSimplex (V := V) n₀ :=
  Optimization.metricProj_mem ((cappedSimplex_nonempty_iff (V := V)).mpr ⟨hn0, hn1⟩)
    (cappedSimplex_isClosed n₀) (cappedSimplex_convex n₀) z

theorem cappedSimplexProj_variational_iff {n₀ : ℝ}
    (hn0 : 0 ≤ n₀) (hn1 : n₀ ≤ Fintype.card V) {z u : EuclideanSpace ℝ V}
    (hu : u ∈ cappedSimplex (V := V) n₀) :
    u = cappedSimplexProj (V := V) n₀ z ↔
      ∀ w ∈ cappedSimplex (V := V) n₀, ⟪z - u, w - u⟫_ℝ ≤ 0 := by
  rw [cappedSimplexProj_apply, Optimization.eq_metricProj_iff
    ((cappedSimplex_nonempty_iff (V := V)).mpr ⟨hn0, hn1⟩)
    (cappedSimplex_isClosed n₀) (cappedSimplex_convex n₀)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩

lemma cappedSimplexProj_minimizes_sq {n₀ : ℝ} (hn0 : 0 ≤ n₀) (hn1 : n₀ ≤ Fintype.card V)
    (z : EuclideanSpace ℝ V) {w : EuclideanSpace ℝ V} (hw : w ∈ cappedSimplex (V := V) n₀) :
    ‖cappedSimplexProj (V := V) n₀ z - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
  have hne : (cappedSimplex (V := V) n₀).Nonempty :=
    (cappedSimplex_nonempty_iff (V := V)).mpr ⟨hn0, hn1⟩
  rw [cappedSimplexProj_eq_boxSimplexProj hn0 hn1 z]
  exact pow_le_pow_left₀ (norm_nonneg _) (BoxProjection.norm_boxSimplexProj_sub_le_norm hne z hw) 2

/-- Unique existence of the orthogonal projection onto `cappedSimplex n₀` (`eq:im_qp`). -/
theorem exists_unique_cappedSimplex_proj {n₀ : ℝ}
    (hn0 : 0 ≤ n₀) (hn1 : n₀ ≤ Fintype.card V) (z : EuclideanSpace ℝ V) :
    ∃! u ∈ cappedSimplex (V := V) n₀,
      ∀ w ∈ cappedSimplex (V := V) n₀, ‖u - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
  have hne : (cappedSimplex (V := V) n₀).Nonempty :=
    (cappedSimplex_nonempty_iff (V := V)).mpr ⟨hn0, hn1⟩
  have heq := cappedSimplexProj_eq_boxSimplexProj (V := V) hn0 hn1 z
  refine ⟨cappedSimplexProj (V := V) n₀ z,
    ⟨cappedSimplexProj_mem hn0 hn1 z, fun w hw ↦ cappedSimplexProj_minimizes_sq hn0 hn1 z hw⟩,
    fun u' ⟨hu', hmin'⟩ ↦ ?_⟩
  have hle : ‖u' - z‖ ≤
      ‖BoxProjection.boxSimplexProj (fun _ : V ↦ (0 : ℝ)) (fun _ ↦ 1) n₀ z - z‖ := by
    rw [← heq]
    exact le_of_sq_le_sq (hmin' _ (cappedSimplexProj_mem hn0 hn1 z)) (norm_nonneg _)
  exact (BoxProjection.eq_boxSimplexProj_of_norm_sub_le hne hu' hle).trans heq.symm

theorem cappedSimplexProj_eq_iff_minimizes_sq {n₀ : ℝ}
    (hn0 : 0 ≤ n₀) (hn1 : n₀ ≤ Fintype.card V) {z u : EuclideanSpace ℝ V}
    (hu : u ∈ cappedSimplex (V := V) n₀) :
    u = cappedSimplexProj (V := V) n₀ z ↔
      ∀ w ∈ cappedSimplex (V := V) n₀, ‖u - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
  refine ⟨fun h ↦ h ▸ fun _ hw ↦ cappedSimplexProj_minimizes_sq hn0 hn1 z hw, fun hmin ↦ ?_⟩
  obtain ⟨p, -, hp_uniq⟩ := exists_unique_cappedSimplex_proj hn0 hn1 z
  exact (hp_uniq u ⟨hu, hmin⟩).trans
    (hp_uniq _ ⟨cappedSimplexProj_mem hn0 hn1 z,
      fun _ hw ↦ cappedSimplexProj_minimizes_sq hn0 hn1 z hw⟩).symm

theorem cappedSimplexProj_nonexpansive (n₀ : ℝ) (z₁ z₂ : EuclideanSpace ℝ V) :
    ‖cappedSimplexProj (V := V) n₀ z₁ - cappedSimplexProj (V := V) n₀ z₂‖ ≤ ‖z₁ - z₂‖ := by
  simpa [cappedSimplexProj_apply, dist_eq_norm] using
    (Optimization.lipschitzWith_one_metricProj (cappedSimplex (V := V) n₀)).dist_le_mul z₁ z₂

/-- Single projected gradient descent update `Π_U(u - γ • gradL)` (`eq:im_qp`, `alg:nmf_infmax`). -/
noncomputable def infmaxPGDStep (n₀ : ℝ) (γ : ℝ)
    (u gradL : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  cappedSimplexProj (V := V) n₀ (u - γ • gradL)

lemma infmaxPGDStep_def (n₀ : ℝ) :
    infmaxPGDStep (V := V) n₀ =
      fun γ u gradL ↦ cappedSimplexProj (V := V) n₀ (u - γ • gradL) := by
  ext γ u gradL; unfold infmaxPGDStep; rfl

@[simp]
lemma infmaxPGDStep_apply (n₀ : ℝ) (γ : ℝ) (u gradL : EuclideanSpace ℝ V) :
    infmaxPGDStep (V := V) n₀ γ u gradL =
      cappedSimplexProj (V := V) n₀ (u - γ • gradL) := by unfold infmaxPGDStep; rfl

lemma infmaxPGDStep_mem {n₀ : ℝ} (hn0 : 0 ≤ n₀) (hn1 : n₀ ≤ Fintype.card V)
    (γ : ℝ) (u gradL : EuclideanSpace ℝ V) :
    infmaxPGDStep (V := V) n₀ γ u gradL ∈ cappedSimplex (V := V) n₀ :=
  cappedSimplexProj_mem hn0 hn1 _

/-- First-order KKT characterization of fixed points of projected gradient descent
(`alg:nmf_infmax`): for `0 < γ` and `u ∈ cappedSimplex V n₀`, `u` is a fixed point iff
`∀ w ∈ U, 0 ≤ ⟪gradL, w - u⟫_ℝ`. -/
theorem infmaxPGDStep_fixedPoint_iff {n₀ : ℝ} (hn0 : 0 ≤ n₀) (hn1 : n₀ ≤ Fintype.card V)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ V} (hu : u ∈ cappedSimplex (V := V) n₀)
    (gradL : EuclideanSpace ℝ V) : infmaxPGDStep (V := V) n₀ γ u gradL = u ↔
      ∀ w ∈ cappedSimplex (V := V) n₀, 0 ≤ ⟪gradL, w - u⟫_ℝ := by
  rw [infmaxPGDStep_apply, eq_comm, cappedSimplexProj_variational_iff hn0 hn1 hu]
  refine forall₂_congr fun w _ ↦ ?_
  have hid : (u - γ • gradL) - u = -(γ • gradL) := by abel
  rw [hid, inner_neg_left, inner_smul_left, neg_nonpos]; exact mul_nonneg_iff_of_pos_left hγ

end CappedSimplex

end

end Papers.arxiv_2106_02608
