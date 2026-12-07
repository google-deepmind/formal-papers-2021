module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, "Observer Path Planning for
   Maximum Information", arXiv:2103.02059v2, https://arxiv.org/abs/2103.02059, DOI:
   https://doi.org/10.1080/02331934.2021.2011868. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Compactness.Compact

/-!
# Local Pontryagin Maximum Principle and Smooth Radial Cutoff

Local Pontryagin Maximum Principle for fixed-initial-state $C^0$-local minimizers of smooth
terminal-cost optimal control problems, together with the smooth radial cutoff `radialCutoff` and
regularized inverse-$r^4$ kernel `regInvR4` away from the origin for C. Yalçın Kaya,
*Observer Path Planning for Maximum Information* (`arXiv:2103.02059v2`).

## Main declarations

* `Papers.arxiv_2103_02059.local_pmp_fixed_initial_of_adjoint`,
  `Papers.arxiv_2103_02059.local_pmp_fixed_initial`: fixed-initial-state local Pontryagin
  Maximum Principle for needle-stable control sets.
* `Papers.arxiv_2103_02059.radialCutoff`, `Papers.arxiv_2103_02059.regInvR4`,
  `Papers.arxiv_2103_02059.contDiff_regInvR4`, and global uniform value and Jacobian bounds
  for `x^2 * regInvR4`, `y^2 * regInvR4`, and `x * y * regInvR4`.

## Source correspondence

* `bot6.tex`, Section 2 (Pontryagin Maximum Principle setup and
  non-colliding Fisher dynamics).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02059

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Fixed-initial-state local Pontryagin Maximum Principle -/

section LocalPMP

/-- Fixed-initial-state local Pontryagin Maximum Principle with respect to a given backward
adjoint solution `p` satisfying `p tf = -gradient φ (x_bar tf)`. -/
theorem local_pmp_fixed_initial_of_adjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U : Type*} [TopologicalSpace U]
    {f : E × U → E} {M L tf : ℝ}
    (hf : Dynamics.IsRegularControlField f M L) (htf : 0 < tf)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x₀ : E) (u_bar : Dynamics.EkelandControl 0 tf U)
    (S : Set (Dynamics.EkelandControl 0 tf U))
    (hS : ∀ τ ∈ Ioo 0 tf, ∀ v : U, ∀ᶠ ε in 𝓝[>] (0 : ℝ), u_bar.needle τ ε v ∈ S)
    (hmin : ∃ ρ > 0, ∀ u ∈ S,
      (∀ t ∈ Icc 0 tf,
        ‖Dynamics.controlTraj hf htf.le x₀ u t -
          Dynamics.controlTraj hf htf.le x₀ u_bar t‖ < ρ) →
      φ (Dynamics.controlTraj hf htf.le x₀ u_bar tf) ≤
        φ (Dynamics.controlTraj hf htf.le x₀ u tf))
    {p : ℝ → E} (hp_cont : ContinuousOn p (Icc 0 tf))
    (hp_tf : p tf = -gradient φ (Dynamics.controlTraj hf htf.le x₀ u_bar tf))
    (hp_sol : ∀ t ∈ Icc 0 tf,
      p t = p tf + ∫ s in t..tf, (Dynamics.controlJacobian hf htf.le x₀ u_bar s).adjoint (p s)) :
    ∀ᵐ τ ∂volume.restrict (Icc 0 tf), ∀ v : U,
      inner ℝ (p τ) (f (Dynamics.controlTraj hf htf.le x₀ u_bar τ, v)) ≤
        inner ℝ (p τ) (f (Dynamics.controlTraj hf htf.le x₀ u_bar τ, u_bar.rep τ)) := by
  let x_bar := Dynamics.controlTraj hf htf.le x₀ u_bar
  let C : ℝ := 2 * M * Real.exp (L * (tf - 0))
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]; exact mul_nonneg (mul_nonneg (by norm_num) hf.nonneg_bound) (Real.exp_nonneg _)
  obtain ⟨ρ, hρ_pos, hρ⟩ := hmin
  have hae := Dynamics.ae_forall_tendsto_inner_needle_variation hf htf.le x₀ (p tf) u_bar
    hp_cont hp_sol
  rw [ae_restrict_iff' measurableSet_Ioo] at hae
  rw [ae_restrict_iff' measurableSet_Icc]
  have hnot_endpoints : ∀ᵐ τ ∂volume, τ ∉ ({0, tf} : Set ℝ) := by
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq]
    exact (Set.Finite.measure_zero ((Set.finite_singleton tf).insert 0) volume)
  filter_upwards [hae, hnot_endpoints] with τ hτ_ae hτ_ne hτ_Icc v
  have hτ : τ ∈ Ioo 0 tf := ⟨lt_of_le_of_ne hτ_Icc.1 (fun h ↦ hτ_ne (Or.inl h.symm)),
    lt_of_le_of_ne hτ_Icc.2 (fun h ↦ hτ_ne (Or.inr h))⟩
  have htend_adj := hτ_ae hτ v
  let x_ε : ℝ → ℝ → E := fun ε ↦ Dynamics.controlTraj hf htf.le x₀ (u_bar.needle τ ε v)
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 tf, ‖x_ε ε t - x_bar t‖ ≤ C * ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε t ht
    have hε_pos : (0 : ℝ) < ε := hε
    have hbd := Dynamics.norm_controlTraj_sub_le hf htf.le x₀ x₀ (u_bar.needle τ ε v) u_bar t ht
    rw [sub_self, norm_zero, zero_add] at hbd
    have hd : dist (u_bar.needle τ ε v) u_bar ≤ ε :=
      (u_bar.dist_needle_le τ ε v).trans_eq (max_eq_left hε_pos.le)
    exact hbd.trans (by
      calc 2 * M * dist (u_bar.needle τ ε v) u_bar * Real.exp (L * (tf - 0))
        _ ≤ 2 * M * ε * Real.exp (L * (tf - 0)) := by gcongr; linarith [hf.nonneg_bound]
        _ = C * ε := by dsimp only [C]; ring)
  have hε₀ : (0 : ℝ) < ρ / (2 * (C + 1)) := by positivity
  have hnonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ε⁻¹ * (φ (x_ε ε tf) - φ (x_bar tf)) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀, hS τ hτ v, hbound] with ε hε hε_S hε_bd
    have hε_pos : (0 : ℝ) < ε := hε.1
    have hball : ∀ t ∈ Icc 0 tf, ‖x_ε ε t - x_bar t‖ < ρ := fun t ht ↦ by
      refine (hε_bd t ht).trans_lt ?_
      calc C * ε
        _ < (C + 1) * ε := mul_lt_mul_of_pos_right (lt_add_one C) hε_pos
        _ < (C + 1) * (ρ / (2 * (C + 1))) := mul_lt_mul_of_pos_left hε.2 (by positivity)
        _ = ρ / 2 := by field_simp
        _ < ρ := half_lt_self hρ_pos
    have hle := hρ (u_bar.needle τ ε v) hε_S hball
    exact mul_nonneg (inv_nonneg.mpr hε_pos.le) (sub_nonneg.mpr hle)
  have hgrad : HasGradientAt φ (gradient φ (x_bar tf)) (x_bar tf) :=
    (hφ.differentiable one_ne_zero (x_bar tf)).hasGradientAt
  have hbigO : (fun ε : ℝ ↦ x_ε ε tf - x_bar tf) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hbound] with ε hε hbd
    rw [Real.norm_of_nonneg (le_of_lt hε)]
    exact hbd tf (right_mem_Icc.mpr htf.le)
  have hx_tend : Tendsto (fun ε : ℝ ↦ x_ε ε tf) (𝓝[>] (0 : ℝ)) (𝓝 (x_bar tf)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hbound.mono fun ε hbd ↦ hbd tf (right_mem_Icc.mpr htf.le)) ?_
    simpa only [id_eq, mul_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul C
  have hlo : (fun ε : ℝ ↦
      φ (x_ε ε tf) - φ (x_bar tf) - inner ℝ (gradient φ (x_bar tf)) (x_ε ε tf - x_bar tf))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) :=
    ((hasGradientAt_iff_isLittleO.mp hgrad).comp_tendsto hx_tend).trans_isBigO hbigO
  have hrem : Tendsto (fun ε : ℝ ↦ ε⁻¹ *
      (φ (x_ε ε tf) - φ (x_bar tf) - inner ℝ (gradient φ (x_bar tf)) (x_ε ε tf - x_bar tf)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hlo.norm_left.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : (0 : ℝ) < ε := hε
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε_pos),
      div_eq_inv_mul]
  have hcomb : Tendsto (fun ε : ℝ ↦ ε⁻¹ * (φ (x_ε ε tf) - φ (x_bar tf))) (𝓝[>] (0 : ℝ))
      (𝓝 (-inner ℝ (p τ) (f (x_bar τ, v) - f (x_bar τ, u_bar.rep τ)))) := by
    have hsum := hrem.add htend_adj.neg
    rw [zero_add] at hsum
    refine hsum.congr' (Eventually.of_forall fun ε ↦ ?_)
    have hinner_eq : inner ℝ (gradient φ (x_bar tf)) (x_ε ε tf - x_bar tf) =
        -inner ℝ (p tf) (x_ε ε tf - x_bar tf) := by
      rw [hp_tf, inner_neg_left, neg_neg]
    dsimp only
    rw [hinner_eq]
    ring
  have hge : 0 ≤ -inner ℝ (p τ) (f (x_bar τ, v) - f (x_bar τ, u_bar.rep τ)) :=
    ge_of_tendsto hcomb hnonneg
  rw [inner_sub_right, neg_sub, sub_nonneg] at hge
  exact hge

/-- **Fixed-initial-state local Pontryagin Maximum Principle.**
If `(x₀, u_bar)` is a `C⁰`-local minimizer of `φ (controlTraj hf htf.le x₀ u tf)` on a
needle-stable control set `S`, then the unique backward adjoint `p` solving
`p tf = -gradient φ (x_bar tf)` and `p'(t) = -(D_x f(x_bar t, u_bar t))^* p(t)` satisfies the
Pontryagin Hamiltonian maximization condition almost everywhere on `[0, tf]`. -/
theorem local_pmp_fixed_initial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Type*} [TopologicalSpace U]
    {f : E × U → E} {M L tf : ℝ}
    (hf : Dynamics.IsRegularControlField f M L) (htf : 0 < tf)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (x₀ : E) (u_bar : Dynamics.EkelandControl 0 tf U)
    (S : Set (Dynamics.EkelandControl 0 tf U))
    (hS : ∀ τ ∈ Ioo 0 tf, ∀ v : U, ∀ᶠ ε in 𝓝[>] (0 : ℝ), u_bar.needle τ ε v ∈ S)
    (hmin : ∃ ρ > 0, ∀ u ∈ S,
      (∀ t ∈ Icc 0 tf,
        ‖Dynamics.controlTraj hf htf.le x₀ u t -
          Dynamics.controlTraj hf htf.le x₀ u_bar t‖ < ρ) →
      φ (Dynamics.controlTraj hf htf.le x₀ u_bar tf) ≤
        φ (Dynamics.controlTraj hf htf.le x₀ u tf)) :
    ∃ p : ℝ → E,
      AbsolutelyContinuousOnInterval p 0 tf ∧
      p tf = -gradient φ (Dynamics.controlTraj hf htf.le x₀ u_bar tf) ∧
      (∀ t ∈ Icc 0 tf,
        p t = p tf +
          ∫ s in t..tf, (Dynamics.controlJacobian hf htf.le x₀ u_bar s).adjoint (p s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf),
        HasDerivAt p (-(Dynamics.controlJacobian hf htf.le x₀ u_bar t).adjoint (p t)) t) ∧
      (∀ q : ℝ → E, ContinuousOn q (Icc 0 tf) →
        (∀ t ∈ Icc 0 tf,
          q t = p tf +
            ∫ s in t..tf, (Dynamics.controlJacobian hf htf.le x₀ u_bar s).adjoint (q s)) →
        EqOn q p (Icc 0 tf)) ∧
      (∀ᵐ τ ∂volume.restrict (Icc 0 tf), ∀ v : U,
        inner ℝ (p τ) (f (Dynamics.controlTraj hf htf.le x₀ u_bar τ, v)) ≤
          inner ℝ (p τ) (f (Dynamics.controlTraj hf htf.le x₀ u_bar τ, u_bar.rep τ))) := by
  let p_b : E := -gradient φ (Dynamics.controlTraj hf htf.le x₀ u_bar tf)
  obtain ⟨p, hp_ac, hp_tf, hp_sol, hp_deriv, hp_uniq⟩ :=
    Dynamics.existsUnique_controlAdjoint hf htf.le x₀ u_bar p_b
  refine ⟨p, hp_ac, hp_tf, ?_, hp_deriv, ?_, ?_⟩
  · intro t ht; rw [hp_tf]; exact hp_sol t ht
  · intro q hq hq_sol; exact hp_uniq q hq fun t ht ↦ by rw [← hp_tf]; exact hq_sol t ht
  · have hp_cont : ContinuousOn p (Icc 0 tf) := by
      simpa only [uIcc_of_le htf.le] using hp_ac.continuousOn
    exact local_pmp_fixed_initial_of_adjoint hf htf hφ x₀ u_bar S hS hmin hp_cont
      hp_tf (fun t ht ↦ by rw [hp_tf]; exact hp_sol t ht)

end LocalPMP

/-! ### Smooth radial cutoff regularization -/

section RadialCutoff

/-- Smooth radial cutoff function transitioning from `0` on `x^2 + y^2 ≤ δ^2 / 2` to `1` on
`δ^2 ≤ x^2 + y^2`. -/
@[expose] noncomputable def radialCutoff (δ x y : ℝ) : ℝ :=
  Real.smoothTransition (2 * (x ^ 2 + y ^ 2) / δ ^ 2 - 1)

/-- Definitional unfolding of `radialCutoff`. -/
theorem radialCutoff_def (δ x y : ℝ) :
    radialCutoff δ x y = Real.smoothTransition (2 * (x ^ 2 + y ^ 2) / δ ^ 2 - 1) := rfl

/-- Nonnegativity of `radialCutoff`. -/
theorem radialCutoff_nonneg (δ x y : ℝ) : 0 ≤ radialCutoff δ x y :=
  Real.smoothTransition.nonneg _

/-- Upper bound `radialCutoff δ x y ≤ 1`. -/
theorem radialCutoff_le_one (δ x y : ℝ) : radialCutoff δ x y ≤ 1 :=
  Real.smoothTransition.le_one _

/-- Inside `x ^ 2 + y ^ 2 ≤ δ ^ 2 / 2`, `radialCutoff δ x y` vanishes. -/
theorem radialCutoff_eq_zero_of_le {δ x y : ℝ} (hδ : 0 < δ) (hxy : x ^ 2 + y ^ 2 ≤ δ ^ 2 / 2) :
    radialCutoff δ x y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [sub_nonpos, div_le_one hδ2]
  linarith

/-- Outside `δ ^ 2 ≤ x ^ 2 + y ^ 2`, `radialCutoff δ x y` equals `1`. -/
theorem radialCutoff_eq_one_of_le {δ x y : ℝ} (hδ : 0 < δ) (hxy : δ ^ 2 ≤ x ^ 2 + y ^ 2) :
    radialCutoff δ x y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hδ2]
  linarith

/-- Smoothly regularized inverse fourth power `radialCutoff δ x y / (x^2 + y^2)^2`, vanishing
inside `x^2 + y^2 ≤ δ^2 / 2` and agreeing with `1 / (x^2 + y^2)^2` outside `x^2 + y^2 ≥ δ^2`. -/
@[expose] noncomputable def regInvR4 (δ x y : ℝ) : ℝ :=
  radialCutoff δ x y / (x ^ 2 + y ^ 2) ^ 2

/-- Definitional unfolding of `regInvR4`. -/
theorem regInvR4_def (δ x y : ℝ) :
    regInvR4 δ x y = radialCutoff δ x y / (x ^ 2 + y ^ 2) ^ 2 := rfl

/-- Nonnegativity of `regInvR4`. -/
theorem regInvR4_nonneg (δ x y : ℝ) : 0 ≤ regInvR4 δ x y :=
  div_nonneg (radialCutoff_nonneg δ x y) (sq_nonneg _)

/-- Inside the inner radius `x^2 + y^2 ≤ δ^2 / 2`, `regInvR4 δ x y` vanishes identically. -/
theorem regInvR4_eq_zero_of_le {δ x y : ℝ} (hδ : 0 < δ) (hxy : x ^ 2 + y ^ 2 ≤ δ ^ 2 / 2) :
    regInvR4 δ x y = 0 := by
  rw [regInvR4_def, radialCutoff_eq_zero_of_le hδ hxy, zero_div]

/-- Outside the cutoff radius `δ^2 ≤ x^2 + y^2`, `regInvR4 δ x y` equals `1 / (x^2 + y^2)^2`. -/
theorem regInvR4_eq_inv_of_le {δ x y : ℝ} (hδ : 0 < δ) (hxy : δ ^ 2 ≤ x ^ 2 + y ^ 2) :
    regInvR4 δ x y = 1 / (x ^ 2 + y ^ 2) ^ 2 := by
  rw [regInvR4_def, radialCutoff_eq_one_of_le hδ hxy]

private theorem contDiff_radialCutoff {n : ℕ∞} (δ : ℝ) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ radialCutoff δ p.1 p.2) := by
  have hr2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) :=
    (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have harg : ContDiff ℝ n (fun p : ℝ × ℝ ↦ 2 * (p.1 ^ 2 + p.2 ^ 2) / δ ^ 2 - 1) :=
    ((contDiff_const.mul hr2).div_const _).sub contDiff_const
  exact Real.smoothTransition.contDiff.comp harg

/-- Smoothness (`C^n` for every `n : ℕ∞`) of `regInvR4 δ` on all of `ℝ × ℝ` when `δ > 0`. -/
theorem contDiff_regInvR4 {n : ℕ∞} {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ regInvR4 δ p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases lt_or_ge (p.1 ^ 2 + p.2 ^ 2) (δ ^ 2 / 2) with hp | hp
  · have hopen : IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < δ ^ 2 / 2} :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have hzero : (fun q : ℝ × ℝ ↦ regInvR4 δ q.1 q.2) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact regInvR4_eq_zero_of_le hδ hq.le
    exact contDiffAt_const.congr_of_eventuallyEq hzero
  · have hpos : δ ^ 2 / 4 < p.1 ^ 2 + p.2 ^ 2 := by
      have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
      linarith
    have hdenom : (p.1 ^ 2 + p.2 ^ 2) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (ne_of_gt ((by positivity : 0 < δ ^ 2 / 4).trans hpos))
    have hr4 : ContDiff ℝ n (fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2 ^ 2) ^ 2) :=
      ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).pow 2
    exact (contDiff_radialCutoff (n := n) δ).contDiffAt.div hr4.contDiffAt hdenom

/-- Global uniform bound `0 ≤ x^2 * regInvR4 δ x y ≤ 2 / δ^2`. -/
theorem sq_fst_mul_regInvR4_nonneg (δ x y : ℝ) : 0 ≤ x ^ 2 * regInvR4 δ x y :=
  mul_nonneg (sq_nonneg x) (regInvR4_nonneg δ x y)

/-- Global uniform bound `|x^2 * regInvR4 δ x y| ≤ 2 / δ^2`. -/
theorem abs_sq_fst_mul_regInvR4_le {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |x ^ 2 * regInvR4 δ x y| ≤ 2 / δ ^ 2 := by
  rw [abs_of_nonneg (sq_fst_mul_regInvR4_nonneg δ x y)]
  rcases le_or_gt (x ^ 2 + y ^ 2) (δ ^ 2 / 2) with hxy | hxy
  · rw [regInvR4_eq_zero_of_le hδ hxy, mul_zero]
    positivity
  · have hpos : 0 < x ^ 2 + y ^ 2 := (by positivity : 0 < δ ^ 2 / 2).trans hxy
    rw [regInvR4_def, ← mul_div_assoc]
    calc x ^ 2 * radialCutoff δ x y / (x ^ 2 + y ^ 2) ^ 2
      _ ≤ (x ^ 2 + y ^ 2) * 1 / (x ^ 2 + y ^ 2) ^ 2 := by
          gcongr
          · exact radialCutoff_nonneg δ x y
          · exact le_add_of_nonneg_right (sq_nonneg y)
          · exact radialCutoff_le_one δ x y
      _ = 1 / (x ^ 2 + y ^ 2) := by
          rw [one_div, mul_one, sq (x ^ 2 + y ^ 2), div_mul_cancel_left₀ hpos.ne']
      _ ≤ 1 / (δ ^ 2 / 2) := one_div_le_one_div_of_le (by positivity) hxy.le
      _ = 2 / δ ^ 2 := by ring

/-- Global uniform bound `0 ≤ y^2 * regInvR4 δ x y`. -/
theorem sq_snd_mul_regInvR4_nonneg (δ x y : ℝ) : 0 ≤ y ^ 2 * regInvR4 δ x y :=
  mul_nonneg (sq_nonneg y) (regInvR4_nonneg δ x y)

/-- Global uniform bound `|y^2 * regInvR4 δ x y| ≤ 2 / δ^2`. -/
theorem abs_sq_snd_mul_regInvR4_le {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |y ^ 2 * regInvR4 δ x y| ≤ 2 / δ ^ 2 := by
  have hsymm : y ^ 2 * regInvR4 δ x y = y ^ 2 * regInvR4 δ y x := by
    simp only [regInvR4_def, radialCutoff_def, add_comm (x ^ 2) (y ^ 2)]
  rw [hsymm]
  exact abs_sq_fst_mul_regInvR4_le hδ y x

/-- Global uniform bound `|x * y * regInvR4 δ x y| ≤ 2 / δ^2`. -/
theorem abs_mul_regInvR4_le {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |x * y * regInvR4 δ x y| ≤ 2 / δ ^ 2 := by
  rcases le_or_gt (x ^ 2 + y ^ 2) (δ ^ 2 / 2) with hxy | hxy
  · rw [regInvR4_eq_zero_of_le hδ hxy, mul_zero, abs_zero]
    positivity
  · have hpos : 0 < x ^ 2 + y ^ 2 := (by positivity : 0 < δ ^ 2 / 2).trans hxy
    have hxy_le : |x * y| ≤ x ^ 2 + y ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]
    rw [abs_mul, abs_of_nonneg (regInvR4_nonneg δ x y), regInvR4_def, ← mul_div_assoc]
    calc |x * y| * radialCutoff δ x y / (x ^ 2 + y ^ 2) ^ 2
      _ ≤ (x ^ 2 + y ^ 2) * 1 / (x ^ 2 + y ^ 2) ^ 2 := by
          gcongr
          · exact radialCutoff_nonneg δ x y
          · exact radialCutoff_le_one δ x y
      _ = 1 / (x ^ 2 + y ^ 2) := by
          rw [one_div, mul_one, sq (x ^ 2 + y ^ 2), div_mul_cancel_left₀ hpos.ne']
      _ ≤ 1 / (δ ^ 2 / 2) := one_div_le_one_div_of_le (by positivity) hxy.le
      _ = 2 / δ ^ 2 := by ring

/-- Outside `[0, 1]`, the derivative of `Real.smoothTransition` is zero. -/
theorem deriv_smoothTransition_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht0 | ht1
  · have hzero : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [hzero.deriv_eq, deriv_const]
  · have hone : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht1] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    rw [hone.deriv_eq, deriv_const]

/-- Global uniform bound on `|deriv Real.smoothTransition t|` over `t : ℝ`. -/
theorem exists_bound_abs_deriv_smoothTransition :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ K := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right C 0, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hC t ht).trans (le_max_left C 0)
  · rw [deriv_smoothTransition_eq_zero_of_notMem ht, abs_zero]
    exact le_max_right C 0

private lemma norm_clm_linear_prod_le (c₁ c₂ : ℝ) :
    ‖c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |c₁| + |c₂| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (abs_nonneg c₁) (abs_nonneg c₂)) ?_
  intro v
  change |c₁ * v.1 + c₂ * v.2| ≤ (|c₁| + |c₂|) * ‖v‖
  calc |c₁ * v.1 + c₂ * v.2|
    _ ≤ |c₁ * v.1| + |c₂ * v.2| := abs_add_le _ _
    _ = |c₁| * |v.1| + |c₂| * |v.2| := by rw [abs_mul, abs_mul]
    _ ≤ |c₁| * ‖v‖ + |c₂| * ‖v‖ := by
        gcongr
        · exact (Real.norm_eq_abs _ ▸ norm_fst_le v)
        · exact (Real.norm_eq_abs _ ▸ norm_snd_le v)
    _ = (|c₁| + |c₂|) * ‖v‖ := by ring

private lemma hasFDerivAt_sq_add_sq (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
  refine ((h1.add h2).congr_fderiv ?_)
  apply ContinuousLinearMap.ext; intro v
  simp

private lemma norm_fderiv_quad_mul_regInvR4_le {δ K : ℝ} (hδ : 0 < δ)
    (hK : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ K)
    {q : ℝ × ℝ → ℝ} (hq_diff : ContDiff ℝ 1 q)
    (hq_bd : ∀ x y : ℝ, |q (x, y)| ≤ x ^ 2 + y ^ 2)
    (hq_grad : ∀ x y : ℝ, ‖fderiv ℝ q (x, y)‖ ≤ 2 * (|x| + |y|)) (p : ℝ × ℝ) :
    ‖fderiv ℝ (fun r : ℝ × ℝ ↦ q r * regInvR4 δ r.1 r.2) p‖ ≤ (30 + 16 * K) / δ ^ 3 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  rcases lt_or_ge (p.1 ^ 2 + p.2 ^ 2) (δ ^ 2 / 2) with hp | hp
  · have hopen : IsOpen {r : ℝ × ℝ | r.1 ^ 2 + r.2 ^ 2 < δ ^ 2 / 2} :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have hzero : (fun r : ℝ × ℝ ↦ q r * regInvR4 δ r.1 r.2) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hp] with r hr
      rw [regInvR4_eq_zero_of_le hδ hr.le, mul_zero]
    rw [hzero.fderiv_eq, fderiv_const_apply, norm_zero]
    positivity
  · let r2 : ℝ × ℝ → ℝ := fun r ↦ r.1 ^ 2 + r.2 ^ 2
    have hp_pos : 0 < r2 p := (by positivity : 0 < δ ^ 2 / 2).trans_le hp
    have h_eq : (fun r : ℝ × ℝ ↦ q r * regInvR4 δ r.1 r.2) =
        fun r ↦ (q r * (r2 r ^ 2)⁻¹) * radialCutoff δ r.1 r.2 := by
      ext r; simp only [regInvR4_def, r2, div_eq_mul_inv]; ring
    rw [h_eq]
    have hq_fd : HasFDerivAt q (fderiv ℝ q p) p :=
      (hq_diff.differentiable one_ne_zero p).hasFDerivAt
    let Dr2 := (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hr2_fd : HasFDerivAt r2 Dr2 p := hasFDerivAt_sq_add_sq p
    have hr4_fd : HasFDerivAt (fun r ↦ r2 r ^ 2) ((2 * r2 p) • Dr2) p := by
      refine (hr2_fd.pow 2).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      change (2 • r2 p ^ (2 - 1)) * Dr2 v = (2 * r2 p) * Dr2 v
      ring
    have hr4_ne : r2 p ^ 2 ≠ 0 := pow_ne_zero 2 hp_pos.ne'
    have hinv_fd : HasFDerivAt (fun r ↦ (r2 r ^ 2)⁻¹)
        ((-((r2 p ^ 2) ^ 2)⁻¹) • ((2 * r2 p) • Dr2)) p := by
      have hi : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((r2 p ^ 2) ^ 2)⁻¹) (r2 p ^ 2) := by
        simpa only [← sq] using hasDerivAt_inv hr4_ne
      exact hi.comp_hasFDerivAt p hr4_fd
    have hquot_fd : HasFDerivAt (fun r ↦ q r * (r2 r ^ 2)⁻¹)
        (q p • ((-((r2 p ^ 2) ^ 2)⁻¹) • ((2 * r2 p) • Dr2)) + (r2 p ^ 2)⁻¹ • fderiv ℝ q p) p :=
      hq_fd.mul hinv_fd
    have harg_fd : HasFDerivAt (fun r ↦ 2 * r2 r / δ ^ 2 - 1) ((2 / δ ^ 2) • Dr2) p := by
      refine (((hr2_fd.const_mul 2).mul_const (δ ^ 2)⁻¹).sub_const 1).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    have hst_deriv : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (2 * r2 p / δ ^ 2 - 1)) (2 * r2 p / δ ^ 2 - 1) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
    have hcut_fd : HasFDerivAt (fun r : ℝ × ℝ ↦ radialCutoff δ r.1 r.2)
        (deriv Real.smoothTransition (2 * r2 p / δ ^ 2 - 1) • ((2 / δ ^ 2) • Dr2)) p :=
      hst_deriv.comp_hasFDerivAt p harg_fd
    have hprod_fd : HasFDerivAt (fun r ↦ (q r * (r2 r ^ 2)⁻¹) * radialCutoff δ r.1 r.2)
        ((q p * (r2 p ^ 2)⁻¹) •
            (deriv Real.smoothTransition (2 * r2 p / δ ^ 2 - 1) • ((2 / δ ^ 2) • Dr2)) +
          radialCutoff δ p.1 p.2 •
            (q p • ((-((r2 p ^ 2) ^ 2)⁻¹) • ((2 * r2 p) • Dr2)) +
              (r2 p ^ 2)⁻¹ • fderiv ℝ q p)) p :=
      hquot_fd.mul hcut_fd
    rw [hprod_fd.fderiv]
    have hDr2_bd : ‖Dr2‖ ≤ 2 * (|p.1| + |p.2|) := by
      calc ‖Dr2‖
        _ ≤ |2 * p.1| + |2 * p.2| := norm_clm_linear_prod_le _ _
        _ = 2 * (|p.1| + |p.2|) := by rw [abs_mul, abs_mul, abs_of_pos two_pos]; ring
    have hsum_bd : |p.1| + |p.2| ≤ 5 * r2 p / (2 * δ) := by
      have hx_bd : 2 * |p.1| * δ ≤ p.1 ^ 2 + δ ^ 2 := by
        nlinarith [sq_nonneg (|p.1| - δ), sq_abs p.1]
      have hy_bd : 2 * |p.2| * δ ≤ p.2 ^ 2 + δ ^ 2 := by
        nlinarith [sq_nonneg (|p.2| - δ), sq_abs p.2]
      have hδ2_le : δ ^ 2 ≤ 2 * r2 p := by dsimp only [r2]; linarith
      rw [le_div_iff₀ (by positivity)]
      dsimp only [r2] at hδ2_le ⊢
      linarith
    have hquot_norm :
        ‖q p • ((-((r2 p ^ 2) ^ 2)⁻¹) • ((2 * r2 p) • Dr2)) + (r2 p ^ 2)⁻¹ • fderiv ℝ q p‖ ≤
        30 / δ ^ 3 := by
      have hrew : q p • ((-((r2 p ^ 2) ^ 2)⁻¹) • ((2 * r2 p) • Dr2)) +
            (r2 p ^ 2)⁻¹ • fderiv ℝ q p =
          ((r2 p ^ 2) ^ 2)⁻¹ • (r2 p ^ 2 • fderiv ℝ q p - q p • ((2 * r2 p) • Dr2)) := by
        apply ContinuousLinearMap.ext; intro h
        simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul]
        field_simp [hp_pos.ne']
        ring
      rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      have hnum : ‖r2 p ^ 2 • fderiv ℝ q p - q p • ((2 * r2 p) • Dr2)‖ ≤
          6 * r2 p ^ 2 * (|p.1| + |p.2|) := by
        calc ‖r2 p ^ 2 • fderiv ℝ q p - q p • ((2 * r2 p) • Dr2)‖
          _ ≤ ‖r2 p ^ 2 • fderiv ℝ q p‖ + ‖q p • ((2 * r2 p) • Dr2)‖ := norm_sub_le _ _
          _ = r2 p ^ 2 * ‖fderiv ℝ q p‖ + |q p| * (2 * r2 p * ‖Dr2‖) := by
              rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
                Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
          _ ≤ r2 p ^ 2 * (2 * (|p.1| + |p.2|)) + r2 p * (2 * r2 p * (2 * (|p.1| + |p.2|))) := by
              gcongr
              · exact hq_grad p.1 p.2
              · exact hq_bd p.1 p.2
          _ = 6 * r2 p ^ 2 * (|p.1| + |p.2|) := by ring
      calc ((r2 p ^ 2) ^ 2)⁻¹ * ‖r2 p ^ 2 • fderiv ℝ q p - q p • ((2 * r2 p) • Dr2)‖
        _ ≤ ((r2 p ^ 2) ^ 2)⁻¹ * (6 * r2 p ^ 2 * (|p.1| + |p.2|)) := by gcongr
        _ ≤ ((r2 p ^ 2) ^ 2)⁻¹ * (6 * r2 p ^ 2 * (5 * r2 p / (2 * δ))) := by gcongr
        _ = 15 / (δ * r2 p) := by field_simp [hp_pos.ne', hδ.ne']; norm_num
        _ ≤ 15 / (δ * (δ ^ 2 / 2)) := by gcongr
        _ = 30 / δ ^ 3 := by ring
    have hterm2_norm :
        ‖(q p * (r2 p ^ 2)⁻¹) •
          (deriv Real.smoothTransition (2 * r2 p / δ ^ 2 - 1) • ((2 / δ ^ 2) • Dr2))‖ ≤
        16 * K / δ ^ 3 := by
      rcases le_or_gt (r2 p) (δ ^ 2) with hr2_le | hr2_gt
      · have hx_abs : |p.1| ≤ δ := abs_le.mpr (abs_le_of_sq_le_sq' (by
          have : p.1 ^ 2 ≤ δ ^ 2 := by dsimp only [r2] at hr2_le; linarith [sq_nonneg p.2]
          nlinarith [sq_nonneg (|p.1| + δ), sq_abs p.1]) hδ.le)
        have hy_abs : |p.2| ≤ δ := abs_le.mpr (abs_le_of_sq_le_sq' (by
          have : p.2 ^ 2 ≤ δ ^ 2 := by dsimp only [r2] at hr2_le; linarith [sq_nonneg p.1]
          nlinarith [sq_nonneg (|p.2| + δ), sq_abs p.2]) hδ.le)
        have hq_div_bd : |q p * (r2 p ^ 2)⁻¹| ≤ 2 / δ ^ 2 := by
          rw [← div_eq_mul_inv, abs_div, abs_of_nonneg (sq_nonneg (r2 p))]
          calc |q p| / r2 p ^ 2
            _ ≤ r2 p / r2 p ^ 2 := by gcongr; exact hq_bd p.1 p.2
            _ = 1 / r2 p := by rw [one_div, sq (r2 p), div_mul_cancel_left₀ hp_pos.ne']
            _ ≤ 1 / (δ ^ 2 / 2) := one_div_le_one_div_of_le (by positivity) hp
            _ = 2 / δ ^ 2 := by ring
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_of_nonneg (by positivity)]
        calc |q p * (r2 p ^ 2)⁻¹| *
              (|deriv Real.smoothTransition (2 * r2 p / δ ^ 2 - 1)| * (2 / δ ^ 2 * ‖Dr2‖))
          _ ≤ (2 / δ ^ 2) * (K * (2 / δ ^ 2 * (2 * (|p.1| + |p.2|)))) := by
              gcongr
              exact hK _
          _ ≤ (2 / δ ^ 2) * (K * (2 / δ ^ 2 * (2 * (δ + δ)))) := by gcongr
          _ = 16 * K / δ ^ 3 := by field_simp [hδ.ne']; ring
      · have hnot : 2 * r2 p / δ ^ 2 - 1 ∉ Icc (0 : ℝ) 1 := by
          rw [mem_Icc, not_and_or, not_le, not_le]
          right
          have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
          rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ hδ2]
          dsimp only [r2] at hr2_gt; linarith
        rw [deriv_smoothTransition_eq_zero_of_notMem hnot, zero_smul, smul_zero, norm_zero]
        positivity
    calc ‖(q p * (r2 p ^ 2)⁻¹) •
            (deriv Real.smoothTransition (2 * r2 p / δ ^ 2 - 1) • ((2 / δ ^ 2) • Dr2)) +
          radialCutoff δ p.1 p.2 •
            (q p • ((-((r2 p ^ 2) ^ 2)⁻¹) • ((2 * r2 p) • Dr2)) + (r2 p ^ 2)⁻¹ • fderiv ℝ q p)‖
      _ ≤ ‖(q p * (r2 p ^ 2)⁻¹) •
            (deriv Real.smoothTransition (2 * r2 p / δ ^ 2 - 1) • ((2 / δ ^ 2) • Dr2))‖ +
          ‖radialCutoff δ p.1 p.2 •
            (q p • ((-((r2 p ^ 2) ^ 2)⁻¹) • ((2 * r2 p) • Dr2)) +
              (r2 p ^ 2)⁻¹ • fderiv ℝ q p)‖ :=
          norm_add_le _ _
      _ = ‖(q p * (r2 p ^ 2)⁻¹) •
            (deriv Real.smoothTransition (2 * r2 p / δ ^ 2 - 1) • ((2 / δ ^ 2) • Dr2))‖ +
          |radialCutoff δ p.1 p.2| *
            ‖q p • ((-((r2 p ^ 2) ^ 2)⁻¹) • ((2 * r2 p) • Dr2)) +
              (r2 p ^ 2)⁻¹ • fderiv ℝ q p‖ := by
          rw [norm_smul (radialCutoff δ p.1 p.2), Real.norm_eq_abs]
      _ ≤ 16 * K / δ ^ 3 + 1 * (30 / δ ^ 3) := by
          gcongr
          rw [abs_of_nonneg (radialCutoff_nonneg δ p.1 p.2)]
          exact radialCutoff_le_one δ p.1 p.2
      _ = (30 + 16 * K) / δ ^ 3 := by ring

/-- Global uniform bound on `‖fderiv ℝ (fun p ↦ p.1^2 * regInvR4 δ p.1 p.2) p‖`. -/
theorem norm_fderiv_sq_fst_mul_regInvR4_le {δ K : ℝ} (hδ : 0 < δ)
    (hK : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ K) (p : ℝ × ℝ) :
    ‖fderiv ℝ (fun r : ℝ × ℝ ↦ r.1 ^ 2 * regInvR4 δ r.1 r.2) p‖ ≤ (30 + 16 * K) / δ ^ 3 := by
  refine norm_fderiv_quad_mul_regInvR4_le hδ hK (contDiff_fst.pow 2)
    (fun x y ↦ by rw [abs_of_nonneg (sq_nonneg x)]; exact le_add_of_nonneg_right (sq_nonneg y))
    (fun x y ↦ ?_) p
  have hfd : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1 ^ 2)
      ((2 * x) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) := by
    refine ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))).pow 2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    change (2 • x ^ (2 - 1)) * v.1 = (2 * x) * v.1; ring
  rw [hfd.fderiv]
  calc ‖(2 * x) • ContinuousLinearMap.fst ℝ ℝ ℝ‖
    _ = |2 * x| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |2 * x| * 1 := by
        gcongr
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [one_mul]
        exact norm_fst_le v
    _ = 2 * |x| := by rw [mul_one, abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * (|x| + |y|) := by gcongr; exact le_add_of_nonneg_right (abs_nonneg y)

/-- Global uniform bound on `‖fderiv ℝ (fun p ↦ p.2^2 * regInvR4 δ p.1 p.2) p‖`. -/
theorem norm_fderiv_sq_snd_mul_regInvR4_le {δ K : ℝ} (hδ : 0 < δ)
    (hK : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ K) (p : ℝ × ℝ) :
    ‖fderiv ℝ (fun r : ℝ × ℝ ↦ r.2 ^ 2 * regInvR4 δ r.1 r.2) p‖ ≤ (30 + 16 * K) / δ ^ 3 := by
  refine norm_fderiv_quad_mul_regInvR4_le hδ hK (contDiff_snd.pow 2)
    (fun x y ↦ by rw [abs_of_nonneg (sq_nonneg y)]; exact le_add_of_nonneg_left (sq_nonneg x))
    (fun x y ↦ ?_) p
  have hfd : HasFDerivAt (fun r : ℝ × ℝ ↦ r.2 ^ 2)
      ((2 * y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))).pow 2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    change (2 • y ^ (2 - 1)) * v.2 = (2 * y) * v.2; ring
  rw [hfd.fderiv]
  calc ‖(2 * y) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
    _ = |2 * y| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |2 * y| * 1 := by
        gcongr
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        rw [one_mul]
        exact norm_snd_le v
    _ = 2 * |y| := by rw [mul_one, abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * (|x| + |y|) := by gcongr; exact le_add_of_nonneg_left (abs_nonneg x)

/-- Global uniform bound on `‖fderiv ℝ (fun p ↦ p.1 * p.2 * regInvR4 δ p.1 p.2) p‖`. -/
theorem norm_fderiv_mul_regInvR4_le {δ K : ℝ} (hδ : 0 < δ)
    (hK : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ K) (p : ℝ × ℝ) :
    ‖fderiv ℝ (fun r : ℝ × ℝ ↦ r.1 * r.2 * regInvR4 δ r.1 r.2) p‖ ≤ (30 + 16 * K) / δ ^ 3 := by
  refine norm_fderiv_quad_mul_regInvR4_le hδ hK (contDiff_fst.mul contDiff_snd)
    (fun x y ↦ by
      change |x * y| ≤ x ^ 2 + y ^ 2
      rw [abs_mul]
      nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y])
    (fun x y ↦ ?_) p
  have hfd : HasFDerivAt (fun r : ℝ × ℝ ↦ r.1 * r.2)
      (y • ContinuousLinearMap.fst ℝ ℝ ℝ + x • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
    convert (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))) using 1
    ext <;> simp
  rw [hfd.fderiv]
  calc ‖y • ContinuousLinearMap.fst ℝ ℝ ℝ + x • ContinuousLinearMap.snd ℝ ℝ ℝ‖
    _ ≤ |y| + |x| := norm_clm_linear_prod_le y x
    _ = |x| + |y| := add_comm _ _
    _ ≤ 2 * (|x| + |y|) := by linarith [abs_nonneg x, abs_nonneg y]

end RadialCutoff

end Papers.arxiv_2103_02059
