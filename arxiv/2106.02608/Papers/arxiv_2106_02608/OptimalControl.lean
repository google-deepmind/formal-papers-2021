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

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2106_02608.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adjoint Optimal Control for Neural Mean-Field Training

Formalization of Section 2.4 (and Appendix A.4) of He, Zha, and Ye
(`arXiv:2106.02608v1`) under standard Lean axioms.

## Main results

- `Papers.arxiv_2106_02608.controlHamiltonian`,
  `Papers.arxiv_2106_02608.controlHamiltonian_eq_pontryaginHamiltonian`,
  `Papers.arxiv_2106_02608.hasGradientAt_controlHamiltonian`:
  Control Hamiltonian `H(m, p; θ) = ⟪p, g(m, θ)⟫ + r(m, θ)` (`eq:hamiltonian`) instantiated from
  `Dynamics.pontryaginHamiltonian`, and its parameter gradient.
- `Papers.arxiv_2106_02608.flow_fderiv_integral_ode`,
  `Papers.arxiv_2106_02608.adjoint_ibp_smooth`, `sensitivity_ode_of_contDiffOn`,
  `pmp_gradient_of_sensitivity`, `pmp_gradient_smooth`,
  `backward_accumulator_eq_gradient`, `pmp_backward_accumulator_gradient`,
  `pmp_stationarity_of_isLocalMin`:
  Adjoint sensitivity formula (`thm:pmp`, `eq:grad-P`, `eq:ode-p`, `eq:ode-ptheta`) and
  first-order optimality condition (`∫ ∇_θ H = 0`).
- `Papers.arxiv_2106_02608.piecewise_adjoint_ibp`,
  `piecewise_adjoint_gradient`, `piecewise_adjoint_gradient_with_init`,
  `piecewise_adjoint_gradient_smooth_flow`, `hasGradientAt_negLogCoord`:
  Piecewise backward ODE with Dirac jump updates at sorted observation times
  (`eq:rl`, `eq:back_p`, `eq:back_theta`, `alg:nmf`).
- `Papers.arxiv_2106_02608.NMFState`, `nmfFieldHilbert`, `nmfTerminalCostate`,
  `nmfXCoord`, `nmf_pmp_gradient_jump`, `ceTransMatrix`, `nmf_pmp_fin2_nonvacuity`,
  `nmf_pmp_gradient_jump_nonvacuity`:
  Concrete Hilbert-space instantiation for `nmfVectorField` and non-vacuity witnesses on `Fin 2`.
-/

namespace Papers.arxiv_2106_02608

open Filter MeasureTheory Set
open scoped InnerProduct InnerProductSpace Interval RealInnerProductSpace Topology

public section

section OptimalControl

variable {M P : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Optimal control Hamiltonian `H(m, p; θ) = ⟪p, g(m, θ)⟫_ℝ + r(m, θ)` (`eq:hamiltonian`),
instantiated from `Dynamics.pontryaginHamiltonian`. -/
def controlHamiltonian (g : M → P → M) (r : M → P → ℝ) (m p : M) (θ : P) : ℝ :=
  Dynamics.pontryaginHamiltonian (fun _ ↦ g) (fun _ ↦ r) 0 m p θ

omit [CompleteSpace M] [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] in
lemma controlHamiltonian_def (g : M → P → M) (r : M → P → ℝ) :
    controlHamiltonian g r = fun m p θ ↦ ⟪p, g m θ⟫_ℝ + r m θ := by
  ext m p θ; unfold controlHamiltonian; rw [Dynamics.pontryaginHamiltonian_apply, add_comm]

omit [CompleteSpace M] [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] in
@[simp]
lemma controlHamiltonian_apply (g : M → P → M) (r : M → P → ℝ) (m p : M) (θ : P) :
    controlHamiltonian g r m p θ = ⟪p, g m θ⟫_ℝ + r m θ := by
  unfold controlHamiltonian; rw [Dynamics.pontryaginHamiltonian_apply, add_comm]

omit [CompleteSpace M] [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] in
lemma controlHamiltonian_eq_pontryaginHamiltonian (g : M → P → M) (r : M → P → ℝ)
    (m p : M) (θ : P) :
    controlHamiltonian g r m p θ =
      Dynamics.pontryaginHamiltonian (fun _ ↦ g) (fun _ ↦ r) 0 m p θ := by
  unfold controlHamiltonian; rfl

/-- Gradient of the control Hamiltonian `θ ↦ H(m, p; θ)` with respect to parameter `θ`:
`∇_θ H(m, p; θ) = (D_θ g(m, θ))† p + ∇_θ r(m, θ)`. -/
theorem hasGradientAt_controlHamiltonian {g : M → P → M} {r : M → P → ℝ}
    {m p : M} {θ gθ : P} {Aθ : P →L[ℝ] M}
    (hg : HasFDerivAt (g m) Aθ θ) (hr : HasGradientAt (r m) gθ θ) :
    HasGradientAt (fun ϑ ↦ controlHamiltonian g r m p ϑ) ((Aθ†) p + gθ) θ := by
  have h1 : HasFDerivAt (fun ϑ ↦ ⟪p, g m ϑ⟫_ℝ) ((InnerProductSpace.toDual ℝ P) ((Aθ†) p)) θ := by
    refine ((innerSL ℝ p).hasFDerivAt.comp θ hg).congr_fderiv ?_
    ext ζ; simp [ContinuousLinearMap.adjoint_inner_left]
  simp_rw [controlHamiltonian_apply]
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (h1.add hr.hasFDerivAt).congr_fderiv (by simp [map_add])

/-- Integration-by-parts identity for forward sensitivity `y` and backward adjoint `p`:
if `y 0 = 0`, `y'(t) = Am t (y t) + Aθ t ζ`, `p T = pT`, and `p'(t) = -((Am t)† (p t)) - gm_r t`
on `(0, T)` with continuity on `[0, T]`, then
`⟪pT, y T⟫_ℝ + ∫ t in 0..T, (⟪gm_r t, y t⟫_ℝ + ⟪gθ_r t, ζ⟫_ℝ) =
  ∫ t in 0..T, ⟪(Aθ t)† (p t) + gθ_r t, ζ⟫_ℝ`. -/
theorem adjoint_ibp_smooth {T : ℝ} (hT : 0 ≤ T)
    {Am : ℝ → M →L[ℝ] M} {Aθ : ℝ → P →L[ℝ] M} {gm_r : ℝ → M} {gθ_r : ℝ → P}
    {p y : ℝ → M} {pT : M} {ζ : P} (hy0 : y 0 = 0) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_ode : ∀ t ∈ Ioo 0 T, HasDerivAt y (Am t (y t) + Aθ t ζ) t)
    (hpT : p T = pT) (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_ode : ∀ t ∈ Ioo 0 T, HasDerivAt p (-(((Am t)†) (p t)) - gm_r t) t)
    (hint_ibp : IntervalIntegrable (fun t ↦ -⟪gm_r t, y t⟫_ℝ + ⟪((Aθ t)†) (p t), ζ⟫_ℝ) volume 0 T)
    (hint_r : IntervalIntegrable (fun t ↦ ⟪gm_r t, y t⟫_ℝ + ⟪gθ_r t, ζ⟫_ℝ) volume 0 T) :
    ⟪pT, y T⟫_ℝ + ∫ t in 0..T, (⟪gm_r t, y t⟫_ℝ + ⟪gθ_r t, ζ⟫_ℝ) =
      ∫ t in 0..T, ⟪((Aθ t)†) (p t) + gθ_r t, ζ⟫_ℝ := by
  have hderiv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ ⟪p s, y s⟫_ℝ) (-⟪gm_r t, y t⟫_ℝ + ⟪((Aθ t)†) (p t), ζ⟫_ℝ) t := by
    intro t ht; convert (hp_ode t ht).inner ℝ (hy_ode t ht) using 1
    simp only [inner_add_right, inner_sub_left, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left]; ring
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hT (hp_cont.inner hy_cont) hderiv hint_ibp
  rw [hy0, hpT, inner_zero_right, sub_zero] at hibp
  rw [← hibp, ← intervalIntegral.integral_add hint_ibp hint_r]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_; simp only [inner_add_left]; ring

/-- Inner-product-factored form of `adjoint_ibp_smooth`: pulls `ζ` out of the Bochner
interval integral `∫ t in 0..T, ((Aθ t)† (p t) + gθ_r t)`. -/
theorem adjoint_ibp_smooth_inner {T : ℝ} (hT : 0 ≤ T)
    {Am : ℝ → M →L[ℝ] M} {Aθ : ℝ → P →L[ℝ] M} {gm_r : ℝ → M} {gθ_r : ℝ → P}
    {p y : ℝ → M} {pT : M} {ζ : P} (hy0 : y 0 = 0) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_ode : ∀ t ∈ Ioo 0 T, HasDerivAt y (Am t (y t) + Aθ t ζ) t)
    (hpT : p T = pT) (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_ode : ∀ t ∈ Ioo 0 T, HasDerivAt p (-(((Am t)†) (p t)) - gm_r t) t)
    (hint_ibp : IntervalIntegrable (fun t ↦ -⟪gm_r t, y t⟫_ℝ + ⟪((Aθ t)†) (p t), ζ⟫_ℝ) volume 0 T)
    (hint_r : IntervalIntegrable (fun t ↦ ⟪gm_r t, y t⟫_ℝ + ⟪gθ_r t, ζ⟫_ℝ) volume 0 T)
    (hint_vec : IntervalIntegrable (fun t ↦ ((Aθ t)†) (p t) + gθ_r t) volume 0 T) :
    ⟪pT, y T⟫_ℝ + ∫ t in 0..T, (⟪gm_r t, y t⟫_ℝ + ⟪gθ_r t, ζ⟫_ℝ) =
      ⟪∫ t in 0..T, (((Aθ t)†) (p t) + gθ_r t), ζ⟫_ℝ := by
  rw [adjoint_ibp_smooth hT hy0 hy_cont hy_ode hpT hp_cont hp_ode hint_ibp hint_r]
  simpa [real_inner_comm] using (innerSL ℝ ζ).intervalIntegral_comp_comm hint_vec

omit [CompleteSpace M] [CompleteSpace P] in
private lemma partial_fderiv_decompose {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → P → E} {m : M} {θ : P} (hf : DifferentiableAt ℝ (Function.uncurry f) (m, θ))
    (dm : M) (dθ : P) : fderiv ℝ (Function.uncurry f) (m, θ) (dm, dθ) =
      fderiv ℝ (fun x ↦ f x θ) m dm + fderiv ℝ (fun ϑ ↦ f m ϑ) θ dθ := by
  have h1 : HasFDerivAt (fun x ↦ f x θ)
      ((fderiv ℝ (Function.uncurry f) (m, θ)).comp (.inl ℝ M P)) m :=
    hf.hasFDerivAt.comp (f := fun x ↦ (x, θ)) m (hasFDerivAt_prodMk_left m θ)
  have h2 : HasFDerivAt (fun ϑ ↦ f m ϑ)
      ((fderiv ℝ (Function.uncurry f) (m, θ)).comp (.inr ℝ M P)) θ :=
    hf.hasFDerivAt.comp (f := fun ϑ ↦ (m, ϑ)) θ (hasFDerivAt_prodMk_right m θ)
  rw [h1.fderiv, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add]
  congr 1; ext <;> simp

omit [CompleteSpace M] [CompleteSpace P] in
private lemma continuousOn_partial_fderiv_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → P → E} {c : ℝ → M} {θ : P} {s : Set ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hc : ContinuousOn c s) :
    ContinuousOn (fun t ↦ fderiv ℝ (fun x ↦ f x θ) (c t)) s := by
  have hc0 : Continuous (fun x : M ↦ (fderiv ℝ (Function.uncurry f) (x, θ)).comp (.inl ℝ M P)) :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk (continuous_const (y := θ))))
      |>.clm_comp continuous_const
  refine (hc0.comp_continuousOn hc).congr fun t _ ↦ ?_
  exact (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp (f := fun x ↦ (x, θ)) (c t)
    (hasFDerivAt_prodMk_left (c t) θ)).fderiv

omit [CompleteSpace M] [CompleteSpace P] in
private lemma continuousOn_partial_fderiv_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : M → P → E} {c : ℝ → M} {θ : P} {s : Set ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hc : ContinuousOn c s) :
    ContinuousOn (fun t ↦ fderiv ℝ (fun ϑ ↦ f (c t) ϑ) θ) s := by
  have hc0 : Continuous (fun x : M ↦ (fderiv ℝ (Function.uncurry f) (x, θ)).comp (.inr ℝ M P)) :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk (continuous_const (y := θ))))
      |>.clm_comp continuous_const
  refine (hc0.comp_continuousOn hc).congr fun t _ ↦ ?_
  exact (((hf.differentiable one_ne_zero) _).hasFDerivAt.comp (f := fun ϑ ↦ (c t, ϑ)) θ
    (hasFDerivAt_prodMk_right (c t) θ)).fderiv

/-- First-order variational derivative `t ↦ fderiv ℝ (fun ϑ ↦ m ϑ t) θ` of a `C¹` integral flow
satisfying `m ϑ 0 = init ϑ` and `m'(t) = F ϑ t`. -/
theorem flow_fderiv_integral_ode {Q N : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    {T : ℝ} (hT : 0 ≤ T) {m F : Q → ℝ → N} {init : Q → N} {D₀ : Q →L[ℝ] N}
    {θ : Q} {u' : Set Q} (hu'_open : IsOpen u') (hθ_mem : θ ∈ u')
    (hm0 : ∀ ϑ ∈ u', m ϑ 0 = init ϑ) (hinit : HasFDerivAt init D₀ θ)
    (hm_ode : ∀ ϑ ∈ u', ∀ t ∈ Icc 0 T, HasDerivAt (m ϑ) (F ϑ t) t)
    (hm_cd : ContDiffOn ℝ 1 (Function.uncurry m) (u' ×ˢ [[0, T]]))
    (hF_cd : ContDiffOn ℝ 1 (Function.uncurry F) (u' ×ˢ [[0, T]])) :
    (∀ t ∈ Icc 0 T, DifferentiableAt ℝ (fun ϑ ↦ m ϑ t) θ) ∧
      ContinuousOn (fun s ↦ fderiv ℝ (fun ϑ ↦ m ϑ s) θ) (Icc 0 T) ∧ (∀ ζ : Q, ∀ t ∈ Ioo 0 T,
        HasDerivAt (fun s ↦ fderiv ℝ (fun ϑ ↦ m ϑ s) θ ζ) (fderiv ℝ (fun ϑ ↦ F ϑ t) θ ζ) t) := by
  have hu' : u' ∈ 𝓝 θ := hu'_open.mem_nhds hθ_mem
  have hm_slice : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (fun ϑ ↦ m ϑ t) θ := fun t ht ↦
    ((hm_cd.comp (f := fun ϑ ↦ (ϑ, t)) (contDiffOn_id.prodMk contDiffOn_const)
      fun ϑ hϑ ↦ ⟨hϑ, uIcc_of_le hT ▸ ht⟩).differentiableOn one_ne_zero).differentiableAt hu'
  have hy_cont : ContinuousOn (fun s ↦ fderiv ℝ (fun ϑ ↦ m ϑ s) θ) (Icc 0 T) := by
    rw [← uIcc_of_le hT]; exact (hm_cd.fderiv_left hu'_open (n := 0)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hθ_mem, hs⟩
  have hm_int : ∀ ϑ ∈ u', ∀ t ∈ Icc 0 T, m ϑ t = init ϑ + ∫ s in 0..t, F ϑ s := fun ϑ hϑ t ht ↦ by
    have hsub : uIcc 0 t ⊆ [[0, T]] := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hcontF : ContinuousOn (F ϑ) (uIcc 0 t) := (hF_cd.comp (f := fun s ↦ (ϑ, s))
      (contDiffOn_const.prodMk contDiffOn_id) fun s hs ↦ ⟨hϑ, hs⟩).continuousOn.mono hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hm_ode ϑ hϑ s
      ⟨(uIcc_of_le ht.1 ▸ hs).1, (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩) hcontF.intervalIntegrable
    rw [hm0 ϑ hϑ] at hftc; exact eq_add_of_sub_eq' hftc.symm
  have hF_deriv_cont : ContinuousOn (fun s ↦ fderiv ℝ (fun ϑ ↦ F ϑ s) θ) (Icc 0 T) := by
    rw [← uIcc_of_le hT]; exact (hF_cd.fderiv_left hu'_open (n := 0)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hθ_mem, hs⟩
  have hF_int : IntervalIntegrable (fun s ↦ fderiv ℝ (fun ϑ ↦ F ϑ s) θ) volume 0 T := by
    rw [← uIcc_of_le hT] at hF_deriv_cont; exact hF_deriv_cont.intervalIntegrable
  have hy_eq : ∀ ζ : Q, ∀ t ∈ Icc 0 T, fderiv ℝ (fun ϑ ↦ m ϑ t) θ ζ =
      D₀ ζ + ∫ s in 0..t, fderiv ℝ (fun ϑ ↦ F ϑ s) θ ζ := fun ζ t ht ↦ by
    have hsub : u' ×ˢ [[0, t]] ⊆ u' ×ˢ [[0, T]] := Set.prod_mono_right <| by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2
    have hm_t_diff : HasFDerivAt (fun ϑ ↦ m ϑ t)
        (D₀ + ∫ s in 0..t, fderiv ℝ (fun ϑ ↦ F ϑ s) θ) θ :=
      (hinit.add (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) hu'
        (hF_cd.mono hsub))).congr_of_eventuallyEq <|
          Filter.eventually_of_mem hu' fun ϑ hϑ ↦ hm_int ϑ hϑ t ht
    have hint_t : IntervalIntegrable (fun s ↦ fderiv ℝ (fun ϑ ↦ F ϑ s) θ) volume 0 t :=
      hF_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    rw [hm_t_diff.fderiv, add_apply, ContinuousLinearMap.intervalIntegral_apply hint_t ζ]
  refine ⟨hm_slice, hy_cont, fun ζ t ht ↦ ?_⟩
  have hcont_ζ : ContinuousOn (fun s ↦ fderiv ℝ (fun ϑ ↦ F ϑ s) θ ζ) (Icc 0 T) :=
    (ContinuousLinearMap.apply ℝ N ζ).continuous.comp_continuousOn hF_deriv_cont
  have hint_t : IntervalIntegrable (fun s ↦ fderiv ℝ (fun ϑ ↦ F ϑ s) θ ζ) volume 0 t :=
    (hcont_ζ.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le))
      |>.intervalIntegrable
  have hderiv_int := (hasDerivAt_const t (D₀ ζ)).add (intervalIntegral.integral_hasDerivAt_right
    hint_t ((hcont_ζ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hcont_ζ.continuousAt (Icc_mem_nhds ht.1 ht.2)))
  simp only [zero_add] at hderiv_int
  refine hderiv_int.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hy_eq ζ s (Ioo_subset_Icc_self hs)

omit [CompleteSpace P] in
/-- Sensitivity ODE (`y'(t) = D_m g(m(t), θ) y(t) + D_θ g(m(t), θ) ζ`, `y(0) = 0`)
rigorously derived from a `C¹` parameterized ODE solution `m(ϑ, t)` with fixed
initial condition `m(ϑ, 0) = m₀`. -/
theorem sensitivity_ode_of_contDiffOn {T : ℝ} (hT : 0 ≤ T)
    {g : M → P → M} {m : P → ℝ → M} {m₀ : M} {θ : P} {u : Set P} (hu : u ∈ 𝓝 θ)
    (hm0 : ∀ ϑ ∈ u, m ϑ 0 = m₀)
    (hm_ode : ∀ ϑ ∈ u, ∀ t ∈ Icc 0 T, HasDerivAt (m ϑ) (g (m ϑ t) ϑ) t)
    (hm_cd : ContDiffOn ℝ 1 (Function.uncurry m) (u ×ˢ [[0, T]]))
    (hg_cd : ContDiff ℝ 1 (Function.uncurry g)) (ζ : P) :
    fderiv ℝ (fun ϑ ↦ m ϑ 0) θ ζ = 0 ∧
      ContinuousOn (fun s ↦ fderiv ℝ (fun ϑ ↦ m ϑ s) θ ζ) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ fderiv ℝ (fun ϑ ↦ m ϑ s) θ ζ)
        (fderiv ℝ (fun x ↦ g x θ) (m θ t) (fderiv ℝ (fun ϑ ↦ m ϑ t) θ ζ) +
          fderiv ℝ (fun ϑ ↦ g (m θ t) ϑ) θ ζ) t := by
  obtain ⟨u', hu'_sub, hu'_open, hθ_mem⟩ := _root_.mem_nhds_iff.1 hu
  have hm_cd' := hm_cd.mono (Set.prod_mono_left hu'_sub)
  have hflow := flow_fderiv_integral_ode hT hu'_open hθ_mem (fun ϑ hϑ ↦ hm0 ϑ (hu'_sub hϑ))
    (hasFDerivAt_const m₀ θ) (fun ϑ hϑ ↦ hm_ode ϑ (hu'_sub hϑ)) hm_cd'
    (hg_cd.comp_contDiffOn (hm_cd'.prodMk contDiffOn_fst))
  have hy0 : fderiv ℝ (fun ϑ ↦ m ϑ 0) θ ζ = 0 := by
    rw [(Filter.eventuallyEq_of_mem hu hm0).fderiv_eq]; simp
  refine ⟨hy0, (ContinuousLinearMap.apply ℝ M ζ).continuous.comp_continuousOn hflow.2.1,
    fun t ht ↦ ?_⟩
  have hderiv := hflow.2.2 ζ t ht
  have hg_diff : DifferentiableAt ℝ (Function.uncurry g) (m θ t, θ) :=
    (hg_cd.differentiable one_ne_zero) _
  have hcomp : HasFDerivAt (fun ϑ ↦ g (m ϑ t) ϑ) ((fderiv ℝ (Function.uncurry g) (m θ t, θ)).comp
      ((fderiv ℝ (fun ϑ ↦ m ϑ t) θ).prod (.id ℝ P))) θ :=
    hg_diff.hasFDerivAt.comp (f := fun ϑ ↦ (m ϑ t, ϑ)) θ
      ((hflow.1 t (Ioo_subset_Icc_self ht)).hasFDerivAt.prodMk (hasFDerivAt_id θ))
  rwa [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, partial_fderiv_decompose hg_diff] at hderiv

/-- Abstract adjoint gradient formula (`thm:pmp`, `eq:grad-P`) given sensitivity derivative
`yOp` and integral differentiation under the integral sign. -/
theorem pmp_gradient_of_sensitivity {T : ℝ} (hT : 0 ≤ T)
    {m : P → ℝ → M} {θ : P} {pT : M} {r : M → P → ℝ}
    {Am : ℝ → M →L[ℝ] M} {Aθ : ℝ → P →L[ℝ] M} {gm_r : ℝ → M} {gθ_r : ℝ → P}
    {p : ℝ → M} {yOp : ℝ → P →L[ℝ] M}
    (hmT : HasFDerivAt (fun ϑ ↦ m ϑ T) (yOp T) θ) (hy0 : ∀ ζ : P, yOp 0 ζ = 0)
    (hy_cont : ∀ ζ : P, ContinuousOn (fun t ↦ yOp t ζ) (Icc 0 T))
    (hy_ode : ∀ ζ : P, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ yOp s ζ) (Am t (yOp t ζ) + Aθ t ζ) t)
    (hpT : p T = pT) (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_ode : ∀ t ∈ Ioo 0 T, HasDerivAt p (-(((Am t)†) (p t)) - gm_r t) t)
    (hr_int_fderiv : HasFDerivAt (fun ϑ ↦ ∫ t in 0..T, r (m ϑ t) ϑ)
      (∫ t in 0..T, ((InnerProductSpace.toDual ℝ M (gm_r t)).comp (yOp t) +
        InnerProductSpace.toDual ℝ P (gθ_r t))) θ)
    (hint_fderiv : IntervalIntegrable (fun t ↦ (InnerProductSpace.toDual ℝ M (gm_r t)).comp (yOp t)
      + InnerProductSpace.toDual ℝ P (gθ_r t)) volume 0 T)
    (hint_ibp : ∀ ζ : P, IntervalIntegrable
      (fun t ↦ -⟪gm_r t, yOp t ζ⟫_ℝ + ⟪((Aθ t)†) (p t), ζ⟫_ℝ) volume 0 T)
    (hint_r : ∀ ζ : P, IntervalIntegrable (fun t ↦ ⟪gm_r t, yOp t ζ⟫_ℝ + ⟪gθ_r t, ζ⟫_ℝ) volume 0 T)
    (hint_vec : IntervalIntegrable (fun t ↦ ((Aθ t)†) (p t) + gθ_r t) volume 0 T) :
    HasGradientAt (fun ϑ ↦ ⟪pT, m ϑ T⟫_ℝ + ∫ t in 0..T, r (m ϑ t) ϑ)
      (∫ t in 0..T, (((Aθ t)†) (p t) + gθ_r t)) θ := by
  have hterm : HasFDerivAt (fun ϑ ↦ ⟪pT, m ϑ T⟫_ℝ) ((innerSL ℝ pT).comp (yOp T)) θ :=
    (innerSL ℝ pT).hasFDerivAt.comp θ hmT
  rw [hasGradientAt_iff_hasFDerivAt]; refine (hterm.add hr_int_fderiv).congr_fderiv ?_; ext ζ
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply]
  rw [ContinuousLinearMap.intervalIntegral_apply hint_fderiv ζ]
  have hr_eval : (∫ t in 0..T, ((InnerProductSpace.toDual ℝ M (gm_r t)).comp (yOp t) +
      InnerProductSpace.toDual ℝ P (gθ_r t)) ζ) =
      ∫ t in 0..T, (⟪gm_r t, yOp t ζ⟫_ℝ + ⟪gθ_r t, ζ⟫_ℝ) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [InnerProductSpace.toDual_apply_apply]
  rw [hr_eval]
  exact adjoint_ibp_smooth_inner hT (hy0 ζ) (hy_cont ζ) (hy_ode ζ) hpT hp_cont hp_ode
    (hint_ibp ζ) (hint_r ζ) hint_vec

/-- Full smooth-running-loss optimal control gradient theorem (`thm:pmp`, `eq:grad-P`, `eq:ode-p`):
for `C¹` dynamics `g`, `C¹` running loss `r`, and `C¹` flow `m(ϑ, t)` solving
`m'(t) = g(m(t), ϑ)` with fixed initial state `m(ϑ, 0) = m₀`, if `p` solves the backward
adjoint ODE `p'(t) = -((D_m g(m θ t, θ))† (p t)) - ∇_m r(m θ t, θ)` with `p T = pT`, then
`HasGradientAt (fun ϑ ↦ ⟪pT, m ϑ T⟫_ℝ + ∫ t in 0..T, r (m ϑ t) ϑ)
  (∫ t in 0..T, ((D_θ g(m θ t, θ))† (p t) + ∇_θ r(m θ t, θ))) θ`. -/
theorem pmp_gradient_smooth {T : ℝ} (hT : 0 ≤ T)
    {g : M → P → M} {r : M → P → ℝ} {m : P → ℝ → M} {m₀ pT : M} {θ : P} {u : Set P}
    (hu : u ∈ 𝓝 θ) (hm0 : ∀ ϑ ∈ u, m ϑ 0 = m₀)
    (hm_ode : ∀ ϑ ∈ u, ∀ t ∈ Icc 0 T, HasDerivAt (m ϑ) (g (m ϑ t) ϑ) t)
    (hm_cd : ContDiffOn ℝ 1 (Function.uncurry m) (u ×ˢ [[0, T]]))
    (hg_cd : ContDiff ℝ 1 (Function.uncurry g)) (hr_cd : ContDiff ℝ 1 (Function.uncurry r))
    {p : ℝ → M} (hpT : p T = pT) (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_ode : ∀ t ∈ Ioo 0 T, HasDerivAt p (-(((fderiv ℝ (fun x ↦ g x θ) (m θ t))†) (p t)) -
      gradient (fun x ↦ r x θ) (m θ t)) t) :
    HasGradientAt (fun ϑ ↦ ⟪pT, m ϑ T⟫_ℝ + ∫ t in 0..T, r (m ϑ t) ϑ) (∫ t in 0..T,
      (((fderiv ℝ (fun ϑ ↦ g (m θ t) ϑ) θ)†) (p t) + gradient (fun ϑ ↦ r (m θ t) ϑ) θ)) θ := by
  obtain ⟨u', hu'_sub, hu'_open, hθ_mem⟩ := _root_.mem_nhds_iff.1 hu
  have hu' : u' ∈ 𝓝 θ := hu'_open.mem_nhds hθ_mem
  have hm_cd' := hm_cd.mono (Set.prod_mono_left hu'_sub)
  let yOp : ℝ → P →L[ℝ] M := fun t ↦ fderiv ℝ (fun ϑ ↦ m ϑ t) θ
  let Aθ : ℝ → P →L[ℝ] M := fun t ↦ fderiv ℝ (fun ϑ ↦ g (m θ t) ϑ) θ
  let gm_r : ℝ → M := fun t ↦ gradient (fun x ↦ r x θ) (m θ t)
  let gθ_r : ℝ → P := fun t ↦ gradient (fun ϑ ↦ r (m θ t) ϑ) θ
  have hm_slice : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (fun ϑ ↦ m ϑ t) θ := fun t ht ↦
    ((hm_cd'.comp (f := fun ϑ ↦ (ϑ, t)) (contDiffOn_id.prodMk contDiffOn_const)
      fun ϑ hϑ ↦ ⟨hϑ, uIcc_of_le hT ▸ ht⟩).differentiableOn one_ne_zero).differentiableAt hu'
  have hsens := fun ζ ↦ sensitivity_ode_of_contDiffOn hT hu hm0 hm_ode hm_cd hg_cd ζ
  have hm_θ_cont : ContinuousOn (fun t ↦ m θ t) (Icc 0 T) := by
    have hcd := hm_cd'.comp (f := fun t ↦ (θ, t)) (contDiffOn_const.prodMk contDiffOn_id)
      fun t ht ↦ ⟨hθ_mem, ht⟩
    rw [uIcc_of_le hT] at hcd; exact hcd.continuousOn
  let Rfun : P → ℝ → ℝ := fun ϑ t ↦ r (m ϑ t) ϑ
  have hr_comp_cd : ContDiffOn ℝ 1 (Function.uncurry Rfun) (u' ×ˢ [[0, T]]) :=
    hr_cd.comp_contDiffOn (hm_cd'.prodMk contDiffOn_fst)
  have hr_fderiv_eq : ∀ t ∈ Icc 0 T, fderiv ℝ (fun ϑ ↦ r (m ϑ t) ϑ) θ =
      (InnerProductSpace.toDual ℝ M (gm_r t)).comp (yOp t) +
        InnerProductSpace.toDual ℝ P (gθ_r t) := fun t ht ↦ by
    have hr_diff : DifferentiableAt ℝ (Function.uncurry r) (m θ t, θ) :=
      (hr_cd.differentiable one_ne_zero) _
    have hcomp : HasFDerivAt (fun ϑ ↦ r (m ϑ t) ϑ)
        ((fderiv ℝ (Function.uncurry r) (m θ t, θ)).comp ((yOp t).prod (.id ℝ P))) θ :=
      hr_diff.hasFDerivAt.comp (f := fun ϑ ↦ (m ϑ t, ϑ)) θ
        ((hm_slice t ht).hasFDerivAt.prodMk (hasFDerivAt_id θ))
    ext ζ; rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, add_apply, InnerProductSpace.toDual_apply_apply]
    rw [partial_fderiv_decompose hr_diff]
    have hx_diff : DifferentiableAt ℝ (fun x ↦ r x θ) (m θ t) :=
      (hr_diff.hasFDerivAt.comp (f := fun x ↦ (x, θ)) (m θ t)
        (hasFDerivAt_prodMk_left (m θ t) θ)).differentiableAt
    have hθ_diff : DifferentiableAt ℝ (fun ϑ ↦ r (m θ t) ϑ) θ :=
      (hr_diff.hasFDerivAt.comp (f := fun ϑ ↦ (m θ t, ϑ)) θ
        (hasFDerivAt_prodMk_right (m θ t) θ)).differentiableAt
    rw [hx_diff.hasGradientAt.hasFDerivAt.fderiv, hθ_diff.hasGradientAt.hasFDerivAt.fderiv]
    simp [gm_r, gθ_r]
  have hr_int_fderiv : HasFDerivAt (fun ϑ ↦ ∫ t in 0..T, r (m ϑ t) ϑ)
      (∫ t in 0..T, ((InnerProductSpace.toDual ℝ M (gm_r t)).comp (yOp t) +
        InnerProductSpace.toDual ℝ P (gθ_r t))) θ :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) hu' hr_comp_cd)
      |>.congr_fderiv (intervalIntegral.integral_congr fun t ht ↦
        hr_fderiv_eq t (uIcc_of_le hT ▸ ht))
  have hint_fderiv :
      IntervalIntegrable (fun t ↦ (InnerProductSpace.toDual ℝ M (gm_r t)).comp (yOp t) +
        InnerProductSpace.toDual ℝ P (gθ_r t)) volume 0 T := by
    have hr_fc : ContinuousOn (fun t ↦ fderiv ℝ (fun ϑ ↦ Rfun ϑ t) θ) [[0, T]] :=
      (hr_comp_cd.fderiv_left hu'_open (n := 0)).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hθ_mem, ht⟩
    exact hr_fc.intervalIntegrable.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc
      fun t ht ↦ hr_fderiv_eq t (Ioc_subset_Icc_self (uIoc_of_le hT ▸ ht)))
  have hgm_cont : ContinuousOn gm_r (Icc 0 T) := (InnerProductSpace.toDual ℝ M).symm.continuous
    |>.comp_continuousOn (continuousOn_partial_fderiv_left hr_cd hm_θ_cont)
  have hgθ_cont : ContinuousOn gθ_r (Icc 0 T) := (InnerProductSpace.toDual ℝ P).symm.continuous
    |>.comp_continuousOn (continuousOn_partial_fderiv_right hr_cd hm_θ_cont)
  have hAθ_adj_p_cont : ContinuousOn (fun t ↦ ((Aθ t)†) (p t)) (Icc 0 T) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (continuousOn_partial_fderiv_right hg_cd hm_θ_cont)).clm_apply hp_cont
  have hint_vec : IntervalIntegrable (fun t ↦ ((Aθ t)†) (p t) + gθ_r t) volume 0 T := by
    rw [← uIcc_of_le hT] at hAθ_adj_p_cont hgθ_cont
    exact (hAθ_adj_p_cont.add hgθ_cont).intervalIntegrable
  have hint_ibp : ∀ ζ : P, IntervalIntegrable
      (fun t ↦ -⟪gm_r t, yOp t ζ⟫_ℝ + ⟪((Aθ t)†) (p t), ζ⟫_ℝ) volume 0 T := fun ζ ↦ by
    have hc : ContinuousOn (fun t ↦ -⟪gm_r t, yOp t ζ⟫_ℝ + ⟪((Aθ t)†) (p t), ζ⟫_ℝ) (Icc 0 T) :=
      ((hgm_cont.inner (𝕜 := ℝ) (hsens ζ).2.1).neg).add
        (hAθ_adj_p_cont.inner (𝕜 := ℝ) continuousOn_const)
    rw [← uIcc_of_le hT] at hc; exact hc.intervalIntegrable
  have hint_r : ∀ ζ : P, IntervalIntegrable
      (fun t ↦ ⟪gm_r t, yOp t ζ⟫_ℝ + ⟪gθ_r t, ζ⟫_ℝ) volume 0 T := fun ζ ↦ by
    have hc : ContinuousOn (fun t ↦ ⟪gm_r t, yOp t ζ⟫_ℝ + ⟪gθ_r t, ζ⟫_ℝ) (Icc 0 T) :=
      (hgm_cont.inner (𝕜 := ℝ) (hsens ζ).2.1).add (hgθ_cont.inner (𝕜 := ℝ) continuousOn_const)
    rw [← uIcc_of_le hT] at hc; exact hc.intervalIntegrable
  exact pmp_gradient_of_sensitivity hT (hm_slice T ⟨hT, le_rfl⟩).hasFDerivAt
    (fun ζ ↦ (hsens ζ).1) (fun ζ ↦ (hsens ζ).2.1) (fun ζ ↦ (hsens ζ).2.2)
    hpT hp_cont hp_ode hr_int_fderiv hint_fderiv hint_ibp hint_r hint_vec

/-- Backward accumulator `q` (`eq:ode-ptheta`): if `q T = 0` and
`q'(t) = -((Aθ t)† (p t)) - gθ_r t` on `(0, T)`, then
`q 0 = ∫ t in 0..T, ((Aθ t)† (p t) + gθ_r t)`. -/
theorem backward_accumulator_eq_gradient {T : ℝ} (hT : 0 ≤ T)
    {Aθ : ℝ → P →L[ℝ] M} {gθ_r : ℝ → P} {p : ℝ → M} {q : ℝ → P}
    (hqT : q T = 0) (hq_cont : ContinuousOn q (Icc 0 T))
    (hq_ode : ∀ t ∈ Ioo 0 T, HasDerivAt q (-(((Aθ t)†) (p t)) - gθ_r t) t)
    (hint_vec : IntervalIntegrable (fun t ↦ ((Aθ t)†) (p t) + gθ_r t) volume 0 T) :
    q 0 = ∫ t in 0..T, (((Aθ t)†) (p t) + gθ_r t) := by
  have hint_neg : IntervalIntegrable (fun t ↦ -(((Aθ t)†) (p t)) - gθ_r t) volume 0 T :=
    hint_vec.neg.congr_ae (Filter.Eventually.of_forall fun t ↦ by simp [sub_eq_add_neg, add_comm])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hq_cont hq_ode hint_neg
  rw [hqT, zero_sub] at hftc
  have hneg : ∫ t in 0..T, (-(((Aθ t)†) (p t)) - gθ_r t) =
      -∫ t in 0..T, (((Aθ t)†) (p t) + gθ_r t) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun t _ ↦ by abel
  rw [hneg] at hftc; exact neg_inj.mp hftc.symm

/-- Backward-accumulator adjoint gradient (`eq:ode-ptheta`): combining `pmp_gradient_smooth`
with the backward parameter accumulator `q'(t) = -((D_θ g(m θ t, θ))† (p t)) - ∇_θ r(m θ t, θ)`
and `q T = 0` yields `HasGradientAt (fun ϑ ↦ ⟪pT, m ϑ T⟫_ℝ + ∫ t in 0..T, r (m ϑ t) ϑ) (q 0) θ`. -/
theorem pmp_backward_accumulator_gradient {T : ℝ} (hT : 0 ≤ T)
    {g : M → P → M} {r : M → P → ℝ} {m : P → ℝ → M} {m₀ pT : M} {θ : P} {u : Set P}
    (hu : u ∈ 𝓝 θ) (hm0 : ∀ ϑ ∈ u, m ϑ 0 = m₀)
    (hm_ode : ∀ ϑ ∈ u, ∀ t ∈ Icc 0 T, HasDerivAt (m ϑ) (g (m ϑ t) ϑ) t)
    (hm_cd : ContDiffOn ℝ 1 (Function.uncurry m) (u ×ˢ [[0, T]]))
    (hg_cd : ContDiff ℝ 1 (Function.uncurry g)) (hr_cd : ContDiff ℝ 1 (Function.uncurry r))
    {p : ℝ → M} (hpT : p T = pT) (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_ode : ∀ t ∈ Ioo 0 T, HasDerivAt p (-(((fderiv ℝ (fun x ↦ g x θ) (m θ t))†) (p t)) -
      gradient (fun x ↦ r x θ) (m θ t)) t)
    {q : ℝ → P} (hqT : q T = 0) (hq_cont : ContinuousOn q (Icc 0 T))
    (hq_ode : ∀ t ∈ Ioo 0 T, HasDerivAt q (-(((fderiv ℝ (fun ϑ ↦ g (m θ t) ϑ) θ)†) (p t)) -
      gradient (fun ϑ ↦ r (m θ t) ϑ) θ) t) :
    HasGradientAt (fun ϑ ↦ ⟪pT, m ϑ T⟫_ℝ + ∫ t in 0..T, r (m ϑ t) ϑ) (q 0) θ := by
  have hgrad := pmp_gradient_smooth hT hu hm0 hm_ode hm_cd hg_cd hr_cd hpT hp_cont hp_ode
  have hm_θ_cont : ContinuousOn (fun t ↦ m θ t) (Icc 0 T) := by
    have hcd := hm_cd.comp (f := fun t ↦ (θ, t)) (contDiffOn_const.prodMk contDiffOn_id)
      fun t ht ↦ ⟨mem_of_mem_nhds hu, ht⟩
    rw [uIcc_of_le hT] at hcd; exact hcd.continuousOn
  have hAθ_adj_p_cont : ContinuousOn
      (fun t ↦ ((fderiv ℝ (fun ϑ ↦ g (m θ t) ϑ) θ)†) (p t)) (Icc 0 T) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (continuousOn_partial_fderiv_right hg_cd hm_θ_cont)).clm_apply hp_cont
  have hgθ_cont : ContinuousOn (fun t ↦ gradient (fun ϑ ↦ r (m θ t) ϑ) θ) (Icc 0 T) :=
    (InnerProductSpace.toDual ℝ P).symm.continuous.comp_continuousOn
      (continuousOn_partial_fderiv_right hr_cd hm_θ_cont)
  have hint_vec : IntervalIntegrable (fun t ↦
      ((fderiv ℝ (fun ϑ ↦ g (m θ t) ϑ) θ)†) (p t) +
        gradient (fun ϑ ↦ r (m θ t) ϑ) θ) volume 0 T := by
    rw [← uIcc_of_le hT] at hAθ_adj_p_cont hgθ_cont
    exact (hAθ_adj_p_cont.add hgθ_cont).intervalIntegrable
  rwa [backward_accumulator_eq_gradient hT hqT hq_cont hq_ode hint_vec]

/-- First-order optimality condition (`thm:pmp`): at an unconstrained local minimizer `θstar`
of `ℓ`, any gradient integral `∫ t in 0..T, gradH t` vanishes (`∫ ∇_θ H = 0`). -/
theorem pmp_stationarity_of_isLocalMin {T : ℝ} {ℓ : P → ℝ} {θstar : P} {gradH : ℝ → P}
    (hmin : IsLocalMin ℓ θstar) (hgrad : HasGradientAt ℓ (∫ t in 0..T, gradH t) θstar) :
    ∫ t in 0..T, gradH t = 0 :=
  (InnerProductSpace.toDual ℝ P).injective
    (by simpa using hmin.hasFDerivAt_eq_zero hgrad.hasFDerivAt)

/-- Combined `thm:pmp` optimality condition for `pmp_gradient_smooth`: at a local minimizer
`θstar` of `ℓ`, `∫ t in 0..T, ((D_θ g)† (p t) + ∇_θ r) = 0`. -/
theorem pmp_optimal_hamiltonian_integral_eq_zero {T : ℝ} (hT : 0 ≤ T)
    {g : M → P → M} {r : M → P → ℝ} {m : P → ℝ → M} {m₀ pT : M} {θstar : P} {u : Set P}
    (hu : u ∈ 𝓝 θstar) (hm0 : ∀ ϑ ∈ u, m ϑ 0 = m₀)
    (hm_ode : ∀ ϑ ∈ u, ∀ t ∈ Icc 0 T, HasDerivAt (m ϑ) (g (m ϑ t) ϑ) t)
    (hm_cd : ContDiffOn ℝ 1 (Function.uncurry m) (u ×ˢ [[0, T]]))
    (hg_cd : ContDiff ℝ 1 (Function.uncurry g)) (hr_cd : ContDiff ℝ 1 (Function.uncurry r))
    {p : ℝ → M} (hpT : p T = pT) (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_ode : ∀ t ∈ Ioo 0 T, HasDerivAt p (-(((fderiv ℝ (fun x ↦ g x θstar)
      (m θstar t))†) (p t)) - gradient (fun x ↦ r x θstar) (m θstar t)) t)
    (hmin : IsLocalMin (fun ϑ ↦ ⟪pT, m ϑ T⟫_ℝ + ∫ t in 0..T, r (m ϑ t) ϑ) θstar) :
    ∫ t in 0..T, (((fderiv ℝ (fun ϑ ↦ g (m θstar t) ϑ) θstar)†) (p t) +
      gradient (fun ϑ ↦ r (m θstar t) ϑ) θstar) = 0 :=
  pmp_stationarity_of_isLocalMin hmin
    (pmp_gradient_smooth hT hu hm0 hm_ode hm_cd hg_cd hr_cd hpT hp_cont hp_ode)

/-- `thm:pmp` Hamiltonian integral stationarity `∫ t in 0..T, ∇_θ H(m*(t), p*(t); θ*) = 0`. -/
theorem pmp_optimal_hamiltonian_eq_zero {T : ℝ} (hT : 0 ≤ T)
    {g : M → P → M} {r : M → P → ℝ} {m : P → ℝ → M} {m₀ pT : M} {θstar : P} {u : Set P}
    (hu : u ∈ 𝓝 θstar) (hm0 : ∀ ϑ ∈ u, m ϑ 0 = m₀)
    (hm_ode : ∀ ϑ ∈ u, ∀ t ∈ Icc 0 T, HasDerivAt (m ϑ) (g (m ϑ t) ϑ) t)
    (hm_cd : ContDiffOn ℝ 1 (Function.uncurry m) (u ×ˢ [[0, T]]))
    (hg_cd : ContDiff ℝ 1 (Function.uncurry g)) (hr_cd : ContDiff ℝ 1 (Function.uncurry r))
    {p : ℝ → M} (hpT : p T = pT) (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_ode : ∀ t ∈ Ioo 0 T, HasDerivAt p (-(((fderiv ℝ (fun x ↦ g x θstar)
      (m θstar t))†) (p t)) - gradient (fun x ↦ r x θstar) (m θstar t)) t)
    (hmin : IsLocalMin (fun ϑ ↦ ⟪pT, m ϑ T⟫_ℝ + ∫ t in 0..T, r (m ϑ t) ϑ) θstar) :
    ∫ t in 0..T, gradient (fun ϑ ↦ controlHamiltonian g r (m θstar t) (p t) ϑ) θstar = 0 := by
  have hint := pmp_optimal_hamiltonian_integral_eq_zero hT hu hm0 hm_ode hm_cd hg_cd hr_cd
    hpT hp_cont hp_ode hmin
  have hgrad : ∀ t : ℝ, gradient (fun ϑ ↦ controlHamiltonian g r (m θstar t) (p t) ϑ) θstar =
      ((fderiv ℝ (fun ϑ ↦ g (m θstar t) ϑ) θstar)†) (p t) +
        gradient (fun ϑ ↦ r (m θstar t) ϑ) θstar := fun t ↦ by
    have hgθ : HasFDerivAt (fun ϑ ↦ g (m θstar t) ϑ)
        (fderiv ℝ (fun ϑ ↦ g (m θstar t) ϑ) θstar) θstar :=
      (((hg_cd.differentiable one_ne_zero) _).comp θstar
        (hasFDerivAt_prodMk_right (m θstar t) θstar).differentiableAt).hasFDerivAt
    have hrθ : HasGradientAt (fun ϑ ↦ r (m θstar t) ϑ)
        (gradient (fun ϑ ↦ r (m θstar t) ϑ) θstar) θstar :=
      (((hr_cd.differentiable one_ne_zero) _).comp θstar
        (hasFDerivAt_prodMk_right (m θstar t) θstar).differentiableAt).hasGradientAt
    exact (hasGradientAt_controlHamiltonian hgθ hrθ).gradient
  simp_rw [hgrad]; exact hint

private lemma fin_telescope_sub : ∀ {m : ℕ} (Φ : Fin (m + 1) → ℝ) (term : Fin m → ℝ),
    (∀ j : Fin m, Φ j.castSucc - Φ j.succ = term j) →
    Φ 0 - Φ (Fin.last m) = ∑ j : Fin m, term j
  | 0, Φ, _, _ => by simp
  | m + 1, Φ, term, hstep => by
    have ih := fin_telescope_sub (fun k : Fin (m + 1) ↦ Φ k.succ)
      (fun j : Fin m ↦ term j.succ) fun j ↦ hstep j.succ
    have h0 := hstep 0
    change Φ 0 - Φ (Fin.succ 0) = term 0 at h0
    change Φ (Fin.succ 0) - Φ (Fin.last (m + 1)) = ∑ j : Fin m, term j.succ at ih
    rw [Fin.sum_univ_succ]; linarith

/-- Piecewise Dirac jump integration-by-parts identity (`eq:back_p`, `eq:back_theta`, `alg:nmf`):
on sorted times `τ 0 < τ 1 < ... < τ (m+1)`, if `y` solves `y' = Am t (y t) + Aθ t ζ` with
`y (τ 0) = 0`, and on each segment `k : Fin (m + 1)` the backward adjoints `p_seg k`, `q_seg k`
solve `p' = -((Am t)† p)` and `q' = -((Aθ t)† p)` with jump updates `grad_m_φ j`, `grad_θ_φ j` at
interior times `τ j.succ.castSucc` and terminal values `(pT, 0)` at `τ (Fin.last (m + 1))`, then
`⟪q_seg 0 (τ 0), ζ⟫_ℝ = ⟪pT, y (τ (Fin.last (m + 1)))⟫_ℝ +
  ∑ j : Fin m, (⟪grad_m_φ j, y (τ j.succ.castSucc)⟫_ℝ + ⟪grad_θ_φ j, ζ⟫_ℝ)`. -/
theorem piecewise_adjoint_ibp {m : ℕ} (τ : Fin (m + 2) → ℝ) (hτ : StrictMono τ)
    {Am : ℝ → M →L[ℝ] M} {Aθ : ℝ → P →L[ℝ] M} {y : ℝ → M}
    {p_seg : Fin (m + 1) → ℝ → M} {q_seg : Fin (m + 1) → ℝ → P} {pT : M}
    {grad_m_φ : Fin m → M} {grad_θ_φ : Fin m → P} {ζ : P}
    (hy0 : y (τ 0) = 0) (hy_cont : ContinuousOn y (Icc (τ 0) (τ (Fin.last (m + 1)))))
    (hy_ode : ∀ t ∈ Ioo (τ 0) (τ (Fin.last (m + 1))), HasDerivAt y (Am t (y t) + Aθ t ζ) t)
    (hp_cont : ∀ k : Fin (m + 1), ContinuousOn (p_seg k) (Icc (τ k.castSucc) (τ k.succ)))
    (hq_cont : ∀ k : Fin (m + 1), ContinuousOn (q_seg k) (Icc (τ k.castSucc) (τ k.succ)))
    (hp_ode : ∀ k : Fin (m + 1), ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
      HasDerivAt (p_seg k) (-(((Am t)†) (p_seg k t))) t)
    (hq_ode : ∀ k : Fin (m + 1), ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
      HasDerivAt (q_seg k) (-(((Aθ t)†) (p_seg k t))) t)
    (hpT : p_seg (Fin.last m) (τ (Fin.last (m + 1))) = pT)
    (hqT : q_seg (Fin.last m) (τ (Fin.last (m + 1))) = 0)
    (hp_jump : ∀ j : Fin m,
      p_seg j.castSucc (τ j.succ.castSucc) = p_seg j.succ (τ j.succ.castSucc) + grad_m_φ j)
    (hq_jump : ∀ j : Fin m,
      q_seg j.castSucc (τ j.succ.castSucc) = q_seg j.succ (τ j.succ.castSucc) + grad_θ_φ j) :
    ⟪q_seg 0 (τ 0), ζ⟫_ℝ = ⟪pT, y (τ (Fin.last (m + 1)))⟫_ℝ +
      ∑ j : Fin m, (⟪grad_m_φ j, y (τ j.succ.castSucc)⟫_ℝ + ⟪grad_θ_φ j, ζ⟫_ℝ) := by
  have hseg_const : ∀ k : Fin (m + 1),
      ⟪p_seg k (τ k.succ), y (τ k.succ)⟫_ℝ + ⟪q_seg k (τ k.succ), ζ⟫_ℝ =
        ⟪p_seg k (τ k.castSucc), y (τ k.castSucc)⟫_ℝ + ⟪q_seg k (τ k.castSucc), ζ⟫_ℝ := fun k ↦ by
    have hcont : ContinuousOn (fun t ↦ ⟪p_seg k t, y t⟫_ℝ + ⟪q_seg k t, ζ⟫_ℝ)
        (Icc (τ k.castSucc) (τ k.succ)) :=
      ((hp_cont k).inner (hy_cont.mono (Icc_subset_Icc (hτ.monotone (Fin.zero_le _))
        (hτ.monotone (Fin.le_last _))))).add ((hq_cont k).inner continuousOn_const)
    have hderiv : ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
        HasDerivAt (fun s ↦ ⟪p_seg k s, y s⟫_ℝ + ⟪q_seg k s, ζ⟫_ℝ) 0 t := fun t ht ↦ by
      have ht_all := Ioo_subset_Ioo (hτ.monotone (Fin.zero_le _)) (hτ.monotone (Fin.le_last _)) ht
      convert ((hp_ode k t ht).inner ℝ (hy_ode t ht_all)).add
        ((hq_ode k t ht).inner ℝ (hasDerivAt_const t ζ)) using 1
      simp only [inner_add_right, inner_neg_left, inner_zero_right,
        ContinuousLinearMap.adjoint_inner_left]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (hτ k.castSucc_lt_succ).le hcont hderiv IntervalIntegrable.zero
    rw [intervalIntegral.integral_zero] at hftc; exact eq_of_sub_eq_zero hftc.symm
  let Φ : Fin (m + 1) → ℝ := fun k ↦
    ⟪p_seg k (τ k.castSucc), y (τ k.castSucc)⟫_ℝ + ⟪q_seg k (τ k.castSucc), ζ⟫_ℝ
  have hstep : ∀ j : Fin m, Φ j.castSucc - Φ j.succ =
      ⟪grad_m_φ j, y (τ j.succ.castSucc)⟫_ℝ + ⟪grad_θ_φ j, ζ⟫_ℝ := fun j ↦ by
    have hs := (hseg_const j.castSucc).symm
    change Φ j.castSucc = ⟪p_seg j.castSucc (τ j.castSucc.succ), y (τ j.castSucc.succ)⟫_ℝ +
      ⟪q_seg j.castSucc (τ j.castSucc.succ), ζ⟫_ℝ at hs
    have hidx : j.castSucc.succ = j.succ.castSucc := rfl
    rw [hs, hidx, hp_jump j, hq_jump j]; simp only [Φ, inner_add_left]; ring
  have htel := fin_telescope_sub Φ _ hstep
  have hlast : Φ (Fin.last m) = ⟪pT, y (τ (Fin.last (m + 1)))⟫_ℝ := by
    have hs := (hseg_const (Fin.last m)).symm
    have hidx : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rwa [hidx, hpT, hqT, inner_zero_left, add_zero] at hs
  have h0 : Φ 0 = ⟪q_seg 0 (τ 0), ζ⟫_ℝ := by simp [Φ, hy0, inner_zero_right]
  linarith

/-- Piecewise Dirac jump-time optimal control gradient (`eq:back_p`, `eq:back_theta`, `alg:nmf`):
given interior jump losses `φ k : M → P → ℝ` at sorted jump times `τ k.succ.castSucc`,
the negative log-likelihood loss `ℓ ϑ = ⟪pT, m ϑ T⟫_ℝ + ∑ k, φ k (m ϑ (τ k.succ.castSucc)) ϑ`
has gradient `q_seg 0 0` at `θ`. -/
theorem piecewise_adjoint_gradient {m : ℕ} (τ : Fin (m + 2) → ℝ) (hτ : StrictMono τ)
    (hτ0 : τ 0 = 0) {T : ℝ} (hτT : τ (Fin.last (m + 1)) = T)
    {traj : P → ℝ → M} {θ : P} {pT : M} {φ : Fin m → M → P → ℝ}
    {Am : ℝ → M →L[ℝ] M} {Aθ : ℝ → P →L[ℝ] M} {yOp : ℝ → P →L[ℝ] M}
    {p_seg : Fin (m + 1) → ℝ → M} {q_seg : Fin (m + 1) → ℝ → P}
    {grad_m_φ : Fin m → M} {grad_θ_φ : Fin m → P}
    (hmT : HasFDerivAt (fun ϑ ↦ traj ϑ T) (yOp T) θ)
    (hm_jump : ∀ j : Fin m,
      HasFDerivAt (fun ϑ ↦ traj ϑ (τ j.succ.castSucc)) (yOp (τ j.succ.castSucc)) θ)
    (hφ_m : ∀ j : Fin m, HasGradientAt (fun x ↦ φ j x θ) (grad_m_φ j) (traj θ (τ j.succ.castSucc)))
    (hφ_θ : ∀ j : Fin m, HasGradientAt (fun ϑ ↦ φ j (traj θ (τ j.succ.castSucc)) ϑ) (grad_θ_φ j) θ)
    (hφ_diff : ∀ j : Fin m,
      DifferentiableAt ℝ (Function.uncurry (φ j)) (traj θ (τ j.succ.castSucc), θ))
    (hy0 : ∀ ζ : P, yOp 0 ζ = 0) (hy_cont : ∀ ζ : P, ContinuousOn (fun t ↦ yOp t ζ) (Icc 0 T))
    (hy_ode : ∀ ζ : P, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ yOp s ζ) (Am t (yOp t ζ) + Aθ t ζ) t)
    (hp_cont : ∀ k : Fin (m + 1), ContinuousOn (p_seg k) (Icc (τ k.castSucc) (τ k.succ)))
    (hq_cont : ∀ k : Fin (m + 1), ContinuousOn (q_seg k) (Icc (τ k.castSucc) (τ k.succ)))
    (hp_ode : ∀ k : Fin (m + 1), ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
      HasDerivAt (p_seg k) (-(((Am t)†) (p_seg k t))) t)
    (hq_ode : ∀ k : Fin (m + 1), ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
      HasDerivAt (q_seg k) (-(((Aθ t)†) (p_seg k t))) t)
    (hpT : p_seg (Fin.last m) T = pT) (hqT : q_seg (Fin.last m) T = 0)
    (hp_jump : ∀ j : Fin m,
      p_seg j.castSucc (τ j.succ.castSucc) = p_seg j.succ (τ j.succ.castSucc) + grad_m_φ j)
    (hq_jump : ∀ j : Fin m,
      q_seg j.castSucc (τ j.succ.castSucc) = q_seg j.succ (τ j.succ.castSucc) + grad_θ_φ j) :
    HasGradientAt (fun ϑ ↦ ⟪pT, traj ϑ T⟫_ℝ + ∑ j : Fin m, φ j (traj ϑ (τ j.succ.castSucc)) ϑ)
      (q_seg 0 0) θ := by
  have hterm : HasFDerivAt (fun ϑ ↦ ⟪pT, traj ϑ T⟫_ℝ) ((innerSL ℝ pT).comp (yOp T)) θ :=
    (innerSL ℝ pT).hasFDerivAt.comp θ hmT
  have hjump_fderiv : ∀ j : Fin m, HasFDerivAt (fun ϑ ↦ φ j (traj ϑ (τ j.succ.castSucc)) ϑ)
      ((InnerProductSpace.toDual ℝ M (grad_m_φ j)).comp (yOp (τ j.succ.castSucc)) +
        InnerProductSpace.toDual ℝ P (grad_θ_φ j)) θ := fun j ↦ by
    have hcomp : HasFDerivAt (fun ϑ ↦ φ j (traj ϑ (τ j.succ.castSucc)) ϑ)
        ((fderiv ℝ (Function.uncurry (φ j)) (traj θ (τ j.succ.castSucc), θ)).comp
          ((yOp (τ j.succ.castSucc)).prod (.id ℝ P))) θ :=
      (hφ_diff j).hasFDerivAt.comp (f := fun ϑ ↦ (traj ϑ (τ j.succ.castSucc), ϑ)) θ
        ((hm_jump j).prodMk (hasFDerivAt_id θ))
    refine hcomp.congr_fderiv ?_; ext ζ
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      partial_fderiv_decompose (hφ_diff j),
      ← (hφ_m j).hasFDerivAt.fderiv, ← (hφ_θ j).hasFDerivAt.fderiv]
  have hsum : HasFDerivAt (fun ϑ ↦ ∑ j : Fin m, φ j (traj ϑ (τ j.succ.castSucc)) ϑ)
      (∑ j : Fin m, ((InnerProductSpace.toDual ℝ M (grad_m_φ j)).comp (yOp (τ j.succ.castSucc)) +
        InnerProductSpace.toDual ℝ P (grad_θ_φ j))) θ :=
    (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hjump_fderiv j).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ϑ ↦ by simp)
  have htot : HasFDerivAt
      (fun ϑ ↦ ⟪pT, traj ϑ T⟫_ℝ + ∑ j : Fin m, φ j (traj ϑ (τ j.succ.castSucc)) ϑ)
      (((innerSL ℝ pT).comp (yOp T)) + ∑ j : Fin m,
        ((InnerProductSpace.toDual ℝ M (grad_m_φ j)).comp (yOp (τ j.succ.castSucc)) +
          InnerProductSpace.toDual ℝ P (grad_θ_φ j))) θ := hterm.add hsum
  rw [hasGradientAt_iff_hasFDerivAt]; refine htot.congr_fderiv ?_; ext ζ
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    sum_apply, InnerProductSpace.toDual_apply_apply]
  have hibp := piecewise_adjoint_ibp τ hτ (Am := Am) (Aθ := Aθ) (y := fun t ↦ yOp t ζ)
    (p_seg := p_seg) (q_seg := q_seg) (pT := pT) (grad_m_φ := grad_m_φ)
    (grad_θ_φ := grad_θ_φ) (ζ := ζ) (by rw [hτ0]; exact hy0 ζ)
    (by rw [hτ0, hτT]; exact hy_cont ζ) (by rw [hτ0, hτT]; exact hy_ode ζ)
    hp_cont hq_cont hp_ode hq_ode (by rw [hτT]; exact hpT) (by rw [hτT]; exact hqT)
    hp_jump hq_jump
  rw [hτ0, hτT] at hibp; exact hibp.symm

/-- Piecewise Dirac jump-time gradient including the `t^{(0)} = 0` term (`eq:rl`, `alg:nmf`):
when an extra jump term `φ₀ (traj ϑ 0) ϑ` is included at `t = 0` (with `traj ϑ 0 = m₀` fixed),
the final `i = 1` update `q_out = q_seg 0 0 + grad_θ_φ₀` equals the exact gradient. -/
theorem piecewise_adjoint_gradient_with_init {m : ℕ} (τ : Fin (m + 2) → ℝ) (hτ : StrictMono τ)
    (hτ0 : τ 0 = 0) {T : ℝ} (hτT : τ (Fin.last (m + 1)) = T) {traj : P → ℝ → M} {m₀ : M}
    {θ : P} {pT : M} {φ₀ : M → P → ℝ} {φ : Fin m → M → P → ℝ}
    {Am : ℝ → M →L[ℝ] M} {Aθ : ℝ → P →L[ℝ] M} {yOp : ℝ → P →L[ℝ] M}
    {p_seg : Fin (m + 1) → ℝ → M} {q_seg : Fin (m + 1) → ℝ → P}
    {grad_m_φ : Fin m → M} {grad_θ_φ : Fin m → P} {grad_θ_φ₀ : P}
    (hm0 : ∀ ϑ, traj ϑ 0 = m₀) (hφ₀ : HasGradientAt (fun ϑ ↦ φ₀ m₀ ϑ) grad_θ_φ₀ θ)
    (hmT : HasFDerivAt (fun ϑ ↦ traj ϑ T) (yOp T) θ)
    (hm_jump : ∀ j : Fin m,
      HasFDerivAt (fun ϑ ↦ traj ϑ (τ j.succ.castSucc)) (yOp (τ j.succ.castSucc)) θ)
    (hφ_m : ∀ j : Fin m, HasGradientAt (fun x ↦ φ j x θ) (grad_m_φ j) (traj θ (τ j.succ.castSucc)))
    (hφ_θ : ∀ j : Fin m, HasGradientAt (fun ϑ ↦ φ j (traj θ (τ j.succ.castSucc)) ϑ) (grad_θ_φ j) θ)
    (hφ_diff : ∀ j : Fin m,
      DifferentiableAt ℝ (Function.uncurry (φ j)) (traj θ (τ j.succ.castSucc), θ))
    (hy0 : ∀ ζ : P, yOp 0 ζ = 0) (hy_cont : ∀ ζ : P, ContinuousOn (fun t ↦ yOp t ζ) (Icc 0 T))
    (hy_ode : ∀ ζ : P, ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ yOp s ζ) (Am t (yOp t ζ) + Aθ t ζ) t)
    (hp_cont : ∀ k : Fin (m + 1), ContinuousOn (p_seg k) (Icc (τ k.castSucc) (τ k.succ)))
    (hq_cont : ∀ k : Fin (m + 1), ContinuousOn (q_seg k) (Icc (τ k.castSucc) (τ k.succ)))
    (hp_ode : ∀ k : Fin (m + 1), ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
      HasDerivAt (p_seg k) (-(((Am t)†) (p_seg k t))) t)
    (hq_ode : ∀ k : Fin (m + 1), ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
      HasDerivAt (q_seg k) (-(((Aθ t)†) (p_seg k t))) t)
    (hpT : p_seg (Fin.last m) T = pT) (hqT : q_seg (Fin.last m) T = 0)
    (hp_jump : ∀ j : Fin m,
      p_seg j.castSucc (τ j.succ.castSucc) = p_seg j.succ (τ j.succ.castSucc) + grad_m_φ j)
    (hq_jump : ∀ j : Fin m,
      q_seg j.castSucc (τ j.succ.castSucc) = q_seg j.succ (τ j.succ.castSucc) + grad_θ_φ j) :
    HasGradientAt (fun ϑ ↦
      ⟪pT, traj ϑ T⟫_ℝ + φ₀ (traj ϑ 0) ϑ + ∑ j : Fin m, φ j (traj ϑ (τ j.succ.castSucc)) ϑ)
      (q_seg 0 0 + grad_θ_φ₀) θ := by
  have hmain := piecewise_adjoint_gradient τ hτ hτ0 hτT hmT hm_jump hφ_m hφ_θ hφ_diff
    hy0 hy_cont hy_ode hp_cont hq_cont hp_ode hq_ode hpT hqT hp_jump hq_jump
  have h0 : HasFDerivAt (fun ϑ ↦ φ₀ (traj ϑ 0) ϑ) (InnerProductSpace.toDual ℝ P grad_θ_φ₀) θ := by
    simp_rw [hm0]; exact hφ₀.hasFDerivAt
  have hsum : HasGradientAt (fun ϑ ↦ (⟪pT, traj ϑ T⟫_ℝ +
      ∑ j : Fin m, φ j (traj ϑ (τ j.succ.castSucc)) ϑ) + φ₀ (traj ϑ 0) ϑ)
      (q_seg 0 0 + grad_θ_φ₀) θ :=
    hasGradientAt_iff_hasFDerivAt.mpr ((hmain.hasFDerivAt.add h0).congr_fderiv (by simp [map_add]))
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ϑ ↦ by ring)

/-- Smooth-flow piecewise Dirac jump-time gradient (`eq:back_p`, `eq:back_theta`, `alg:nmf`):
derives the sensitivity operator `t ↦ fderiv ℝ (fun ϑ ↦ traj ϑ t) θ` and Jacobians `D_m g`, `D_θ g`
directly from the `C¹` parameterized ODE `traj'(t) = g(traj(t), ϑ)` with fixed initial state
`traj ϑ 0 = m₀`, eliminating free sensitivity/Jacobian parameters. -/
theorem piecewise_adjoint_gradient_smooth_flow {m : ℕ} (τ : Fin (m + 2) → ℝ) (hτ : StrictMono τ)
    (hτ0 : τ 0 = 0) {T : ℝ} (hτT : τ (Fin.last (m + 1)) = T)
    {g : M → P → M} {traj : P → ℝ → M} {m₀ pT : M} {θ : P} {u : Set P}
    {φ : Fin m → M → P → ℝ} {p_seg : Fin (m + 1) → ℝ → M} {q_seg : Fin (m + 1) → ℝ → P}
    {grad_m_φ : Fin m → M} {grad_θ_φ : Fin m → P}
    (hu : u ∈ 𝓝 θ) (hm0 : ∀ ϑ ∈ u, traj ϑ 0 = m₀)
    (hm_ode : ∀ ϑ ∈ u, ∀ t ∈ Icc 0 T, HasDerivAt (traj ϑ) (g (traj ϑ t) ϑ) t)
    (hm_cd : ContDiffOn ℝ 1 (Function.uncurry traj) (u ×ˢ [[0, T]]))
    (hg_cd : ContDiff ℝ 1 (Function.uncurry g))
    (hφ_m : ∀ j : Fin m, HasGradientAt (fun x ↦ φ j x θ) (grad_m_φ j) (traj θ (τ j.succ.castSucc)))
    (hφ_θ : ∀ j : Fin m, HasGradientAt (fun ϑ ↦ φ j (traj θ (τ j.succ.castSucc)) ϑ) (grad_θ_φ j) θ)
    (hφ_diff : ∀ j : Fin m,
      DifferentiableAt ℝ (Function.uncurry (φ j)) (traj θ (τ j.succ.castSucc), θ))
    (hp_cont : ∀ k : Fin (m + 1), ContinuousOn (p_seg k) (Icc (τ k.castSucc) (τ k.succ)))
    (hq_cont : ∀ k : Fin (m + 1), ContinuousOn (q_seg k) (Icc (τ k.castSucc) (τ k.succ)))
    (hp_ode : ∀ k : Fin (m + 1), ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
      HasDerivAt (p_seg k) (-(((fderiv ℝ (fun x ↦ g x θ) (traj θ t))†) (p_seg k t))) t)
    (hq_ode : ∀ k : Fin (m + 1), ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
      HasDerivAt (q_seg k) (-(((fderiv ℝ (fun ϑ ↦ g (traj θ t) ϑ) θ)†) (p_seg k t))) t)
    (hpT : p_seg (Fin.last m) T = pT) (hqT : q_seg (Fin.last m) T = 0)
    (hp_jump : ∀ j : Fin m,
      p_seg j.castSucc (τ j.succ.castSucc) = p_seg j.succ (τ j.succ.castSucc) + grad_m_φ j)
    (hq_jump : ∀ j : Fin m,
      q_seg j.castSucc (τ j.succ.castSucc) = q_seg j.succ (τ j.succ.castSucc) + grad_θ_φ j) :
    HasGradientAt (fun ϑ ↦ ⟪pT, traj ϑ T⟫_ℝ + ∑ j : Fin m, φ j (traj ϑ (τ j.succ.castSucc)) ϑ)
      (q_seg 0 0) θ := by
  have hT : 0 ≤ T := by
    rw [← hτ0, ← hτT]; exact hτ.monotone (Fin.zero_le _)
  obtain ⟨u', hu'_sub, hu'_open, hθ_mem⟩ := _root_.mem_nhds_iff.1 hu
  have hu' : u' ∈ 𝓝 θ := hu'_open.mem_nhds hθ_mem
  have hm_cd' := hm_cd.mono (Set.prod_mono_left hu'_sub)
  have hm_slice : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ (fun ϑ ↦ traj ϑ t) θ := fun t ht ↦
    ((hm_cd'.comp (f := fun ϑ ↦ (ϑ, t)) (contDiffOn_id.prodMk contDiffOn_const)
      fun ϑ hϑ ↦ ⟨hϑ, uIcc_of_le hT ▸ ht⟩).differentiableOn one_ne_zero).differentiableAt hu'
  have hsens := fun ζ ↦ sensitivity_ode_of_contDiffOn hT hu hm0 hm_ode hm_cd hg_cd ζ
  refine piecewise_adjoint_gradient τ hτ hτ0 hτT
    (yOp := fun t ↦ fderiv ℝ (fun ϑ ↦ traj ϑ t) θ)
    (Am := fun t ↦ fderiv ℝ (fun x ↦ g x θ) (traj θ t))
    (Aθ := fun t ↦ fderiv ℝ (fun ϑ ↦ g (traj θ t) ϑ) θ)
    (hm_slice T ⟨hT, le_rfl⟩).hasFDerivAt
    (fun j ↦ (hm_slice (τ j.succ.castSucc)
      ⟨hτ0 ▸ hτ.monotone (Fin.zero_le _), hτT ▸ hτ.monotone (Fin.le_last _)⟩).hasFDerivAt)
    hφ_m hφ_θ hφ_diff
    (fun ζ ↦ (hsens ζ).1) (fun ζ ↦ (hsens ζ).2.1) (fun ζ ↦ (hsens ζ).2.2)
    hp_cont hq_cont hp_ode hq_ode hpT hqT hp_jump hq_jump

/-- Gradient of a negative log-intensity jump term `x ↦ -Real.log (c (f x))` for a continuous
linear coordinate functional `c : M →L[ℝ] ℝ` with `0 < c (f x₀)`. -/
theorem hasGradientAt_negLogCoord {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X]
    {f : X → M} {Df : X →L[ℝ] M} {c : M →L[ℝ] ℝ} {x₀ : X}
    (hf : HasFDerivAt f Df x₀) (hpos : 0 < c (f x₀)) :
    HasGradientAt (fun x ↦ -Real.log (c (f x))) (-(c (f x₀))⁻¹ • ((Df†) ((c†) 1))) x₀ := by
  have hcomp := (Real.hasDerivAt_log hpos.ne').neg.comp_hasFDerivAt x₀ (c.hasFDerivAt.comp x₀ hf)
  rw [hasGradientAt_iff_hasFDerivAt]; refine hcomp.congr_fderiv ?_; ext ζ
  simp only [smul_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    inner_smul_left]
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
  simp [smul_eq_mul]

end OptimalControl

section NMFInstantiation

/-- Canonical Hilbert state space `NMFState V = WithLp 2 (EuclideanSpace ℝ V × EuclideanSpace ℝ V)`
for coupled NMF state-memory dynamics `(x, h)`. -/
abbrev NMFState (V : Type*) :=
  WithLp 2 (EuclideanSpace ℝ V × EuclideanSpace ℝ V)

/-- Terminal co-state `p(T) = [1; 0]` in `NMFState V` (`eq:ode-p`). -/
noncomputable def nmfTerminalCostate (V : Type*) : NMFState V :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)), 0)

lemma nmfTerminalCostate_def (V : Type*) : nmfTerminalCostate V =
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)), 0) := by unfold nmfTerminalCostate; rfl

@[simp]
lemma nmfTerminalCostate_fst {V : Type*} (i : V) : (nmfTerminalCostate V).fst i = 1 := by
  unfold nmfTerminalCostate; rfl

@[simp]
lemma nmfTerminalCostate_snd {V : Type*} : (nmfTerminalCostate V).snd = 0 := by
  unfold nmfTerminalCostate; rfl

/-- Continuous linear functional projecting the `x`-part of `NMFState V` onto node `i : V`. -/
noncomputable def nmfXCoord (V : Type*) (i : V) : NMFState V →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : V ↦ ℝ) i).comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V))

lemma nmfXCoord_def (V : Type*) (i : V) : nmfXCoord V i =
    (PiLp.proj 2 (fun _ : V ↦ ℝ) i).comp
      (WithLp.fstL 2 ℝ (EuclideanSpace ℝ V) (EuclideanSpace ℝ V)) := by unfold nmfXCoord; rfl

@[simp]
lemma nmfXCoord_apply {V : Type*} (i : V) (m : NMFState V) : nmfXCoord V i m = m.fst i := by
  unfold nmfXCoord; rfl

variable {V Θ : Type*} [Fintype V]

/-- Coupled NMF dynamics `g((x, h); θ)` (`eq:g`) lifted to the Hilbert space `NMFState V`
directly via `Defs.nmfVectorField`. -/
noncomputable def nmfFieldHilbert (eps : (V → ℝ) → (V → ℝ) → Θ → (V → ℝ))
    (A B C : Matrix V V ℝ) (eta : Θ) (m : NMFState V) : NMFState V :=
  let raw := nmfVectorField eps A B C eta (m.fst.ofLp, m.snd.ofLp)
  WithLp.toLp 2 (WithLp.toLp 2 raw.1, WithLp.toLp 2 raw.2)

lemma nmfFieldHilbert_def (eps : (V → ℝ) → (V → ℝ) → Θ → (V → ℝ))
    (A B C : Matrix V V ℝ) (eta : Θ) (m : NMFState V) : nmfFieldHilbert eps A B C eta m =
      let raw := nmfVectorField eps A B C eta (m.fst.ofLp, m.snd.ofLp)
      WithLp.toLp 2 (WithLp.toLp 2 raw.1, WithLp.toLp 2 raw.2) := by unfold nmfFieldHilbert; rfl

@[simp]
lemma nmfFieldHilbert_fst (eps : (V → ℝ) → (V → ℝ) → Θ → (V → ℝ))
    (A B C : Matrix V V ℝ) (eta : Θ) (m : NMFState V) (i : V) :
    (nmfFieldHilbert eps A B C eta m).fst i =
      meanFieldDrift A m.fst.ofLp i + eps m.fst.ofLp m.snd.ofLp eta i := by
  unfold nmfFieldHilbert
  simp [nmfVectorField_fst]

@[simp]
lemma nmfFieldHilbert_snd (eps : (V → ℝ) → (V → ℝ) → Θ → (V → ℝ))
    (A B C : Matrix V V ℝ) (eta : Θ) (m : NMFState V) : (nmfFieldHilbert eps A B C eta m).snd =
      WithLp.toLp 2 (B.mulVec m.fst.ofLp - C.mulVec m.snd.ofLp) := by
  unfold nmfFieldHilbert
  simp [nmfVectorField_snd]

lemma inner_nmfTerminalCostate_left (m : NMFState V) :
    ⟪nmfTerminalCostate V, m⟫_ℝ = ∑ i : V, m.fst i := by
  rw [WithLp.prod_inner_apply]; simp [PiLp.inner_apply, mul_one]

@[simp]
lemma adjoint_nmfXCoord_one [DecidableEq V] (i : V) :
    ((nmfXCoord V i)†) (1 : ℝ) = WithLp.toLp 2 (EuclideanSpace.single i (1 : ℝ), 0) := by
  refine ext_inner_right ℝ fun m ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply]
  simp [EuclideanSpace.inner_single_left]

/-- Concrete NMF optimal control gradient theorem with Dirac negative log-likelihood jump
updates at sorted infection times (`thm:pmp`, `eq:rl`, `eq:back_p`, `eq:back_theta`, `alg:nmf`),
deriving all sensitivity operators and Jacobians directly from the `C¹` NMF ODE flow. -/
theorem nmf_pmp_gradient_jump {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [CompleteSpace P] {m : ℕ} (τ : Fin (m + 2) → ℝ) (hτ : StrictMono τ) (hτ0 : τ 0 = 0)
    {T : ℝ} (hτT : τ (Fin.last (m + 1)) = T) {g : NMFState V → P → NMFState V}
    {idx : Fin m → V} {traj : P → ℝ → NMFState V} {m₀ : NMFState V} {θ : P} {u : Set P}
    {p_seg : Fin (m + 1) → ℝ → NMFState V} {q_seg : Fin (m + 1) → ℝ → P}
    (hu : u ∈ 𝓝 θ) (hm0 : ∀ ϑ ∈ u, traj ϑ 0 = m₀)
    (hm_ode : ∀ ϑ ∈ u, ∀ t ∈ Icc 0 T, HasDerivAt (traj ϑ) (g (traj ϑ t) ϑ) t)
    (hm_cd : ContDiffOn ℝ 1 (Function.uncurry traj) (u ×ˢ [[0, T]]))
    (hg_cd : ContDiff ℝ 1 (Function.uncurry g))
    (hg_pos : ∀ j : Fin m, 0 < (g (traj θ (τ j.succ.castSucc)) θ).fst (idx j))
    (hp_cont : ∀ k : Fin (m + 1), ContinuousOn (p_seg k) (Icc (τ k.castSucc) (τ k.succ)))
    (hq_cont : ∀ k : Fin (m + 1), ContinuousOn (q_seg k) (Icc (τ k.castSucc) (τ k.succ)))
    (hp_ode : ∀ k : Fin (m + 1), ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
      HasDerivAt (p_seg k) (-(((fderiv ℝ (fun x ↦ g x θ) (traj θ t))†) (p_seg k t))) t)
    (hq_ode : ∀ k : Fin (m + 1), ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
      HasDerivAt (q_seg k) (-(((fderiv ℝ (fun ϑ ↦ g (traj θ t) ϑ) θ)†) (p_seg k t))) t)
    (hpT : p_seg (Fin.last m) T = nmfTerminalCostate V) (hqT : q_seg (Fin.last m) T = 0)
    (hp_jump : ∀ j : Fin m,
      p_seg j.castSucc (τ j.succ.castSucc) = p_seg j.succ (τ j.succ.castSucc) +
        (-((g (traj θ (τ j.succ.castSucc)) θ).fst (idx j))⁻¹ •
          (((fderiv ℝ (fun x ↦ g x θ) (traj θ (τ j.succ.castSucc)))†)
            (((nmfXCoord V (idx j))†) 1))))
    (hq_jump : ∀ j : Fin m,
      q_seg j.castSucc (τ j.succ.castSucc) = q_seg j.succ (τ j.succ.castSucc) +
        (-((g (traj θ (τ j.succ.castSucc)) θ).fst (idx j))⁻¹ •
          (((fderiv ℝ (fun ϑ ↦ g (traj θ (τ j.succ.castSucc)) ϑ) θ)†)
            (((nmfXCoord V (idx j))†) 1)))) :
    HasGradientAt (fun ϑ ↦ (∑ i : V, (traj ϑ T).fst i) +
      ∑ j : Fin m, -Real.log ((g (traj ϑ (τ j.succ.castSucc)) ϑ).fst (idx j))) (q_seg 0 0) θ := by
  have hg_diff : ∀ j : Fin m,
      DifferentiableAt ℝ (Function.uncurry g) (traj θ (τ j.succ.castSucc), θ) := fun j ↦
    (hg_cd.differentiable one_ne_zero) _
  have hg_m : ∀ j : Fin m, HasFDerivAt (fun x ↦ g x θ)
      (fderiv ℝ (fun x ↦ g x θ) (traj θ (τ j.succ.castSucc))) (traj θ (τ j.succ.castSucc)) :=
    fun j ↦ ((hg_diff j).hasFDerivAt.comp (f := fun x ↦ (x, θ)) (traj θ (τ j.succ.castSucc))
      (hasFDerivAt_prodMk_left _ _)).differentiableAt.hasFDerivAt
  have hg_θ : ∀ j : Fin m, HasFDerivAt (fun ϑ ↦ g (traj θ (τ j.succ.castSucc)) ϑ)
      (fderiv ℝ (fun ϑ ↦ g (traj θ (τ j.succ.castSucc)) ϑ) θ) θ :=
    fun j ↦ ((hg_diff j).hasFDerivAt.comp (f := fun ϑ ↦ (traj θ (τ j.succ.castSucc), ϑ)) θ
      (hasFDerivAt_prodMk_right _ _)).differentiableAt.hasFDerivAt
  have hdiff : ∀ j : Fin m, DifferentiableAt ℝ
      (Function.uncurry fun m_val ϑ ↦ -Real.log (nmfXCoord V (idx j) (g m_val ϑ)))
      (traj θ (τ j.succ.castSucc), θ) := fun j ↦ by
    have hc : HasFDerivAt (fun q : NMFState V × P ↦ nmfXCoord V (idx j) (Function.uncurry g q))
        ((nmfXCoord V (idx j)).comp (fderiv ℝ (Function.uncurry g)
          (traj θ (τ j.succ.castSucc), θ))) (traj θ (τ j.succ.castSucc), θ) :=
      (nmfXCoord V (idx j)).hasFDerivAt.comp (traj θ (τ j.succ.castSucc), θ)
        (hg_diff j).hasFDerivAt
    exact ((Real.hasDerivAt_log (hg_pos j).ne').neg.comp_hasFDerivAt
      (traj θ (τ j.succ.castSucc), θ) hc).differentiableAt
  have hmain := piecewise_adjoint_gradient_smooth_flow τ hτ hτ0 hτT
    (φ := fun j m_val ϑ ↦ -Real.log (nmfXCoord V (idx j) (g m_val ϑ)))
    hu hm0 hm_ode hm_cd hg_cd
    (fun j ↦ hasGradientAt_negLogCoord (hg_m j) (hg_pos j))
    (fun j ↦ hasGradientAt_negLogCoord (hg_θ j) (hg_pos j))
    hdiff hp_cont hq_cont hp_ode hq_ode hpT hqT hp_jump hq_jump
  exact hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ϑ ↦ by
    dsimp only; rw [← inner_nmfTerminalCostate_left (traj ϑ T)]; rfl)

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

private lemma nmf2_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} (h₀ : ContDiff ℝ 1 f₀) (h₁ : ContDiff ℝ 1 f₁) :
    ContDiff ℝ 1 (fun q ↦ nmf2 (f₀ q) (f₁ q)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
        (contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption)).prodMk contDiff_const)

private noncomputable def nmf2CLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D₀ D₁ : E →L[ℝ] ℝ) : E →L[ℝ] NMFState (Fin 2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.comp
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with | 0 => D₀ | 1 => D₁)).prod 0)

private lemma nmf2_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} {D₀ D₁ : E →L[ℝ] ℝ} {x : E}
    (h₀ : HasFDerivAt f₀ D₀ x) (h₁ : HasFDerivAt f₁ D₁ x) :
    HasFDerivAt (fun z ↦ nmf2 (f₀ z) (f₁ z)) (nmf2CLM D₀ D₁) x := by
  have hpi : HasFDerivAt (fun z ↦ ![f₀ z, f₁ z])
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with | 0 => D₀ | 1 => D₁) x :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.hasFDerivAt.comp x
      (((PiLp.hasFDerivAt_toLp (𝕜 := ℝ) (E := fun _ : Fin 2 ↦ ℝ) 2 ![f₀ x, f₁ x]).comp x
        hpi).prodMk (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) x))

private lemma nmf2CLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D₀ D₁ : E →L[ℝ] ℝ) (v : E) : nmf2CLM D₀ D₁ v = nmf2 (D₀ v) (D₁ v) := by
  refine nmf2_ext ?_ ?_ rfl <;> simp [nmf2CLM, nmf2]

/-- Mean-field drift on `Fin 2` for the directed 2-node edge `0 → 1` (`ceTransMatrix`). -/
def ceTransMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

lemma ceTransMatrix_def : ceTransMatrix = !![0, 0; 1, 0] := by unfold ceTransMatrix; rfl

lemma isTransmissionMatrix_ceTransMatrix : IsTransmissionMatrix ceTransMatrix := by
  rw [ceTransMatrix_def, isTransmissionMatrix_iff]
  exact ⟨fun i ↦ by fin_cases i <;> simp, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩

lemma meanFieldDrift_ceTransMatrix_0 (x : Fin 2 → ℝ) :
    meanFieldDrift ceTransMatrix x 0 = 0 := by
  simp only [ceTransMatrix_def, meanFieldDrift_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one]
  norm_num

lemma meanFieldDrift_ceTransMatrix_1 (x : Fin 2 → ℝ) :
    meanFieldDrift ceTransMatrix x 1 = x 0 * (1 - x 1) := by
  simp only [ceTransMatrix_def, meanFieldDrift_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private noncomputable def ceField2 (z : NMFState (Fin 2)) (ϑ : ℝ) : NMFState (Fin 2) :=
  nmfFieldHilbert (fun _ _ (_ : ℝ) _ ↦ 0) (ϑ • ceTransMatrix) 0 0 0 z

private noncomputable def ceTraj2 (ϑ t : ℝ) : NMFState (Fin 2) :=
  nmf2 1 (1 - Real.exp (-ϑ * t))

private lemma ceField2_eq (z : NMFState (Fin 2)) (ϑ : ℝ) :
    ceField2 z ϑ = nmf2 0 (ϑ * z.fst 0 * (1 - z.fst 1)) := by
  refine nmf2_ext ?_ ?_ (by simp [ceField2, nmf2])
  · simp only [ceField2, nmfFieldHilbert_fst, ceTransMatrix_def, meanFieldDrift_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_eq_mul]
    change _ = (0 : ℝ); norm_num
  · simp only [ceField2, nmfFieldHilbert_fst, ceTransMatrix_def, meanFieldDrift_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    change _ = ϑ * z.fst 0 * (1 - z.fst 1); ring

private lemma ceTraj2_zero (ϑ : ℝ) : ceTraj2 ϑ 0 = nmf2 1 0 :=
  nmf2_ext (by simp [ceTraj2, nmf2]) (by simp [ceTraj2, nmf2]) rfl

private lemma ceTraj2_ode (ϑ t : ℝ) :
    HasDerivAt (ceTraj2 ϑ) (ceField2 (ceTraj2 ϑ t) ϑ) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-ϑ * s)) (Real.exp (-ϑ * t) * (-ϑ)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-ϑ)).exp
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-ϑ * s)) (ϑ * Real.exp (-ϑ * t)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub hexp).congr_deriv (by ring)
  refine (nmf2_hasDerivAt (hasDerivAt_const t 1) h1).congr_deriv ?_
  rw [ceField2_eq]; exact nmf2_ext (by simp [nmf2]) (by simp [ceTraj2, nmf2]) rfl

private lemma ceTraj2_contDiffOn :
    ContDiffOn ℝ 1 (Function.uncurry ceTraj2) ((Set.univ : Set ℝ) ×ˢ [[(0 : ℝ), 1]]) :=
  (nmf2_contDiff contDiff_const
    (contDiff_const.sub (contDiff_fst.neg.mul contDiff_snd).exp)).contDiffOn

private lemma ceField2_contDiff : ContDiff ℝ 1 (Function.uncurry ceField2) := by
  have hg_eq : Function.uncurry ceField2 = fun q : NMFState (Fin 2) × ℝ ↦
      nmf2 0 (q.2 * q.1.fst 0 * (1 - q.1.fst 1)) := funext fun q ↦ ceField2_eq q.1 q.2
  rw [hg_eq]
  have h0 : ContDiff ℝ 1 (fun q : NMFState (Fin 2) × ℝ ↦ q.1.fst 0) :=
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).comp ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).comp (.fst ℝ (NMFState (Fin 2)) ℝ))).contDiff
  have h1 : ContDiff ℝ 1 (fun q : NMFState (Fin 2) × ℝ ↦ q.1.fst 1) :=
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).comp ((WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).comp (.fst ℝ (NMFState (Fin 2)) ℝ))).contDiff
  exact nmf2_contDiff contDiff_const ((contDiff_snd.mul h0).mul (contDiff_const.sub h1))

private lemma ceField2_fderiv_m (θ t : ℝ) (v : NMFState (Fin 2)) :
    fderiv ℝ (fun x ↦ ceField2 x θ) (ceTraj2 θ t) v =
      nmf2 0 (θ * Real.exp (-θ * t) * v.fst 0 - θ * v.fst 1) := by
  have h1 : HasFDerivAt (fun x : NMFState (Fin 2) ↦ θ * x.fst 0 * (1 - x.fst 1))
      ((θ * Real.exp (-θ * t)) • nmfXCoord (Fin 2) 0 - θ • nmfXCoord (Fin 2) 1) (ceTraj2 θ t) := by
    have hmul := ((nmfXCoord (Fin 2) 0).hasFDerivAt (x := ceTraj2 θ t) |>.const_mul θ).mul
      ((hasFDerivAt_const (1 : ℝ) (ceTraj2 θ t)).sub (nmfXCoord (Fin 2) 1).hasFDerivAt)
    refine hmul.congr_fderiv ?_; ext w; simp [ceTraj2, nmf2, nmfXCoord_apply, smul_eq_mul]; ring
  have hD := (nmf2_hasFDerivAt (hasFDerivAt_const (0 : ℝ) (ceTraj2 θ t)) h1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ ceField2_eq x θ)
  rw [hD.fderiv, nmf2CLM_apply]; simp [nmfXCoord_apply, smul_eq_mul]

private lemma ceField2_adjoint_m (θ t a b : ℝ) :
    ((fderiv ℝ (fun x ↦ ceField2 x θ) (ceTraj2 θ t))†) (nmf2 a b) =
      nmf2 (b * θ * Real.exp (-θ * t)) (-(b * θ)) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ceField2_fderiv_m]
  dsimp only [WithLp.fst]
  simp only [WithLp.prod_inner_apply, inner_zero_left, add_zero, PiLp.inner_apply,
    Fin.sum_univ_two, nmf2, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma ceField2_adjoint_θ (θ t a b : ℝ) :
    ((fderiv ℝ (fun ϑ ↦ ceField2 (ceTraj2 θ t) ϑ) θ)†) (nmf2 a b) = Real.exp (-θ * t) * b := by
  have h_ev : (fun ϑ ↦ ceField2 (ceTraj2 θ t) ϑ) =
      fun ϑ ↦ ϑ • nmf2 0 (Real.exp (-θ * t)) := funext fun ϑ ↦ by
    rw [ceField2_eq]; exact nmf2_ext (by simp [nmf2]) (by simp [ceTraj2, nmf2]) (by simp [nmf2])
  have hfθ : fderiv ℝ (fun ϑ ↦ ceField2 (ceTraj2 θ t) ϑ) θ =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (nmf2 0 (Real.exp (-θ * t))) := by
    rw [h_ev]; exact ((hasFDerivAt_id θ).smul_const _).fderiv.trans (by ext; simp)
  have hadj_one := ContinuousLinearMap.adjoint_inner_right
    (fderiv ℝ (fun ϑ ↦ ceField2 (ceTraj2 θ t) ϑ) θ) (1 : ℝ) (nmf2 a b)
  simp only [RCLike.inner_apply, conj_trivial, mul_one] at hadj_one
  rw [hadj_one, hfθ]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    WithLp.prod_inner_apply, inner_zero_right, add_zero, PiLp.inner_apply, Fin.sum_univ_two,
    nmf2, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
    mul_zero, zero_add, mul_comm]

private lemma nmf2_neg (a b : ℝ) : -(nmf2 a b) = nmf2 (-a) (-b) :=
  nmf2_ext (by simp [nmf2]) (by simp [nmf2]) (by simp [nmf2])

private lemma nmf2_add (a b c d : ℝ) : nmf2 a b + nmf2 c d = nmf2 (a + c) (b + d) :=
  nmf2_ext (by simp [nmf2]) (by simp [nmf2]) (by simp [nmf2])

private lemma nmf2_smul (r a b : ℝ) : r • nmf2 a b = nmf2 (r * a) (r * b) :=
  nmf2_ext (by simp [nmf2]) (by simp [nmf2]) (by simp [nmf2])

private lemma adjoint_nmfXCoord_one_fin2 :
    ((nmfXCoord (Fin 2) 1)†) (1 : ℝ) = nmf2 0 1 := by
  refine ext_inner_right ℝ fun m ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply]
  simp [nmf2, PiLp.inner_apply, Fin.sum_univ_two]

/-- Non-vacuity witness for `pmp_gradient_smooth` on `NMFState (Fin 2)` with `nmfFieldHilbert`,
`A(θ) = θ • ceTransMatrix`, `B = C = 0`, `eps = 0`, `m₀ = ((1, 0), 0)`, `T = 1`, `r = 0`:
verifies the exact adjoint gradient `exp (-θ)` of `⟪pT, m θ 1⟫_ℝ = 2 - exp (-θ)`. -/
theorem nmf_pmp_fin2_nonvacuity (θ : ℝ) :
    let g : NMFState (Fin 2) → ℝ → NMFState (Fin 2) :=
      fun m ϑ ↦ nmfFieldHilbert (fun _ _ (_ : ℝ) _ ↦ 0) (ϑ • ceTransMatrix) 0 0 0 m
    let m : ℝ → ℝ → NMFState (Fin 2) := fun ϑ t ↦
      WithLp.toLp 2 (WithLp.toLp 2 ![1, 1 - Real.exp (-ϑ * t)], (0 : EuclideanSpace ℝ (Fin 2)))
    let p : ℝ → NMFState (Fin 2) := fun t ↦ WithLp.toLp 2
      (WithLp.toLp 2 ![1 + θ * (1 - t) * Real.exp (-θ), Real.exp (θ * (t - 1))],
        (0 : EuclideanSpace ℝ (Fin 2)))
    HasGradientAt (fun ϑ ↦ ⟪nmfTerminalCostate (Fin 2), m ϑ 1⟫_ℝ + ∫ _t in (0 : ℝ)..1, (0 : ℝ))
      (∫ t in (0 : ℝ)..1, (((fderiv ℝ (fun ϑ ↦ g (m θ t) ϑ) θ)†) (p t) +
        gradient (fun _ : ℝ ↦ (0 : ℝ)) θ)) θ ∧
      (∫ t in (0 : ℝ)..1, (((fderiv ℝ (fun ϑ ↦ g (m θ t) ϑ) θ)†) (p t) +
        gradient (fun _ : ℝ ↦ (0 : ℝ)) θ)) = Real.exp (-θ) := by
  intro g m p
  have hpT : p 1 = nmfTerminalCostate (Fin 2) := nmf2_ext (by simp [p]) (by simp [p]) (by simp [p])
  have hp_cont : ContinuousOn p (Icc 0 1) :=
    (nmf2_contDiff (contDiff_const.add ((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul
      contDiff_const)) (contDiff_const.mul (contDiff_id.sub contDiff_const)).exp).continuous
      |>.continuousOn
  have hp_ode : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt p
      (-(((fderiv ℝ (fun x ↦ g x θ) (m θ t))†) (p t)) -
        gradient (fun _ : NMFState (Fin 2) ↦ (0 : ℝ)) (m θ t)) t := fun t _ ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ 1 + θ * (1 - s) * Real.exp (-θ)) (-θ * Real.exp (-θ)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add ((((hasDerivAt_const t (1 : ℝ)).sub
        (hasDerivAt_id t)).const_mul θ).mul_const (Real.exp (-θ)))).congr_deriv (by ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (θ * (s - 1))) (θ * Real.exp (θ * (t - 1))) t :=
      ((((hasDerivAt_id t).sub_const 1).const_mul θ).exp).congr_deriv (by dsimp; ring)
    refine (nmf2_hasDerivAt h0 h1).congr_deriv ?_
    simp only [gradient_fun_const, sub_zero]
    change _ = -(((fderiv ℝ (fun x ↦ ceField2 x θ) (ceTraj2 θ t))†) (nmf2 _ _))
    rw [ceField2_adjoint_m, nmf2_neg]
    have hexp : Real.exp (θ * (t - 1)) * Real.exp (-θ * t) = Real.exp (-θ) := by
      rw [← Real.exp_add]; congr 1; ring
    refine nmf2_ext ?_ (by simp [nmf2]; ring) rfl
    simp only [nmf2, WithLp.toLp_fst, Matrix.cons_val_zero]
    linear_combination θ * hexp
  have hpmp := pmp_gradient_smooth (g := ceField2) (r := fun _ _ ↦ (0 : ℝ)) (m := ceTraj2)
    (m₀ := nmf2 1 0) (pT := nmfTerminalCostate (Fin 2)) (p := p) (by norm_num) Filter.univ_mem
    (fun ϑ _ ↦ ceTraj2_zero ϑ) (fun ϑ _ t _ ↦ ceTraj2_ode ϑ t) ceTraj2_contDiffOn
    ceField2_contDiff contDiff_const hpT hp_cont hp_ode
  refine ⟨hpmp, ?_⟩
  have hint_eq : ∀ t : ℝ, (((fderiv ℝ (fun ϑ ↦ g (m θ t) ϑ) θ)†) (p t) +
      gradient (fun _ : ℝ ↦ (0 : ℝ)) θ) = Real.exp (-θ) := fun t ↦ by
    simp only [gradient_fun_const, add_zero]
    change ((fderiv ℝ (fun ϑ ↦ ceField2 (ceTraj2 θ t) ϑ) θ)†) (nmf2 _ _) = _
    rw [ceField2_adjoint_θ, ← Real.exp_add]; congr 1; ring
  simp_rw [hint_eq]; simp

/-- Non-vacuity witness for `nmf_pmp_gradient_jump` on `NMFState (Fin 2)` with `nmfFieldHilbert`,
`A(θ) = θ • ceTransMatrix` (`θ > 0`), `m = 1` interior observation at `t₁ = 1/2` on node `1`, and
`T = 1`: verifies the exact piecewise-adjoint gradient `exp (-θ) - θ⁻¹ + 1 / 2` of
`∑ i, (traj ϑ 1).fst i - log ((g (traj ϑ (1 / 2)) ϑ).fst 1) = 2 - exp (-ϑ) - log ϑ + ϑ / 2`. -/
theorem nmf_pmp_gradient_jump_nonvacuity {θ : ℝ} (hθ : 0 < θ) :
    let g : NMFState (Fin 2) → ℝ → NMFState (Fin 2) :=
      fun z ϑ ↦ nmfFieldHilbert (fun _ _ (_ : ℝ) _ ↦ 0) (ϑ • ceTransMatrix) 0 0 0 z
    let traj : ℝ → ℝ → NMFState (Fin 2) := fun ϑ t ↦
      WithLp.toLp 2 (WithLp.toLp 2 ![1, 1 - Real.exp (-ϑ * t)], (0 : EuclideanSpace ℝ (Fin 2)))
    let τ : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let idx : Fin 1 → Fin 2 := ![1]
    let q_seg : Fin 2 → ℝ → ℝ :=
      ![fun t ↦ (1 - t) * Real.exp (-θ) - θ⁻¹ + (1 / 2 - t),
        fun t ↦ (1 - t) * Real.exp (-θ)]
    HasGradientAt (fun ϑ ↦ (∑ i : Fin 2, (traj ϑ 1).fst i) +
        ∑ j : Fin 1, -Real.log ((g (traj ϑ (τ j.succ.castSucc)) ϑ).fst (idx j))) (q_seg 0 0) θ ∧
      q_seg 0 0 = Real.exp (-θ) - θ⁻¹ + 1 / 2 := by
  intro g traj τ idx q_seg
  let p_seg : Fin 2 → ℝ → NMFState (Fin 2) :=
    ![fun t ↦ nmf2 (θ * (1 - t) * Real.exp (-θ) + θ * (1 / 2 - t))
        (Real.exp (θ * (t - 1)) + Real.exp (θ * t)),
      fun t ↦ nmf2 (1 + θ * (1 - t) * Real.exp (-θ)) (Real.exp (θ * (t - 1)))]
  have hτ : StrictMono τ := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [τ] at hij ⊢; norm_num
  have hg_pos : ∀ j : Fin 1, 0 < (ceField2 (ceTraj2 θ (τ j.succ.castSucc)) θ).fst (idx j) := by
    intro j; fin_cases j
    change 0 < (ceField2 (ceTraj2 θ (1 / 2)) θ).fst 1
    rw [ceField2_eq]
    simp only [ceTraj2, nmf2, WithLp.toLp_fst, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
      sub_sub_cancel]
    exact mul_pos hθ (Real.exp_pos _)
  have hp_cont : ∀ k : Fin 2, ContinuousOn (p_seg k) (Icc (τ k.castSucc) (τ k.succ)) := by
    intro k; fin_cases k
    · exact (nmf2_contDiff
        (((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul contDiff_const).add
          (contDiff_const.mul (contDiff_const.sub contDiff_id)))
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).exp.add
          (contDiff_const.mul contDiff_id).exp)).continuous.continuousOn
    · exact (nmf2_contDiff
        (contDiff_const.add ((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul
          contDiff_const))
        (contDiff_const.mul (contDiff_id.sub contDiff_const)).exp).continuous.continuousOn
  have hq_cont : ∀ k : Fin 2, ContinuousOn (q_seg k) (Icc (τ k.castSucc) (τ k.succ)) := by
    intro k; fin_cases k
    · exact ((((continuous_const.sub continuous_id).mul continuous_const).sub
        continuous_const).add (continuous_const.sub continuous_id)).continuousOn
    · exact ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
  have hp_ode : ∀ k : Fin 2, ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
      HasDerivAt (p_seg k)
        (-(((fderiv ℝ (fun x ↦ ceField2 x θ) (ceTraj2 θ t))†) (p_seg k t))) t := by
    intro k t _; fin_cases k
    · have h0 : HasDerivAt (fun s : ℝ ↦ θ * (1 - s) * Real.exp (-θ) + θ * (1 / 2 - s))
          (-θ * Real.exp (-θ) - θ) t :=
        (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul θ).mul_const
          (Real.exp (-θ))).add (((hasDerivAt_const t (1 / 2 : ℝ)).sub
          (hasDerivAt_id t)).const_mul θ)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (θ * (s - 1)) + Real.exp (θ * s))
          (θ * Real.exp (θ * (t - 1)) + θ * Real.exp (θ * t)) t :=
        (((((hasDerivAt_id t).sub_const 1).const_mul θ).exp).add
          (((hasDerivAt_id t).const_mul θ).exp)).congr_deriv (by dsimp; ring)
      refine (nmf2_hasDerivAt h0 h1).congr_deriv ?_
      change _ = -(((fderiv ℝ (fun x ↦ ceField2 x θ) (ceTraj2 θ t))†) (nmf2 _ _))
      rw [ceField2_adjoint_m, nmf2_neg]
      have hexp1 : Real.exp (θ * (t - 1)) * Real.exp (-θ * t) = Real.exp (-θ) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (θ * t) * Real.exp (-θ * t) = 1 := by
        rw [← Real.exp_add]; simp
      refine nmf2_ext ?_ (by simp [nmf2]; ring) rfl
      simp only [nmf2, WithLp.toLp_fst, Matrix.cons_val_zero]
      linear_combination θ * hexp1 + θ * hexp2
    · have h0 : HasDerivAt (fun s : ℝ ↦ 1 + θ * (1 - s) * Real.exp (-θ))
          (-θ * Real.exp (-θ)) t :=
        ((hasDerivAt_const t (1 : ℝ)).add ((((hasDerivAt_const t (1 : ℝ)).sub
          (hasDerivAt_id t)).const_mul θ).mul_const (Real.exp (-θ)))).congr_deriv (by ring)
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (θ * (s - 1)))
          (θ * Real.exp (θ * (t - 1))) t :=
        ((((hasDerivAt_id t).sub_const 1).const_mul θ).exp).congr_deriv (by dsimp; ring)
      refine (nmf2_hasDerivAt h0 h1).congr_deriv ?_
      change _ = -(((fderiv ℝ (fun x ↦ ceField2 x θ) (ceTraj2 θ t))†) (nmf2 _ _))
      rw [ceField2_adjoint_m, nmf2_neg]
      have hexp : Real.exp (θ * (t - 1)) * Real.exp (-θ * t) = Real.exp (-θ) := by
        rw [← Real.exp_add]; congr 1; ring
      refine nmf2_ext ?_ (by simp [nmf2]; ring) rfl
      simp only [nmf2, WithLp.toLp_fst, Matrix.cons_val_zero]
      linear_combination θ * hexp
  have hq_ode : ∀ k : Fin 2, ∀ t ∈ Ioo (τ k.castSucc) (τ k.succ),
      HasDerivAt (q_seg k)
        (-(((fderiv ℝ (fun ϑ ↦ ceField2 (ceTraj2 θ t) ϑ) θ)†) (p_seg k t))) t := by
    intro k t _; fin_cases k
    · have hq0 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.exp (-θ) - θ⁻¹ + (1 / 2 - s))
          (-Real.exp (-θ) - 1) t :=
        (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (Real.exp (-θ))).sub
          (hasDerivAt_const t θ⁻¹)).add ((hasDerivAt_const t (1 / 2 : ℝ)).sub
          (hasDerivAt_id t))).congr_deriv (by ring)
      refine hq0.congr_deriv ?_
      change _ = -(((fderiv ℝ (fun ϑ ↦ ceField2 (ceTraj2 θ t) ϑ) θ)†) (nmf2 _ _))
      rw [ceField2_adjoint_θ, mul_add, ← Real.exp_add, ← Real.exp_add]
      have h1 : -θ * t + θ * (t - 1) = -θ := by ring
      have h2 : -θ * t + θ * t = 0 := by ring
      rw [h1, h2, Real.exp_zero]; ring
    · have hq1 : HasDerivAt (fun s : ℝ ↦ (1 - s) * Real.exp (-θ)) (-Real.exp (-θ)) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const
          (Real.exp (-θ))).congr_deriv (by ring)
      refine hq1.congr_deriv ?_
      change _ = -(((fderiv ℝ (fun ϑ ↦ ceField2 (ceTraj2 θ t) ϑ) θ)†) (nmf2 _ _))
      rw [ceField2_adjoint_θ, ← Real.exp_add]
      have h1 : -θ * t + θ * (t - 1) = -θ := by ring
      rw [h1]
  have hpT : p_seg (Fin.last 1) 1 = nmfTerminalCostate (Fin 2) :=
    nmf2_ext (by simp [p_seg, nmf2]) (by simp [p_seg, nmf2]) (by simp [p_seg, nmf2])
  have hqT : q_seg (Fin.last 1) 1 = 0 := by simp [q_seg]
  have hg_val : (ceField2 (ceTraj2 θ (1 / 2)) θ).fst 1 = θ * Real.exp (-θ * (1 / 2)) := by
    rw [ceField2_eq]; simp [ceTraj2, nmf2]
  have hp_jump : ∀ j : Fin 1, p_seg j.castSucc (τ j.succ.castSucc) =
      p_seg j.succ (τ j.succ.castSucc) +
        (-((ceField2 (ceTraj2 θ (τ j.succ.castSucc)) θ).fst (idx j))⁻¹ •
          (((fderiv ℝ (fun x ↦ ceField2 x θ) (ceTraj2 θ (τ j.succ.castSucc)))†)
            (((nmfXCoord (Fin 2) (idx j))†) 1))) := by
    intro j; fin_cases j
    change p_seg 0 (1 / 2) = p_seg 1 (1 / 2) +
      (-((ceField2 (ceTraj2 θ (1 / 2)) θ).fst 1)⁻¹ •
        (((fderiv ℝ (fun x ↦ ceField2 x θ) (ceTraj2 θ (1 / 2)))†)
          (((nmfXCoord (Fin 2) 1)†) 1)))
    rw [hg_val, adjoint_nmfXCoord_one_fin2, ceField2_adjoint_m, nmf2_smul]
    change nmf2 _ _ = nmf2 _ _ + nmf2 _ _
    rw [nmf2_add]
    have hθ_ne : θ ≠ 0 := hθ.ne'
    have hexp_ne : Real.exp (-θ * (1 / 2)) ≠ 0 := Real.exp_ne_zero _
    refine nmf2_ext ?_ ?_ rfl
    · simp only [nmf2, WithLp.toLp_fst, Matrix.cons_val_zero, one_mul]
      field_simp [hθ_ne, hexp_ne]; ring
    · simp only [nmf2, WithLp.toLp_fst, Matrix.cons_val_one, one_mul]
      have hrecip : (Real.exp (-θ * (1 / 2)))⁻¹ = Real.exp (θ * (1 / 2)) := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [mul_inv, hrecip]; field_simp [hθ_ne]
  have hq_jump : ∀ j : Fin 1, q_seg j.castSucc (τ j.succ.castSucc) =
      q_seg j.succ (τ j.succ.castSucc) +
        (-((ceField2 (ceTraj2 θ (τ j.succ.castSucc)) θ).fst (idx j))⁻¹ •
          (((fderiv ℝ (fun ϑ ↦ ceField2 (ceTraj2 θ (τ j.succ.castSucc)) ϑ) θ)†)
            (((nmfXCoord (Fin 2) (idx j))†) 1))) := by
    intro j; fin_cases j
    change q_seg 0 (1 / 2) = q_seg 1 (1 / 2) +
      (-((ceField2 (ceTraj2 θ (1 / 2)) θ).fst 1)⁻¹ •
        (((fderiv ℝ (fun ϑ ↦ ceField2 (ceTraj2 θ (1 / 2)) ϑ) θ)†)
          (((nmfXCoord (Fin 2) 1)†) 1)))
    rw [hg_val, adjoint_nmfXCoord_one_fin2, ceField2_adjoint_θ]
    have hθ_ne : θ ≠ 0 := hθ.ne'
    have hexp_ne : Real.exp (-θ * (1 / 2)) ≠ 0 := Real.exp_ne_zero _
    simp only [q_seg, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]
    field_simp [hθ_ne, hexp_ne]; ring
  have hmain := nmf_pmp_gradient_jump τ hτ rfl (T := 1) rfl
    (g := ceField2) (idx := idx) (traj := ceTraj2) (m₀ := nmf2 1 0) (θ := θ)
    (p_seg := p_seg) (q_seg := q_seg) Filter.univ_mem (fun ϑ _ ↦ ceTraj2_zero ϑ)
    (fun ϑ _ t _ ↦ ceTraj2_ode ϑ t) ceTraj2_contDiffOn ceField2_contDiff hg_pos
    hp_cont hq_cont hp_ode hq_ode hpT hqT hp_jump hq_jump
  exact ⟨hmain, by simp [q_seg]⟩

end NMFInstantiation

end

end Papers.arxiv_2106_02608
