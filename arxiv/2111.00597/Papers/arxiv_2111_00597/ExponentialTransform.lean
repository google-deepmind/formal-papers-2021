module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saskia Dietze, Martin A. Grepl, "Reduced
   Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations",
   arXiv:2111.00597, https://arxiv.org/abs/2111.00597. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.InnerProductSpace.Variational.Compatibility
public import Papers.arxiv_2111_00597.ContinuousCoercive
import TauCeti.Analysis.Sobolev.Leibniz

/-!
# Exponential Time-Scaling and Weakly Coercive Parabolic Optimal Control

Formalizes the Section 4.1 exponential time-scaling equivalence `(P_e) ↔ (\hat{P}_e)` transforming
a weakly coercive (Gårding, `δ ≥ 0`) continuous parabolic optimal control problem into a strictly
coercive (`a_δ`, `δ = 0`) time-weighted problem, the affine decomposition of the transformed
desired state, and general Gårding uniqueness of continuous state solutions, adjoint solutions,
and optimality triples from Dietze and Grepl (`arXiv:2111.00597v2`, updated `2022-10-25`,
`rb_mpc_arxiv.tex`). All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_00597.expScaleFun`, `Papers.arxiv_2111_00597.expScaleLp`,
  `Papers.arxiv_2111_00597.expScaleControl`: pointwise and $L^2((0, T))$ exponential scaling
  `t ↦ exp(r * t) • f(t)` and box-constraint preservation
  `Papers.arxiv_2111_00597.mem_contAdmissibleSet_expScaleControl_iff`.
- `Papers.arxiv_2111_00597.ContinuousParabolicOcp.shiftedForm`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.isCoercive_shiftedForm`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.shiftedProblem`: the coercive shifted bilinear
  form `a_δ(w, v) = a(w, v) + δ * m(w, v)` and associated `δ = 0` problem.
- `Papers.arxiv_2111_00597.ContinuousParabolicOcp.expScaleEvolution`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.toContinuousMap_expScaleEvolution`:
  exponential time-scaling on `TauCeti.EvolutionSpace` via weak product differentiation and its
  continuous time-trace formula.
- `Papers.arxiv_2111_00597.ContinuousParabolicOcp.contCost_eq_transformedCost`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.isContOptimalityTriple_iff_transformed`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.expScaleFun_affineDesiredState`:
  exact cost equality, first-order optimality equivalence `(P_e) ↔ (\hat{P}_e)`, and affine
  representation of `\hat{y}_{d,e}`.
- `Papers.arxiv_2111_00597.ContinuousParabolicOcp.eq_of_isContStateSolution`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.eq_of_isContAdjointSolution`,
  `Papers.arxiv_2111_00597.ContinuousParabolicOcp.eq_of_isContOptimalityTriple`:
  uniqueness of state solutions, adjoint solutions, and optimality triples for general `δ ≥ 0`.

## Source correspondence

- `rb_mpc_arxiv.tex`:
  - Section 1.3 (`266`, `eq:OCPSystem`): `eq_of_isContStateSolution`,
    `eq_of_isContAdjointSolution`, `eq_of_isContOptimalityTriple`.
  - Section 4.1 (`1059–1205`, `eq:Garding_inequality`, `eq:TransformedOCP`,
    `eq:Affine_DesiredStateTrafo`, `eq:TransformedOCPSystem`): `expScaleFun`, `expScaleLp`,
    `expScaleControl`, `shiftedForm`, `isCoercive_shiftedForm`, `shiftedProblem`,
    `expScaleFun_affineDesiredState`, `expScaleEvolution`, `toContinuousMap_expScaleEvolution`,
    `contCost_eq_transformedCost`, `isContStateSolution_iff_transformed`,
    `isContAdjointSolution_iff_transformed`, `isContControlOptimal_iff_transformed`,
    `isContOptimalityTriple_iff_transformed`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace BigOperators ENNReal ContDiff

namespace Papers.arxiv_2111_00597

/-! ### 1. Pointwise and `L²` Exponential Time-Scaling -/

section ExponentialControl

/-- Pointwise exponential time-scaling `t ↦ exp(r * t) • f t`. -/
def expScaleFun {E : Type*} [SMul ℝ E] (r : ℝ) (f : ℝ → E) : ℝ → E :=
  fun t ↦ Real.exp (r * t) • f t

theorem expScaleFun_def {E : Type*} [SMul ℝ E] (r : ℝ) (f : ℝ → E) :
    expScaleFun r f = fun t ↦ Real.exp (r * t) • f t := by rfl

@[simp, grind =]
theorem expScaleFun_apply {E : Type*} [SMul ℝ E] (r : ℝ) (f : ℝ → E) (t : ℝ) :
    expScaleFun r f t = Real.exp (r * t) • f t := by rfl

/-- Exponential time-scaling `t ↦ exp(r * t) • u t` on `Lp F 2 (volume.restrict (Ioo 0 T))`. -/
def expScaleLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (r T : ℝ)
    (u : Lp F 2 (volume.restrict (Ioo 0 T))) : Lp F 2 (volume.restrict (Ioo 0 T)) :=
  (memLp_continuous_smul (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (r * t))
    (Lp.memLp u)).toLp (fun t ↦ Real.exp (r * t) • u t)

theorem expScaleLp_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (r T : ℝ)
    (u : Lp F 2 (volume.restrict (Ioo 0 T))) :
    expScaleLp r T u =
      (memLp_continuous_smul (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (r * t))
        (Lp.memLp u)).toLp (fun t ↦ Real.exp (r * t) • u t) := by rfl

/-- Almost-everywhere evaluation of `expScaleLp`. -/
theorem expScaleLp_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (r T : ℝ)
    (u : Lp F 2 (volume.restrict (Ioo 0 T))) :
    expScaleLp r T u =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ Real.exp (r * t) • u t := by
  exact (memLp_continuous_smul (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (r * t))
    (Lp.memLp u)).coeFn_toLp

/-- Inverse property `expScaleLp (-r) T (expScaleLp r T u) = u`. -/
@[simp, grind =]
theorem expScaleLp_neg_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (r T : ℝ)
    (u : Lp F 2 (volume.restrict (Ioo 0 T))) : expScaleLp (-r) T (expScaleLp r T u) = u := by
  apply Lp.ext
  filter_upwards [expScaleLp_ae (-r) T (expScaleLp r T u), expScaleLp_ae r T u] with t h1 h2
  rw [h1, h2, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

variable {m : ℕ}

/-- Exponential scaling of continuous controls `û(t) = exp(r * t) • u(t)`. -/
abbrev expScaleControl (r T : ℝ) (u : ContControl m T) : ContControl m T := expScaleLp r T u

/-- Inverse property `expScaleControl (-r) T (expScaleControl r T u) = u`. -/
theorem expScaleControl_neg_add (r T : ℝ) (u : ContControl m T) :
    expScaleControl (-r) T (expScaleControl r T u) = u := by exact expScaleLp_neg_add r T u

/-- Exponential scaling preserves membership in box-constrained admissible sets. -/
theorem mem_contAdmissibleSet_expScaleControl_iff (r T : ℝ)
    (u_a u_b : ℝ → EuclideanSpace ℝ (Fin m)) (u : ContControl m T) :
    expScaleControl r T u ∈ contAdmissibleSet T (expScaleFun r u_a) (expScaleFun r u_b) ↔
      u ∈ contAdmissibleSet T u_a u_b := by
  simp only [mem_contAdmissibleSet_iff, expScaleFun_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, expScaleLp_ae r T u] with t ht hsc i
    obtain ⟨h1, h2⟩ := ht i
    change (Real.exp (r * t) • u_a t) i ≤ (expScaleLp r T u t) i at h1
    change (expScaleLp r T u t) i ≤ (Real.exp (r * t) • u_b t) i at h2
    rw [hsc, PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul] at h1 h2
    exact ⟨le_of_mul_le_mul_left h1 (Real.exp_pos _), le_of_mul_le_mul_left h2 (Real.exp_pos _)⟩
  · filter_upwards [h, expScaleLp_ae r T u] with t ht hsc i
    change Real.exp (r * t) * u_a t i ≤ (expScaleLp r T u t) i ∧
      (expScaleLp r T u t) i ≤ Real.exp (r * t) * u_b t i
    rw [hsc, PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (ht i).1 (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_left (ht i).2 (Real.exp_pos _).le⟩

end ExponentialControl

/-! ### 2. Shifted Coercive Form, Evolution Space Scaling, and General Uniqueness -/

namespace ContinuousParabolicOcp

variable {Y H H_D : Type*} {m : ℕ}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]
variable (S : ContinuousParabolicOcp Y H H_D m)

/-- The shifted coercive bilinear form `a_δ(w, v) = a(w, v) + δ * m(w, v)` from Section 4.1. -/
def shiftedForm : Y →L[ℝ] Y →L[ℝ] ℝ := S.a + S.δ • (S.embed.gelfandDual.comp S.embed)

theorem shiftedForm_def : S.shiftedForm = S.a + S.δ • (S.embed.gelfandDual.comp S.embed) := by rfl

@[simp, grind =]
theorem shiftedForm_apply (w v : Y) : S.shiftedForm w v = S.a w v + S.δ * S.mass w v := by
  simp [shiftedForm_def, mass_def]

/-- Coercivity of `S.shiftedForm` via `TauCeti.isCoercive_add_smul_toSesqForm_comp_of_garding`. -/
theorem isCoercive_shiftedForm : IsCoercive S.shiftedForm := by
  have heq : S.shiftedForm = S.a + S.δ •
      ((ContinuousLinearMap.toSesqForm S.embed).comp S.embed : Y →L[ℝ] Y →L[ℝ] ℝ) := by
    ext w v; simp [shiftedForm_apply, mass_def]
  rw [heq]; exact TauCeti.isCoercive_add_smul_toSesqForm_comp_of_garding S.hα_pos S.ha_garding

/-- The shifted coercive continuous parabolic optimal control problem (`a_δ`, `δ = 0`). -/
abbrev shiftedProblem : ContinuousParabolicOcp Y H H_D m :=
  { S with
    a := S.shiftedForm, δ := 0, hδ_nonneg := le_rfl,
    ha_garding := fun v ↦ by
      simpa [shiftedForm_apply, mass_def, real_inner_self_eq_norm_sq] using S.ha_garding v }

theorem shiftedProblem_a : S.shiftedProblem.a = S.shiftedForm := by rfl

/-- `S.shiftedProblem.a` is strictly coercive. -/
theorem isCoercive_shiftedProblem_a : IsCoercive S.shiftedProblem.a := by
  exact S.isCoercive_shiftedForm

private lemma shiftedProblem_controlForm_apply (u : EuclideanSpace ℝ (Fin m)) (v : Y) :
    S.shiftedProblem.controlForm u v = S.controlForm u v := by
  rw [controlForm_def, controlForm_def]

/-- Exponentially transformed desired state affine decomposition (`eq:Affine_DesiredStateTrafo`):
scaling `t ↦ ∑ q, Θ_yd q t • y_d_q q` by `exp(-δ * t)` multiplies each scalar coefficient by
`exp(-δ * t)`. -/
theorem expScaleFun_affineDesiredState {Q_yd : ℕ} (Θ_yd : Fin Q_yd → ℝ → ℝ)
    (y_d_q : Fin Q_yd → H) (t : ℝ) :
    expScaleFun (-S.δ) (fun s ↦ ∑ q : Fin Q_yd, Θ_yd q s • y_d_q q) t =
      ∑ q : Fin Q_yd, (Real.exp (-S.δ * t) * Θ_yd q t) • y_d_q q := by
  simp only [expScaleFun_apply, Finset.smul_sum, smul_smul]

section ExponentialTransform

open TauCeti.EvolutionSpace (value timeDeriv toContinuousMap)

/-- Exponential time-scaling `expScaleEvolution r T y` representing `t ↦ exp(r * t) • y(t)` in
`TauCeti.EvolutionSpace S.embed 0 T` via `TauCeti.HasWeakLineDerivOn.contDiff_smul`. -/
def expScaleEvolution (r T : ℝ) (y : TauCeti.EvolutionSpace S.embed 0 T) :
    TauCeti.EvolutionSpace S.embed 0 T :=
  TauCeti.EvolutionSpace.mk (expScaleLp r T (value y))
    (expScaleLp r T (timeDeriv y + r • (S.embed.gelfandDual.comp S.embed).compLp (value y)))
    (by
      let ψ : ℝ → ℝ := fun t ↦ Real.exp (r * t)
      have hψ : ContDiff ℝ ∞ ψ := (contDiff_const.mul contDiff_id).exp
      have hdf : ∀ t : ℝ, fderiv ℝ ψ t 1 = r * ψ t := fun t ↦ by
        have hd : HasDerivAt ψ (ψ t * r) t := by
          simpa [ψ, mul_one] using ((hasDerivAt_id t).const_mul r).exp
        rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]; ring
      refine ((TauCeti.EvolutionSpace.hasWeakLineDerivOn y).contDiff_smul hψ).congr_ae ?_
        |>.congr_ae_deriv ?_
      · filter_upwards [expScaleLp_ae r T (value y)] with t ht; rw [ht, map_smul, map_smul]
      · filter_upwards [expScaleLp_ae r T
            (timeDeriv y + r • (S.embed.gelfandDual.comp S.embed).compLp (value y)),
          Lp.coeFn_add (timeDeriv y) (r • (S.embed.gelfandDual.comp S.embed).compLp (value y)),
          Lp.coeFn_smul r ((S.embed.gelfandDual.comp S.embed).compLp (value y)),
          (S.embed.gelfandDual.comp S.embed).coeFn_compLp (value y)] with t h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, ContinuousLinearMap.comp_apply,
          hdf t, smul_add, smul_smul]; dsimp only [ψ]; rw [mul_comm r (Real.exp (r * t))])

theorem expScaleEvolution_def (r T : ℝ) (y : TauCeti.EvolutionSpace S.embed 0 T) :
    value (S.expScaleEvolution r T y) = expScaleLp r T (value y) ∧
      timeDeriv (S.expScaleEvolution r T y) = expScaleLp r T
        (timeDeriv y + r • (S.embed.gelfandDual.comp S.embed).compLp (value y)) := by
  exact ⟨TauCeti.EvolutionSpace.value_mk _ _ _, TauCeti.EvolutionSpace.timeDeriv_mk _ _ _⟩

/-- `value` of `expScaleEvolution`. -/
theorem value_expScaleEvolution (r T : ℝ) (y : TauCeti.EvolutionSpace S.embed 0 T) :
    value (S.expScaleEvolution r T y) = expScaleLp r T (value y) := by
  exact (S.expScaleEvolution_def r T y).1

/-- Almost-everywhere evaluation of `value (expScaleEvolution r T y)`. -/
theorem value_expScaleEvolution_ae (r T : ℝ) (y : TauCeti.EvolutionSpace S.embed 0 T) :
    value (S.expScaleEvolution r T y) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ Real.exp (r * t) • value y t := by
  exact (S.value_expScaleEvolution r T y).symm ▸ expScaleLp_ae r T (value y)

/-- `timeDeriv` of `expScaleEvolution`. -/
theorem timeDeriv_expScaleEvolution (r T : ℝ) (y : TauCeti.EvolutionSpace S.embed 0 T) :
    timeDeriv (S.expScaleEvolution r T y) =
      expScaleLp r T (timeDeriv y + r • (S.embed.gelfandDual.comp S.embed).compLp (value y)) := by
  exact (S.expScaleEvolution_def r T y).2

/-- Almost-everywhere evaluation of `timeDeriv (expScaleEvolution r T y)`. -/
theorem timeDeriv_expScaleEvolution_ae (r T : ℝ) (y : TauCeti.EvolutionSpace S.embed 0 T) :
    timeDeriv (S.expScaleEvolution r T y) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ Real.exp (r * t) • timeDeriv y t +
        (r * Real.exp (r * t)) • S.embed.gelfandDual (S.embed (value y t)) := by
  rw [timeDeriv_expScaleEvolution]
  filter_upwards [expScaleLp_ae r T
      (timeDeriv y + r • (S.embed.gelfandDual.comp S.embed).compLp (value y)),
    Lp.coeFn_add (timeDeriv y) (r • (S.embed.gelfandDual.comp S.embed).compLp (value y)),
    Lp.coeFn_smul r ((S.embed.gelfandDual.comp S.embed).compLp (value y)),
    (S.embed.gelfandDual.comp S.embed).coeFn_compLp (value y)] with t h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, ContinuousLinearMap.comp_apply,
    smul_add, smul_smul, mul_comm (Real.exp (r * t)) r]

/-- Inverse property `expScaleEvolution (-r) T (expScaleEvolution r T y) = y`. -/
@[simp, grind =]
theorem expScaleEvolution_neg_add (r T : ℝ) (y : TauCeti.EvolutionSpace S.embed 0 T) :
    S.expScaleEvolution (-r) T (S.expScaleEvolution r T y) = y := by
  apply TauCeti.EvolutionSpace.ext
  rw [value_expScaleEvolution, value_expScaleEvolution, expScaleLp_neg_add]

private lemma exp_two_mul_exp_neg_sq (r t : ℝ) :
    Real.exp (2 * r * t) * Real.exp (-r * t) ^ 2 = 1 := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]; convert Real.exp_zero using 2; push_cast; ring

private lemma exp_two_mul_exp_neg (r t : ℝ) :
    Real.exp (2 * r * t) * Real.exp (-r * t) = Real.exp (r * t) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma exp_sq_norm_cancel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r t a : ℝ) (x : E) :
    (Real.exp (2 * r * t) * a) * ‖Real.exp (-r * t) • x‖ ^ 2 = a * ‖x‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  calc (Real.exp (2 * r * t) * a) * (Real.exp (-r * t) ^ 2 * ‖x‖ ^ 2)
      = (Real.exp (2 * r * t) * Real.exp (-r * t) ^ 2) * (a * ‖x‖ ^ 2) := by ring
    _ = a * ‖x‖ ^ 2 := by rw [exp_two_mul_exp_neg_sq, one_mul]

private lemma transformed_state_ae {T : ℝ} (u : ContControl m T)
    (y : TauCeti.EvolutionSpace S.embed 0 T) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ φ : Y,
      timeDeriv (S.expScaleEvolution (-S.δ) T y) t φ +
          S.shiftedProblem.a (value (S.expScaleEvolution (-S.δ) T y) t) φ =
        Real.exp (-S.δ * t) * (timeDeriv y t φ + S.a (value y t) φ) ∧
      S.shiftedProblem.controlForm (expScaleControl (-S.δ) T u t) φ =
        Real.exp (-S.δ * t) * S.controlForm (u t) φ := by
  filter_upwards [S.timeDeriv_expScaleEvolution_ae (-S.δ) T y,
    S.value_expScaleEvolution_ae (-S.δ) T y, expScaleLp_ae (-S.δ) T u] with t htd hval hu φ
  rw [S.shiftedProblem_controlForm_apply, htd, hval, hu]
  refine ⟨?_, S.controlForm_smul_left (Real.exp (-S.δ * t)) (u t) φ⟩
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.gelfandDual_apply, shiftedForm_apply, map_smul, mass_def]; ring

private lemma transformed_adj_ae {T : ℝ} (y_d : ℝ → H) (y p : TauCeti.EvolutionSpace S.embed 0 T) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ φ : Y,
      -timeDeriv (S.expScaleEvolution S.δ T p) t φ +
          S.shiftedProblem.a φ (value (S.expScaleEvolution S.δ T p) t) =
        Real.exp (S.δ * t) * (-timeDeriv p t φ + S.a φ (value p t)) ∧
      (Real.exp (2 * S.δ * t) * S.σ₁) * ⟪S.shiftedProblem.obsH (expScaleFun (-S.δ) y_d t -
          S.shiftedProblem.embed (value (S.expScaleEvolution (-S.δ) T y) t)),
          S.shiftedProblem.obs φ⟫_ℝ =
        Real.exp (S.δ * t) * (S.σ₁ * ⟪S.obsH (y_d t - S.embed (value y t)), S.obs φ⟫_ℝ) := by
  filter_upwards [S.timeDeriv_expScaleEvolution_ae S.δ T p,
    S.value_expScaleEvolution_ae S.δ T p, S.value_expScaleEvolution_ae (-S.δ) T y]
    with t htd hvp hvy φ
  rw [htd, hvp, hvy]
  refine ⟨?_, ?_⟩
  · simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.gelfandDual_apply, shiftedForm_apply, map_smul, mass_def,
      real_inner_comm (S.embed (value p t)) (S.embed φ)]
    ring
  · rw [expScaleFun_apply, map_smul, ← smul_sub, map_smul, real_inner_smul_left]
    set c := ⟪S.obsH (y_d t - S.embed (value y t)), S.obs φ⟫_ℝ
    calc (Real.exp (2 * S.δ * t) * S.σ₁) * (Real.exp (-S.δ * t) * c)
        = (Real.exp (2 * S.δ * t) * Real.exp (-S.δ * t)) * (S.σ₁ * c) := by ring
      _ = Real.exp (S.δ * t) * (S.σ₁ * c) := by rw [exp_two_mul_exp_neg]

private lemma transformed_vi_integrand_eq {T : ℝ} (u_d u ψ : ContControl m T)
    (p : TauCeti.EvolutionSpace S.embed 0 T) :
    ∫ t in Ioo 0 T, ((Real.exp (2 * S.δ * t) * S.lam) *
            ⟪expScaleControl (-S.δ) T u t - expScaleControl (-S.δ) T u_d t,
              expScaleControl (-S.δ) T ψ t - expScaleControl (-S.δ) T u t⟫_ℝ -
          S.shiftedProblem.controlForm
            (expScaleControl (-S.δ) T ψ t - expScaleControl (-S.δ) T u t)
            (value (S.expScaleEvolution S.δ T p) t)) =
      ∫ t in Ioo 0 T,
        (S.lam * ⟪u t - u_d t, ψ t - u t⟫_ℝ - S.controlForm (ψ t - u t) (value p t)) := by
  refine integral_congr_ae ?_
  filter_upwards [expScaleLp_ae (-S.δ) T u, expScaleLp_ae (-S.δ) T u_d,
    expScaleLp_ae (-S.δ) T ψ, S.value_expScaleEvolution_ae S.δ T p] with t h1 h2 h3 h4
  rw [S.shiftedProblem_controlForm_apply]
  change (Real.exp (2 * S.δ * t) * S.lam) *
      ⟪expScaleLp (-S.δ) T u t - expScaleLp (-S.δ) T u_d t,
        expScaleLp (-S.δ) T ψ t - expScaleLp (-S.δ) T u t⟫_ℝ -
      S.controlForm (expScaleLp (-S.δ) T ψ t - expScaleLp (-S.δ) T u t)
        (value (S.expScaleEvolution S.δ T p) t) = _
  rw [h1, h2, h3, h4, ← smul_sub, ← smul_sub, real_inner_smul_left, real_inner_smul_right,
    S.controlForm_smul_left, S.controlForm_smul_right]
  have he1 : Real.exp (2 * S.δ * t) * (Real.exp (-S.δ * t) * Real.exp (-S.δ * t)) = 1 := by
    simpa [sq] using exp_two_mul_exp_neg_sq S.δ t
  have he2 : Real.exp (-S.δ * t) * Real.exp (S.δ * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  set iv := ⟪u t - u_d t, ψ t - u t⟫_ℝ; set bv := S.controlForm (ψ t - u t) (value p t)
  calc (Real.exp (2 * S.δ * t) * S.lam) * (Real.exp (-S.δ * t) * (Real.exp (-S.δ * t) * iv)) -
        Real.exp (-S.δ * t) * (Real.exp (S.δ * t) * bv)
      = (Real.exp (2 * S.δ * t) * (Real.exp (-S.δ * t) * Real.exp (-S.δ * t))) * (S.lam * iv) -
        (Real.exp (-S.δ * t) * Real.exp (S.δ * t)) * bv := by ring
    _ = S.lam * iv - bv := by rw [he1, he2, one_mul, one_mul]

/-- Control variational inequality equivalence under exponential scaling. -/
theorem isContControlOptimal_iff_transformed (T : ℝ)
    (u_a u_b : ℝ → EuclideanSpace ℝ (Fin m)) (u_d : ContControl m T)
    (p : TauCeti.EvolutionSpace S.embed 0 T) (u : ContControl m T) :
    S.shiftedProblem.IsWeightedContControlOptimal (fun t ↦ Real.exp (2 * S.δ * t) * S.lam) T
        (contAdmissibleSet T (expScaleFun (-S.δ) u_a) (expScaleFun (-S.δ) u_b))
        (expScaleControl (-S.δ) T u_d) (S.expScaleEvolution S.δ T p)
        (expScaleControl (-S.δ) T u) ↔
      S.IsContControlOptimal T (contAdmissibleSet T u_a u_b) u_d p u := by
  rw [← S.isWeightedContControlOptimal_const_iff, isWeightedContControlOptimal_iff,
    isWeightedContControlOptimal_iff, mem_contAdmissibleSet_expScaleControl_iff]
  refine and_congr Iff.rfl ⟨fun h ψ hψ ↦ ?_, fun h ψ' hψ' ↦ ?_⟩
  · exact (S.transformed_vi_integrand_eq u_d u ψ p) ▸
      h _ ((mem_contAdmissibleSet_expScaleControl_iff (-S.δ) T u_a u_b ψ).mpr hψ)
  · have hmem : expScaleControl S.δ T ψ' ∈ contAdmissibleSet T u_a u_b := by
      have h' := (mem_contAdmissibleSet_expScaleControl_iff (-S.δ) T u_a u_b
        (expScaleControl S.δ T ψ')).mp
      rw [expScaleControl_neg_add] at h'; exact h' hψ'
    have heq := S.transformed_vi_integrand_eq u_d u (expScaleControl S.δ T ψ') p
    rw [expScaleControl_neg_add] at heq
    exact heq.symm ▸ h (expScaleControl S.δ T ψ') hmem

private lemma terminal_adj_iff_aux (r T σ₂ : ℝ) (obsφ : H_D) (eφ pT yT y_dT : H) :
    ⟪eφ, Real.exp (r * T) • pT⟫_ℝ = (Real.exp (2 * r * T) * σ₂) *
        ⟪S.obsH (Real.exp (-r * T) • y_dT - Real.exp (-r * T) • yT), obsφ⟫_ℝ ↔
      ⟪eφ, pT⟫_ℝ = σ₂ * ⟪S.obsH (y_dT - yT), obsφ⟫_ℝ := by
  rw [← smul_sub, map_smul, real_inner_smul_left, real_inner_smul_right]
  have he : (Real.exp (2 * r * T) * σ₂) * (Real.exp (-r * T) * ⟪S.obsH (y_dT - yT), obsφ⟫_ℝ) =
      Real.exp (r * T) * (σ₂ * ⟪S.obsH (y_dT - yT), obsφ⟫_ℝ) := by
    calc _ = (Real.exp (2 * r * T) * Real.exp (-r * T)) * (σ₂ * ⟪S.obsH (y_dT - yT), obsφ⟫_ℝ) :=
        by ring
      _ = _ := by rw [exp_two_mul_exp_neg]
  rw [he]; exact ⟨fun h ↦ mul_left_cancel₀ (Real.exp_ne_zero _) h, fun h ↦ by rw [h]⟩

variable [CompleteSpace H]

private lemma shiftedProblem_weightedContCost (σ₁_fn : ℝ → ℝ) (σ₂_val : ℝ) (lam_fn : ℝ → ℝ)
    {T : ℝ} (hT : 0 < T) (y_d : ℝ → H) (u_d : ContControl m T)
    (y : TauCeti.EvolutionSpace S.embed 0 T) (u : ContControl m T) :
    S.shiftedProblem.weightedContCost σ₁_fn σ₂_val lam_fn hT y_d u_d y u =
      S.weightedContCost σ₁_fn σ₂_val lam_fn hT y_d u_d y u := by
  rw [weightedContCost_def, weightedContCost_def]

/-- Time-trace formula for `expScaleEvolution`:
`toContinuousMap hT (expScaleEvolution r T y) t = exp(r * t) • toContinuousMap hT y t`. -/
theorem toContinuousMap_expScaleEvolution (r : ℝ) {T : ℝ} (hT : 0 < T)
    (y : TauCeti.EvolutionSpace S.embed 0 T) (t : Icc (0 : ℝ) T) :
    toContinuousMap hT (S.expScaleEvolution r T y) t =
      Real.exp (r * (t : ℝ)) • toContinuousMap hT y t := by
  let w : C(Icc (0 : ℝ) T, H) :=
    ⟨fun s ↦ Real.exp (r * (s : ℝ)) • toContinuousMap hT y s,
      ((continuous_const.mul continuous_subtype_val).rexp).smul (toContinuousMap hT y).continuous⟩
  have hw : toContinuousMap hT (S.expScaleEvolution r T y) = w := by
    rw [TauCeti.EvolutionSpace.toContinuousMap_eq_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, S.value_expScaleEvolution_ae r T y,
      TauCeti.EvolutionSpace.value_ae_eq_toContinuousMap hT y] with s hs hsc hval
    rw [hsc, map_smul, hval, projIcc_of_mem hT.le (Ioo_subset_Icc_self hs)]; rfl
  rw [hw]; rfl

omit [CompleteSpace H] in
private lemma terminal_exp_cost_cancel (r T σ₂ : ℝ) (yhT yT dT : H)
    (htr : yhT = Real.exp (-r * T) • yT) :
    ((Real.exp (2 * r * T) * σ₂) / 2) * ‖S.obsH (yhT - Real.exp (-r * T) • dT)‖ ^ 2 =
      (σ₂ / 2) * ‖S.obsH (yT - dT)‖ ^ 2 := by
  rw [htr, ← smul_sub, map_smul,
    show (Real.exp (2 * r * T) * σ₂) / 2 = Real.exp (2 * r * T) * (σ₂ / 2) by ring,
    exp_sq_norm_cancel]

private lemma cost_eq_sum3_alg {a1 a2 b1 b2 c1 c2 : ℝ} (ha : a1 = a2) (hb : b1 = b2)
    (hc : c1 = c2) :
    (1 / 2) * a1 + b1 + (1 / 2) * c1 = (1 / 2) * a2 + b2 + (1 / 2) * c2 := by rw [ha, hb, hc]

/-- Exact cost identity between `(P_e)` and `(\hat{P}_e)`:
`J_e(y, u) = \hat{J}_e(\hat{y}, \hat{u})` for `ŷ = exp(-δ t) y`, `û = exp(-δ t) u`. -/
theorem contCost_eq_transformedCost {T : ℝ} (hT : 0 < T) (y_d : ℝ → H)
    (u_d : ContControl m T) (y : TauCeti.EvolutionSpace S.embed 0 T) (u : ContControl m T) :
    S.shiftedProblem.weightedContCost
        (fun t ↦ Real.exp (2 * S.δ * t) * S.σ₁) (Real.exp (2 * S.δ * T) * S.σ₂)
        (fun t ↦ Real.exp (2 * S.δ * t) * S.lam) hT (expScaleFun (-S.δ) y_d)
        (expScaleControl (-S.δ) T u_d) (S.expScaleEvolution (-S.δ) T y)
        (expScaleControl (-S.δ) T u) =
      S.contCostFunctional hT y_d u_d y u := by
  have htr : toContinuousMap hT (S.expScaleEvolution (-S.δ) T y) ⟨T, hT.le, le_rfl⟩ =
      Real.exp (-S.δ * T) • toContinuousMap hT y ⟨T, hT.le, le_rfl⟩ :=
    S.toContinuousMap_expScaleEvolution (-S.δ) hT y ⟨T, hT.le, le_rfl⟩
  have hs1 : (∫ t in Ioo 0 T, (Real.exp (2 * S.δ * t) * S.σ₁) * ‖S.obsH (S.embed
      (value (S.expScaleEvolution (-S.δ) T y) t) - expScaleFun (-S.δ) y_d t)‖ ^ 2) =
      ∫ t in Ioo 0 T, S.σ₁ * ‖S.obsH (S.embed (value y t) - y_d t)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [S.value_expScaleEvolution_ae (-S.δ) T y] with t ht
    rw [ht, expScaleFun_apply, map_smul, ← smul_sub, map_smul, exp_sq_norm_cancel]
  have hs2 := S.terminal_exp_cost_cancel S.δ T S.σ₂
    (toContinuousMap hT (S.expScaleEvolution (-S.δ) T y) ⟨T, hT.le, le_rfl⟩)
    (toContinuousMap hT y ⟨T, hT.le, le_rfl⟩) (y_d T) htr
  have hsu : (∫ t in Ioo 0 T, (Real.exp (2 * S.δ * t) * S.lam) *
      ‖expScaleControl (-S.δ) T u t - expScaleControl (-S.δ) T u_d t‖ ^ 2) =
      ∫ t in Ioo 0 T, S.lam * ‖u t - u_d t‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [expScaleLp_ae (-S.δ) T u, expScaleLp_ae (-S.δ) T u_d] with t htu htu_d
    change (Real.exp (2 * S.δ * t) * S.lam) *
      ‖expScaleLp (-S.δ) T u t - expScaleLp (-S.δ) T u_d t‖ ^ 2 = _
    rw [htu, htu_d, ← smul_sub, exp_sq_norm_cancel]
  rw [S.shiftedProblem_weightedContCost, weightedContCost_def,
    S.contCostFunctional_eq_weightedContCost, weightedContCost_def]
  exact cost_eq_sum3_alg hs1 hs2 hsu

/-- State-equation equivalence under exponential scaling: `ŷ = e^{-δt} y` solves the shifted
coercive state equation for `û = e^{-δt} u` iff `y` solves the Gårding state equation for `u`. -/
theorem isContStateSolution_iff_transformed {T : ℝ} (hT : 0 < T) (y₀ : H) (u : ContControl m T)
    (y : TauCeti.EvolutionSpace S.embed 0 T) :
    S.shiftedProblem.IsContStateSolution hT y₀ (expScaleControl (-S.δ) T u)
        (S.expScaleEvolution (-S.δ) T y) ↔ S.IsContStateSolution hT y₀ u y := by
  rw [S.shiftedProblem.isContStateSolution_iff, isContStateSolution_iff,
    S.toContinuousMap_expScaleEvolution (-S.δ) hT y ⟨0, le_rfl, hT.le⟩]
  simp only [mul_zero, Real.exp_zero, one_smul]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, S.transformed_state_ae u y] with t ht htr φ
    exact mul_left_cancel₀ (Real.exp_ne_zero _) (by rw [← (htr φ).1, ← (htr φ).2]; exact ht φ)
  · filter_upwards [h, S.transformed_state_ae u y] with t ht htr φ
    rw [(htr φ).1, (htr φ).2, ht φ]

omit [CompleteSpace H] in
private lemma terminal_adj_iff_of_eq (r T σ₂ : ℝ) (obsφ : H_D) (eφ phT yhT pT yT y_dT : H)
    (hpT : phT = Real.exp (r * T) • pT) (hyT : yhT = Real.exp (-r * T) • yT) :
    ⟪eφ, phT⟫_ℝ = (Real.exp (2 * r * T) * σ₂) *
        ⟪S.obsH (Real.exp (-r * T) • y_dT - yhT), obsφ⟫_ℝ ↔
      ⟪eφ, pT⟫_ℝ = σ₂ * ⟪S.obsH (y_dT - yT), obsφ⟫_ℝ := by
  rw [hpT, hyT]; exact S.terminal_adj_iff_aux r T σ₂ obsφ eφ pT yT y_dT

/-- Adjoint-equation equivalence under exponential scaling: `p̂ = e^{δt} p` solves the shifted
coercive time-weighted adjoint equation for `ŷ = e^{-δt} y` iff `p` solves the Gårding adjoint
equation for `y`. -/
theorem isContAdjointSolution_iff_transformed {T : ℝ} (hT : 0 < T) (y_d : ℝ → H)
    (y p : TauCeti.EvolutionSpace S.embed 0 T) :
    S.shiftedProblem.IsWeightedContAdjointSolution
        (fun t ↦ Real.exp (2 * S.δ * t) * S.σ₁) (Real.exp (2 * S.δ * T) * S.σ₂) hT
        (expScaleFun (-S.δ) y_d) (S.expScaleEvolution (-S.δ) T y)
        (S.expScaleEvolution S.δ T p) ↔ S.IsContAdjointSolution hT y_d y p := by
  rw [S.shiftedProblem.isWeightedContAdjointSolution_iff, isContAdjointSolution_def,
    isWeightedContAdjointSolution_iff]
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ (forall_congr' fun φ ↦ ?_)
  · filter_upwards [h, S.transformed_adj_ae y_d y p] with t ht htr φ
    exact mul_left_cancel₀ (Real.exp_ne_zero _) (by rw [← (htr φ).1, ← (htr φ).2]; exact ht φ)
  · filter_upwards [h, S.transformed_adj_ae y_d y p] with t ht htr φ
    rw [(htr φ).1, (htr φ).2, ht φ]
  · exact S.terminal_adj_iff_of_eq S.δ T S.σ₂ (S.obs φ) (S.embed φ) _ _ _ _ (y_d T)
      (S.toContinuousMap_expScaleEvolution S.δ hT p ⟨T, hT.le, le_rfl⟩)
      (S.toContinuousMap_expScaleEvolution (-S.δ) hT y ⟨T, hT.le, le_rfl⟩)

/-- **Section 4.1 equivalence (`(P_e) ↔ (\hat{P}_e)`)**: `(y, p, u)` solves the weakly coercive
optimality system `eq:OCPSystem` iff `(exp(-δ t) y, exp(δ t) p, exp(-δ t) u)` solves the
shifted coercive time-weighted optimality system `eq:TransformedOCPSystem`. -/
theorem isContOptimalityTriple_iff_transformed {T : ℝ} (hT : 0 < T)
    (u_a u_b : ℝ → EuclideanSpace ℝ (Fin m)) (y₀ : H) (y_d : ℝ → H) (u_d : ContControl m T)
    (y p : TauCeti.EvolutionSpace S.embed 0 T) (u : ContControl m T) :
    S.shiftedProblem.IsWeightedContOptimalityTriple
        (fun t ↦ Real.exp (2 * S.δ * t) * S.σ₁) (Real.exp (2 * S.δ * T) * S.σ₂)
        (fun t ↦ Real.exp (2 * S.δ * t) * S.lam) hT
        (contAdmissibleSet T (expScaleFun (-S.δ) u_a) (expScaleFun (-S.δ) u_b))
        y₀ (expScaleFun (-S.δ) y_d) (expScaleControl (-S.δ) T u_d)
        (S.expScaleEvolution (-S.δ) T y) (S.expScaleEvolution S.δ T p)
        (expScaleControl (-S.δ) T u) ↔
      S.IsContOptimalityTriple hT (contAdmissibleSet T u_a u_b) y₀ y_d u_d y p u := by
  rw [isWeightedContOptimalityTriple_iff, isContOptimalityTriple_iff]
  exact and_congr (S.isContStateSolution_iff_transformed hT y₀ u y)
    (and_congr (S.isContAdjointSolution_iff_transformed hT y_d y p)
      (S.isContControlOptimal_iff_transformed T u_a u_b u_d p u))

/-- Uniqueness of continuous parabolic state solutions under the general Gårding inequality
(`δ ≥ 0`), proved by lifting coercive (`δ = 0`) uniqueness from `S.shiftedProblem`. -/
theorem eq_of_isContStateSolution {T : ℝ} (hT : 0 < T) {y₀ : H} {u : ContControl m T}
    {y₁ y₂ : TauCeti.EvolutionSpace S.embed 0 T}
    (hy₁ : S.IsContStateSolution hT y₀ u y₁) (hy₂ : S.IsContStateSolution hT y₀ u y₂) :
    y₁ = y₂ := by
  have htr := S.shiftedProblem.eq_of_isContStateSolution_of_delta_eq_zero rfl hT
    ((S.isContStateSolution_iff_transformed hT y₀ u y₁).mpr hy₁)
    ((S.isContStateSolution_iff_transformed hT y₀ u y₂).mpr hy₂)
  have h1 : S.expScaleEvolution S.δ T (S.expScaleEvolution (-S.δ) T y₁) = y₁ := by
    simpa only [neg_neg] using S.expScaleEvolution_neg_add (-S.δ) T y₁
  have h2 : S.expScaleEvolution S.δ T (S.expScaleEvolution (-S.δ) T y₂) = y₂ := by
    simpa only [neg_neg] using S.expScaleEvolution_neg_add (-S.δ) T y₂
  exact h1.symm.trans ((congr_arg (S.expScaleEvolution S.δ T) htr).trans h2)

/-- Uniqueness of continuous adjoint solutions under the general Gårding inequality (`δ ≥ 0`),
proved by lifting coercive (`δ = 0`) weighted adjoint uniqueness from `S.shiftedProblem`. -/
theorem eq_of_isContAdjointSolution {T : ℝ} (hT : 0 < T) {y_d : ℝ → H}
    {y p₁ p₂ : TauCeti.EvolutionSpace S.embed 0 T}
    (hp₁ : S.IsContAdjointSolution hT y_d y p₁) (hp₂ : S.IsContAdjointSolution hT y_d y p₂) :
    p₁ = p₂ := by
  have htr := S.shiftedProblem.eq_of_isWeightedContAdjointSolution_of_delta_eq_zero rfl hT
    ((S.isContAdjointSolution_iff_transformed hT y_d y p₁).mpr hp₁)
    ((S.isContAdjointSolution_iff_transformed hT y_d y p₂).mpr hp₂)
  have hinj := congr_arg (S.expScaleEvolution (-S.δ) T) htr
  simpa only [S.expScaleEvolution_neg_add S.δ T] using hinj

/-- Uniqueness of the continuous first-order optimality triple `(y, p, u)` for `(P_e)` under the
general Gårding inequality (`δ ≥ 0`). -/
theorem eq_of_isContOptimalityTriple {T : ℝ} (hT : 0 < T) {U_ad : Set (ContControl m T)}
    {y₀ : H} {y_d : ℝ → H} (hy_d : MemLp y_d 2 (volume.restrict (Ioo 0 T)))
    {u_d u u' : ContControl m T} {y y' p p' : TauCeti.EvolutionSpace S.embed 0 T}
    (hopt : S.IsContOptimalityTriple hT U_ad y₀ y_d u_d y p u)
    (hopt' : S.IsContOptimalityTriple hT U_ad y₀ y_d u_d y' p' u') :
    y = y' ∧ p = p' ∧ u = u' := by
  have hu : u = u' := S.contControl_eq_of_isContOptimalityTriple hT hy_d hopt hopt'
  obtain ⟨hy1, hp1, -⟩ := (S.isContOptimalityTriple_iff hT U_ad y₀ y_d u_d y p u).mp hopt
  obtain ⟨hy2, hp2, -⟩ := (S.isContOptimalityTriple_iff hT U_ad y₀ y_d u_d y' p' u').mp hopt'
  have hy : y = y' := S.eq_of_isContStateSolution hT hy1 (hu ▸ hy2)
  have hp : p = p' := S.eq_of_isContAdjointSolution hT hp1 (hy ▸ hp2)
  exact ⟨hy, hp, hu⟩

end ExponentialTransform

end ContinuousParabolicOcp

end Papers.arxiv_2111_00597
