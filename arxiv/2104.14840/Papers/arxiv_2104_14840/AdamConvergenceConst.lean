module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_14840.AdamFamily

/-!
# Constant-Schedule Non-Convex Convergence of Adam-Style Algorithms

Formalizes the stochastic trajectory accessors, one-step SEMA/descent inequalities, and
Section 4, Theorem 1 (`\label{thm:2}`, Appendix C) of Guo–Xu–Yin–Jin–Yang (`arXiv:2104.14840v7`)
for Algorithm 1 (ASA) over `EuclideanSpace ℝ (Fin d)` with constant hyperparameters, under
standard Lean axioms. Re-exported by `Papers.«arxiv-2104.14840».AdamConvergence`.

## Main declarations

* **Trajectory accessors**: `Papers.«arxiv-2104.14840».asaX`,
  `Papers.«arxiv-2104.14840».asaV`, `Papers.«arxiv-2104.14840».asaGradErr` and their `_def` /
  `_zero` / `_succ` / `_apply` / `_nonneg` lemmas.
* **One-step ASA trajectory inequalities**: `Papers.«arxiv-2104.14840».integral_asa_vel_sq_le`,
  `Papers.«arxiv-2104.14840».integral_asa_sema_step_le_sharp`,
  `Papers.«arxiv-2104.14840».integral_asa_descent_sum_le`.
* **Constant-schedule convergence (Theorem 1, Appendix C)**:
  `Papers.«arxiv-2104.14840».asa_const_avg_grad_sq_le`,
  `Papers.«arxiv-2104.14840».asa_const_convergence_grad`,
  `Papers.«arxiv-2104.14840».asa_const_isEpsStationary`,
  `Papers.«arxiv-2104.14840».asa_const_avg_var_le`,
  `Papers.«arxiv-2104.14840».asa_const_convergence_var`.

## Source correspondence

From `main.tex` (`arXiv:2104.14840v7`):

* Section 4, Theorem 1 (`\label{thm:2}`, `lines 573–579`) and Appendix C (`lines 891–938`):
  `Papers.«arxiv-2104.14840».asa_const_avg_grad_sq_le`,
  `Papers.«arxiv-2104.14840».asa_const_convergence_grad`,
  `Papers.«arxiv-2104.14840».asa_const_isEpsStationary`,
  `Papers.«arxiv-2104.14840».asa_const_avg_var_le`,
  `Papers.«arxiv-2104.14840».asa_const_convergence_var`.

## Formalization notes

* Theorem 1 (`\label{thm:2}`, `line 574`) omits `γ ≤ 1`, `γ ≤ c_l / (8 * c_u * σ ^ 2 * c)`
  (used in Appendix C `line 918`), and `η ≤ c_l / (2 * L_F * c_u ^ 2)` (commented out in source
  `line 574`, needed for Lemma 2). See `exists_thm1_unbounded_c_counterexample` in
  `Papers.«arxiv-2104.14840».AdamConvergence`.
* Appendix C (`lines 931–932`) bounds `(c_l / (2 * c_u)) * ‖v_{t+1}‖ ^ 2` by
  `(1 / 2) * Δ_t + (1 / 2) * ‖∇F(x_t)‖ ^ 2`, omitting the factor `2` from
  `‖v_{t+1}‖ ^ 2 ≤ 2 * Δ_t + 2 * ‖∇F(x_t)‖ ^ 2`. Tightening the constant factors by `2`
  (`γ ≤ c_l / (16 * c_u * σ ^ 2 * c)`, `η ≤ min (γ √c_l / (4 L_F √(c_u ^ 3))) (1 / (2 L_F c_u))`)
  restores both conclusions (`asa_const_convergence_var`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2104_14840

/-! ### Stochastic ASA trajectory accessors and one-step inequalities -/

section TrajectorySetup

variable {Ω : Type*} {d : ℕ} (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)) (β η : ℕ → ℝ)
  (s O : ℕ → Ω → EuclideanSpace ℝ (Fin d))

/-- Stochastic iterate `x t ω` of Algorithm 1 (ASA) on `EuclideanSpace ℝ (Fin d)`. -/
def asaX (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (asaSeq (x₀ ω) (v₀ ω) β η (fun k ↦ s k ω) (fun k ↦ O k ω) t).1

/-- Defining formula for `Papers.«arxiv-2104.14840».asaX`. -/
theorem asaX_def (t : ℕ) (ω : Ω) :
    asaX x₀ v₀ β η s O t ω = (asaSeq (x₀ ω) (v₀ ω) β η (fun k ↦ s k ω) (fun k ↦ O k ω) t).1 := rfl

/-- Evaluation of `Papers.«arxiv-2104.14840».asaX` at `t = 0`. -/
@[simp, grind =]
theorem asaX_zero (ω : Ω) : asaX x₀ v₀ β η s O 0 ω = x₀ ω := rfl

/-- Stochastic momentum velocity `v t ω` of Algorithm 1 (ASA) on `EuclideanSpace ℝ (Fin d)`. -/
def asaV (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (asaSeq (x₀ ω) (v₀ ω) β η (fun k ↦ s k ω) (fun k ↦ O k ω) t).2

/-- Defining formula for `Papers.«arxiv-2104.14840».asaV`. -/
theorem asaV_def (t : ℕ) (ω : Ω) :
    asaV x₀ v₀ β η s O t ω = (asaSeq (x₀ ω) (v₀ ω) β η (fun k ↦ s k ω) (fun k ↦ O k ω) t).2 := rfl

/-- Evaluation of `Papers.«arxiv-2104.14840».asaV` at `t = 0`. -/
@[simp, grind =]
theorem asaV_zero (ω : Ω) : asaV x₀ v₀ β η s O 0 ω = v₀ ω := rfl

/-- One-step iterate update for `asaX`. -/
theorem asaX_succ (t : ℕ) (ω : Ω) : asaX x₀ v₀ β η s O (t + 1) ω =
    asaX x₀ v₀ β η s O t ω - η t • hadamard (s t ω) (asaV x₀ v₀ β η s O (t + 1) ω) := rfl

/-- One-step velocity update for `asaV`. -/
theorem asaV_succ (t : ℕ) (ω : Ω) : asaV x₀ v₀ β η s O (t + 1) ω =
    β t • asaV x₀ v₀ β η s O t ω + (1 - β t) • O t ω := rfl

/-- Squared SEMA gradient-estimation error `Δ t ω = ‖v (t + 1) ω - gradF (x t ω)‖ ^ 2`. -/
def asaGradErr (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)) (β η : ℕ → ℝ)
    (s O : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℝ :=
  ‖asaV x₀ v₀ β η s O (t + 1) ω - gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2

/-- Defining formula for `Papers.«arxiv-2104.14840».asaGradErr`. -/
theorem asaGradErr_def (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (ω : Ω) : asaGradErr gradF x₀ v₀ β η s O t ω =
      ‖asaV x₀ v₀ β η s O (t + 1) ω - gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2 := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2104.14840».asaGradErr`. -/
@[simp, grind =]
theorem asaGradErr_apply (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (ω : Ω) : asaGradErr gradF x₀ v₀ β η s O t ω =
      ‖asaV x₀ v₀ β η s O (t + 1) ω - gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2 := rfl

/-- Nonnegativity of `Papers.«arxiv-2104.14840».asaGradErr`. -/
theorem asaGradErr_nonneg (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (ω : Ω) : 0 ≤ asaGradErr gradF x₀ v₀ β η s O t ω :=
  sq_nonneg _

end TrajectorySetup

section OneStepHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m} {L_F c_l c_u σ c F_star Δ_F : ℝ}
  {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {s O : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := norm_add_sq_young (a := 1) zero_lt_one u v; norm_num at h; exact h

/-- Expected squared velocity bound `E‖v (t + 1)‖ ^ 2 ≤ 2 E[Δ t] + 2 E‖∇F(x t)‖ ^ 2`. -/
theorem integral_asa_vel_sq_le {β η : ℕ → ℝ} (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t)) (hO_L2 : ∀ t, MemLp (O t) 2 P) (t : ℕ) :
    ∫ ω, ‖asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2 ∂P ≤
      2 * ∫ ω, asaGradErr gradF x₀ v₀ β η s O t ω ∂P +
        2 * ∫ ω, ‖gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2 ∂P := by
  have hxt := (memLp_asaSeq (β := β) (η := η) hx₀_L2 hv₀_L2 hs_bd hs_meas hO_L2 t).1
  have hvt1 := (memLp_asaSeq (β := β) (η := η) hx₀_L2 hv₀_L2 hs_bd hs_meas hO_L2 (t + 1)).2
  have hgt := memLp_grad_of_hasLipschitzGrad hF hxt
  have hv_int : Integrable (fun ω ↦ ‖asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2) P :=
    hvt1.integrable_norm_pow (by norm_num)
  have hΔ_int : Integrable (fun ω ↦ asaGradErr gradF x₀ v₀ β η s O t ω) P :=
    (hvt1.sub hgt).integrable_norm_pow (by norm_num)
  have hg_int : Integrable (fun ω ↦ ‖gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2) P :=
    hgt.integrable_norm_pow (by norm_num)
  have hpt : ∀ ω, ‖asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2 ≤
      2 * asaGradErr gradF x₀ v₀ β η s O t ω +
        2 * ‖gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2 := fun ω ↦ by
    rw [asaGradErr_apply]
    simpa only [sub_add_cancel] using norm_add_sq_le_two_mul
      (asaV x₀ v₀ β η s O (t + 1) ω - gradF (asaX x₀ v₀ β η s O t ω))
      (gradF (asaX x₀ v₀ β η s O t ω))
  have hmono := integral_mono hv_int ((hΔ_int.const_mul 2).add (hg_int.const_mul 2)) hpt
  refine hmono.trans_eq ?_
  change ∫ ω, (2 * asaGradErr gradF x₀ v₀ β η s O t ω +
      2 * ‖gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2) ∂P = _
  rw [integral_add (hΔ_int.const_mul 2) (hg_int.const_mul 2), integral_const_mul,
    integral_const_mul]

private lemma integral_asa_grad_succ_sq_le {β η : ℕ → ℝ}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P)
    (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t)) (hO_L2 : ∀ t, MemLp (O t) 2 P) (t : ℕ) :
    ∫ ω, ‖gradF (asaX x₀ v₀ β η s O (t + 1) ω)‖ ^ 2 ∂P ≤
      2 * ∫ ω, ‖gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2 ∂P +
        2 * L_F ^ 2 * η t ^ 2 * c_u ^ 2 * ∫ ω, ‖asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2 ∂P := by
  have hxt := (memLp_asaSeq (β := β) (η := η) hx₀_L2 hv₀_L2 hs_bd hs_meas hO_L2 t).1
  have hxt1 := (memLp_asaSeq (β := β) (η := η) hx₀_L2 hv₀_L2 hs_bd hs_meas hO_L2 (t + 1)).1
  have hvt1 := (memLp_asaSeq (β := β) (η := η) hx₀_L2 hv₀_L2 hs_bd hs_meas hO_L2 (t + 1)).2
  have hg1_int : Integrable (fun ω ↦ ‖gradF (asaX x₀ v₀ β η s O (t + 1) ω)‖ ^ 2) P :=
    (memLp_grad_of_hasLipschitzGrad hF hxt1).integrable_norm_pow (by norm_num)
  have hg_int : Integrable (fun ω ↦ ‖gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2) P :=
    (memLp_grad_of_hasLipschitzGrad hF hxt).integrable_norm_pow (by norm_num)
  have hv_int : Integrable (fun ω ↦ ‖asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2) P :=
    hvt1.integrable_norm_pow (by norm_num)
  have hmono := integral_mono hg1_int
    ((hg_int.const_mul 2).add (hv_int.const_mul (2 * L_F ^ 2 * η t ^ 2 * c_u ^ 2))) fun ω ↦ by
      have hy : ‖gradF (asaX x₀ v₀ β η s O (t + 1) ω)‖ ^ 2 ≤
          2 * ‖gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2 +
            2 * ‖gradF (asaX x₀ v₀ β η s O (t + 1) ω) - gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_le_two_mul
          (gradF (asaX x₀ v₀ β η s O t ω))
          (gradF (asaX x₀ v₀ β η s O (t + 1) ω) - gradF (asaX x₀ v₀ β η s O t ω))
      have hlip_sq : ‖gradF (asaX x₀ v₀ β η s O (t + 1) ω) - gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2 ≤
          L_F ^ 2 * ‖asaX x₀ v₀ β η s O (t + 1) ω - asaX x₀ v₀ β η s O t ω‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          (hF.lipschitz (asaX x₀ v₀ β η s O (t + 1) ω) (asaX x₀ v₀ β η s O t ω)) 2
      have hstep : ‖asaX x₀ v₀ β η s O (t + 1) ω - asaX x₀ v₀ β η s O t ω‖ ^ 2 ≤
          η t ^ 2 * c_u ^ 2 * ‖asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2 :=
        norm_asaSeq_fst_succ_sub_sq_le (x₀ ω) (v₀ ω) β η (fun k ↦ O k ω)
          (hs_bd.isAdaptiveScalingBound ω) t
      have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg L_F)
      simp only [Pi.add_apply]; linarith
  refine hmono.trans_eq ?_
  change ∫ ω, (2 * ‖gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2 +
      (2 * L_F ^ 2 * η t ^ 2 * c_u ^ 2) * ‖asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2) ∂P = _
  rw [integral_add (hg_int.const_mul 2) (hv_int.const_mul _), integral_const_mul,
    integral_const_mul]

/-- Sharp one-step SEMA recursion for the stochastic ASA trajectory with affine-variance
oracle `IsFilteredAffineVarOracle`. -/
theorem integral_asa_sema_step_le_sharp {γ η : ℕ → ℝ}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
    (hO_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O t))
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (horacle : IsFilteredAffineVarOracle P ℱ gradF (asaX x₀ v₀ (fun k ↦ 1 - γ k) η s O) O σ c)
    {t : ℕ} (hγ_pos : 0 < γ (t + 1)) (hγ_le : γ (t + 1) ≤ 1) :
    ∫ ω, asaGradErr gradF x₀ v₀ (fun k ↦ 1 - γ k) η s O (t + 1) ω ∂P ≤
      (1 - γ (t + 1)) * ∫ ω, asaGradErr gradF x₀ v₀ (fun k ↦ 1 - γ k) η s O t ω ∂P +
        γ (t + 1) ^ 2 * σ ^ 2 +
        2 * γ (t + 1) ^ 2 * σ ^ 2 * c *
          ∫ ω, ‖gradF (asaX x₀ v₀ (fun k ↦ 1 - γ k) η s O t ω)‖ ^ 2 ∂P +
        (L_F ^ 2 * η t ^ 2 * c_u ^ 2 / γ (t + 1) +
          2 * γ (t + 1) ^ 2 * σ ^ 2 * c * L_F ^ 2 * η t ^ 2 * c_u ^ 2) *
          ∫ ω, ‖asaV x₀ v₀ (fun k ↦ 1 - γ k) η s O (t + 1) ω‖ ^ 2 ∂P := by
  let β : ℕ → ℝ := fun k ↦ 1 - γ k
  have hO_L2 : ∀ k, MemLp (O k) 2 P := fun k ↦ (horacle.2.2 k).1
  have hmeas1 := stronglyMeasurable_asaSeq (β := β) (η := η) hx₀_meas hv₀_meas hs_meas hO_meas
    (t + 1)
  have hL2_t := memLp_asaSeq (β := β) (η := η) hx₀_L2 hv₀_L2 hs_bd hs_meas hO_L2 t
  have hL2_t1 := memLp_asaSeq (β := β) (η := η) hx₀_L2 hv₀_L2 hs_bd hs_meas hO_L2 (t + 1)
  have hsema := integral_sema_step_le_sharp (P := P) (ℱ := ℱ) (t := t + 1) (γ := γ (t + 1))
    (L := L_F) (h := gradF) hγ_pos hγ_le hF.nonneg hF.lipschitz
    (x_prev := asaX x₀ v₀ β η s O t) (x_curr := asaX x₀ v₀ β η s O (t + 1))
    (z_curr := asaV x₀ v₀ β η s O (t + 1)) (z_next := asaV x₀ v₀ β η s O (t + 2))
    (O_curr := O (t + 1)) hmeas1.1 hmeas1.2 hL2_t.1 hL2_t1.1 hL2_t1.2 (hO_L2 (t + 1))
    (horacle.2.2 (t + 1)).2.1
    (Eventually.of_forall fun ω ↦ by rw [asaV_succ]; simp only [β, sub_sub_cancel])
  have hvar := integral_sq_sub_le_of_isFilteredAffineVarOracle horacle (t := t + 1)
    (memLp_grad_of_hasLipschitzGrad hF hL2_t1.1)
  have hdx_int : Integrable (fun ω ↦ ‖asaX x₀ v₀ β η s O (t + 1) ω - asaX x₀ v₀ β η s O t ω‖ ^ 2)
      P := (hL2_t1.1.sub hL2_t.1).integrable_norm_pow (by norm_num)
  have hv_int : Integrable (fun ω ↦ ‖asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2) P :=
    hL2_t1.2.integrable_norm_pow (by norm_num)
  have hdx_le : ∫ ω, ‖asaX x₀ v₀ β η s O (t + 1) ω - asaX x₀ v₀ β η s O t ω‖ ^ 2 ∂P ≤
      η t ^ 2 * c_u ^ 2 * ∫ ω, ‖asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2 ∂P := by
    simpa only [integral_const_mul] using integral_mono hdx_int
      (hv_int.const_mul (η t ^ 2 * c_u ^ 2)) fun ω ↦
        norm_asaSeq_fst_succ_sub_sq_le (x₀ ω) (v₀ ω) β η (fun k ↦ O k ω)
          (hs_bd.isAdaptiveScalingBound ω) t
  have hg_succ := integral_asa_grad_succ_sq_le (β := β) (η := η) hF hx₀_L2 hv₀_L2 hs_bd hs_meas
    hO_L2 t
  have h1 := mul_le_mul_of_nonneg_left hvar (sq_nonneg (γ (t + 1)))
  have h2 := mul_le_mul_of_nonneg_left hg_succ
    (mul_nonneg (mul_nonneg (sq_nonneg (γ (t + 1))) (sq_nonneg σ)) horacle.2.1.le)
  have h3 : L_F ^ 2 * (∫ ω, ‖asaX x₀ v₀ β η s O (t + 1) ω - asaX x₀ v₀ β η s O t ω‖ ^ 2 ∂P) /
        γ (t + 1) ≤ (L_F ^ 2 * η t ^ 2 * c_u ^ 2 / γ (t + 1)) *
          ∫ ω, ‖asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2 ∂P :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdx_le (sq_nonneg L_F))
      hγ_pos.le).trans_eq (by ring)
  simp only [asaGradErr_def]; linarith

/-- Telescoped smooth adaptive descent inequality for the stochastic ASA trajectory over
`0, …, T`. -/
theorem integral_asa_descent_sum_le {β η : ℕ → ℝ} (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t)) (hO_L2 : ∀ t, MemLp (O t) 2 P)
    (hF_min : ∀ z, F_star ≤ F z) (hΔF : ∫ ω, (F (x₀ ω) - F_star) ∂P ≤ Δ_F)
    {T : ℕ} (hη_nn : ∀ t ≤ T, 0 ≤ η t) (hηL : ∀ t ≤ T, η t * L_F ≤ c_l / (2 * c_u ^ 2)) :
    ∑ t ∈ Finset.range (T + 1),
        (η t * c_l / 2) * ∫ ω, ‖gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2 ∂P ≤
      Δ_F - ∑ t ∈ Finset.range (T + 1),
          (η t * c_l / 4) * ∫ ω, ‖asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2 ∂P +
        ∑ t ∈ Finset.range (T + 1),
          (η t * c_u / 2) * ∫ ω, asaGradErr gradF x₀ v₀ β η s O t ω ∂P := by
  have hsum :
      ∑ t ∈ Finset.range (T + 1),
          (η t * c_l / 2) * ∫ ω, ‖gradF (asaX x₀ v₀ β η s O t ω)‖ ^ 2 ∂P ≤
        ∑ t ∈ Finset.range (T + 1),
          ((∫ ω, F (asaX x₀ v₀ β η s O t ω) ∂P - ∫ ω, F (asaX x₀ v₀ β η s O (t + 1) ω) ∂P) -
            (η t * c_l / 4) * ∫ ω, ‖asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2 ∂P +
            (η t * c_u / 2) * ∫ ω, asaGradErr gradF x₀ v₀ β η s O t ω ∂P) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hdesc := integral_smooth_adaptive_descent_le (P := P) hF hs_bd.1 hs_bd.2.1
      (hη_nn t hle) (hηL t hle) (x := asaX x₀ v₀ β η s O t) (x_next := asaX x₀ v₀ β η s O (t + 1))
      (v_next := asaV x₀ v₀ β η s O (t + 1)) (s := s t)
      (memLp_asaSeq (β := β) (η := η) hx₀_L2 hv₀_L2 hs_bd hs_meas hO_L2 t).1
      (memLp_asaSeq (β := β) (η := η) hx₀_L2 hv₀_L2 hs_bd hs_meas hO_L2 (t + 1)).2
      ((hs_meas t).mono (ℱ.le (t + 1))).aestronglyMeasurable
      (Eventually.of_forall fun ω i ↦ hs_bd.2.2 t ω i)
      (Eventually.of_forall fun ω ↦ asaX_succ x₀ v₀ β η s O t ω)
    have hsymm : (fun ω ↦ ‖gradF (asaX x₀ v₀ β η s O t ω) - asaV x₀ v₀ β η s O (t + 1) ω‖ ^ 2) =
        fun ω ↦ asaGradErr gradF x₀ v₀ β η s O t ω := by
      ext ω; rw [asaGradErr_apply, norm_sub_rev]
    rw [hsymm] at hdesc; linarith
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun k ↦ ∫ ω, F (asaX x₀ v₀ β η s O k ω) ∂P) (T + 1)] at hsum
  have hFT_int : Integrable (fun ω ↦ F (asaX x₀ v₀ β η s O (T + 1) ω)) P :=
    integrable_comp_of_hasLipschitzGrad hF
      (memLp_asaSeq (β := β) (η := η) hx₀_L2 hv₀_L2 hs_bd hs_meas hO_L2 (T + 1)).1
  have hFT_ge : F_star ≤ ∫ ω, F (asaX x₀ v₀ β η s O (T + 1) ω) ∂P := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const F_star) hFT_int fun ω ↦ hF_min _
  have hF0_le : ∫ ω, F (asaX x₀ v₀ β η s O 0 ω) ∂P - F_star ≤ Δ_F := by
    simpa only [asaX_zero, integral_sub (integrable_comp_of_hasLipschitzGrad hF hx₀_L2)
      (integrable_const F_star), integral_const, probReal_univ, one_smul] using hΔF
  linarith

end OneStepHelpers

/-! ### Theorem 1: Convergence of ASA with constant hyperparameters (Appendix C) -/

section ConstantSchedule

variable {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m} {L_F c_l c_u σ c γ η F_star Δ_F ε : ℝ}
  {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {s O : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  (hF : TauCeti.HasLipschitzGrad L_F F gradF)
  (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
  (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
  (hO_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O t))
  (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
  (horacle : IsFilteredAffineVarOracle P ℱ gradF
    (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O) O σ c)

include hF hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2 hs_bd horacle

private lemma asa_const_sum_var_le (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1),
        ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω ∂P ≤
      (∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P) / γ +
        2 * γ * σ ^ 2 * ((T : ℝ) + 1) +
        4 * γ * σ ^ 2 * c * ∑ t ∈ Finset.range (T + 1),
          ∫ ω, ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2 ∂P +
        (L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ ^ 2 +
          4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2) *
          ∑ t ∈ Finset.range (T + 1),
            ∫ ω, ‖asaV x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O (t + 1) ω‖ ^ 2 ∂P := by
  have hsum := sum_le_of_one_step_geom_decay (T := T) hγ_pos
    (a := fun t ↦ ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω ∂P)
    (b := fun t ↦ 2 * γ ^ 2 * σ ^ 2 +
      4 * γ ^ 2 * σ ^ 2 * c * ∫ ω, ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2 ∂P +
      (L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ + 4 * γ ^ 2 * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2) *
        ∫ ω, ‖asaV x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O (t + 1) ω‖ ^ 2 ∂P)
    (integral_nonneg fun _ ↦ sq_nonneg _)
    (fun t _ ↦ by
      have h := integral_asa_sema_step_le_sharp (γ := fun _ ↦ γ) (η := fun _ ↦ η) hF hx₀_meas
        hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2 hs_bd horacle (t := t) hγ_pos hγ_le
      have h1 : 0 ≤ γ ^ 2 * σ ^ 2 := by positivity
      have h2 : 0 ≤ 2 * γ ^ 2 * σ ^ 2 * c *
          ∫ ω, ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2 ∂P := by
        have := horacle.2.1.le; have := integral_nonneg (μ := P) fun ω ↦
          sq_nonneg ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖
        positivity
      have h3 : 0 ≤ 2 * γ ^ 2 * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2 *
          ∫ ω, ‖asaV x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O (t + 1) ω‖ ^ 2 ∂P := by
        have := horacle.2.1.le; have := integral_nonneg (μ := P) fun ω ↦
          sq_nonneg ‖asaV x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O (t + 1) ω‖
        positivity
      linarith)
  refine hsum.trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← Finset.mul_sum]
  field_simp [hγ_pos.ne']; ring

/-- **Master non-asymptotic gradient bound for constant-schedule ASA:** under `L_F`-smoothness,
`IsStochasticAdaptiveBound s c_l c_u`, `IsFilteredAffineVarOracle`, `0 < γ ≤ 1`, `0 < η`,
`η * L_F ≤ c_l / (2 * c_u ^ 2)`, `2 * c_u * γ * σ ^ 2 * c ≤ c_l / 4`,
`L_F ^ 2 * η ^ 2 * c_u ^ 3 / (2 * γ ^ 2) ≤ c_l / 8`, and `2 * L_F ^ 2 * η ^ 2 * c_u ^ 2 ≤ 1`,
the average expected squared gradient norm over `0, …, T` satisfies the explicit `O(1/T + γ)`
bound. -/
theorem asa_const_avg_grad_sq_le (hF_min : ∀ z, F_star ≤ F z)
    (hΔF : ∫ ω, (F (x₀ ω) - F_star) ∂P ≤ Δ_F)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hη_pos : 0 < η)
    (hηL : η * L_F ≤ c_l / (2 * c_u ^ 2)) (hγc : 2 * c_u * γ * σ ^ 2 * c ≤ c_l / 4)
    (hη_γ : L_F ^ 2 * η ^ 2 * c_u ^ 3 / (2 * γ ^ 2) ≤ c_l / 8)
    (hη_sq : 2 * L_F ^ 2 * η ^ 2 * c_u ^ 2 ≤ 1) (T : ℕ) :
    (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2 ∂P ≤
      (2 * c_u * ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P) /
          (γ * c_l * ((T : ℝ) + 1)) +
        (4 * Δ_F) / (η * c_l * ((T : ℝ) + 1)) + 4 * γ * σ ^ 2 * (c_u / c_l) := by
  have hdesc := integral_asa_descent_sum_le (β := fun _ ↦ 1 - γ) (η := fun _ ↦ η) hF hx₀_L2 hv₀_L2
    hs_bd hs_meas (fun t ↦ (horacle.2.2 t).1) hF_min hΔF (T := T)
    (fun _ _ ↦ hη_pos.le) (fun _ _ ↦ hηL)
  have hvar := asa_const_sum_var_le hF hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2 hs_bd
    horacle hγ_pos hγ_le T
  simp only [← Finset.mul_sum] at hdesc
  set Sg : ℝ := ∑ t ∈ Finset.range (T + 1),
    ∫ ω, ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2 ∂P
  set Sv : ℝ := ∑ t ∈ Finset.range (T + 1),
    ∫ ω, ‖asaV x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O (t + 1) ω‖ ^ 2 ∂P
  set SΔ : ℝ := ∑ t ∈ Finset.range (T + 1),
    ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω ∂P
  set EΔ₀ : ℝ := ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P
  have hSg_nn : 0 ≤ Sg := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hSv_nn : 0 ≤ Sv := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hcu_pos : 0 < c_u := hs_bd.1.trans_le hs_bd.2.1
  have hvar_mul := mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ η * c_u / 2)
  have hcoeff_v : (η * c_u / 2) * (L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ ^ 2 +
      4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2) ≤ η * c_l / 4 := by
    have h1 : (η * c_u / 2) * (L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ ^ 2) =
        η * (L_F ^ 2 * η ^ 2 * c_u ^ 3 / (2 * γ ^ 2)) := by ring
    have h2 : (η * c_u / 2) * (4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2) =
        η * ((2 * c_u * γ * σ ^ 2 * c) * (L_F ^ 2 * η ^ 2 * c_u ^ 2)) := by ring
    have hprod : (2 * c_u * γ * σ ^ 2 * c) * (L_F ^ 2 * η ^ 2 * c_u ^ 2) ≤ c_l / 8 := by
      have hc_nn : 0 ≤ c := horacle.2.1.le
      calc (2 * c_u * γ * σ ^ 2 * c) * (L_F ^ 2 * η ^ 2 * c_u ^ 2)
          ≤ (c_l / 4) * (1 / 2) :=
            mul_le_mul hγc (by linarith) (by positivity) (by linarith [hs_bd.1])
        _ = c_l / 8 := by ring
    rw [mul_add, h1, h2]; nlinarith
  have hSv_cancel := mul_le_mul_of_nonneg_right hcoeff_v hSv_nn
  have hSg_rhs : (η * c_u / 2) * (4 * γ * σ ^ 2 * c) * Sg ≤ (η * c_l / 4) * Sg :=
    mul_le_mul_of_nonneg_right (by nlinarith : (η * c_u / 2) * (4 * γ * σ ^ 2 * c) ≤ η * c_l / 4)
      hSg_nn
  have hcomb : (η * c_l / 4) * Sg ≤
      Δ_F + (η * c_u / 2) * (EΔ₀ / γ) + (η * c_u / 2) * (2 * γ * σ ^ 2 * ((T : ℝ) + 1)) := by
    change (η * c_l / 2) * Sg ≤ Δ_F - (η * c_l / 4) * Sv + (η * c_u / 2) * SΔ at hdesc
    change (η * c_u / 2) * SΔ ≤ (η * c_u / 2) * (EΔ₀ / γ + 2 * γ * σ ^ 2 * ((T : ℝ) + 1) +
      4 * γ * σ ^ 2 * c * Sg + (L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ ^ 2 +
        4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2) * Sv) at hvar_mul
    linarith
  have hden_pos : 0 < (η * c_l / 4) * ((T : ℝ) + 1) := by have := hs_bd.1; positivity
  have hdiv := div_le_div_of_nonneg_right hcomb hden_pos.le
  have hT_ne : ((T : ℝ) + 1) ≠ 0 := by positivity
  refine (le_of_eq ?_).trans (hdiv.trans_eq ?_)
  · field_simp [hη_pos.ne', hs_bd.1.ne', hT_ne]
  · field_simp [hη_pos.ne', hs_bd.1.ne', hγ_pos.ne', hT_ne]; ring

/-- **Constant-schedule ASA gradient convergence (`ε ^ 2` rate):** under the explicit parameter
bounds `γ ≤ min (ε ^ 2 * c_l / (12 * σ ^ 2 * c_u)) (min 1 (c_l / (8 * c_u * σ ^ 2 * c)))`,
`η ≤ min (γ * √c_l / (2 * L_F * √(c_u ^ 3))) (min (1 / (√2 * L_F * c_u))`
`(c_l / (2 * L_F * c_u ^ 2)))`, and
`T + 1 ≥ max (6 * EΔ₀ * c_u / (γ * ε ^ 2 * c_l)) (12 * Δ_F / (η * ε ^ 2 * c_l))`, the average
expected squared gradient norm over `0, …, T` is at most `ε ^ 2`. -/
theorem asa_const_convergence_grad (hLF : 0 < L_F) (hσ : 0 < σ) (hε : 0 < ε)
    (hF_min : ∀ z, F_star ≤ F z) (hΔF : ∫ ω, (F (x₀ ω) - F_star) ∂P ≤ Δ_F)
    (hγ_pos : 0 < γ) (hγ_eps : γ ≤ ε ^ 2 * c_l / (12 * σ ^ 2 * c_u))
    (hγ_bd : γ ≤ min 1 (c_l / (8 * c_u * σ ^ 2 * c))) (hη_pos : 0 < η)
    (hη_bd : η ≤ min (γ * Real.sqrt c_l / (2 * L_F * Real.sqrt (c_u ^ 3)))
      (min (1 / (Real.sqrt 2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2)))) {T : ℕ}
    (hT : max (6 * (∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P) * c_u /
          (γ * ε ^ 2 * c_l)) (12 * Δ_F / (η * ε ^ 2 * c_l)) ≤ (T : ℝ) + 1) :
    (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2 ∂P ≤ ε ^ 2 := by
  have hcl : 0 < c_l := hs_bd.1
  have hcu : 0 < c_u := hcl.trans_le hs_bd.2.1
  have hc : 0 < c := horacle.2.1
  have hγc : 2 * c_u * γ * σ ^ 2 * c ≤ c_l / 4 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 8 * c_u * σ ^ 2 * c)).mp
      (hγ_bd.trans (min_le_right _ _))
    linarith
  have hηL : η * L_F ≤ c_l / (2 * c_u ^ 2) := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * L_F * c_u ^ 2)).mp
      ((hη_bd.trans (min_le_right _ _)).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity : 0 < 2 * c_u ^ 2)]; linarith
  have hη_γ : L_F ^ 2 * η ^ 2 * c_u ^ 3 / (2 * γ ^ 2) ≤ c_l / 8 := by
    have hden : 0 < 2 * L_F * Real.sqrt (c_u ^ 3) := by positivity
    have hsq := pow_le_pow_left₀ (mul_nonneg hη_pos.le hden.le)
      ((le_div_iff₀ hden).mp (hη_bd.trans (min_le_left _ _))) 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ c_u ^ 3),
      Real.sq_sqrt hcl.le] at hsq
    rw [div_le_iff₀ (by positivity : 0 < 2 * γ ^ 2)]; linarith
  have hη_sq : 2 * L_F ^ 2 * η ^ 2 * c_u ^ 2 ≤ 1 := by
    have hden : 0 < Real.sqrt 2 * L_F * c_u := by positivity
    have hsq := pow_le_pow_left₀ (mul_nonneg hη_pos.le hden.le)
      ((le_div_iff₀ hden).mp ((hη_bd.trans (min_le_right _ _)).trans (min_le_left _ _))) 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    linarith
  have hmaster := asa_const_avg_grad_sq_le hF hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2
    hs_bd horacle hF_min hΔF hγ_pos (hγ_bd.trans (min_le_left _ _)) hη_pos hηL hγc hη_γ hη_sq T
  set EΔ₀ : ℝ := ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P
  have ht1 : (2 * c_u * EΔ₀) / (γ * c_l * ((T : ℝ) + 1)) ≤ ε ^ 2 / 3 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < γ * ε ^ 2 * c_l)).mp ((le_max_left _ _).trans hT)
    rw [div_le_div_iff₀ (by positivity : 0 < γ * c_l * ((T : ℝ) + 1)) (by norm_num : (0 : ℝ) < 3)]
    linarith
  have ht2 : (4 * Δ_F) / (η * c_l * ((T : ℝ) + 1)) ≤ ε ^ 2 / 3 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < η * ε ^ 2 * c_l)).mp
      ((le_max_right _ _).trans hT)
    rw [div_le_div_iff₀ (by positivity : 0 < η * c_l * ((T : ℝ) + 1)) (by norm_num : (0 : ℝ) < 3)]
    linarith
  have ht3 : 4 * γ * σ ^ 2 * (c_u / c_l) ≤ ε ^ 2 / 3 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 12 * σ ^ 2 * c_u)).mp hγ_eps
    rw [show 4 * γ * σ ^ 2 * (c_u / c_l) = (4 * γ * σ ^ 2 * c_u) / c_l by ring,
      div_le_div_iff₀ hcl (by norm_num : (0 : ℝ) < 3)]
    linarith
  linarith

/-- **Uniform-iterate `ε`-stationarity corollary for constant-schedule ASA:** under the hypotheses
of `asa_const_convergence_grad`, returning `(ω, τ) ↦ asaX ... τ ω` with `τ` drawn uniformly from
`Fin (T + 1)` yields an `ε`-stationary point. -/
theorem asa_const_isEpsStationary (hLF : 0 < L_F) (hσ : 0 < σ) (hε : 0 < ε)
    (hF_min : ∀ z, F_star ≤ F z) (hΔF : ∫ ω, (F (x₀ ω) - F_star) ∂P ≤ Δ_F)
    (hγ_pos : 0 < γ) (hγ_eps : γ ≤ ε ^ 2 * c_l / (12 * σ ^ 2 * c_u))
    (hγ_bd : γ ≤ min 1 (c_l / (8 * c_u * σ ^ 2 * c))) (hη_pos : 0 < η)
    (hη_bd : η ≤ min (γ * Real.sqrt c_l / (2 * L_F * Real.sqrt (c_u ^ 3)))
      (min (1 / (Real.sqrt 2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2)))) {T : ℕ}
    (hT : max (6 * (∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P) * c_u /
          (γ * ε ^ 2 * c_l)) (12 * Δ_F / (η * ε ^ 2 * c_l)) ≤ (T : ℝ) + 1) :
    IsEpsStationary
      (P.prod (ProbabilityTheory.uniformFinMeasure (T + 1) (Nat.le_add_left 1 T))) gradF
      (fun p : Ω × Fin (T + 1) ↦ asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O p.2 p.1) ε := by
  have havg := asa_const_convergence_grad hF hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2 hs_bd
    horacle hLF hσ hε hF_min hΔF hγ_pos hγ_eps hγ_bd hη_pos hη_bd hT
  rw [one_div] at havg
  refine isEpsStationary_uniform_of_avg_sq_le hε.le (fun t _ ↦ ?_) havg
  exact memLp_grad_of_hasLipschitzGrad hF
    (memLp_asaSeq hx₀_L2 hv₀_L2 hs_bd hs_meas (fun k ↦ (horacle.2.2 k).1) t).1

/-- **General SEMA variance-averaging inequality for constant-schedule ASA:** setting
`A = L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ ^ 2 + 4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2`,
the average expected squared SEMA error `Δ t` satisfies
`(1 - 2 * A) * avg Δ ≤ EΔ₀ / (γ * (T + 1)) + 2 * γ * σ ^ 2 +`
`(4 * γ * σ ^ 2 * c + 2 * A) * avg ‖gradF‖ ^ 2`. -/
theorem asa_const_avg_var_le (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (T : ℕ) :
    let A : ℝ := L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ ^ 2 +
      4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2
    (1 - 2 * A) * ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω ∂P) ≤
      (∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P) /
          (γ * ((T : ℝ) + 1)) + 2 * γ * σ ^ 2 +
        (4 * γ * σ ^ 2 * c + 2 * A) * ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
          ∫ ω, ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2 ∂P) := by
  intro A
  have hvar := asa_const_sum_var_le hF hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2 hs_bd
    horacle hγ_pos hγ_le T
  set SΔ : ℝ := ∑ t ∈ Finset.range (T + 1),
    ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω ∂P
  set Sg : ℝ := ∑ t ∈ Finset.range (T + 1),
    ∫ ω, ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2 ∂P
  set Sv : ℝ := ∑ t ∈ Finset.range (T + 1),
    ∫ ω, ‖asaV x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O (t + 1) ω‖ ^ 2 ∂P
  have hSv_le : Sv ≤ 2 * SΔ + 2 * Sg := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using Finset.sum_le_sum fun t _ ↦
      integral_asa_vel_sq_le hF hx₀_L2 hv₀_L2 hs_bd hs_meas (fun k ↦ (horacle.2.2 k).1) t
  have hA_nn : 0 ≤ A := by have hc_nn : 0 ≤ c := horacle.2.1.le; dsimp only [A]; positivity
  have hASv := mul_le_mul_of_nonneg_left hSv_le hA_nn
  have hcomb : (1 - 2 * A) * SΔ ≤
      (∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P) / γ +
        2 * γ * σ ^ 2 * ((T : ℝ) + 1) + (4 * γ * σ ^ 2 * c + 2 * A) * Sg := by
    change SΔ ≤ (∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P) / γ +
        2 * γ * σ ^ 2 * ((T : ℝ) + 1) + 4 * γ * σ ^ 2 * c * Sg + A * Sv at hvar
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  refine (le_of_eq ?_).trans ((div_le_div_of_nonneg_right hcomb hT_pos.le).trans_eq ?_)
  · field_simp [hT_pos.ne']
  · field_simp [hT_pos.ne', hγ_pos.ne']

/-- **Joint gradient and SEMA-variance convergence for constant-schedule ASA:** tightening the
constant factors in `γ` and `η` by a factor of `2` (`γ ≤ c_l / (16 * c_u * σ ^ 2 * c)` and
`η ≤ min (γ * √c_l / (4 * L_F * √(c_u ^ 3))) (1 / (2 * L_F * c_u))`) yields simultaneously
`(1 / (T + 1)) * ∑ E‖gradF (x t)‖ ^ 2 ≤ ε ^ 2` and `(1 / (T + 1)) * ∑ E[Δ t] ≤ 2 * ε ^ 2`. -/
theorem asa_const_convergence_var (hLF : 0 < L_F) (hσ : 0 < σ) (hε : 0 < ε)
    (hF_min : ∀ z, F_star ≤ F z) (hΔF : ∫ ω, (F (x₀ ω) - F_star) ∂P ≤ Δ_F)
    (hγ_pos : 0 < γ)
    (hγ_bd : γ ≤ min (ε ^ 2 * c_l / (12 * σ ^ 2 * c_u)) (min 1 (c_l / (16 * c_u * σ ^ 2 * c))))
    (hη_pos : 0 < η)
    (hη_bd : η ≤ min (γ * Real.sqrt c_l / (4 * L_F * Real.sqrt (c_u ^ 3)))
      (min (1 / (2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2)))) {T : ℕ}
    (hT : max (6 * (∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P) * c_u /
          (γ * ε ^ 2 * c_l)) (12 * Δ_F / (η * ε ^ 2 * c_l)) ≤ (T : ℝ) + 1) :
    ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2 ∂P ≤ ε ^ 2) ∧
      ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω ∂P ≤ 2 * ε ^ 2) := by
  have hcl : 0 < c_l := hs_bd.1
  have hlu : c_l ≤ c_u := hs_bd.2.1
  have hcu : 0 < c_u := hcl.trans_le hlu
  have hc : 0 < c := horacle.2.1
  have hγ_eps : γ ≤ ε ^ 2 * c_l / (12 * σ ^ 2 * c_u) := hγ_bd.trans (min_le_left _ _)
  have hγ_one : γ ≤ 1 := (hγ_bd.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγ_16 : γ ≤ c_l / (16 * c_u * σ ^ 2 * c) :=
    (hγ_bd.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hγ_8 : γ ≤ min 1 (c_l / (8 * c_u * σ ^ 2 * c)) :=
    le_min hγ_one (hγ_16.trans (div_le_div_of_nonneg_left hcl.le (by positivity) (by
      have hpos : 0 < c_u * σ ^ 2 * c := by positivity
      calc 8 * c_u * σ ^ 2 * c = 8 * (c_u * σ ^ 2 * c) := by ring
        _ ≤ 16 * (c_u * σ ^ 2 * c) := by linarith
        _ = 16 * c_u * σ ^ 2 * c := by ring)))
  have hη_4 : η ≤ γ * Real.sqrt c_l / (4 * L_F * Real.sqrt (c_u ^ 3)) :=
    hη_bd.trans (min_le_left _ _)
  have hη_half : η ≤ 1 / (2 * L_F * c_u) := (hη_bd.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη_grad_bd : η ≤ min (γ * Real.sqrt c_l / (2 * L_F * Real.sqrt (c_u ^ 3)))
      (min (1 / (Real.sqrt 2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2))) := by
    refine le_min (hη_4.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_))
      (le_min (hη_half.trans ?_) ((hη_bd.trans (min_le_right _ _)).trans (min_le_right _ _)))
    · have hpos : 0 < L_F * Real.sqrt (c_u ^ 3) := by positivity
      calc 2 * L_F * Real.sqrt (c_u ^ 3) = 2 * (L_F * Real.sqrt (c_u ^ 3)) := by ring
        _ ≤ 4 * (L_F * Real.sqrt (c_u ^ 3)) := by linarith
        _ = 4 * L_F * Real.sqrt (c_u ^ 3) := by ring
    · have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq2 hLF.le) hcu.le)
  have hgrad := asa_const_convergence_grad hF hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2 hs_bd
    horacle hLF hσ hε hF_min hΔF hγ_pos hγ_eps hγ_8 hη_pos hη_grad_bd hT
  refine ⟨hgrad, ?_⟩
  have hvar := asa_const_avg_var_le hF hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2 hs_bd
    horacle hγ_pos hγ_one T
  set A : ℝ := L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ ^ 2 + 4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2
  set avgΔ : ℝ := (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
    ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω ∂P
  set avgG : ℝ := (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
    ∫ ω, ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2 ∂P
  set EΔ₀ : ℝ := ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P
  have havgΔ_nn : 0 ≤ avgΔ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have h4γc : 4 * γ * σ ^ 2 * c ≤ 1 / 4 := le_of_mul_le_mul_right (by
    have := (le_div_iff₀ (by positivity : 0 < 16 * c_u * σ ^ 2 * c)).mp hγ_16; linarith) hcu
  have hLηcu : L_F ^ 2 * η ^ 2 * c_u ^ 2 ≤ 1 / 4 := by
    have hden : 0 < 2 * L_F * c_u := by positivity
    have hsq := pow_le_pow_left₀ (mul_nonneg hη_pos.le hden.le) ((le_div_iff₀ hden).mp hη_half) 2
    have hrew : (η * (2 * L_F * c_u)) ^ 2 = 4 * (L_F ^ 2 * η ^ 2 * c_u ^ 2) := by ring
    linarith
  have hA1 : L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ ^ 2 ≤ 1 / 16 := by
    have hden : 0 < 4 * L_F * Real.sqrt (c_u ^ 3) := by positivity
    have hsq := pow_le_pow_left₀ (mul_nonneg hη_pos.le hden.le) ((le_div_iff₀ hden).mp hη_4) 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ c_u ^ 3),
      Real.sq_sqrt hcl.le] at hsq
    have h1 : (16 * (L_F ^ 2 * η ^ 2 * c_u ^ 2)) * c_u ≤ γ ^ 2 * c_u := calc
      (16 * (L_F ^ 2 * η ^ 2 * c_u ^ 2)) * c_u = η ^ 2 * (4 ^ 2 * L_F ^ 2 * c_u ^ 3) := by ring
      _ ≤ γ ^ 2 * c_l := hsq
      _ ≤ γ ^ 2 * c_u := mul_le_mul_of_nonneg_left hlu (sq_nonneg γ)
    rw [div_le_iff₀ (sq_pos_of_pos hγ_pos)]; linarith [le_of_mul_le_mul_right h1 hcu]
  have hA2 : 4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2 ≤ 1 / 16 := calc
    4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2
        = (4 * γ * σ ^ 2 * c) * (L_F ^ 2 * η ^ 2 * c_u ^ 2) := by ring
    _ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) := mul_le_mul h4γc hLηcu (by positivity) (by norm_num)
    _ = 1 / 16 := by norm_num
  have h2A : 2 * A ≤ 1 / 4 := by
    have : A = L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ ^ 2 +
        4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2 := rfl
    linarith
  have hEΔ₀_term : EΔ₀ / (γ * ((T : ℝ) + 1)) ≤ ε ^ 2 / 6 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < γ * ε ^ 2 * c_l)).mp ((le_max_left _ _).trans hT)
    have hEΔ₀_nn : 0 ≤ EΔ₀ := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : (6 * EΔ₀) * c_l ≤ (γ * ε ^ 2 * ((T : ℝ) + 1)) * c_l := calc
      (6 * EΔ₀) * c_l ≤ (6 * EΔ₀) * c_u := mul_le_mul_of_nonneg_left hlu (by positivity)
      _ ≤ ((T : ℝ) + 1) * (γ * ε ^ 2 * c_l) := hmul
      _ = (γ * ε ^ 2 * ((T : ℝ) + 1)) * c_l := by ring
    rw [div_le_div_iff₀ (by positivity : 0 < γ * ((T : ℝ) + 1)) (by norm_num : (0 : ℝ) < 6)]
    linarith [le_of_mul_le_mul_right h2 hcl]
  have hγσ_term : 2 * γ * σ ^ 2 ≤ ε ^ 2 / 6 := le_of_mul_le_mul_right (calc
    (2 * γ * σ ^ 2) * c_u = (γ * (12 * σ ^ 2 * c_u)) / 6 := by ring
    _ ≤ (ε ^ 2 * c_l) / 6 := div_le_div_of_nonneg_right
        ((le_div_iff₀ (by positivity : 0 < 12 * σ ^ 2 * c_u)).mp hγ_eps) (by norm_num)
    _ ≤ (ε ^ 2 * c_u) / 6 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlu (sq_nonneg ε)) (by norm_num)
    _ = (ε ^ 2 / 6) * c_u := by ring) hcu
  have hG_term : (4 * γ * σ ^ 2 * c + 2 * A) * avgG ≤ (1 / 2) * ε ^ 2 :=
    mul_le_mul (by linarith) hgrad
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
      (by norm_num)
  have h34 : (3 / 4 : ℝ) * avgΔ ≤ (1 - 2 * A) * avgΔ :=
    mul_le_mul_of_nonneg_right (by linarith) havgΔ_nn
  change (1 - 2 * A) * avgΔ ≤ EΔ₀ / (γ * ((T : ℝ) + 1)) + 2 * γ * σ ^ 2 +
      (4 * γ * σ ^ 2 * c + 2 * A) * avgG at hvar
  change avgΔ ≤ 2 * ε ^ 2; linarith

end ConstantSchedule

end Papers.arxiv_2104_14840

end
