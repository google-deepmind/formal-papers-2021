module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Jiaxin Gao, Jin Zhang, Deyu
   Meng, Zhouchen Lin, "Investigating Bi-Level Optimization for Learning and Vision from a
   Unified Perspective: A Survey and Beyond", arXiv:2101.11517 (v3),
   https://arxiv.org/abs/2101.11517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11517.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Explicit Gradient Unrolling: Forward-Mode AD, Reverse-Mode AD, and Lagrangian KKT Equivalence

Unrolled lower-level dynamical systems and exact automatic-differentiation hypergradient methods
for parametric bi-level optimization (BLO) on canonical real normed and Hilbert spaces, formalized
under standard Lean axioms:

1. **Unrolled lower-level dynamical systems**: `llGradStep`, `unrollTraj`, and `unrolledULObj`.
2. **Forward-mode automatic differentiation (FAD)**: stage Jacobians `stageJacY` and `stageJacX`,
   forward Jacobian recursion `fadJac`, ordered operator product `stateTransition`, closed-form
   Jacobian sum `fadJac_eq_sum_stateTransition`, chain-rule Fréchet differentiability
   `hasFDerivAt_unrollTraj`, and exact hypergradient `fadGrad`.
3. **Reverse-mode automatic differentiation (RAD) and Lagrangian KKT equivalence**: backward
   adjoint multipliers `radMultiplier`, accumulated reverse-mode gradient `radStepGrad` and
   `radGrad`, exact equivalence `radGrad_eq_fadGrad`, constrained Lagrangian `unrollLagrangian`,
   and the KKT stationarity and hypergradient theorems `unrollLagrangian_stationary_y_iff` and
   `gradient_unrollLagrangian_x_eq_radGrad`.

## Main declarations

- `Papers.«arxiv-2101.11517».llGradStep`, `Papers.«arxiv-2101.11517».unrollTraj`,
  `Papers.«arxiv-2101.11517».unrolledULObj`
- `Papers.«arxiv-2101.11517».stageJacY`, `Papers.«arxiv-2101.11517».stageJacX`,
  `Papers.«arxiv-2101.11517».fadJac`, `Papers.«arxiv-2101.11517».stateTransition`,
  `Papers.«arxiv-2101.11517».fadGrad`
- `Papers.«arxiv-2101.11517».fadJac_eq_sum_stateTransition`,
  `Papers.«arxiv-2101.11517».hasFDerivAt_unrollTraj`,
  `Papers.«arxiv-2101.11517».hasGradientAt_unrolledULObj_fadGrad`,
  `Papers.«arxiv-2101.11517».fadGrad_eq_totalHypergrad`
- `Papers.«arxiv-2101.11517».radMultiplier`, `Papers.«arxiv-2101.11517».radStepGrad`,
  `Papers.«arxiv-2101.11517».radStepGrad_eq_sum_Ico`,
  `Papers.«arxiv-2101.11517».radGrad`, `Papers.«arxiv-2101.11517».unrollLagrangian`,
  `Papers.«arxiv-2101.11517».radGrad_eq_fadGrad`,
  `Papers.«arxiv-2101.11517».unrollLagrangian_stationary_y_iff`,
  `Papers.«arxiv-2101.11517».gradient_unrollLagrangian_x_eq_radGrad`

## Source correspondence (`arXiv:2101.11517`, `Clean.tex`)

- Section V (`Eqs. (11)–(14)`): `llGradStep`, `unrollTraj`, `unrolledULObj`.
- Section V-A (FAD, `Algorithm 2`): `stageJacY`, `stageJacX`, `fadJac`, `stateTransition`,
  `fadJac_eq_sum_stateTransition`, `hasFDerivAt_unrollTraj`, `fadGrad`,
  `hasGradientAt_unrolledULObj_fadGrad`, `fadGrad_eq_totalHypergrad`.
- Section V-A (RAD & Lagrangian KKT, `Algorithm 3`): `radMultiplier`, `radStepGrad`,
  `radMultiplier_eq_adjoint_stateTransition`, `radStepGrad_eq_sum_Ico`, `radGrad`,
  `radGrad_eq_fadGrad`, `hasGradientAt_unrolledULObj_radGrad`, `unrollLagrangian`,
  `unrollLagrangian_stationary_y_iff`, `gradient_unrollLagrangian_x_eq_radGrad`.
-/

public section

namespace Papers.arxiv_2101_11517

open scoped RealInnerProductSpace Topology

/-! ### 1. Unrolled Lower-Level Dynamical Systems -/

section UnrolledDynamics

variable {U V : Type*}

/-- One gradient-descent update step `y - η • ∂f(x, y)/∂y` on the lower-level objective `f`. -/
noncomputable def llGradStep [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : U → V → ℝ) (η : ℝ) (y : V) (x : U) : V :=
  y - η • partialGradY f x y

lemma llGradStep_def [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : U → V → ℝ) (η : ℝ) (y : V) (x : U) :
    llGradStep f η y x = y - η • partialGradY f x y := by rfl

@[simp]
lemma llGradStep_apply [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : U → V → ℝ) (η : ℝ) (y : V) (x : U) :
    llGradStep f η y x = y - η • partialGradY f x y := by rfl

/-- Trajectory `y_t(x)` generated from initial mapping `y_0 = Ψ₀(x)` by stage transition maps
`y_{t+1} = Ψ (t + 1) y_t x`. -/
def unrollTraj (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (x : U) : ℕ → V
  | 0 => Ψ₀ x
  | t + 1 => Ψ (t + 1) (unrollTraj Ψ₀ Ψ x t) x

@[simp]
lemma unrollTraj_zero (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (x : U) :
    unrollTraj Ψ₀ Ψ x 0 = Ψ₀ x := by rfl

@[simp]
lemma unrollTraj_succ (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (x : U) (t : ℕ) :
    unrollTraj Ψ₀ Ψ x (t + 1) = Ψ (t + 1) (unrollTraj Ψ₀ Ψ x t) x := by rfl

/-- Horizon-`T` unrolled upper-level objective `φ_T(x) = F(x, y_T(x))`. -/
def unrolledULObj (F : U → V → ℝ) (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (T : ℕ) (x : U) : ℝ :=
  brValueFn F (fun x' ↦ unrollTraj Ψ₀ Ψ x' T) x

lemma unrolledULObj_def (F : U → V → ℝ) (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (T : ℕ) (x : U) :
    unrolledULObj F Ψ₀ Ψ T x = brValueFn F (fun x' ↦ unrollTraj Ψ₀ Ψ x' T) x := by rfl

@[simp]
lemma unrolledULObj_apply (F : U → V → ℝ) (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (T : ℕ) (x : U) :
    unrolledULObj F Ψ₀ Ψ T x = F x (unrollTraj Ψ₀ Ψ x T) := by
  rw [unrolledULObj_def, brValueFn_apply]

end UnrolledDynamics

/-! ### 2. Forward-Mode Automatic Differentiation (FAD) -/

section ForwardADNormed

variable {U V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Stage state-to-state Fréchet derivative `A_t = ∂Ψ_t(y_{t-1}; x)/∂y_{t-1}` along the unrolled
trajectory at `x`. -/
noncomputable def stageJacY (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (x : U) (t : ℕ) : V →L[ℝ] V :=
  fderiv ℝ (fun y ↦ Ψ t y x) (unrollTraj Ψ₀ Ψ x (t - 1))

lemma stageJacY_def (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (x : U) (t : ℕ) :
    stageJacY Ψ₀ Ψ x t = fderiv ℝ (fun y ↦ Ψ t y x) (unrollTraj Ψ₀ Ψ x (t - 1)) := by rfl

@[simp]
lemma stageJacY_succ (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (x : U) (t : ℕ) :
    stageJacY Ψ₀ Ψ x (t + 1) = fderiv ℝ (fun y ↦ Ψ (t + 1) y x) (unrollTraj Ψ₀ Ψ x t) := by rfl

/-- Ordered state-transition operator `∏_{i = s + 1}^T A_i = A_T ∘ ⋯ ∘ A_{s + 1}`, equal to the
identity operator whenever `T ≤ s`. -/
def stateTransition (A : ℕ → (V →L[ℝ] V)) (s : ℕ) : ℕ → (V →L[ℝ] V)
  | 0 => ContinuousLinearMap.id ℝ V
  | t + 1 =>
      if t < s then ContinuousLinearMap.id ℝ V
      else (A (t + 1)).comp (stateTransition A s t)

@[simp]
lemma stateTransition_zero (A : ℕ → (V →L[ℝ] V)) (s : ℕ) :
    stateTransition A s 0 = ContinuousLinearMap.id ℝ V := by rfl

@[simp]
lemma stateTransition_of_lt (A : ℕ → (V →L[ℝ] V)) {s T : ℕ} (h : T < s) :
    stateTransition A s T = ContinuousLinearMap.id ℝ V := by
  cases T with
  | zero => rfl
  | succ t =>
    change (if t < s then ContinuousLinearMap.id ℝ V else _) = _
    exact ite_eq_left_iff.mpr fun hlt ↦ absurd (Nat.lt_of_succ_lt h) hlt

@[simp]
lemma stateTransition_self (A : ℕ → (V →L[ℝ] V)) (s : ℕ) :
    stateTransition A s s = ContinuousLinearMap.id ℝ V := by
  cases s with
  | zero => rfl
  | succ t =>
    change (if t < t + 1 then ContinuousLinearMap.id ℝ V else _) = _
    exact ite_eq_left_iff.mpr fun hlt ↦ absurd (Nat.lt_succ_self t) hlt

/-- Whenever `T ≤ s`, `stateTransition A s T` is the identity operator. -/
lemma stateTransition_of_le (A : ℕ → (V →L[ℝ] V)) {s T : ℕ} (h : T ≤ s) :
    stateTransition A s T = ContinuousLinearMap.id ℝ V := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact stateTransition_of_lt A hlt
  · exact stateTransition_self A T

@[simp]
lemma stateTransition_succ_of_le (A : ℕ → (V →L[ℝ] V)) {s t : ℕ} (h : s ≤ t) :
    stateTransition A s (t + 1) = (A (t + 1)).comp (stateTransition A s t) := by
  change (if t < s then ContinuousLinearMap.id ℝ V else _) = _
  exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

/-- Right-factorization `stateTransition A s T = stateTransition A (s + 1) T ∘ A_{s + 1}` for
`s < T`. -/
lemma stateTransition_comp_right (A : ℕ → (V →L[ℝ] V)) {s T : ℕ} (h : s < T) :
    (stateTransition A (s + 1) T).comp (A (s + 1)) = stateTransition A s T := by
  induction T with
  | zero => exact absurd h (Nat.not_lt_zero s)
  | succ t ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · rw [stateTransition_succ_of_le A hlt, stateTransition_succ_of_le A (Nat.le_of_lt hlt),
        ContinuousLinearMap.comp_assoc, ih hlt]
    · rw [stateTransition_self, ContinuousLinearMap.id_comp,
        stateTransition_succ_of_le A le_rfl, stateTransition_self, ContinuousLinearMap.comp_id]

variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Direct upper-variable stage Jacobian `B_t`: `B_0 = ∂Ψ₀(x)/∂x` and
`B_{t+1} = ∂Ψ_{t+1}(y_t; x)/∂x`. -/
noncomputable def stageJacX (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (x : U) : ℕ → (U →L[ℝ] V)
  | 0 => fderiv ℝ Ψ₀ x
  | t + 1 => fderiv ℝ (fun x' ↦ Ψ (t + 1) (unrollTraj Ψ₀ Ψ x t) x') x

@[simp]
lemma stageJacX_zero (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (x : U) :
    stageJacX Ψ₀ Ψ x 0 = fderiv ℝ Ψ₀ x := by rfl

@[simp]
lemma stageJacX_succ (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (x : U) (t : ℕ) :
    stageJacX Ψ₀ Ψ x (t + 1) =
      fderiv ℝ (fun x' ↦ Ψ (t + 1) (unrollTraj Ψ₀ Ψ x t) x') x := by rfl

/-- Forward-mode Jacobian recursion `Z_0 = B_0`, `Z_{t+1} = A_{t+1} ∘ Z_t + B_{t+1}`. -/
def fadJac (A : ℕ → (V →L[ℝ] V)) (B : ℕ → (U →L[ℝ] V)) : ℕ → (U →L[ℝ] V)
  | 0 => B 0
  | t + 1 => (A (t + 1)).comp (fadJac A B t) + B (t + 1)

@[simp]
lemma fadJac_zero (A : ℕ → (V →L[ℝ] V)) (B : ℕ → (U →L[ℝ] V)) :
    fadJac A B 0 = B 0 := by rfl

@[simp]
lemma fadJac_succ (A : ℕ → (V →L[ℝ] V)) (B : ℕ → (U →L[ℝ] V)) (t : ℕ) :
    fadJac A B (t + 1) = (A (t + 1)).comp (fadJac A B t) + B (t + 1) := by rfl

private lemma comp_finset_sum {ι : Type*} (s : Finset ι) (L : V →L[ℝ] V)
    (g : ι → (U →L[ℝ] V)) :
    L.comp (∑ i ∈ s, g i) = ∑ i ∈ s, L.comp (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ContinuousLinearMap.comp_add, ih, Finset.sum_insert ha]

/-- Closed-form unrolled Jacobian expansion
`fadJac A B T = ∑_{t = 0}^T (∏_{i = t + 1}^T A_i) ∘ B_t`. -/
theorem fadJac_eq_sum_stateTransition (A : ℕ → (V →L[ℝ] V)) (B : ℕ → (U →L[ℝ] V)) (T : ℕ) :
    fadJac A B T = ∑ t ∈ Finset.range (T + 1), (stateTransition A t T).comp (B t) := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [fadJac_succ, ih, comp_finset_sum, Finset.sum_range_succ _ (t + 1), stateTransition_self,
      ContinuousLinearMap.id_comp]
    refine congrArg (· + B (t + 1)) (Finset.sum_congr rfl fun s hs ↦ ?_)
    have hle : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [stateTransition_succ_of_le A hle, ContinuousLinearMap.comp_assoc]

private lemma hasFDerivAt_uncurry_stage {Φ : V → U → V} {g : U → V} {J : U →L[ℝ] V} {x : U}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (g x, x))
    (hg : HasFDerivAt g J x) :
    HasFDerivAt (fun x' ↦ Φ (g x') x')
      ((fderiv ℝ (fun y ↦ Φ y x) (g x)).comp J + fderiv ℝ (fun x' ↦ Φ (g x) x') x) x := by
  have hfd := hΦ.hasFDerivAt
  have hy : fderiv ℝ (fun y ↦ Φ y x) (g x) =
      (fderiv ℝ (Function.uncurry Φ) (g x, x)).comp (ContinuousLinearMap.inl ℝ V U) := by
    have hc := hfd.comp (g x) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (g x) x)
    exact hc.fderiv
  have hx : fderiv ℝ (fun x' ↦ Φ (g x) x') x =
      (fderiv ℝ (Function.uncurry Φ) (g x, x)).comp (ContinuousLinearMap.inr ℝ V U) := by
    have hc := hfd.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) (g x) x)
    exact hc.fderiv
  have hpair : HasFDerivAt (fun x' ↦ (g x', x')) (J.prod (ContinuousLinearMap.id ℝ U)) x :=
    hg.prodMk (hasFDerivAt_id x)
  have hcomp := HasFDerivAt.comp (f := fun x' ↦ (g x', x')) x hfd hpair
  have heq : (fderiv ℝ (fun y ↦ Φ y x) (g x)).comp J + fderiv ℝ (fun x' ↦ Φ (g x) x') x =
      (fderiv ℝ (Function.uncurry Φ) (g x, x)).comp (J.prod (ContinuousLinearMap.id ℝ U)) := by
    ext dx
    rw [hy, hx]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ← map_add]
    congr 1
    ext <;> simp
  rwa [heq]

/-- Chain-rule Fréchet differentiability of the unrolled trajectory `x' ↦ unrollTraj Ψ₀ Ψ x' T`:
its Fréchet derivative at `x` equals `fadJac (stageJacY Ψ₀ Ψ x) (stageJacX Ψ₀ Ψ x) T`. -/
theorem hasFDerivAt_unrollTraj {Ψ₀ : U → V} {Ψ : ℕ → V → U → V} {T : ℕ} {x : U}
    (hΨ₀ : DifferentiableAt ℝ Ψ₀ x)
    (hΨ : ∀ t, 1 ≤ t → t ≤ T →
      DifferentiableAt ℝ (Function.uncurry (Ψ t)) (unrollTraj Ψ₀ Ψ x (t - 1), x)) :
    HasFDerivAt (fun x' ↦ unrollTraj Ψ₀ Ψ x' T)
      (fadJac (stageJacY Ψ₀ Ψ x) (stageJacX Ψ₀ Ψ x) T) x := by
  induction T with
  | zero =>
    simpa only [unrollTraj_zero, fadJac_zero, stageJacX_zero] using hΨ₀.hasFDerivAt
  | succ t ih =>
    have iht := ih (fun s hs1 hst ↦ hΨ s hs1 (Nat.le_succ_of_le hst))
    have ht1 : DifferentiableAt ℝ (Function.uncurry (Ψ (t + 1))) (unrollTraj Ψ₀ Ψ x t, x) :=
      hΨ (t + 1) (Nat.succ_pos t) le_rfl
    simpa only [unrollTraj_succ, fadJac_succ, stageJacY_succ, stageJacX_succ] using
      hasFDerivAt_uncurry_stage ht1 iht

end ForwardADNormed

section ForwardADHilbert

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Forward-mode automatic differentiation hypergradient `∂F(x, y_T)/∂x + Z_T* (∂F(x, y_T)/∂y_T)`
of the horizon-`T` unrolled objective. -/
noncomputable def fadGrad (F : U → V → ℝ) (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (T : ℕ) (x : U) : U :=
  partialGradX F x (unrollTraj Ψ₀ Ψ x T) +
    (fadJac (stageJacY Ψ₀ Ψ x) (stageJacX Ψ₀ Ψ x) T).adjoint
      (partialGradY F x (unrollTraj Ψ₀ Ψ x T))

lemma fadGrad_def (F : U → V → ℝ) (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (T : ℕ) (x : U) :
    fadGrad F Ψ₀ Ψ T x =
      partialGradX F x (unrollTraj Ψ₀ Ψ x T) +
        (fadJac (stageJacY Ψ₀ Ψ x) (stageJacX Ψ₀ Ψ x) T).adjoint
          (partialGradY F x (unrollTraj Ψ₀ Ψ x T)) := by rfl

/-- Under joint differentiability of `F` and the stage transitions, `fadGrad F Ψ₀ Ψ T x` is the
Hilbert gradient of `unrolledULObj F Ψ₀ Ψ T` at `x`. -/
theorem hasGradientAt_unrolledULObj_fadGrad {F : U → V → ℝ} {Ψ₀ : U → V}
    {Ψ : ℕ → V → U → V} {T : ℕ} {x : U}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, unrollTraj Ψ₀ Ψ x T))
    (hΨ₀ : DifferentiableAt ℝ Ψ₀ x)
    (hΨ : ∀ t, 1 ≤ t → t ≤ T →
      DifferentiableAt ℝ (Function.uncurry (Ψ t)) (unrollTraj Ψ₀ Ψ x (t - 1), x)) :
    HasGradientAt (unrolledULObj F Ψ₀ Ψ T) (fadGrad F Ψ₀ Ψ T x) x := by
  rw [show unrolledULObj F Ψ₀ Ψ T = brValueFn F (fun x' ↦ unrollTraj Ψ₀ Ψ x' T) from
      funext (unrolledULObj_def F Ψ₀ Ψ T), fadGrad_def]
  exact hasGradientAt_brValueFn_of_hasFDerivAt hF (hasFDerivAt_unrollTraj hΨ₀ hΨ)

/-- Forward-mode hypergradient `fadGrad` coincides with `totalHypergrad` applied to the unrolled
best-response surrogate `x' ↦ unrollTraj Ψ₀ Ψ x' T`. -/
theorem fadGrad_eq_totalHypergrad (F : U → V → ℝ) {Ψ₀ : U → V} {Ψ : ℕ → V → U → V}
    {T : ℕ} {x : U}
    (hΨ₀ : DifferentiableAt ℝ Ψ₀ x)
    (hΨ : ∀ t, 1 ≤ t → t ≤ T →
      DifferentiableAt ℝ (Function.uncurry (Ψ t)) (unrollTraj Ψ₀ Ψ x (t - 1), x)) :
    fadGrad F Ψ₀ Ψ T x = totalHypergrad F (fun x' ↦ unrollTraj Ψ₀ Ψ x' T) x := by
  rw [fadGrad_def, totalHypergrad_def, directGradX_def, indirectGrad_def,
    (hasFDerivAt_unrollTraj hΨ₀ hΨ).fderiv]

end ForwardADHilbert

/-! ### 3. Reverse-Mode Automatic Differentiation (RAD) and Lagrangian KKT Equivalence -/

section ReverseAD

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Backward adjoint multiplier sequence `λ_{T - k}` generated from terminal multiplier `lamT` by
`k` reverse-mode steps `λ_{T - (k + 1)} = A_{T - k}* λ_{T - k}`. -/
noncomputable def radMultiplier (A : ℕ → (V →L[ℝ] V)) (lamT : V) (T : ℕ) : ℕ → V
  | 0 => lamT
  | k + 1 => (A (T - k)).adjoint (radMultiplier A lamT T k)

@[simp]
lemma radMultiplier_zero (A : ℕ → (V →L[ℝ] V)) (lamT : V) (T : ℕ) :
    radMultiplier A lamT T 0 = lamT := by rfl

@[simp]
lemma radMultiplier_succ (A : ℕ → (V →L[ℝ] V)) (lamT : V) (T k : ℕ) :
    radMultiplier A lamT T (k + 1) = (A (T - k)).adjoint (radMultiplier A lamT T k) := by rfl

/-- Accumulated reverse-mode gradient after `k` backward steps starting from `gT` and `lamT`:
`g^{(k + 1)} = g^{(k)} + B_{T - k}* λ_{T - k}`. -/
noncomputable def radStepGrad (A : ℕ → (V →L[ℝ] V)) (B : ℕ → (U →L[ℝ] V))
    (gT : U) (lamT : V) (T : ℕ) : ℕ → U
  | 0 => gT
  | k + 1 => radStepGrad A B gT lamT T k + (B (T - k)).adjoint (radMultiplier A lamT T k)

@[simp]
lemma radStepGrad_zero (A : ℕ → (V →L[ℝ] V)) (B : ℕ → (U →L[ℝ] V))
    (gT : U) (lamT : V) (T : ℕ) :
    radStepGrad A B gT lamT T 0 = gT := by rfl

@[simp]
lemma radStepGrad_succ (A : ℕ → (V →L[ℝ] V)) (B : ℕ → (U →L[ℝ] V))
    (gT : U) (lamT : V) (T k : ℕ) :
    radStepGrad A B gT lamT T (k + 1) =
      radStepGrad A B gT lamT T k + (B (T - k)).adjoint (radMultiplier A lamT T k) := by rfl

/-- For `k ≤ T`, the `k`-step reverse-mode multiplier equals the adjoint of the forward
state-transition operator `stateTransition A (T - k) T` applied to `lamT`. -/
theorem radMultiplier_eq_adjoint_stateTransition (A : ℕ → (V →L[ℝ] V)) (lamT : V) {T k : ℕ}
    (hk : k ≤ T) :
    radMultiplier A lamT T k = (stateTransition A (T - k) T).adjoint lamT := by
  induction k with
  | zero => simp [ContinuousLinearMap.adjoint_id]
  | succ m ih =>
    have hmT : m < T := Nat.lt_of_succ_le hk
    have hsub : T - (m + 1) + 1 = T - m := by omega
    have hlt : T - (m + 1) < T := by omega
    have hcomp := stateTransition_comp_right A hlt
    rw [hsub] at hcomp
    rw [radMultiplier_succ, ih (Nat.le_of_lt hmT), ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_comp, hcomp]

/-- Full reverse-mode automatic differentiation hypergradient `g_{-1}` obtained after `T + 1`
backward sweeps (`t = T, …, 0`). -/
noncomputable def radGrad (F : U → V → ℝ) (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (T : ℕ) (x : U) : U :=
  radStepGrad (stageJacY Ψ₀ Ψ x) (stageJacX Ψ₀ Ψ x)
    (partialGradX F x (unrollTraj Ψ₀ Ψ x T))
    (partialGradY F x (unrollTraj Ψ₀ Ψ x T)) T (T + 1)

lemma radGrad_def (F : U → V → ℝ) (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (T : ℕ) (x : U) :
    radGrad F Ψ₀ Ψ T x =
      radStepGrad (stageJacY Ψ₀ Ψ x) (stageJacX Ψ₀ Ψ x)
        (partialGradX F x (unrollTraj Ψ₀ Ψ x T))
        (partialGradY F x (unrollTraj Ψ₀ Ψ x T)) T (T + 1) := by rfl

/-- Closed-form sum representation of `M ≤ T + 1` backward steps of `radStepGrad` over the stage
window `Finset.Ico (T + 1 - M) (T + 1)`. -/
theorem radStepGrad_eq_sum_Ico (A : ℕ → (V →L[ℝ] V)) (B : ℕ → (U →L[ℝ] V))
    (gT : U) (lamT : V) {T M : ℕ} (hM : M ≤ T + 1) :
    radStepGrad A B gT lamT T M =
      gT + (∑ t ∈ Finset.Ico (T + 1 - M) (T + 1),
        (stateTransition A t T).comp (B t)).adjoint lamT := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hkT : k ≤ T := Nat.le_of_succ_le_succ hM
    rw [radStepGrad_succ, ih (Nat.le_succ_of_le hkT),
      radMultiplier_eq_adjoint_stateTransition A lamT hkT]
    have hbot1 : T + 1 - (k + 1) = T - k := by omega
    have hbot2 : T + 1 - k = Order.succ (T - k) := by simp [Order.succ_eq_add_one]; omega
    have hlt : T - k < T + 1 := by omega
    have hnotmem : T - k ∉ Finset.Ico (Order.succ (T - k)) (T + 1) := by simp
    rw [hbot1, hbot2, ← Finset.insert_Ico_succ_left_eq_Ico hlt,
      Finset.sum_insert hnotmem, map_add, add_apply,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
    abel

/-- Reverse-mode and forward-mode automatic differentiation produce the exact same hypergradient
vector `radGrad F Ψ₀ Ψ T x = fadGrad F Ψ₀ Ψ T x`. -/
theorem radGrad_eq_fadGrad (F : U → V → ℝ) (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (T : ℕ) (x : U) :
    radGrad F Ψ₀ Ψ T x = fadGrad F Ψ₀ Ψ T x := by
  rw [radGrad_def, radStepGrad_eq_sum_Ico _ _ _ _ le_rfl, Nat.sub_self,
    ← Finset.range_eq_Ico, ← fadJac_eq_sum_stateTransition, fadGrad_def]

/-- Reverse-mode hypergradient `radGrad F Ψ₀ Ψ T x` is the Hilbert gradient of the unrolled
upper-level objective `unrolledULObj F Ψ₀ Ψ T` at `x`. -/
theorem hasGradientAt_unrolledULObj_radGrad {F : U → V → ℝ} {Ψ₀ : U → V}
    {Ψ : ℕ → V → U → V} {T : ℕ} {x : U}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, unrollTraj Ψ₀ Ψ x T))
    (hΨ₀ : DifferentiableAt ℝ Ψ₀ x)
    (hΨ : ∀ t, 1 ≤ t → t ≤ T →
      DifferentiableAt ℝ (Function.uncurry (Ψ t)) (unrollTraj Ψ₀ Ψ x (t - 1), x)) :
    HasGradientAt (unrolledULObj F Ψ₀ Ψ T) (radGrad F Ψ₀ Ψ T x) x := by
  rw [radGrad_eq_fadGrad]
  exact hasGradientAt_unrolledULObj_fadGrad hF hΨ₀ hΨ

/-- Constrained Lagrangian `L(x, {y_t}, {λ_t})` associated with the `T`-step lower-level
dynamical constraints `y_0 = Ψ₀(x)` and `y_{t + 1} = Ψ_{t + 1}(y_t; x)`. -/
def unrollLagrangian {U₀ V₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    (F : U₀ → V₀ → ℝ) (Ψ₀ : U₀ → V₀) (Ψ : ℕ → V₀ → U₀ → V₀) (T : ℕ) (x : U₀)
    (y lam : Fin (T + 1) → V₀) : ℝ :=
  F x (y (Fin.last T)) + inner ℝ (lam 0) (Ψ₀ x - y 0) +
    ∑ t : Fin T, inner ℝ (lam t.succ) (Ψ (t.val + 1) (y t.castSucc) x - y t.succ)

lemma unrollLagrangian_def {U₀ V₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    (F : U₀ → V₀ → ℝ) (Ψ₀ : U₀ → V₀) (Ψ : ℕ → V₀ → U₀ → V₀) (T : ℕ) (x : U₀)
    (y lam : Fin (T + 1) → V₀) :
    unrollLagrangian F Ψ₀ Ψ T x y lam =
      F x (y (Fin.last T)) + inner ℝ (lam 0) (Ψ₀ x - y 0) +
        ∑ t : Fin T, inner ℝ (lam t.succ) (Ψ (t.val + 1) (y t.castSucc) x - y t.succ) := by rfl

private lemma unrollLagrangian_eq_split {U₀ V₀ : Type*}
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀]
    (F : U₀ → V₀ → ℝ) (Ψ₀ : U₀ → V₀) (Ψ : ℕ → V₀ → U₀ → V₀)
    (T : ℕ) (x : U₀) (y lam : Fin (T + 1) → V₀) :
    unrollLagrangian F Ψ₀ Ψ T x y lam =
      F x (y (Fin.last T)) + inner ℝ (lam 0) (Ψ₀ x) +
        (∑ t : Fin T, inner ℝ (lam t.succ) (Ψ (t.val + 1) (y t.castSucc) x)) -
        ∑ r : Fin (T + 1), inner ℝ (lam r) (y r) := by
  rw [unrollLagrangian_def, Fin.sum_univ_succ, inner_sub_right]
  have hsum :
      ∑ t : Fin T, inner ℝ (lam t.succ) (Ψ (t.val + 1) (y t.castSucc) x - y t.succ) =
        (∑ t : Fin T, inner ℝ (lam t.succ) (Ψ (t.val + 1) (y t.castSucc) x)) -
          ∑ t : Fin T, inner ℝ (lam t.succ) (y t.succ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ inner_sub_right _ _ _
  rw [hsum]
  ring

private lemma hasGradientAt_add_fn {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {f g : W → ℝ} {f' g' w : W}
    (hf : HasGradientAt f f' w) (hg : HasGradientAt g g' w) :
    HasGradientAt (fun z ↦ f z + g z) (f' + g') w := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub_fn {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {f g : W → ℝ} {f' g' w : W}
    (hf : HasGradientAt f f' w) (hg : HasGradientAt g g' w) :
    HasGradientAt (fun z ↦ f z - g z) (f' - g') w := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.sub hg.hasFDerivAt

private lemma hasGradientAt_finset_sum {W ι : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (s : Finset ι) {f : ι → W → ℝ} {f' : ι → W} {w : W}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) w) :
    HasGradientAt (fun z ↦ ∑ i ∈ s, f i z) (∑ i ∈ s, f' i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGradientAt_const w (0 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasGradientAt_add_fn (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasGradientAt_inner_const_comp {W Z : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {g : W → Z} {J : W →L[ℝ] Z} {w : W} (v : Z) (hg : HasFDerivAt g J w) :
    HasGradientAt (fun w' ↦ inner ℝ v (g w')) (J.adjoint v) w := by
  have heq : InnerProductSpace.toDual ℝ W (J.adjoint v) =
      (InnerProductSpace.toDual ℝ Z v).comp J := by
    ext dw
    simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  exact (InnerProductSpace.toDual ℝ Z v).hasFDerivAt.comp w hg

private lemma hasGradientAt_sum_update_inner {n : ℕ} (y lam : Fin n → V) (s : Fin n) :
    HasGradientAt
      (fun y_s ↦ ∑ r : Fin n, inner ℝ (lam r) (Function.update y s y_s r))
      (lam s) (y s) := by
  have h := hasGradientAt_finset_sum (s := Finset.univ)
    (f := fun r y_s ↦ inner ℝ (lam r) (Function.update y s y_s r))
    (f' := fun r ↦ if r = s then lam s else 0) (w := y s) ?_
  · simpa using h
  · intro r _
    by_cases hrs : r = s
    · subst hrs
      simpa [Function.update_self, ContinuousLinearMap.adjoint_id] using
        hasGradientAt_inner_const_comp (lam r) (hasFDerivAt_id (y r))
    · simp only [hrs, ↓reduceIte, Function.update_of_ne hrs]
      exact hasGradientAt_const (y s) _

/-- Partial Hilbert gradient of `unrollLagrangian` with respect to the terminal state variable
`y_T` along a trajectory `y`. -/
lemma hasGradientAt_unrollLagrangian_last {U₀ : Type*} {F : U₀ → V → ℝ} (Ψ₀ : U₀ → V)
    (Ψ : ℕ → V → U₀ → V) (T : ℕ) (x : U₀) (y lam : Fin (T + 1) → V)
    (hFy : DifferentiableAt ℝ (F x) (y (Fin.last T))) :
    HasGradientAt
      (fun y_s ↦ unrollLagrangian F Ψ₀ Ψ T x (Function.update y (Fin.last T) y_s) lam)
      (partialGradY F x (y (Fin.last T)) - lam (Fin.last T)) (y (Fin.last T)) := by
  have hF_grad : HasGradientAt
      (fun y_s ↦ F x (Function.update y (Fin.last T) y_s (Fin.last T)))
      (partialGradY F x (y (Fin.last T))) (y (Fin.last T)) := by
    rw [partialGradY_def]
    simpa [Function.update_self] using hFy.hasGradientAt
  have hΨ_const : HasGradientAt
      (fun y_s ↦ ∑ t : Fin T, inner ℝ (lam t.succ)
        (Ψ (t.val + 1) (Function.update y (Fin.last T) y_s t.castSucc) x))
      0 (y (Fin.last T)) := by
    have hcongr : (fun y_s ↦ ∑ t : Fin T, inner ℝ (lam t.succ)
        (Ψ (t.val + 1) (Function.update y (Fin.last T) y_s t.castSucc) x)) =
        fun _ ↦ ∑ t : Fin T, inner ℝ (lam t.succ) (Ψ (t.val + 1) (y t.castSucc) x) := by
      ext y_s
      exact Finset.sum_congr rfl fun t _ ↦ by rw [Function.update_of_ne (Fin.castSucc_ne_last t)]
    rw [hcongr]
    exact hasGradientAt_const (y (Fin.last T)) _
  have hbase := hasGradientAt_sub_fn
    (hasGradientAt_add_fn
      (hasGradientAt_add_fn hF_grad
        (hasGradientAt_const (y (Fin.last T)) (inner ℝ (lam 0) (Ψ₀ x))))
      hΨ_const)
    (hasGradientAt_sum_update_inner y lam (Fin.last T))
  simpa only [add_zero, funext fun y_s ↦
    (unrollLagrangian_eq_split F Ψ₀ Ψ T x (Function.update y (Fin.last T) y_s) lam).symm]
    using hbase

/-- Partial Hilbert gradient of `unrollLagrangian` with respect to an intermediate state variable
`y_t` (`t < T`) along the primal trajectory `y_r = unrollTraj Ψ₀ Ψ x r`. -/
lemma hasGradientAt_unrollLagrangian_castSucc {U₀ : Type*} (F : U₀ → V → ℝ) (Ψ₀ : U₀ → V)
    {Ψ : ℕ → V → U₀ → V} {T : ℕ} (x : U₀) {y : Fin (T + 1) → V} (lam : Fin (T + 1) → V)
    (t₀ : Fin T) (hy : ∀ r : Fin (T + 1), y r = unrollTraj Ψ₀ Ψ x r.val)
    (hΨt : DifferentiableAt ℝ (fun y' ↦ Ψ (t₀.val + 1) y' x) (unrollTraj Ψ₀ Ψ x t₀.val)) :
    HasGradientAt
      (fun y_s ↦ unrollLagrangian F Ψ₀ Ψ T x (Function.update y t₀.castSucc y_s) lam)
      ((stageJacY Ψ₀ Ψ x (t₀.val + 1)).adjoint (lam t₀.succ) - lam t₀.castSucc)
      (y t₀.castSucc) := by
  have hF_const : HasGradientAt
      (fun y_s ↦ F x (Function.update y t₀.castSucc y_s (Fin.last T)))
      0 (y t₀.castSucc) := by
    have hne : Fin.last T ≠ t₀.castSucc := (Fin.castSucc_ne_last t₀).symm
    simpa [Function.update_of_ne hne] using
      hasGradientAt_const (y t₀.castSucc) (F x (y (Fin.last T)))
  have hΨ_sum : HasGradientAt
      (fun y_s ↦ ∑ t : Fin T, inner ℝ (lam t.succ)
        (Ψ (t.val + 1) (Function.update y t₀.castSucc y_s t.castSucc) x))
      ((stageJacY Ψ₀ Ψ x (t₀.val + 1)).adjoint (lam t₀.succ)) (y t₀.castSucc) := by
    have h := hasGradientAt_finset_sum (s := Finset.univ)
      (f := fun (t : Fin T) y_s ↦ inner ℝ (lam t.succ)
        (Ψ (t.val + 1) (Function.update y t₀.castSucc y_s t.castSucc) x))
      (f' := fun t ↦ if t = t₀ then (stageJacY Ψ₀ Ψ x (t₀.val + 1)).adjoint (lam t₀.succ) else 0)
      (w := y t₀.castSucc) ?_
    · simpa using h
    · intro t _
      by_cases htt : t = t₀
      · subst htt
        simp only [↓reduceIte, Function.update_self, hy t.castSucc]
        exact hasGradientAt_inner_const_comp (lam t.succ) hΨt.hasFDerivAt
      · have hne : t.castSucc ≠ t₀.castSucc := fun hEq ↦ htt (Fin.castSucc_inj.mp hEq)
        simp only [htt, ↓reduceIte, Function.update_of_ne hne]
        exact hasGradientAt_const (y t₀.castSucc) _
  have hbase := hasGradientAt_sub_fn
    (hasGradientAt_add_fn
      (hasGradientAt_add_fn hF_const
        (hasGradientAt_const (y t₀.castSucc) (inner ℝ (lam 0) (Ψ₀ x))))
      hΨ_sum)
    (hasGradientAt_sum_update_inner y lam t₀.castSucc)
  simpa only [zero_add, funext fun y_s ↦
    (unrollLagrangian_eq_split F Ψ₀ Ψ T x (Function.update y t₀.castSucc y_s) lam).symm]
    using hbase

/-- Lagrangian KKT multiplier characterization: along the primal unrolled trajectory
`y_s = unrollTraj Ψ₀ Ψ x s`, all partial gradients `∂L/∂y_s` vanish if and only if `lam`
satisfies the reverse-mode adjoint recursion `λ_T = ∂F(x, y_T)/∂y_T` and
`λ_t = A_{t + 1}* λ_{t + 1}` for all `0 ≤ t < T`. -/
theorem unrollLagrangian_stationary_y_iff {U₀ : Type*} {F : U₀ → V → ℝ} {Ψ₀ : U₀ → V}
    {Ψ : ℕ → V → U₀ → V} {T : ℕ} {x : U₀} {y lam : Fin (T + 1) → V}
    (hy : ∀ s : Fin (T + 1), y s = unrollTraj Ψ₀ Ψ x s.val)
    (hFy : DifferentiableAt ℝ (F x) (unrollTraj Ψ₀ Ψ x T))
    (hΨy : ∀ t : Fin T,
      DifferentiableAt ℝ (fun y' ↦ Ψ (t.val + 1) y' x) (unrollTraj Ψ₀ Ψ x t.val)) :
    (∀ s : Fin (T + 1),
      gradient (fun y_s ↦ unrollLagrangian F Ψ₀ Ψ T x (Function.update y s y_s) lam) (y s) = 0) ↔
      (lam (Fin.last T) = partialGradY F x (unrollTraj Ψ₀ Ψ x T) ∧
        ∀ t : Fin T,
          lam t.castSucc = (stageJacY Ψ₀ Ψ x (t.val + 1)).adjoint (lam t.succ)) := by
  have hyT : y (Fin.last T) = unrollTraj Ψ₀ Ψ x T := hy (Fin.last T)
  have hlast_grad :
      gradient (fun y_s ↦ unrollLagrangian F Ψ₀ Ψ T x (Function.update y (Fin.last T) y_s) lam)
        (y (Fin.last T)) =
        partialGradY F x (unrollTraj Ψ₀ Ψ x T) - lam (Fin.last T) := by
    have hg := hasGradientAt_unrollLagrangian_last Ψ₀ Ψ T x y lam (hyT ▸ hFy)
    simpa [hyT] using hg.gradient
  have hcast_grad : ∀ t : Fin T,
      gradient (fun y_s ↦ unrollLagrangian F Ψ₀ Ψ T x (Function.update y t.castSucc y_s) lam)
        (y t.castSucc) =
        (stageJacY Ψ₀ Ψ x (t.val + 1)).adjoint (lam t.succ) - lam t.castSucc :=
    fun t ↦ (hasGradientAt_unrollLagrangian_castSucc F Ψ₀ x lam t hy (hΨy t)).gradient
  constructor
  · intro hzero
    refine ⟨?_, fun t ↦ ?_⟩
    · have h0 := hzero (Fin.last T)
      rw [hlast_grad, sub_eq_zero] at h0
      exact h0.symm
    · have ht := hzero t.castSucc
      rw [hcast_grad t, sub_eq_zero] at ht
      exact ht.symm
  · rintro ⟨hlamT, hlam_step⟩ s
    refine Fin.lastCases ?_ ?_ s
    · rw [hlast_grad, hlamT, sub_self]
    · intro t
      rw [hcast_grad t, hlam_step t, sub_self]

private lemma kkt_lam_eq_radMultiplier {A : ℕ → (V →L[ℝ] V)} {lamT : V} {T : ℕ}
    {lam : Fin (T + 1) → V} (hlamT : lam (Fin.last T) = lamT)
    (hlam_step : ∀ t : Fin T, lam t.castSucc = (A (t.val + 1)).adjoint (lam t.succ)) :
    ∀ k (hk : k ≤ T), lam ⟨T - k, by omega⟩ = radMultiplier A lamT T k := by
  intro k
  induction k with
  | zero =>
    intro _
    have hlast : (⟨T - 0, by omega⟩ : Fin (T + 1)) = Fin.last T := by ext; simp
    rw [hlast, hlamT, radMultiplier_zero]
  | succ m ih =>
    intro hm
    let t : Fin T := ⟨T - (m + 1), by omega⟩
    have hcs : t.castSucc = ⟨T - (m + 1), by omega⟩ := by ext; rfl
    have hsc : t.succ = ⟨T - m, by omega⟩ := by ext; change T - (m + 1) + 1 = T - m; omega
    have hval : t.val + 1 = T - m := by change T - (m + 1) + 1 = T - m; omega
    rw [← hcs, hlam_step t, hsc, hval, ih (by omega), radMultiplier_succ]

/-- Under primal trajectory feasibility and the KKT multiplier equations, the partial Hilbert
gradient `∂L/∂x` of `unrollLagrangian` with respect to `x` equals `radGrad F Ψ₀ Ψ T x`. -/
theorem gradient_unrollLagrangian_x_eq_radGrad {F : U → V → ℝ} {Ψ₀ : U → V}
    {Ψ : ℕ → V → U → V} {T : ℕ} {x : U} {y lam : Fin (T + 1) → V}
    (hy : ∀ s : Fin (T + 1), y s = unrollTraj Ψ₀ Ψ x s.val)
    (hlamT : lam (Fin.last T) = partialGradY F x (unrollTraj Ψ₀ Ψ x T))
    (hlam_step : ∀ t : Fin T,
      lam t.castSucc = (stageJacY Ψ₀ Ψ x (t.val + 1)).adjoint (lam t.succ))
    (hFx : DifferentiableAt ℝ (fun x' ↦ F x' (unrollTraj Ψ₀ Ψ x T)) x)
    (hΨ₀ : DifferentiableAt ℝ Ψ₀ x)
    (hΨx : ∀ t : Fin T,
      DifferentiableAt ℝ (fun x' ↦ Ψ (t.val + 1) (unrollTraj Ψ₀ Ψ x t.val) x') x) :
    gradient (fun x' ↦ unrollLagrangian F Ψ₀ Ψ T x' y lam) x = radGrad F Ψ₀ Ψ T x := by
  have hF_grad : HasGradientAt (fun x' ↦ F x' (y (Fin.last T)))
      (partialGradX F x (unrollTraj Ψ₀ Ψ x T)) x := by
    rw [hy (Fin.last T), partialGradX_def]
    exact hFx.hasGradientAt
  have h0_grad : HasGradientAt (fun x' ↦ inner ℝ (lam 0) (Ψ₀ x' - y 0))
      ((stageJacX Ψ₀ Ψ x 0).adjoint (lam 0)) x := by
    have hfd : HasFDerivAt (fun x' ↦ Ψ₀ x' - y 0) (stageJacX Ψ₀ Ψ x 0 - 0) x :=
      hΨ₀.hasFDerivAt.sub (hasFDerivAt_const (y 0) x)
    rw [sub_zero] at hfd
    exact hasGradientAt_inner_const_comp (lam 0) hfd
  have hsum_grad : HasGradientAt
      (fun x' ↦ ∑ t : Fin T, inner ℝ (lam t.succ) (Ψ (t.val + 1) (y t.castSucc) x' - y t.succ))
      (∑ t : Fin T, (stageJacX Ψ₀ Ψ x (t.val + 1)).adjoint (lam t.succ)) x := by
    refine hasGradientAt_finset_sum Finset.univ fun t _ ↦ ?_
    have hfd : HasFDerivAt (fun x' ↦ Ψ (t.val + 1) (y t.castSucc) x' - y t.succ)
        (stageJacX Ψ₀ Ψ x (t.val + 1) - 0) x := by
      rw [hy t.castSucc, stageJacX_succ]
      exact (hΨx t).hasFDerivAt.sub (hasFDerivAt_const (y t.succ) x)
    rw [sub_zero] at hfd
    exact hasGradientAt_inner_const_comp (lam t.succ) hfd
  have hL_grad : HasGradientAt (fun x' ↦ unrollLagrangian F Ψ₀ Ψ T x' y lam)
      (partialGradX F x (unrollTraj Ψ₀ Ψ x T) +
        (stageJacX Ψ₀ Ψ x 0).adjoint (lam 0) +
        ∑ t : Fin T, (stageJacX Ψ₀ Ψ x (t.val + 1)).adjoint (lam t.succ)) x := by
    simpa only [funext fun x' ↦ (unrollLagrangian_def F Ψ₀ Ψ T x' y lam).symm] using
      hasGradientAt_add_fn (hasGradientAt_add_fn hF_grad h0_grad) hsum_grad
  rw [hL_grad.gradient, add_assoc,
    show (stageJacX Ψ₀ Ψ x 0).adjoint (lam 0) +
        ∑ t : Fin T, (stageJacX Ψ₀ Ψ x (t.val + 1)).adjoint (lam t.succ) =
      ∑ s : Fin (T + 1), (stageJacX Ψ₀ Ψ x s.val).adjoint (lam s) from
      (Fin.sum_univ_succ fun s : Fin (T + 1) ↦ (stageJacX Ψ₀ Ψ x s.val).adjoint (lam s)).symm]
  have hlam_eq := kkt_lam_eq_radMultiplier hlamT hlam_step
  have hterm : ∀ s : Fin (T + 1),
      (stageJacX Ψ₀ Ψ x s.val).adjoint (lam s) =
        (((stateTransition (stageJacY Ψ₀ Ψ x) s.val T).comp
          (stageJacX Ψ₀ Ψ x s.val)).adjoint)
          (partialGradY F x (unrollTraj Ψ₀ Ψ x T)) := by
    intro s
    have hs_le : T - s.val ≤ T := Nat.sub_le T s.val
    have hsub : T - (T - s.val) = s.val := by omega
    have hlams : lam s = radMultiplier (stageJacY Ψ₀ Ψ x)
        (partialGradY F x (unrollTraj Ψ₀ Ψ x T)) T (T - s.val) := by
      convert hlam_eq (T - s.val) hs_le
      omega
    rw [hlams, radMultiplier_eq_adjoint_stateTransition _ _ hs_le, hsub,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun t ↦ (((stateTransition (stageJacY Ψ₀ Ψ x) t T).comp (stageJacX Ψ₀ Ψ x t)).adjoint)
      (partialGradY F x (unrollTraj Ψ₀ Ψ x T))),
    ← sum_apply, ← map_sum, ← fadJac_eq_sum_stateTransition,
    ← fadGrad_def, radGrad_eq_fadGrad]

end ReverseAD

end Papers.arxiv_2101_11517
