module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Danylo Malyuta, Yue Yu, Purnanand Elango, and Behçet Açıkmeşe, "Advances in Trajectory Optimization
for Space Vehicle Control", arXiv:2108.02335v2, https://arxiv.org/abs/2108.02335v2.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLobatto
public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import PaperLib.Optimization.Control.ZeroOrderHold

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Discretization Methods for Space Vehicle Trajectory Optimization

Formalization of Section 2.2 (`2.2.1`–`2.2.4`) of Malyuta, Yu, Elango, and Açıkmeşe, *Advances in
Trajectory Optimization for Space Vehicle Control* (`arXiv:2108.02335v2`): LTI/linearized dynamics
and mass–spring–damper (`2.2.1`), ZOH (`2.2.2`), RK4 (`2.2.3`), and global/adaptive pseudospectral
collocation with LGR quadrature (`2.2.4`). All declarations live inside
`namespace Papers.arxiv_2108_02335`.

## Main declarations (`arXiv:2108.02335v2`, Sec. 2.2)

- **Sec. 2.2.1 (LTI, linearization, mass–spring–damper)**: `Dynamics.IsLtiTrajectory`,
  `Dynamics.isLtiTrajectory_Ioo_iff_eq_linearVariationOfConstants`,
  `Dynamics.linearizationResidual`, `Dynamics.jacobianEntries_of_hasFDerivAt`,
  `Dynamics.norm_sub_linearization_isLittleO`, `Dynamics.msdStateMat`, `Dynamics.msdInputMat`,
  `Dynamics.msd_secondOrder_iff_lti`, `Dynamics.msd_newton_iff_lti`, `Dynamics.msd_paper_witness`.
- **Sec. 2.2.2 (ZOH and Forward Euler)**: `Dynamics.uniform_temporal_grid_eq_timeGridNode`,
  `Dynamics.staircase_input_eq_of_mem_Ico`, `Dynamics.hasDerivAt_zohStateMat_shift`,
  `Dynamics.ltv_stm_unique_of_hasDerivAt`, `Dynamics.zohInputMat_eq_stm_integral_inv`,
  `Dynamics.zoh_exact_discretization_of_staircase`, `Dynamics.forwardEulerStep`,
  `Dynamics.forwardEulerStep_eq_linear`, `Dynamics.norm_forwardEuler_sub_exp_le`,
  `Dynamics.zoh_stacked_eq_iff`, `Dynamics.zoh_tail_trivial_nullspace`,
  `Dynamics.zoh_ivp_repaired_solution`, `Dynamics.ocp_zoh_feasible_iff_continuous`.
- **Sec. 2.2.3 (RK4)**: `Dynamics.rk4Stage1`–`Dynamics.rk4Stage4`, `Dynamics.rk4Step`,
  `Dynamics.rk4StateMat`, `Dynamics.rk4InputMatLeft`, `Dynamics.rk4InputMatRight`,
  `Dynamics.rk4Step_eq_update`, `Dynamics.norm_rk4StateMat_sub_exp_le`,
  `Dynamics.norm_rk4Step_unforced_sub_zoh_le`, `Dynamics.rk4ColShiftMat`,
  `Dynamics.rk4ColShiftMat_blkdiag_blocks`, `Dynamics.rk4InputStackedMat`,
  `Dynamics.rk4_stacked_eq_iff`, `Dynamics.rk4_tail_trivial_nullspace`,
  `Dynamics.rk4_ivp_unique_leftInv`, `Dynamics.rk4_witness_fin_three`.
- **Sec. 2.2.4 (Global/adaptive pseudospectral collocation and LGR quadrature)**:
  `Dynamics.timeToCheb`, `Dynamics.chebToTime`, `Dynamics.timeIccEquivUnitIcc`,
  `Dynamics.pseudoState`, `Dynamics.pseudoState_node`,
  `Dynamics.pseudoState_uniform_approx_of_continuousOn`, `Dynamics.hasDerivAt_pseudoState`,
  `Dynamics.pseudoState_deriv_eq_collocationDiffMatrix`,
  `Dynamics.selMat`, `Dynamics.pseudoDynamicsMat`, `Dynamics.pseudoInputStackedMat`,
  `Dynamics.pseudoDynamicsMat_id`, `Dynamics.collocation_iff_pseudo_stacked`,
  `Dynamics.cgl_grid_and_root_characterization`, `Lagrange.isUnit_collocationDiffMatrix_submatrix`,
  `Dynamics.lgr_col_zero_elim`, `Dynamics.lgr_integral_form_zero_A`,
  `Dynamics.pseudo_ivp_general_A`,
  `Dynamics.lgr_two_integral_form_witness`, `Dynamics.segNodeToGlobal`, `Dynamics.rectBlockDiag`,
  `Dynamics.localPseudoColShiftMat`, `Dynamics.localPseudoDynamicsMat`,
  `Dynamics.localPseudo_stacked_eq_iff`, `Dynamics.localPseudoDynamicsMat_interface_columns`,
  `Dynamics.localPseudoState_interface_continuous`, `Dynamics.localPseudo_two_segment_witness`,
  `Dynamics.lgrTimeWeight`, `Dynamics.lgrTimeNode`, `Dynamics.integral_poly_eq_sum_lgrTimeWeight`,
  `Dynamics.lgrTimeQuadrature_error_le`, `Dynamics.lgrTimeQuadrature_tendsto_integral`.

## Formalization notes

See `Papers.arxiv_2108_02335.Errata` and `README.md` (`## Formalization Notes`) for the verified
counterexamples and amended statements covering the ZOH IVP sign
(`Dynamics.zoh_ivp_repaired_solution`),
the CGL root polynomial (`Dynamics.cgl_grid_and_root_characterization`), and the LGR integral form
(`Dynamics.lgr_integral_form_zero_A`, `Dynamics.pseudo_ivp_general_A`).
-/

public section

open MeasureTheory
open scoped Matrix Kronecker Polynomial

namespace Papers.arxiv_2108_02335

namespace Dynamics
open _root_.Dynamics

/-! ### 2.2.1 Example Dynamical System and Linearization -/

section ExampleSystem

variable {n m : Type*} [Fintype n] [Fintype m]

/-- An LTI state-input trajectory `(x, u)` satisfies `x'(t) = A x(t) + B u(t)` on `s`. -/
def IsLtiTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : ℝ → n → ℝ)
    (u : ℝ → m → ℝ) (s : Set ℝ) : Prop := ∀ t ∈ s, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t
theorem isLtiTrajectory_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : ℝ → n → ℝ)
    (u : ℝ → m → ℝ) (s : Set ℝ) :
    IsLtiTrajectory A B x u s = ∀ t ∈ s, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t := by rfl
@[simp, grind =] lemma isLtiTrajectory_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {s : Set ℝ} :
    IsLtiTrajectory A B x u s ↔ ∀ t ∈ s, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t := Iff.rfl
/-- Variation-of-constants formula on `[a, b]` (`a ≤ b`) for a continuous LTI trajectory. -/
theorem isLtiTrajectory_Ioo_iff_eq_linearVariationOfConstants [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hu : IntervalIntegrable (fun t ↦ B *ᵥ u t) volume a b) :
    IsLtiTrajectory A B x u (Set.Ioo a b) → ∀ t ∈ Set.Icc a b,
      x t = Matrix.linearVariationOfConstants A (fun s ↦ B *ᵥ u s) a (x a) t :=
  fun hode t ht ↦ Matrix.eq_linearVariationOfConstants_of_hasDerivAt hab hx hu hode t ht
/-- Linearization residual `r(t) = f(x̄(t), ū(t), t) - A(t) x̄(t) - B(t) ū(t)`. -/
def linearizationResidual (f : (n → ℝ) → (m → ℝ) → ℝ → (n → ℝ)) (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n m ℝ) (xbar : ℝ → n → ℝ) (ubar : ℝ → m → ℝ) (t : ℝ) : n → ℝ :=
  f (xbar t) (ubar t) t - A t *ᵥ xbar t - B t *ᵥ ubar t
theorem linearizationResidual_def (f : (n → ℝ) → (m → ℝ) → ℝ → (n → ℝ)) (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n m ℝ) (xbar : ℝ → n → ℝ) (ubar : ℝ → m → ℝ) (t : ℝ) :
    linearizationResidual f A B xbar ubar t =
      f (xbar t) (ubar t) t - A t *ᵥ xbar t - B t *ᵥ ubar t := by rfl
@[simp, grind =] lemma linearizationResidual_apply (f : (n → ℝ) → (m → ℝ) → ℝ → (n → ℝ))
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (xbar : ℝ → n → ℝ) (ubar : ℝ → m → ℝ)
    (t : ℝ) : linearizationResidual f A B xbar ubar t =
      f (xbar t) (ubar t) t - A t *ᵥ xbar t - B t *ᵥ ubar t := by rfl
/-- Coordinate partial derivatives of `f` at `(x̄(t), ū(t))` recover `A(t)` and `B(t)`. -/
theorem jacobianEntries_of_hasFDerivAt [DecidableEq n] [DecidableEq m]
    {f : (n → ℝ) → (m → ℝ) → ℝ → (n → ℝ)} {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {xbar : ℝ → n → ℝ} {ubar : ℝ → m → ℝ} {t : ℝ}
    (hf : HasFDerivAt (fun p : (n → ℝ) × (m → ℝ) ↦ f p.1 p.2 t)
      (((A t).mulVecLin.coprod (B t).mulVecLin).toContinuousLinearMap) (xbar t, ubar t)) :
    (∀ i j : n, fderiv ℝ (fun x ↦ f x (ubar t) t i) (xbar t) (Pi.single j 1) = A t i j) ∧
    (∀ i : n, ∀ k : m,
      fderiv ℝ (fun u ↦ f (xbar t) u t i) (ubar t) (Pi.single k 1) = B t i k) := by
  have hx : HasFDerivAt (fun x : n → ℝ ↦ f x (ubar t) t)
      ((A t).mulVecLin.toContinuousLinearMap) (xbar t) := by
    have hin : HasFDerivAt (fun x : n → ℝ ↦ (x, ubar t))
        ((ContinuousLinearMap.id ℝ (n → ℝ)).prod 0) (xbar t) :=
      (hasFDerivAt_id (xbar t)).prodMk (hasFDerivAt_const (ubar t) (xbar t))
    refine (hf.comp (xbar t) hin).congr_fderiv ?_; ext x i; simp
  have hu : HasFDerivAt (fun u : m → ℝ ↦ f (xbar t) u t)
      ((B t).mulVecLin.toContinuousLinearMap) (ubar t) := by
    have hin : HasFDerivAt (fun u : m → ℝ ↦ (xbar t, u))
        ((0 : (m → ℝ) →L[ℝ] (n → ℝ)).prod (ContinuousLinearMap.id ℝ (m → ℝ))) (ubar t) :=
      (hasFDerivAt_const (xbar t) (ubar t)).prodMk (hasFDerivAt_id (ubar t))
    refine (hf.comp (ubar t) hin).congr_fderiv ?_; ext u i; simp
  refine ⟨fun i j ↦ ?_, fun i k ↦ ?_⟩
  · have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt.comp
      (xbar t) hx
    change HasFDerivAt (fun x ↦ f x (ubar t) t i) _ (xbar t) at hp; rw [hp.fderiv]
    simp [Matrix.mulVec_single]
  · have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt.comp
      (ubar t) hu
    change HasFDerivAt (fun u ↦ f (xbar t) u t i) _ (ubar t) at hp; rw [hp.fderiv]
    simp [Matrix.mulVec_single]
/-- First-order linearization error `f(x, u, t) - (A x + B u + r) = o(‖(x, u) - (x̄, ū)‖)`. -/
theorem norm_sub_linearization_isLittleO
    {f : (n → ℝ) → (m → ℝ) → ℝ → (n → ℝ)} {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {xbar : ℝ → n → ℝ} {ubar : ℝ → m → ℝ} {t : ℝ}
    (hf : HasFDerivAt (fun p : (n → ℝ) × (m → ℝ) ↦ f p.1 p.2 t)
      (((A t).mulVecLin.coprod (B t).mulVecLin).toContinuousLinearMap) (xbar t, ubar t)) :
    (fun p : (n → ℝ) × (m → ℝ) ↦
      f p.1 p.2 t - (A t *ᵥ p.1 + B t *ᵥ p.2 + linearizationResidual f A B xbar ubar t))
      =o[nhds (xbar t, ubar t)] (fun p ↦ p - (xbar t, ubar t)) := by
  refine hf.isLittleO.congr' (Filter.Eventually.of_forall fun p ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [linearizationResidual_apply]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coprod_apply,
    Matrix.mulVecLin_apply, Prod.fst_sub, Prod.snd_sub, Matrix.mulVec_sub]; abel
end ExampleSystem
section MassSpringDamper
/-- Mass–spring–damper state matrix `[[0, 1], [-ω_n^2, -2 ζ ω_n]]`. -/
def msdStateMat (ζ ωn : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-(ωn ^ 2), -(2 * ζ * ωn)]]
theorem msdStateMat_def (ζ ωn : ℝ) :
    msdStateMat ζ ωn = Matrix.of ![![0, 1], ![-(ωn ^ 2), -(2 * ζ * ωn)]] := by rfl
@[simp, grind =] lemma msdStateMat_apply (ζ ωn : ℝ) (i j : Fin 2) :
    msdStateMat ζ ωn i j = ![![0, 1], ![-(ωn ^ 2), -(2 * ζ * ωn)]] i j := by rfl
/-- Mass–spring–damper input matrix `[0; m⁻¹]`. -/
noncomputable def msdInputMat (m : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![m⁻¹]]
theorem msdInputMat_def (m : ℝ) : msdInputMat m = Matrix.of ![![0], ![m⁻¹]] := by rfl
@[simp, grind =] lemma msdInputMat_apply (m : ℝ) (i : Fin 2) (j : Fin 1) :
    msdInputMat m i j = ![![0], ![m⁻¹]] i j := by rfl
/-- Equivalence between `r'' + 2 ζ ω_n r' + ω_n^2 r = m⁻¹ f` (`m ≠ 0`) and `eq:msd_lti`. -/
theorem msd_secondOrder_iff_lti {ζ ωn m t : ℝ} (hm : m ≠ 0) (r v f : ℝ → ℝ) :
    (HasDerivAt r (v t) t ∧
      HasDerivAt v ((f t - 2 * m * ζ * ωn * v t - m * ωn ^ 2 * r t) / m) t) ↔
      HasDerivAt (fun s ↦ ![r s, v s])
        (msdStateMat ζ ωn *ᵥ ![r t, v t] + msdInputMat m *ᵥ ![f t]) t := by
  have hpi : (msdStateMat ζ ωn *ᵥ ![r t, v t] + msdInputMat m *ᵥ ![f t]) =
      ![v t, (f t - 2 * m * ζ * ωn * v t - m * ωn ^ 2 * r t) / m] := by
    ext i; fin_cases i
    · simp [msdStateMat_apply, msdInputMat_apply, Matrix.mulVec, dotProduct]
    · simp [msdStateMat_apply, msdInputMat_apply, Matrix.mulVec, dotProduct]; field_simp [hm]; ring
  rw [hpi, hasDerivAt_pi]
  refine ⟨fun ⟨hr, hv⟩ i ↦ ?_, fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩⟩
  fin_cases i <;> [simpa using hr; simpa using hv]
/-- Newton-form equivalence `m r''(t) + 2 m ζ ω_n r'(t) + m ω_n^2 r(t) = f(t)` (`m ≠ 0`). -/
theorem msd_newton_iff_lti {ζ ωn m t : ℝ} (hm : m ≠ 0) {r v a f : ℝ → ℝ}
    (hr : HasDerivAt r (v t) t) (hv : HasDerivAt v (a t) t) :
    m * a t + 2 * m * ζ * ωn * v t + m * ωn ^ 2 * r t = f t ↔
      HasDerivAt (fun s ↦ ![r s, v s])
        (msdStateMat ζ ωn *ᵥ ![r t, v t] + msdInputMat m *ᵥ ![f t]) t := by
  rw [← msd_secondOrder_iff_lti hm r v f]
  refine ⟨fun hn ↦ ⟨hr, (show a t = (f t - 2 * m * ζ * ωn * v t - m * ωn ^ 2 * r t) / m by
    rw [eq_div_iff hm]; linarith) ▸ hv⟩, fun ⟨_, hv2⟩ ↦ ?_⟩
  rw [hv.unique hv2, mul_div_cancel₀ _ hm]; ring
/-- Paper parameters witness (`m = 1`, `ζ = 2 / 10`, `ω_n = 2`), piecewise-`C¹` step response,
steady state `r ≡ 1 / 4`, and `m = 0` failure witness. -/
theorem msd_paper_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := msdStateMat (2 / 10) 2
    let B : Matrix (Fin 2) (Fin 1) ℝ := msdInputMat 1
    let u : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 0
    let f : ℝ → Fin 2 → ℝ := fun t ↦ B *ᵥ piecewiseConstFun 0 2 2 u t
    let x : ℝ → Fin 2 → ℝ := Matrix.linearVariationOfConstants A f 0 0
    A = Matrix.of ![![0, 1], ![-4, -4 / 5]] ∧ B = Matrix.of ![![0], ![1]] ∧
      (x 0 = 0 ∧ ContinuousOn x (Set.Icc 0 2) ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 2 \ (gridNodesFinset 0 2 2 : Set ℝ),
          HasDerivAt x (A *ᵥ x t + B *ᵥ piecewiseConstFun 0 2 2 u t) t) ∧
      HasDerivAt (fun _ : ℝ ↦ ![(1 / 4 : ℝ), (0 : ℝ)]) (A *ᵥ ![1 / 4, 0] + B *ᵥ ![1]) 0 ∧
      ¬ HasDerivAt (fun _ : ℝ ↦ ![(1 / 4 : ℝ), (0 : ℝ)])
        (msdStateMat (2 / 10) 2 *ᵥ ![1 / 4, 0] + msdInputMat 0 *ᵥ ![1]) 0 := by
  intro A B u f x
  have hA : A = Matrix.of ![![0, 1], ![-4, -4 / 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, msdStateMat_apply] <;> norm_num
  have hB : B = Matrix.of ![![0], ![1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, msdInputMat_apply]
  have hvoc := hasDerivAt_linearVariationOfConstants_piecewiseConstFun A B (a := 0) (b := 2)
    (by norm_num) 2 0 u
  have hzero : A *ᵥ ![1 / 4, 0] + B *ᵥ ![1] = 0 := by ext i; fin_cases i <;> simp [hA, hB]
  refine ⟨hA, hB, ⟨Matrix.linearVariationOfConstants_self A f 0 0, hvoc.1, hvoc.2.1⟩,
    hzero.symm ▸ hasDerivAt_const 0 ![(1 / 4 : ℝ), (0 : ℝ)], fun hbad ↦ ?_⟩
  have h1 := congr_fun (hbad.unique (hasDerivAt_const 0 ![(1 / 4 : ℝ), (0 : ℝ)])) 1
  simp [msdStateMat_apply, msdInputMat_apply, Matrix.mulVec, dotProduct] at h1
end MassSpringDamper

/-! ### 2.2.2 Zeroth-Order Hold Discretization -/

section ZOHSection

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Connection between 1-indexed grid `(k - 1) / (N - 1) * t_f` (`2 ≤ N`) and `timeGridNode`. -/
theorem uniform_temporal_grid_eq_timeGridNode {tf : ℝ} {N : ℕ} (hN : 2 ≤ N) :
    (∀ k : Fin N, (((k.1 + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - 1) * tf =
      timeGridNode 0 tf (N - 1) k.1) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ N →
      ((k : ℝ) - 1) / ((N : ℝ) - 1) * tf = timeGridNode 0 tf (N - 1) (k - 1)) := by
  have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.le_trans (by decide) hN), Nat.cast_one]
  refine ⟨fun k ↦ ?_, fun k hk1 _ ↦ ?_⟩
  · rw [timeGridNode_apply, timeGridStep_apply, zero_add, sub_zero, hN_cast]; push_cast; ring
  · rw [timeGridNode_apply, timeGridStep_apply, zero_add, sub_zero, hN_cast,
      Nat.cast_sub hk1, Nat.cast_one]; ring
/-- Staircase input evaluation on `[t_k, t_{k+1})`. -/
theorem staircase_input_eq_of_mem_Ico {U : Type*} {tf t : ℝ} {N k : ℕ}
    (htf : 0 < tf) (hN : 2 ≤ N) (hk : k < N - 1) (u : ℕ → U)
    (ht : t ∈ Set.Ico (timeGridNode 0 tf (N - 1) k) (timeGridNode 0 tf (N - 1) (k + 1))) :
    piecewiseConstFun 0 tf (N - 1) u t = u k ∧
      clampedPiecewiseConstFun 0 tf (N - 1) u t = u k :=
  ⟨piecewiseConstFun_apply_of_mem_Ico htf (Nat.sub_pos_of_lt hN) u ht,
    clampedPiecewiseConstFun_apply_of_mem_Ico htf (Nat.sub_pos_of_lt hN) hk u ht⟩

section STMAndNorms
open scoped Matrix.Norms.L2Operator
/-- LTI state transition matrix ODE: `d/dt Φ(t - t_k) = Ã Φ(t - t_k)` with `Φ(0) = I`. -/
theorem hasDerivAt_zohStateMat_shift [DecidableEq n] (A : Matrix n n ℝ) (tk t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ zohStateMat A (s - tk)) (A * zohStateMat A (t - tk)) t ∧
      zohStateMat A (tk - tk) = 1 := by
  refine ⟨?_, by simp [sub_self, zohStateMat_zero]⟩
  have hcomp := (hasDerivAt_zohStateMat A (t - tk)).scomp t ((hasDerivAt_id t).sub_const tk)
  change HasDerivAt (fun s (i : n) (j : n) ↦ zohStateMat A (s - tk) i j)
    (fun i j ↦ (A * zohStateMat A (t - tk)) i j) t
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
  let ev : Matrix n n ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  simpa [ev, Function.comp_def] using ev.hasFDerivAt.comp_hasDerivAt t hcomp
/-- Uniqueness for LTV state-transition matrix ODEs `Φ'(t) = A(t) Φ(t)` on `[a, b]`. -/
theorem ltv_stm_unique_of_hasDerivAt {A Φ₁ Φ₂ : ℝ → Matrix n n ℝ}
    {a b : ℝ} (hab : a ≤ b) (hA : ContinuousOn A (Set.Icc a b))
    (h1 : ∀ t ∈ Set.Icc a b, HasDerivWithinAt Φ₁ (A t * Φ₁ t) (Set.Icc a b) t)
    (h2 : ∀ t ∈ Set.Icc a b, HasDerivWithinAt Φ₂ (A t * Φ₂ t) (Set.Icc a b) t)
    (hinit : Φ₁ a = Φ₂ a) : ∀ t ∈ Set.Icc a b, Φ₁ t = Φ₂ t := by
  classical
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hA.norm
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
    (f := fun t ↦ Φ₁ t - Φ₂ t) (f' := fun t ↦ A t * (Φ₁ t - Φ₂ t))
    (δ := 0) (K := max C 0) (ε := 0) (Set.left_mem_Icc.mpr hab)
    (fun t ht ↦ ((h1 t ht).sub (h2 t ht)).congr_deriv (Matrix.mul_sub (A t) (Φ₁ t) (Φ₂ t)).symm)
    (by simp [hinit]) fun t ht ↦ by
      rw [add_zero]; exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
        ((hC (Set.mem_image_of_mem _ ht)).trans (le_max_left C 0)) (norm_nonneg _))
  intro t ht
  have hgb := TauCeti.gronwallBound_zero_le_mul_exp (K := max C 0) (ε := 0) (x := |t - a|)
    (le_max_right C 0) le_rfl
  simp only [zero_mul] at hgb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hgron t ht).trans hgb))
omit [Fintype m] in
/-- Integral formula `B = A ∫_0^h Φ(τ, 0)⁻¹ dτ B̃` matching `eq:zoh_AB`. -/
theorem zohInputMat_eq_stm_integral_inv [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℝ) :
    zohInputMat A B h = zohStateMat A h * (∫ τ in (0 : ℝ)..h, (zohStateMat A τ)⁻¹) * B := by
  rw [zohInputMat_def]; congr 2
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [zohStateMat_inv, zohStateMat_def]
/-- Exact ZOH state propagation on the `N`-node (`2 ≤ N`) uniform grid under staircase input. -/
theorem zoh_exact_discretization_of_staircase [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {tf : ℝ} (htf : 0 ≤ tf) {N : ℕ} (hN : 2 ≤ N) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) :
    let h := timeGridStep 0 tf (N - 1)
    let f : ℝ → n → ℝ := fun t ↦ B *ᵥ piecewiseConstFun 0 tf (N - 1) u t
    let x : ℝ → n → ℝ := Matrix.linearVariationOfConstants A f 0 x₀
    (ContinuousOn x (Set.Icc 0 tf) ∧ timeGridNode 0 tf (N - 1) (N - 1) = tf ∧
      (∀ t ∈ Set.Ioo 0 tf \ (gridNodesFinset 0 tf (N - 1) : Set ℝ),
        HasDerivAt x (A *ᵥ x t + f t) t) ∧
      (∀ k : Fin N, x (timeGridNode 0 tf (N - 1) k.1) =
        Matrix.controlTrajectory (zohStateMat A h) (zohInputMat A B h) x₀ u k.1)) ∧
    (∀ y : ℝ → n → ℝ, ContinuousOn y (Set.Icc 0 tf) →
      (∀ t ∈ Set.Ioo 0 tf \ (gridNodesFinset 0 tf (N - 1) : Set ℝ),
        HasDerivAt y (A *ᵥ y t + f t) t) →
      ∀ k : Fin N, y (timeGridNode 0 tf (N - 1) k.1) =
        Matrix.controlTrajectory (zohStateMat A h) (zohInputMat A B h) (y 0) u k.1) := by
  have hvoc := hasDerivAt_linearVariationOfConstants_piecewiseConstFun A B htf (N - 1) x₀ u
  exact ⟨⟨hvoc.1, timeGridNode_eq_right 0 tf (Nat.sub_pos_of_lt hN).ne', hvoc.2.1,
      fun k ↦ hvoc.2.2 k.1 (Nat.le_sub_one_of_lt k.isLt)⟩,
    fun y hc hd k ↦ eq_zoh_trajectory_of_piecewiseConstFun htf hc hd k.1
      (Nat.le_sub_one_of_lt k.isLt)⟩
end STMAndNorms
/-- Forward Euler discrete update `x_{k+1} = x_k + h (A x_k + B u_k)`. -/
def forwardEulerStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℝ)
    (x : n → ℝ) (u : m → ℝ) : n → ℝ := x + h • (A *ᵥ x + B *ᵥ u)
theorem forwardEulerStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℝ)
    (x : n → ℝ) (u : m → ℝ) : forwardEulerStep A B h x u = x + h • (A *ᵥ x + B *ᵥ u) := by rfl
@[simp, grind =] lemma forwardEulerStep_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℝ)
    (x : n → ℝ) (u : m → ℝ) : forwardEulerStep A B h x u = x + h • (A *ᵥ x + B *ᵥ u) := by rfl
/-- Matrix-linear form `x + h (A x + B u) = (1 + h A) x + (h B) u` of `forwardEulerStep`. -/
theorem forwardEulerStep_eq_linear [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℝ)
    (x : n → ℝ) (u : m → ℝ) :
    forwardEulerStep A B h x u = (1 + h • A) *ᵥ x + (h • B) *ᵥ u := by
  rw [forwardEulerStep_apply, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, smul_add]; abel
section NormBounds
variable [DecidableEq n]
open scoped Matrix.Norms.L2Operator
/-- Tail bound `‖exp X - ∑ k < d, (k!)⁻¹ • X^k‖ ≤ ((d!)⁻¹ * exp ‖X‖) * ‖X‖^d`. -/
private lemma norm_exp_sub_partialSum_le (X : Matrix n n ℝ) (d : ℕ) :
    ‖NormedSpace.exp X - ∑ k ∈ Finset.range d, (k.factorial : ℝ)⁻¹ • X ^ k‖ ≤
      ((d.factorial : ℝ)⁻¹ * Real.exp ‖X‖) * ‖X‖ ^ d := by
  let f : ℕ → Matrix n n ℝ := fun k ↦ (k.factorial : ℝ)⁻¹ • X ^ k
  have hsum_exp : HasSum f
      (NormedSpace.exp X - ∑ k ∈ Finset.range d, f k + ∑ k ∈ Finset.range d, f k) := by
    simpa only [sub_add_cancel] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hnorm_term : ∀ j : ℕ, ‖f (j + d)‖ ≤
      ((d.factorial : ℝ)⁻¹ * ‖X‖ ^ d) * ((j.factorial : ℝ)⁻¹ * ‖X‖ ^ j) := fun j ↦ by
    have hfac : d.factorial * j.factorial ≤ (j + d).factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d j)
      have hp : 0 < (j + d).choose d := Nat.choose_pos (Nat.le_add_left d j)
      rw [Nat.add_sub_cancel] at hc; nlinarith [mul_comm j.factorial d.factorial]
    have hinv : (((j + d).factorial : ℝ)⁻¹) ≤ (d.factorial : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹ := by
      rw [← mul_inv]; exact inv_anti₀ (by positivity)
        (by exact_mod_cast (by simpa [Nat.cast_mul] using hfac))
    have hpow_le : ∀ m : ℕ, ‖X ^ m‖ ≤ ‖X‖ ^ m := fun m ↦ by
      cases m with
      | zero => simpa using Matrix.l2_opNorm_one_le (n := n) (𝕜 := ℝ)
      | succ k => exact norm_pow_le' X (Nat.succ_pos k)
    have hpow : ‖X ^ (j + d)‖ ≤ ‖X‖ ^ j * ‖X‖ ^ d := by
      rw [pow_add]; exact (norm_mul_le _ _).trans (mul_le_mul (hpow_le j) (hpow_le d)
        (norm_nonneg _) (by positivity))
    dsimp only [f]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ((j + d).factorial : ℝ)⁻¹ * ‖X ^ (j + d)‖
        ≤ ((d.factorial : ℝ)⁻¹ * (j.factorial : ℝ)⁻¹) * (‖X‖ ^ j * ‖X‖ ^ d) :=
          mul_le_mul hinv hpow (norm_nonneg _) (by positivity)
      _ = ((d.factorial : ℝ)⁻¹ * ‖X‖ ^ d) * ((j.factorial : ℝ)⁻¹ * ‖X‖ ^ j) := by ring
  have hreal : HasSum (fun j : ℕ ↦ ((d.factorial : ℝ)⁻¹ * ‖X‖ ^ d) *
      ((j.factorial : ℝ)⁻¹ * ‖X‖ ^ j)) (((d.factorial : ℝ)⁻¹ * ‖X‖ ^ d) * Real.exp ‖X‖) := by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖).mul_left ((d.factorial : ℝ)⁻¹ * ‖X‖ ^ d)
  simpa [mul_comm, mul_assoc, mul_left_comm] using
    ((hasSum_nat_add_iff d).mpr hsum_exp).norm_le_of_bounded hreal hnorm_term
/-- **Second-order matrix-exponential truncation bound for Forward Euler**. -/
theorem norm_forwardEuler_sub_exp_le (h : ℝ) (A : Matrix n n ℝ) :
    ‖(1 + h • A) - NormedSpace.exp (h • A)‖ ≤
      (2⁻¹ * Real.exp (|h| * ‖A‖) * ‖A‖ ^ 2) * |h| ^ 2 := by
  have h2 := norm_exp_sub_partialSum_le (h • A) 2
  have hps : ∑ k ∈ Finset.range 2, (k.factorial : ℝ)⁻¹ • (h • A) ^ k = 1 + h • A := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hps, show ‖h • A‖ = |h| * ‖A‖ from by rw [norm_smul, Real.norm_eq_abs], norm_sub_rev,
    mul_pow] at h2
  simpa [Nat.factorial, mul_assoc, mul_comm, mul_left_comm] using h2
end NormBounds
section ZOHStackedAndOCP
variable [DecidableEq n]
/-- Stacked ZOH linear system equivalence (`eq:zoh_stacked_explicit`, `eq:zoh_stacked`). -/
theorem zoh_stacked_eq_iff (M : ℕ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X : Fin (M + 1) × n → ℝ) (U : Fin M × m → ℝ) :
    zohDynamicsMat M A *ᵥ X = zohInputStackedMat M B *ᵥ U ↔
      ∀ k : Fin M, (fun i ↦ X (k.succ, i)) =
        A *ᵥ (fun i ↦ X (k.castSucc, i)) + B *ᵥ (fun j ↦ U (k, j)) :=
  zohDynamicsMat_mulVec_eq_iff A B X U
/-- Trivial nullspace (`ker F_{2:} = {0}`) and normal-matrix invertibility of `F_{2:}`. -/
theorem zoh_tail_trivial_nullspace (M : ℕ) (A : Matrix n n ℝ) :
    Function.Injective (zohDynamicsTailMat M A).mulVec ∧
      LinearMap.ker (zohDynamicsTailMat M A).mulVecLin = ⊥ ∧
      ((zohDynamicsTailMat M A)ᵀ * zohDynamicsTailMat M A).PosDef :=
  ⟨zohDynamicsTailMat_mulVec_injective M A, ker_zohDynamicsTailMat_eq_bot M A,
    posDef_zohDynamicsTailMat_transpose_mul M A⟩
/-- **Repaired ZOH IVP solution** (`eq:zoh_solution` sign repair):
`F X = G U ↔ X_{2:} = F_{2:}^+ (G U - F_1 x_1)` given `zohInitState X = x₁`. -/
theorem zoh_ivp_repaired_solution {M : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {x₁ : n → ℝ} {X : Fin (M + 1) × n → ℝ} {U : Fin M × m → ℝ} (hx₁ : zohInitState X = x₁) :
    zohDynamicsMat M A *ᵥ X = zohInputStackedMat M B *ᵥ U ↔
      zohTailState X = (((zohDynamicsTailMat M A)ᵀ * zohDynamicsTailMat M A)⁻¹ *
          (zohDynamicsTailMat M A)ᵀ) *ᵥ
          (zohInputStackedMat M B *ᵥ U - zohDynamicsInitMat M A *ᵥ x₁) :=
  zoh_ivp_unique_leftInv A B hx₁
/-- **ZOH OCP feasibility bridge** (`problem:ocp_zoh`): for `0 < t_f` and `2 ≤ N`, stacked ZOH
feasibility `F X = G U` holds iff `X` matches the continuous piecewise-`C¹` LTI trajectory `x`
under staircase input `u_pc = piecewiseConstFun 0 t_f (N - 1) uSeq`. -/
theorem ocp_zoh_feasible_iff_continuous (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {tf : ℝ} (htf : 0 < tf) {N : ℕ} (hN : 2 ≤ N) (X : Fin (N - 1 + 1) × n → ℝ)
    (U : Fin (N - 1) × m → ℝ) {p : Type*} (b : (n → ℝ) → (n → ℝ) → ℝ → p)
    (Lu : (m → ℝ) → ℝ) :
    let h := timeGridStep 0 tf (N - 1)
    let uSeq : ℕ → m → ℝ := fun k ↦ if hk : k < N - 1 then fun j ↦ U (⟨k, hk⟩, j) else 0
    let u_pc : ℝ → m → ℝ := piecewiseConstFun 0 tf (N - 1) uSeq
    let x : ℝ → n → ℝ :=
      Matrix.linearVariationOfConstants A (fun t ↦ B *ᵥ u_pc t) 0 (zohInitState X)
    (zohDynamicsMat (N - 1) (zohStateMat A h) *ᵥ X =
        zohInputStackedMat (N - 1) (zohInputMat A B h) *ᵥ U ↔
      (∀ k : Fin (N - 1 + 1), (fun i ↦ X (k, i)) = x (timeGridNode 0 tf (N - 1) k.1))) ∧
    (zohDynamicsMat (N - 1) (zohStateMat A h) *ᵥ X =
        zohInputStackedMat (N - 1) (zohInputMat A B h) *ᵥ U →
      (∀ t ∈ Set.Ioo 0 tf \ (gridNodesFinset 0 tf (N - 1) : Set ℝ),
        HasDerivAt x (A *ᵥ x t + B *ᵥ u_pc t) t) ∧
      (b (zohInitState X) (fun i ↦ X (Fin.last (N - 1), i))
        (timeGridNode 0 tf (N - 1) (N - 1)) = b (x 0) (x tf) tf)) ∧
    (tf / ((N : ℝ) - 1) * ∑ k : Fin (N - 1), Lu (fun j ↦ U (k, j)) =
      ∫ t in (0 : ℝ)..tf, Lu (u_pc t)) := by
  intro h uSeq u_pc x
  have h1N : 1 ≤ N := Nat.le_trans (by decide) hN; have hNpos : 0 < N - 1 := Nat.sub_pos_of_lt hN
  have hvoc := hasDerivAt_linearVariationOfConstants_piecewiseConstFun A B htf.le (N - 1)
    (zohInitState X) uSeq
  have hstack_iff : zohDynamicsMat (N - 1) (zohStateMat A h) *ᵥ X =
        zohInputStackedMat (N - 1) (zohInputMat A B h) *ᵥ U ↔
      ∀ k : Fin (N - 1 + 1), (fun i ↦ X (k, i)) = x (timeGridNode 0 tf (N - 1) k.1) := by
    rw [zohDynamicsMat_mulVec_eq_iff_controlTrajectory]
    exact ⟨fun h0 k ↦ (h0 k).trans (hvoc.2.2 k.1 (Nat.le_of_lt_succ k.isLt)).symm,
      fun h0 k ↦ (h0 k).trans (hvoc.2.2 k.1 (Nat.le_of_lt_succ k.isLt))⟩
  refine ⟨hstack_iff, fun hstack ↦ ⟨hvoc.2.1, ?_⟩, ?_⟩
  · have hx0 : x 0 = zohInitState X := by
      have h0 := (hstack_iff.mp hstack 0).symm; rw [Fin.val_zero, timeGridNode_zero] at h0
      exact h0.trans (funext fun i ↦ (zohInitState_apply X i).symm)
    have hxtf : x tf = fun i ↦ X (Fin.last (N - 1), i) := by
      have hlast := (hstack_iff.mp hstack (Fin.last (N - 1))).symm
      rwa [Fin.val_last, timeGridNode_eq_right 0 tf hNpos.ne'] at hlast
    rw [hx0, hxtf, timeGridNode_eq_right 0 tf hNpos.ne']
  · have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub h1N, Nat.cast_one]
    rw [integral_comp_piecewiseConstFun 0 tf hNpos uSeq Lu, smul_eq_mul, timeGridStep_apply,
      sub_zero, hcast, Finset.sum_range]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp [uSeq, k.isLt]
end ZOHStackedAndOCP
end ZOHSection

/-! ### 2.2.3 Classic Fourth-Order Runge–Kutta Discretization -/

section RK4Section

variable {n m : Type*}

section RK4Stages

variable [Fintype n] [Fintype m]

/-- First RK4 stage `k₁ = A x + B u₀`. -/
def rk4Stage1 (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u₀ : m → ℝ) : n → ℝ :=
  A *ᵥ x + B *ᵥ u₀
theorem rk4Stage1_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u₀ : m → ℝ) :
    rk4Stage1 A B x u₀ = A *ᵥ x + B *ᵥ u₀ := by rfl
@[simp, grind =] lemma rk4Stage1_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u₀ : m → ℝ) : rk4Stage1 A B x u₀ = A *ᵥ x + B *ᵥ u₀ := by rfl
/-- Second RK4 stage `k₂ = A (x + (h / 2) k₁) + B ((1 / 2) (u₀ + u₁))`. -/
noncomputable def rk4Stage2 (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u₀ u₁ : m → ℝ) : n → ℝ :=
  A *ᵥ (x + (h / 2) • rk4Stage1 A B x u₀) + B *ᵥ ((1 / 2 : ℝ) • (u₀ + u₁))
theorem rk4Stage2_def (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u₀ u₁ : m → ℝ) : rk4Stage2 h A B x u₀ u₁ =
      A *ᵥ (x + (h / 2) • rk4Stage1 A B x u₀) + B *ᵥ ((1 / 2 : ℝ) • (u₀ + u₁)) := by rfl
@[simp, grind =] lemma rk4Stage2_apply (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u₀ u₁ : m → ℝ) : rk4Stage2 h A B x u₀ u₁ =
      A *ᵥ (x + (h / 2) • rk4Stage1 A B x u₀) + B *ᵥ ((1 / 2 : ℝ) • (u₀ + u₁)) := by rfl
/-- Third RK4 stage `k₃ = A (x + (h / 2) k₂) + B ((1 / 2) (u₀ + u₁))`. -/
noncomputable def rk4Stage3 (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u₀ u₁ : m → ℝ) : n → ℝ :=
  A *ᵥ (x + (h / 2) • rk4Stage2 h A B x u₀ u₁) + B *ᵥ ((1 / 2 : ℝ) • (u₀ + u₁))
theorem rk4Stage3_def (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u₀ u₁ : m → ℝ) : rk4Stage3 h A B x u₀ u₁ =
      A *ᵥ (x + (h / 2) • rk4Stage2 h A B x u₀ u₁) + B *ᵥ ((1 / 2 : ℝ) • (u₀ + u₁)) := by rfl
@[simp, grind =] lemma rk4Stage3_apply (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u₀ u₁ : m → ℝ) : rk4Stage3 h A B x u₀ u₁ =
      A *ᵥ (x + (h / 2) • rk4Stage2 h A B x u₀ u₁) + B *ᵥ ((1 / 2 : ℝ) • (u₀ + u₁)) := by rfl
/-- Fourth RK4 stage `k₄ = A (x + h k₃) + B u₁`. -/
noncomputable def rk4Stage4 (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u₀ u₁ : m → ℝ) : n → ℝ := A *ᵥ (x + h • rk4Stage3 h A B x u₀ u₁) + B *ᵥ u₁
theorem rk4Stage4_def (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u₀ u₁ : m → ℝ) : rk4Stage4 h A B x u₀ u₁ =
      A *ᵥ (x + h • rk4Stage3 h A B x u₀ u₁) + B *ᵥ u₁ := by rfl
@[simp, grind =] lemma rk4Stage4_apply (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u₀ u₁ : m → ℝ) : rk4Stage4 h A B x u₀ u₁ =
      A *ᵥ (x + h • rk4Stage3 h A B x u₀ u₁) + B *ᵥ u₁ := by rfl
/-- Classic four-stage RK4 update `x + (h / 6) (k₁ + 2 k₂ + 2 k₃ + k₄)`. -/
noncomputable def rk4Step (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u₀ u₁ : m → ℝ) : n → ℝ := x + (h / 6) • (rk4Stage1 A B x u₀ +
      (2 : ℝ) • rk4Stage2 h A B x u₀ u₁ + (2 : ℝ) • rk4Stage3 h A B x u₀ u₁ +
      rk4Stage4 h A B x u₀ u₁)
theorem rk4Step_def (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ) (u₀ u₁ : m → ℝ) :
    rk4Step h A B x u₀ u₁ = x + (h / 6) • (rk4Stage1 A B x u₀ + (2 : ℝ) • rk4Stage2 h A B x u₀ u₁ +
      (2 : ℝ) • rk4Stage3 h A B x u₀ u₁ + rk4Stage4 h A B x u₀ u₁) := by rfl
@[simp, grind =] lemma rk4Step_apply (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x : n → ℝ)
    (u₀ u₁ : m → ℝ) : rk4Step h A B x u₀ u₁ = x + (h / 6) • (rk4Stage1 A B x u₀ +
      (2 : ℝ) • rk4Stage2 h A B x u₀ u₁ + (2 : ℝ) • rk4Stage3 h A B x u₀ u₁ +
      rk4Stage4 h A B x u₀ u₁) := by rfl

end RK4Stages

section RK4Matrices

variable [Fintype n] [DecidableEq n]

/-- Closed-form RK4 state matrix `I + h Ã + (h^2/2) Ã^2 + (h^3/6) Ã^3 + (h^4/24) Ã^4`. -/
noncomputable def rk4StateMat (h : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  1 + h • A + (h ^ 2 / 2) • A ^ 2 + (h ^ 3 / 6) • A ^ 3 + (h ^ 4 / 24) • A ^ 4
theorem rk4StateMat_def (h : ℝ) (A : Matrix n n ℝ) : rk4StateMat h A =
    1 + h • A + (h ^ 2 / 2) • A ^ 2 + (h ^ 3 / 6) • A ^ 3 + (h ^ 4 / 24) • A ^ 4 := by rfl
@[simp, grind =] lemma rk4StateMat_apply (h : ℝ) (A : Matrix n n ℝ) : rk4StateMat h A =
    1 + h • A + (h ^ 2 / 2) • A ^ 2 + (h ^ 3 / 6) • A ^ 3 + (h ^ 4 / 24) • A ^ 4 := by rfl
/-- Closed-form RK4 left input matrix. -/
noncomputable def rk4InputMatLeft (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Matrix n m ℝ :=
  ((h / 2) • (1 : Matrix n n ℝ) + (h ^ 2 / 3) • A + (h ^ 3 / 8) • A ^ 2 +
    (h ^ 4 / 24) • A ^ 3) * B
theorem rk4InputMatLeft_def (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    rk4InputMatLeft h A B = ((h / 2) • (1 : Matrix n n ℝ) + (h ^ 2 / 3) • A +
      (h ^ 3 / 8) • A ^ 2 + (h ^ 4 / 24) • A ^ 3) * B := by rfl
@[simp, grind =] lemma rk4InputMatLeft_apply (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    rk4InputMatLeft h A B = ((h / 2) • (1 : Matrix n n ℝ) + (h ^ 2 / 3) • A +
      (h ^ 3 / 8) • A ^ 2 + (h ^ 4 / 24) • A ^ 3) * B := by rfl
/-- Closed-form RK4 right input matrix `((h / 2) I + (h^2 / 6) Ã + (h^3 / 24) Ã^2) B̃`. -/
noncomputable def rk4InputMatRight (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Matrix n m ℝ :=
  ((h / 2) • (1 : Matrix n n ℝ) + (h ^ 2 / 6) • A + (h ^ 3 / 24) • A ^ 2) * B
theorem rk4InputMatRight_def (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    rk4InputMatRight h A B =
      ((h / 2) • (1 : Matrix n n ℝ) + (h ^ 2 / 6) • A + (h ^ 3 / 24) • A ^ 2) * B := by rfl
@[simp, grind =] lemma rk4InputMatRight_apply (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    rk4InputMatRight h A B =
      ((h / 2) • (1 : Matrix n n ℝ) + (h ^ 2 / 6) • A + (h ^ 3 / 24) • A ^ 2) * B := by rfl
/-- **Exact algebraic equivalence** (`eq:rk4_update`) between `rk4Step` and LTI matrices. -/
theorem rk4Step_eq_update [Fintype m] (h : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : n → ℝ) (u₀ u₁ : m → ℝ) : rk4Step h A B x u₀ u₁ =
      rk4StateMat h A *ᵥ x + rk4InputMatLeft h A B *ᵥ u₀ + rk4InputMatRight h A B *ᵥ u₁ := by
  simp only [rk4Step_apply, rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply, rk4Stage1_apply,
    rk4StateMat_apply, rk4InputMatLeft_apply, rk4InputMatRight_apply, pow_succ', pow_zero,
    Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

end RK4Matrices
section RK4Accuracy
variable [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.L2Operator
/-- **Fourth-order matrix exponential error bound** for `Dynamics.rk4StateMat`. -/
theorem norm_rk4StateMat_sub_exp_le (h : ℝ) (A : Matrix n n ℝ) :
    ‖rk4StateMat h A - NormedSpace.exp (h • A)‖ ≤
      ((120 : ℝ)⁻¹ * Real.exp (|h| * ‖A‖) * ‖A‖ ^ 5) * |h| ^ 5 := by
  have hps : rk4StateMat h A = ∑ k ∈ Finset.range 5, (k.factorial : ℝ)⁻¹ • (h • A) ^ k := by
    rw [rk4StateMat_def]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero, pow_one, smul_pow, smul_smul]; norm_num [Nat.factorial]; module
  rw [hps, norm_sub_rev]
  have h5 := norm_exp_sub_partialSum_le (h • A) 5
  rw [show ‖h • A‖ = |h| * ‖A‖ from by rw [norm_smul, Real.norm_eq_abs],
    show ((5 : ℕ).factorial : ℝ) = 120 from by norm_num [Nat.factorial], mul_pow] at h5
  simpa [mul_assoc, mul_comm, mul_left_comm] using h5
/-- **Unforced LTI local truncation error** comparing RK4 (`O(|h|^5)`) vs Euler (`O(|h|^2)`). -/
theorem norm_rk4Step_unforced_sub_zoh_le [Fintype m] (h : ℝ) (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (x : EuclideanSpace ℝ n) :
    ‖(EuclideanSpace.equiv n ℝ).symm (rk4Step h A B x 0 0 - zohStateMat A h *ᵥ x)‖ ≤
        ((120 : ℝ)⁻¹ * Real.exp (|h| * ‖A‖) * ‖A‖ ^ 5) * |h| ^ 5 * ‖x‖ ∧
      ‖(EuclideanSpace.equiv n ℝ).symm
          (forwardEulerStep A B h x 0 - zohStateMat A h *ᵥ x)‖ ≤
        (2⁻¹ * Real.exp (|h| * ‖A‖) * ‖A‖ ^ 2) * |h| ^ 2 * ‖x‖ := by
  have hrk : rk4Step h A B x 0 0 - zohStateMat A h *ᵥ x =
      (rk4StateMat h A - NormedSpace.exp (h • A)) *ᵥ x := by
    rw [rk4Step_eq_update, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero,
      Matrix.sub_mulVec, zohStateMat_def]
  have heu : forwardEulerStep A B h x 0 - zohStateMat A h *ᵥ x =
      ((1 + h • A) - NormedSpace.exp (h • A)) *ᵥ x := by
    rw [forwardEulerStep_eq_linear, Matrix.mulVec_zero, add_zero,
      Matrix.sub_mulVec, zohStateMat_def]
  exact ⟨hrk ▸ (Matrix.l2_opNorm_mulVec _ x).trans (mul_le_mul_of_nonneg_right
      (norm_rk4StateMat_sub_exp_le h A) (norm_nonneg x)),
    heu ▸ (Matrix.l2_opNorm_mulVec _ x).trans (mul_le_mul_of_nonneg_right
      (norm_forwardEuler_sub_exp_le h A) (norm_nonneg x))⟩
end RK4Accuracy
section RK4Stacked

/-- Column-sharing shift matrix `E` (`eq:rk4_col_shift_matrix`) mapping `U` to `(u_k; u_{k+1})`. -/
def rk4ColShiftMat (M : ℕ) (m : Type*) [DecidableEq m] :
    Matrix (Fin M × (Fin 2 × m)) (Fin (M + 1) × m) ℝ :=
  Matrix.of fun p q ↦ if q.1 = (if p.2.1 = 0 then p.1.castSucc else p.1.succ) ∧ p.2.2 = q.2
    then 1 else 0
theorem rk4ColShiftMat_def (M : ℕ) (m : Type*) [DecidableEq m] : rk4ColShiftMat M m =
    Matrix.of fun p q ↦ if q.1 = (if p.2.1 = 0 then p.1.castSucc else p.1.succ) ∧ p.2.2 = q.2
      then 1 else 0 := by rfl
@[simp, grind =] lemma rk4ColShiftMat_apply (M : ℕ) (m : Type*) [DecidableEq m]
    (p : Fin M × (Fin 2 × m)) (q : Fin (M + 1) × m) : rk4ColShiftMat M m p q =
      if q.1 = (if p.2.1 = 0 then p.1.castSucc else p.1.succ) ∧ p.2.2 = q.2 then 1 else 0 := by rfl
/-- Block-diagonal overlap of `Dynamics.rk4ColShiftMat` (`eq:rk4_col_shift_matrix`) for `1 ≤ M`. -/
theorem rk4ColShiftMat_blkdiag_blocks [DecidableEq m] {M : ℕ} (hM : 1 ≤ M) :
    (∀ i j : m, rk4ColShiftMat M m (⟨0, hM⟩, (0, i)) (0, j) = if i = j then 1 else 0) ∧
    (∀ k : Fin (M - 1), ∀ i j : m,
      rk4ColShiftMat M m (⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le M 1)⟩, (1, i))
        (⟨k.1 + 1, by omega⟩, j) = (if i = j then 1 else 0) ∧
      rk4ColShiftMat M m (⟨k.1 + 1, by omega⟩, (0, i)) (⟨k.1 + 1, by omega⟩, j) =
        (if i = j then 1 else 0)) ∧
    (∀ i j : m, rk4ColShiftMat M m (⟨M - 1, Nat.sub_lt hM zero_lt_one⟩, (1, i)) (Fin.last M, j) =
      if i = j then 1 else 0) :=
  ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ ⟨by simp, by simp⟩,
    fun _ _ ↦ by simp [Fin.ext_iff, Nat.sub_add_cancel hM]⟩
/-- Stacked RK4 input matrix `G` (`eq:rk4_stacked_explicit`). -/
def rk4InputStackedMat [Fintype m] [DecidableEq m] (M : ℕ) (Bminus Bplus : Matrix n m ℝ) :
    Matrix (Fin (M + 1) × n) (Fin (M + 1) × m) ℝ := Matrix.of fun p q ↦ Fin.cases (fun _ ↦ 0)
  (fun k i ↦ (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ Matrix.of fun i (r : Fin 2 × m) ↦
    if r.1 = 0 then Bminus i r.2 else Bplus i r.2) * rk4ColShiftMat M m) (k, i) q) p.1 p.2
theorem rk4InputStackedMat_def [Fintype m] [DecidableEq m] (M : ℕ) (Bminus Bplus : Matrix n m ℝ) :
    rk4InputStackedMat M Bminus Bplus = Matrix.of fun p q ↦ Fin.cases (fun _ ↦ 0) (fun k i ↦
      (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ Matrix.of fun i (r : Fin 2 × m) ↦
        if r.1 = 0 then Bminus i r.2 else Bplus i r.2) * rk4ColShiftMat M m) (k, i) q) p.1 p.2 := by
  rfl
@[simp, grind =] lemma rk4InputStackedMat_apply [Fintype m] [DecidableEq m] (M : ℕ)
    (Bminus Bplus : Matrix n m ℝ) (p : Fin (M + 1) × n) (q : Fin (M + 1) × m) :
    rk4InputStackedMat M Bminus Bplus p q = Fin.cases (fun _ ↦ 0) (fun k i ↦
      (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ Matrix.of fun i (r : Fin 2 × m) ↦
        if r.1 = 0 then Bminus i r.2 else Bplus i r.2) * rk4ColShiftMat M m) (k, i) q) p.1 p.2 := by
  rfl
private lemma rk4InputStackedMat_mulVec_succ [Fintype m] [DecidableEq m] (M : ℕ)
    (Bminus Bplus : Matrix n m ℝ) (U : Fin (M + 1) × m → ℝ) (k : Fin M) :
    (fun i ↦ (rk4InputStackedMat M Bminus Bplus *ᵥ U) (k.succ, i)) =
      Bminus *ᵥ (fun j ↦ U (k.castSucc, j)) + Bplus *ᵥ (fun j ↦ U (k.succ, j)) := by
  have hE : ∀ r : Fin M, ∀ s : Fin 2, ∀ j : m, (rk4ColShiftMat M m *ᵥ U) (r, (s, j)) =
      if s = 0 then U (r.castSucc, j) else U (r.succ, j) := fun r s j ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    let target : Fin (M + 1) := if s = 0 then r.castSucc else r.succ
    rw [Finset.sum_eq_single target]
    · rw [Finset.sum_eq_single j]
      · by_cases hs : s = 0 <;> simp [target, hs]
      · intro j' _ hj'; simp [target, hj'.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro r' _ hr'
      exact Finset.sum_eq_zero fun j' _ ↦ by simp [show r' ≠ target from hr', target]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  ext i
  have hrow : (rk4InputStackedMat M Bminus Bplus *ᵥ U) (k.succ, i) =
      ((((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ Matrix.of fun i (r : Fin 2 × m) ↦
        if r.1 = 0 then Bminus i r.2 else Bplus i r.2) * rk4ColShiftMat M m) *ᵥ U) (k, i) := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [rk4InputStackedMat_apply]
  rw [hrow, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single k]
  · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, Fintype.sum_prod_type,
      Fin.sum_univ_two, hE]; simp [Matrix.mulVec, dotProduct]
  · intro r _ hr; simp [hr.symm]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
/-- **Stacked RK4 equivalence** (`eq:rk4_stacked_explicit`):
`F X = G U ↔ ∀ k : Fin M, x_{k+1} = A x_k + B⁻ u_k + B⁺ u_{k+1}`. -/
theorem rk4_stacked_eq_iff [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (M : ℕ) (A : Matrix n n ℝ) (Bminus Bplus : Matrix n m ℝ)
    (X : Fin (M + 1) × n → ℝ) (U : Fin (M + 1) × m → ℝ) :
    zohDynamicsMat M A *ᵥ X = rk4InputStackedMat M Bminus Bplus *ᵥ U ↔
      ∀ k : Fin M, (fun i ↦ X (k.succ, i)) = A *ᵥ (fun i ↦ X (k.castSucc, i)) +
        Bminus *ᵥ (fun j ↦ U (k.castSucc, j)) + Bplus *ᵥ (fun j ↦ U (k.succ, j)) := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · have hk : (fun i ↦ (zohDynamicsMat M A *ᵥ X) (k.succ, i)) =
        fun i ↦ (rk4InputStackedMat M Bminus Bplus *ᵥ U) (k.succ, i) :=
      funext fun i ↦ congr_fun h (k.succ, i)
    rw [zohDynamicsMat_mulVec_succ, rk4InputStackedMat_mulVec_succ, sub_eq_iff_eq_add] at hk
    rw [hk, add_comm]; abel
  · ext ⟨r, i⟩; cases r using Fin.cases with
    | zero => rw [zohDynamicsMat_mulVec_zero]; simp [Matrix.mulVec, dotProduct]
    | succ k =>
      have hk := congr_fun (h k) i
      rw [congr_fun (zohDynamicsMat_mulVec_succ A X k) i,
        congr_fun (rk4InputStackedMat_mulVec_succ M Bminus Bplus U k) i]
      simp only [Pi.sub_apply, Pi.add_apply] at hk ⊢; linarith
/-- Trivial nullspace of the RK4 dynamics tail matrix `F_{2:}` (shared with ZOH). -/
theorem rk4_tail_trivial_nullspace [Fintype n] [DecidableEq n] (M : ℕ) (A : Matrix n n ℝ) :
    Function.Injective (zohDynamicsTailMat M A).mulVec ∧
      LinearMap.ker (zohDynamicsTailMat M A).mulVecLin = ⊥ :=
  ⟨zohDynamicsTailMat_mulVec_injective M A, ker_zohDynamicsTailMat_eq_bot M A⟩
/-- **Unique left-inverse IVP solution for RK4**: given `zohInitState X = x₀`, `F X = G U`
holds iff `X_{2:} = F_{2:}^+ (G U - F₁ x₀)`. -/
theorem rk4_ivp_unique_leftInv [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {M : ℕ} (A : Matrix n n ℝ) (Bminus Bplus : Matrix n m ℝ) {x₀ : n → ℝ}
    {X : Fin (M + 1) × n → ℝ} {U : Fin (M + 1) × m → ℝ} (hx₀ : zohInitState X = x₀) :
    zohDynamicsMat M A *ᵥ X = rk4InputStackedMat M Bminus Bplus *ᵥ U ↔
      zohTailState X = (((zohDynamicsTailMat M A)ᵀ * zohDynamicsTailMat M A)⁻¹ *
          (zohDynamicsTailMat M A)ᵀ) *ᵥ
          (rk4InputStackedMat M Bminus Bplus *ᵥ U - zohDynamicsInitMat M A *ᵥ x₀) := by
  let F₁ := zohDynamicsInitMat M A; let F₂ := zohDynamicsTailMat M A
  let L := (F₂ᵀ * F₂)⁻¹ * F₂ᵀ; have hL : L * F₂ = 1 := zohDynamicsTailMat_leftInv_mul M A
  have hsplit : zohDynamicsMat M A *ᵥ X = F₁ *ᵥ x₀ + F₂ *ᵥ zohTailState X := by
    rw [zohDynamicsMat_mulVec_eq_init_add_tail, hx₀]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ht : F₂ *ᵥ zohTailState X = rk4InputStackedMat M Bminus Bplus *ᵥ U - F₁ *ᵥ x₀ := by
      rw [hsplit] at h; exact eq_sub_of_add_eq' h
    calc zohTailState X = (L * F₂) *ᵥ zohTailState X := by rw [hL, Matrix.one_mulVec]
      _ = L *ᵥ (rk4InputStackedMat M Bminus Bplus *ᵥ U - F₁ *ᵥ x₀) := by
        rw [← Matrix.mulVec_mulVec, ht]
  · let Xseq : ℕ → n → ℝ := Nat.rec x₀ fun k xk ↦
      if hk : k < M then A *ᵥ xk + Bminus *ᵥ (fun r ↦ U (⟨k, Nat.lt_succ_of_lt hk⟩, r)) +
        Bplus *ᵥ (fun r ↦ U (⟨k + 1, Nat.succ_lt_succ hk⟩, r)) else xk
    let Xstar : Fin (M + 1) × n → ℝ := fun p ↦ Xseq p.1.1 p.2
    have hXstar_eq : zohDynamicsMat M A *ᵥ Xstar = rk4InputStackedMat M Bminus Bplus *ᵥ U := by
      rw [rk4_stacked_eq_iff]; intro k; ext i; change Xseq (k.1 + 1) i = _
      simp only [Xseq, k.isLt, ↓reduceDIte]; rfl
    have hs : zohDynamicsMat M A *ᵥ Xstar = F₁ *ᵥ x₀ + F₂ *ᵥ zohTailState Xstar := by
      rw [zohDynamicsMat_mulVec_eq_init_add_tail]; rfl
    have hXstar_tail_eq :
        F₂ *ᵥ zohTailState Xstar = rk4InputStackedMat M Bminus Bplus *ᵥ U - F₁ *ᵥ x₀ := by
      rw [hs] at hXstar_eq; exact eq_sub_of_add_eq' hXstar_eq
    have hXstar_tail : zohTailState Xstar =
        L *ᵥ (rk4InputStackedMat M Bminus Bplus *ᵥ U - F₁ *ᵥ x₀) := by
      calc zohTailState Xstar = (L * F₂) *ᵥ zohTailState Xstar := by rw [hL, Matrix.one_mulVec]
        _ = L *ᵥ (rk4InputStackedMat M Bminus Bplus *ᵥ U - F₁ *ᵥ x₀) := by
          rw [← Matrix.mulVec_mulVec, hXstar_tail_eq]
    rw [hsplit, h.trans hXstar_tail.symm, hXstar_tail_eq, add_sub_cancel]

/-- Concrete 3-node RK4 stacked system and `O(|h|^5)` matrix-exp witness (`A = -1, B = 1`). -/
theorem rk4_witness_fin_three :
    let A : Matrix (Fin 1) (Fin 1) ℝ := -(1 : Matrix (Fin 1) (Fin 1) ℝ)
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1; let h : ℝ := 1 / 2
    let Ad := rk4StateMat h A; let Bm := rk4InputMatLeft h A B; let Bp := rk4InputMatRight h A B
    let U : Fin 3 × Fin 1 → ℝ := fun q ↦ if q.1 = 0 then 1 else 0
    let x1 : Fin 1 → ℝ := rk4Step h A B 0 (fun j ↦ U (0, j)) (fun j ↦ U (1, j))
    let x2 : Fin 1 → ℝ := rk4Step h A B x1 (fun j ↦ U (1, j)) (fun j ↦ U (2, j))
    let X : Fin 3 × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 0 else if p.1 = 1 then x1 p.2 else x2 p.2
    open scoped Matrix.Norms.L2Operator in Ad 0 0 = 233 / 384 ∧
      zohDynamicsMat 2 Ad *ᵥ X = rk4InputStackedMat 2 Bm Bp *ᵥ U ∧
      ‖Ad - NormedSpace.exp (h • A)‖ ≤
        ((120 : ℝ)⁻¹ * Real.exp (|h| * ‖A‖) * ‖A‖ ^ 5) * |h| ^ 5 := by
  intro A B h Ad Bm Bp U x1 x2 X
  have hA2 : A ^ 2 = 1 := by ext i j; fin_cases i; fin_cases j; simp [A, sq]
  have hA3 : A ^ 3 = A := by rw [pow_succ, hA2, one_mul]
  have hA4 : A ^ 4 = 1 := by rw [pow_succ, hA3, ← sq, hA2]
  have hAd : Ad 0 0 = 233 / 384 := by
    dsimp only [Ad]; rw [rk4StateMat_def, hA2, hA3, hA4]; simp [h, A]; norm_num
  have hX0 : (fun i ↦ X (0, i)) = 0 := by ext i; rfl
  have hX1 : (fun i ↦ X (1, i)) = x1 := by ext i; rfl
  have hX2 : (fun i ↦ X (2, i)) = x2 := by ext i; rfl
  refine ⟨hAd, ?_, norm_rk4StateMat_sub_exp_le h A⟩
  rw [rk4_stacked_eq_iff]; intro k; fin_cases k
  · change (fun i ↦ X (1, i)) = Ad *ᵥ (fun i ↦ X (0, i)) +
        Bm *ᵥ (fun j ↦ U (0, j)) + Bp *ᵥ (fun j ↦ U (1, j))
    rw [hX1, hX0]; exact rk4Step_eq_update h A B 0 (fun j ↦ U (0, j)) (fun j ↦ U (1, j))
  · change (fun i ↦ X (2, i)) = Ad *ᵥ (fun i ↦ X (1, i)) +
        Bm *ᵥ (fun j ↦ U (1, j)) + Bp *ᵥ (fun j ↦ U (2, j))
    rw [hX2, hX1]; exact rk4Step_eq_update h A B x1 (fun j ↦ U (1, j)) (fun j ↦ U (2, j))

end RK4Stacked
end RK4Section
end Dynamics

/-! ### 2.2.4 Pseudospectral Discretization -/

namespace Lagrange
open _root_.Lagrange

open scoped Matrix

/-- Unconditional invertibility of `D₂` for `2 ≤ N`, injective `τ : Fin N → ℝ`,
`c : Fin (N - 1) → ℝ`. -/
theorem isUnit_collocationDiffMatrix_submatrix {N : ℕ} (hN : 2 ≤ N) {τ : Fin N → ℝ}
    (hτ : Function.Injective τ) {c : Fin (N - 1) → ℝ} (hc : Function.Injective c) :
    IsUnit ((collocationDiffMatrix τ c).submatrix id
      (fun k : Fin (N - 1) ↦ (⟨k.1 + 1, by omega⟩ : Fin N))) := by
  let D2 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
    (collocationDiffMatrix τ c).submatrix id (fun k : Fin (N - 1) ↦ (⟨k.1 + 1, by omega⟩ : Fin N))
  have hinj : Function.Injective D2.mulVec := by
    change Function.Injective D2.mulVecLin
    rw [injective_iff_map_eq_zero' D2.mulVecLin]
    intro v; refine ⟨fun hv ↦ ?_, fun h ↦ by simp [h]⟩
    let p : ℝ[X] := ∑ k : Fin (N - 1),
      Polynomial.C (v k) * Lagrange.basis Finset.univ τ ⟨k.1 + 1, by omega⟩
    have hp_nat : p.natDegree ≤ N - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ by
      have hdeg := Lagrange.degree_basis hτ.injOn (Finset.mem_univ (⟨k.1 + 1, by omega⟩ : Fin N))
      rw [Finset.card_univ, Fintype.card_fin] at hdeg
      exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_le_of_degree_le hdeg.le)
    have hpd_zero : p.derivative = 0 := by
      by_cases hpd : p.derivative = 0
      · exact hpd
      · have hlt := Polynomial.natDegree_derivative_lt fun h0 ↦ hpd
          (Polynomial.derivative_of_natDegree_zero h0)
        refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p.derivative hc (fun j ↦ ?_)
          (by rw [Fintype.card_fin]; omega)
        have hj := congrFun hv j; change (D2 *ᵥ v) j = 0 at hj
        rw [Matrix.mulVec, dotProduct] at hj
        simp_rw [D2, Matrix.submatrix_apply, id_eq, collocationDiffMatrix_apply] at hj
        dsimp only [p]; simp only [map_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_C]; simpa [mul_comm] using hj
    have hp_const : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hpd_zero
    have hp0 : p.eval (τ ⟨0, by omega⟩) = 0 := by
      dsimp only [p]; rw [Polynomial.eval_finsetSum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.eval_basis_of_ne
        (by simp [Fin.ext_iff] : (⟨k.1 + 1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩)
        (Finset.mem_univ _), mul_zero]
    have hp_zero : p = 0 := by
      have hc0 : p.coeff 0 = 0 := by
        rw [← Polynomial.eval_C (a := p.coeff 0) (x := τ ⟨0, by omega⟩), ← hp_const]; exact hp0
      rw [hp_const, hc0, map_zero]
    ext k
    have hpk := congrArg (Polynomial.eval (τ ⟨k.1 + 1, by omega⟩)) hp_zero
    dsimp only [p] at hpk
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, Finset.sum_eq_single k] at hpk
    · rw [Polynomial.eval_mul, Polynomial.eval_C,
        Lagrange.eval_basis_self hτ.injOn (Finset.mem_univ _), mul_one] at hpk; exact hpk
    · intro l _ hlk; rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.eval_basis_of_ne
        (fun heq ↦ hlk (by ext; simpa [Fin.ext_iff] using heq)) (Finset.mem_univ _), mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hpos := (Matrix.PosDef.conjTranspose_mul_self D2 hinj).det_pos
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_mul, Matrix.det_transpose] at hpos
  exact (Matrix.isUnit_iff_isUnit_det D2).mpr (Ne.isUnit fun hd ↦ by simp [hd] at hpos)

end Lagrange

namespace Dynamics
open _root_.Dynamics

section TimeNormalizationAndLagrange

/-- Normalized pseudospectral time `τ(t) = 2 t_f⁻¹ t - 1` mapping `[0, t_f]` to `[-1, 1]`. -/
noncomputable def timeToCheb (tf t : ℝ) : ℝ := 2 * tf⁻¹ * t - 1
theorem timeToCheb_def (tf t : ℝ) : timeToCheb tf t = 2 * tf⁻¹ * t - 1 := by rfl
@[simp, grind =] lemma timeToCheb_apply (tf t : ℝ) : timeToCheb tf t = 2 * tf⁻¹ * t - 1 := by rfl
@[fun_prop] theorem continuous_timeToCheb (tf : ℝ) : Continuous (timeToCheb tf) := by
  change Continuous fun t ↦ 2 * tf⁻¹ * t - 1; fun_prop

/-- Physical time `t(τ) = (t_f / 2) (τ + 1)` inverse to `Dynamics.timeToCheb`. -/
noncomputable def chebToTime (tf τ : ℝ) : ℝ := (tf / 2) * (τ + 1)
theorem chebToTime_def (tf τ : ℝ) : chebToTime tf τ = (tf / 2) * (τ + 1) := by rfl
@[simp, grind =] lemma chebToTime_apply (tf τ : ℝ) : chebToTime tf τ = (tf / 2) * (τ + 1) := by rfl
@[fun_prop] theorem continuous_chebToTime (tf : ℝ) : Continuous (chebToTime tf) := by
  change Continuous fun τ ↦ (tf / 2) * (τ + 1); fun_prop

theorem timeToCheb_chebToTime {tf : ℝ} (htf : tf ≠ 0) (τ : ℝ) :
    timeToCheb tf (chebToTime tf τ) = τ := by
  simp [timeToCheb_apply, chebToTime_apply]; field_simp [htf]; ring
theorem chebToTime_timeToCheb {tf : ℝ} (htf : tf ≠ 0) (t : ℝ) :
    chebToTime tf (timeToCheb tf t) = t := by
  simp [timeToCheb_apply, chebToTime_apply]; field_simp [htf]
/-- Domain equivalence `timeToCheb tf t ∈ [-1, 1] ↔ t ∈ [0, t_f]` for `0 < t_f`. -/
theorem timeToCheb_mem_Icc_iff {tf : ℝ} (htf : 0 < tf) (t : ℝ) :
    timeToCheb tf t ∈ Set.Icc (-1 : ℝ) 1 ↔ t ∈ Set.Icc 0 tf := by
  simp only [Set.mem_Icc, timeToCheb_apply]
  have h1 := inv_pos.mpr htf; have h2 := mul_inv_cancel₀ htf.ne'
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
/-- Domain equivalence `chebToTime tf τ ∈ [0, t_f] ↔ τ ∈ [-1, 1]` for `0 < t_f`. -/
theorem chebToTime_mem_Icc_iff {tf : ℝ} (htf : 0 < tf) (τ : ℝ) :
    chebToTime tf τ ∈ Set.Icc 0 tf ↔ τ ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [← timeToCheb_mem_Icc_iff htf, timeToCheb_chebToTime htf.ne']
/-- Homeomorphism `[0, t_f] ≃ₜ [-1, 1]` for `0 < t_f`. -/
noncomputable def timeIccEquivUnitIcc {tf : ℝ} (htf : 0 < tf) :
    Set.Icc (0 : ℝ) tf ≃ₜ Set.Icc (-1 : ℝ) 1 where
  toFun t := ⟨timeToCheb tf t.1, (timeToCheb_mem_Icc_iff htf t.1).mpr t.2⟩
  invFun τ := ⟨chebToTime tf τ.1, (chebToTime_mem_Icc_iff htf τ.1).mpr τ.2⟩
  left_inv t := Subtype.ext (chebToTime_timeToCheb htf.ne' t.1)
  right_inv τ := Subtype.ext (timeToCheb_chebToTime htf.ne' τ.1)
  continuous_toFun := ((continuous_timeToCheb tf).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_chebToTime tf).comp continuous_subtype_val).subtype_mk _
@[simp] lemma timeIccEquivUnitIcc_apply {tf : ℝ} (htf : 0 < tf) (t : Set.Icc (0 : ℝ) tf) :
    (timeIccEquivUnitIcc htf t).1 = timeToCheb tf t.1 := by rfl
@[simp] lemma timeIccEquivUnitIcc_symm_apply {tf : ℝ} (htf : 0 < tf)
    (τ : Set.Icc (-1 : ℝ) 1) : ((timeIccEquivUnitIcc htf).symm τ).1 = chebToTime tf τ.1 := by rfl
/-- Derivative `d/dt τ(t) = 2 t_f⁻¹`. -/
theorem hasDerivAt_timeToCheb (tf t : ℝ) : HasDerivAt (timeToCheb tf) (2 * tf⁻¹) t := by
  rw [show timeToCheb tf = fun s ↦ 2 * tf⁻¹ * s - 1 from rfl]
  simpa using ((hasDerivAt_id t).const_mul (2 * tf⁻¹)).sub_const (1 : ℝ)
/-- Global Lagrange polynomial state approximation `eq:pseudo_state`. -/
noncomputable def pseudoState {N : ℕ} {n : Type*} (tf : ℝ) (τ : Fin N → ℝ)
    (X : Fin N → n → ℝ) (t : ℝ) : n → ℝ :=
  ∑ k : Fin N, (Lagrange.basis Finset.univ τ k).eval (timeToCheb tf t) • X k
theorem pseudoState_def {N : ℕ} {n : Type*} (tf : ℝ) (τ : Fin N → ℝ) (X : Fin N → n → ℝ) :
    pseudoState tf τ X = fun t ↦
      ∑ k : Fin N, (Lagrange.basis Finset.univ τ k).eval (timeToCheb tf t) • X k := by rfl
@[simp, grind =] lemma pseudoState_apply {N : ℕ} {n : Type*} (tf : ℝ) (τ : Fin N → ℝ)
    (X : Fin N → n → ℝ) (t : ℝ) : pseudoState tf τ X t =
      ∑ k : Fin N, (Lagrange.basis Finset.univ τ k).eval (timeToCheb tf t) • X k := by rfl
/-- Isolation property at grid nodes: for `t_f ≠ 0` and injective `τ`, `x(t_j) = x_j`. -/
theorem pseudoState_node {N : ℕ} {n : Type*} {tf : ℝ} (htf : tf ≠ 0) {τ : Fin N → ℝ}
    (hτ : Function.Injective τ) (X : Fin N → n → ℝ) (j : Fin N) :
    pseudoState tf τ X (chebToTime tf (τ j)) = X j := by
  rw [pseudoState_apply, timeToCheb_chebToTime htf, Finset.sum_eq_single j]
  · rw [Lagrange.eval_basis_self hτ.injOn (Finset.mem_univ j), one_smul]
  · intro k _ hkj; rw [Lagrange.eval_basis_of_ne hkj (Finset.mem_univ j), zero_smul]
  · intro hm; exact (hm (Finset.mem_univ j)).elim
/-- Continuity of `Dynamics.pseudoState tf τ X` on `ℝ`. -/
theorem continuous_pseudoState {N : ℕ} {n : Type*} (tf : ℝ) (τ : Fin N → ℝ)
    (X : Fin N → n → ℝ) : Continuous (pseudoState tf τ X) := by
  refine continuous_pi fun i ↦ ?_
  simp only [pseudoState_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
/-- Exact time derivative of `Dynamics.pseudoState` (`eq:collocation_condition` LHS). -/
theorem hasDerivAt_pseudoState {N : ℕ} {n : Type*} (tf : ℝ) (τ : Fin N → ℝ)
    (X : Fin N → n → ℝ) (t : ℝ) : HasDerivAt (pseudoState tf τ X) (fun i ↦ 2 * tf⁻¹ *
      ∑ k : Fin N, X k i * (Lagrange.basis Finset.univ τ k).derivative.eval (timeToCheb tf t))
      t := by
  rw [hasDerivAt_pi]; intro i
  have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦
    (((Lagrange.basis Finset.univ τ k).hasDerivAt (timeToCheb tf t)).comp t
      (hasDerivAt_timeToCheb tf t)).mul_const (X k i)
  have hfn : (fun s ↦ ∑ k : Fin N, ((fun x ↦
      (Lagrange.basis Finset.univ τ k).eval x) ∘ timeToCheb tf) s * X k i) =
      fun s ↦ pseudoState tf τ X s i := by ext s; simp [pseudoState_apply]
  rw [hfn] at hsum
  exact hsum.congr_deriv (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring)
/-- **Stone–Weierstrass uniform approximation via CGL Lagrange interpolants** on `[0, t_f]`. -/
theorem pseudoState_uniform_approx_of_continuousOn {n : Type*} [Fintype n] {tf : ℝ}
    (htf : 0 < tf) {x : ℝ → n → ℝ} (hx : ContinuousOn x (Set.Icc 0 tf)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : 2 ≤ N) (X : Fin N → n → ℝ),
      ∀ t ∈ Set.Icc 0 tf, ‖pseudoState tf (Polynomial.Chebyshev.cglNode N) X t - x t‖ < ε := by
  classical
  have hex : ∀ i : n, ∃ p : ℝ[X], ∀ t ∈ Set.Icc 0 tf, |p.eval t - x t i| < ε := fun i ↦
    exists_polynomial_near_of_continuousOn 0 tf (fun t ↦ x t i) ((continuousOn_pi.mp hx) i) ε hε
  choose p hp using hex
  let M : ℕ := Finset.univ.sup fun i : n ↦ (p i).natDegree
  let N : ℕ := max 2 (M + 1); have hN2 : 2 ≤ N := le_max_left 2 (M + 1)
  let τ := Polynomial.Chebyshev.cglNode N
  have hτ : Function.Injective τ := Polynomial.Chebyshev.injective_cglNode hN2
  let X : Fin N → n → ℝ := fun k i ↦ (p i).eval (chebToTime tf (τ k))
  refine ⟨N, hN2, X, fun t ht ↦ (pi_norm_lt_iff hε).mpr fun i ↦ ?_⟩
  let q : ℝ[X] := (p i).comp (Polynomial.C (tf / 2) * (Polynomial.X + 1))
  have hq_deg : q.degree < (Finset.univ : Finset (Fin N)).card := by
    have hd : (Polynomial.C (tf / 2) * (Polynomial.X + 1)).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp)))
    have hnd : q.natDegree ≤ (p i).natDegree :=
      Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hd).trans (by simp))
    have hlt : q.natDegree < N :=
      (hnd.trans (Finset.le_sup (f := fun j : n ↦ (p j).natDegree) (Finset.mem_univ i))).trans_lt
        ((Nat.lt_succ_self M).trans_le (le_max_right 2 (M + 1)))
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by simpa using WithBot.coe_lt_coe.mpr hlt)
  have hinterp := congrArg (Polynomial.eval (timeToCheb tf t))
    (Lagrange.eq_interpolate hτ.injOn hq_deg)
  have hq_eval : q.eval (timeToCheb tf t) = (p i).eval t := by
    simp only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact congrArg (p i).eval (chebToTime_timeToCheb htf.ne' t)
  have hps_eval : pseudoState tf τ X t i = (p i).eval t := by
    rw [← hq_eval, hinterp]
    simp only [pseudoState_apply, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      X, q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm, chebToTime_def]
  dsimp only [τ] at hps_eval; simp only [Pi.sub_apply, hps_eval, Real.norm_eq_abs]; exact hp i t ht

end TimeNormalizationAndLagrange

section GlobalCollocationAndCGL
/-- Collocation index-selection matrix `E_{sel} ∈ ℝ^{M × N}`. -/
def selMat {M N : ℕ} (sel : Fin M → Fin N) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun j i ↦ if i = sel j then 1 else 0
theorem selMat_def {M N : ℕ} (sel : Fin M → Fin N) :
    selMat sel = Matrix.of fun j i ↦ if i = sel j then 1 else 0 := by rfl
@[simp, grind =] lemma selMat_apply {M N : ℕ} (sel : Fin M → Fin N) (j : Fin M) (i : Fin N) :
    selMat sel j i = if i = sel j then 1 else 0 := by rfl
@[simp] lemma selMat_id (N : ℕ) : selMat (id : Fin N → Fin N) = 1 := by
  ext j i; simp [Matrix.one_apply, eq_comm]
/-- Global pseudospectral dynamics matrix `F = (2 t_f⁻¹ D) ⊗ I_n - selMat(sel) ⊗ Ã`. -/
noncomputable def pseudoDynamicsMat {M N : ℕ} {n : Type*} [DecidableEq n] (tf : ℝ)
    (D : Matrix (Fin M) (Fin N) ℝ) (sel : Fin M → Fin N) (A : Matrix n n ℝ) :
    Matrix (Fin M × n) (Fin N × n) ℝ :=
  ((2 * tf⁻¹) • D) ⊗ₖ (1 : Matrix n n ℝ) - selMat sel ⊗ₖ A
theorem pseudoDynamicsMat_def {M N : ℕ} {n : Type*} [DecidableEq n] (tf : ℝ)
    (D : Matrix (Fin M) (Fin N) ℝ) (sel : Fin M → Fin N) (A : Matrix n n ℝ) :
    pseudoDynamicsMat tf D sel A = ((2 * tf⁻¹) • D) ⊗ₖ (1 : Matrix n n ℝ) - selMat sel ⊗ₖ A := by
  rfl
@[simp, grind =] lemma pseudoDynamicsMat_apply {M N : ℕ} {n : Type*} [DecidableEq n] (tf : ℝ)
    (D : Matrix (Fin M) (Fin N) ℝ) (sel : Fin M → Fin N) (A : Matrix n n ℝ)
    (p : Fin M × n) (q : Fin N × n) : pseudoDynamicsMat tf D sel A p q =
      (2 * tf⁻¹ * D p.1 q.1) * (if p.2 = q.2 then 1 else 0) - selMat sel p.1 q.1 * A p.2 q.2 := by
  simp [pseudoDynamicsMat, Matrix.one_apply]
/-- Full collocation specialization (`M = N, sel = id`): `(2 t_f⁻¹ D) ⊗ I_n - I_N ⊗ Ã`. -/
theorem pseudoDynamicsMat_id {N : ℕ} {n : Type*} [DecidableEq n] (tf : ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (A : Matrix n n ℝ) :
    pseudoDynamicsMat tf D id A =
      ((2 * tf⁻¹) • D) ⊗ₖ (1 : Matrix n n ℝ) - (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A := by
  rw [pseudoDynamicsMat_def, selMat_id]
/-- Global pseudospectral input matrix `G = I_M ⊗ B̃` (`eq:global_pseudo_FG`). -/
def pseudoInputStackedMat (M : ℕ) {n m : Type*} (B : Matrix n m ℝ) :
    Matrix (Fin M × n) (Fin M × m) ℝ := (1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ B
theorem pseudoInputStackedMat_def (M : ℕ) {n m : Type*} (B : Matrix n m ℝ) :
    pseudoInputStackedMat M B = (1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ B := by rfl
@[simp, grind =] lemma pseudoInputStackedMat_apply (M : ℕ) {n m : Type*} (B : Matrix n m ℝ)
    (p : Fin M × n) (q : Fin M × m) :
    pseudoInputStackedMat M B p q = (if p.1 = q.1 then 1 else 0) * B p.2 q.2 := by
  simp [pseudoInputStackedMat, Matrix.one_apply]
/-- **Equivalence between collocation conditions `eq:collocation_condition` and stacked system
`eq:pseudo_stacked_explicit` / `eq:global_pseudo_FG`**. -/
theorem collocation_iff_pseudo_stacked {M N : ℕ} {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {tf : ℝ} (htf : tf ≠ 0) {τ : Fin N → ℝ} (hτ : Function.Injective τ)
    (sel : Fin M → Fin N) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X : Fin N → n → ℝ) (U : Fin M → m → ℝ) :
    let c : Fin M → ℝ := fun j ↦ τ (sel j); let D := Lagrange.collocationDiffMatrix τ c
    pseudoDynamicsMat tf D sel A *ᵥ (fun q : Fin N × n ↦ X q.1 q.2) =
        pseudoInputStackedMat M B *ᵥ (fun q : Fin M × m ↦ U q.1 q.2) ↔
      ∀ j : Fin M, HasDerivAt (pseudoState tf τ X)
        (A *ᵥ pseudoState tf τ X (chebToTime tf (c j)) + B *ᵥ U j) (chebToTime tf (c j)) := by
  intro c D
  have hrow_lhs : ∀ j : Fin M, ∀ i : n,
      (pseudoDynamicsMat tf D sel A *ᵥ (fun q ↦ X q.1 q.2)) (j, i) =
        2 * tf⁻¹ * ∑ k : Fin N, X k i * (Lagrange.basis Finset.univ τ k).derivative.eval (c j) -
          (A *ᵥ X (sel j)) i := fun j i ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [pseudoDynamicsMat_apply, sub_mul, Finset.sum_sub_distrib]; congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · dsimp only [D]; simp [Lagrange.collocationDiffMatrix_apply, mul_comm, mul_assoc,
          mul_left_comm]
      · intro i' _ hi'; simp [hi'.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single (sel j)]
      · simp [selMat_apply, Matrix.mulVec, dotProduct]
      · intro k _ hk; exact Finset.sum_eq_zero fun i' _ ↦ by simp [selMat_apply, hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hrow_rhs : ∀ j : Fin M, ∀ i : n,
      (pseudoInputStackedMat M B *ᵥ (fun q ↦ U q.1 q.2)) (j, i) = (B *ᵥ U j) i := fun j i ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp [Matrix.mulVec, dotProduct]
    · intro j' _ hj'; simp [hj'.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have hderiv := hasDerivAt_pseudoState tf τ X (chebToTime tf (c j))
    dsimp only [c] at hderiv ⊢; rw [timeToCheb_chebToTime htf] at hderiv
    rw [pseudoState_node htf hτ X (sel j)]; refine hderiv.congr_deriv (funext fun i ↦ ?_)
    have hji := congr_fun h (j, i); rw [hrow_lhs, hrow_rhs, sub_eq_iff_eq_add] at hji
    dsimp only [c] at hji; rw [add_comm] at hji; exact hji
  · ext ⟨j, i⟩; rw [hrow_lhs, hrow_rhs, sub_eq_iff_eq_add]
    have hderiv := (h j).unique (hasDerivAt_pseudoState tf τ X (chebToTime tf (c j)))
    dsimp only [c] at hderiv ⊢
    rw [pseudoState_node htf hτ X (sel j), timeToCheb_chebToTime htf] at hderiv
    rw [add_comm]; exact (congr_fun hderiv i).symm
/-- Exact polynomial collocation derivative reproduction via `Lagrange.collocationDiffMatrix`. -/
theorem pseudoState_deriv_eq_collocationDiffMatrix {M N : ℕ} {tf : ℝ} {τ : Fin N → ℝ}
    (hτ : Function.Injective τ) (c : Fin M → ℝ) {p : ℝ[X]} (hp : p.degree < N) :
    ((2 * tf⁻¹) • Lagrange.collocationDiffMatrix τ c) *ᵥ (fun k ↦ p.eval (τ k)) =
      fun j ↦ 2 * tf⁻¹ * p.derivative.eval (c j) := by
  rw [Matrix.smul_mulVec, Lagrange.collocationDiffMatrix_mulVec_eval_poly hτ c hp]; rfl
/-- CGL temporal grid `eq:cheb_temporal_grid` and repaired root polynomial characterization
`(1 - τ^2) T'_{N-1}(τ) = 0`. -/
theorem cgl_grid_and_root_characterization {N : ℕ} (hN : 2 ≤ N) :
    (∀ k : Fin N, Polynomial.Chebyshev.cglNode N k =
      -Real.cos ((((k.1 + 1 : ℕ) : ℝ) - 1) / ((N : ℝ) - 1) * Real.pi)) ∧
    (∀ τ : ℝ, ((1 - Polynomial.X ^ 2) * (Polynomial.Chebyshev.T ℝ (N - 1)).derivative).IsRoot τ ↔
      ∃ k : Fin N, Polynomial.Chebyshev.cglNode N k = τ) := by
  refine ⟨fun k ↦ ?_, fun τ ↦ Polynomial.Chebyshev.isRoot_one_sub_X_sq_mul_derivative_T_iff hN τ⟩
  rw [Polynomial.Chebyshev.cglNode_of_two_le hN]; push_cast; simp
end GlobalCollocationAndCGL
section LGRIntegralForm
private lemma split_collocation_mulVec {N M : ℕ} (hN : 2 ≤ N) {n : Type*} [Fintype n]
    (F : Matrix (Fin M × n) (Fin N × n) ℝ) (X : Fin N × n → ℝ) :
    F *ᵥ X = (Matrix.of fun p j ↦ F p (⟨0, by omega⟩, j)) *ᵥ (fun i ↦ X (⟨0, by omega⟩, i)) +
      (Matrix.of fun p (q : Fin (N - 1) × n) ↦ F p (⟨q.1.1 + 1, by omega⟩, q.2)) *ᵥ
        (fun q : Fin (N - 1) × n ↦ X (⟨q.1.1 + 1, by omega⟩, q.2)) := by
  ext ⟨r, i⟩; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hsplitN : ∀ g : Fin N → ℝ, ∑ k : Fin N, g k =
      g ⟨0, by omega⟩ + ∑ k : Fin (N - 1), g ⟨k.1 + 1, by omega⟩ := fun g ↦ by
    let e : Fin ((N - 1) + 1) ≃ Fin N := finCongr (by omega)
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]; rfl
  rw [hsplitN]; congr 1
/-- Elimination identity `D₂⁻¹ d₀ = -1` on the `N`-point LGR grid `Quadrature.lgrNode N`. -/
theorem lgr_col_zero_elim {N : ℕ} (hN : 2 ≤ N) :
    let τ := Quadrature.lgrNode N; let c : Fin (N - 1) → ℝ := fun j ↦ τ ⟨j.1 + 1, by omega⟩
    let D2 := (Lagrange.collocationDiffMatrix τ c).submatrix id
      (fun k : Fin (N - 1) ↦ (⟨k.1 + 1, by omega⟩ : Fin N))
    IsUnit D2 ∧
      D2⁻¹ *ᵥ (fun j ↦ Lagrange.collocationDiffMatrix τ c j ⟨0, by omega⟩) = fun _ ↦ -1 := by
  intro τ c D2
  have hτ := Quadrature.injective_lgrNode N
  have hc : Function.Injective c := fun i j hij ↦ by
    have := hτ hij; ext; simpa [Fin.ext_iff] using this
  have hunit := Lagrange.isUnit_collocationDiffMatrix_submatrix hN hτ hc
  exact ⟨hunit, Lagrange.submatrix_inv_mulVec_col_zero_eq_neg_one hN hτ c hunit⟩
/-- **General-`Ã` collocation IVP formula**: whenever `F₂` is invertible (`IsUnit F2`),
`F X = G U` holds iff `X_{2:} = -F₂⁻¹ F₁ x₁ + F₂⁻¹ G U`. -/
theorem pseudo_ivp_general_A {N : ℕ} (hN : 2 ≤ N) {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (F : Matrix (Fin (N - 1) × n) (Fin N × n) ℝ)
    (G : Matrix (Fin (N - 1) × n) (Fin (N - 1) × m) ℝ)
    (X : Fin N × n → ℝ) (U : Fin (N - 1) × m → ℝ)
    (hUnit : IsUnit (Matrix.of fun p (q : Fin (N - 1) × n) ↦ F p (⟨q.1.1 + 1, by omega⟩, q.2))) :
    let F1 : Matrix (Fin (N - 1) × n) n ℝ := Matrix.of fun p j ↦ F p (⟨0, by omega⟩, j)
    let F2 : Matrix (Fin (N - 1) × n) (Fin (N - 1) × n) ℝ :=
      Matrix.of fun p q ↦ F p (⟨q.1.1 + 1, by omega⟩, q.2)
    let x1 : n → ℝ := fun i ↦ X (⟨0, by omega⟩, i)
    let Xtail : Fin (N - 1) × n → ℝ := fun q ↦ X (⟨q.1.1 + 1, by omega⟩, q.2)
    F *ᵥ X = G *ᵥ U ↔ Xtail = -(F2⁻¹ *ᵥ (F1 *ᵥ x1)) + F2⁻¹ *ᵥ (G *ᵥ U) := by
  intro F1 F2 x1 Xtail
  have hsplit : F *ᵥ X = F1 *ᵥ x1 + F2 *ᵥ Xtail := split_collocation_mulVec hN F X
  have hdet := (Matrix.isUnit_iff_isUnit_det F2).mp hUnit
  have hL : F2⁻¹ * F2 = 1 := Matrix.nonsing_inv_mul F2 hdet
  have hR : F2 * F2⁻¹ = 1 := Matrix.mul_nonsing_inv F2 hdet
  constructor <;> intro h
  · have ht : F2 *ᵥ Xtail = G *ᵥ U - F1 *ᵥ x1 := by rw [hsplit] at h; exact eq_sub_of_add_eq' h
    calc Xtail = (F2⁻¹ * F2) *ᵥ Xtail := by rw [hL, Matrix.one_mulVec]
      _ = -(F2⁻¹ *ᵥ (F1 *ᵥ x1)) + F2⁻¹ *ᵥ (G *ᵥ U) := by
        rw [← Matrix.mulVec_mulVec, ht, Matrix.mulVec_sub]; abel
  · have h1 : F2 *ᵥ (F2⁻¹ *ᵥ (F1 *ᵥ x1)) = F1 *ᵥ x1 := by
      rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
    have h2 : F2 *ᵥ (F2⁻¹ *ᵥ (G *ᵥ U)) = G *ᵥ U := by
      rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
    rw [hsplit, h, Matrix.mulVec_add, Matrix.mulVec_neg, h1, h2]; abel

/-- **Repaired LGR integral form for `Ã = 0`** (`eq:lgr_integral_form`). -/
theorem lgr_integral_form_zero_A {N : ℕ} (hN : 2 ≤ N) {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {tf : ℝ} (htf : tf ≠ 0) (G : Matrix (Fin (N - 1) × n) (Fin (N - 1) × m) ℝ)
    (X : Fin N × n → ℝ) (U : Fin (N - 1) × m → ℝ) :
    let τ := Quadrature.lgrNode N; let c : Fin (N - 1) → ℝ := fun j ↦ τ ⟨j.1 + 1, by omega⟩
    let F : Matrix (Fin (N - 1) × n) (Fin N × n) ℝ :=
      ((2 * tf⁻¹) • Lagrange.collocationDiffMatrix τ c) ⊗ₖ (1 : Matrix n n ℝ)
    let F1 : Matrix (Fin (N - 1) × n) n ℝ := Matrix.of fun p j ↦ F p (⟨0, by omega⟩, j)
    let F2 : Matrix (Fin (N - 1) × n) (Fin (N - 1) × n) ℝ :=
      Matrix.of fun p q ↦ F p (⟨q.1.1 + 1, by omega⟩, q.2)
    let onesKronI : Matrix (Fin (N - 1) × n) n ℝ :=
      (Matrix.replicateCol Unit (1 : Fin (N - 1) → ℝ) ⊗ₖ (1 : Matrix n n ℝ)).submatrix
        id (fun j : n ↦ ((), j))
    let x1 : n → ℝ := fun i ↦ X (⟨0, by omega⟩, i)
    let Xtail : Fin (N - 1) × n → ℝ := fun q ↦ X (⟨q.1.1 + 1, by omega⟩, q.2)
    IsUnit F2 ∧ F2⁻¹ * F1 = -onesKronI ∧
      (F *ᵥ X = G *ᵥ U ↔ Xtail = onesKronI *ᵥ x1 + F2⁻¹ *ᵥ (G *ᵥ U)) := by
  intro τ c F F1 F2 onesKronI x1 Xtail
  obtain ⟨hD2_unit, hD2_elim⟩ := lgr_col_zero_elim hN
  let D := Lagrange.collocationDiffMatrix τ c
  let D2 := D.submatrix id (fun k : Fin (N - 1) ↦ (⟨k.1 + 1, by omega⟩ : Fin N))
  have hF2_eq : F2 = ((2 * tf⁻¹) • D2) ⊗ₖ (1 : Matrix n n ℝ) := by
    ext ⟨r, i⟩ ⟨k, j⟩; simp [F2, F, D2, D, Matrix.one_apply]
  let invF2 : Matrix (Fin (N - 1) × n) (Fin (N - 1) × n) ℝ :=
    ((2⁻¹ * tf) • D2⁻¹) ⊗ₖ (1 : Matrix n n ℝ)
  have hinv_left : invF2 * F2 = 1 := by
    rw [hF2_eq, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.nonsing_inv_mul D2 ((Matrix.isUnit_iff_isUnit_det D2).mp hD2_unit),
      show 2⁻¹ * tf * (2 * tf⁻¹) = 1 by field_simp [htf], one_smul, Matrix.one_kronecker_one]
  have hF2_unit : IsUnit F2 :=
    (Matrix.isUnit_iff_isUnit_det F2).mpr (Ne.isUnit (Matrix.det_ne_zero_of_left_inverse hinv_left))
  let d0_col : Matrix (Fin (N - 1)) Unit ℝ := Matrix.replicateCol Unit fun j ↦ D j ⟨0, by omega⟩
  let F1_unit : Matrix (Fin (N - 1) × n) (Unit × n) ℝ :=
    ((2 * tf⁻¹) • d0_col) ⊗ₖ (1 : Matrix n n ℝ)
  have hF1_eq : F1 = F1_unit.submatrix id (fun j : n ↦ ((), j)) := by
    ext ⟨r, i⟩ j; simp [F1, F1_unit, F, d0_col, D, Matrix.one_apply]
  have hF2_inv_F1 : F2⁻¹ * F1 = -onesKronI := by
    rw [Matrix.inv_eq_left_inv hinv_left, hF1_eq]
    have hkr : invF2 * F1_unit =
        (-(Matrix.replicateCol Unit (1 : Fin (N - 1) → ℝ))) ⊗ₖ (1 : Matrix n n ℝ) := by
      dsimp only [invF2, F1_unit]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show 2⁻¹ * tf * (2 * tf⁻¹) = 1 by field_simp [htf], one_smul]
      congr 1; ext r _; simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.replicateCol_apply,
        Pi.one_apply, d0_col]; exact congr_fun hD2_elim r
    ext ⟨r, i⟩ j
    have hij := congr_fun₂ hkr (r, i) ((), j)
    simpa [Matrix.mul_apply, onesKronI, Matrix.submatrix_apply] using hij
  have hgen := pseudo_ivp_general_A hN F G X U hF2_unit; dsimp only at hgen
  refine ⟨hF2_unit, hF2_inv_F1, hgen.trans ?_⟩
  have hneg : -(F2⁻¹ *ᵥ (F1 *ᵥ x1)) = onesKronI *ᵥ x1 := by
    rw [Matrix.mulVec_mulVec, hF2_inv_F1, Matrix.neg_mulVec, neg_neg]
  change Xtail = -(F2⁻¹ *ᵥ (F1 *ᵥ x1)) + F2⁻¹ *ᵥ (G *ᵥ U) ↔
    Xtail = onesKronI *ᵥ x1 + F2⁻¹ *ᵥ (G *ᵥ U)
  rw [hneg]
/-- Concrete 2-node LGR witness (`Quadrature.lgrNode 2 = ![-1, 1 / 3]`): `F₂⁻¹ F₁ = -1` when
`Ã = 0`, whereas `F₂⁻¹ F₁ = 3` when `Ã = 1, t_f = 2`. -/
theorem lgr_two_integral_form_witness :
    let τ := Quadrature.lgrNode 2; let c : Fin 1 → ℝ := fun _ ↦ τ 1
    let D := Lagrange.collocationDiffMatrix τ c
    let F2_A0 : Matrix (Fin 1) (Fin 1) ℝ := D.submatrix id (fun _ : Fin 1 ↦ (1 : Fin 2))
    let F1_A0 : Matrix (Fin 1) (Fin 1) ℝ := D.submatrix id (fun _ : Fin 1 ↦ (0 : Fin 2))
    let F_A1 := pseudoDynamicsMat (tf := 2) D (fun _ ↦ 1) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let F2_A1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun p q ↦ F_A1 p (1, q.2)
    let F1_A1 : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ := Matrix.of fun p j ↦ F_A1 p (0, j)
    (F2_A0⁻¹ * F1_A0 = -1) ∧ (F2_A1⁻¹ * F1_A1) (0, 0) 0 = 3 := by
  intro τ c D F2_A0 F1_A0 F_A1 F2_A1 F1_A1
  have hτ0 : τ 0 = -1 := Quadrature.lgrNode_two.1
  have hτ1 : τ 1 = 1 / 3 := Quadrature.lgrNode_two.2
  have hd0 : D 0 0 = -3 / 4 := by
    have her : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    simp only [D, Lagrange.collocationDiffMatrix_apply, Lagrange.basis, her, Finset.prod_singleton,
      Lagrange.basisDivisor, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_C,
      c, hτ0, hτ1]; norm_num
  have hd1 : D 0 1 = 3 / 4 := by
    have her : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    simp only [D, Lagrange.collocationDiffMatrix_apply, Lagrange.basis, her, Finset.prod_singleton,
      Lagrange.basisDivisor, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_C,
      c, hτ0, hτ1]; norm_num
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j
    have h2 : F2_A0 = Matrix.of fun _ _ : Fin 1 ↦ (3 / 4 : ℝ) := by
      ext a b; fin_cases a; fin_cases b; exact hd1
    have h1 : F1_A0 = Matrix.of fun _ _ : Fin 1 ↦ (-3 / 4 : ℝ) := by
      ext a b; fin_cases a; fin_cases b; exact hd0
    rw [Matrix.inv_eq_left_inv (B := Matrix.of fun _ _ : Fin 1 ↦ (4 / 3 : ℝ)) (by
      ext a b; fin_cases a; fin_cases b; rw [h2]; simp [Matrix.mul_apply]), h1]
    simp [Matrix.mul_apply]
  · have h2 : F2_A1 = Matrix.of fun _ _ : Fin 1 × Fin 1 ↦ (-1 / 4 : ℝ) := by
      ext ⟨a, b⟩ ⟨d, e⟩; fin_cases a; fin_cases b; fin_cases d; fin_cases e
      simp [F2_A1, F_A1, pseudoDynamicsMat_apply, hd1]; norm_num
    have h1 : F1_A1 = Matrix.of fun (_ : Fin 1 × Fin 1) (_ : Fin 1) ↦ (-3 / 4 : ℝ) := by
      ext ⟨a, b⟩ e; fin_cases a; fin_cases b; fin_cases e
      simp [F1_A1, F_A1, pseudoDynamicsMat_apply, hd0]
    rw [Matrix.inv_eq_left_inv (B := Matrix.of fun _ _ : Fin 1 × Fin 1 ↦ (-4 : ℝ)) (by
      ext ⟨a, b⟩ ⟨d, e⟩; fin_cases a; fin_cases b; fin_cases d; fin_cases e
      rw [h2]; simp [Matrix.mul_apply]; norm_num), h1]; simp [Matrix.mul_apply]; norm_num
end LGRIntegralForm

section AdaptiveCollocation

/-- Global state node index of local node `k` on segment `ℓ` (`eq:local_pseudo_F`). -/
def segNodeToGlobal {S : ℕ} (N : Fin S → ℕ) (ℓ : Fin S) (k : ℕ) : ℕ :=
  (∑ j ∈ Finset.univ.filter (· < ℓ), (N j - 1)) + k
theorem segNodeToGlobal_def {S : ℕ} (N : Fin S → ℕ) (ℓ : Fin S) (k : ℕ) :
    segNodeToGlobal N ℓ k = (∑ j ∈ Finset.univ.filter (· < ℓ), (N j - 1)) + k := by rfl
@[simp, grind =] lemma segNodeToGlobal_apply {S : ℕ} (N : Fin S → ℕ) (ℓ : Fin S) (k : ℕ) :
    segNodeToGlobal N ℓ k = (∑ j ∈ Finset.univ.filter (· < ℓ), (N j - 1)) + k := by rfl
lemma segNodeToGlobal_lt {S : ℕ} {N : Fin S → ℕ} (ℓ : Fin S) (k : Fin (N ℓ)) :
    segNodeToGlobal N ℓ k.1 < 1 + ∑ j : Fin S, (N j - 1) := by
  have hsum : (∑ j ∈ Finset.univ.filter (· < ℓ), (N j - 1)) + (N ℓ - 1) ≤
      ∑ j : Fin S, (N j - 1) := calc
    (∑ j ∈ Finset.univ.filter (· < ℓ), (N j - 1)) + (N ℓ - 1)
        = ∑ j ∈ insert ℓ (Finset.univ.filter (· < ℓ)), (N j - 1) := by
          rw [Finset.sum_insert (by simp), add_comm]
    _ ≤ ∑ j : Fin S, (N j - 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hk : k.1 ≤ N ℓ - 1 := Nat.le_pred_of_lt k.isLt; rw [segNodeToGlobal_apply]; omega
/-- Interface continuity equation: final node of `ℓ` matches initial node of `ℓ + 1`. -/
theorem segNodeToGlobal_interface {S : ℕ} {N : Fin S → ℕ} {ℓ : ℕ} (hℓ : ℓ + 1 < S) :
    segNodeToGlobal N ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩ (N ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩ - 1) =
      segNodeToGlobal N ⟨ℓ + 1, hℓ⟩ 0 := by
  let l0 : Fin S := ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩; let l1 : Fin S := ⟨ℓ + 1, hℓ⟩
  have hfilt : Finset.univ.filter (· < l1) = insert l0 (Finset.univ.filter (· < l0)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      l0, l1, Fin.ext_iff]; omega
  rw [segNodeToGlobal_apply, segNodeToGlobal_apply, hfilt, Finset.sum_insert (by simp),
    add_zero, add_comm]
/-- Rectangular block-diagonal matrix over a finite index type `α` (`eq:local_pseudo_G`). -/
def rectBlockDiag {α : Type*} [DecidableEq α] {r c : α → Type*}
    (M : ∀ a, Matrix (r a) (c a) ℝ) : Matrix (Σ a, r a) (Σ a, c a) ℝ :=
  Matrix.of fun ⟨a₁, i⟩ ⟨a₂, j⟩ ↦ if h : a₁ = a₂ then M a₁ i (h ▸ j) else 0
theorem rectBlockDiag_def {α : Type*} [DecidableEq α] {r c : α → Type*}
    (M : ∀ a, Matrix (r a) (c a) ℝ) : rectBlockDiag M = Matrix.of fun ⟨a₁, i⟩ ⟨a₂, j⟩ ↦
      if h : a₁ = a₂ then M a₁ i (h ▸ j) else 0 := by rfl
@[simp, grind =] lemma rectBlockDiag_apply {α : Type*} [DecidableEq α] {r c : α → Type*}
    (M : ∀ a, Matrix (r a) (c a) ℝ) (a₁ a₂ : α) (i : r a₁) (j : c a₂) :
    rectBlockDiag M ⟨a₁, i⟩ ⟨a₂, j⟩ = if h : a₁ = a₂ then M a₁ i (h ▸ j) else 0 := by rfl
lemma rectBlockDiag_mulVec {α : Type*} [Fintype α] [DecidableEq α] {r c : α → Type*}
    [∀ a, Fintype (c a)] (M : ∀ a, Matrix (r a) (c a) ℝ) (v : (Σ a, c a) → ℝ)
    (a : α) (i : r a) : (rectBlockDiag M *ᵥ v) ⟨a, i⟩ = (M a *ᵥ (fun j ↦ v ⟨a, j⟩)) i := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp [Matrix.mulVec, dotProduct]
  · intro b _ hba; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hba]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
/-- Adaptive interface column-sharing shift matrix `E` (`eq:local_pseudo_F`). -/
def localPseudoColShiftMat {S : ℕ} (N : Fin S → ℕ) (n : Type*) [DecidableEq n] :
    Matrix (Σ ℓ : Fin S, Fin (N ℓ) × n) (Fin (1 + ∑ ℓ : Fin S, (N ℓ - 1)) × n) ℝ :=
  Matrix.of fun ⟨ℓ, (k, i)⟩ ⟨g, j⟩ ↦ if g.1 = segNodeToGlobal N ℓ k.1 ∧ i = j then 1 else 0
theorem localPseudoColShiftMat_def {S : ℕ} (N : Fin S → ℕ) (n : Type*) [DecidableEq n] :
    localPseudoColShiftMat N n = Matrix.of fun ⟨ℓ, (k, i)⟩ ⟨g, j⟩ ↦
      if g.1 = segNodeToGlobal N ℓ k.1 ∧ i = j then 1 else 0 := by rfl
@[simp, grind =] lemma localPseudoColShiftMat_apply {S : ℕ} (N : Fin S → ℕ) (n : Type*)
    [DecidableEq n] (ℓ : Fin S) (k : Fin (N ℓ)) (i : n)
    (g : Fin (1 + ∑ ℓ : Fin S, (N ℓ - 1))) (j : n) :
    localPseudoColShiftMat N n ⟨ℓ, (k, i)⟩ (g, j) =
      if g.1 = segNodeToGlobal N ℓ k.1 ∧ i = j then 1 else 0 := by rfl
/-- Monolithic adaptive pseudospectral dynamics matrix `F = blkdiag(F₁, ..., F_S) E`. -/
noncomputable def localPseudoDynamicsMat {S : ℕ} {N M : Fin S → ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (F_seg : ∀ ℓ : Fin S, Matrix (Fin (M ℓ) × n) (Fin (N ℓ) × n) ℝ) :
    Matrix (Σ ℓ : Fin S, Fin (M ℓ) × n) (Fin (1 + ∑ ℓ : Fin S, (N ℓ - 1)) × n) ℝ :=
  rectBlockDiag F_seg * localPseudoColShiftMat N n
theorem localPseudoDynamicsMat_def {S : ℕ} {N M : Fin S → ℕ} {n : Type*} [Fintype n]
    [DecidableEq n] (F_seg : ∀ ℓ : Fin S, Matrix (Fin (M ℓ) × n) (Fin (N ℓ) × n) ℝ) :
    localPseudoDynamicsMat F_seg = rectBlockDiag F_seg * localPseudoColShiftMat N n := by rfl
/-- Monolithic adaptive collocation equivalence `F X_glob = G U ↔ ∀ ℓ, F_ℓ X_ℓ = G_ℓ U_ℓ`. -/
theorem localPseudo_stacked_eq_iff {S : ℕ} {N M : Fin S → ℕ} {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m]
    (F_seg : ∀ ℓ : Fin S, Matrix (Fin (M ℓ) × n) (Fin (N ℓ) × n) ℝ)
    (G_seg : ∀ ℓ : Fin S, Matrix (Fin (M ℓ) × n) (Fin (M ℓ) × m) ℝ)
    (X_glob : Fin (1 + ∑ ℓ : Fin S, (N ℓ - 1)) × n → ℝ)
    (U : (Σ ℓ : Fin S, Fin (M ℓ) × m) → ℝ) :
    localPseudoDynamicsMat F_seg *ᵥ X_glob = rectBlockDiag G_seg *ᵥ U ↔
      ∀ ℓ : Fin S, F_seg ℓ *ᵥ (fun (q : Fin (N ℓ) × n) ↦
          X_glob (⟨segNodeToGlobal N ℓ q.1.1, segNodeToGlobal_lt ℓ q.1⟩, q.2)) =
        G_seg ℓ *ᵥ (fun q ↦ U ⟨ℓ, q⟩) := by
  have hshift : ∀ ℓ : Fin S, ∀ k : Fin (N ℓ), ∀ i : n,
      (localPseudoColShiftMat N n *ᵥ X_glob) ⟨ℓ, (k, i)⟩ =
        X_glob (⟨segNodeToGlobal N ℓ k.1, segNodeToGlobal_lt ℓ k⟩, i) := fun ℓ k i ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    let g0 : Fin (1 + ∑ j : Fin S, (N j - 1)) := ⟨segNodeToGlobal N ℓ k.1, segNodeToGlobal_lt ℓ k⟩
    rw [Finset.sum_eq_single g0]
    · rw [Finset.sum_eq_single i]
      · simp [g0]
      · intro j _ hji; simp [g0, hji.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro g _ hg; exact Finset.sum_eq_zero fun j _ ↦ by
        simp only [localPseudoColShiftMat_apply, show g.1 ≠ segNodeToGlobal N ℓ k.1 from
          fun h ↦ hg (Fin.ext h), false_and, ↓reduceIte, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [localPseudoDynamicsMat_def, ← Matrix.mulVec_mulVec]
  refine ⟨fun h ℓ ↦ funext fun p ↦ ?_, fun h ↦ funext fun ⟨ℓ, p⟩ ↦ ?_⟩
  · have hp := congr_fun h ⟨ℓ, p⟩; rw [rectBlockDiag_mulVec, rectBlockDiag_mulVec] at hp
    simpa [hshift] using hp
  · rw [rectBlockDiag_mulVec, rectBlockDiag_mulVec]; simpa [hshift] using congr_fun (h ℓ) p

/-- Column overlap at segment interface `ℓ` (`ℓ + 1 < S`): final `n` columns of `F_ℓ` sit
above first `n` columns of `F_{ℓ+1}`. -/
theorem localPseudoDynamicsMat_interface_columns {S : ℕ} {N M : Fin S → ℕ}
    (hN : ∀ ℓ, 2 ≤ N ℓ) {n : Type*} [Fintype n] [DecidableEq n]
    (F_seg : ∀ ℓ : Fin S, Matrix (Fin (M ℓ) × n) (Fin (N ℓ) × n) ℝ)
    {ℓ : ℕ} (hℓ : ℓ + 1 < S) (j : n) :
    let l0 : Fin S := ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩; let l1 : Fin S := ⟨ℓ + 1, hℓ⟩
    let g : Fin (1 + ∑ r : Fin S, (N r - 1)) := ⟨segNodeToGlobal N l0 (N l0 - 1),
      segNodeToGlobal_lt l0 ⟨N l0 - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) (hN l0))
        zero_lt_one⟩⟩
    (∀ p, localPseudoDynamicsMat F_seg ⟨l0, p⟩ (g, j) = F_seg l0 p (⟨N l0 - 1,
      Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) (hN l0)) zero_lt_one⟩, j)) ∧
    (∀ p, localPseudoDynamicsMat F_seg ⟨l1, p⟩ (g, j) =
      F_seg l1 p (⟨0, Nat.lt_of_lt_of_le (by decide) (hN l1)⟩, j)) := by
  intro l0 l1 g
  have hcomp : ∀ r : Fin S, ∀ p : Fin (M r) × n, ∀ k : Fin (N r),
      g.1 = segNodeToGlobal N r k.1 →
      localPseudoDynamicsMat F_seg ⟨r, p⟩ (g, j) = F_seg r p (k, j) := fun r p k hgk ↦ by
    rw [localPseudoDynamicsMat_def, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single r]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single k, Finset.sum_eq_single j]
      · simp [localPseudoColShiftMat_apply, hgk]
      · intro i _ hij; simp [localPseudoColShiftMat_apply, hij]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro k' _ hk'; exact Finset.sum_eq_zero fun i _ ↦ by
          have hne : g.1 ≠ segNodeToGlobal N r k'.1 := fun heq ↦ hk' (by
            ext; have := heq.symm.trans hgk; simp only [segNodeToGlobal_apply] at this; omega)
          simp only [localPseudoColShiftMat_apply, hne, false_and, ↓reduceIte, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro r' _ hr'; exact Finset.sum_eq_zero fun q _ ↦ by simp [Ne.symm hr']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  exact ⟨fun p ↦ hcomp l0 p _ rfl, fun p ↦ hcomp l1 p _ (by
    dsimp only [g]; exact segNodeToGlobal_interface hℓ)⟩

/-- Continuity across consecutive segment interfaces for multi-segment Lagrange interpolants. -/
theorem localPseudoState_interface_continuous {S : ℕ} {N : Fin S → ℕ} (hN : ∀ ℓ, 2 ≤ N ℓ)
    {n : Type*} (tStart ts : Fin S → ℝ) (hts : ∀ ℓ, ts ℓ ≠ 0)
    (τ : ∀ ℓ : Fin S, Fin (N ℓ) → ℝ) (hτ : ∀ ℓ, Function.Injective (τ ℓ))
    (hτ0 : ∀ ℓ, τ ℓ ⟨0, by have := hN ℓ; omega⟩ = -1)
    (hτlast : ∀ ℓ, τ ℓ ⟨N ℓ - 1, by have := hN ℓ; omega⟩ = 1)
    (X_glob : Fin (1 + ∑ ℓ : Fin S, (N ℓ - 1)) → n → ℝ) {ℓ : ℕ} (hℓ : ℓ + 1 < S)
    (hjoin : tStart ⟨ℓ + 1, hℓ⟩ = tStart ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩ +
      ts ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩) :
    let l0 : Fin S := ⟨ℓ, Nat.lt_of_succ_lt hℓ⟩; let l1 : Fin S := ⟨ℓ + 1, hℓ⟩
    let Xloc : ∀ r : Fin S, Fin (N r) → n → ℝ := fun r k ↦
      X_glob ⟨segNodeToGlobal N r k.1, segNodeToGlobal_lt r k⟩
    pseudoState (ts l0) (τ l0) (Xloc l0) (tStart l1 - tStart l0) =
      pseudoState (ts l1) (τ l1) (Xloc l1) 0 := by
  intro l0 l1 Xloc
  have hleft : tStart l1 - tStart l0 = chebToTime (ts l0) (τ l0 ⟨N l0 - 1, by
      have := hN l0; omega⟩) := by
    rw [hjoin, add_sub_cancel_left, hτlast l0, chebToTime_apply]; ring
  have hright : (0 : ℝ) = chebToTime (ts l1) (τ l1 ⟨0, by have := hN l1; omega⟩) := by
    rw [hτ0 l1, chebToTime_apply]; ring
  rw [hleft, hright, pseudoState_node (hts l0) (hτ l0), pseudoState_node (hts l1) (hτ l1)]
  dsimp only [Xloc]; congr 1; exact Fin.ext (segNodeToGlobal_interface hℓ)
/-- Concrete 2-segment adaptive (`hp`) collocation witness (`N₁ = N₂ = 2`, `t_{s,1} = 1`,
`t_{s,2} = 9`, `t_f = 10`). -/
theorem localPseudo_two_segment_witness :
    let N : Fin 2 → ℕ := ![2, 2]; let ts : Fin 2 → ℝ := ![1, 9]; let tStart : Fin 2 → ℝ := ![0, 1]
    let τ : ∀ ℓ : Fin 2, Fin (N ℓ) → ℝ := fun _ k ↦ if k.1 = 0 then -1 else 1
    let X : Fin (1 + ∑ ℓ : Fin 2, (N ℓ - 1)) → Fin 1 → ℝ := ![![0], ![3], ![5]]
    let Xloc : ∀ ℓ : Fin 2, Fin (N ℓ) → Fin 1 → ℝ := fun ℓ k ↦
      X ⟨segNodeToGlobal N ℓ k.1, segNodeToGlobal_lt ℓ k⟩
    (1 + ∑ ℓ : Fin 2, (N ℓ - 1) = 3) ∧
      pseudoState (ts 0) (τ 0) (Xloc 0) (tStart 1 - tStart 0) =
        pseudoState (ts 1) (τ 1) (Xloc 1) 0 := by
  intro N ts tStart τ X Xloc
  refine ⟨by simp [Fin.sum_univ_two, N], localPseudoState_interface_continuous (S := 2) (N := N)
    (fun ℓ ↦ by fin_cases ℓ <;> simp [N]) tStart ts (fun ℓ ↦ by fin_cases ℓ <;> norm_num [ts]) τ
    (fun ℓ i j hij ↦ by
      have hN : N ℓ = 2 := by fin_cases ℓ <;> rfl
      ext; rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1 <;>
        rcases (by omega : j.1 = 0 ∨ j.1 = 1) with k0 | k1 <;> simp_all [τ] <;> norm_num at hij)
    (fun ℓ ↦ by simp [τ]) (fun ℓ ↦ by
      have hN : N ℓ = 2 := by fin_cases ℓ <;> rfl
      have hne : (⟨N ℓ - 1, by omega⟩ : Fin (N ℓ)).1 ≠ 0 := by dsimp; omega
      simp [τ, hne]) X (ℓ := 0) (by decide) (by simp [tStart, ts])⟩
end AdaptiveCollocation
section QuadratureCostIntegral
/-- LGR quadrature weight scaled to `[0, t_f]`: `w_k = (t_f / 2) w_k^{LGR}`. -/
noncomputable def lgrTimeWeight (tf : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  (tf / 2) * Quadrature.lgrWeight N k
theorem lgrTimeWeight_def (tf : ℝ) (N : ℕ) (k : Fin N) :
    lgrTimeWeight tf N k = (tf / 2) * Quadrature.lgrWeight N k := by rfl
@[simp, grind =] lemma lgrTimeWeight_apply (tf : ℝ) (N : ℕ) (k : Fin N) :
    lgrTimeWeight tf N k = (tf / 2) * Quadrature.lgrWeight N k := by rfl
/-- LGR quadrature node mapped to `[0, t_f)`: `t_k = (t_f / 2) (τ_k^{LGR} + 1)`. -/
noncomputable def lgrTimeNode (tf : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  chebToTime tf (Quadrature.lgrNode N k)
theorem lgrTimeNode_def (tf : ℝ) (N : ℕ) (k : Fin N) :
    lgrTimeNode tf N k = chebToTime tf (Quadrature.lgrNode N k) := by rfl
@[simp, grind =] lemma lgrTimeNode_apply (tf : ℝ) (N : ℕ) (k : Fin N) :
    lgrTimeNode tf N k = chebToTime tf (Quadrature.lgrNode N k) := by rfl
/-- **Exact LGR running-cost quadrature on `[0, t_f]`** for polynomials of degree `≤ 2 m`. -/
theorem integral_poly_eq_sum_lgrTimeWeight (tf : ℝ) (m : ℕ) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * m) : ∫ t in (0 : ℝ)..tf, p.eval t =
      ∑ k : Fin (m + 1), lgrTimeWeight tf (m + 1) k * p.eval (lgrTimeNode tf (m + 1) k) := by
  let q : ℝ[X] := p.comp (Polynomial.C (tf / 2) * Polynomial.X + Polynomial.C (tf / 2))
  have hq_deg : q.natDegree ≤ 2 * m := Polynomial.natDegree_comp_le.trans (by
    have hd : (Polynomial.C (tf / 2) * Polynomial.X + Polynomial.C (tf / 2)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    exact (Nat.mul_le_mul_left p.natDegree hd).trans (by simpa using hp))
  have hint : (tf / 2) * ∫ τ in (-1 : ℝ)..1, q.eval τ = ∫ t in (0 : ℝ)..tf, p.eval t := by
    have hsmul := intervalIntegral.smul_integral_comp_mul_add (f := fun t ↦ p.eval t)
      (a := -1) (b := 1) (tf / 2) (tf / 2)
    rw [show tf / 2 * (-1) + tf / 2 = 0 by ring, show tf / 2 * 1 + tf / 2 = tf by ring,
      smul_eq_mul] at hsmul
    simpa [q, Polynomial.eval_comp] using hsmul
  rw [← hint, Quadrature.integral_poly_eq_sum_lgrWeight m hq_deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [lgrTimeWeight_apply, lgrTimeNode_apply, chebToTime_apply, q, mul_add, mul_assoc]
/-- **Uniform LGR quadrature error bound** (`eq:quadrature_cost_integral`) on `[0, t_f]`. -/
theorem lgrTimeQuadrature_error_le {tf : ℝ} (htf : 0 ≤ tf) (m : ℕ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 tf)) {p : ℝ[X]} (hp : p.natDegree ≤ 2 * m) {ε : ℝ}
    (happrox : ∀ t ∈ Set.Icc 0 tf, |g t - p.eval t| ≤ ε) : |(∫ t in (0 : ℝ)..tf, g t) -
      ∑ k : Fin (m + 1), lgrTimeWeight tf (m + 1) k * g (lgrTimeNode tf (m + 1) k)| ≤
      2 * tf * ε := by
  have hint_g : IntervalIntegrable g volume 0 tf := hg.intervalIntegrable_of_Icc htf
  have hint_p : IntervalIntegrable (fun t ↦ p.eval t) volume 0 tf :=
    p.continuous.intervalIntegrable 0 tf
  have hsplit : (∫ t in (0 : ℝ)..tf, g t) -
      ∑ k : Fin (m + 1), lgrTimeWeight tf (m + 1) k * g (lgrTimeNode tf (m + 1) k) =
      (∫ t in (0 : ℝ)..tf, (g t - p.eval t)) + ∑ k : Fin (m + 1),
        lgrTimeWeight tf (m + 1) k *
          (p.eval (lgrTimeNode tf (m + 1) k) - g (lgrTimeNode tf (m + 1) k)) := by
    rw [intervalIntegral.integral_sub hint_g hint_p]
    have hsum_sub : ∑ k : Fin (m + 1), lgrTimeWeight tf (m + 1) k *
          (p.eval (lgrTimeNode tf (m + 1) k) - g (lgrTimeNode tf (m + 1) k)) =
        (∑ k : Fin (m + 1), lgrTimeWeight tf (m + 1) k * p.eval (lgrTimeNode tf (m + 1) k)) -
          ∑ k : Fin (m + 1), lgrTimeWeight tf (m + 1) k * g (lgrTimeNode tf (m + 1) k) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith [integral_poly_eq_sum_lgrTimeWeight tf m hp]
  have hint_bd : |∫ t in (0 : ℝ)..tf, (g t - p.eval t)| ≤ tf * ε := by
    have hmon := intervalIntegral.integral_mono_on htf (hint_g.sub hint_p).abs
      intervalIntegrable_const fun t ht ↦ happrox t ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmon
    exact (intervalIntegral.abs_integral_le_integral_abs htf).trans hmon
  have hsum_w : ∑ k : Fin (m + 1), lgrTimeWeight tf (m + 1) k = tf := by
    simp_rw [lgrTimeWeight_apply, ← Finset.mul_sum, Quadrature.sum_lgrWeight]; ring
  have hquad_bd : |∑ k : Fin (m + 1), lgrTimeWeight tf (m + 1) k *
      (p.eval (lgrTimeNode tf (m + 1) k) - g (lgrTimeNode tf (m + 1) k))| ≤ tf * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans
      (by rw [← Finset.sum_mul, hsum_w]))
    have hw : 0 ≤ lgrTimeWeight tf (m + 1) k :=
      mul_nonneg (div_nonneg htf (by norm_num)) (Quadrature.lgrWeight_pos (m + 1) k).le
    have hmem : lgrTimeNode tf (m + 1) k ∈ Set.Icc 0 tf := by
      rcases htf.eq_or_lt with rfl | hpos
      · simp [lgrTimeNode_apply]
      · exact (chebToTime_mem_Icc_iff hpos _).mpr
          (Set.Ico_subset_Icc_self (Quadrature.lgrNode_mem_Ico (m + 1) k))
    rw [abs_mul, abs_of_nonneg hw, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (happrox _ hmem) hw
  rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)
/-- **Quadrature convergence for continuous running costs** (`eq:quadrature_cost_integral`). -/
theorem lgrTimeQuadrature_tendsto_integral {tf : ℝ} (htf : 0 ≤ tf) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 tf)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      |(∫ t in (0 : ℝ)..tf, g t) -
          ∑ k : Fin N, lgrTimeWeight tf N k * g (lgrTimeNode tf N k)| < ε := by
  have hden : 0 < 2 * tf + 1 := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 tf g hg (ε / (2 * (2 * tf + 1)))
    (by positivity)
  refine ⟨p.natDegree + 1, fun N hN hN1 ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN1)
  refine (lgrTimeQuadrature_error_le htf m hg (by omega : p.natDegree ≤ 2 * m) fun t ht ↦ by
    rw [abs_sub_comm]; exact (hp t ht).le).trans_lt ?_
  calc 2 * tf * (ε / (2 * (2 * tf + 1))) < (2 * tf + 1) * (ε / (2 * (2 * tf + 1))) := by
        gcongr; linarith
    _ = ε / 2 := by field_simp [hden.ne']
    _ < ε := half_lt_self hε

end QuadratureCostIntegral
end Dynamics

end Papers.arxiv_2108_02335
