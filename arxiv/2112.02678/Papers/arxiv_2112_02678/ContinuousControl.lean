module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ethan R. Burnett and Hanspeter Schaub, "Spacecraft Relative Motion Dynamics and Control Using
Fundamental Solution Constants", arXiv:2112.02678 (v1), https://arxiv.org/abs/2112.02678.
Original paper copyright (c) 2021 Ethan R. Burnett and Hanspeter Schaub, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.Control.DifferentialGame
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous LQT-to-LQR Spacecraft Control in Fundamental Solution Constants

Formalization of Section 3.2 of Burnett and Schaub (`arXiv:2112.02678v1`), covering continuous-time
Linear Quadratic Tracking (LQT) reduction to zero-drift Linear Quadratic Regulator (LQR) control in
fundamental solution constant space, Riccati completion of squares via
`Matrix.lqGameCost_eq_completion_of_squares`, global lower bound, exact feedback attainment, and a
concrete solved `Fin 2` witness.

## Main declarations

- `Papers.arxiv_2112_02678.state_sub_naturalRef_eq`,
  `Papers.arxiv_2112_02678.hasDerivAt_modalTrackingError`,
  `Papers.arxiv_2112_02678.modalLQRCost`,
  `Papers.arxiv_2112_02678.modalLQRFeedback`,
  `Papers.arxiv_2112_02678.IsModalRiccatiSolOn`,
  `Papers.arxiv_2112_02678.modalLQRCost_eq_completion_of_squares`,
  `Papers.arxiv_2112_02678.modalLQRCost_ge_value`,
  `Papers.arxiv_2112_02678.modalLQRCost_eq_value_of_feedback`,
  `Papers.arxiv_2112_02678.modalLQR_fin2_solved_witness`.

## Source correspondence

Read against `Burnett_JGCD_arXiv_winter2021.tex`
(`arXiv:2112.02678v1`), Section 3.2 (Eqs. (52)–(55)).
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2112_02678

/-! ### Section 3.2: Continuous LQT-to-LQR Control in Fundamental Solution Constants -/

section ContinuousControl

section PrivateHelpers

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma hasDerivAt_mulVec {n m : Type*} [Fintype m] {M : ℝ → Matrix n m ℝ}
    {dM : Matrix n m ℝ} {v : ℝ → m → ℝ} {dv : m → ℝ} {t : ℝ}
    (hM : HasDerivAt M dM t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun τ ↦ M τ *ᵥ v τ) (dM *ᵥ v t + M t *ᵥ dv) t :=
  hasDerivAt_pi.mpr fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.mul_apply,
      Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).mul (hasDerivAt_pi.mp hv j)

end PrivateHelpers

/-- **Natural-reference tracking error mapping.** If `x_r(t) = Ψ(t) c_r` and `x(t) = Ψ(t) c(t)`,
then the state tracking error equals `Ψ(t) (c(t) - c_r)`. -/
theorem state_sub_naturalRef_eq {n : Type*} [Fintype n] (Ψ : ℝ → Matrix n n ℝ)
    (c : ℝ → n → ℝ) (c_r : n → ℝ) (t : ℝ) :
    Ψ t *ᵥ c t - Ψ t *ᵥ c_r = Ψ t *ᵥ (c t - c_r) :=
  (Matrix.mulVec_sub (Ψ t) (c t) c_r).symm

/-- **Natural-reference LQT-to-LQR error dynamics.** If `Ψ` solves `Ψ'(t) = A(t) Ψ(t)` with
invertible `Ψ(t)`, `c` is differentiable at `t`, and `x(t) = Ψ(t) c(t)` satisfies
`x'(t) = A(t) x(t) + B_x u(t)`, then the modal tracking error `δc(τ) = c(τ) - c_r` for a constant
natural reference `c_r` obeys the zero-drift dynamics `δc'(t) = (Ψ(t)⁻¹ * B_x) u(t)`. -/
theorem hasDerivAt_modalTrackingError {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {Ψ : ℝ → Matrix n n ℝ} {B_x : Matrix n m ℝ}
    {c : ℝ → n → ℝ} {u : ℝ → m → ℝ} {c_r : n → ℝ} {t : ℝ}
    (hΨ_deriv : HasDerivAt Ψ (A t * Ψ t) t) (hΨ_unit : IsUnit (Ψ t))
    (hc_diff : DifferentiableAt ℝ c t)
    (hx_deriv : HasDerivAt (fun τ ↦ Ψ τ *ᵥ c τ) (A t *ᵥ (Ψ t *ᵥ c t) + B_x *ᵥ u t) t) :
    HasDerivAt (fun τ ↦ c τ - c_r) (((Ψ t)⁻¹ * B_x) *ᵥ u t) t := by
  have hc_has := hc_diff.hasDerivAt
  have hprod := hasDerivAt_mulVec hΨ_deriv hc_has
  have heq : (A t * Ψ t) *ᵥ c t + Ψ t *ᵥ deriv c t = A t *ᵥ (Ψ t *ᵥ c t) + B_x *ᵥ u t :=
    hprod.unique hx_deriv
  rw [Matrix.mulVec_mulVec] at heq
  have hΨdc : Ψ t *ᵥ deriv c t = B_x *ᵥ u t := add_left_cancel heq
  have hinv_mul : (Ψ t)⁻¹ * Ψ t = 1 :=
    Matrix.nonsing_inv_mul (Ψ t) ((Matrix.isUnit_iff_isUnit_det _).mp hΨ_unit)
  have hdc : deriv c t = ((Ψ t)⁻¹ * B_x) *ᵥ u t := by
    calc
      deriv c t = (1 : Matrix n n ℝ) *ᵥ deriv c t := (Matrix.one_mulVec _).symm
      _ = ((Ψ t)⁻¹ * Ψ t) *ᵥ deriv c t := by rw [hinv_mul]
      _ = (Ψ t)⁻¹ *ᵥ (Ψ t *ᵥ deriv c t) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Ψ t)⁻¹ *ᵥ (B_x *ᵥ u t) := by rw [hΨdc]
      _ = ((Ψ t)⁻¹ * B_x) *ᵥ u t := Matrix.mulVec_mulVec _ _ _
  rw [hdc] at hc_has
  exact hasDerivAt_pi.mpr fun i ↦ by
    simpa only [Pi.sub_apply] using (hasDerivAt_pi.mp hc_has i).sub_const (c_r i)

section ModalLQRDefs

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Finite-horizon modal LQR cost functional
`(1 / 2) * δc(t_f)ᵀ S δc(t_f) + (1 / 2) * ∫_{t₀}^{t_f} (δc(τ)ᵀ Q δc(τ) + u(τ)ᵀ R u(τ)) dτ`. -/
noncomputable def modalLQRCost (S Q : Matrix n n ℝ) (R : Matrix m m ℝ) (t₀ t_f : ℝ)
    (δc : ℝ → n → ℝ) (u : ℝ → m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (δc t_f ⬝ᵥ (S *ᵥ δc t_f)) +
    (1 / 2 : ℝ) * ∫ τ in t₀..t_f, (δc τ ⬝ᵥ (Q *ᵥ δc τ) + u τ ⬝ᵥ (R *ᵥ u τ))

/-- Definitional equality for `modalLQRCost`. -/
theorem modalLQRCost_def (S Q : Matrix n n ℝ) (R : Matrix m m ℝ) (t₀ t_f : ℝ)
    (δc : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    modalLQRCost S Q R t₀ t_f δc u =
      (1 / 2 : ℝ) * (δc t_f ⬝ᵥ (S *ᵥ δc t_f)) +
        (1 / 2 : ℝ) * ∫ τ in t₀..t_f, (δc τ ⬝ᵥ (Q *ᵥ δc τ) + u τ ⬝ᵥ (R *ᵥ u τ)) := by
  rfl

/-- Zero-horizon evaluation of `modalLQRCost` at `t_f = t₀`. -/
@[simp, grind =]
theorem modalLQRCost_same (S Q : Matrix n n ℝ) (R : Matrix m m ℝ) (t₀ : ℝ)
    (δc : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    modalLQRCost S Q R t₀ t₀ δc u = (1 / 2 : ℝ) * (δc t₀ ⬝ᵥ (S *ᵥ δc t₀)) := by
  simp [modalLQRCost_def]

/-- Optimal modal LQR state-feedback control law `-((RInv * B_cᵀ * K) *ᵥ δc)`. -/
def modalLQRFeedback (RInv : Matrix m m ℝ) (B_c : Matrix n m ℝ) (K : Matrix n n ℝ)
    (δc : n → ℝ) : m → ℝ :=
  -((RInv * B_cᵀ * K) *ᵥ δc)

/-- Definitional equality for `modalLQRFeedback`. -/
theorem modalLQRFeedback_def (RInv : Matrix m m ℝ) (B_c : Matrix n m ℝ) (K : Matrix n n ℝ)
    (δc : n → ℝ) :
    modalLQRFeedback RInv B_c K δc = -((RInv * B_cᵀ * K) *ᵥ δc) := by
  rfl

/-- Coordinatewise evaluation of `modalLQRFeedback`. -/
@[simp, grind =]
theorem modalLQRFeedback_apply (RInv : Matrix m m ℝ) (B_c : Matrix n m ℝ) (K : Matrix n n ℝ)
    (δc : n → ℝ) (j : m) :
    modalLQRFeedback RInv B_c K δc j = -(((RInv * B_cᵀ * K) *ᵥ δc) j) := by
  rfl

/-- Evaluating `modalLQRFeedback` at the zero modal error yields `0`. -/
@[simp]
theorem modalLQRFeedback_zero (RInv : Matrix m m ℝ) (B_c : Matrix n m ℝ) (K : Matrix n n ℝ) :
    modalLQRFeedback RInv B_c K 0 = 0 := by
  simp [modalLQRFeedback_def]

/-- Predicate asserting that `K` is a symmetric solution on `Set.uIcc t₀ t_f` to the simplified
zero-drift modal Riccati differential equation `K'(t) = K(t) B_c(t) R⁻¹ B_c(t)ᵀ K(t) - Q` with
terminal condition `K(t_f) = S`. -/
def IsModalRiccatiSolOn (B_c : ℝ → Matrix n m ℝ) (Q : Matrix n n ℝ) (RInv : Matrix m m ℝ)
    (S : Matrix n n ℝ) (t₀ t_f : ℝ) (K : ℝ → Matrix n n ℝ) : Prop :=
  K t_f = S ∧ (∀ t ∈ uIcc t₀ t_f, (K t).IsSymm) ∧
    ∀ t ∈ uIcc t₀ t_f, HasDerivAt K (K t * B_c t * RInv * (B_c t)ᵀ * K t - Q) t

/-- Definitional equality for `IsModalRiccatiSolOn`. -/
theorem isModalRiccatiSolOn_def (B_c : ℝ → Matrix n m ℝ) (Q : Matrix n n ℝ) (RInv : Matrix m m ℝ)
    (S : Matrix n n ℝ) (t₀ t_f : ℝ) (K : ℝ → Matrix n n ℝ) :
    IsModalRiccatiSolOn B_c Q RInv S t₀ t_f K =
      (K t_f = S ∧ (∀ t ∈ uIcc t₀ t_f, (K t).IsSymm) ∧
        ∀ t ∈ uIcc t₀ t_f, HasDerivAt K (K t * B_c t * RInv * (B_c t)ᵀ * K t - Q) t) := by
  rfl

/-- Logical characterization of `IsModalRiccatiSolOn`. -/
@[grind =]
theorem isModalRiccatiSolOn_iff {B_c : ℝ → Matrix n m ℝ} {Q : Matrix n n ℝ} {RInv : Matrix m m ℝ}
    {S : Matrix n n ℝ} {t₀ t_f : ℝ} {K : ℝ → Matrix n n ℝ} :
    IsModalRiccatiSolOn B_c Q RInv S t₀ t_f K ↔
      K t_f = S ∧ (∀ t ∈ uIcc t₀ t_f, (K t).IsSymm) ∧
        ∀ t ∈ uIcc t₀ t_f, HasDerivAt K (K t * B_c t * RInv * (B_c t)ᵀ * K t - Q) t :=
  Iff.rfl

/-- Terminal condition extracted from `IsModalRiccatiSolOn`. -/
theorem IsModalRiccatiSolOn.terminal {B_c : ℝ → Matrix n m ℝ} {Q : Matrix n n ℝ}
    {RInv : Matrix m m ℝ} {S : Matrix n n ℝ} {t₀ t_f : ℝ} {K : ℝ → Matrix n n ℝ}
    (hK : IsModalRiccatiSolOn B_c Q RInv S t₀ t_f K) : K t_f = S :=
  hK.1

/-- Pointwise symmetry extracted from `IsModalRiccatiSolOn`. -/
theorem IsModalRiccatiSolOn.isSymm {B_c : ℝ → Matrix n m ℝ} {Q : Matrix n n ℝ}
    {RInv : Matrix m m ℝ} {S : Matrix n n ℝ} {t₀ t_f : ℝ} {K : ℝ → Matrix n n ℝ}
    (hK : IsModalRiccatiSolOn B_c Q RInv S t₀ t_f K) {t : ℝ} (ht : t ∈ uIcc t₀ t_f) :
    (K t).IsSymm :=
  hK.2.1 t ht

/-- Pointwise Riccati derivative extracted from `IsModalRiccatiSolOn`. -/
theorem IsModalRiccatiSolOn.hasDerivAt {B_c : ℝ → Matrix n m ℝ} {Q : Matrix n n ℝ}
    {RInv : Matrix m m ℝ} {S : Matrix n n ℝ} {t₀ t_f : ℝ} {K : ℝ → Matrix n n ℝ}
    (hK : IsModalRiccatiSolOn B_c Q RInv S t₀ t_f K) {t : ℝ} (ht : t ∈ uIcc t₀ t_f) :
    HasDerivAt K (K t * B_c t * RInv * (B_c t)ᵀ * K t - Q) t :=
  hK.2.2 t ht

end ModalLQRDefs

section ModalLQROptimality

universe u₁ u₂
variable {n : Type u₁} {m : Type u₂} [Fintype n] [Fintype m] [DecidableEq m]
variable {B_c : ℝ → Matrix n m ℝ} {S Q : Matrix n n ℝ} {R RInv : Matrix m m ℝ}
variable {t₀ t_f : ℝ} {δc₀ : n → ℝ} {δc : ℝ → n → ℝ} {u : ℝ → m → ℝ} {K : ℝ → Matrix n n ℝ}

/-- **Modal LQR completion of squares.** Along any zero-drift modal error trajectory
`δc'(τ) = B_c(τ) u(τ)` with `δc(t₀) = δc₀` and any symmetric solution `K` of the simplified
modal Riccati equation with terminal value `S`, the modal LQR cost equals
`(1 / 2) δc₀ᵀ K(t₀) δc₀ + (1 / 2) ∫_{t₀}^{t_f} (u - u*)ᵀ R (u - u*) dτ`, where
`u*(τ) = modalLQRFeedback RInv (B_c τ) (K τ) (δc τ)`. -/
theorem modalLQRCost_eq_completion_of_squares (hRSymm : R.IsSymm) (hRInv : R * RInv = 1)
    (hδc₀ : δc t₀ = δc₀)
    (hδc_deriv : ∀ τ ∈ uIcc t₀ t_f, HasDerivAt δc (B_c τ *ᵥ u τ) τ)
    (hK : IsModalRiccatiSolOn B_c Q RInv S t₀ t_f K)
    (hint_cost : IntervalIntegrable
      (fun τ ↦ δc τ ⬝ᵥ (Q *ᵥ δc τ) + u τ ⬝ᵥ (R *ᵥ u τ)) volume t₀ t_f)
    (hint_res : IntervalIntegrable
      (fun τ ↦ (u τ - modalLQRFeedback RInv (B_c τ) (K τ) (δc τ)) ⬝ᵥ
        (R *ᵥ (u τ - modalLQRFeedback RInv (B_c τ) (K τ) (δc τ)))) volume t₀ t_f) :
    modalLQRCost S Q R t₀ t_f δc u = (1 / 2 : ℝ) * (δc₀ ⬝ᵥ (K t₀ *ᵥ δc₀)) +
      (1 / 2 : ℝ) * ∫ τ in t₀..t_f,
        (u τ - modalLQRFeedback RInv (B_c τ) (K τ) (δc τ)) ⬝ᵥ
          (R *ᵥ (u τ - modalLQRFeedback RInv (B_c τ) (K τ) (δc τ))) := by
  have htraj : Matrix.IsLQGameTrajectoryOn (fun _ ↦ (0 : Matrix n n ℝ))
      (fun _ ↦ (0 : Matrix n PEmpty.{1} ℝ)) B_c t₀ t_f δc₀ δc (fun _ ↦ PEmpty.elim) u := by
    refine ⟨hδc₀, fun τ hτ ↦ ?_⟩
    simpa [Matrix.zero_mulVec] using hδc_deriv τ hτ
  have hric : Matrix.IsLQGameRiccatiSolOn (fun _ ↦ (0 : Matrix n n ℝ))
      (fun _ ↦ (0 : Matrix n PEmpty.{1} ℝ)) B_c (fun _ ↦ Q)
      (fun _ ↦ (1 : Matrix PEmpty.{1} PEmpty.{1} ℝ)) (fun _ ↦ RInv) S t₀ t_f K := by
    refine ⟨hK.terminal, fun τ hτ ↦ hK.isSymm hτ, fun τ hτ ↦ ?_⟩
    have hd := hK.hasDerivAt hτ
    simpa [Matrix.lqGameRiccatiRHS_zero_drift] using hd
  have hgame := Matrix.lqGameCost_eq_completion_of_squares
    (n := n) (m₁ := PEmpty.{1}) (m₂ := m)
    (A := fun _ ↦ 0) (B₁ := fun _ ↦ 0) (B₂ := B_c) (Q := fun _ ↦ Q)
    (R₁ := fun _ ↦ (1 : Matrix PEmpty.{1} PEmpty.{1} ℝ))
    (R₁Inv := fun _ ↦ (1 : Matrix PEmpty.{1} PEmpty.{1} ℝ))
    (R₂ := fun _ ↦ R) (R₂Inv := fun _ ↦ RInv)
    (F := S) (t₀ := t₀) (t_f := t_f) (x₀ := δc₀) (x := δc)
    (u₁ := fun _ ↦ (PEmpty.elim : PEmpty.{1} → ℝ)) (u₂ := u) (P := K)
    (fun _ _ ↦ Matrix.isSymm_one) (fun _ _ ↦ hRSymm)
    (fun _ _ ↦ Matrix.one_mul 1) (fun _ _ ↦ hRInv)
    htraj hric
    (by simpa [dotProduct] using hint_cost)
    (by
      have heq : (fun τ ↦
          (u τ - Matrix.lqGameMinFeedback RInv (B_c τ) (K τ) (δc τ)) ⬝ᵥ
            (R *ᵥ (u τ - Matrix.lqGameMinFeedback RInv (B_c τ) (K τ) (δc τ))) -
          ((PEmpty.elim : PEmpty.{1} → ℝ) -
              Matrix.lqGameMaxFeedback (1 : Matrix PEmpty.{1} PEmpty.{1} ℝ) 0 (K τ) (δc τ)) ⬝ᵥ
            ((1 : Matrix PEmpty.{1} PEmpty.{1} ℝ) *ᵥ
              ((PEmpty.elim : PEmpty.{1} → ℝ) -
                Matrix.lqGameMaxFeedback 1 0 (K τ) (δc τ)))) =
          (fun τ ↦ (u τ - modalLQRFeedback RInv (B_c τ) (K τ) (δc τ)) ⬝ᵥ
            (R *ᵥ (u τ - modalLQRFeedback RInv (B_c τ) (K τ) (δc τ)))) := by
        ext τ
        simp [dotProduct, modalLQRFeedback_def, Matrix.lqGameMinFeedback_def]
      rw [heq]
      exact hint_res)
  have hcost_eq : Matrix.lqGameCost S (fun _ ↦ Q)
      (fun _ ↦ (1 : Matrix PEmpty.{1} PEmpty.{1} ℝ)) (fun _ ↦ R) t₀ t_f δc
      (fun _ ↦ (PEmpty.elim : PEmpty.{1} → ℝ)) u =
      2 * modalLQRCost S Q R t₀ t_f δc u := by
    rw [Matrix.lqGameCost_def, modalLQRCost_def]
    have hzero : (fun τ ↦ δc τ ⬝ᵥ (Q *ᵥ δc τ) + u τ ⬝ᵥ (R *ᵥ u τ) -
        (PEmpty.elim : PEmpty.{1} → ℝ) ⬝ᵥ
          ((1 : Matrix PEmpty.{1} PEmpty.{1} ℝ) *ᵥ PEmpty.elim)) =
        (fun τ ↦ δc τ ⬝ᵥ (Q *ᵥ δc τ) + u τ ⬝ᵥ (R *ᵥ u τ)) := by
      ext τ; simp [dotProduct]
    rw [hzero]
    ring
  have hres_eq : (∫ τ in t₀..t_f,
      ((u τ - Matrix.lqGameMinFeedback RInv (B_c τ) (K τ) (δc τ)) ⬝ᵥ
        (R *ᵥ (u τ - Matrix.lqGameMinFeedback RInv (B_c τ) (K τ) (δc τ))) -
      ((PEmpty.elim : PEmpty.{1} → ℝ) -
          Matrix.lqGameMaxFeedback (1 : Matrix PEmpty.{1} PEmpty.{1} ℝ) 0 (K τ) (δc τ)) ⬝ᵥ
        ((1 : Matrix PEmpty.{1} PEmpty.{1} ℝ) *ᵥ
          ((PEmpty.elim : PEmpty.{1} → ℝ) -
            Matrix.lqGameMaxFeedback 1 0 (K τ) (δc τ))))) =
      ∫ τ in t₀..t_f, (u τ - modalLQRFeedback RInv (B_c τ) (K τ) (δc τ)) ⬝ᵥ
        (R *ᵥ (u τ - modalLQRFeedback RInv (B_c τ) (K τ) (δc τ))) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp [dotProduct, modalLQRFeedback_def, Matrix.lqGameMinFeedback_def]
  rw [hcost_eq, hres_eq] at hgame
  linarith

/-- **Global lower bound for the modal LQR cost.** When `t₀ ≤ t_f` and `R` is positive
semidefinite with `R * RInv = 1`, every admissible modal error trajectory `(δc, u)` satisfies
`(1 / 2) * δc₀ᵀ K(t₀) δc₀ ≤ modalLQRCost S Q R t₀ t_f δc u`. -/
theorem modalLQRCost_ge_value (ht : t₀ ≤ t_f) (hRPSD : R.PosSemidef) (hRInv : R * RInv = 1)
    (hδc₀ : δc t₀ = δc₀)
    (hδc_deriv : ∀ τ ∈ uIcc t₀ t_f, HasDerivAt δc (B_c τ *ᵥ u τ) τ)
    (hK : IsModalRiccatiSolOn B_c Q RInv S t₀ t_f K)
    (hint_cost : IntervalIntegrable
      (fun τ ↦ δc τ ⬝ᵥ (Q *ᵥ δc τ) + u τ ⬝ᵥ (R *ᵥ u τ)) volume t₀ t_f)
    (hint_res : IntervalIntegrable
      (fun τ ↦ (u τ - modalLQRFeedback RInv (B_c τ) (K τ) (δc τ)) ⬝ᵥ
        (R *ᵥ (u τ - modalLQRFeedback RInv (B_c τ) (K τ) (δc τ)))) volume t₀ t_f) :
    (1 / 2 : ℝ) * (δc₀ ⬝ᵥ (K t₀ *ᵥ δc₀)) ≤ modalLQRCost S Q R t₀ t_f δc u := by
  have hRSymm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hRPSD.isHermitian
  rw [modalLQRCost_eq_completion_of_squares hRSymm hRInv hδc₀ hδc_deriv hK hint_cost hint_res]
  have hnn : 0 ≤ ∫ τ in t₀..t_f,
      (u τ - modalLQRFeedback RInv (B_c τ) (K τ) (δc τ)) ⬝ᵥ
        (R *ᵥ (u τ - modalLQRFeedback RInv (B_c τ) (K τ) (δc τ))) :=
    intervalIntegral.integral_nonneg ht fun τ _ ↦ posSemidef_quad_nonneg hRPSD _
  linarith

/-- **Exact optimal value under modal LQR feedback.** When `u(τ) = modalLQRFeedback RInv (B_c τ)
(K τ) (δc τ)`, the modal LQR cost attains the exact optimal value `(1 / 2) * δc₀ᵀ K(t₀) δc₀`. -/
theorem modalLQRCost_eq_value_of_feedback (hRSymm : R.IsSymm) (hRInv : R * RInv = 1)
    (hδc₀ : δc t₀ = δc₀)
    (hδc_deriv : ∀ τ ∈ uIcc t₀ t_f,
      HasDerivAt δc (B_c τ *ᵥ modalLQRFeedback RInv (B_c τ) (K τ) (δc τ)) τ)
    (hK : IsModalRiccatiSolOn B_c Q RInv S t₀ t_f K)
    (hint_cost : IntervalIntegrable
      (fun τ ↦ δc τ ⬝ᵥ (Q *ᵥ δc τ) + modalLQRFeedback RInv (B_c τ) (K τ) (δc τ) ⬝ᵥ
        (R *ᵥ modalLQRFeedback RInv (B_c τ) (K τ) (δc τ))) volume t₀ t_f) :
    modalLQRCost S Q R t₀ t_f δc (fun τ ↦ modalLQRFeedback RInv (B_c τ) (K τ) (δc τ)) =
      (1 / 2 : ℝ) * (δc₀ ⬝ᵥ (K t₀ *ᵥ δc₀)) := by
  simpa using modalLQRCost_eq_completion_of_squares hRSymm hRInv hδc₀ hδc_deriv hK hint_cost
    (by simp)

end ModalLQROptimality

/-! ### Concrete Solved `Fin 2` Modal LQR Witness -/

section Witness

/-- **Concrete solved `Fin 2` modal LQR witness.** For `B_c(t) = I₂`, `Q = 0`, `R = I₂`,
`S = I₂`, and `K(t) = (2 - t)⁻¹ • I₂` on `[0, 1]`, `K` solves `IsModalRiccatiSolOn` (`K(1) = I₂`,
`K'(t) = K(t)^2`), and the Riccati feedback `u*(t) = -K(t) δc(t)` yields closed-loop trajectory
`δc(t) = ((2 - t) / 2) • δc₀` with exact optimal cost `(1 / 2) * δc₀ᵀ K(0) δc₀ = 1 / 2` strictly
below the zero-control cost `1` for `δc₀ = (1, 1)`. -/
theorem modalLQR_fin2_solved_witness :
    let B_c : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ (2 - t)⁻¹ • 1
    let δc₀ : Fin 2 → ℝ := fun _ ↦ 1
    let δcStar : ℝ → Fin 2 → ℝ := fun t ↦ ((2 - t) / 2) • δc₀
    let uStar : ℝ → Fin 2 → ℝ := fun t ↦ modalLQRFeedback R (B_c t) (K t) (δcStar t)
    IsModalRiccatiSolOn B_c Q R S 0 1 K ∧
      modalLQRCost S Q R 0 1 δcStar uStar = (1 / 2 : ℝ) * (δc₀ ⬝ᵥ (K 0 *ᵥ δc₀)) ∧
      modalLQRCost S Q R 0 1 δcStar uStar = (1 / 2 : ℝ) ∧
      modalLQRCost S Q R 0 1 δcStar uStar < modalLQRCost S Q R 0 1 (fun _ ↦ δc₀) (fun _ _ ↦ 0) := by
  intro B_c Q R S K δc₀ δcStar uStar
  have hK : IsModalRiccatiSolOn B_c Q R S 0 1 K := by
    refine ⟨by norm_num [K, S], fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · ext i j
      simp [K, Matrix.one_apply, eq_comm]
    · rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hne : 2 - t ≠ 0 := by linarith [ht.1, ht.2]
      have hderiv_s : HasDerivAt (fun τ : ℝ ↦ (2 - τ)⁻¹) ((2 - t)⁻¹ * (2 - t)⁻¹) t := by
        have hsub : HasDerivAt (fun τ : ℝ ↦ 2 - τ) (-1) t := by
          simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t)
        have hinv : HasDerivAt (fun τ : ℝ ↦ (2 - τ)⁻¹) (-((2 - t) ^ 2)⁻¹ * -1) t :=
          (hasDerivAt_inv hne).comp t hsub
        convert hinv using 1
        field_simp [hne]
      have hderiv_K : HasDerivAt K (((2 - t)⁻¹ * (2 - t)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) t :=
        hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
          simpa [K] using hderiv_s.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
      convert hderiv_K using 1
      simp only [B_c, R, Q, K, Matrix.mul_one, Matrix.transpose_one, sub_zero, Matrix.mul_smul,
        smul_smul]
  have hδc_deriv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt δcStar (B_c τ *ᵥ uStar τ) τ := fun τ hτ ↦ by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
    have hne : 2 - τ ≠ 0 := by linarith [hτ.1, hτ.2]
    have hderiv_s : HasDerivAt (fun t : ℝ ↦ (2 - t) / 2) (-1 / 2) τ := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 2 - t) (-1) τ := by
        simpa using (hasDerivAt_const τ (2 : ℝ)).fun_sub (hasDerivAt_id τ)
      convert hsub.div_const 2 using 1
    have hderiv_x : HasDerivAt δcStar ((-1 / 2 : ℝ) • δc₀) τ :=
      hasDerivAt_pi.mpr fun i ↦ by simpa [δcStar] using hderiv_s.mul_const (δc₀ i)
    convert hderiv_x using 1
    ext i
    simp only [B_c, uStar, R, K, δcStar, δc₀, modalLQRFeedback_def, Matrix.transpose_one,
      Matrix.one_mul, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, mul_one]
    field_simp [hne]
  have hδc₀ : δcStar 0 = δc₀ := by ext i; simp [δcStar]
  have hint_cost : IntervalIntegrable
      (fun τ ↦ δcStar τ ⬝ᵥ (Q *ᵥ δcStar τ) + uStar τ ⬝ᵥ (R *ᵥ uStar τ)) volume 0 1 := by
    have hcont : ContinuousOn
        (fun τ ↦ δcStar τ ⬝ᵥ (Q *ᵥ δcStar τ) + uStar τ ⬝ᵥ (R *ᵥ uStar τ)) (uIcc 0 1) := by
      have heq : EqOn
          (fun τ ↦ δcStar τ ⬝ᵥ (Q *ᵥ δcStar τ) + uStar τ ⬝ᵥ (R *ᵥ uStar τ))
          (fun _ ↦ (1 / 2 : ℝ)) (uIcc 0 1) := by
        intro τ hτ
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
        have hne : 2 - τ ≠ 0 := by linarith [hτ.1, hτ.2]
        have hu_val : ∀ i : Fin 2, uStar τ i = -((1 : ℝ) / 2) := fun i ↦ by
          simp only [uStar, modalLQRFeedback_def, R, B_c, K, δcStar, δc₀, Matrix.transpose_one,
            Matrix.one_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.neg_apply,
            Pi.smul_apply, smul_eq_mul, mul_one]
          field_simp [hne]
        simp only [Q, R, Matrix.zero_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
          hu_val]
        norm_num
      exact (continuousOn_const (c := (1 / 2 : ℝ))).congr heq
    exact hcont.intervalIntegrable
  have hval := modalLQRCost_eq_value_of_feedback (n := Fin 2) (m := Fin 2)
    Matrix.isSymm_one (Matrix.one_mul 1) hδc₀ hδc_deriv hK hint_cost
  have hval_half : (1 / 2 : ℝ) * (δc₀ ⬝ᵥ (K 0 *ᵥ δc₀)) = 1 / 2 := by
    simp [K, δc₀, dotProduct, Matrix.smul_mulVec]
  have hzero_cost : modalLQRCost S Q R 0 1 (fun _ ↦ δc₀) (fun _ _ ↦ 0) = 1 := by
    simp only [modalLQRCost_def, S, Q, R, δc₀, Matrix.one_mulVec, Matrix.zero_mulVec,
      dotProduct, Fin.sum_univ_two, Pi.zero_apply, mul_zero, add_zero, mul_one,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    norm_num
  refine ⟨hK, hval, hval.trans hval_half, ?_⟩
  rw [hval.trans hval_half, hzero_cost]
  norm_num

end Witness

end ContinuousControl

end Papers.arxiv_2112_02678
