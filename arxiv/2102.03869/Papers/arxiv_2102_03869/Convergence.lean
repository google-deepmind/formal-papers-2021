module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Deleu, Yoshua Bengio, "Structured
   Sparsity Inducing Adaptive Optimizers for Deep Learning", arXiv:2102.03869 (v2),
   https://arxiv.org/abs/2102.03869. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2102_03869.Penalties
public import Papers.arxiv_2102_03869.Subdifferential

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Adaptive Proximal Algorithms and Inexact ProxGen Convergence Analysis

This module formalizes:
1. Algorithms 1 and 2 (`adaptiveLossStep`, `proxGenStep`) and the adaptive deep learning optimizers
   in Table 3 (`\label{tab:optimizers}`: SGD, Momentum, AdaGrad, RMSprop, and Adam), together
   with positive definiteness and spectral lower/upper bounds for diagonal preconditioners and
   exact bridges to `Optimization.AdamParams`, `Optimization.AdamState`, and
   `Optimization.adamStep`.
2. Fréchet subdifferential nonemptiness at every ProxGen iterate
   (`nonempty_frechetSubgradSet_proxGen_iterate`) and the non-asymptotic convergence theorem
   (`inexact_proxgen_convergence_explicit`, `inexact_proxgen_convergence`,
   `inexact_proxgen_convergence_uniform_fin`) for the inexact preconditioned proximal gradient
   method (ProxGen) on non-convex, non-differentiable composite objectives $F(x) = f(x) + h(x)$ on
   $\mathbb{R}^N$.

## Main declarations

- **Algorithms and Table 3 (`\label{tab:optimizers}`) optimizers**: `emaMomentumUpdate`,
  `heavyBallMomentumUpdate`, `adaptiveLossStep`, `proxGenStep`, `proxGenStep_zero_penalty`,
  `sgdPrecond`, `adagradAccum`, `adagradPrecond`, `rmspropAccum`, `rmspropPrecond`,
  `adamBiasCorrMomentum`, `adamPrecond`, `diagonalMatrix_posDef_of_pos`,
  `diagonalMatrix_lower_bound`, `diagonalMatrix_inv_lower_bound`, `adagradPrecond_posDef`,
  `rmspropPrecond_posDef`, `adamPrecond_posDef`, `adamBiasCorrMomentum_eq_adamFirstMomentHat`,
  `adamPrecond_eq_diagonal_adamSecondMomentHat`, `adaptiveLossStep_adam_eq_adamStep_params`.
- **Inexact ProxGen convergence**: `proxGenConstC`, `proxGenConstC₁`, `proxGenConstC₂`,
  `proxGenConstC₃`, `nonempty_frechetSubgradSet_proxGen_iterate`,
  `inexact_proxgen_convergence_explicit`, `inexact_proxgen_convergence`,
  `inexact_proxgen_convergence_uniform_fin`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.03869v2`):
- `\label{alg:minimization-loss}`, `\label{alg:minimization-composite-loss}` (Section 4 &
  Appendix C): `adaptiveLossStep`, `proxGenStep`, `proxGenStep_zero_penalty`.
- `\label{tab:optimizers}` (Appendix C.1, Table 3): `sgdPrecond`, `heavyBallMomentumUpdate`,
  `adagradAccum`, `adagradPrecond`, `rmspropAccum`, `rmspropPrecond`, `adamBiasCorrMomentum`,
  `adamPrecond`, `adamPrecond_posDef`, `adamBiasCorrMomentum_eq_adamFirstMomentHat`,
  `adamPrecond_eq_diagonal_adamSecondMomentHat`, `adaptiveLossStep_adam_eq_adamStep_params`.
- `\label{hyp:proxgen-assumptions}`, `\label{hyp:prox-approximation}` (Section 5): hypotheses of
  `inexact_proxgen_convergence` and `nonempty_frechetSubgradSet_proxGen_iterate`.
- `\label{thm:convergence-analysis}` (Section 5 & Appendix B,
  `\eqref{eq:proof-prox-minimizer}`–`\eqref{eq:proof-convergence-analysis-main-thm}`):
  `inexact_proxgen_convergence_explicit`, `inexact_proxgen_convergence`,
  `inexact_proxgen_convergence_uniform_fin`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2102_03869

/-! ### Algorithms 1 & 2, Table 3 (`\label{tab:optimizers}`), and Diagonal Preconditioners -/

section AlgorithmsAndOptimizers

/-- Exponential moving average momentum update `(1 - ρ) • g + ρ • m_prev`. -/
def emaMomentumUpdate {N : ℕ} (ρ : ℝ) (m_prev g : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (1 - ρ) • g + ρ • m_prev

/-- Definitional unfolding of `emaMomentumUpdate`. -/
lemma emaMomentumUpdate_def {N : ℕ} (ρ : ℝ) (m_prev g : EuclideanSpace ℝ (Fin N)) :
    emaMomentumUpdate ρ m_prev g = (1 - ρ) • g + ρ • m_prev := rfl

/-- Heavy-ball momentum update `μ • m_prev + g`. -/
def heavyBallMomentumUpdate {N : ℕ} (μ : ℝ) (m_prev g : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  μ • m_prev + g

/-- Definitional unfolding of `heavyBallMomentumUpdate`. -/
lemma heavyBallMomentumUpdate_def {N : ℕ} (μ : ℝ) (m_prev g : EuclideanSpace ℝ (Fin N)) :
    heavyBallMomentumUpdate μ m_prev g = μ • m_prev + g := rfl

/-- Standard adaptive gradient descent step `x - α • D⁻¹ m`. -/
noncomputable def adaptiveLossStep {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (α : ℝ)
    (x m : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  x - α • matMulVec D⁻¹ m

/-- Definitional unfolding of `adaptiveLossStep`. -/
lemma adaptiveLossStep_def {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (α : ℝ)
    (x m : EuclideanSpace ℝ (Fin N)) :
    adaptiveLossStep D α x m = x - α • matMulVec D⁻¹ m := rfl

/-- ProxGen composite proximal update `prox_{α h}^D(x - α • D⁻¹ m)`. -/
noncomputable def proxGenStep {N : ℕ} (h : EuclideanSpace ℝ (Fin N) → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (x m : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  weightedProx D α h (x - α • matMulVec D⁻¹ m)

/-- Definitional unfolding of `proxGenStep`. -/
lemma proxGenStep_def {N : ℕ} (h : EuclideanSpace ℝ (Fin N) → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) (x m : EuclideanSpace ℝ (Fin N)) :
    proxGenStep h D α x m = weightedProx D α h (x - α • matMulVec D⁻¹ m) := rfl

/-- When `h ≡ 0` and `D` is positive definite, `proxGenStep` reduces to `adaptiveLossStep`. -/
theorem proxGenStep_zero_penalty {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (α : ℝ) (x m : EuclideanSpace ℝ (Fin N)) :
    proxGenStep (fun _ ↦ 0) D α x m = adaptiveLossStep D α x m := by
  dsimp [proxGenStep, adaptiveLossStep]
  set u := x - α • matMulVec D⁻¹ m
  refine weightedProx_eq_of_eq_singleton ?_
  ext z
  rw [Set.mem_singleton_iff, mem_weightedProxSet_iff, isMinOn_iff]
  simp only [Set.mem_univ, forall_true_left, weightedProxObj_def, mul_zero, add_zero]
  have hquad_eq : ∀ y : EuclideanSpace ℝ (Fin N),
      inner ℝ (y - u) (WithLp.toLp 2 (D *ᵥ WithLp.ofLp (y - u))) =
        ‖matMulVec (posDefSqrt hD) (y - u)‖ ^ 2 := by
    intro y
    rw [← real_inner_self_eq_norm_sq, inner_matMulVec_left, (posDefSqrt_isSymm hD).eq,
      ← matMulVec_mul, posDefSqrt_mul_self hD]
    rfl
  refine ⟨fun hmin ↦ ?_, fun hz y ↦ ?_⟩
  · have hle := hmin u
    rw [hquad_eq z, hquad_eq u, sub_self, matMulVec_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero] at hle
    have hsq0 : ‖matMulVec (posDefSqrt hD) (z - u)‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have hw0 : matMulVec (posDefSqrt hD) (z - u) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hzu : z - u = 0 := by
      calc z - u = matMulVec 1 (z - u) := (matMulVec_one (z - u)).symm
        _ = matMulVec (posDefInvSqrt hD * posDefSqrt hD) (z - u) := by
            rw [posDefInvSqrt_mul_posDefSqrt hD]
        _ = matMulVec (posDefInvSqrt hD) (matMulVec (posDefSqrt hD) (z - u)) :=
            matMulVec_mul _ _ _
        _ = 0 := by rw [hw0, matMulVec_zero]
    exact sub_eq_zero.mp hzu
  · rw [hz, hquad_eq y, hquad_eq u, sub_self, matMulVec_zero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity

/-- SGD / Momentum identity preconditioning matrix `I`. -/
def sgdPrecond (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := 1

/-- AdaGrad second-moment accumulator `v_t = v_{t-1} + g_t^2`. -/
def adagradAccum {N : ℕ} (v_prev : Fin N → ℝ) (g : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ :=
  fun i ↦ v_prev i + (g i) ^ 2

/-- AdaGrad diagonal preconditioning matrix `diag(√v_t + ε)`. -/
noncomputable def adagradPrecond {N : ℕ} (v : Fin N → ℝ) (eps : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (v i) + eps)

/-- RMSprop / Adam exponential moving average of squared gradients `β v_{t-1} + (1 - β) g_t^2`. -/
def rmspropAccum {N : ℕ} (β : ℝ) (v_prev : Fin N → ℝ) (g : EuclideanSpace ℝ (Fin N)) : Fin N → ℝ :=
  fun i ↦ β * v_prev i + (1 - β) * (g i) ^ 2

/-- RMSprop diagonal preconditioning matrix `diag(√(v_t + ε))`. -/
noncomputable def rmspropPrecond {N : ℕ} (v : Fin N → ℝ) (eps : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (v i + eps))

/-- Adam bias-corrected first moment `m̂_t / (1 - β₁^step)`. -/
noncomputable def adamBiasCorrMomentum {N : ℕ} (β₁ : ℝ) (step : ℕ)
    (m_hat : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (1 / (1 - β₁ ^ step)) • m_hat

/-- Adam diagonal preconditioning matrix `diag(√(v_t / (1 - β₂^step)) + ε)`. -/
noncomputable def adamPrecond {N : ℕ} (β₂ : ℝ) (step : ℕ) (v : Fin N → ℝ) (eps : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (v i / (1 - β₂ ^ step)) + eps)

/-- Any diagonal matrix with strictly positive entries is positive definite. -/
theorem diagonalMatrix_posDef_of_pos {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.diagonal_transpose d)) fun x hx ↦ ?_
  have hex : ∃ i, x i ≠ 0 := by
    by_contra! hzero
    exact hx (funext hzero)
  obtain ⟨i₀, hi₀⟩ := hex
  have hdot : star x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = ∑ i, d i * (x i) ^ 2 := by
    change x ⬝ᵥ (Matrix.diagonal d *ᵥ x) = _
    simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  rw [hdot]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- Spectral lower bound `D ⪰ δ I` for a diagonal matrix `D = diag(d)` with `δ ≤ d i`. -/
theorem diagonalMatrix_lower_bound {N : ℕ} {d : Fin N → ℝ} {δ : ℝ} (hδ : ∀ i, δ ≤ d i)
    (v : EuclideanSpace ℝ (Fin N)) :
    δ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (Matrix.diagonal d) v⟫_ℝ := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, matMulVec_apply, Matrix.mulVec_diagonal]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  nlinarith [hδ i, sq_nonneg (v i)]

/-- Inverse of a strictly positive diagonal matrix `Matrix.diagonal d`. -/
lemma diagonalMatrix_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  have hmul : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ (1 : ℝ) :=
      funext fun i ↦ mul_inv_cancel₀ (hd i).ne'
    rw [hdiag, Matrix.diagonal_one]
  have hdet : IsUnit (Matrix.diagonal d).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne')
  have h := congrArg ((Matrix.diagonal d)⁻¹ * ·) hmul
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.mul_one] at h
  exact h.symm

/-- Spectral lower bound `α D⁻¹ ⪰ γ I` for a positive diagonal matrix `D = diag(d)` with
`γ * d i ≤ α`. -/
theorem diagonalMatrix_inv_lower_bound {N : ℕ} {d : Fin N → ℝ} {α γ : ℝ}
    (hd : ∀ i, 0 < d i) (hγ : ∀ i, γ * d i ≤ α)
    (v : EuclideanSpace ℝ (Fin N)) :
    γ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (α • (Matrix.diagonal d)⁻¹) v⟫_ℝ := by
  have hsmul : α • (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ α * (d i)⁻¹) := by
    rw [diagonalMatrix_inv_eq hd]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsmul]
  refine diagonalMatrix_lower_bound (fun i ↦ ?_) v
  exact (le_mul_inv_iff₀ (hd i)).mpr (hγ i)

/-- AdaGrad preconditioner is positive definite and bounded below by `eps • I` for `0 < eps`. -/
theorem adagradPrecond_posDef {N : ℕ} (v : Fin N → ℝ) {eps : ℝ} (heps : 0 < eps) :
    (adagradPrecond v eps).PosDef ∧
      ∀ w : EuclideanSpace ℝ (Fin N), eps * ‖w‖ ^ 2 ≤ ⟪w, matMulVec (adagradPrecond v eps) w⟫_ℝ :=
  ⟨diagonalMatrix_posDef_of_pos fun i ↦ by linarith [Real.sqrt_nonneg (v i)],
   diagonalMatrix_lower_bound fun i ↦ by linarith [Real.sqrt_nonneg (v i)]⟩

/-- RMSprop preconditioner is positive definite and bounded below by `√eps • I` for `0 ≤ v` and
`0 < eps`. -/
theorem rmspropPrecond_posDef {N : ℕ} {v : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i) {eps : ℝ}
    (heps : 0 < eps) :
    (rmspropPrecond v eps).PosDef ∧
      ∀ w : EuclideanSpace ℝ (Fin N),
        Real.sqrt eps * ‖w‖ ^ 2 ≤ ⟪w, matMulVec (rmspropPrecond v eps) w⟫_ℝ :=
  ⟨diagonalMatrix_posDef_of_pos fun i ↦ Real.sqrt_pos.mpr (by linarith [hv i]),
   diagonalMatrix_lower_bound fun i ↦ Real.sqrt_le_sqrt (by linarith [hv i])⟩

/-- Adam preconditioner is positive definite and bounded below by `eps • I` when `0 ≤ β₂ < 1`,
`1 ≤ step`, `0 ≤ v`, and `0 < eps` (with strictly positive denominator `1 - β₂ ^ step > 0` and
nonnegative radicand `v i / (1 - β₂ ^ step) ≥ 0`). -/
theorem adamPrecond_posDef {N : ℕ} {β₂ : ℝ} {step : ℕ} {v : Fin N → ℝ} {eps : ℝ}
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hstep : 1 ≤ step) (hv : ∀ i, 0 ≤ v i) (heps : 0 < eps) :
    (adamPrecond β₂ step v eps).PosDef ∧
      ∀ w : EuclideanSpace ℝ (Fin N),
        eps * ‖w‖ ^ 2 ≤ ⟪w, matMulVec (adamPrecond β₂ step v eps) w⟫_ℝ := by
  have hstep_ne : step ≠ 0 := Nat.pos_iff_ne_zero.mp hstep
  have hden : 0 < 1 - β₂ ^ step := sub_pos.mpr (pow_lt_one₀ hβ₂0 hβ₂1 hstep_ne)
  have hrad : ∀ i, 0 ≤ v i / (1 - β₂ ^ step) := fun i ↦ div_nonneg (hv i) hden.le
  have hsqrt : ∀ i, 0 ≤ Real.sqrt (v i / (1 - β₂ ^ step)) := fun i ↦
    Real.sqrt_zero ▸ Real.sqrt_le_sqrt (hrad i)
  exact ⟨diagonalMatrix_posDef_of_pos fun i ↦ add_pos_of_nonneg_of_pos (hsqrt i) heps,
    diagonalMatrix_lower_bound fun i ↦ le_add_of_nonneg_left (hsqrt i)⟩

/-- `adamBiasCorrMomentum` agrees coordinatewise with the canonical bias-corrected first moment
`Optimization.adamFirstMomentHat`. -/
theorem adamBiasCorrMomentum_eq_adamFirstMomentHat {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) (i : Fin N) :
    adamBiasCorrMomentum cfg.beta1 st.step (WithLp.toLp 2 st.firstMoment) i =
      Optimization.adamFirstMomentHat cfg st i := by
  simp [adamBiasCorrMomentum, Optimization.adamFirstMomentHat_def, div_eq_inv_mul]

/-- `adamPrecond` equals the diagonal matrix of `√v̂ + ε` built from the canonical bias-corrected
second moment `Optimization.adamSecondMomentHat`. -/
theorem adamPrecond_eq_diagonal_adamSecondMomentHat {N : ℕ} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState (Fin N)) :
    adamPrecond cfg.beta2 st.step st.secondMoment cfg.eps =
      Matrix.diagonal (fun i ↦ Real.sqrt (Optimization.adamSecondMomentHat cfg st i) + cfg.eps) :=
  rfl

/-- Under admissible Adam hyperparameters, one step of `adaptiveLossStep` with `adamPrecond` and
`adamBiasCorrMomentum` coincides coordinatewise with the canonical `Optimization.adamStep`
parameter update. -/
theorem adaptiveLossStep_adam_eq_adamStep_params {N : ℕ} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (st : Optimization.AdamState (Fin N))
    (g : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    let st' := Optimization.adamStep cfg st (WithLp.ofLp g)
    adaptiveLossStep (adamPrecond cfg.beta2 st'.step st'.secondMoment cfg.eps) cfg.lr
      (WithLp.toLp 2 st.params)
      (adamBiasCorrMomentum cfg.beta1 st'.step (WithLp.toLp 2 st'.firstMoment)) i =
      st'.params i := by
  intro st'
  have hd : ∀ j : Fin N, 0 < Real.sqrt (Optimization.adamSecondMomentHat cfg st' j) + cfg.eps :=
    fun j ↦ Optimization.sqrt_adamSecondMomentHat_add_eps_pos cfg st' j hcfg.eps_pos
  have hm : (WithLp.ofLp (adamBiasCorrMomentum cfg.beta1 st'.step
      (WithLp.toLp 2 st'.firstMoment))) i = Optimization.adamFirstMomentHat cfg st' i :=
    adamBiasCorrMomentum_eq_adamFirstMomentHat cfg st' i
  have hmat : matMulVec (adamPrecond cfg.beta2 st'.step st'.secondMoment cfg.eps)⁻¹
      (adamBiasCorrMomentum cfg.beta1 st'.step (WithLp.toLp 2 st'.firstMoment)) i =
      Optimization.adamFirstMomentHat cfg st' i /
        (Real.sqrt (Optimization.adamSecondMomentHat cfg st' i) + cfg.eps) := by
    rw [adamPrecond_eq_diagonal_adamSecondMomentHat cfg st', diagonalMatrix_inv_eq hd,
      matMulVec_apply, Matrix.mulVec_diagonal, hm, inv_mul_eq_div]
  change st.params i - cfg.lr * matMulVec _ _ i = st'.params i
  rw [hmat, ← Optimization.adamStep_params_eq_hat cfg st (WithLp.ofLp g) i]

end AlgorithmsAndOptimizers

/-! ### Non-Asymptotic Convergence of Inexact ProxGen -/

section ConvergenceAnalysis

/-- Auxiliary constant $C = \frac{3(2 + 1/\gamma^2 + 3L + 4L^2)}{\delta/(2\alpha_0) - L}$ in the
inexact ProxGen convergence analysis. -/
noncomputable def proxGenConstC (L δ γ α₀ : ℝ) : ℝ :=
  3 * (2 + 1 / γ ^ 2 + 3 * L + 4 * L ^ 2) / (δ / (2 * α₀) - L)

/-- Definitional unfolding of `proxGenConstC`. -/
lemma proxGenConstC_def (L δ γ α₀ : ℝ) :
    proxGenConstC L δ γ α₀ =
      3 * (2 + 1 / γ ^ 2 + 3 * L + 4 * L ^ 2) / (δ / (2 * α₀) - L) := rfl

/-- Evaluation formula for `proxGenConstC`. -/
@[simp, grind =] lemma proxGenConstC_apply (L δ γ α₀ : ℝ) :
    proxGenConstC L δ γ α₀ =
      3 * (2 + 1 / γ ^ 2 + 3 * L + 4 * L ^ 2) / (δ / (2 * α₀) - L) := rfl

/-- Constant $C_1 = 4(12 + 3/L + C/(2L))$ weighting the stochastic gradient variance sum. -/
noncomputable def proxGenConstC₁ (L δ γ α₀ : ℝ) : ℝ :=
  4 * (12 + 3 / L + proxGenConstC L δ γ α₀ / (2 * L))

/-- Definitional unfolding of `proxGenConstC₁`. -/
lemma proxGenConstC₁_def (L δ γ α₀ : ℝ) :
    proxGenConstC₁ L δ γ α₀ =
      4 * (12 + 3 / L + proxGenConstC L δ γ α₀ / (2 * L)) := rfl

/-- Evaluation formula for `proxGenConstC₁`. -/
@[simp, grind =] lemma proxGenConstC₁_apply (L δ γ α₀ : ℝ) :
    proxGenConstC₁ L δ γ α₀ =
      4 * (12 + 3 / L + proxGenConstC L δ γ α₀ / (2 * L)) := rfl

/-- Constant $C_2 = 4C$ weighting the initial objective gap $\Delta$. -/
noncomputable def proxGenConstC₂ (L δ γ α₀ : ℝ) : ℝ :=
  4 * proxGenConstC L δ γ α₀

/-- Definitional unfolding of `proxGenConstC₂`. -/
lemma proxGenConstC₂_def (L δ γ α₀ : ℝ) :
    proxGenConstC₂ L δ γ α₀ = 4 * proxGenConstC L δ γ α₀ := rfl

/-- Evaluation formula for `proxGenConstC₂`. -/
@[simp, grind =] lemma proxGenConstC₂_apply (L δ γ α₀ : ℝ) :
    proxGenConstC₂ L δ γ α₀ = 4 * proxGenConstC L δ γ α₀ := rfl

/-- Constant $C_3$ capturing the momentum decay and proximal approximation error terms. -/
noncomputable def proxGenConstC₃ (L L' δ γ α₀ D_bound G ρ₀ μ K : ℝ) : ℝ :=
  4 * (2 * proxGenConstC L δ γ α₀ + 12) * ρ₀ * (D_bound + Real.sqrt K) * G / (1 - μ) +
    96 * ρ₀ ^ 2 * G ^ 2 / (1 - μ ^ 2) +
    K * (2 * proxGenConstC L δ γ α₀ * (L + L' + proxGenConstC L δ γ α₀) + 2 * (L + L') ^ 2) + 1

/-- Definitional unfolding of `proxGenConstC₃`. -/
lemma proxGenConstC₃_def (L L' δ γ α₀ D_bound G ρ₀ μ K : ℝ) :
    proxGenConstC₃ L L' δ γ α₀ D_bound G ρ₀ μ K =
      4 * (2 * proxGenConstC L δ γ α₀ + 12) * ρ₀ * (D_bound + Real.sqrt K) * G / (1 - μ) +
        96 * ρ₀ ^ 2 * G ^ 2 / (1 - μ ^ 2) +
        K * (2 * proxGenConstC L δ γ α₀ * (L + L' + proxGenConstC L δ γ α₀) +
          2 * (L + L') ^ 2) + 1 := rfl

/-- Evaluation formula for `proxGenConstC₃`. -/
@[simp, grind =] lemma proxGenConstC₃_apply (L L' δ γ α₀ D_bound G ρ₀ μ K : ℝ) :
    proxGenConstC₃ L L' δ γ α₀ D_bound G ρ₀ μ K =
      4 * (2 * proxGenConstC L δ γ α₀ + 12) * ρ₀ * (D_bound + Real.sqrt K) * G / (1 - μ) +
        96 * ρ₀ ^ 2 * G ^ 2 / (1 - μ ^ 2) +
        K * (2 * proxGenConstC L δ γ α₀ * (L + L' + proxGenConstC L δ γ α₀) +
          2 * (L + L') ^ 2) + 1 := rfl

private lemma step_denom_pos {L δ α₀ : ℝ} (hL : 0 < L) (hα₀_pos : 0 < α₀)
    (hα₀ : α₀ < δ / (2 * L)) : 0 < δ / (2 * α₀) - L := by
  have h1 : α₀ * (2 * L) < δ := (lt_div_iff₀ (by positivity)).mp hα₀
  have h2 : L < δ / (2 * α₀) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- Positivity of `proxGenConstC`. -/
lemma proxGenConstC_pos {L δ γ α₀ : ℝ} (hL : 0 < L) (hγ : 0 < γ)
    (hα₀_pos : 0 < α₀) (hα₀ : α₀ < δ / (2 * L)) :
    0 < proxGenConstC L δ γ α₀ := by
  rw [proxGenConstC_def]
  have hdenom := step_denom_pos hL hα₀_pos hα₀
  have hnum : 0 < 3 * (2 + 1 / γ ^ 2 + 3 * L + 4 * L ^ 2) := by positivity
  exact div_pos hnum hdenom

/-- Positivity of `proxGenConstC₁`. -/
lemma proxGenConstC₁_pos {L δ γ α₀ : ℝ} (hL : 0 < L) (hγ : 0 < γ)
    (hα₀_pos : 0 < α₀) (hα₀ : α₀ < δ / (2 * L)) :
    0 < proxGenConstC₁ L δ γ α₀ := by
  rw [proxGenConstC₁_def]
  have hC := proxGenConstC_pos hL hγ hα₀_pos hα₀
  positivity

/-- Positivity of `proxGenConstC₂`. -/
lemma proxGenConstC₂_pos {L δ γ α₀ : ℝ} (hL : 0 < L) (hγ : 0 < γ)
    (hα₀_pos : 0 < α₀) (hα₀ : α₀ < δ / (2 * L)) :
    0 < proxGenConstC₂ L δ γ α₀ := by
  rw [proxGenConstC₂_def]
  have hC := proxGenConstC_pos hL hγ hα₀_pos hα₀
  positivity

/-- Positivity of `proxGenConstC₃`. -/
lemma proxGenConstC₃_pos {L L' δ γ α₀ D_bound G ρ₀ μ K : ℝ}
    (hL : 0 < L) (hL' : 0 ≤ L') (hγ : 0 < γ) (hα₀_pos : 0 < α₀) (hα₀ : α₀ < δ / (2 * L))
    (hD : 0 ≤ D_bound) (hG : 0 ≤ G) (hρ₀ : 0 ≤ ρ₀) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hK : 0 ≤ K) :
    0 < proxGenConstC₃ L L' δ γ α₀ D_bound G ρ₀ μ K := by
  rw [proxGenConstC₃_def]
  have hC := proxGenConstC_pos hL hγ hα₀_pos hα₀
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
  have h1μ2 : 0 < 1 - μ ^ 2 := by nlinarith
  have hsqrt : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have ht1 : 0 ≤ 4 * (2 * proxGenConstC L δ γ α₀ + 12) * ρ₀ *
      (D_bound + Real.sqrt K) * G / (1 - μ) :=
    div_nonneg (by positivity) h1μ.le
  have ht2 : 0 ≤ 96 * ρ₀ ^ 2 * G ^ 2 / (1 - μ ^ 2) := div_nonneg (by positivity) h1μ2.le
  have ht3 : 0 ≤ K * (2 * proxGenConstC L δ γ α₀ * (L + L' + proxGenConstC L δ γ α₀) +
      2 * (L + L') ^ 2) := by positivity
  linarith

private lemma momentum_norm_le {N : ℕ} {g m : ℕ → EuclideanSpace ℝ (Fin N)}
    {G ρ₀ μ : ℝ} (hG : 0 ≤ G) (hg : ∀ t, ‖g t‖ ≤ G)
    (hρ₀0 : 0 ≤ ρ₀) (hρ₀1 : ρ₀ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hm₀ : m 0 = (1 - ρ₀) • g 0)
    (hm_rec : ∀ t, m (t + 1) = (1 - ρ₀ * μ ^ (t + 1)) • g (t + 1) + (ρ₀ * μ ^ (t + 1)) • m t) :
    ∀ t, ‖m t‖ ≤ G := by
  intro t
  induction t with
  | zero =>
    rw [hm₀, norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (1 - ρ₀) * ‖g 0‖ ≤ (1 - ρ₀) * G := mul_le_mul_of_nonneg_left (hg 0) (by linarith)
      _ ≤ 1 * G := mul_le_mul_of_nonneg_right (by linarith) hG
      _ = G := one_mul G
  | succ t ih =>
    rw [hm_rec t]
    set r : ℝ := ρ₀ * μ ^ (t + 1)
    have hμ_pow : μ ^ (t + 1) ≤ 1 := pow_le_one₀ hμ0 hμ1.le
    have hr0 : 0 ≤ r := mul_nonneg hρ₀0 (pow_nonneg hμ0 _)
    have hr1 : r ≤ ρ₀ := by
      calc ρ₀ * μ ^ (t + 1) ≤ ρ₀ * 1 := mul_le_mul_of_nonneg_left hμ_pow hρ₀0
        _ = ρ₀ := mul_one ρ₀
    have h1r : 0 ≤ 1 - r := by linarith
    calc ‖(1 - r) • g (t + 1) + r • m t‖
        ≤ ‖(1 - r) • g (t + 1)‖ + ‖r • m t‖ := norm_add_le _ _
      _ = (1 - r) * ‖g (t + 1)‖ + r * ‖m t‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1r, Real.norm_of_nonneg hr0]
      _ ≤ (1 - r) * G + r * G :=
          add_le_add (mul_le_mul_of_nonneg_left (hg (t + 1)) h1r)
            (mul_le_mul_of_nonneg_left ih hr0)
      _ = G := by ring

private lemma step_dist_bounds {N : ℕ} {h : EuclideanSpace ℝ (Fin N) → ℝ}
    {x xStar : ℕ → EuclideanSpace ℝ (Fin N)}
    {ε : ℕ → ℝ} {D_bound K L' : ℝ}
    (hx_step : ∀ t, ‖x (t + 1) - x t‖ ≤ D_bound)
    (hε_nonneg : ∀ t, 0 ≤ ε (t + 1))
    (hε_sum : Summable (fun t ↦ ε (t + 1) ^ 2)) (hε_le : ∑' t, ε (t + 1) ^ 2 ≤ K)
    (h_approx : ∀ t, (x (t + 1) = xStar t ∧ ε (t + 1) = 0) ∨
      (‖x (t + 1) - xStar t‖ ≤ ε (t + 1) ∧
        ∃ (U : Set (EuclideanSpace ℝ (Fin N)))
          (gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
          IsOpen U ∧ Metric.closedBall (xStar t) (ε (t + 1)) ⊆ U ∧
            (∀ z ∈ U, HasGradientAt h (gh z) z) ∧
            (∀ u ∈ Metric.closedBall (xStar t) (ε (t + 1)),
              ∀ v ∈ Metric.closedBall (xStar t) (ε (t + 1)), ‖gh u - gh v‖ ≤ L' * ‖u - v‖)))
    (t : ℕ) :
    ‖x (t + 1) - xStar t‖ ≤ ε (t + 1) ∧ ‖xStar t - x t‖ ≤ D_bound + Real.sqrt K := by
  have h1 : ‖x (t + 1) - xStar t‖ ≤ ε (t + 1) := by
    rcases h_approx t with ⟨h_eq, h0⟩ | ⟨hle, _⟩
    · simp [h_eq, h0]
    · exact hle
  have hε_sq : ε (t + 1) ^ 2 ≤ K :=
    (hε_sum.le_tsum t fun s _ ↦ sq_nonneg (ε (s + 1))).trans hε_le
  have hε_sqrt : ε (t + 1) ≤ Real.sqrt K := by
    rw [← Real.sqrt_sq (hε_nonneg t)]
    exact Real.sqrt_le_sqrt hε_sq
  have h2 : ‖xStar t - x t‖ ≤ D_bound + Real.sqrt K := by
    have htri : ‖xStar t - x t‖ ≤ ‖x (t + 1) - x t‖ + ‖x (t + 1) - xStar t‖ := by
      calc ‖xStar t - x t‖ = ‖(x (t + 1) - x t) - (x (t + 1) - xStar t)‖ := by congr 1; abel
        _ ≤ ‖x (t + 1) - x t‖ + ‖x (t + 1) - xStar t‖ := norm_sub_le _ _
    linarith [hx_step t]
  exact ⟨h1, h2⟩

private lemma inner_momentum_sub_grad_le {N : ℕ}
    {x g m xStar : ℕ → EuclideanSpace ℝ (Fin N)}
    (gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {L D_bound G ρ₀ μ K : ℝ} (hL : 0 < L)
    (hm_bound : ∀ t, ‖m t‖ ≤ G) (hg_bound : ∀ t, ‖g t‖ ≤ G)
    (hρ₀0 : 0 ≤ ρ₀) (hμ0 : 0 ≤ μ)
    (hm₀ : m 0 = (1 - ρ₀) • g 0)
    (hm_rec : ∀ t, m (t + 1) = (1 - ρ₀ * μ ^ (t + 1)) • g (t + 1) + (ρ₀ * μ ^ (t + 1)) • m t)
    (hstep : ∀ t, ‖xStar t - x t‖ ≤ D_bound + Real.sqrt K)
    (hDD : 0 ≤ D_bound + Real.sqrt K) (hG : 0 ≤ G) (t : ℕ) :
    |⟪m t - gf (x t), xStar t - x t⟫_ℝ| ≤
      (1 / (2 * L)) * ‖g t - gf (x t)‖ ^ 2 + (L / 2) * ‖xStar t - x t‖ ^ 2 +
        2 * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G := by
  let d := xStar t - x t
  have hyoung := abs_real_inner_le_young hL (g t - gf (x t)) d
  cases t with
  | zero =>
    have hsplit : m 0 - gf (x 0) = (g 0 - gf (x 0)) - ρ₀ • g 0 := by
      rw [hm₀, sub_smul, one_smul]; abel
    have htri : |⟪m 0 - gf (x 0), d⟫_ℝ| ≤ |⟪g 0 - gf (x 0), d⟫_ℝ| + |⟪ρ₀ • g 0, d⟫_ℝ| := by
      rw [hsplit, inner_sub_left]; exact abs_sub _ _
    have h2 : |⟪ρ₀ • g 0, d⟫_ℝ| ≤ 2 * (ρ₀ * μ ^ 0) * (D_bound + Real.sqrt K) * G := by
      rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg hρ₀0, pow_zero, mul_one]
      have hcs : |⟪g 0, d⟫_ℝ| ≤ ‖g 0‖ * ‖d‖ := abs_real_inner_le_norm _ _
      have hprod : ‖g 0‖ * ‖d‖ ≤ G * (D_bound + Real.sqrt K) :=
        mul_le_mul (hg_bound 0) (hstep 0) (norm_nonneg _) hG
      have h1 : ρ₀ * |⟪g 0, d⟫_ℝ| ≤ ρ₀ * (G * (D_bound + Real.sqrt K)) :=
        mul_le_mul_of_nonneg_left (hcs.trans hprod) hρ₀0
      have hnonneg : 0 ≤ ρ₀ * (D_bound + Real.sqrt K) * G := by positivity
      linarith
    linarith
  | succ s =>
    set r : ℝ := ρ₀ * μ ^ (s + 1)
    have hr0 : 0 ≤ r := mul_nonneg hρ₀0 (pow_nonneg hμ0 _)
    have hsplit : m (s + 1) - gf (x (s + 1)) =
        (g (s + 1) - gf (x (s + 1))) - r • g (s + 1) + r • m s := by
      rw [hm_rec s, sub_smul, one_smul]; abel
    have htri : |⟪m (s + 1) - gf (x (s + 1)), d⟫_ℝ| ≤
        |⟪g (s + 1) - gf (x (s + 1)), d⟫_ℝ| + |⟪r • g (s + 1), d⟫_ℝ| + |⟪r • m s, d⟫_ℝ| := by
      rw [hsplit, inner_add_left, inner_sub_left]
      linarith [abs_add_le (⟪g (s + 1) - gf (x (s + 1)), d⟫_ℝ - ⟪r • g (s + 1), d⟫_ℝ)
          ⟪r • m s, d⟫_ℝ,
        abs_sub ⟪g (s + 1) - gf (x (s + 1)), d⟫_ℝ ⟪r • g (s + 1), d⟫_ℝ]
    have h2 : |⟪r • g (s + 1), d⟫_ℝ| ≤ r * (D_bound + Real.sqrt K) * G := by
      rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg hr0]
      calc r * |⟪g (s + 1), d⟫_ℝ| ≤ r * (‖g (s + 1)‖ * ‖d‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hr0
        _ ≤ r * (G * (D_bound + Real.sqrt K)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hg_bound (s + 1)) (hstep (s + 1))
              (norm_nonneg _) hG) hr0
        _ = r * (D_bound + Real.sqrt K) * G := by ring
    have h3 : |⟪r • m s, d⟫_ℝ| ≤ r * (D_bound + Real.sqrt K) * G := by
      rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg hr0]
      calc r * |⟪m s, d⟫_ℝ| ≤ r * (‖m s‖ * ‖d‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hr0
        _ ≤ r * (G * (D_bound + Real.sqrt K)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hm_bound s) (hstep (s + 1))
              (norm_nonneg _) hG) hr0
        _ = r * (D_bound + Real.sqrt K) * G := by ring
    linarith

private lemma norm_momentum_sub_grad_star_sq_le {N : ℕ}
    {x g m xStar : ℕ → EuclideanSpace ℝ (Fin N)}
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {L G ρ₀ μ : ℝ}
    (hf_lip : ∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    (hm_bound : ∀ t, ‖m t‖ ≤ G) (hg_bound : ∀ t, ‖g t‖ ≤ G)
    (hρ₀0 : 0 ≤ ρ₀) (hμ0 : 0 ≤ μ)
    (hm₀ : m 0 = (1 - ρ₀) • g 0)
    (hm_rec : ∀ t, m (t + 1) = (1 - ρ₀ * μ ^ (t + 1)) • g (t + 1) + (ρ₀ * μ ^ (t + 1)) • m t)
    (t : ℕ) :
    ‖m t - gf (xStar t)‖ ^ 2 ≤
      4 * (‖g t - gf (x t)‖ ^ 2 + L ^ 2 * ‖xStar t - x t‖ ^ 2 + 2 * (ρ₀ * μ ^ t) ^ 2 * G ^ 2) := by
  have hlip : ‖gf (x t) - gf (xStar t)‖ ^ 2 ≤ L ^ 2 * ‖xStar t - x t‖ ^ 2 := by
    have h1 : ‖gf (x t) - gf (xStar t)‖ ≤ L * ‖xStar t - x t‖ := by
      rw [norm_sub_rev (xStar t) (x t)]; exact hf_lip (x t) (xStar t)
    calc ‖gf (x t) - gf (xStar t)‖ ^ 2
        ≤ (L * ‖xStar t - x t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = L ^ 2 * ‖xStar t - x t‖ ^ 2 := by ring
  cases t with
  | zero =>
    have hsplit : m 0 - gf (xStar 0) =
        (g 0 - gf (x 0)) + (gf (x 0) - gf (xStar 0)) + (-ρ₀ • g 0) + 0 := by
      rw [hm₀, sub_smul, one_smul, neg_smul]; abel
    have hfour := norm_add_four_sq_le
      (g 0 - gf (x 0)) (gf (x 0) - gf (xStar 0)) (-ρ₀ • g 0) 0
    rw [← hsplit, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hfour
    have hg0 : ‖-ρ₀ • g 0‖ ^ 2 ≤ (ρ₀ * μ ^ 0) ^ 2 * G ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hρ₀0, pow_zero, mul_one]
      calc (ρ₀ * ‖g 0‖) ^ 2 ≤ (ρ₀ * G) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hg_bound 0) hρ₀0) 2
        _ = ρ₀ ^ 2 * G ^ 2 := by ring
    have hnonneg : 0 ≤ (ρ₀ * μ ^ 0) ^ 2 * G ^ 2 := by positivity
    linarith
  | succ s =>
    set r : ℝ := ρ₀ * μ ^ (s + 1)
    have hr0 : 0 ≤ r := mul_nonneg hρ₀0 (pow_nonneg hμ0 _)
    have hsplit : m (s + 1) - gf (xStar (s + 1)) =
        (g (s + 1) - gf (x (s + 1))) + (gf (x (s + 1)) - gf (xStar (s + 1))) +
          (-r • g (s + 1)) + r • m s := by
      rw [hm_rec s, sub_smul, one_smul, neg_smul]; abel
    have hfour := norm_add_four_sq_le
      (g (s + 1) - gf (x (s + 1))) (gf (x (s + 1)) - gf (xStar (s + 1)))
      (-r • g (s + 1)) (r • m s)
    rw [← hsplit] at hfour
    have h3 : ‖-r • g (s + 1)‖ ^ 2 ≤ r ^ 2 * G ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr0]
      calc (r * ‖g (s + 1)‖) ^ 2 ≤ (r * G) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hg_bound (s + 1)) hr0) 2
        _ = r ^ 2 * G ^ 2 := by ring
    have h4 : ‖r • m s‖ ^ 2 ≤ r ^ 2 * G ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hr0]
      calc (r * ‖m s‖) ^ 2 ≤ (r * G) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hm_bound s) hr0) 2
        _ = r ^ 2 * G ^ 2 := by ring
    linarith

private lemma prox_step_norm_sq_bound {N : ℕ}
    {f h : EuclideanSpace ℝ (Fin N) → ℝ}
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x g m xStar : ℕ → EuclideanSpace ℝ (Fin N)}
    {D : ℕ → Matrix (Fin N) (Fin N) ℝ} {α ε : ℕ → ℝ}
    {L L' δ γ D_bound G ρ₀ μ K : ℝ}
    (hL : 0 < L) (hL' : 0 ≤ L') (hf_grad : ∀ z, HasGradientAt f (gf z) z)
    (hf_lip : ∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h))
    (hδ : 0 < δ) (hγ : 0 < γ)
    (hD_posDef : ∀ t, (D t).PosDef)
    (hD_lower : ∀ t v, δ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (D t) v⟫_ℝ)
    (hα_pos : ∀ t, 0 < α t) (hα_anti : Antitone α) (hα₀ : α 0 < δ / (2 * L))
    (hxStar : ∀ t, xStar t = weightedProx (D t) (α t) h (x t - α t • matMulVec (D t)⁻¹ (m t)))
    (h_approx : ∀ t, (x (t + 1) = xStar t ∧ ε (t + 1) = 0) ∨
      (‖x (t + 1) - xStar t‖ ≤ ε (t + 1) ∧
        ∃ (U : Set (EuclideanSpace ℝ (Fin N)))
          (gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
          IsOpen U ∧ Metric.closedBall (xStar t) (ε (t + 1)) ⊆ U ∧
            (∀ z ∈ U, HasGradientAt h (gh z) z) ∧
            (∀ u ∈ Metric.closedBall (xStar t) (ε (t + 1)),
              ∀ v ∈ Metric.closedBall (xStar t) (ε (t + 1)), ‖gh u - gh v‖ ≤ L' * ‖u - v‖)))
    (hinner_m : ∀ t, |⟪m t - gf (x t), xStar t - x t⟫_ℝ| ≤
      (1 / (2 * L)) * ‖g t - gf (x t)‖ ^ 2 + (L / 2) * ‖xStar t - x t‖ ^ 2 +
        2 * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G)
    (t : ℕ) :
    (δ / (2 * α 0) - L) * ‖xStar t - x t‖ ^ 2 ≤
      (f (x t) + h (x t)) - (f (x (t + 1)) + h (x (t + 1))) +
        (1 / (2 * L)) * ‖g t - gf (x t)‖ ^ 2 +
        2 * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G +
        (1 / (2 * proxGenConstC L δ γ (α 0))) *
          Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (xStar t)) ^ 2 +
        ((L + L' + proxGenConstC L δ γ (α 0)) / 2) * ε (t + 1) ^ 2 := by
  let C := proxGenConstC L δ γ (α 0)
  have hC : 0 < C := proxGenConstC_pos hL hγ (hα_pos 0) hα₀
  have hquad_low := scaled_quad_lower_bound hδ (hα_pos t) (hα_anti (Nat.zero_le t))
    (hD_lower t) (xStar t - x t)
  have ⟨hprox_dec, _⟩ := weightedProx_shift_spec (hD_posDef t) (hα_pos t) hh_cont hh_bdd
    (hf_grad (xStar t)) (hxStar t)
  have hf_step1 := descent_lemma_univ hf_grad hf_lip (x t) (xStar t)
  have hm_abs := hinner_m t
  have hm_le : -⟪m t - gf (x t), xStar t - x t⟫_ℝ ≤
      (1 / (2 * L)) * ‖g t - gf (x t)‖ ^ 2 + (L / 2) * ‖xStar t - x t‖ ^ 2 +
        2 * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G :=
    (neg_le_abs _).trans hm_abs
  rcases h_approx t with ⟨hx_eq, hε0⟩ | ⟨hx_ball, U, gh, _hU_open, hball_U, hgh_grad, hgh_lip⟩
  · have hF_eq : f (x (t + 1)) + h (x (t + 1)) = f (xStar t) + h (xStar t) := by rw [hx_eq]
    have hd_nonneg : 0 ≤ (1 / (2 * C)) *
        Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (xStar t)) ^ 2 := by positivity
    rw [hF_eq, hε0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    rw [inner_sub_left] at hm_le
    linarith
  · have hxStar_mem : xStar t ∈ Metric.closedBall (xStar t) (ε (t + 1)) :=
      Metric.mem_closedBall_self ((norm_nonneg (x (t + 1) - xStar t)).trans hx_ball)
    have hxNext_mem : x (t + 1) ∈ Metric.closedBall (xStar t) (ε (t + 1)) := by
      rwa [Metric.mem_closedBall, dist_eq_norm]
    have hh_step2 := descent_lemma_closedBall hball_U hgh_grad hgh_lip
      hxStar_mem hxNext_mem
    have hf_step2 := descent_lemma_univ hf_grad hf_lip (xStar t) (x (t + 1))
    have hF_grad : HasGradientAt (fun z ↦ f z + h z) (gf (xStar t) + gh (xStar t)) (xStar t) :=
      hasGradientAt_add (hf_grad (xStar t)) (hgh_grad (xStar t) (hball_U hxStar_mem))
    have hdist_eq : Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (xStar t)) =
        ‖gf (xStar t) + gh (xStar t)‖ :=
      infDist_zero_frechetSubgradSet_of_hasGradientAt hF_grad
    have hyoungF := real_inner_le_young hC (gf (xStar t) + gh (xStar t)) (x (t + 1) - xStar t)
    rw [← hdist_eq] at hyoungF
    have hnorm_sq : ‖x (t + 1) - xStar t‖ ^ 2 ≤ ε (t + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx_ball 2
    have hcoeff_nonneg : 0 ≤ (L + L' + C) / 2 := by positivity
    have heps_term : ((L + L' + C) / 2) * ‖x (t + 1) - xStar t‖ ^ 2 ≤
        ((L + L' + C) / 2) * ε (t + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm_sq hcoeff_nonneg
    rw [inner_sub_left] at hm_le
    rw [inner_add_left] at hyoungF
    linarith

private lemma subgrad_dist_star_sq_bound {N : ℕ}
    {f h : EuclideanSpace ℝ (Fin N) → ℝ}
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x g m xStar : ℕ → EuclideanSpace ℝ (Fin N)}
    {D : ℕ → Matrix (Fin N) (Fin N) ℝ} {α ε : ℕ → ℝ}
    {L L' δ γ D_bound G ρ₀ μ K : ℝ}
    (hL : 0 < L) (hf_grad : ∀ z, HasGradientAt f (gf z) z)
    (hf_lip : ∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h))
    (hγ : 0 < γ)
    (hD_posDef : ∀ t, (D t).PosDef)
    (hD_upper : ∀ t v, γ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (α t • (D t)⁻¹) v⟫_ℝ)
    (hα_pos : ∀ t, 0 < α t) (hα₀ : α 0 < δ / (2 * L))
    (hxStar : ∀ t, xStar t = weightedProx (D t) (α t) h (x t - α t • matMulVec (D t)⁻¹ (m t)))
    (hinner_m : ∀ t, |⟪m t - gf (x t), xStar t - x t⟫_ℝ| ≤
      (1 / (2 * L)) * ‖g t - gf (x t)‖ ^ 2 + (L / 2) * ‖xStar t - x t‖ ^ 2 +
        2 * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G)
    (hm_diff_sq : ∀ t, ‖m t - gf (xStar t)‖ ^ 2 ≤
      4 * (‖g t - gf (x t)‖ ^ 2 + L ^ 2 * ‖xStar t - x t‖ ^ 2 + 2 * (ρ₀ * μ ^ t) ^ 2 * G ^ 2))
    (hstep_bound : ∀ t, (δ / (2 * α 0) - L) * ‖xStar t - x t‖ ^ 2 ≤
      (f (x t) + h (x t)) - (f (x (t + 1)) + h (x (t + 1))) +
        (1 / (2 * L)) * ‖g t - gf (x t)‖ ^ 2 +
        2 * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G +
        (1 / (2 * proxGenConstC L δ γ (α 0))) *
          Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (xStar t)) ^ 2 +
        ((L + L' + proxGenConstC L δ γ (α 0)) / 2) * ε (t + 1) ^ 2)
    (t : ℕ) :
    (1 / 2 : ℝ) * Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (xStar t)) ^ 2 ≤
      proxGenConstC L δ γ (α 0) * ((f (x t) + h (x t)) - (f (x (t + 1)) + h (x (t + 1)))) +
        (12 + 3 / L + proxGenConstC L δ γ (α 0) / (2 * L)) * ‖g t - gf (x t)‖ ^ 2 +
        (2 * proxGenConstC L δ γ (α 0) + 12) * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G +
        24 * (ρ₀ * μ ^ t) ^ 2 * G ^ 2 +
        (proxGenConstC L δ γ (α 0) * (L + L' + proxGenConstC L δ γ (α 0)) / 2) * ε (t + 1) ^ 2 := by
  let C := proxGenConstC L δ γ (α 0)
  have hC : 0 < C := proxGenConstC_pos hL hγ (hα_pos 0) hα₀
  have hdenom : 0 < δ / (2 * α 0) - L := step_denom_pos hL (hα_pos 0) hα₀
  have ⟨_, hvStar⟩ := weightedProx_shift_spec (hD_posDef t) (hα_pos t) hh_cont hh_bdd
    (hf_grad (xStar t)) (hxStar t)
  set vStar := gf (xStar t) - m t - (1 / α t) • matMulVec (D t) (xStar t - x t)
  set dStar := Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (xStar t))
  have hd_le : dStar ≤ ‖vStar‖ := by
    simpa [dStar, dist_zero_left] using
      Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ (Fin N))) hvStar
  have hd_sq : dStar ^ 2 ≤ ‖vStar‖ ^ 2 :=
    pow_le_pow_left₀ Metric.infDist_nonneg hd_le 2
  have hv_split : -vStar =
      ((m t - gf (xStar t)) + (xStar t - x t)) +
        ((1 / α t) • matMulVec (D t) (xStar t - x t)) + (-(xStar t - x t)) := by
    dsimp [vStar]; abel
  have hthree := norm_add_three_sq_le
    ((m t - gf (xStar t)) + (xStar t - x t))
    ((1 / α t) • matMulVec (D t) (xStar t - x t))
    (-(xStar t - x t))
  rw [← hv_split, norm_neg, norm_neg] at hthree
  have hinv_norm := inv_precond_norm_le (hD_posDef t) (hα_pos t) hγ (hD_upper t) (xStar t - x t)
  have hinv_sq : ‖(1 / α t) • matMulVec (D t) (xStar t - x t)‖ ^ 2 ≤
      (1 / γ ^ 2) * ‖xStar t - x t‖ ^ 2 := by
    calc ‖(1 / α t) • matMulVec (D t) (xStar t - x t)‖ ^ 2
        ≤ ((1 / γ) * ‖xStar t - x t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hinv_norm 2
      _ = (1 / γ ^ 2) * ‖xStar t - x t‖ ^ 2 := by ring
  have hu1_sq : ‖(m t - gf (xStar t)) + (xStar t - x t)‖ ^ 2 =
      ‖m t - gf (xStar t)‖ ^ 2 + 2 * ⟪m t - gf (xStar t), xStar t - x t⟫_ℝ +
        ‖xStar t - x t‖ ^ 2 := norm_add_sq_real _ _
  have hinner_star : ⟪m t - gf (xStar t), xStar t - x t⟫_ℝ ≤
      (1 / (2 * L)) * ‖g t - gf (x t)‖ ^ 2 + (3 * L / 2) * ‖xStar t - x t‖ ^ 2 +
        2 * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G := by
    have hsplit : ⟪m t - gf (xStar t), xStar t - x t⟫_ℝ =
        ⟪m t - gf (x t), xStar t - x t⟫_ℝ + ⟪gf (x t) - gf (xStar t), xStar t - x t⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    have h1 : ⟪m t - gf (x t), xStar t - x t⟫_ℝ ≤ |⟪m t - gf (x t), xStar t - x t⟫_ℝ| :=
      le_abs_self _
    have h2 : ⟪gf (x t) - gf (xStar t), xStar t - x t⟫_ℝ ≤ L * ‖xStar t - x t‖ ^ 2 := by
      have hlip : ‖gf (x t) - gf (xStar t)‖ ≤ L * ‖xStar t - x t‖ := by
        rw [norm_sub_rev (xStar t) (x t)]; exact hf_lip (x t) (xStar t)
      calc ⟪gf (x t) - gf (xStar t), xStar t - x t⟫_ℝ
          ≤ ‖gf (x t) - gf (xStar t)‖ * ‖xStar t - x t‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖xStar t - x t‖) * ‖xStar t - x t‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = L * ‖xStar t - x t‖ ^ 2 := by ring
    linarith [hinner_m t]
  have hm_sq := hm_diff_sq t
  have hd_inter : dStar ^ 2 ≤ (12 + 3 / L) * ‖g t - gf (x t)‖ ^ 2 +
      3 * (2 + 1 / γ ^ 2 + 3 * L + 4 * L ^ 2) * ‖xStar t - x t‖ ^ 2 +
      12 * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G + 24 * (ρ₀ * μ ^ t) ^ 2 * G ^ 2 := by
    have h12 : 3 * (4 + 2 * (1 / (2 * L))) * ‖g t - gf (x t)‖ ^ 2 =
        (12 + 3 / L) * ‖g t - gf (x t)‖ ^ 2 := by
      rw [show 3 * (4 + 2 * (1 / (2 * L))) = 12 + 3 / L by field_simp [hL.ne']; ring]
    linarith
  have hC_step := mul_le_mul_of_nonneg_left (hstep_bound t) hC.le
  have hC_lhs : C * ((δ / (2 * α 0) - L) * ‖xStar t - x t‖ ^ 2) =
      3 * (2 + 1 / γ ^ 2 + 3 * L + 4 * L ^ 2) * ‖xStar t - x t‖ ^ 2 := by
    dsimp [C, proxGenConstC]
    rw [← mul_assoc, div_mul_cancel₀ _ hdenom.ne']
  have hC_rhs : C * ((1 / (2 * L)) * ‖g t - gf (x t)‖ ^ 2) =
      (C / (2 * L)) * ‖g t - gf (x t)‖ ^ 2 := by ring
  have hC_d : C * ((1 / (2 * C)) * dStar ^ 2) = (1 / 2 : ℝ) * dStar ^ 2 := by
    field_simp [hC.ne']
  have hC_eps : C * (((L + L' + C) / 2) * ε (t + 1) ^ 2) =
      (C * (L + L' + C) / 2) * ε (t + 1) ^ 2 := by ring
  linarith

private lemma subgrad_dist_next_sq_bound {N : ℕ}
    {f h : EuclideanSpace ℝ (Fin N) → ℝ}
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x g m xStar : ℕ → EuclideanSpace ℝ (Fin N)}
    {D : ℕ → Matrix (Fin N) (Fin N) ℝ} {α ε : ℕ → ℝ}
    {L L' δ γ D_bound G ρ₀ μ K : ℝ}
    (hL : 0 < L) (hL' : 0 ≤ L') (hf_grad : ∀ z, HasGradientAt f (gf z) z)
    (hf_lip : ∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h))
    (hD_bound : 0 ≤ D_bound) (hx_step : ∀ t, ‖x (t + 1) - x t‖ ≤ D_bound)
    (hG : 0 ≤ G) (hg_bound : ∀ t, ‖g t‖ ≤ G)
    (hρ₀0 : 0 ≤ ρ₀) (hρ₀1 : ρ₀ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hm₀ : m 0 = (1 - ρ₀) • g 0)
    (hm_rec : ∀ t, m (t + 1) = (1 - ρ₀ * μ ^ (t + 1)) • g (t + 1) + (ρ₀ * μ ^ (t + 1)) • m t)
    (hδ : 0 < δ) (hγ : 0 < γ)
    (hD_posDef : ∀ t, (D t).PosDef)
    (hD_lower : ∀ t v, δ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (D t) v⟫_ℝ)
    (hD_upper : ∀ t v, γ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (α t • (D t)⁻¹) v⟫_ℝ)
    (hα_pos : ∀ t, 0 < α t) (hα_anti : Antitone α) (hα₀ : α 0 < δ / (2 * L))
    (hxStar : ∀ t, xStar t = weightedProx (D t) (α t) h (x t - α t • matMulVec (D t)⁻¹ (m t)))
    (hε_nonneg : ∀ t, 0 ≤ ε (t + 1))
    (hε_sum : Summable (fun t ↦ ε (t + 1) ^ 2)) (hε_le : ∑' t, ε (t + 1) ^ 2 ≤ K)
    (h_approx : ∀ t, (x (t + 1) = xStar t ∧ ε (t + 1) = 0) ∨
      (‖x (t + 1) - xStar t‖ ≤ ε (t + 1) ∧
        ∃ (U : Set (EuclideanSpace ℝ (Fin N)))
          (gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
          IsOpen U ∧ Metric.closedBall (xStar t) (ε (t + 1)) ⊆ U ∧
            (∀ z ∈ U, HasGradientAt h (gh z) z) ∧
            (∀ u ∈ Metric.closedBall (xStar t) (ε (t + 1)),
              ∀ v ∈ Metric.closedBall (xStar t) (ε (t + 1)), ‖gh u - gh v‖ ≤ L' * ‖u - v‖)))
    (t : ℕ) :
    Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x (t + 1))) ^ 2 ≤
      proxGenConstC₂ L δ γ (α 0) * ((f (x t) + h (x t)) - (f (x (t + 1)) + h (x (t + 1)))) +
        proxGenConstC₁ L δ γ (α 0) * ‖g t - gf (x t)‖ ^ 2 +
        4 * (2 * proxGenConstC L δ γ (α 0) + 12) * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G +
        96 * (ρ₀ * μ ^ t) ^ 2 * G ^ 2 +
        (2 * proxGenConstC L δ γ (α 0) * (L + L' + proxGenConstC L δ γ (α 0)) +
          2 * (L + L') ^ 2) * ε (t + 1) ^ 2 := by
  have hm_bound := momentum_norm_le hG hg_bound hρ₀0 hρ₀1 hμ0 hμ1 hm₀ hm_rec
  have hstep : ∀ s, ‖xStar s - x s‖ ≤ D_bound + Real.sqrt K := fun s ↦
    (step_dist_bounds hx_step hε_nonneg hε_sum hε_le h_approx s).2
  have hDD : 0 ≤ D_bound + Real.sqrt K := add_nonneg hD_bound (Real.sqrt_nonneg K)
  have hinner_m := inner_momentum_sub_grad_le gf hL hm_bound hg_bound hρ₀0 hμ0 hm₀ hm_rec
    hstep hDD hG
  have hm_diff := norm_momentum_sub_grad_star_sq_le (x := x) (xStar := xStar)
    hf_lip hm_bound hg_bound hρ₀0 hμ0 hm₀ hm_rec
  have hstep_sq := prox_step_norm_sq_bound hL hL' hf_grad hf_lip hh_cont hh_bdd hδ hγ
    hD_posDef hD_lower hα_pos hα_anti hα₀ hxStar h_approx hinner_m
  have hd_star := subgrad_dist_star_sq_bound hL hf_grad hf_lip hh_cont hh_bdd hγ
    hD_posDef hD_upper hα_pos hα₀ hxStar hinner_m hm_diff hstep_sq t
  set dStar := Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (xStar t))
  set dNext := Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x (t + 1)))
  have hd_step : dNext ^ 2 ≤ 2 * dStar ^ 2 + 2 * (L + L') ^ 2 * ε (t + 1) ^ 2 := by
    rcases h_approx t with ⟨hx_eq, hε0⟩ | ⟨hx_ball, U, gh, _hU_open, hball_U, hgh_grad, hgh_lip⟩
    · have hd_eq : dNext = dStar := by simp [dNext, dStar, hx_eq]
      rw [hd_eq, hε0]
      nlinarith [sq_nonneg dStar]
    · have hxStar_mem : xStar t ∈ Metric.closedBall (xStar t) (ε (t + 1)) :=
        Metric.mem_closedBall_self (hε_nonneg t)
      have hxNext_mem : x (t + 1) ∈ Metric.closedBall (xStar t) (ε (t + 1)) := by
        rwa [Metric.mem_closedBall, dist_eq_norm]
      have hF_star : HasGradientAt (fun z ↦ f z + h z) (gf (xStar t) + gh (xStar t)) (xStar t) :=
        hasGradientAt_add (hf_grad (xStar t)) (hgh_grad (xStar t) (hball_U hxStar_mem))
      have hF_next : HasGradientAt (fun z ↦ f z + h z)
          (gf (x (t + 1)) + gh (x (t + 1))) (x (t + 1)) :=
        hasGradientAt_add (hf_grad (x (t + 1))) (hgh_grad (x (t + 1)) (hball_U hxNext_mem))
      have hdStar_eq : dStar = ‖gf (xStar t) + gh (xStar t)‖ :=
        infDist_zero_frechetSubgradSet_of_hasGradientAt hF_star
      have hdNext_eq : dNext = ‖gf (x (t + 1)) + gh (x (t + 1))‖ :=
        infDist_zero_frechetSubgradSet_of_hasGradientAt hF_next
      have htri : dNext ≤ dStar + (L + L') * ε (t + 1) := by
        rw [hdNext_eq, hdStar_eq]
        have hvec : gf (x (t + 1)) + gh (x (t + 1)) =
            (gf (xStar t) + gh (xStar t)) +
              ((gf (x (t + 1)) - gf (xStar t)) + (gh (x (t + 1)) - gh (xStar t))) := by abel
        have h1 : ‖gf (x (t + 1)) + gh (x (t + 1))‖ ≤
            ‖gf (xStar t) + gh (xStar t)‖ + ‖gf (x (t + 1)) - gf (xStar t)‖ +
              ‖gh (x (t + 1)) - gh (xStar t)‖ := by
          rw [hvec]
          linarith [norm_add_le (gf (xStar t) + gh (xStar t))
              ((gf (x (t + 1)) - gf (xStar t)) + (gh (x (t + 1)) - gh (xStar t))),
            norm_add_le (gf (x (t + 1)) - gf (xStar t)) (gh (x (t + 1)) - gh (xStar t))]
        have h2 := hf_lip (x (t + 1)) (xStar t)
        have h3 := hgh_lip (x (t + 1)) hxNext_mem (xStar t) hxStar_mem
        have h4 : (L + L') * ‖x (t + 1) - xStar t‖ ≤ (L + L') * ε (t + 1) :=
          mul_le_mul_of_nonneg_left hx_ball (add_nonneg hL.le hL')
        linarith
      have hsq : dNext ^ 2 ≤ (dStar + (L + L') * ε (t + 1)) ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg htri 2
      have h2sq : (dStar + (L + L') * ε (t + 1)) ^ 2 ≤
          2 * dStar ^ 2 + 2 * ((L + L') * ε (t + 1)) ^ 2 := by
        nlinarith [sq_nonneg (dStar - (L + L') * ε (t + 1))]
      calc dNext ^ 2 ≤ 2 * dStar ^ 2 + 2 * ((L + L') * ε (t + 1)) ^ 2 := hsq.trans h2sq
        _ = 2 * dStar ^ 2 + 2 * (L + L') ^ 2 * ε (t + 1) ^ 2 := by ring
  rw [proxGenConstC₁_def, proxGenConstC₂_def]
  linarith

/-- Every ProxGen iterate `x (t + 1)` has a nonempty Fréchet subdifferential
`frechetSubgradSet (fun z ↦ f z + h z) (x (t + 1))`, ensuring that
`Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x (t + 1)))` never hits the empty-set
convention `Metric.infDist 0 ∅ = 0`. -/
theorem nonempty_frechetSubgradSet_proxGen_iterate {N : ℕ}
    {f h : EuclideanSpace ℝ (Fin N) → ℝ}
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x m xStar : ℕ → EuclideanSpace ℝ (Fin N)}
    {D : ℕ → Matrix (Fin N) (Fin N) ℝ} {α ε : ℕ → ℝ} {L' : ℝ}
    (hf_grad : ∀ z, HasGradientAt f (gf z) z)
    (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h))
    (hD_posDef : ∀ t, (D t).PosDef) (hα_pos : ∀ t, 0 < α t)
    (hxStar : ∀ t, xStar t = weightedProx (D t) (α t) h (x t - α t • matMulVec (D t)⁻¹ (m t)))
    (h_approx : ∀ t, (x (t + 1) = xStar t ∧ ε (t + 1) = 0) ∨
      (‖x (t + 1) - xStar t‖ ≤ ε (t + 1) ∧
        ∃ (U : Set (EuclideanSpace ℝ (Fin N)))
          (gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
          IsOpen U ∧ Metric.closedBall (xStar t) (ε (t + 1)) ⊆ U ∧
            (∀ z ∈ U, HasGradientAt h (gh z) z) ∧
            (∀ u ∈ Metric.closedBall (xStar t) (ε (t + 1)),
              ∀ v ∈ Metric.closedBall (xStar t) (ε (t + 1)), ‖gh u - gh v‖ ≤ L' * ‖u - v‖)))
    (t : ℕ) :
    (frechetSubgradSet (fun z ↦ f z + h z) (x (t + 1))).Nonempty := by
  rcases h_approx t with ⟨hx_eq, _⟩ | ⟨hx_ball, U, gh, _, hball_U, hgh_grad, _⟩
  · rw [hx_eq]
    exact ⟨_, (weightedProx_shift_spec (hD_posDef t) (hα_pos t) hh_cont hh_bdd
      (hf_grad (xStar t)) (hxStar t)).2⟩
  · have hxNext_mem : x (t + 1) ∈ Metric.closedBall (xStar t) (ε (t + 1)) := by
      rwa [Metric.mem_closedBall, dist_eq_norm]
    have hF_next : HasGradientAt (fun z ↦ f z + h z)
        (gf (x (t + 1)) + gh (x (t + 1))) (x (t + 1)) :=
      hasGradientAt_add (hf_grad (x (t + 1))) (hgh_grad (x (t + 1)) (hball_U hxNext_mem))
    rw [frechetSubgradSet_eq_singleton_of_hasGradientAt hF_next]
    exact Set.singleton_nonempty _

/-- Non-asymptotic convergence of inexact ProxGen with explicit constants `proxGenConstC₁`,
`proxGenConstC₂`, and `proxGenConstC₃`. -/
theorem inexact_proxgen_convergence_explicit {N : ℕ}
    {f h : EuclideanSpace ℝ (Fin N) → ℝ}
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x g m xStar : ℕ → EuclideanSpace ℝ (Fin N)}
    {D : ℕ → Matrix (Fin N) (Fin N) ℝ} {α ε : ℕ → ℝ}
    {L L' δ γ D_bound G ρ₀ μ K Δ : ℝ}
    (hL : 0 < L) (hf_grad : ∀ z, HasGradientAt f (gf z) z)
    (hf_lip : ∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h))
    (h_opt : ∃ x_opt, IsMinOn (fun z ↦ f z + h z) Set.univ x_opt ∧
      (f (x 0) + h (x 0)) - (f x_opt + h x_opt) ≤ Δ)
    (hD_bound : 0 ≤ D_bound) (hx_step : ∀ t, ‖x (t + 1) - x t‖ ≤ D_bound)
    (hG : 0 ≤ G) (hg_bound : ∀ t, ‖g t‖ ≤ G)
    (hρ₀0 : 0 ≤ ρ₀) (hρ₀1 : ρ₀ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hm₀ : m 0 = (1 - ρ₀) • g 0)
    (hm_rec : ∀ t, m (t + 1) = (1 - ρ₀ * μ ^ (t + 1)) • g (t + 1) + (ρ₀ * μ ^ (t + 1)) • m t)
    (hδ : 0 < δ) (hγ : 0 < γ)
    (hD_posDef : ∀ t, (D t).PosDef)
    (hD_lower : ∀ t v, δ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (D t) v⟫_ℝ)
    (hD_upper : ∀ t v, γ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (α t • (D t)⁻¹) v⟫_ℝ)
    (hα_pos : ∀ t, 0 < α t) (hα_anti : Antitone α) (hα₀ : α 0 < δ / (2 * L))
    (hxStar : ∀ t, xStar t = weightedProx (D t) (α t) h (x t - α t • matMulVec (D t)⁻¹ (m t)))
    (hL' : 0 ≤ L') (hε_nonneg : ∀ t, 0 ≤ ε (t + 1))
    (hε_sum : Summable (fun t ↦ ε (t + 1) ^ 2)) (hε_le : ∑' t, ε (t + 1) ^ 2 ≤ K)
    (h_approx : ∀ t, (x (t + 1) = xStar t ∧ ε (t + 1) = 0) ∨
      (‖x (t + 1) - xStar t‖ ≤ ε (t + 1) ∧
        ∃ (U : Set (EuclideanSpace ℝ (Fin N)))
          (gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
          IsOpen U ∧ Metric.closedBall (xStar t) (ε (t + 1)) ⊆ U ∧
            (∀ z ∈ U, HasGradientAt h (gh z) z) ∧
            (∀ u ∈ Metric.closedBall (xStar t) (ε (t + 1)),
              ∀ v ∈ Metric.closedBall (xStar t) (ε (t + 1)), ‖gh u - gh v‖ ≤ L' * ‖u - v‖)))
    {T : ℕ} (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x (t + 1))) ^ 2 ≤
      (proxGenConstC₁ L δ γ (α 0) / T) * ∑ t ∈ Finset.range T, ‖g t - gf (x t)‖ ^ 2 +
        proxGenConstC₂ L δ γ (α 0) * Δ / T +
        proxGenConstC₃ L L' δ γ (α 0) D_bound G ρ₀ μ K / T := by
  let C := proxGenConstC L δ γ (α 0)
  let C₁ := proxGenConstC₁ L δ γ (α 0)
  let C₂ := proxGenConstC₂ L δ γ (α 0)
  let C₃ := proxGenConstC₃ L L' δ γ (α 0) D_bound G ρ₀ μ K
  have hC : 0 < C := proxGenConstC_pos hL hγ (hα_pos 0) hα₀
  have hC₂ : 0 < C₂ := proxGenConstC₂_pos hL hγ (hα_pos 0) hα₀
  have hpt : ∀ t, Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x (t + 1))) ^ 2 ≤
      C₂ * ((f (x t) + h (x t)) - (f (x (t + 1)) + h (x (t + 1)))) +
        C₁ * ‖g t - gf (x t)‖ ^ 2 +
        4 * (2 * C + 12) * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G +
        96 * (ρ₀ * μ ^ t) ^ 2 * G ^ 2 +
        (2 * C * (L + L' + C) + 2 * (L + L') ^ 2) * ε (t + 1) ^ 2 :=
    subgrad_dist_next_sq_bound hL hL' hf_grad hf_lip hh_cont hh_bdd hD_bound hx_step
      hG hg_bound hρ₀0 hρ₀1 hμ0 hμ1 hm₀ hm_rec hδ hγ hD_posDef hD_lower hD_upper
      hα_pos hα_anti hα₀ hxStar hε_nonneg hε_sum hε_le h_approx
  have hsum_le : ∑ t ∈ Finset.range T,
      Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x (t + 1))) ^ 2 ≤
      ∑ t ∈ Finset.range T,
        (C₂ * ((f (x t) + h (x t)) - (f (x (t + 1)) + h (x (t + 1)))) +
          C₁ * ‖g t - gf (x t)‖ ^ 2 +
          4 * (2 * C + 12) * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G +
          96 * (ρ₀ * μ ^ t) ^ 2 * G ^ 2 +
          (2 * C * (L + L' + C) + 2 * (L + L') ^ 2) * ε (t + 1) ^ 2) :=
    Finset.sum_le_sum fun t _ ↦ hpt t
  have htele : ∑ t ∈ Finset.range T,
      C₂ * ((f (x t) + h (x t)) - (f (x (t + 1)) + h (x (t + 1)))) ≤ C₂ * Δ := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun t ↦ f (x t) + h (x t)) T]
    obtain ⟨x_opt, hx_min, hx_gap⟩ := h_opt
    have hopt_le : f x_opt + h x_opt ≤ f (x T) + h (x T) := hx_min (Set.mem_univ (x T))
    exact mul_le_mul_of_nonneg_left (by linarith) hC₂.le
  have hgeom1 : ∑ t ∈ Finset.range T,
      4 * (2 * C + 12) * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G ≤
      4 * (2 * C + 12) * ρ₀ * (D_bound + Real.sqrt K) * G / (1 - μ) := by
    have hrewrite : ∑ t ∈ Finset.range T,
        4 * (2 * C + 12) * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G =
        (4 * (2 * C + 12) * ρ₀ * (D_bound + Real.sqrt K) * G) * ∑ t ∈ Finset.range T, μ ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hrewrite, div_eq_mul_one_div]
    have hcoeff : 0 ≤ 4 * (2 * C + 12) * ρ₀ * (D_bound + Real.sqrt K) * G := by
      have hDD : 0 ≤ D_bound + Real.sqrt K := add_nonneg hD_bound (Real.sqrt_nonneg K)
      positivity
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hμ0 hμ1 T) hcoeff
  have hgeom2 : ∑ t ∈ Finset.range T, 96 * (ρ₀ * μ ^ t) ^ 2 * G ^ 2 ≤
      96 * ρ₀ ^ 2 * G ^ 2 / (1 - μ ^ 2) := by
    have hrewrite : ∑ t ∈ Finset.range T, 96 * (ρ₀ * μ ^ t) ^ 2 * G ^ 2 =
        (96 * ρ₀ ^ 2 * G ^ 2) * ∑ t ∈ Finset.range T, (μ ^ 2) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul]
      ring
    rw [hrewrite, div_eq_mul_one_div]
    have hμ2_0 : 0 ≤ μ ^ 2 := sq_nonneg μ
    have hμ2_1 : μ ^ 2 < 1 := by nlinarith
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hμ2_0 hμ2_1 T) (by positivity)
  have heps_sum : ∑ t ∈ Finset.range T,
      (2 * C * (L + L' + C) + 2 * (L + L') ^ 2) * ε (t + 1) ^ 2 ≤
      K * (2 * C * (L + L' + C) + 2 * (L + L') ^ 2) := by
    rw [← Finset.mul_sum, mul_comm]
    have h1 : ∑ t ∈ Finset.range T, ε (t + 1) ^ 2 ≤ K :=
      (hε_sum.sum_le_tsum (Finset.range T) fun t _ ↦ sq_nonneg (ε (t + 1))).trans hε_le
    exact mul_le_mul_of_nonneg_right h1
      (by positivity : (0 : ℝ) ≤ 2 * C * (L + L' + C) + 2 * (L + L') ^ 2)
  have hsplit_sum : ∑ t ∈ Finset.range T,
      (C₂ * ((f (x t) + h (x t)) - (f (x (t + 1)) + h (x (t + 1)))) +
        C₁ * ‖g t - gf (x t)‖ ^ 2 +
        4 * (2 * C + 12) * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G +
        96 * (ρ₀ * μ ^ t) ^ 2 * G ^ 2 +
        (2 * C * (L + L' + C) + 2 * (L + L') ^ 2) * ε (t + 1) ^ 2) =
      (∑ t ∈ Finset.range T, C₂ * ((f (x t) + h (x t)) - (f (x (t + 1)) + h (x (t + 1))))) +
        C₁ * (∑ t ∈ Finset.range T, ‖g t - gf (x t)‖ ^ 2) +
        (∑ t ∈ Finset.range T, 4 * (2 * C + 12) * (ρ₀ * μ ^ t) * (D_bound + Real.sqrt K) * G) +
        (∑ t ∈ Finset.range T, 96 * (ρ₀ * μ ^ t) ^ 2 * G ^ 2) +
        (∑ t ∈ Finset.range T, (2 * C * (L + L' + C) + 2 * (L + L') ^ 2) * ε (t + 1) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have htotal_sum : ∑ t ∈ Finset.range T,
      Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x (t + 1))) ^ 2 ≤
      C₁ * (∑ t ∈ Finset.range T, ‖g t - gf (x t)‖ ^ 2) + C₂ * Δ + C₃ := by
    have hC₃_eq : C₃ =
        4 * (2 * C + 12) * ρ₀ * (D_bound + Real.sqrt K) * G / (1 - μ) +
          96 * ρ₀ ^ 2 * G ^ 2 / (1 - μ ^ 2) +
          K * (2 * C * (L + L' + C) + 2 * (L + L') ^ 2) + 1 := rfl
    linarith [hsum_le, hsplit_sum, htele, hgeom1, hgeom2, heps_sum]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hT)
  have hmul_T := mul_le_mul_of_nonneg_left htotal_sum (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
  calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x (t + 1))) ^ 2
      ≤ (1 / (T : ℝ)) * (C₁ * (∑ t ∈ Finset.range T, ‖g t - gf (x t)‖ ^ 2) + C₂ * Δ + C₃) :=
        hmul_T
    _ = (C₁ / T) * ∑ t ∈ Finset.range T, ‖g t - gf (x t)‖ ^ 2 + C₂ * Δ / T + C₃ / T := by
        field_simp [hT_pos.ne']

/-- Non-asymptotic convergence of inexact ProxGen (existential positive-constant form). -/
theorem inexact_proxgen_convergence {N : ℕ}
    {f h : EuclideanSpace ℝ (Fin N) → ℝ}
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x g m xStar : ℕ → EuclideanSpace ℝ (Fin N)}
    {D : ℕ → Matrix (Fin N) (Fin N) ℝ} {α ε : ℕ → ℝ}
    {L L' δ γ D_bound G ρ₀ μ K Δ : ℝ}
    (hL : 0 < L) (hf_grad : ∀ z, HasGradientAt f (gf z) z)
    (hf_lip : ∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h))
    (h_opt : ∃ x_opt, IsMinOn (fun z ↦ f z + h z) Set.univ x_opt ∧
      (f (x 0) + h (x 0)) - (f x_opt + h x_opt) ≤ Δ)
    (hD_bound : 0 ≤ D_bound) (hx_step : ∀ t, ‖x (t + 1) - x t‖ ≤ D_bound)
    (hG : 0 ≤ G) (hg_bound : ∀ t, ‖g t‖ ≤ G)
    (hρ₀0 : 0 ≤ ρ₀) (hρ₀1 : ρ₀ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hm₀ : m 0 = (1 - ρ₀) • g 0)
    (hm_rec : ∀ t, m (t + 1) = (1 - ρ₀ * μ ^ (t + 1)) • g (t + 1) + (ρ₀ * μ ^ (t + 1)) • m t)
    (hδ : 0 < δ) (hγ : 0 < γ)
    (hD_posDef : ∀ t, (D t).PosDef)
    (hD_lower : ∀ t v, δ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (D t) v⟫_ℝ)
    (hD_upper : ∀ t v, γ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (α t • (D t)⁻¹) v⟫_ℝ)
    (hα_pos : ∀ t, 0 < α t) (hα_anti : Antitone α) (hα₀ : α 0 < δ / (2 * L))
    (hxStar : ∀ t, xStar t = weightedProx (D t) (α t) h (x t - α t • matMulVec (D t)⁻¹ (m t)))
    (hL' : 0 ≤ L') (hK : 0 ≤ K) (hε_nonneg : ∀ t, 0 ≤ ε (t + 1))
    (hε_sum : Summable (fun t ↦ ε (t + 1) ^ 2)) (hε_le : ∑' t, ε (t + 1) ^ 2 ≤ K)
    (h_approx : ∀ t, (x (t + 1) = xStar t ∧ ε (t + 1) = 0) ∨
      (‖x (t + 1) - xStar t‖ ≤ ε (t + 1) ∧
        ∃ (U : Set (EuclideanSpace ℝ (Fin N)))
          (gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
          IsOpen U ∧ Metric.closedBall (xStar t) (ε (t + 1)) ⊆ U ∧
            (∀ z ∈ U, HasGradientAt h (gh z) z) ∧
            (∀ u ∈ Metric.closedBall (xStar t) (ε (t + 1)),
              ∀ v ∈ Metric.closedBall (xStar t) (ε (t + 1)), ‖gh u - gh v‖ ≤ L' * ‖u - v‖))) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x (t + 1))) ^ 2 ≤
        (C₁ / T) * ∑ t ∈ Finset.range T, ‖g t - gf (x t)‖ ^ 2 + C₂ * Δ / T + C₃ / T :=
  ⟨proxGenConstC₁ L δ γ (α 0), proxGenConstC₁_pos hL hγ (hα_pos 0) hα₀,
    proxGenConstC₂ L δ γ (α 0), proxGenConstC₂_pos hL hγ (hα_pos 0) hα₀,
    proxGenConstC₃ L L' δ γ (α 0) D_bound G ρ₀ μ K,
    proxGenConstC₃_pos hL hL' hγ (hα_pos 0) hα₀ hD_bound hG hρ₀0 hμ0 hμ1 hK,
    fun _ hT ↦ inexact_proxgen_convergence_explicit hL hf_grad hf_lip hh_cont hh_bdd h_opt
      hD_bound hx_step hG hg_bound hρ₀0 hρ₀1 hμ0 hμ1 hm₀ hm_rec hδ hγ hD_posDef hD_lower
      hD_upper hα_pos hα_anti hα₀ hxStar hL' hε_nonneg hε_sum hε_le h_approx hT⟩

/-- Uniform-iterate expectation form over `R : Fin T` of the inexact ProxGen convergence bound. -/
theorem inexact_proxgen_convergence_uniform_fin {N : ℕ}
    {f h : EuclideanSpace ℝ (Fin N) → ℝ}
    {gf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x g m xStar : ℕ → EuclideanSpace ℝ (Fin N)}
    {D : ℕ → Matrix (Fin N) (Fin N) ℝ} {α ε : ℕ → ℝ}
    {L L' δ γ D_bound G ρ₀ μ K Δ : ℝ}
    (hL : 0 < L) (hf_grad : ∀ z, HasGradientAt f (gf z) z)
    (hf_lip : ∀ u v, ‖gf u - gf v‖ ≤ L * ‖u - v‖)
    (hh_cont : Continuous h) (hh_bdd : BddBelow (Set.range h))
    (h_opt : ∃ x_opt, IsMinOn (fun z ↦ f z + h z) Set.univ x_opt ∧
      (f (x 0) + h (x 0)) - (f x_opt + h x_opt) ≤ Δ)
    (hD_bound : 0 ≤ D_bound) (hx_step : ∀ t, ‖x (t + 1) - x t‖ ≤ D_bound)
    (hG : 0 ≤ G) (hg_bound : ∀ t, ‖g t‖ ≤ G)
    (hρ₀0 : 0 ≤ ρ₀) (hρ₀1 : ρ₀ ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hm₀ : m 0 = (1 - ρ₀) • g 0)
    (hm_rec : ∀ t, m (t + 1) = (1 - ρ₀ * μ ^ (t + 1)) • g (t + 1) + (ρ₀ * μ ^ (t + 1)) • m t)
    (hδ : 0 < δ) (hγ : 0 < γ)
    (hD_posDef : ∀ t, (D t).PosDef)
    (hD_lower : ∀ t v, δ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (D t) v⟫_ℝ)
    (hD_upper : ∀ t v, γ * ‖v‖ ^ 2 ≤ ⟪v, matMulVec (α t • (D t)⁻¹) v⟫_ℝ)
    (hα_pos : ∀ t, 0 < α t) (hα_anti : Antitone α) (hα₀ : α 0 < δ / (2 * L))
    (hxStar : ∀ t, xStar t = weightedProx (D t) (α t) h (x t - α t • matMulVec (D t)⁻¹ (m t)))
    (hL' : 0 ≤ L') (hK : 0 ≤ K) (hε_nonneg : ∀ t, 0 ≤ ε (t + 1))
    (hε_sum : Summable (fun t ↦ ε (t + 1) ^ 2)) (hε_le : ∑' t, ε (t + 1) ^ 2 ≤ K)
    (h_approx : ∀ t, (x (t + 1) = xStar t ∧ ε (t + 1) = 0) ∨
      (‖x (t + 1) - xStar t‖ ≤ ε (t + 1) ∧
        ∃ (U : Set (EuclideanSpace ℝ (Fin N)))
          (gh : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
          IsOpen U ∧ Metric.closedBall (xStar t) (ε (t + 1)) ⊆ U ∧
            (∀ z ∈ U, HasGradientAt h (gh z) z) ∧
            (∀ u ∈ Metric.closedBall (xStar t) (ε (t + 1)),
              ∀ v ∈ Metric.closedBall (xStar t) (ε (t + 1)), ‖gh u - gh v‖ ≤ L' * ‖u - v‖))) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0, ∀ T : ℕ, 1 ≤ T →
      (1 / (T : ℝ)) * ∑ r : Fin T,
          Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x (r.1 + 1))) ^ 2 ≤
        (C₁ / T) * ∑ t ∈ Finset.range T, ‖g t - gf (x t)‖ ^ 2 + C₂ * Δ / T + C₃ / T := by
  obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, hbound⟩ := inexact_proxgen_convergence hL hf_grad hf_lip
    hh_cont hh_bdd h_opt hD_bound hx_step hG hg_bound hρ₀0 hρ₀1 hμ0 hμ1 hm₀ hm_rec hδ hγ
    hD_posDef hD_lower hD_upper hα_pos hα_anti hα₀ hxStar hL' hK hε_nonneg hε_sum hε_le h_approx
  refine ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, fun T hT ↦ ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun t ↦
    Metric.infDist 0 (frechetSubgradSet (fun z ↦ f z + h z) (x (t + 1))) ^ 2) T]
  exact hbound T hT

end ConvergenceAnalysis

end Papers.arxiv_2102_03869
