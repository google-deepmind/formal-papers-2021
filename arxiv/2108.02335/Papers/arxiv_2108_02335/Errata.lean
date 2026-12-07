module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Danylo Malyuta, Yue Yu, Purnanand Elango, and Behçet Açıkmeşe, "Advances in Trajectory Optimization
for Space Vehicle Control", arXiv:2108.02335v2, https://arxiv.org/abs/2108.02335v2.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2108_02335.Discretization

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Formalized Statement Discrepancies and Repaired Theorems (`arXiv:2108.02335v2`)

Counterexamples on canonical carriers satisfying the standing assumptions of Malyuta, Yu, Elango,
and Açıkmeşe, *Advances in Trajectory Optimization for Space Vehicle Control*
(`arXiv:2108.02335v2`),
together with the corresponding amended theorems. All declarations live inside
`namespace Papers.arxiv_2108_02335`.

## Main declarations

- **Sec. 2.2.2 (ZOH initial-value solution)**:
  `Dynamics.erratum_zoh_solution_sign_counterexample`, `Dynamics.erratum_zoh_solution_repaired`.
- **Sec. 2.2.4 (CGL root equation)**: `Polynomial.Chebyshev.erratum_cgl_root_poly_counterexample`,
  `Polynomial.Chebyshev.erratum_cgl_root_poly_repaired`.
- **Sec. 2.2.4 (LGR integral form)**:
  `Dynamics.erratum_lgr_integral_form_sign_counterexample`,
  `Dynamics.erratum_lgr_integral_form_nonzero_A_counterexample`,
  `Dynamics.erratum_lgr_integral_form_repaired`.
- **Sec. 3.2 (Rendezvous terminal velocity constraint)**:
  `Dynamics.erratum_rendezvous_terminal_vel_counterexample`,
  `Dynamics.erratum_rendezvous_terminal_vel_repaired`.

## Formalization notes

Four statement discrepancies in `arXiv:2108.02335v2` (see also `README.md`):

1. **ZOH IVP sign discrepancy (Section 2.2.2)**: writing `F_{2:}^+ (F_1 x_1 + G U)` instead of
   `F_{2:}^+ (G U - F_1 x_1)` flips the unforced response sign; on `N = 1` step (`h = 1`,
   `Ã = [[-1]]`, `B̃ = [[1]]`, `x₁ = ![1]`, `U = 0`), the formula evaluates to `-e⁻¹` whereas the
   true ZOH tail state is `+e⁻¹`.
2. **CGL boundary factor (Section 2.2.4)**: `(1 - τ)^2 T'_{N-1}(τ)` fails to vanish at `τ = -1`
   for every `N ≥ 2` (evaluating to `4 (-1)^N (N - 1)^2 ≠ 0`); the amended polynomial is
   `(1 - τ^2) T'_{N-1}(τ)`.
3. **LGR integral form (Section 2.2.4)**: on the 2-node LGR grid (`τ = ![-1, 1 / 3]`,
   `c = ![1 / 3]`, `t_f = 2`, `n_x = 1`), even for `Ã = 0` one has `F_{2:}⁻¹ F₁ = -1 ≠ 1` so
   `X_{2:} = +(1 ⊗ I) x₁ + F_{2:}⁻¹ G U`, and for `Ã = [[1]]` one has `F_{2:}⁻¹ F₁ = [[3]] ≠ ±1`
   so the general IVP requires `X_{2:} = -F_{2:}⁻¹ F₁ x₁ + F_{2:}⁻¹ G U`.
4. **Rendezvous terminal velocity typo (Section 3.2)**: writing `ṙ(t_f) = r̂(t_f)` equates chaser
   terminal velocity to target position instead of target velocity `r̂̇(t_f)`, which fails along
   every circular Keplerian target orbit `r̂(t) = (R cos(ω t), R sin(ω t), 0)` (`R > 0`, `ω > 0`,
   `t_f ≥ 0`) since `r̂(t_f) · r̂'(t_f) = 0 ≠ R² = ‖r̂(t_f)‖²`.
-/

public section

open MeasureTheory
open scoped Matrix Kronecker RealInnerProductSpace

namespace Papers.arxiv_2108_02335

/-! ### 1. ZOH Initial-Value Formula Sign Discrepancy (Section 2.2.2) -/

namespace Dynamics
open _root_.Dynamics

/-- Counterexample to the `+ F₁ x₁` sign in `eq:zoh_solution`: on a 1-step (`2`-node) uniform grid
over `[0, 1]` for the scalar LTI system `x'(t) = -x(t) + u(t)` (`x₁ = ![1]`, `U = 0`), the true
continuous-time ZOH trajectory `x(t) = e^{-t}` satisfies `zohInitState X = x₁` and
`zohDynamicsMat 1 A_d *ᵥ X = zohInputStackedMat 1 B_d *ᵥ U` with `zohTailState X = ![e⁻¹]`, while
the `+ F₁ x₁` left-pseudoinverse formula evaluates to `-e⁻¹ ≠ e⁻¹`. -/
theorem erratum_zoh_solution_sign_counterexample :
    let Atilde : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 : ℝ)]]
    let Btilde : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
    let h : ℝ := timeGridStep 0 1 1
    let Ad : Matrix (Fin 1) (Fin 1) ℝ := zohStateMat Atilde h
    let Bd : Matrix (Fin 1) (Fin 1) ℝ := zohInputMat Atilde Btilde h
    let x₁ : Fin 1 → ℝ := ![1]
    let U : Fin 1 × Fin 1 → ℝ := 0
    let x : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-t)
    let X : Fin 2 × Fin 1 → ℝ := fun p ↦ x (timeGridNode 0 1 1 p.1.1) p.2
    let F₁ : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ := zohDynamicsInitMat 1 Ad
    let F₂ : Matrix (Fin 2 × Fin 1) (Fin 1 × Fin 1) ℝ := zohDynamicsTailMat 1 Ad
    let G : Matrix (Fin 2 × Fin 1) (Fin 1 × Fin 1) ℝ := zohInputStackedMat 1 Bd
    h = 1 ∧
      x 0 = x₁ ∧
      ContinuousOn x (Set.Icc 0 1) ∧
      (∀ t : ℝ, HasDerivAt x (Atilde *ᵥ x t + Btilde *ᵥ 0) t) ∧
      zohInitState X = x₁ ∧
      zohDynamicsMat 1 Ad *ᵥ X = G *ᵥ U ∧
      zohTailState X (0, 0) = Real.exp (-1) ∧
      (((F₂ᵀ * F₂)⁻¹ * F₂ᵀ) *ᵥ (F₁ *ᵥ x₁ + G *ᵥ U)) (0, 0) = -Real.exp (-1) ∧
      ((F₂ᵀ * F₂)⁻¹ * F₂ᵀ) *ᵥ (F₁ *ᵥ x₁ + G *ᵥ U) ≠ zohTailState X := by
  intro Atilde Btilde h Ad Bd x₁ U x X F₁ F₂ G
  have hh : h = 1 := by rw [show h = timeGridStep 0 1 1 from rfl, timeGridStep_apply]; norm_num
  have hx0 : x 0 = x₁ := by ext i; fin_cases i; simp [x, x₁]
  have hx_cont : ContinuousOn x (Set.Icc 0 1) :=
    (continuous_pi fun _ ↦ (Real.continuous_exp.comp continuous_neg)).continuousOn
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (Atilde *ᵥ x t + Btilde *ᵥ 0) t := fun t ↦ by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by ring)
    exact h1.congr_deriv (by simp [Atilde, Btilde, x, dotProduct])
  have hAtilde : Atilde = (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Atilde]
  have hAd : Ad = Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp (-1)) := by
    dsimp only [Ad]; rw [hh, hAtilde]; simpa using zohStateMat_fin_one_neg_smul 1 1
  have hx_init : zohInitState X = x₁ := by
    ext i; fin_cases i; simp [zohInitState_apply, X, timeGridNode_apply, x, x₁]
  have hx_tail0 : zohTailState X (0, 0) = Real.exp (-1) := by
    simp [zohTailState_apply, X, timeGridNode_apply, x]
  have hstack : zohDynamicsMat 1 Ad *ᵥ X = G *ᵥ U := by
    dsimp only [G]; rw [zoh_stacked_eq_iff]; intro k
    have hk : k = 0 := Subsingleton.elim k 0; subst hk
    have hX0 : (fun j ↦ X ((0 : Fin 1).castSucc, j)) = x₁ := by
      ext j; fin_cases j; simp [X, timeGridNode_apply, x, x₁]
    have hX1 : (fun j ↦ X ((0 : Fin 1).succ, j)) = fun _ ↦ Real.exp (-1) := by
      ext j; fin_cases j; simp [X, timeGridNode_apply, x]
    have hU0 : (fun j ↦ U (0, j)) = 0 := by ext j; rfl
    rw [hX1, hX0, hU0, hAd, Matrix.mulVec_zero, add_zero]
    ext i; fin_cases i; simp [Matrix.mulVec_diagonal, x₁]
  have hrep := (zoh_ivp_unique_leftInv Ad Bd hx_init).mp hstack
  have hbad_eq : ((F₂ᵀ * F₂)⁻¹ * F₂ᵀ) *ᵥ (F₁ *ᵥ x₁ + G *ᵥ U) = -zohTailState X := by
    have hU_zero : G *ᵥ U = 0 := by simp [U]
    calc ((F₂ᵀ * F₂)⁻¹ * F₂ᵀ) *ᵥ (F₁ *ᵥ x₁ + G *ᵥ U)
        = ((F₂ᵀ * F₂)⁻¹ * F₂ᵀ) *ᵥ (-(G *ᵥ U - F₁ *ᵥ x₁)) := by
          rw [hU_zero, add_zero, zero_sub, neg_neg]
      _ = -(((F₂ᵀ * F₂)⁻¹ * F₂ᵀ) *ᵥ (G *ᵥ U - F₁ *ᵥ x₁)) := Matrix.mulVec_neg _ _
      _ = -zohTailState X := by rw [hrep]
  have hbad0 : (((F₂ᵀ * F₂)⁻¹ * F₂ᵀ) *ᵥ (F₁ *ᵥ x₁ + G *ᵥ U)) (0, 0) = -Real.exp (-1) := by
    rw [hbad_eq, Pi.neg_apply, hx_tail0]
  have hne : ((F₂ᵀ * F₂)⁻¹ * F₂ᵀ) *ᵥ (F₁ *ᵥ x₁ + G *ᵥ U) ≠ zohTailState X := fun heq ↦ by
    have h0 := congrFun heq (0, 0); rw [hbad0, hx_tail0] at h0; linarith [Real.exp_pos (-1 : ℝ)]
  exact ⟨hh, hx0, hx_cont, hx_deriv, hx_init, hstack, hx_tail0, hbad0, hne⟩

/-- **Repaired ZOH IVP left-inverse formula** (`eq:zoh_solution`): given `zohInitState X = x₁`,
the stacked ZOH dynamics `F X = G U` hold if and only if
`X_{2:} = ((F₂ᵀ F₂)⁻¹ F₂ᵀ) *ᵥ (G U - F₁ x₁)`. -/
theorem erratum_zoh_solution_repaired {M : ℕ} {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {x₁ : n → ℝ} {X : Fin (M + 1) × n → ℝ}
    {U : Fin M × m → ℝ} (hx₁ : zohInitState X = x₁) :
    zohDynamicsMat M A *ᵥ X = zohInputStackedMat M B *ᵥ U ↔
      zohTailState X =
        (((zohDynamicsTailMat M A)ᵀ * zohDynamicsTailMat M A)⁻¹ *
          (zohDynamicsTailMat M A)ᵀ) *ᵥ
          (zohInputStackedMat M B *ᵥ U - zohDynamicsInitMat M A *ᵥ x₁) :=
  zoh_ivp_unique_leftInv A B hx₁

end Dynamics

/-! ### 2. CGL Root Equation Boundary Factor (Section 2.2.4) -/

namespace Polynomial.Chebyshev
open _root_.Polynomial.Chebyshev

open scoped _root_.Polynomial

/-- Counterexample to `(1 - τ)^2 T'_{N-1}(τ) = 0` for CGL nodes: for every `N ≥ 2`, the initial
CGL node `τ = cglNode N ⟨0, _⟩ = -1 ∈ [-1, 1]` is a root of `(1 - X^2) T'_{N-1}(X)`, whereas
`((1 - X)^2 * T'_{N-1}(X)).eval (-1) = 4 * (-1)^N * (N - 1)^2 ≠ 0`, so `-1` is not a root of
`(1 - X)^2 * T'_{N-1}(X)`. -/
theorem erratum_cgl_root_poly_counterexample {N : ℕ} (hN : 2 ≤ N) :
    let τ : ℝ := cglNode N ⟨0, by omega⟩
    let pBad : ℝ[X] := (1 - Polynomial.X) ^ 2 * (T ℝ (N - 1)).derivative
    let pGood : ℝ[X] := (1 - Polynomial.X ^ 2) * (T ℝ (N - 1)).derivative
    τ = -1 ∧
      τ ∈ Set.Icc (-1 : ℝ) 1 ∧
      pGood.IsRoot τ ∧
      τ ∈ pGood.roots ∧
      pBad.eval τ = 4 * (-1 : ℝ) ^ N * ((N - 1 : ℕ) : ℝ) ^ 2 ∧
      pBad.eval τ ≠ 0 ∧
      ¬ pBad.IsRoot τ ∧
      τ ∉ pBad.roots := by
  intro τ pBad pGood
  have hτ_eq : τ = -1 := cglNode_zero hN
  have hτ_mem : τ ∈ Set.Icc (-1 : ℝ) 1 := cglNode_mem_Icc N ⟨0, by omega⟩
  have hgood_is : pGood.IsRoot τ :=
    (isRoot_one_sub_X_sq_mul_derivative_T_iff hN τ).mpr ⟨⟨0, by omega⟩, rfl⟩
  have hgood_mem : τ ∈ pGood.roots :=
    (mem_roots_one_sub_X_sq_mul_derivative_T_iff hN τ).mpr ⟨⟨0, by omega⟩, rfl⟩
  have hz : ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) := by omega
  have hderiv : (T ℝ ((N : ℤ) - 1)).derivative.eval (-1) =
      (-1 : ℝ) ^ N * ((N - 1 : ℕ) : ℝ) ^ 2 := by
    rw [hz, derivative_T_eval_neg_one (R := ℝ) (N - 1), show N - 1 + 1 = N by omega]
  have heval_bad : pBad.eval τ = 4 * (-1 : ℝ) ^ N * ((N - 1 : ℕ) : ℝ) ^ 2 := by
    rw [hτ_eq]; dsimp only [pBad]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, hderiv]
    norm_num; ring
  have hne : pBad.eval τ ≠ 0 := by
    rw [heval_bad]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero N (by norm_num)))
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
  exact ⟨hτ_eq, hτ_mem, hgood_is, hgood_mem, heval_bad, hne, fun hr ↦ hne hr.eq_zero,
    fun hm ↦ hne (Polynomial.isRoot_of_mem_roots hm).eq_zero⟩

/-- **Repaired CGL root polynomial characterization**: for every `N ≥ 2` and `τ : ℝ`, `τ` belongs
to the root multiset (equivalently, is a root) of `(1 - X^2) * T'_{N-1}(X)` if and only if
`τ = cglNode N k` for some `k : Fin N`. -/
theorem erratum_cgl_root_poly_repaired {N : ℕ} (hN : 2 ≤ N) (τ : ℝ) :
    (τ ∈ ((1 - Polynomial.X ^ 2) * (T ℝ (N - 1)).derivative).roots ↔
      ∃ k : Fin N, cglNode N k = τ) ∧
    (((1 - Polynomial.X ^ 2) * (T ℝ (N - 1)).derivative).IsRoot τ ↔
      ∃ k : Fin N, cglNode N k = τ) :=
  ⟨mem_roots_one_sub_X_sq_mul_derivative_T_iff hN τ,
    isRoot_one_sub_X_sq_mul_derivative_T_iff hN τ⟩

end Polynomial.Chebyshev

/-! ### 3. LGR Integral Form Sign and Nonzero-`Ã` Discrepancy (Section 2.2.4) -/

namespace Dynamics
open _root_.Dynamics

/-- Counterexample to the sign in the LGR integral form (Section 2.2.4) for `Ã = 0`: on the
2-node Legendre–Gauss–Radau grid `τ = Quadrature.lgrNode 2 = ![-1, 1/3]` with collocation point
`c = ![τ 1]`, `t_f = 2`, `n_x = 1`, `Ã = 0`, `B̃ = 1`, `F₂` is invertible, `F₂⁻¹ * F₁ = -1 ≠ 1`,
and for `x₁ = ![1]`, `U = 0`, the true solution `X_{2:} = ![1]` satisfies `F *ᵥ X = G *ᵥ U` whereas
the claimed formula `-(1 ⊗ I) x₁ + F₂⁻¹ G U` evaluates to `![-1] ≠ ![1]`. -/
theorem erratum_lgr_integral_form_sign_counterexample :
    let τ := Quadrature.lgrNode 2
    let sel : Fin 1 → Fin 2 := fun _ ↦ 1
    let c : Fin 1 → ℝ := fun j ↦ τ (sel j)
    let D := Lagrange.collocationDiffMatrix τ c
    let Atilde : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Btilde : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F := pseudoDynamicsMat 2 D sel Atilde
    let G := pseudoInputStackedMat 1 Btilde
    let F₁ : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ := Matrix.of fun p j ↦ F p (⟨0, by decide⟩, j)
    let F₂ : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ :=
      Matrix.of fun p q ↦ F p (⟨q.1.1 + 1, by omega⟩, q.2)
    let onesKronI : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ :=
      (Matrix.replicateCol Unit (1 : Fin 1 → ℝ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)).submatrix
        id (fun j : Fin 1 ↦ ((), j))
    let x₁ : Fin 1 → ℝ := ![1]
    let U : Fin 1 × Fin 1 → ℝ := 0
    let X : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1
    let Xtail : Fin 1 × Fin 1 → ℝ := fun q ↦ X (⟨q.1.1 + 1, by omega⟩, q.2)
    IsUnit F₂ ∧
      F₂⁻¹ * F₁ = -onesKronI ∧
      (F₂⁻¹ * F₁) (0, 0) 0 = -1 ∧
      F₂⁻¹ * F₁ ≠ onesKronI ∧
      (fun i ↦ X (⟨0, by decide⟩, i)) = x₁ ∧
      F *ᵥ X = G *ᵥ U ∧
      Xtail = onesKronI *ᵥ x₁ + F₂⁻¹ *ᵥ (G *ᵥ U) ∧
      -(onesKronI *ᵥ x₁) + F₂⁻¹ *ᵥ (G *ᵥ U) = (fun _ ↦ -1) ∧
      -(onesKronI *ᵥ x₁) + F₂⁻¹ *ᵥ (G *ᵥ U) ≠ Xtail := by
  intro τ sel c D Atilde Btilde F G F₁ F₂ onesKronI x₁ U X Xtail
  have hF_eq : F = ((2 * (2 : ℝ)⁻¹) • D) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show F = pseudoDynamicsMat 2 D sel Atilde from rfl, pseudoDynamicsMat_def]; simp [Atilde]
  have hc_eq : c = fun j : Fin 1 ↦ τ ⟨j.1 + 1, by omega⟩ := by ext j; fin_cases j; rfl
  have hlgr := lgr_integral_form_zero_A (N := 2) (by decide) (n := Fin 1) (tf := 2)
    (by norm_num) G X U
  dsimp only at hlgr
  rw [← hc_eq, ← hF_eq] at hlgr
  obtain ⟨hunit, hinv_eq, hiff⟩ := hlgr
  have hones_eval : ∀ p j, onesKronI p j = 1 := fun ⟨r, i⟩ j ↦ by
    fin_cases r; fin_cases i; fin_cases j; simp [onesKronI]
  have hinv00 : (F₂⁻¹ * F₁) (0, 0) 0 = -1 := by
    rw [hinv_eq, Matrix.neg_apply]; change -onesKronI (0, 0) 0 = -1; rw [hones_eval]
  have hinv_ne : F₂⁻¹ * F₁ ≠ onesKronI := fun heq ↦ by
    have h0 := congr_fun₂ heq (0, 0) 0; rw [hinv00, hones_eval] at h0; norm_num at h0
  have hx1_eq : (fun i ↦ X (⟨0, by decide⟩, i)) = x₁ := by ext i; fin_cases i; rfl
  have hXtail_eq : Xtail = onesKronI *ᵥ x₁ + F₂⁻¹ *ᵥ (G *ᵥ U) := by
    ext ⟨r, i⟩; fin_cases r; fin_cases i
    simp [Xtail, X, U, Matrix.mulVec, dotProduct, hones_eval, x₁]
  have hFX : F *ᵥ X = G *ᵥ U := hiff.mpr (by rw [hx1_eq]; exact hXtail_eq)
  have hbad_eq : -(onesKronI *ᵥ x₁) + F₂⁻¹ *ᵥ (G *ᵥ U) = fun _ ↦ -1 := by
    ext ⟨r, i⟩; fin_cases r; fin_cases i; simp [U, Matrix.mulVec, dotProduct, hones_eval, x₁]
  have hbad_ne : -(onesKronI *ᵥ x₁) + F₂⁻¹ *ᵥ (G *ᵥ U) ≠ Xtail := fun heq ↦ by
    have h0 := congrFun heq (0, 0); rw [hbad_eq] at h0
    change (-1 : ℝ) = X (1, 0) at h0; dsimp only [X] at h0; norm_num at h0
  exact ⟨hunit, hinv_eq, hinv00, hinv_ne, hx1_eq, hFX, hXtail_eq, hbad_eq, hbad_ne⟩

/-- Counterexample to `F₂⁻¹ F₁ = ±(1 ⊗ I)` and `eq:lgr_integral_form` for nonzero `Ã`: on the
same 2-node LGR grid (`τ = Quadrature.lgrNode 2`, `c = ![τ 1]`, `t_f = 2`, `n_x = 1`) with
`Ã = [[1]]` and `B̃ = [[1]]`, `F₂` is invertible, `F₂⁻¹ * F₁ = [[3]]` (neither `1 ⊗ I` nor
`-(1 ⊗ I)`), and for `x₁ = ![1]`, `U = 0`, the unique collocation solution `X = (1; -3)`
satisfies `F *ᵥ X = G *ᵥ U` with `X_{2:} = ![-3] ≠ ± ![1]`. -/
theorem erratum_lgr_integral_form_nonzero_A_counterexample :
    let τ := Quadrature.lgrNode 2
    let sel : Fin 1 → Fin 2 := fun _ ↦ 1
    let c : Fin 1 → ℝ := fun j ↦ τ (sel j)
    let D := Lagrange.collocationDiffMatrix τ c
    let Atilde : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
    let Btilde : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
    let F := pseudoDynamicsMat 2 D sel Atilde
    let G := pseudoInputStackedMat 1 Btilde
    let F₁ : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ := Matrix.of fun p j ↦ F p (⟨0, by decide⟩, j)
    let F₂ : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ :=
      Matrix.of fun p q ↦ F p (⟨q.1.1 + 1, by omega⟩, q.2)
    let onesKronI : Matrix (Fin 1 × Fin 1) (Fin 1) ℝ :=
      (Matrix.replicateCol Unit (1 : Fin 1 → ℝ) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)).submatrix
        id (fun j : Fin 1 ↦ ((), j))
    let x₁ : Fin 1 → ℝ := ![1]
    let U : Fin 1 × Fin 1 → ℝ := 0
    let X : Fin 2 × Fin 1 → ℝ := fun p ↦ if p.1 = 0 then 1 else -3
    let Xtail : Fin 1 × Fin 1 → ℝ := fun q ↦ X (⟨q.1.1 + 1, by omega⟩, q.2)
    IsUnit F₂ ∧
      (F₂⁻¹ * F₁) (0, 0) 0 = 3 ∧
      F₂⁻¹ * F₁ ≠ onesKronI ∧
      F₂⁻¹ * F₁ ≠ -onesKronI ∧
      (fun i ↦ X (⟨0, by decide⟩, i)) = x₁ ∧
      F *ᵥ X = G *ᵥ U ∧
      Xtail = -(F₂⁻¹ *ᵥ (F₁ *ᵥ x₁)) + F₂⁻¹ *ᵥ (G *ᵥ U) ∧
      Xtail (0, 0) = -3 ∧
      -(onesKronI *ᵥ x₁) + F₂⁻¹ *ᵥ (G *ᵥ U) ≠ Xtail ∧
      onesKronI *ᵥ x₁ + F₂⁻¹ *ᵥ (G *ᵥ U) ≠ Xtail := by
  intro τ sel c D Atilde Btilde F G F₁ F₂ onesKronI x₁ U X Xtail
  have hτ0 : τ 0 = -1 := Quadrature.lgrNode_two.1
  have hτ1 : τ 1 = 1 / 3 := Quadrature.lgrNode_two.2
  have hd0 : D 0 0 = -3 / 4 := by
    have her : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    simp only [D, Lagrange.collocationDiffMatrix_apply, Lagrange.basis, her, Finset.prod_singleton,
      Lagrange.basisDivisor, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_C,
      c, sel, hτ0, hτ1]; norm_num
  have hd1 : D 0 1 = 3 / 4 := by
    have her : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    simp only [D, Lagrange.collocationDiffMatrix_apply, Lagrange.basis, her, Finset.prod_singleton,
      Lagrange.basisDivisor, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one, Polynomial.eval_C,
      c, sel, hτ0, hτ1]; norm_num
  have hF2_mat : F₂ = Matrix.of fun _ _ : Fin 1 × Fin 1 ↦ (-1 / 4 : ℝ) := by
    ext ⟨a, b⟩ ⟨d, e⟩; fin_cases a; fin_cases b; fin_cases d; fin_cases e
    simp [F₂, F, pseudoDynamicsMat_apply, selMat_apply, sel, Atilde, hd1]; norm_num
  have hF1_mat : F₁ = Matrix.of fun (_ : Fin 1 × Fin 1) (_ : Fin 1) ↦ (-3 / 4 : ℝ) := by
    ext ⟨a, b⟩ e; fin_cases a; fin_cases b; fin_cases e
    simp [F₁, F, pseudoDynamicsMat_apply, selMat_apply, sel, Atilde, hd0]
  have hF2_inv_left : (Matrix.of fun _ _ : Fin 1 × Fin 1 ↦ (-4 : ℝ)) * F₂ = 1 := by
    ext ⟨a, b⟩ ⟨d, e⟩; fin_cases a; fin_cases b; fin_cases d; fin_cases e
    rw [hF2_mat]; simp [Matrix.mul_apply]; norm_num
  have hF2_unit : IsUnit F₂ :=
    (Matrix.isUnit_iff_isUnit_det F₂).mpr
      (Ne.isUnit (Matrix.det_ne_zero_of_left_inverse hF2_inv_left))
  have hF2_inv_eq : F₂⁻¹ = Matrix.of fun _ _ : Fin 1 × Fin 1 ↦ (-4 : ℝ) :=
    Matrix.inv_eq_left_inv hF2_inv_left
  have hprod00 : (F₂⁻¹ * F₁) (0, 0) 0 = 3 := by
    rw [hF2_inv_eq, hF1_mat]; simp [Matrix.mul_apply]; norm_num
  have hones00 : onesKronI (0, 0) 0 = 1 := by simp [onesKronI]
  have hne_pos : F₂⁻¹ * F₁ ≠ onesKronI := fun h ↦ by
    have h0 := congr_fun₂ h (0, 0) 0; rw [hprod00, hones00] at h0; norm_num at h0
  have hne_neg : F₂⁻¹ * F₁ ≠ -onesKronI := fun h ↦ by
    have h0 := congr_fun₂ h (0, 0) 0; rw [hprod00, Matrix.neg_apply, hones00] at h0; norm_num at h0
  have hx1_eq : (fun i ↦ X (⟨0, by decide⟩, i)) = x₁ := by ext i; fin_cases i; simp [X, x₁]
  have hXtail0 : Xtail (0, 0) = -3 := by simp [Xtail, X]
  have hXtail_formula : Xtail = -(F₂⁻¹ *ᵥ (F₁ *ᵥ x₁)) + F₂⁻¹ *ᵥ (G *ᵥ U) := by
    ext ⟨r, i⟩; fin_cases r; fin_cases i; rw [hF2_inv_eq, hF1_mat]
    simp [Xtail, X, U, Matrix.mulVec, dotProduct, x₁]; norm_num
  have hgen := pseudo_ivp_general_A (N := 2) (by decide) F G X U hF2_unit
  have hFX : F *ᵥ X = G *ᵥ U := hgen.mpr (by rw [hx1_eq]; exact hXtail_formula)
  have hones_mv : (onesKronI *ᵥ x₁) (0, 0) = 1 := by
    simp [onesKronI, Matrix.mulVec, dotProduct, x₁]
  have hneg_ne : -(onesKronI *ᵥ x₁) + F₂⁻¹ *ᵥ (G *ᵥ U) ≠ Xtail := fun h ↦ by
    have h0 := congrFun h (0, 0)
    simp only [Pi.add_apply, Pi.neg_apply, U, Matrix.mulVec_zero, hXtail0] at h0
    rw [hones_mv] at h0; norm_num at h0
  have hpos_ne : onesKronI *ᵥ x₁ + F₂⁻¹ *ᵥ (G *ᵥ U) ≠ Xtail := fun h ↦ by
    have h0 := congrFun h (0, 0)
    simp only [Pi.add_apply, U, Matrix.mulVec_zero, hXtail0] at h0
    rw [hones_mv] at h0; norm_num at h0
  exact ⟨hF2_unit, hprod00, hne_pos, hne_neg, hx1_eq, hFX, hXtail_formula, hXtail0, hneg_ne,
    hpos_ne⟩

/-- **Repaired LGR integral form and general-`Ã` collocation IVP formula**:
1. For `Ã = 0` on the `N`-node (`2 ≤ N`, `t_f ≠ 0`) LGR grid, `F₂` is invertible,
   `F₂⁻¹ F₁ = -(1 ⊗ I_n)`, and `F X = G U ↔ X_{2:} = +(1 ⊗ I_n) x₁ + F₂⁻¹ G U`.
2. For general `Ã`, whenever `F₂` is invertible (`IsUnit F₂`),
   `F X = G U ↔ X_{2:} = -F₂⁻¹ F₁ x₁ + F₂⁻¹ G U`. -/
theorem erratum_lgr_integral_form_repaired {N : ℕ} (hN : 2 ≤ N) {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] {tf : ℝ} (htf : tf ≠ 0) :
    (let τ := Quadrature.lgrNode N
    let sel : Fin (N - 1) → Fin N := fun j ↦ ⟨j.1 + 1, by omega⟩
    let D := Lagrange.collocationDiffMatrix τ (fun j ↦ τ (sel j))
    let F₀ := pseudoDynamicsMat tf D sel (0 : Matrix n n ℝ)
    let F1₀ : Matrix (Fin (N - 1) × n) n ℝ := Matrix.of fun p j ↦ F₀ p (⟨0, by omega⟩, j)
    let F2₀ : Matrix (Fin (N - 1) × n) (Fin (N - 1) × n) ℝ :=
      Matrix.of fun p q ↦ F₀ p (⟨q.1.1 + 1, by omega⟩, q.2)
    let onesKronI : Matrix (Fin (N - 1) × n) n ℝ :=
      (Matrix.replicateCol Unit (1 : Fin (N - 1) → ℝ) ⊗ₖ (1 : Matrix n n ℝ)).submatrix
        id (fun j : n ↦ ((), j))
    IsUnit F2₀ ∧ F2₀⁻¹ * F1₀ = -onesKronI ∧
      ∀ (G : Matrix (Fin (N - 1) × n) (Fin (N - 1) × m) ℝ)
        (X : Fin N × n → ℝ) (U : Fin (N - 1) × m → ℝ),
        F₀ *ᵥ X = G *ᵥ U ↔
          (fun q : Fin (N - 1) × n ↦ X (⟨q.1.1 + 1, by omega⟩, q.2)) =
            onesKronI *ᵥ (fun i ↦ X (⟨0, by omega⟩, i)) + F2₀⁻¹ *ᵥ (G *ᵥ U)) ∧
    (∀ (F : Matrix (Fin (N - 1) × n) (Fin N × n) ℝ)
      (G : Matrix (Fin (N - 1) × n) (Fin (N - 1) × m) ℝ)
      (X : Fin N × n → ℝ) (U : Fin (N - 1) × m → ℝ),
      let F1 : Matrix (Fin (N - 1) × n) n ℝ := Matrix.of fun p j ↦ F p (⟨0, by omega⟩, j)
      let F2 : Matrix (Fin (N - 1) × n) (Fin (N - 1) × n) ℝ :=
        Matrix.of fun p q ↦ F p (⟨q.1.1 + 1, by omega⟩, q.2)
      IsUnit F2 →
        (F *ᵥ X = G *ᵥ U ↔
          (fun q : Fin (N - 1) × n ↦ X (⟨q.1.1 + 1, by omega⟩, q.2)) =
            -(F2⁻¹ *ᵥ (F1 *ᵥ (fun i ↦ X (⟨0, by omega⟩, i)))) + F2⁻¹ *ᵥ (G *ᵥ U))) := by
  refine ⟨?_, fun F G X U hUnit ↦ pseudo_ivp_general_A hN F G X U hUnit⟩
  intro τ sel D F₀ F1₀ F2₀ onesKronI
  have hF₀_eq : F₀ = ((2 * tf⁻¹) • D) ⊗ₖ (1 : Matrix n n ℝ) := by
    rw [show F₀ = pseudoDynamicsMat tf D sel (0 : Matrix n n ℝ) from rfl, pseudoDynamicsMat_def]
    simp
  have hbase := lgr_integral_form_zero_A hN htf
    (1 : Matrix (Fin (N - 1) × n) (Fin (N - 1) × n) ℝ) (0 : Fin N × n → ℝ) 0
  dsimp only at hbase; rw [← hF₀_eq] at hbase
  obtain ⟨hunit, hinv_eq, _⟩ := hbase
  refine ⟨hunit, hinv_eq, fun G X U ↦ ?_⟩
  have hgen := pseudo_ivp_general_A hN F₀ G X U hunit
  dsimp only at hgen
  refine hgen.trans ?_
  change (fun q : Fin (N - 1) × n ↦ X (⟨q.1.1 + 1, by omega⟩, q.2)) =
      -(F2₀⁻¹ *ᵥ (F1₀ *ᵥ (fun i ↦ X (⟨0, by omega⟩, i)))) + F2₀⁻¹ *ᵥ (G *ᵥ U) ↔
    (fun q : Fin (N - 1) × n ↦ X (⟨q.1.1 + 1, by omega⟩, q.2)) =
      onesKronI *ᵥ (fun i ↦ X (⟨0, by omega⟩, i)) + F2₀⁻¹ *ᵥ (G *ᵥ U)
  rw [Matrix.mulVec_mulVec, hinv_eq, Matrix.neg_mulVec, neg_neg]

/-! ### 4. Rendezvous Terminal Velocity Discrepancy (Section 3.2) -/

private lemma circularKeplerianOrbit_facts (R ω t : ℝ) (hR : 0 < R) :
    let rHat : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ WithLp.toLp 2 ![R * Real.cos (ω * s), R * Real.sin (ω * s), 0]
    let vHat : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s ↦ WithLp.toLp 2 ![-(R * ω * Real.sin (ω * s)), R * ω * Real.cos (ω * s), 0]
    Continuous rHat ∧ ‖rHat t‖ = R ∧ HasDerivAt rHat (vHat t) t ∧
      HasDerivAt vHat (-(ω ^ 2 * R ^ 3 * ‖rHat t‖⁻¹ ^ 3) • rHat t) t ∧
      (rHat t).ofLp ⬝ᵥ (vHat t).ofLp = 0 ∧ (rHat t).ofLp ⬝ᵥ (rHat t).ofLp = R ^ 2 ∧
      inner ℝ (rHat t) (vHat t) = 0 ∧ inner ℝ (rHat t) (rHat t) = R ^ 2 := by
  intro rHat vHat
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hr_lin : ∀ s : ℝ, rHat s = (R * Real.cos (ω * s)) • e0 + (R * Real.sin (ω * s)) • e1 :=
    fun s ↦ by ext i; fin_cases i <;> simp [rHat, e0, e1]
  have hv_lin : ∀ s : ℝ,
      vHat s = (-(R * ω * Real.sin (ω * s))) • e0 + (R * ω * Real.cos (ω * s)) • e1 :=
    fun s ↦ by ext i; fin_cases i <;> simp [vHat, e0, e1]
  have hcont : Continuous rHat := by
    have hfn : rHat = fun s ↦ (R * Real.cos (ω * s)) • e0 + (R * Real.sin (ω * s)) • e1 :=
      funext hr_lin
    rw [hfn]; fun_prop
  have hnorm_sq : ‖rHat t‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [rHat, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (ω * t)]
  have hnorm : ‖rHat t‖ = R := by
    rw [← Real.sqrt_sq (norm_nonneg (rHat t)), hnorm_sq, Real.sqrt_sq hR.le]
  have hωt : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hderiv_r : HasDerivAt rHat (vHat t) t := by
    have hcos := ((Real.hasDerivAt_cos (ω * t)).comp t hωt).const_mul R
    have hsin := ((Real.hasDerivAt_sin (ω * t)).comp t hωt).const_mul R
    refine ((hcos.smul_const e0).add (hsin.smul_const e1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hr_lin) |>.congr_deriv ?_
    rw [hv_lin t]; congr 1 <;> [congr 1; congr 1] <;> ring
  have hderiv_v : HasDerivAt vHat (-(ω ^ 2 * R ^ 3 * ‖rHat t‖⁻¹ ^ 3) • rHat t) t := by
    have hsin := (((Real.hasDerivAt_sin (ω * t)).comp t hωt).const_mul (R * ω)).neg
    have hcos := ((Real.hasDerivAt_cos (ω * t)).comp t hωt).const_mul (R * ω)
    refine ((hsin.smul_const e0).add (hcos.smul_const e1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by rw [hv_lin s]; simp [neg_smul]) |>.congr_deriv ?_
    rw [hnorm, hr_lin t, show ω ^ 2 * R ^ 3 * R⁻¹ ^ 3 = ω ^ 2 by field_simp [hR.ne'],
      smul_add, smul_smul, smul_smul]
    congr 1 <;> [congr 1; congr 1] <;> ring
  have hdot_rv : (rHat t).ofLp ⬝ᵥ (vHat t).ofLp = 0 := by
    simp only [rHat, vHat, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hdot_rr : (rHat t).ofLp ⬝ᵥ (rHat t).ofLp = R ^ 2 := by
    simp only [rHat, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [Real.sin_sq_add_cos_sq (ω * t)]
  exact ⟨hcont, hnorm, hderiv_r, hderiv_v, hdot_rv, hdot_rr,
    by rw [EuclideanSpace.inner_eq_star_dotProduct]; simpa [dotProduct_comm] using hdot_rv,
    by rw [EuclideanSpace.inner_eq_star_dotProduct]; simpa using hdot_rr⟩

/-- Counterexample to `ṙ(t_f) = r̂(t_f)` in Section 3.2 (rendezvous terminal constraint):
for any circular Keplerian target orbit `r̂(t) = (R cos(ω t), R sin(ω t), 0)` with `R > 0`, `ω > 0`,
and any final time `t_f ≥ 0`, the docked unforced chaser `r = r̂`, `T = 0` solves the Keplerian
rendezvous dynamics (`μ = ω² R³ > 0`, `‖deriv r̂ t_f‖ = R ω > 0`) and matches terminal position
and velocity (`r(t_f) = r̂(t_f)` and `HasDerivAt r (deriv r̂ t_f) t_f`), yet `deriv r t_f ≠ r̂(t_f)`
because `r̂(t_f) ⬝ᵥ deriv r̂ t_f = 0 ≠ R² = r̂(t_f) ⬝ᵥ r̂(t_f)`. -/
theorem erratum_rendezvous_terminal_vel_counterexample {R ω tf : ℝ} (hR : 0 < R) (hω : 0 < ω)
    (htf : 0 ≤ tf) :
    let μ : ℝ := ω ^ 2 * R ^ 3
    let rHat : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ WithLp.toLp 2 ![R * Real.cos (ω * t), R * Real.sin (ω * t), 0]
    let r : ℝ → EuclideanSpace ℝ (Fin 3) := rHat
    let T : ℝ → EuclideanSpace ℝ (Fin 3) := 0
    let m : ℝ → ℝ := fun _ ↦ 1
    0 < μ ∧
      (∀ t ∈ Set.Icc 0 tf,
        ‖r t‖ = R ∧
        HasDerivAt r (deriv rHat t) t ∧
        HasDerivAt (deriv rHat) (-(μ * ‖r t‖⁻¹ ^ 3) • r t + (m t)⁻¹ • T t) t ∧
        HasDerivAt m (-(0 : ℝ) * ‖T t‖) t ∧
        ‖T t‖ ≤ 1) ∧
      r tf = rHat tf ∧
      HasDerivAt r (deriv rHat tf) tf ∧
      0 < ‖deriv rHat tf‖ ∧
      (rHat tf).ofLp ⬝ᵥ (deriv rHat tf).ofLp = 0 ∧
      (rHat tf).ofLp ⬝ᵥ (rHat tf).ofLp = R ^ 2 ∧
      inner ℝ (rHat tf) (deriv rHat tf) = 0 ∧
      inner ℝ (rHat tf) (rHat tf) = R ^ 2 ∧
      deriv r tf ≠ rHat tf := by
  intro μ rHat r T m
  have hdr_fn : ∀ s : ℝ, deriv rHat s =
      WithLp.toLp 2 ![-(R * ω * Real.sin (ω * s)), R * ω * Real.cos (ω * s), 0] :=
    fun s ↦ (circularKeplerianOrbit_facts R ω s hR).2.2.1.deriv
  have hode : ∀ t ∈ Set.Icc 0 tf,
      ‖r t‖ = R ∧
      HasDerivAt r (deriv rHat t) t ∧
      HasDerivAt (deriv rHat) (-(μ * ‖r t‖⁻¹ ^ 3) • r t + (m t)⁻¹ • T t) t ∧
      HasDerivAt m (-(0 : ℝ) * ‖T t‖) t ∧
      ‖T t‖ ≤ 1 := fun t _ ↦ by
    obtain ⟨_, hn, hdr, hdv, _⟩ := circularKeplerianOrbit_facts R ω t hR
    refine ⟨hn, (hdr_fn t).symm ▸ hdr, ?_, by simpa [T] using hasDerivAt_const t (1 : ℝ),
      by simp [T]⟩
    rw [show deriv rHat = fun s ↦
      WithLp.toLp 2 ![-(R * ω * Real.sin (ω * s)), R * ω * Real.cos (ω * s), 0] from funext hdr_fn]
    simpa [T, μ, r] using hdv
  have htf_ode := (hode tf (Set.right_mem_Icc.mpr htf)).2.1
  obtain ⟨_, _, hdr_tf, _, hdot_rv, hdot_rr, hinner_rv, hinner_rr⟩ :=
    circularKeplerianOrbit_facts R ω tf hR
  have hderiv_tf := hdr_tf.deriv
  have hrv : inner ℝ (rHat tf) (deriv rHat tf) = 0 := hderiv_tf ▸ hinner_rv
  have hspeed_pos : 0 < ‖deriv rHat tf‖ := by
    have hsq : ‖deriv rHat tf‖ ^ 2 = (R * ω) ^ 2 := by
      rw [hderiv_tf, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, sq_abs]
      nlinarith [Real.sin_sq_add_cos_sq (ω * tf)]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (mul_pos hR hω).le]
    exact mul_pos hR hω
  exact ⟨mul_pos (sq_pos_of_pos hω) (pow_pos hR 3), hode, rfl, htf_ode, hspeed_pos,
    hderiv_tf ▸ hdot_rv, hdot_rr, hrv, hinner_rr, fun heq ↦ by
      have hcon := congrArg (fun u ↦ inner ℝ (rHat tf) u) heq
      change inner ℝ (rHat tf) (deriv rHat tf) = inner ℝ (rHat tf) (rHat tf) at hcon
      rw [hrv, hinner_rr] at hcon
      nlinarith [sq_pos_of_pos hR]⟩

/-- **Repaired rendezvous terminal velocity condition** (Section 3.2): along the docked unforced
circular Keplerian rendezvous solution
(`r = r̂`, `T = 0`, `m ≡ m₀ > 0`, `μ = ω² R³ > 0`) on `[0, t_f]` (`0 ≤ t_f`), all state, mass,
thrust, cone, and initial conditions hold together with the repaired terminal condition
`r(t_f) = r̂(t_f) ∧ deriv r t_f = deriv r̂ t_f`. -/
theorem erratum_rendezvous_terminal_vel_repaired {R ω tf m₀ α ρ γ : ℝ} (hR : 0 < R)
    (hω : 0 < ω) (htf : 0 ≤ tf) (hm₀ : 0 < m₀) (hρ : 0 ≤ ρ)
    (n : ℝ → EuclideanSpace ℝ (Fin 3)) :
    let μ : ℝ := ω ^ 2 * R ^ 3
    let rHat : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ WithLp.toLp 2 ![R * Real.cos (ω * t), R * Real.sin (ω * t), 0]
    let r : ℝ → EuclideanSpace ℝ (Fin 3) := rHat
    let T : ℝ → EuclideanSpace ℝ (Fin 3) := 0
    let m : ℝ → ℝ := fun _ ↦ m₀
    0 < μ ∧
      tf ∈ Set.Icc 0 tf ∧
      ContinuousOn r (Set.Icc 0 tf) ∧
      (∀ t ∈ Set.Icc 0 tf,
        ‖r t‖ = R ∧
        0 < m t ∧
        HasDerivAt r (deriv rHat t) t ∧
        HasDerivAt (deriv rHat) (-(μ * ‖r t‖⁻¹ ^ 3) • r t + (m t)⁻¹ • T t) t ∧
        HasDerivAt m (-α * ‖T t‖) t ∧
        ‖T t‖ ≤ ρ ∧
        ‖r t - rHat t‖ * Real.cos γ ≤ inner ℝ (r t - rHat t) (n t)) ∧
      m 0 = m₀ ∧
      r 0 = rHat 0 ∧
      deriv r 0 = deriv rHat 0 ∧
      (∫ t in (0 : ℝ)..tf, ‖T t‖) = 0 ∧
      r tf = rHat tf ∧
      deriv r tf = deriv rHat tf := by
  intro μ rHat r T m
  have hdr_fn : ∀ s : ℝ, deriv rHat s =
      WithLp.toLp 2 ![-(R * ω * Real.sin (ω * s)), R * ω * Real.cos (ω * s), 0] :=
    fun s ↦ (circularKeplerianOrbit_facts R ω s hR).2.2.1.deriv
  refine ⟨mul_pos (sq_pos_of_pos hω) (pow_pos hR 3), Set.right_mem_Icc.mpr htf,
    (circularKeplerianOrbit_facts R ω 0 hR).1.continuousOn, fun t _ ↦ ?_,
    rfl, rfl, rfl, by simp [T], rfl, rfl⟩
  obtain ⟨_, hn, hdr, hdv, _⟩ := circularKeplerianOrbit_facts R ω t hR
  refine ⟨hn, hm₀, (hdr_fn t).symm ▸ hdr, ?_, by simpa [T] using hasDerivAt_const t m₀,
    by simpa [T] using hρ, by simp [r]⟩
  rw [show deriv rHat = fun s ↦
    WithLp.toLp 2 ![-(R * ω * Real.sin (ω * s)), R * ω * Real.cos (ω * s), 0] from funext hdr_fn]
  simpa [T, μ, r] using hdv

end Dynamics

end Papers.arxiv_2108_02335
