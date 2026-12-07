module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, Joseph O. Indekeu, "The BLUES
   function method applied to partial differential equations and analytic approximants for
   interface growth under shear", arXiv:2103.08356 (v4), https://arxiv.org/abs/2103.08356, DOI:
   https://doi.org/10.1103/PhysRevResearch.3.033113. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08356.OperatorFramework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical PDE Test Case: Nonlinear Black–Scholes Equation

Formalizes Section 3.3 (`sec:black_scholes`) of Berx and Indekeu (`arXiv:2103.08356v4`) under
standard Lean axioms, comparing the exact solution, Adomian decomposition (ADM), variational
iteration (VIM), Green-function variational iteration (GVIM), and BLUES iteration on the
nonlinear Black–Scholes equation
$$u_t + \frac{1}{2}\sigma^2 s^2 u_{ss}(1 + 2\rho s u_{ss}) + r s u_s - r u = 0.$$

## Source correspondence

- `sec:black_scholes`, equations `(434)`–`(520)` in `BLUESPDE21JulyResub.tex`.

## Formalization Notes

- In equation `(476)` for the first GVIM iterate of the nonlinear Black–Scholes equation, the
  source prints $\mathrm{e}^{-rt}$ in place of $\mathrm{e}^{rt}$ produced by the linear operator
  $\mathcal{L}_t u = u_t - r u$ with Green function $G(t) = \Theta(t)\mathrm{e}^{rt}$.
- In equation `(477)` for the second GVIM iterate, the $\mathrm{e}^{2rt}$ term prints
  $-S_0(4r + \sigma^3)^2/(1024 r^3 \rho)$ in place of $-S_0 \sigma^2 (4r + \sigma^2)^2 /
  (1024 r^3 \rho)$.
- In equation `(516)` for the first BLUES iterate of the nonlinear Black–Scholes equation, the
  source prints $S_0(4r + \sigma^2)/(16r\rho)$ in place of $S_0(4r - \sigma^2)/(16r\rho)$.
- In equation `(518)` for the second BLUES iterate of the nonlinear Black–Scholes equation, the
  source prints the denominator $512 r \rho^3$ in place of $512 r^3 \rho$.
-/

namespace Papers.arxiv_2103_08356

open Filter MeasureTheory intervalIntegral
open scoped Topology

@[expose] public section

/-! ### Helper calculus and algebra lemmas -/

private theorem hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (c * τ)) (Real.exp (c * t) * c) t :=
  ((Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)

private theorem exp_mul_exp_eq {a b c : ℝ} (h : a + b = c) :
    Real.exp a * Real.exp b = Real.exp c := by
  rw [← Real.exp_add, h]

private theorem deriv_bs_spatial (A B C : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (fun z ↦ A * z + B * Real.sqrt z + C) s = A + B / (2 * Real.sqrt s) := by
  have h1 : HasDerivAt (fun z ↦ A * z) A s :=
    ((hasDerivAt_id s).const_mul A).congr_deriv (by ring)
  have h2 : HasDerivAt (fun z ↦ B * Real.sqrt z) (B * (1 / (2 * Real.sqrt s))) s :=
    (Real.hasDerivAt_sqrt hs.ne').const_mul B
  convert ((h1.add h2).add_const C).deriv using 1
  ring

private theorem deriv2_bs_spatial (A B C : ℝ) {s : ℝ} (hs : 0 < s) :
    deriv (fun y ↦ deriv (fun z ↦ A * z + B * Real.sqrt z + C) y) s =
      -B / (4 * s * Real.sqrt s) := by
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h2sq_ne : 2 * Real.sqrt s ≠ 0 := by positivity
  have hev : (fun y ↦ deriv (fun z ↦ A * z + B * Real.sqrt z + C) y) =ᶠ[𝓝 s]
      fun y ↦ A + B / (2 * Real.sqrt y) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    exact deriv_bs_spatial A B C hy
  rw [hev.deriv_eq]
  have hden : HasDerivAt (fun y ↦ 2 * Real.sqrt y) (2 * (1 / (2 * Real.sqrt s))) s :=
    (Real.hasDerivAt_sqrt hs.ne').const_mul 2
  have hquot : HasDerivAt (fun y ↦ B / (2 * Real.sqrt y))
      (B * (-(2 * (1 / (2 * Real.sqrt s))) / (2 * Real.sqrt s) ^ 2)) s := by
    convert (hden.inv h2sq_ne).const_mul B using 1
    ext y; exact div_eq_mul_inv B (2 * Real.sqrt y)
  convert (hquot.const_add A).deriv using 1
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  field_simp
  ring_nf at hsq ⊢; rw [hsq]; ring

private theorem sqrt_mul_piecewise {S0 : ℝ} (hS0 : 0 ≤ S0) (z : ℝ) :
    Real.sqrt (z * S0) = Real.sqrt S0 * Real.sqrt z := by
  by_cases hz : 0 ≤ z
  · rw [Real.sqrt_mul hz S0, mul_comm]
  · have hz_neg : z < 0 := not_le.mp hz
    have hzs : z * S0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz_neg.le hS0
    rw [Real.sqrt_eq_zero_of_nonpos hz_neg.le, Real.sqrt_eq_zero_of_nonpos hzs, mul_zero]

private theorem integral_exp_linear (β t : ℝ) (hβ : β ≠ 0) :
    (∫ s in (0 : ℝ)..t, Real.exp (β * s)) = (Real.exp (β * t) - 1) / β := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (β * τ) / β) (Real.exp (β * s)) s := by
    intro s _
    convert (hasDerivAt_exp_mul β s).div_const β using 1
    field_simp
  have hint : IntervalIntegrable (fun s ↦ Real.exp (β * s)) volume 0 t :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  ring

private theorem integral_lin_poly (a b t : ℝ) :
    (∫ τ in (0 : ℝ)..t, (a + b * τ)) = a * t + b * (t ^ 2 / 2) := by
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ a * u + b * (u ^ 2 / 2)) (a + b * τ) τ := by
    intro τ _
    have h1 : HasDerivAt (fun u ↦ a * u) a τ :=
      ((hasDerivAt_id τ).const_mul a).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * τ) τ := by simpa using hasDerivAt_pow 2 τ
    convert h1.add ((hp2.div_const 2).const_mul b) using 1
    ring
  have hint : IntervalIntegrable (fun τ ↦ a + b * τ) volume 0 t :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 t
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-! ### 3.3 Nonlinear Black-Scholes Equation (`sec:black_scholes`) -/

/-- Nonlinear Black-Scholes PDE operator
$u_t + \frac{1}{2}\sigma^2 s^2 u_{ss}(1 + 2\rho s u_{ss}) + r s u_s - r u$. -/
noncomputable def blackScholesPDE (r σ ρ : ℝ) (u : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  deriv (fun τ ↦ u s τ) t +
    (σ ^ 2 * s ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ u z t) y) s *
      (1 + 2 * ρ * s * deriv (fun y ↦ deriv (fun z ↦ u z t) y) s) +
    r * s * deriv (fun z ↦ u z t) s - r * u s t

theorem blackScholesPDE_def (r σ ρ : ℝ) (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    blackScholesPDE r σ ρ u s t =
      deriv (fun τ ↦ u s τ) t +
        (σ ^ 2 * s ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ u z t) y) s *
          (1 + 2 * ρ * s * deriv (fun y ↦ deriv (fun z ↦ u z t) y) s) +
        r * s * deriv (fun z ↦ u z t) s - r * u s t := rfl

@[simp] theorem blackScholesPDE_apply (r σ ρ : ℝ) (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    blackScholesPDE r σ ρ u s t =
      deriv (fun τ ↦ u s τ) t +
        (σ ^ 2 * s ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ u z t) y) s *
          (1 + 2 * ρ * s * deriv (fun y ↦ deriv (fun z ↦ u z t) y) s) +
        r * s * deriv (fun z ↦ u z t) s - r * u s t := rfl

/-- Initial payoff profile $f(s) = s - \sqrt{s S_0}/\rho - S_0/(4\rho)$ for the nonlinear
Black-Scholes problem. -/
noncomputable def blackScholesIC (ρ S0 s : ℝ) : ℝ :=
  s - Real.sqrt (s * S0) / ρ - S0 / (4 * ρ)

theorem blackScholesIC_def (ρ S0 s : ℝ) :
    blackScholesIC ρ S0 s = s - Real.sqrt (s * S0) / ρ - S0 / (4 * ρ) := rfl

@[simp] theorem blackScholesIC_apply (ρ S0 s : ℝ) :
    blackScholesIC ρ S0 s = s - Real.sqrt (s * S0) / ρ - S0 / (4 * ρ) := rfl

/-- Exact analytical solution of the nonlinear Black-Scholes PDE. -/
noncomputable def blackScholesExact (r σ ρ S0 s t : ℝ) : ℝ :=
  s - (Real.sqrt S0 / ρ) *
    (Real.sqrt s * Real.exp ((r + σ ^ 2 / 4) * t / 2) +
      (Real.sqrt S0 / 4) * Real.exp ((r + σ ^ 2 / 4) * t))

theorem blackScholesExact_def (r σ ρ S0 s t : ℝ) :
    blackScholesExact r σ ρ S0 s t =
      s - (Real.sqrt S0 / ρ) *
        (Real.sqrt s * Real.exp ((r + σ ^ 2 / 4) * t / 2) +
          (Real.sqrt S0 / 4) * Real.exp ((r + σ ^ 2 / 4) * t)) := rfl

@[simp] theorem blackScholesExact_apply (r σ ρ S0 s t : ℝ) :
    blackScholesExact r σ ρ S0 s t =
      s - (Real.sqrt S0 / ρ) *
        (Real.sqrt s * Real.exp ((r + σ ^ 2 / 4) * t / 2) +
          (Real.sqrt S0 / 4) * Real.exp ((r + σ ^ 2 / 4) * t)) := rfl

/-- The exact Black-Scholes solution satisfies $u(s,0) = f(s)$ for $s \ge 0$ and $S_0 \ge 0$. -/
theorem blackScholesExact_at_zero (r σ ρ S0 s : ℝ) (hs : 0 ≤ s) (hS0 : 0 ≤ S0) :
    blackScholesExact r σ ρ S0 s 0 = blackScholesIC ρ S0 s := by
  simp only [blackScholesExact_apply, blackScholesIC_apply, mul_zero, zero_div, Real.exp_zero,
    mul_one, Real.sqrt_mul hs S0]
  have hsq : Real.sqrt S0 ^ 2 = S0 := Real.sq_sqrt hS0
  field_simp
  ring_nf at hsq ⊢; rw [hsq]; ring

private theorem sqrt_sq_cube {s S0 : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) :
    Real.sqrt s ^ 2 = s ∧ Real.sqrt s ^ 3 = s * Real.sqrt s ∧ Real.sqrt S0 ^ 2 = S0 := by
  have h2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  exact ⟨h2, by calc Real.sqrt s ^ 3 = Real.sqrt s ^ 2 * Real.sqrt s := by ring
    _ = s * Real.sqrt s := by rw [h2], Real.sq_sqrt hS0⟩

private theorem blackScholesPDE_spatial_form (r σ ρ : ℝ) (A B C : ℝ → ℝ) {s : ℝ}
    (hs : 0 < s) (t : ℝ) :
    blackScholesPDE r σ ρ (fun z τ ↦ A τ * z + B τ * Real.sqrt z + C τ) s t =
      deriv (fun τ ↦ A τ * s + B τ * Real.sqrt s + C τ) t +
        (σ ^ 2 * s ^ 2 / 2) * (-B t / (4 * s * Real.sqrt s)) *
          (1 + 2 * ρ * s * (-B t / (4 * s * Real.sqrt s))) +
        r * s * (A t + B t / (2 * Real.sqrt s)) -
        r * (A t * s + B t * Real.sqrt s + C t) := by
  rw [blackScholesPDE_apply, deriv_bs_spatial _ _ _ hs, deriv2_bs_spatial _ _ _ hs]

/-- The exact Black-Scholes solution satisfies the nonlinear Black-Scholes PDE for $s > 0$,
$S_0 \ge 0$, and $\rho \neq 0$. -/
theorem blackScholesExact_solves_pde {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) (hρ : ρ ≠ 0)
    (t : ℝ) :
    blackScholesPDE r σ ρ (blackScholesExact r σ ρ S0) s t = 0 := by
  set α : ℝ := r + σ ^ 2 / 4
  have heq : blackScholesExact r σ ρ S0 = fun z τ ↦
      1 * z + (-(Real.sqrt S0 / ρ) * Real.exp (α * τ / 2)) * Real.sqrt z +
        (-(Real.sqrt S0 / ρ) * (Real.sqrt S0 / 4) * Real.exp (α * τ)) := by
    ext z τ; rw [blackScholesExact_apply]; dsimp [α]; ring
  rw [heq, blackScholesPDE_spatial_form r σ ρ _ _ _ hs t]
  have hdt : HasDerivAt
      (fun τ ↦ 1 * s + (-(Real.sqrt S0 / ρ) * Real.exp (α * τ / 2)) * Real.sqrt s +
        (-(Real.sqrt S0 / ρ) * (Real.sqrt S0 / 4) * Real.exp (α * τ)))
      (-(Real.sqrt S0 / ρ) * (Real.exp (α * t / 2) * (α / 2)) * Real.sqrt s +
        -(Real.sqrt S0 / ρ) * (Real.sqrt S0 / 4) * (Real.exp (α * t) * α)) t := by
    have he1 : HasDerivAt (fun τ ↦ Real.exp (α * τ / 2)) (Real.exp (α * t / 2) * (α / 2)) t := by
      have hlin : HasDerivAt (fun τ ↦ α * τ / 2) (α / 2) t :=
        (((hasDerivAt_id t).const_mul α).div_const 2).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp _).comp t hlin
    have h1 := ((he1.const_mul (-(Real.sqrt S0 / ρ))).mul_const (Real.sqrt s)).const_add (1 * s)
    have h2 := (hasDerivAt_exp_mul α t).const_mul (-(Real.sqrt S0 / ρ) * (Real.sqrt S0 / 4))
    exact (h1.fun_add h2).congr_deriv (by ring)
  rw [hdt.deriv]
  have hexp_sq : Real.exp (α * t / 2) ^ 2 = Real.exp (α * t) := by
    rw [sq, exp_mul_exp_eq (by ring : α * t / 2 + α * t / 2 = α * t)]
  obtain ⟨hsq_s, hcube_s, hsq_S0⟩ := sqrt_sq_cube hs hS0
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  field_simp
  dsimp [α] at hexp_sq ⊢
  ring_nf at hexp_sq hsq_s hcube_s hsq_S0 ⊢
  rw [hexp_sq, hsq_s, hcube_s, hsq_S0]; ring

/-- Residual operator $\mathcal{R}_s u = -\frac{1}{2}\sigma^2 s^2 u_{ss}(1 + 2\rho s u_{ss})
- r s u_s$ for the BLUES split $\mathcal{L}_t u = u_t - r u$. -/
noncomputable def blackScholesResidual (r σ ρ : ℝ) (u : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  -(σ ^ 2 * s ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ u z t) y) s *
      (1 + 2 * ρ * s * deriv (fun y ↦ deriv (fun z ↦ u z t) y) s) -
    r * s * deriv (fun z ↦ u z t) s
theorem blackScholesResidual_def (r σ ρ : ℝ) (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    blackScholesResidual r σ ρ u s t =
      -(σ ^ 2 * s ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ u z t) y) s *
          (1 + 2 * ρ * s * deriv (fun y ↦ deriv (fun z ↦ u z t) y) s) -
        r * s * deriv (fun z ↦ u z t) s := rfl
@[simp] theorem blackScholesResidual_apply (r σ ρ : ℝ) (u : ℝ → ℝ → ℝ) (s t : ℝ) :
    blackScholesResidual r σ ρ u s t =
      -(σ ^ 2 * s ^ 2 / 2) * deriv (fun y ↦ deriv (fun z ↦ u z t) y) s *
          (1 + 2 * ρ * s * deriv (fun y ↦ deriv (fun z ↦ u z t) y) s) -
        r * s * deriv (fun z ↦ u z t) s := rfl

private theorem blackScholesResidual_congr_Ioi (r σ ρ : ℝ) {u₁ u₂ : ℝ → ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (t : ℝ) (h : ∀ z : ℝ, 0 < z → u₁ z t = u₂ z t) :
    blackScholesResidual r σ ρ u₁ s t = blackScholesResidual r σ ρ u₂ s t := by
  have h1 : (fun z ↦ u₁ z t) =ᶠ[𝓝 s] fun z ↦ u₂ z t := by
    filter_upwards [Ioi_mem_nhds hs] with z hz using h z hz
  have h2 : (fun y ↦ deriv (fun z ↦ u₁ z t) y) =ᶠ[𝓝 s] fun y ↦ deriv (fun z ↦ u₂ z t) y := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    have hy' : (fun z ↦ u₁ z t) =ᶠ[𝓝 y] fun z ↦ u₂ z t := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using h z hz
    exact hy'.deriv_eq
  rw [blackScholesResidual_apply, blackScholesResidual_apply, h1.deriv_eq, h2.deriv_eq]

private theorem blackScholesResidual_spatial_form (r σ ρ : ℝ) (A B C : ℝ → ℝ) {s : ℝ}
    (hs : 0 < s) (t : ℝ) :
    blackScholesResidual r σ ρ (fun z τ ↦ A τ * z + B τ * Real.sqrt z + C τ) s t =
      -(σ ^ 2 * s ^ 2 / 2) * (-B t / (4 * s * Real.sqrt s)) *
          (1 + 2 * ρ * s * (-B t / (4 * s * Real.sqrt s))) -
        r * s * (A t + B t / (2 * Real.sqrt s)) := by
  rw [blackScholesResidual_apply, deriv_bs_spatial _ _ _ hs, deriv2_bs_spatial _ _ _ hs]

/-- Zeroth BLUES approximant $u^{(0)}(s,t) = f(s)\mathrm{e}^{rt}$ for the nonlinear
Black-Scholes equation. -/
theorem bluesOdeIter_blackScholes_zero (r σ ρ S0 s t : ℝ) :
    bluesOdeIter (-r) (blackScholesResidual r σ ρ) (blackScholesIC ρ S0) 0 s t =
      (s - Real.sqrt (s * S0) / ρ - S0 / (4 * ρ)) * Real.exp (r * t) := by
  simp [blackScholesIC_apply]

/-- First BLUES approximant $u^{(1)}(s,t)$ for the nonlinear Black-Scholes equation (with the
corrected numerator $4r - \sigma^2$ in the $S_0\mathrm{e}^{rt}$ term). -/
theorem bluesOdeIter_blackScholes_one {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) (hr : r ≠ 0)
    (hρ : ρ ≠ 0) (t : ℝ) :
    bluesOdeIter (-r) (blackScholesResidual r σ ρ) (blackScholesIC ρ S0) 1 s t =
      (s - Real.sqrt (s * S0) / ρ - S0 * (4 * r - σ ^ 2) / (16 * r * ρ)) * Real.exp (r * t) -
        (r * s - (4 * r - σ ^ 2) / (8 * ρ) * Real.sqrt (s * S0)) * Real.exp (r * t) * t -
        σ ^ 2 * S0 / (16 * r * ρ) * Real.exp (2 * r * t) := by
  rw [bluesOdeIter_succ, bluesOdeStep_apply]
  have hres : ∀ τ : ℝ,
      Real.exp (-(-r) * (t - τ)) *
        blackScholesResidual r σ ρ
          (bluesOdeIter (-r) (blackScholesResidual r σ ρ) (blackScholesIC ρ S0) 0) s τ =
      ((-r * s + (4 * r - σ ^ 2) / (8 * ρ) * Real.sqrt (s * S0)) * Real.exp (r * t)) -
        (σ ^ 2 * S0 / (16 * ρ) * Real.exp (r * t)) * Real.exp (r * τ) := by
    intro τ
    have heq : bluesOdeIter (-r) (blackScholesResidual r σ ρ) (blackScholesIC ρ S0) 0 =
        fun z u ↦ Real.exp (r * u) * z +
          (-(Real.sqrt S0 / ρ) * Real.exp (r * u)) * Real.sqrt z +
          (-(S0 / (4 * ρ)) * Real.exp (r * u)) := by
      ext z u; rw [bluesOdeIter_blackScholes_zero, sqrt_mul_piecewise hS0 z]; ring
    rw [heq, blackScholesResidual_spatial_form r σ ρ _ _ _ hs τ, sqrt_mul_piecewise hS0 s]
    obtain ⟨hsq_s, hcube_s, hsq_S0⟩ := sqrt_sq_cube hs hS0
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hexp_split : Real.exp (-(-r) * (t - τ)) = Real.exp (r * t) * Real.exp (-(r * τ)) :=
      (exp_mul_exp_eq (by ring : r * t + -(r * τ) = -(-r) * (t - τ))).symm
    have hcancel1 : ∀ a : ℝ, a * Real.exp (-(r * τ)) * Real.exp (r * τ) = a := fun a ↦ by
      rw [mul_assoc, exp_mul_exp_eq (by ring : -(r * τ) + r * τ = 0), Real.exp_zero, mul_one]
    have hcancel2 : ∀ a : ℝ,
        a * Real.exp (-(r * τ)) * Real.exp (r * τ) ^ 2 = a * Real.exp (r * τ) :=
      fun a ↦ by rw [sq, ← mul_assoc, hcancel1]
    rw [hexp_split]
    field_simp
    ring_nf at hsq_s hcube_s hsq_S0 ⊢
    simp only [hsq_s, hcube_s, hsq_S0, hcancel1, hcancel2]; ring
  have hint_eq :
      (∫ τ in (0 : ℝ)..t,
        Real.exp (-(-r) * (t - τ)) *
          blackScholesResidual r σ ρ
            (bluesOdeIter (-r) (blackScholesResidual r σ ρ) (blackScholesIC ρ S0) 0) s τ) =
      (∫ _τ in (0 : ℝ)..t,
        ((-r * s + (4 * r - σ ^ 2) / (8 * ρ) * Real.sqrt (s * S0)) * Real.exp (r * t))) -
      (σ ^ 2 * S0 / (16 * ρ) * Real.exp (r * t)) * ∫ τ in (0 : ℝ)..t, Real.exp (r * τ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · exact intervalIntegral.integral_congr fun τ _ ↦ hres τ
    · exact intervalIntegrable_const
    · exact (Continuous.const_mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)) _).intervalIntegrable 0 t
  rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    integral_exp_linear r t hr, blackScholesIC_apply]
  field_simp
  have hexp_dbl : Real.exp (r * t) ^ 2 = Real.exp (r * t * 2) := by
    rw [sq, exp_mul_exp_eq (by ring : r * t + r * t = r * t * 2)]
  ring_nf; rw [hexp_dbl]; ring

private theorem integral_poly_mul_exp (c0 c1 c2 r t : ℝ) (hr : r ≠ 0) :
    (∫ τ in (0 : ℝ)..t, (c0 + c1 * τ + c2 * τ ^ 2) * Real.exp (r * τ)) =
      (c2 / r * t ^ 2 + (c1 / r - 2 * c2 / r ^ 2) * t +
        (c0 / r - c1 / r ^ 2 + 2 * c2 / r ^ 3)) * Real.exp (r * t) -
      (c0 / r - c1 / r ^ 2 + 2 * c2 / r ^ 3) := by
  set F : ℝ → ℝ := fun τ ↦
    (c2 / r * τ ^ 2 + (c1 / r - 2 * c2 / r ^ 2) * τ +
      (c0 / r - c1 / r ^ 2 + 2 * c2 / r ^ 3)) * Real.exp (r * τ)
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F ((c0 + c1 * τ + c2 * τ ^ 2) * Real.exp (r * τ)) τ := by
    intro τ _
    have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * τ) τ := by simpa using hasDerivAt_pow 2 τ
    have hpoly : HasDerivAt
        (fun u ↦ c2 / r * u ^ 2 + (c1 / r - 2 * c2 / r ^ 2) * u +
          (c0 / r - c1 / r ^ 2 + 2 * c2 / r ^ 3))
        (c2 / r * (2 * τ) + (c1 / r - 2 * c2 / r ^ 2)) τ := by
      simpa using ((hp2.const_mul (c2 / r)).add
        ((hasDerivAt_id τ).const_mul (c1 / r - 2 * c2 / r ^ 2))).add_const
        (c0 / r - c1 / r ^ 2 + 2 * c2 / r ^ 3)
    convert hpoly.mul (hasDerivAt_exp_mul r τ) using 1
    field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  dsimp [F]; simp

/-- Second BLUES approximant $u^{(2)}(s,t)$ for the nonlinear Black-Scholes equation (with the
corrected denominator $512 r^3 \rho$ in the leading constant term). -/
theorem bluesOdeIter_blackScholes_two {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) (hr : r ≠ 0)
    (hρ : ρ ≠ 0) (t : ℝ) :
    bluesOdeIter (-r) (blackScholesResidual r σ ρ) (blackScholesIC ρ S0) 2 s t =
      (s - Real.sqrt (s * S0) / ρ -
          S0 * (4 * r - σ ^ 2) ^ 2 * (8 * r - σ ^ 2) / (512 * r ^ 3 * ρ)) * Real.exp (r * t) -
        (r * s - (4 * r - σ ^ 2) / (8 * ρ) * Real.sqrt (s * S0)) * Real.exp (r * t) * t +
        (r ^ 2 * s - (4 * r - σ ^ 2) ^ 2 / (64 * ρ) * Real.sqrt (s * S0)) *
          (Real.exp (r * t) * t ^ 2 / 2) -
        S0 * ((80 * r ^ 2 * σ ^ 2 - 16 * r * σ ^ 4 + σ ^ 6) / (512 * r ^ 3 * ρ)) *
          Real.exp (2 * r * t) +
        S0 * ((48 * r ^ 2 * σ ^ 2 - 16 * r * σ ^ 4 + σ ^ 6) / (512 * r ^ 2 * ρ)) *
          Real.exp (2 * r * t) * t -
        S0 * ((σ ^ 2 * (4 * r - σ ^ 2) ^ 2) / (512 * r * ρ)) *
          (Real.exp (2 * r * t) * t ^ 2 / 2) := by
  rw [bluesOdeIter_succ, bluesOdeStep_apply]
  set c0 : ℝ := -σ ^ 2 * S0 / (16 * ρ)
  set c1 : ℝ := σ ^ 2 * S0 * (4 * r - σ ^ 2) / (64 * ρ)
  set c2 : ℝ := -σ ^ 2 * S0 * (4 * r - σ ^ 2) ^ 2 / (1024 * ρ)
  have hres : ∀ τ : ℝ,
      Real.exp (-(-r) * (t - τ)) *
        blackScholesResidual r σ ρ
          (bluesOdeIter (-r) (blackScholesResidual r σ ρ) (blackScholesIC ρ S0) 1) s τ =
      Real.exp (r * t) *
        ((-r * s + (4 * r - σ ^ 2) / (8 * ρ) * Real.sqrt (s * S0)) +
          (r ^ 2 * s - (4 * r - σ ^ 2) ^ 2 / (64 * ρ) * Real.sqrt (s * S0)) * τ) +
      Real.exp (r * t) * ((c0 + c1 * τ + c2 * τ ^ 2) * Real.exp (r * τ)) := by
    intro τ
    have hcongr := blackScholesResidual_congr_Ioi r σ ρ hs τ
      (u₁ := bluesOdeIter (-r) (blackScholesResidual r σ ρ) (blackScholesIC ρ S0) 1)
      (u₂ := fun z u ↦
        ((1 - r * u) * Real.exp (r * u)) * z +
        ((-Real.sqrt S0 / ρ + (4 * r - σ ^ 2) / (8 * ρ) * Real.sqrt S0 * u) *
          Real.exp (r * u)) * Real.sqrt z +
        (-S0 * (4 * r - σ ^ 2) / (16 * r * ρ) * Real.exp (r * u) -
          σ ^ 2 * S0 / (16 * r * ρ) * Real.exp (2 * r * u)))
      fun z hz ↦ by
        rw [bluesOdeIter_blackScholes_one hz hS0 hr hρ τ, sqrt_mul_piecewise hS0 z]; ring
    rw [hcongr, blackScholesResidual_spatial_form r σ ρ _ _ _ hs τ, sqrt_mul_piecewise hS0 s]
    obtain ⟨hsq_s, hcube_s, hsq_S0⟩ := sqrt_sq_cube hs hS0
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hexp_split : Real.exp (-(-r) * (t - τ)) = Real.exp (r * t) * Real.exp (-(r * τ)) :=
      (exp_mul_exp_eq (by ring : r * t + -(r * τ) = -(-r) * (t - τ))).symm
    have hcancel1 : ∀ a : ℝ, a * Real.exp (-(r * τ)) * Real.exp (r * τ) = a := fun a ↦ by
      rw [mul_assoc, exp_mul_exp_eq (by ring : -(r * τ) + r * τ = 0), Real.exp_zero, mul_one]
    have hcancel2 : ∀ a : ℝ,
        a * Real.exp (-(r * τ)) * Real.exp (r * τ) ^ 2 = a * Real.exp (r * τ) :=
      fun a ↦ by rw [sq, ← mul_assoc, hcancel1]
    rw [hexp_split]
    dsimp [c0, c1, c2]; field_simp
    ring_nf at hsq_s hcube_s hsq_S0 ⊢
    simp only [hsq_s, hcube_s, hsq_S0, hcancel1, hcancel2]; ring
  have hint_eq :
      (∫ τ in (0 : ℝ)..t,
        Real.exp (-(-r) * (t - τ)) *
          blackScholesResidual r σ ρ
            (bluesOdeIter (-r) (blackScholesResidual r σ ρ) (blackScholesIC ρ S0) 1) s τ) =
      Real.exp (r * t) *
        (∫ τ in (0 : ℝ)..t,
          ((-r * s + (4 * r - σ ^ 2) / (8 * ρ) * Real.sqrt (s * S0)) +
            (r ^ 2 * s - (4 * r - σ ^ 2) ^ 2 / (64 * ρ) * Real.sqrt (s * S0)) * τ)) +
      Real.exp (r * t) *
        ∫ τ in (0 : ℝ)..t, (c0 + c1 * τ + c2 * τ ^ 2) * Real.exp (r * τ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr fun τ _ ↦ hres τ
    · exact Continuous.intervalIntegrable (by fun_prop) 0 t
    · exact Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [hint_eq, integral_lin_poly, integral_poly_mul_exp c0 c1 c2 r t hr, blackScholesIC_apply]
  dsimp [c0, c1, c2]; field_simp
  have hexp_dbl : Real.exp (r * t) ^ 2 = Real.exp (r * t * 2) := by
    rw [sq, exp_mul_exp_eq (by ring : r * t + r * t = r * t * 2)]
  ring_nf; rw [hexp_dbl]; ring

/-- The corrected second BLUES approximant preserves the initial condition $u^{(2)}(s,0) = f(s)$
for $s > 0$, $S_0 \ge 0$, $r \neq 0$, and $\rho \neq 0$. -/
theorem bluesOdeIter_blackScholes_two_at_zero {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0)
    (hr : r ≠ 0) (hρ : ρ ≠ 0) :
    bluesOdeIter (-r) (blackScholesResidual r σ ρ) (blackScholesIC ρ S0) 2 s 0 =
      blackScholesIC ρ S0 s := by
  rw [bluesOdeIter_blackScholes_two hs hS0 hr hρ 0, blackScholesIC_apply]
  simp only [mul_zero, Real.exp_zero, mul_one, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero,
    add_zero]
  field_simp; ring

/-- Zeroth ADM component $u_0(s,t) = f(s)$ for the nonlinear Black-Scholes PDE. -/
noncomputable def blackScholesAdmZero (ρ S0 s _t : ℝ) : ℝ := blackScholesIC ρ S0 s
theorem blackScholesAdmZero_def (ρ S0 s t : ℝ) :
    blackScholesAdmZero ρ S0 s t = blackScholesIC ρ S0 s := rfl
@[simp] theorem blackScholesAdmZero_apply (ρ S0 s t : ℝ) :
    blackScholesAdmZero ρ S0 s t = blackScholesIC ρ S0 s := rfl

/-- First ADM component $u_1(s,t)$ for the nonlinear Black-Scholes PDE. -/
noncomputable def blackScholesAdmOne (r σ ρ S0 s t : ℝ) : ℝ :=
  -(4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0)) * t
theorem blackScholesAdmOne_def (r σ ρ S0 s t : ℝ) :
    blackScholesAdmOne r σ ρ S0 s t =
      -(4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0)) * t := rfl
@[simp] theorem blackScholesAdmOne_apply (r σ ρ S0 s t : ℝ) :
    blackScholesAdmOne r σ ρ S0 s t =
      -(4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0)) * t := rfl

/-- Second ADM component $u_2(s,t)$ for the nonlinear Black-Scholes PDE. -/
noncomputable def blackScholesAdmTwo (r σ ρ S0 s t : ℝ) : ℝ :=
  -(4 * r + σ ^ 2) ^ 2 / (128 * ρ) * (S0 + Real.sqrt (s * S0)) * t ^ 2
theorem blackScholesAdmTwo_def (r σ ρ S0 s t : ℝ) :
    blackScholesAdmTwo r σ ρ S0 s t =
      -(4 * r + σ ^ 2) ^ 2 / (128 * ρ) * (S0 + Real.sqrt (s * S0)) * t ^ 2 := rfl
@[simp] theorem blackScholesAdmTwo_apply (r σ ρ S0 s t : ℝ) :
    blackScholesAdmTwo r σ ρ S0 s t =
      -(4 * r + σ ^ 2) ^ 2 / (128 * ρ) * (S0 + Real.sqrt (s * S0)) * t ^ 2 := rfl

private theorem blackScholesAdmZero_spatial {ρ S0 : ℝ} (hS0 : 0 ≤ S0) :
    blackScholesAdmZero ρ S0 = fun z _ ↦
      1 * z + (-(Real.sqrt S0 / ρ)) * Real.sqrt z + (-(S0 / (4 * ρ))) := by
  ext z _; rw [blackScholesAdmZero_apply, blackScholesIC_apply, sqrt_mul_piecewise hS0 z]; ring

private theorem blackScholesPDE_admZero {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) (hρ : ρ ≠ 0)
    (τ : ℝ) :
    blackScholesPDE r σ ρ (blackScholesAdmZero ρ S0) s τ =
      (4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0)) := by
  rw [blackScholesAdmZero_spatial hS0, blackScholesPDE_spatial_form r σ ρ _ _ _ hs τ, deriv_const,
    sqrt_mul_piecewise hS0 s]
  obtain ⟨hsq_s, hcube_s, hsq_S0⟩ := sqrt_sq_cube hs hS0
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  field_simp; ring_nf at hsq_s hcube_s hsq_S0 ⊢; rw [hsq_s, hcube_s, hsq_S0]; ring

/-- First ADM component satisfies $u_1(s,t) = -\int_0^t A_0(u_0)(s,\tau)\,d\tau$. -/
theorem blackScholesAdmOne_recurrence {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) (hρ : ρ ≠ 0)
    (t : ℝ) :
    blackScholesAdmOne r σ ρ S0 s t =
      -∫ τ in (0 : ℝ)..t, blackScholesPDE r σ ρ (blackScholesAdmZero ρ S0) s τ := by
  rw [intervalIntegral.integral_congr fun τ _ ↦ blackScholesPDE_admZero hs hS0 hρ τ]
  simp [blackScholesAdmOne_apply]; ring

/-- Second ADM component satisfies $u_2(s,t) = -\int_0^t A_1(u_0, u_1)(s,\tau)\,d\tau$, where
$A_1(u_0, u_1)$ is the linearized spatial operator at $u_0$ applied to $u_1$. -/
theorem blackScholesAdmTwo_recurrence {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) (hρ : ρ ≠ 0)
    (t : ℝ) :
    blackScholesAdmTwo r σ ρ S0 s t =
      -∫ τ in (0 : ℝ)..t,
        ((σ ^ 2 * s ^ 2 / 2) *
            deriv (fun y ↦ deriv (fun z ↦ blackScholesAdmOne r σ ρ S0 z τ) y) s *
            (1 + 4 * ρ * s *
              deriv (fun y ↦ deriv (fun z ↦ blackScholesAdmZero ρ S0 z τ) y) s) +
          r * s * deriv (fun z ↦ blackScholesAdmOne r σ ρ S0 z τ) s -
          r * blackScholesAdmOne r σ ρ S0 s τ) := by
  have hint_eq :
      (∫ τ in (0 : ℝ)..t,
        ((σ ^ 2 * s ^ 2 / 2) *
            deriv (fun y ↦ deriv (fun z ↦ blackScholesAdmOne r σ ρ S0 z τ) y) s *
            (1 + 4 * ρ * s *
              deriv (fun y ↦ deriv (fun z ↦ blackScholesAdmZero ρ S0 z τ) y) s) +
          r * s * deriv (fun z ↦ blackScholesAdmOne r σ ρ S0 z τ) s -
          r * blackScholesAdmOne r σ ρ S0 s τ)) =
      ∫ τ in (0 : ℝ)..t,
        (0 + ((4 * r + σ ^ 2) ^ 2 / (64 * ρ) * (S0 + Real.sqrt (s * S0))) * τ) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have heq1 : blackScholesAdmOne r σ ρ S0 = fun z u ↦
        0 * z + (-(4 * r + σ ^ 2) / (8 * ρ) * Real.sqrt S0 * u) * Real.sqrt z +
          (-(4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2) * u) := by
      ext z u; rw [blackScholesAdmOne_apply, sqrt_mul_piecewise hS0 z]; ring
    rw [blackScholesAdmZero_spatial hS0, heq1, deriv2_bs_spatial _ _ _ hs,
      deriv_bs_spatial _ _ _ hs, deriv2_bs_spatial _ _ _ hs, sqrt_mul_piecewise hS0 s]
    obtain ⟨hsq_s, hcube_s, hsq_S0⟩ := sqrt_sq_cube hs hS0
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    field_simp; ring_nf at hsq_s hcube_s hsq_S0 ⊢; rw [hsq_s, hcube_s, hsq_S0]; ring
  rw [hint_eq, integral_lin_poly, blackScholesAdmTwo_apply]; ring

/-- $i$-th ADM component function $u_i(s,t)$ for the nonlinear Black-Scholes PDE
(`450`)–(`456`). -/
noncomputable def blackScholesAdmTerm (r σ ρ S0 : ℝ) (i : ℕ) (s t : ℝ) : ℝ :=
  if i = 0 then blackScholesIC ρ S0 s
  else -((4 * r + σ ^ 2) ^ i * t ^ i / ((i.factorial : ℝ) * (4 : ℝ) ^ i * ρ)) *
    (Real.sqrt (s * S0) / (2 : ℝ) ^ i + S0 / 4)

theorem blackScholesAdmTerm_def (r σ ρ S0 : ℝ) (i : ℕ) (s t : ℝ) :
    blackScholesAdmTerm r σ ρ S0 i s t =
      if i = 0 then blackScholesIC ρ S0 s
      else -((4 * r + σ ^ 2) ^ i * t ^ i / ((i.factorial : ℝ) * (4 : ℝ) ^ i * ρ)) *
        (Real.sqrt (s * S0) / (2 : ℝ) ^ i + S0 / 4) := rfl

@[simp] theorem blackScholesAdmTerm_apply (r σ ρ S0 : ℝ) (i : ℕ) (s t : ℝ) :
    blackScholesAdmTerm r σ ρ S0 i s t =
      if i = 0 then blackScholesIC ρ S0 s
      else -((4 * r + σ ^ 2) ^ i * t ^ i / ((i.factorial : ℝ) * (4 : ℝ) ^ i * ρ)) *
        (Real.sqrt (s * S0) / (2 : ℝ) ^ i + S0 / 4) := rfl

/-- Zeroth ADM component $u_0(s,t)$ agrees with `blackScholesAdmZero`. -/
theorem blackScholesAdmTerm_zero (r σ ρ S0 s t : ℝ) :
    blackScholesAdmTerm r σ ρ S0 0 s t = blackScholesAdmZero ρ S0 s t := by simp

/-- First ADM component $u_1(s,t)$ agrees with `blackScholesAdmOne`. -/
theorem blackScholesAdmTerm_one (r σ ρ S0 s t : ℝ) :
    blackScholesAdmTerm r σ ρ S0 1 s t = blackScholesAdmOne r σ ρ S0 s t := by
  simp only [blackScholesAdmTerm_apply, one_ne_zero, ↓reduceIte, pow_one, Nat.factorial_one,
    Nat.cast_one, one_mul, blackScholesAdmOne_apply, div_eq_mul_inv, mul_inv]; ring

/-- Second ADM component $u_2(s,t)$ agrees with `blackScholesAdmTwo`. -/
theorem blackScholesAdmTerm_two (r σ ρ S0 s t : ℝ) :
    blackScholesAdmTerm r σ ρ S0 2 s t = blackScholesAdmTwo r σ ρ S0 s t := by
  simp only [blackScholesAdmTerm_apply, OfNat.ofNat_ne_zero, ↓reduceIte, blackScholesAdmTwo_apply]
  norm_num [Nat.factorial]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- The ADM series $\sum_{i=0}^\infty u_i(s,t)$ converges to the exact solution
(`450`)–(`456`). -/
theorem hasSum_blackScholesAdmTerm {r σ ρ S0 s : ℝ} (hs : 0 ≤ s) (hS0 : 0 ≤ S0) (hρ : ρ ≠ 0)
    (t : ℝ) :
    HasSum (fun i ↦ blackScholesAdmTerm r σ ρ S0 i s t) (blackScholesExact r σ ρ S0 s t) := by
  set x1 : ℝ := (r + σ ^ 2 / 4) * t / 2
  set x2 : ℝ := (r + σ ^ 2 / 4) * t
  have h1 := (NormedSpace.expSeries_div_hasSum_exp x1).mul_left (-(Real.sqrt (s * S0) / ρ))
  have h2 := (NormedSpace.expSeries_div_hasSum_exp x2).mul_left (-(S0 / (4 * ρ)))
  rw [← Real.exp_eq_exp_ℝ] at h1 h2
  convert ((hasSum_ite_eq 0 s).add h1).add h2 using 1
  · ext i
    cases i with
    | zero => simp [blackScholesAdmTerm_apply, blackScholesIC_apply]; ring
    | succ k =>
        simp only [blackScholesAdmTerm_apply, Nat.succ_ne_zero, ↓reduceIte, zero_add]
        have h4 : 4 * r + σ ^ 2 = 4 * (r + σ ^ 2 / 4) := by ring
        have hfac : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
        have h4pow : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        have h2pow : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        dsimp [x1, x2]; rw [h4, mul_pow, div_pow, mul_pow]; field_simp; ring
  · rw [blackScholesExact_apply, Real.sqrt_mul hs S0]
    have hsq : Real.sqrt S0 ^ 2 = S0 := Real.sq_sqrt hS0
    dsimp [x1, x2]; field_simp; ring_nf at hsq ⊢; rw [hsq]; ring

/-- Zeroth VIM approximant $u^{(0)}(s,t) = f(s)$ for the nonlinear Black-Scholes PDE. -/
noncomputable def blackScholesVimZero (ρ S0 s _t : ℝ) : ℝ := blackScholesIC ρ S0 s
theorem blackScholesVimZero_def (ρ S0 s t : ℝ) :
    blackScholesVimZero ρ S0 s t = blackScholesIC ρ S0 s := rfl
@[simp] theorem blackScholesVimZero_apply (ρ S0 s t : ℝ) :
    blackScholesVimZero ρ S0 s t = blackScholesIC ρ S0 s := rfl

/-- First VIM approximant $u^{(1)}(s,t)$ for the nonlinear Black-Scholes PDE. -/
noncomputable def blackScholesVimOne (r σ ρ S0 s t : ℝ) : ℝ :=
  blackScholesIC ρ S0 s - (4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0)) * t
theorem blackScholesVimOne_def (r σ ρ S0 s t : ℝ) :
    blackScholesVimOne r σ ρ S0 s t =
      blackScholesIC ρ S0 s - (4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0)) * t := rfl
@[simp] theorem blackScholesVimOne_apply (r σ ρ S0 s t : ℝ) :
    blackScholesVimOne r σ ρ S0 s t =
      blackScholesIC ρ S0 s - (4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0)) * t := rfl

/-- Second VIM approximant $u^{(2)}(s,t)$ for the nonlinear Black-Scholes PDE. -/
noncomputable def blackScholesVimTwo (r σ ρ S0 s t : ℝ) : ℝ :=
  blackScholesIC ρ S0 s -
    (4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0)) * t -
    (4 * r + σ ^ 2) ^ 2 / (64 * ρ) * (S0 + Real.sqrt (s * S0)) * (t ^ 2 / 2) -
    (4 * r + σ ^ 2) ^ 2 / (512 * ρ) * (σ ^ 2 * S0) * (t ^ 3 / 6)
theorem blackScholesVimTwo_def (r σ ρ S0 s t : ℝ) :
    blackScholesVimTwo r σ ρ S0 s t =
      blackScholesIC ρ S0 s -
        (4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0)) * t -
        (4 * r + σ ^ 2) ^ 2 / (64 * ρ) * (S0 + Real.sqrt (s * S0)) * (t ^ 2 / 2) -
        (4 * r + σ ^ 2) ^ 2 / (512 * ρ) * (σ ^ 2 * S0) * (t ^ 3 / 6) := rfl
@[simp] theorem blackScholesVimTwo_apply (r σ ρ S0 s t : ℝ) :
    blackScholesVimTwo r σ ρ S0 s t =
      blackScholesIC ρ S0 s -
        (4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0)) * t -
        (4 * r + σ ^ 2) ^ 2 / (64 * ρ) * (S0 + Real.sqrt (s * S0)) * (t ^ 2 / 2) -
        (4 * r + σ ^ 2) ^ 2 / (512 * ρ) * (σ ^ 2 * S0) * (t ^ 3 / 6) := rfl

/-- First VIM approximant satisfies $u^{(1)}(s,t) = u^{(0)}(s,t) - \int_0^t \mathcal{N}_{t,s}
u^{(0)}(s,\tau)\,d\tau$. -/
theorem blackScholesVimOne_recurrence {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) (hρ : ρ ≠ 0)
    (t : ℝ) :
    blackScholesVimOne r σ ρ S0 s t =
      blackScholesVimZero ρ S0 s t -
        ∫ τ in (0 : ℝ)..t, blackScholesPDE r σ ρ (blackScholesVimZero ρ S0) s τ := by
  have hpde : ∀ τ : ℝ, blackScholesPDE r σ ρ (blackScholesVimZero ρ S0) s τ =
      (4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0)) :=
    fun τ ↦ blackScholesPDE_admZero hs hS0 hρ τ
  rw [blackScholesVimOne_apply, blackScholesVimZero_apply,
    intervalIntegral.integral_congr fun τ _ ↦ hpde τ]
  simp; ring

/-- Second VIM approximant satisfies $u^{(2)}(s,t) = u^{(1)}(s,t) - \int_0^t \mathcal{N}_{t,s}
u^{(1)}(s,\tau)\,d\tau$. -/
theorem blackScholesVimTwo_recurrence {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) (hρ : ρ ≠ 0)
    (t : ℝ) :
    blackScholesVimTwo r σ ρ S0 s t =
      blackScholesVimOne r σ ρ S0 s t -
        ∫ τ in (0 : ℝ)..t, blackScholesPDE r σ ρ (blackScholesVimOne r σ ρ S0) s τ := by
  set a : ℝ := (4 * r + σ ^ 2) ^ 2 / (64 * ρ) * (S0 + Real.sqrt (s * S0))
  set b : ℝ := (4 * r + σ ^ 2) ^ 2 * σ ^ 2 * S0 / (1024 * ρ)
  have hpde : ∀ τ : ℝ,
      blackScholesPDE r σ ρ (blackScholesVimOne r σ ρ S0) s τ = a * τ + b * τ ^ 2 := by
    intro τ
    have heq : blackScholesVimOne r σ ρ S0 = fun z u ↦
        1 * z + (-(Real.sqrt S0 / ρ) - (4 * r + σ ^ 2) / (8 * ρ) * Real.sqrt S0 * u) *
          Real.sqrt z +
        (-(S0 / (4 * ρ)) - (4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2) * u) := by
      ext z u; rw [blackScholesVimOne_apply, blackScholesIC_apply, sqrt_mul_piecewise hS0 z]; ring
    rw [heq, blackScholesPDE_spatial_form r σ ρ _ _ _ hs τ]
    have hdt : HasDerivAt
        (fun u ↦ 1 * s +
          (-(Real.sqrt S0 / ρ) - (4 * r + σ ^ 2) / (8 * ρ) * Real.sqrt S0 * u) * Real.sqrt s +
          (-(S0 / (4 * ρ)) - (4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2) * u))
        ((-(4 * r + σ ^ 2) / (8 * ρ) * Real.sqrt S0) * Real.sqrt s +
          -(4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2)) τ := by
      have h1 : HasDerivAt
          (fun u ↦ -(Real.sqrt S0 / ρ) - (4 * r + σ ^ 2) / (8 * ρ) * Real.sqrt S0 * u)
          (-((4 * r + σ ^ 2) / (8 * ρ) * Real.sqrt S0)) τ := by
        simpa using
          ((hasDerivAt_id τ).const_mul ((4 * r + σ ^ 2) / (8 * ρ) * Real.sqrt S0)).const_sub
            (-(Real.sqrt S0 / ρ))
      have h2 : HasDerivAt
          (fun u ↦ -(S0 / (4 * ρ)) - (4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2) * u)
          (-((4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2))) τ := by
        simpa using
          ((hasDerivAt_id τ).const_mul ((4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2))).const_sub
            (-(S0 / (4 * ρ)))
      convert ((h1.mul_const (Real.sqrt s)).const_add (1 * s)).add h2 using 1
      ring
    rw [hdt.deriv]
    dsimp [a, b]; rw [sqrt_mul_piecewise hS0 s]
    obtain ⟨hsq_s, hcube_s, hsq_S0⟩ := sqrt_sq_cube hs hS0
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    field_simp; ring_nf at hsq_s hcube_s hsq_S0 ⊢; rw [hsq_s, hcube_s, hsq_S0]; ring
  rw [intervalIntegral.integral_congr fun τ _ ↦ hpde τ]
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ a * (u ^ 2 / 2) + b * (u ^ 3 / 3)) (a * τ + b * τ ^ 2) τ := by
    intro τ _
    have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * τ) τ := by simpa using hasDerivAt_pow 2 τ
    have hp3 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * τ ^ 2) τ := by simpa using hasDerivAt_pow 3 τ
    convert ((hp2.div_const 2).const_mul a).add ((hp3.div_const 3).const_mul b) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) 0 t),
    blackScholesVimTwo_apply, blackScholesVimOne_apply]
  dsimp [a, b]; simp; ring

/-- Recursive VIM approximant sequence $u^{(n)}(s,t)$ for the nonlinear Black-Scholes PDE. -/
noncomputable def blackScholesVimIter (r σ ρ S0 : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun s _ ↦ blackScholesIC ρ S0 s
  | n + 1 => fun s t ↦
      blackScholesVimIter r σ ρ S0 n s t -
        ∫ τ in (0 : ℝ)..t, blackScholesPDE r σ ρ (blackScholesVimIter r σ ρ S0 n) s τ

@[simp] theorem blackScholesVimIter_zero (r σ ρ S0 s t : ℝ) :
    blackScholesVimIter r σ ρ S0 0 s t = blackScholesIC ρ S0 s := rfl

@[simp] theorem blackScholesVimIter_succ (r σ ρ S0 : ℝ) (n : ℕ) (s t : ℝ) :
    blackScholesVimIter r σ ρ S0 (n + 1) s t =
      blackScholesVimIter r σ ρ S0 n s t -
        ∫ τ in (0 : ℝ)..t, blackScholesPDE r σ ρ (blackScholesVimIter r σ ρ S0 n) s τ := rfl

private theorem blackScholesPDE_congr_Ioi (r σ ρ : ℝ) {u₁ u₂ : ℝ → ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (t : ℝ) (h : ∀ z τ : ℝ, 0 < z → u₁ z τ = u₂ z τ) :
    blackScholesPDE r σ ρ u₁ s t = blackScholesPDE r σ ρ u₂ s t := by
  have hev : ∀ y, 0 < y → (fun z ↦ u₁ z t) =ᶠ[𝓝 y] fun z ↦ u₂ z t := fun y hy ↦
    eventually_nhds_iff.mpr ⟨Set.Ioi 0, fun z hz ↦ h z t hz, isOpen_Ioi, hy⟩
  have h2 : (fun y ↦ deriv (fun z ↦ u₁ z t) y) =ᶠ[𝓝 s] fun y ↦ deriv (fun z ↦ u₂ z t) y := by
    filter_upwards [Ioi_mem_nhds hs] with y hy using (hev y hy).deriv_eq
  rw [blackScholesPDE_apply, blackScholesPDE_apply,
    show (fun τ ↦ u₁ s τ) = fun τ ↦ u₂ s τ from funext fun τ ↦ h s τ hs,
    (hev s hs).deriv_eq, h2.deriv_eq, h s t hs]

/-- First VIM approximant `blackScholesVimIter ... 1` agrees with `blackScholesVimOne`. -/
theorem blackScholesVimIter_one {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) (hρ : ρ ≠ 0)
    (t : ℝ) : blackScholesVimIter r σ ρ S0 1 s t = blackScholesVimOne r σ ρ S0 s t := by
  rw [blackScholesVimIter_succ, blackScholesVimOne_recurrence hs hS0 hρ t]; rfl

/-- Second VIM approximant `blackScholesVimIter ... 2` agrees with `blackScholesVimTwo`. -/
theorem blackScholesVimIter_two {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) (hρ : ρ ≠ 0)
    (t : ℝ) : blackScholesVimIter r σ ρ S0 2 s t = blackScholesVimTwo r σ ρ S0 s t := by
  rw [blackScholesVimIter_succ, blackScholesVimTwo_recurrence hs hS0 hρ t,
    blackScholesVimIter_one hs hS0 hρ t]
  congr 1
  exact intervalIntegral.integral_congr fun τ _ ↦
    blackScholesPDE_congr_Ioi r σ ρ hs τ fun z u hz ↦ blackScholesVimIter_one hz hS0 hρ u

private noncomputable def bsVimB (r σ ρ S0 : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ -(Real.sqrt S0 / ρ)
  | n + 1 => fun t ↦
      -(Real.sqrt S0 / ρ) + ((4 * r + σ ^ 2) / 8) * ∫ τ in (0 : ℝ)..t, bsVimB r σ ρ S0 n τ

private noncomputable def bsVimC (r σ ρ S0 : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ -(S0 / (4 * ρ))
  | n + 1 => fun t ↦ -(S0 / (4 * ρ)) +
      ∫ τ in (0 : ℝ)..t,
        (r * bsVimC r σ ρ S0 n τ - (σ ^ 2 * ρ / 16) * (bsVimB r σ ρ S0 n τ) ^ 2)

private noncomputable def bsExactB (r σ ρ S0 t : ℝ) : ℝ :=
  -(Real.sqrt S0 / ρ) * Real.exp (((4 * r + σ ^ 2) / 8) * t)

private noncomputable def bsExactC (r σ ρ S0 t : ℝ) : ℝ :=
  -(S0 / (4 * ρ)) * Real.exp ((r + σ ^ 2 / 4) * t)

private theorem bsExactB_continuous (r σ ρ S0 : ℝ) : Continuous (bsExactB r σ ρ S0) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private theorem bsExactC_continuous (r σ ρ S0 : ℝ) : Continuous (bsExactC r σ ρ S0) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private theorem hasDerivAt_const_add_mul_integral {g : ℝ → ℝ} (hg : Continuous g) (c k t : ℝ) :
    HasDerivAt (fun u ↦ c + k * ∫ τ in (0 : ℝ)..u, g τ) (k * g t) t :=
  ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt).const_mul k).const_add c

private theorem bsVimB_props (r σ ρ S0 : ℝ) (n : ℕ) :
    Continuous (bsVimB r σ ρ S0 n) ∧ Differentiable ℝ (bsVimB r σ ρ S0 n) ∧
      Continuous (deriv (bsVimB r σ ρ S0 n)) ∧ bsVimB r σ ρ S0 n 0 = -(Real.sqrt S0 / ρ) := by
  induction n with
  | zero => exact ⟨continuous_const, differentiable_const _,
      by simpa only [bsVimB, deriv_const'] using continuous_const, rfl⟩
  | succ n ih =>
      have hd : ∀ t, HasDerivAt (bsVimB r σ ρ S0 (n + 1))
          (((4 * r + σ ^ 2) / 8) * bsVimB r σ ρ S0 n t) t :=
        fun t ↦ hasDerivAt_const_add_mul_integral ih.1 _ _ t
      refine ⟨Differentiable.continuous fun t ↦ (hd t).differentiableAt,
        fun t ↦ (hd t).differentiableAt, ?_, by simp [bsVimB]⟩
      rw [show deriv (bsVimB r σ ρ S0 (n + 1)) = fun t ↦ ((4 * r + σ ^ 2) / 8) *
        bsVimB r σ ρ S0 n t from funext fun t ↦ (hd t).deriv]
      exact continuous_const.mul ih.1

private theorem bsVimC_props (r σ ρ S0 : ℝ) (n : ℕ) :
    Continuous (bsVimC r σ ρ S0 n) ∧ Differentiable ℝ (bsVimC r σ ρ S0 n) ∧
      Continuous (deriv (bsVimC r σ ρ S0 n)) ∧ bsVimC r σ ρ S0 n 0 = -(S0 / (4 * ρ)) := by
  induction n with
  | zero => exact ⟨continuous_const, differentiable_const _,
      by simpa only [bsVimC, deriv_const'] using continuous_const, rfl⟩
  | succ n ih =>
      set g : ℝ → ℝ := fun τ ↦
        r * bsVimC r σ ρ S0 n τ - (σ ^ 2 * ρ / 16) * (bsVimB r σ ρ S0 n τ) ^ 2
      have hg : Continuous g := (continuous_const.mul ih.1).sub
        (continuous_const.mul ((bsVimB_props r σ ρ S0 n).1.pow 2))
      have hd : ∀ t, HasDerivAt (bsVimC r σ ρ S0 (n + 1)) (g t) t := fun t ↦ by
        change HasDerivAt (fun u ↦ -(S0 / (4 * ρ)) + ∫ τ in (0 : ℝ)..u, g τ) (g t) t
        simpa only [one_mul] using hasDerivAt_const_add_mul_integral hg (-(S0 / (4 * ρ))) 1 t
      refine ⟨Differentiable.continuous fun t ↦ (hd t).differentiableAt,
        fun t ↦ (hd t).differentiableAt, ?_, by simp [bsVimC]⟩
      rw [show deriv (bsVimC r σ ρ S0 (n + 1)) = g from funext fun t ↦ (hd t).deriv]; exact hg

private theorem bsVimB_eq_sum (r σ ρ S0 : ℝ) (n : ℕ) (t : ℝ) :
    bsVimB r σ ρ S0 n t = -(Real.sqrt S0 / ρ) *
      ∑ k ∈ Finset.range (n + 1), (((4 * r + σ ^ 2) / 8) * t) ^ k / (k.factorial : ℝ) := by
  set α : ℝ := (4 * r + σ ^ 2) / 8
  set b0 : ℝ := -(Real.sqrt S0 / ρ)
  induction n generalizing t with
  | zero => simp [bsVimB, b0]
  | succ n ih =>
      set G : ℝ → ℝ := fun τ ↦
        b0 * ∑ k ∈ Finset.range (n + 1), (α * τ) ^ (k + 1) / ((k + 1).factorial : ℝ)
      have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G
          (α * (b0 * ∑ k ∈ Finset.range (n + 1), (α * τ) ^ k / (k.factorial : ℝ))) τ :=
        fun τ _ ↦ by
          have hsum : HasDerivAt
              (fun u ↦ ∑ k ∈ Finset.range (n + 1), (α * u) ^ (k + 1) / ((k + 1).factorial : ℝ))
              (∑ k ∈ Finset.range (n + 1), α * ((α * τ) ^ k / (k.factorial : ℝ))) τ := by
            refine HasDerivAt.fun_sum fun k _ ↦ ?_
            have hlin : HasDerivAt (fun u ↦ α * u) α τ := by
              simpa using (hasDerivAt_id τ).const_mul α
            have hp : HasDerivAt (fun z : ℝ ↦ z ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (α * τ) ^ k)
                (α * τ) := by simpa using hasDerivAt_pow (k + 1) (α * τ)
            refine ((hp.comp τ hlin).div_const ((k + 1).factorial : ℝ)).congr_deriv ?_
            rw [Nat.factorial_succ]; push_cast
            have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
          convert hsum.const_mul b0 using 1
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      change b0 + α * ∫ τ in (0 : ℝ)..t, bsVimB r σ ρ S0 n τ = _
      rw [intervalIntegral.integral_congr fun τ _ ↦ ih τ, ← intervalIntegral.integral_const_mul,
        integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) 0 t),
        show G 0 = 0 by simp [G], sub_zero,
        Finset.sum_range_succ' (fun k ↦ (α * t) ^ k / (k.factorial : ℝ)) (n + 1)]
      dsimp [G]; simp only [pow_zero, Nat.cast_one, div_one]; ring

private theorem blackScholesVimIter_eq {r σ ρ S0 : ℝ} (hS0 : 0 ≤ S0) (n : ℕ) :
    ∀ s t : ℝ, 0 < s →
      blackScholesVimIter r σ ρ S0 n s t =
        s + bsVimB r σ ρ S0 n t * Real.sqrt s + bsVimC r σ ρ S0 n t := by
  induction n with
  | zero => intro s t hs; rw [blackScholesVimIter_zero, blackScholesIC_apply, bsVimB, bsVimC,
      sqrt_mul_piecewise hS0 s]; ring
  | succ n ih =>
      intro s t hs
      rw [blackScholesVimIter_succ, ih s t hs]
      obtain ⟨hBc, hBd, hBdc, hB0⟩ := bsVimB_props r σ ρ S0 n
      obtain ⟨hCc, hCd, hCdc, hC0⟩ := bsVimC_props r σ ρ S0 n
      set F : ℝ → ℝ := fun τ ↦ 1 * s + bsVimB r σ ρ S0 n τ * Real.sqrt s + bsVimC r σ ρ S0 n τ
      set r1 : ℝ → ℝ := fun τ ↦ -((4 * r + σ ^ 2) / 8) * bsVimB r σ ρ S0 n τ * Real.sqrt s
      set r2 : ℝ → ℝ := fun τ ↦
        r * bsVimC r σ ρ S0 n τ - (σ ^ 2 * ρ / 16) * (bsVimB r σ ρ S0 n τ) ^ 2
      have hpde : ∀ τ : ℝ, blackScholesPDE r σ ρ (blackScholesVimIter r σ ρ S0 n) s τ =
          deriv F τ + (r1 τ - r2 τ) := fun τ ↦ by
        have hcongr : blackScholesPDE r σ ρ (blackScholesVimIter r σ ρ S0 n) s τ =
            blackScholesPDE r σ ρ
              (fun z u ↦ 1 * z + bsVimB r σ ρ S0 n u * Real.sqrt z + bsVimC r σ ρ S0 n u) s τ :=
          blackScholesPDE_congr_Ioi r σ ρ hs τ fun z u hz ↦ by rw [ih z u hz]; ring
        rw [hcongr, blackScholesPDE_spatial_form r σ ρ _ _ _ hs τ]
        obtain ⟨hsq_s, hcube_s, _⟩ := sqrt_sq_cube hs hS0
        have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
        dsimp [F, r1, r2]; field_simp; ring_nf at hsq_s hcube_s ⊢; rw [hsq_s, hcube_s]; ring
      have hF_diff : ∀ τ, DifferentiableAt ℝ F τ := fun τ ↦
        (((hBd τ).mul_const (Real.sqrt s)).const_add (1 * s)).add (hCd τ)
      have hFc : Continuous (deriv F) := by
        rw [show deriv F = fun τ ↦ deriv (bsVimB r σ ρ S0 n) τ * Real.sqrt s +
            deriv (bsVimC r σ ρ S0 n) τ from funext fun τ ↦ by
          rw [deriv_fun_add (((hBd τ).mul_const (Real.sqrt s)).const_add (1 * s)) (hCd τ),
            deriv_const_add, deriv_mul_const (hBd τ)]]
        exact (hBdc.mul continuous_const).add hCdc
      have hr1 : Continuous r1 := (continuous_const.mul hBc).mul continuous_const
      have hr2 : Continuous r2 := (continuous_const.mul hCc).sub (continuous_const.mul (hBc.pow 2))
      have hr12 : IntervalIntegrable (fun τ ↦ r1 τ - r2 τ) volume 0 t :=
        (hr1.sub hr2).intervalIntegrable 0 t
      rw [intervalIntegral.integral_congr fun τ _ ↦ hpde τ,
        intervalIntegral.integral_add (hFc.intervalIntegrable 0 t) hr12,
        intervalIntegral.integral_deriv_eq_sub (fun τ _ ↦ hF_diff τ) (hFc.intervalIntegrable 0 t),
        intervalIntegral.integral_sub (hr1.intervalIntegrable 0 t) (hr2.intervalIntegrable 0 t)]
      dsimp [r1, F, r2]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hB0, hC0,
        bsVimB, bsVimC]; ring

private theorem abs_intervalIntegral_le_pow {f : ℝ → ℝ} {T K : ℝ} {n : ℕ}
    (hf : Continuous f) (hbound : ∀ τ ∈ Set.Icc (-T) T, |f τ| ≤ K * |τ| ^ n / (n.factorial : ℝ))
    {u : ℝ} (hu : u ∈ Set.Icc (-T) T) :
    |∫ τ in (0 : ℝ)..u, f τ| ≤ K * |u| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hnonneg : ∀ (g : ℝ → ℝ) (v : ℝ), Continuous g → 0 ≤ v →
      (∀ τ ∈ Set.Icc 0 v, |g τ| ≤ K * τ ^ n / (n.factorial : ℝ)) →
      |∫ τ in (0 : ℝ)..v, g τ| ≤ K * v ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro g v hg hv hgb
    have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) v,
        HasDerivAt (fun z ↦ K * z ^ (n + 1) / ((n + 1).factorial : ℝ))
          (K * τ ^ n / (n.factorial : ℝ)) τ := fun τ _ ↦ by
      have hp : HasDerivAt (fun z : ℝ ↦ z ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * τ ^ n) τ := by
        simpa using hasDerivAt_pow (n + 1) τ
      convert (hp.const_mul K).div_const ((n + 1).factorial : ℝ) using 1
      rw [Nat.factorial_succ]; push_cast
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hint := integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 v)
    simp only [zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, sub_zero] at hint
    exact (intervalIntegral.abs_integral_le_integral_abs hv).trans
      ((intervalIntegral.integral_mono_on hv (hg.abs.intervalIntegrable 0 v)
        (Continuous.intervalIntegrable (by fun_prop) 0 v) hgb).trans_eq hint)
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0]
    exact hnonneg f u hf hu0 fun τ hτ ↦ by
      simpa only [abs_of_nonneg hτ.1] using
        hbound τ ⟨(neg_nonpos.mpr (hu0.trans hu.2)).trans hτ.1, hτ.2.trans hu.2⟩
  · have hcomp : (∫ τ in (0 : ℝ)..u, f τ) = -∫ τ in (0 : ℝ)..(-u), f (-τ) := by
      rw [intervalIntegral.integral_comp_neg f, neg_zero, neg_neg, intervalIntegral.integral_symm]
    rw [abs_of_neg hu0, hcomp, abs_neg]
    exact hnonneg (fun τ ↦ f (-τ)) (-u) (hf.comp continuous_neg) (neg_pos.mpr hu0).le
      fun τ hτ ↦ by
        simpa only [abs_neg, abs_of_nonneg hτ.1] using
          hbound (-τ) ⟨by linarith [hu.1, hτ.2], by linarith [hu.1, hu0, hτ.1]⟩

private theorem bsExactB_eq_integral (r σ ρ S0 t : ℝ) :
    bsExactB r σ ρ S0 t =
      -(Real.sqrt S0 / ρ) + ((4 * r + σ ^ 2) / 8) * ∫ τ in (0 : ℝ)..t, bsExactB r σ ρ S0 τ := by
  set α : ℝ := (4 * r + σ ^ 2) / 8
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (bsExactB r σ ρ S0) (α * bsExactB r σ ρ S0 τ) τ := fun τ _ ↦
    ((hasDerivAt_exp_mul α τ).const_mul (-(Real.sqrt S0 / ρ))).congr_deriv
      (by dsimp [bsExactB, α]; ring)
  rw [← intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (bsExactB_continuous r σ ρ S0)).intervalIntegrable 0 t)]
  simp [bsExactB]

private theorem bsExactC_eq_integral {r σ ρ S0 : ℝ} (hS0 : 0 ≤ S0) (hρ : ρ ≠ 0) (t : ℝ) :
    bsExactC r σ ρ S0 t =
      -(S0 / (4 * ρ)) +
        ∫ τ in (0 : ℝ)..t,
          (r * bsExactC r σ ρ S0 τ - (σ ^ 2 * ρ / 16) * (bsExactB r σ ρ S0 τ) ^ 2) := by
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (bsExactC r σ ρ S0)
        (r * bsExactC r σ ρ S0 τ - (σ ^ 2 * ρ / 16) * (bsExactB r σ ρ S0 τ) ^ 2) τ := fun τ _ ↦ by
    refine ((hasDerivAt_exp_mul (r + σ ^ 2 / 4) τ).const_mul (-(S0 / (4 * ρ)))).congr_deriv ?_
    dsimp [bsExactB, bsExactC]
    have hsq : Real.sqrt S0 ^ 2 = S0 := Real.sq_sqrt hS0
    have hexp : Real.exp (((4 * r + σ ^ 2) / 8) * τ) ^ 2 = Real.exp ((r + σ ^ 2 / 4) * τ) := by
      rw [sq, exp_mul_exp_eq (by ring : ((4 * r + σ ^ 2) / 8) * τ +
        ((4 * r + σ ^ 2) / 8) * τ = (r + σ ^ 2 / 4) * τ)]
    rw [mul_pow, hexp]; field_simp; ring_nf at hsq ⊢; rw [hsq]; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.mul (bsExactC_continuous r σ ρ S0)).sub
      (continuous_const.mul ((bsExactB_continuous r σ ρ S0).pow 2))).intervalIntegrable 0 t)]
  simp [bsExactC]

private theorem bsVimBC_error_bound {r σ ρ S0 : ℝ} (hS0 : 0 ≤ S0) (hρ : ρ ≠ 0) (t : ℝ) :
    let α : ℝ := (4 * r + σ ^ 2) / 8
    let γ : ℝ := |r| + |α| + 1
    let A_B : ℝ := 2 * |Real.sqrt S0 / ρ| * Real.exp (|α| * |t|)
    let A_C : ℝ := 2 * |S0 / (4 * ρ)| * Real.exp (|r + σ ^ 2 / 4| * |t|)
    let L : ℝ := |σ ^ 2 * ρ / 16| * A_B
    ∀ n : ℕ, ∀ τ ∈ Set.Icc (-|t|) |t|,
      |bsVimB r σ ρ S0 n τ - bsExactB r σ ρ S0 τ| ≤
          A_B * γ ^ n * |τ| ^ n / (n.factorial : ℝ) ∧
        |bsVimC r σ ρ S0 n τ - bsExactC r σ ρ S0 τ| ≤
          (A_C + (n : ℝ) * (L * A_B)) * γ ^ n * |τ| ^ n / (n.factorial : ℝ) := by
  intro α γ A_B A_C L n
  have hγ_ge : 1 ≤ γ := by dsimp [γ]; linarith [abs_nonneg r, abs_nonneg α]
  have hr_le : |r| ≤ γ := by dsimp [γ]; linarith [abs_nonneg α]
  have hα_le : |α| ≤ γ := by dsimp [γ]; linarith [abs_nonneg r]
  have hexp_le : ∀ c τ : ℝ, τ ∈ Set.Icc (-|t|) |t| →
      Real.exp (c * τ) ≤ Real.exp (|c| * |t|) := fun c τ hτ ↦
    Real.exp_le_exp.mpr ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hτ) (abs_nonneg c)))
  have hB_unif : ∀ m : ℕ, ∀ τ ∈ Set.Icc (-|t|) |t|,
      |bsVimB r σ ρ S0 m τ| ≤ |Real.sqrt S0 / ρ| * Real.exp (|α| * |t|) := fun m τ hτ ↦ by
    rw [bsVimB_eq_sum, abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |∑ k ∈ Finset.range (m + 1), (α * τ) ^ k / (k.factorial : ℝ)|
        ≤ ∑ k ∈ Finset.range (m + 1), |α * τ| ^ k / (k.factorial : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
            rw [abs_div, abs_pow, Nat.abs_cast])
      _ ≤ Real.exp |α * τ| := Real.sum_le_exp_of_nonneg (abs_nonneg _) _
      _ ≤ Real.exp (|α| * |t|) := Real.exp_le_exp.mpr
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hτ) (abs_nonneg α))
  have hBex_unif : ∀ τ ∈ Set.Icc (-|t|) |t|,
      |bsExactB r σ ρ S0 τ| ≤ |Real.sqrt S0 / ρ| * Real.exp (|α| * |t|) := fun τ hτ ↦ by
    rw [bsExactB, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hexp_le α τ hτ) (abs_nonneg _)
  induction n with
  | zero =>
      intro τ hτ
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero,
        zero_mul, add_zero]
      have hCex : |bsExactC r σ ρ S0 τ| ≤ |S0 / (4 * ρ)| * Real.exp (|r + σ ^ 2 / 4| * |t|) := by
        rw [bsExactC, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hexp_le (r + σ ^ 2 / 4) τ hτ) (abs_nonneg _)
      have hC0 : |bsVimC r σ ρ S0 0 τ| ≤ |S0 / (4 * ρ)| * Real.exp (|r + σ ^ 2 / 4| * |t|) := by
        rw [bsVimC, abs_neg]; simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_exp (by positivity)) (abs_nonneg _)
      exact ⟨(abs_sub _ _).trans (by linarith [hB_unif 0 τ hτ, hBex_unif τ hτ]),
        (abs_sub _ _).trans (by linarith)⟩
  | succ n ih =>
      intro u hu
      have hBc := (bsVimB_props r σ ρ S0 n).1
      have hCc := (bsVimC_props r σ ρ S0 n).1
      have hBex := bsExactB_continuous r σ ρ S0
      have hCex := bsExactC_continuous r σ ρ S0
      set dB : ℝ → ℝ := fun τ ↦ bsVimB r σ ρ S0 n τ - bsExactB r σ ρ S0 τ
      set sB : ℝ → ℝ := fun τ ↦ bsVimB r σ ρ S0 n τ + bsExactB r σ ρ S0 τ
      set dC : ℝ → ℝ := fun τ ↦ bsVimC r σ ρ S0 n τ - bsExactC r σ ρ S0 τ
      refine ⟨?_, ?_⟩
      · have hsubB : bsVimB r σ ρ S0 (n + 1) u - bsExactB r σ ρ S0 u =
            α * ∫ τ in (0 : ℝ)..u, dB τ := by
          rw [bsVimB, bsExactB_eq_integral, intervalIntegral.integral_sub
            (hBc.intervalIntegrable 0 u) (hBex.intervalIntegrable 0 u)]
          dsimp [α, dB]; ring
        rw [hsubB, abs_mul]
        exact (mul_le_mul_of_nonneg_left (abs_intervalIntegral_le_pow (hBc.sub hBex)
          (fun τ hτ ↦ (ih τ hτ).1) hu) (abs_nonneg _)).trans
          ((mul_le_mul_of_nonneg_right hα_le (by dsimp [A_B]; positivity)).trans_eq
            (by rw [pow_succ]; ring))
      · have h1 : IntervalIntegrable (fun τ ↦ r * bsVimC r σ ρ S0 n τ -
            (σ ^ 2 * ρ / 16) * (bsVimB r σ ρ S0 n τ) ^ 2) volume 0 u :=
          ((continuous_const.mul hCc).sub (continuous_const.mul (hBc.pow 2))).intervalIntegrable 0 u
        have h2 : IntervalIntegrable (fun τ ↦ r * bsExactC r σ ρ S0 τ -
            (σ ^ 2 * ρ / 16) * (bsExactB r σ ρ S0 τ) ^ 2) volume 0 u :=
          ((continuous_const.mul hCex).sub
            (continuous_const.mul (hBex.pow 2))).intervalIntegrable 0 u
        have hsubC : bsVimC r σ ρ S0 (n + 1) u - bsExactC r σ ρ S0 u =
            ∫ τ in (0 : ℝ)..u, (r * dC τ - (σ ^ 2 * ρ / 16) * (sB τ * dB τ)) := by
          rw [bsVimC, bsExactC_eq_integral hS0 hρ u, add_sub_add_left_eq_sub,
            ← intervalIntegral.integral_sub h1 h2]
          exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp [dB, sB, dC]; ring
        rw [hsubC]
        refine abs_intervalIntegral_le_pow ((continuous_const.mul (hCc.sub hCex)).sub
          (continuous_const.mul ((hBc.add hBex).mul (hBc.sub hBex)))) (fun τ hτ ↦ ?_) hu
        obtain ⟨hB_err, hC_err⟩ := ih τ hτ
        have hsum_B : |sB τ| ≤ A_B :=
          (abs_add_le _ _).trans (by linarith [hB_unif n τ hτ, hBex_unif τ hτ])
        have hb2 : |σ ^ 2 * ρ / 16| * (|sB τ| * |dB τ|) ≤
            γ * (L * (A_B * γ ^ n * |τ| ^ n / (n.factorial : ℝ))) := by
          calc |σ ^ 2 * ρ / 16| * (|sB τ| * |dB τ|)
              ≤ |σ ^ 2 * ρ / 16| * (A_B * (A_B * γ ^ n * |τ| ^ n / (n.factorial : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hsum_B hB_err (abs_nonneg _)
                  (by dsimp [A_B]; positivity)) (abs_nonneg _)
            _ = 1 * (L * (A_B * γ ^ n * |τ| ^ n / (n.factorial : ℝ))) := by dsimp [L]; ring
            _ ≤ γ * (L * (A_B * γ ^ n * |τ| ^ n / (n.factorial : ℝ))) :=
                mul_le_mul_of_nonneg_right hγ_ge (by dsimp [L, A_B]; positivity)
        have htri : |r * dC τ - (σ ^ 2 * ρ / 16) * (sB τ * dB τ)| ≤
            |r| * |dC τ| + |σ ^ 2 * ρ / 16| * (|sB τ| * |dB τ|) :=
          (abs_sub _ _).trans (le_of_eq (by simp only [abs_mul]))
        refine (htri.trans (add_le_add
          (mul_le_mul hr_le hC_err (abs_nonneg _) (zero_le_one.trans hγ_ge)) hb2)).trans_eq ?_
        push_cast; rw [pow_succ]; ring

/-- Convergence of the VIM approximants to the exact Black-Scholes solution (line `469`). -/
theorem tendsto_blackScholesVimIter {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0)
    (hρ : ρ ≠ 0) (t : ℝ) :
    Tendsto (fun n ↦ blackScholesVimIter r σ ρ S0 n s t) atTop
      (𝓝 (blackScholesExact r σ ρ S0 s t)) := by
  set α : ℝ := (4 * r + σ ^ 2) / 8
  set γ : ℝ := |r| + |α| + 1
  set A_B : ℝ := 2 * |Real.sqrt S0 / ρ| * Real.exp (|α| * |t|)
  set A_C : ℝ := 2 * |S0 / (4 * ρ)| * Real.exp (|r + σ ^ 2 / 4| * |t|)
  set L : ℝ := |σ ^ 2 * ρ / 16| * A_B
  set x : ℝ := γ * |t|
  have hx : Tendsto (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (NormedSpace.expSeries_div_hasSum_exp x).summable.tendsto_atTop_zero
  have hnx : Tendsto (fun n : ℕ ↦ (n : ℝ) * (x ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1, show (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
        (x ^ (n + 1) / ((n + 1).factorial : ℝ))) = fun n : ℕ ↦ x * (x ^ n / (n.factorial : ℝ))
      from funext fun n ↦ by
        rw [pow_succ, Nat.factorial_succ]; push_cast
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp]
    simpa only [mul_zero] using hx.const_mul x
  have ht_Icc : t ∈ Set.Icc (-|t|) |t| := ⟨neg_abs_le t, le_abs_self t⟩
  have hB_lim : Tendsto (fun n ↦ bsVimB r σ ρ S0 n t) atTop (𝓝 (bsExactB r σ ρ S0 t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ ?_) (by simpa only [mul_zero] using hx.const_mul A_B)
    rw [Real.norm_eq_abs]
    exact (bsVimBC_error_bound (r := r) (σ := σ) hS0 hρ t n t ht_Icc).1.trans_eq
      (by dsimp [A_B, γ, x]; rw [mul_pow]; ring)
  have hC_lim : Tendsto (fun n ↦ bsVimC r σ ρ S0 n t) atTop (𝓝 (bsExactC r σ ρ S0 t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ ?_)
      (by simpa only [mul_zero, add_zero] using (hx.const_mul A_C).add (hnx.const_mul (L * A_B)))
    rw [Real.norm_eq_abs]
    exact (bsVimBC_error_bound (r := r) (σ := σ) hS0 hρ t n t ht_Icc).2.trans_eq
      (by dsimp [A_C, L, A_B, γ, x]; rw [mul_pow]; ring)
  rw [← show s + bsExactB r σ ρ S0 t * Real.sqrt s + bsExactC r σ ρ S0 t =
      blackScholesExact r σ ρ S0 s t by
    rw [blackScholesExact_apply, bsExactB, bsExactC]
    have hsq : Real.sqrt S0 ^ 2 = S0 := Real.sq_sqrt hS0
    field_simp; ring_nf at hsq ⊢; rw [hsq]; ring]
  exact ((tendsto_const_nhds.add (hB_lim.mul_const (Real.sqrt s))).add hC_lim).congr'
    (Eventually.of_forall fun n ↦ (blackScholesVimIter_eq hS0 n s t hs).symm)

/-- Zeroth GVIM approximant $u^{(0)}(s,t) = f(s)$ for the nonlinear Black-Scholes PDE. -/
noncomputable def blackScholesGvimZero (ρ S0 s _t : ℝ) : ℝ := blackScholesIC ρ S0 s
theorem blackScholesGvimZero_def (ρ S0 s t : ℝ) :
    blackScholesGvimZero ρ S0 s t = blackScholesIC ρ S0 s := rfl
@[simp] theorem blackScholesGvimZero_apply (ρ S0 s t : ℝ) :
    blackScholesGvimZero ρ S0 s t = blackScholesIC ρ S0 s := rfl

/-- First GVIM approximant $u^{(1)}(s,t)$ for the nonlinear Black-Scholes PDE (with the corrected
exponential $\mathrm{e}^{rt}$ associated to $\mathcal{L}_t u = u_t - r u$). -/
noncomputable def blackScholesGvimOne (r σ ρ S0 s t : ℝ) : ℝ :=
  s - 1 / (8 * r * ρ) * (S0 / 2 + Real.sqrt (s * S0)) *
      (Real.exp (r * t) * (4 * r + σ ^ 2) - σ ^ 2) -
    Real.sqrt (s * S0) / (2 * ρ)
theorem blackScholesGvimOne_def (r σ ρ S0 s t : ℝ) :
    blackScholesGvimOne r σ ρ S0 s t =
      s - 1 / (8 * r * ρ) * (S0 / 2 + Real.sqrt (s * S0)) *
          (Real.exp (r * t) * (4 * r + σ ^ 2) - σ ^ 2) -
        Real.sqrt (s * S0) / (2 * ρ) := rfl
@[simp] theorem blackScholesGvimOne_apply (r σ ρ S0 s t : ℝ) :
    blackScholesGvimOne r σ ρ S0 s t =
      s - 1 / (8 * r * ρ) * (S0 / 2 + Real.sqrt (s * S0)) *
          (Real.exp (r * t) * (4 * r + σ ^ 2) - σ ^ 2) -
        Real.sqrt (s * S0) / (2 * ρ) := rfl

/-- First GVIM approximant satisfies $u^{(1)}(s,t) = u^{(0)}(s,t) - \int_0^t \mathrm{e}^{r(t-\tau)}
\mathcal{N}_{t,s} u^{(0)}(s,\tau)\,d\tau$. -/
theorem blackScholesGvimOne_recurrence {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) (hr : r ≠ 0)
    (hρ : ρ ≠ 0) (t : ℝ) :
    blackScholesGvimOne r σ ρ S0 s t =
      blackScholesGvimZero ρ S0 s t -
        ∫ τ in (0 : ℝ)..t, Real.exp (r * (t - τ)) *
          blackScholesPDE r σ ρ (blackScholesGvimZero ρ S0) s τ := by
  have hint_eq :
      (∫ τ in (0 : ℝ)..t, Real.exp (r * (t - τ)) *
        blackScholesPDE r σ ρ (blackScholesGvimZero ρ S0) s τ) =
      ((4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0))) *
        ∫ τ in (0 : ℝ)..t, Real.exp (r * (t - τ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hpde : blackScholesPDE r σ ρ (blackScholesGvimZero ρ S0) s τ =
        (4 * r + σ ^ 2) / (8 * ρ) * (S0 / 2 + Real.sqrt (s * S0)) :=
      blackScholesPDE_admZero hs hS0 hρ τ
    rw [hpde, mul_comm]
  have hcomp :
      (∫ τ in (0 : ℝ)..t, Real.exp (r * (t - τ))) = ∫ τ in (0 : ℝ)..t, Real.exp (r * τ) := by
    simpa using intervalIntegral.integral_comp_sub_left (fun u ↦ Real.exp (r * u)) t
      (a := 0) (b := t)
  rw [hint_eq, hcomp, integral_exp_linear r t hr, blackScholesGvimOne_apply,
    blackScholesGvimZero_apply, blackScholesIC_apply]
  field_simp; ring

/-- First GVIM approximant satisfies $u^{(1)}(s,0) = f(s)$ for $r \ne 0$ and $\rho \ne 0$. -/
theorem blackScholesGvimOne_at_zero {r σ ρ : ℝ} (hr : r ≠ 0) (hρ : ρ ≠ 0) (S0 s : ℝ) :
    blackScholesGvimOne r σ ρ S0 s 0 = blackScholesIC ρ S0 s := by
  simp only [blackScholesGvimOne_apply, blackScholesIC_apply, mul_zero, Real.exp_zero, one_mul]
  field_simp; ring

/-- Corrected second GVIM approximant $u^{(2)}(s,t)$ for the nonlinear Black-Scholes PDE
(restoring the $\sigma^2 (4r + \sigma^2)^2$ numerator in the $\mathrm{e}^{2rt}$ coefficient). -/
noncomputable def blackScholesGvimTwo (r σ ρ S0 s t : ℝ) : ℝ :=
  s - (1 / (4 * ρ)) * (1 - σ ^ 2 / (2 * r) + σ ^ 4 / (16 * r ^ 2)) *
      (Real.sqrt (s * S0) - S0 * σ ^ 2 / (16 * r)) -
    (S0 * σ ^ 2 * (4 * r + σ ^ 2) ^ 2 / (1024 * r ^ 3 * ρ)) * Real.exp (2 * r * t) -
    ((4 * r + σ ^ 2) / (64 * r ^ 2 * ρ)) *
      ((4 * r - σ ^ 2) * (S0 + Real.sqrt (s * S0)) + 8 * r * Real.sqrt (s * S0)) *
      Real.exp (r * t) +
    ((16 * r ^ 2 - σ ^ 4) / (512 * r ^ 2 * ρ)) *
      (8 * r * Real.sqrt (s * S0) - σ ^ 2 * S0) * t * Real.exp (r * t)

theorem blackScholesGvimTwo_def (r σ ρ S0 s t : ℝ) :
    blackScholesGvimTwo r σ ρ S0 s t =
      s - (1 / (4 * ρ)) * (1 - σ ^ 2 / (2 * r) + σ ^ 4 / (16 * r ^ 2)) *
          (Real.sqrt (s * S0) - S0 * σ ^ 2 / (16 * r)) -
        (S0 * σ ^ 2 * (4 * r + σ ^ 2) ^ 2 / (1024 * r ^ 3 * ρ)) * Real.exp (2 * r * t) -
        ((4 * r + σ ^ 2) / (64 * r ^ 2 * ρ)) *
          ((4 * r - σ ^ 2) * (S0 + Real.sqrt (s * S0)) + 8 * r * Real.sqrt (s * S0)) *
          Real.exp (r * t) +
        ((16 * r ^ 2 - σ ^ 4) / (512 * r ^ 2 * ρ)) *
          (8 * r * Real.sqrt (s * S0) - σ ^ 2 * S0) * t * Real.exp (r * t) := rfl

@[simp] theorem blackScholesGvimTwo_apply (r σ ρ S0 s t : ℝ) :
    blackScholesGvimTwo r σ ρ S0 s t =
      s - (1 / (4 * ρ)) * (1 - σ ^ 2 / (2 * r) + σ ^ 4 / (16 * r ^ 2)) *
          (Real.sqrt (s * S0) - S0 * σ ^ 2 / (16 * r)) -
        (S0 * σ ^ 2 * (4 * r + σ ^ 2) ^ 2 / (1024 * r ^ 3 * ρ)) * Real.exp (2 * r * t) -
        ((4 * r + σ ^ 2) / (64 * r ^ 2 * ρ)) *
          ((4 * r - σ ^ 2) * (S0 + Real.sqrt (s * S0)) + 8 * r * Real.sqrt (s * S0)) *
          Real.exp (r * t) +
        ((16 * r ^ 2 - σ ^ 4) / (512 * r ^ 2 * ρ)) *
          (8 * r * Real.sqrt (s * S0) - σ ^ 2 * S0) * t * Real.exp (r * t) := rfl

/-- The corrected second GVIM approximant preserves $u^{(2)}(s,0) = f(s)$ for $r \ne 0$ and
$\rho \ne 0$. -/
theorem blackScholesGvimTwo_at_zero {r σ ρ : ℝ} (hr : r ≠ 0) (hρ : ρ ≠ 0) (S0 s : ℝ) :
    blackScholesGvimTwo r σ ρ S0 s 0 = blackScholesIC ρ S0 s := by
  simp only [blackScholesGvimTwo_apply, blackScholesIC_apply, mul_zero, Real.exp_zero, mul_one]
  field_simp; ring

/-- Second GVIM approximant satisfies
$u^{(2)}(s,t) = u^{(1)}(s,t) - \int_0^t \mathrm{e}^{r(t-\tau)} \mathcal{N}_{t,s}
u^{(1)}(s,\tau)\,d\tau$. -/
theorem blackScholesGvimTwo_recurrence {r σ ρ S0 s : ℝ} (hs : 0 < s) (hS0 : 0 ≤ S0) (hr : r ≠ 0)
    (hρ : ρ ≠ 0) (t : ℝ) :
    blackScholesGvimTwo r σ ρ S0 s t =
      blackScholesGvimOne r σ ρ S0 s t -
        ∫ τ in (0 : ℝ)..t, Real.exp (r * (t - τ)) *
          blackScholesPDE r σ ρ (blackScholesGvimOne r σ ρ S0) s τ := by
  set p0 : ℝ := (4 * r + σ ^ 2) *
    (64 * r ^ 2 * Real.sqrt (s * S0) - 16 * r * σ ^ 2 * Real.sqrt (s * S0) -
      12 * S0 * r * σ ^ 2 + S0 * σ ^ 4) / (1024 * r ^ 2 * ρ)
  set p1 : ℝ :=
    -(16 * r ^ 2 - σ ^ 4) * (8 * r * Real.sqrt (s * S0) - S0 * σ ^ 2) / (512 * r ^ 2 * ρ)
  set p2 : ℝ := S0 * σ ^ 2 * (4 * r + σ ^ 2) ^ 2 / (1024 * r ^ 2 * ρ)
  have hpde : ∀ τ : ℝ,
      blackScholesPDE r σ ρ (blackScholesGvimOne r σ ρ S0) s τ =
        p0 + p1 * Real.exp (r * τ) + p2 * Real.exp (2 * r * τ) := by
    intro τ
    have heq : blackScholesGvimOne r σ ρ S0 = fun z u ↦
        1 * z +
        (-(Real.sqrt S0 / (8 * r * ρ)) * (Real.exp (r * u) * (4 * r + σ ^ 2) - σ ^ 2) -
          Real.sqrt S0 / (2 * ρ)) * Real.sqrt z +
        (-(S0 / (16 * r * ρ)) * (Real.exp (r * u) * (4 * r + σ ^ 2) - σ ^ 2)) := by
      ext z u; rw [blackScholesGvimOne_apply, sqrt_mul_piecewise hS0 z]; ring
    rw [heq, blackScholesPDE_spatial_form r σ ρ _ _ _ hs τ]
    have hdt : HasDerivAt
        (fun u ↦ 1 * s +
          (-(Real.sqrt S0 / (8 * r * ρ)) * (Real.exp (r * u) * (4 * r + σ ^ 2) - σ ^ 2) -
            Real.sqrt S0 / (2 * ρ)) * Real.sqrt s +
          (-(S0 / (16 * r * ρ)) * (Real.exp (r * u) * (4 * r + σ ^ 2) - σ ^ 2)))
        ((-(Real.sqrt S0 / (8 * r * ρ)) * ((Real.exp (r * τ) * r) * (4 * r + σ ^ 2))) *
            Real.sqrt s +
          (-(S0 / (16 * r * ρ)) * ((Real.exp (r * τ) * r) * (4 * r + σ ^ 2)))) τ := by
      have h1 : HasDerivAt
          (fun u ↦ -(Real.sqrt S0 / (8 * r * ρ)) *
              (Real.exp (r * u) * (4 * r + σ ^ 2) - σ ^ 2) -
            Real.sqrt S0 / (2 * ρ))
          (-(Real.sqrt S0 / (8 * r * ρ)) * ((Real.exp (r * τ) * r) * (4 * r + σ ^ 2))) τ :=
        ((((hasDerivAt_exp_mul r τ).mul_const (4 * r + σ ^ 2)).sub_const (σ ^ 2)).const_mul
          (-(Real.sqrt S0 / (8 * r * ρ)))).sub_const _
      have h2 : HasDerivAt
          (fun u ↦ -(S0 / (16 * r * ρ)) * (Real.exp (r * u) * (4 * r + σ ^ 2) - σ ^ 2))
          (-(S0 / (16 * r * ρ)) * ((Real.exp (r * τ) * r) * (4 * r + σ ^ 2))) τ :=
        (((hasDerivAt_exp_mul r τ).mul_const (4 * r + σ ^ 2)).sub_const (σ ^ 2)).const_mul _
      exact (((h1.mul_const (Real.sqrt s)).const_add (1 * s)).add h2).congr_deriv (by ring)
    rw [hdt.deriv]
    dsimp [p0, p1, p2]
    rw [sqrt_mul_piecewise hS0 s]
    obtain ⟨hsq_s, hcube_s, hsq_S0⟩ := sqrt_sq_cube hs hS0
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hexp_dbl : Real.exp (2 * r * τ) = Real.exp (r * τ) ^ 2 := by
      rw [sq, exp_mul_exp_eq (by ring : r * τ + r * τ = 2 * r * τ)]
    rw [hexp_dbl]
    field_simp
    ring_nf at hsq_s hcube_s hsq_S0 ⊢
    simp only [hsq_s, hcube_s, hsq_S0]; ring
  have hint_eq :
      (∫ τ in (0 : ℝ)..t, Real.exp (r * (t - τ)) *
        blackScholesPDE r σ ρ (blackScholesGvimOne r σ ρ S0) s τ) =
      (p0 * Real.exp (r * t)) * (∫ τ in (0 : ℝ)..t, Real.exp (-r * τ)) +
      (p1 * Real.exp (r * t)) * (∫ _τ in (0 : ℝ)..t, (1 : ℝ)) +
      (p2 * Real.exp (r * t)) * (∫ τ in (0 : ℝ)..t, Real.exp (r * τ)) := by
    have hcongr : (∫ τ in (0 : ℝ)..t, Real.exp (r * (t - τ)) *
        blackScholesPDE r σ ρ (blackScholesGvimOne r σ ρ S0) s τ) =
        ∫ τ in (0 : ℝ)..t,
          ((p0 * Real.exp (r * t)) * Real.exp (-r * τ) + (p1 * Real.exp (r * t)) * (1 : ℝ)) +
            (p2 * Real.exp (r * t)) * Real.exp (r * τ) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [hpde τ]
      have h1 : Real.exp (r * (t - τ)) = Real.exp (r * t) * Real.exp (-r * τ) :=
        (exp_mul_exp_eq (by ring : r * t + -r * τ = r * (t - τ))).symm
      have h2 : Real.exp (r * (t - τ)) * Real.exp (r * τ) = Real.exp (r * t) := by
        rw [h1, mul_assoc, exp_mul_exp_eq (by ring : -r * τ + r * τ = 0), Real.exp_zero, mul_one]
      have h3 : Real.exp (r * (t - τ)) * Real.exp (2 * r * τ) =
          Real.exp (r * t) * Real.exp (r * τ) :=
        (exp_mul_exp_eq (by ring : r * (t - τ) + 2 * r * τ = r * t + r * τ)).trans
          (exp_mul_exp_eq (by ring : r * t + r * τ = r * t + r * τ)).symm
      linear_combination p0 * h1 + p1 * h2 + p2 * h3
    rw [hcongr, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · exact Continuous.intervalIntegrable (by fun_prop) 0 t
    · exact Continuous.intervalIntegrable (by fun_prop) 0 t
    · exact Continuous.intervalIntegrable (by fun_prop) 0 t
    · exact Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [hint_eq, integral_exp_linear (-r) t (neg_ne_zero.mpr hr), integral_exp_linear r t hr]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  rw [blackScholesGvimTwo_apply, blackScholesGvimOne_apply]
  have hexp_neg : Real.exp (-r * t) = (Real.exp (r * t))⁻¹ := by rw [neg_mul, Real.exp_neg]
  have hexp_dbl : Real.exp (2 * r * t) = Real.exp (r * t) ^ 2 := by
    rw [sq, exp_mul_exp_eq (by ring : r * t + r * t = 2 * r * t)]
  have hexp_ne : Real.exp (r * t) ≠ 0 := Real.exp_ne_zero _
  dsimp [p0, p1, p2]
  rw [hexp_neg, hexp_dbl]
  field_simp; ring

end

end Papers.arxiv_2103_08356
