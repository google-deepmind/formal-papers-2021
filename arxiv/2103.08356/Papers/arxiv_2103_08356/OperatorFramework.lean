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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General BLUES Iteration Framework for Nonlinear Evolution PDEs

Formalizes the BLUES (Beyond Linear Use of Equation Superposition) operator decomposition,
Duhamel space-time convolution, and recursive iteration scheme for first-order-in-time nonlinear
partial differential equations from Section 2 of Berx and Indekeu (`arXiv:2103.08356v4`).

## Main declarations

- `heatKernel1D`: one-dimensional heat kernel $G(x,t) = \mathrm{e}^{-x^2/(4Dt)} / \sqrt{4\pi Dt}$.
- `linearHeatOp`, `residualOp`: linear diffusion operator and nonlinear residual $\mathcal{R}_x$.
- `bluesSpaceTimeConv`, `bluesStep`, `bluesIter`: space-time Duhamel convolution and $n$-th
  BLUES approximant $u^{(n)}(x,t) = u^{(0)}(x,t) + (B \ast \mathcal{R}_x u^{(n-1)})(x,t)$.
- `odeGreenFn`, `bluesOdeStep`, `bluesOdeIter`: specialization to spatially derivative-free linear
  operators $\mathcal{L}_t u = u_t + \lambda u$ with causal exponential Green function
  $G(\tau) = \Theta(\tau)\mathrm{e}^{-\lambda\tau}$.
- `bluesOdeStep_fixed_of_pde`, `bluesOdeIter_eq_of_fixed`: exactness and fixed-point invariance.

## Source correspondence

- `sec:BLUES_method_pde`, equations `(76)`–`(164)` in `BLUESPDE21JulyResub.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2103_08356

open MeasureTheory intervalIntegral

@[expose] public section

/-- One-dimensional heat kernel $G(x,t) = \mathrm{e}^{-x^2/(4Dt)} / \sqrt{4\pi Dt}$ for diffusivity
$D > 0$ and time $t > 0$. -/
noncomputable def heatKernel1D (D x t : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (4 * D * t)) / Real.sqrt (4 * Real.pi * D * t)

theorem heatKernel1D_def (D x t : ℝ) :
    heatKernel1D D x t = Real.exp (-x ^ 2 / (4 * D * t)) / Real.sqrt (4 * Real.pi * D * t) :=
  rfl

@[simp]
theorem heatKernel1D_apply (D x t : ℝ) :
    heatKernel1D D x t = Real.exp (-x ^ 2 / (4 * D * t)) / Real.sqrt (4 * Real.pi * D * t) :=
  rfl

/-- Positivity of the one-dimensional heat kernel for $D > 0$ and $t > 0$. -/
theorem heatKernel1D_pos {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    0 < heatKernel1D D x t := by
  rw [heatKernel1D_apply]
  refine div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr ?_)
  positivity

/-- Unit spatial mass $\int_{\mathbb{R}} G(x - y, t)\,dy = 1$ of the one-dimensional heat kernel
for $D > 0$ and $t > 0$. -/
theorem integral_heatKernel1D {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    ∫ y : ℝ, heatKernel1D D (x - y) t = 1 := by
  have hpi : 0 < 4 * Real.pi * D * t := by positivity
  have hshift :
      (∫ y : ℝ, heatKernel1D D (x - y) t) = ∫ z : ℝ, heatKernel1D D z t := by
    have h1 : (∫ y : ℝ, heatKernel1D D (x - y) t) = ∫ y : ℝ, heatKernel1D D (y - x) t := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [heatKernel1D_apply]
      ring_nf
    rw [h1, integral_sub_right_eq_self (fun z ↦ heatKernel1D D z t) x]
  rw [hshift]
  simp only [heatKernel1D_apply, MeasureTheory.integral_div]
  have hrew : (∫ z : ℝ, Real.exp (-z ^ 2 / (4 * D * t))) =
      ∫ z : ℝ, Real.exp (-(1 / (4 * D * t)) * z ^ 2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    ring_nf
  rw [hrew, integral_gaussian (1 / (4 * D * t))]
  have hsqrt : Real.sqrt (Real.pi / (1 / (4 * D * t))) = Real.sqrt (4 * Real.pi * D * t) := by
    congr 1
    field_simp
  rw [hsqrt, div_self (ne_of_gt (Real.sqrt_pos.mpr hpi))]

/-- The heat kernel solves $\partial_t G - D \partial_{xx} G = 0$ for $D > 0$ and $t > 0$. -/
theorem heatKernel1D_pde {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ heatKernel1D D x s) t -
      D * deriv (fun y ↦ deriv (fun z ↦ heatKernel1D D z t) y) x = 0 := by
  have hDne : D ≠ 0 := ne_of_gt hD
  have htne : t ≠ 0 := ne_of_gt ht
  have hpi : 0 < 4 * Real.pi * D * t := by positivity
  have hsq_ne : Real.sqrt (4 * Real.pi * D * t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
  have hdt : HasDerivAt (fun s ↦ heatKernel1D D x s)
      ((x ^ 2 / (4 * D * t ^ 2) - 1 / (2 * t)) * heatKernel1D D x t) t := by
    have h1 : HasDerivAt (fun s ↦ -x ^ 2 / (4 * D * s)) (x ^ 2 / (4 * D * t ^ 2)) t := by
      have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv htne
      convert hinv.const_mul (-x ^ 2 / (4 * D)) using 1
      · ext s
        ring
      · field_simp
    have hexp : HasDerivAt (fun s ↦ Real.exp (-x ^ 2 / (4 * D * s)))
        (Real.exp (-x ^ 2 / (4 * D * t)) * (x ^ 2 / (4 * D * t ^ 2))) t :=
      (Real.hasDerivAt_exp _).comp t h1
    have hlin : HasDerivAt (fun s ↦ 4 * Real.pi * D * s) (4 * Real.pi * D) t := by
      simpa using (hasDerivAt_id t).const_mul (4 * Real.pi * D)
    have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (4 * Real.pi * D * s))
        ((4 * Real.pi * D) / (2 * Real.sqrt (4 * Real.pi * D * t))) t :=
      HasDerivAt.sqrt hlin (ne_of_gt hpi)
    convert hexp.div hsqrt hsq_ne using 1
    · ext s
      simp [heatKernel1D_apply]
    · rw [heatKernel1D_apply]
      have hsq_sq : Real.sqrt (4 * Real.pi * D * t) ^ 2 = 4 * Real.pi * D * t :=
        Real.sq_sqrt (le_of_lt hpi)
      field_simp
      ring_nf at hsq_sq ⊢
      rw [hsq_sq]
      ring
  have hdx1 : ∀ y : ℝ, HasDerivAt (fun z ↦ heatKernel1D D z t)
      ((-y / (2 * D * t)) * heatKernel1D D y t) y := by
    intro y
    have h1 : HasDerivAt (fun z ↦ -z ^ 2 / (4 * D * t)) (-y / (2 * D * t)) y := by
      have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
        simpa using hasDerivAt_pow 2 y
      convert hp.const_mul (-1 / (4 * D * t)) using 1
      · ext z
        ring
      · field_simp
        norm_num
    have hexp : HasDerivAt (fun z ↦ Real.exp (-z ^ 2 / (4 * D * t)))
        (Real.exp (-y ^ 2 / (4 * D * t)) * (-y / (2 * D * t))) y :=
      (Real.hasDerivAt_exp _).comp y h1
    convert hexp.div_const (Real.sqrt (4 * Real.pi * D * t)) using 1
    · ext z
      simp [heatKernel1D_apply]
    · rw [heatKernel1D_apply]
      ring
  have hdx_eq : (fun y ↦ deriv (fun z ↦ heatKernel1D D z t) y) =
      fun y ↦ (-y / (2 * D * t)) * heatKernel1D D y t := by
    ext y
    exact (hdx1 y).deriv
  have hdx2 : HasDerivAt (fun y ↦ (-y / (2 * D * t)) * heatKernel1D D y t)
      ((x ^ 2 / (4 * D ^ 2 * t ^ 2) - 1 / (2 * D * t)) * heatKernel1D D x t) x := by
    have hlin : HasDerivAt (fun y ↦ -y / (2 * D * t)) (-1 / (2 * D * t)) x := by
      convert (hasDerivAt_id x).const_mul (-1 / (2 * D * t)) using 1
      · ext y
        simp only [id_eq]
        ring
      · simp
    convert hlin.mul (hdx1 x) using 1
    field_simp
    ring
  rw [hdt.deriv, hdx_eq, hdx2.deriv]
  field_simp
  ring

/-- Linear one-dimensional heat operator $\mathcal{L}_{t,x} u = u_t - D u_{xx}$. -/
noncomputable def linearHeatOp (D : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - D * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x

theorem linearHeatOp_def (D : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    linearHeatOp D u x t =
      deriv (fun s ↦ u x s) t - D * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x :=
  rfl

@[simp]
theorem linearHeatOp_apply (D : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    linearHeatOp D u x t =
      deriv (fun s ↦ u x s) t - D * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x :=
  rfl

/-- Residual operator $\mathcal{R}_x u = \mathcal{L}_{t,x} u - \mathcal{N}_{t,x} u$ measuring the
difference between the chosen linear operator and the target nonlinear operator. -/
def residualOp (L N : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  L u x t - N u x t

theorem residualOp_def (L N : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    residualOp L N u x t = L u x t - N u x t :=
  rfl

@[simp]
theorem residualOp_apply (L N : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    residualOp L N u x t = L u x t - N u x t :=
  rfl

/-- Spatial convolution $(B(\cdot, t) \ast f)(x) = \int_{\mathbb{R}} B(x - y, t) f(y)\,dy$
propagating the initial datum $f$ under the linear Green/BLUES function $B$. -/
noncomputable def bluesSpatialConv (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ y : ℝ, B (x - y) t * f y

theorem bluesSpatialConv_def (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    bluesSpatialConv B f x t = ∫ y : ℝ, B (x - y) t * f y :=
  rfl

@[simp]
theorem bluesSpatialConv_apply (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    bluesSpatialConv B f x t = ∫ y : ℝ, B (x - y) t * f y :=
  rfl

/-- Space-time Duhamel convolution $(B \ast \varphi)(x,t) = \int_0^t \int_{\mathbb{R}}
B(x - y, t - s) \varphi(y, s)\,dy\,ds$ for $t \ge 0$. -/
noncomputable def bluesSpaceTimeConv (B : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∫ y : ℝ, B (x - y) (t - s) * φ y s

theorem bluesSpaceTimeConv_def (B : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    bluesSpaceTimeConv B φ x t = ∫ s in (0 : ℝ)..t, ∫ y : ℝ, B (x - y) (t - s) * φ y s :=
  rfl

@[simp]
theorem bluesSpaceTimeConv_apply (B : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    bluesSpaceTimeConv B φ x t = ∫ s in (0 : ℝ)..t, ∫ y : ℝ, B (x - y) (t - s) * φ y s :=
  rfl

/-- One step of the BLUES iteration $u \mapsto u^{(0)} + B \ast \mathcal{R}_x u$. -/
noncomputable def bluesStep (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  bluesSpatialConv B f x t + bluesSpaceTimeConv B (R u) x t

theorem bluesStep_def (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    bluesStep B f R u x t = bluesSpatialConv B f x t + bluesSpaceTimeConv B (R u) x t :=
  rfl

@[simp]
theorem bluesStep_apply (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    bluesStep B f R u x t = bluesSpatialConv B f x t + bluesSpaceTimeConv B (R u) x t :=
  rfl

/-- Sequence of BLUES analytical approximants $u^{(n)}(x,t)$ defined recursively by
$u^{(0)} = B(\cdot, t) \ast f$ and $u^{(n+1)} = u^{(0)} + B \ast \mathcal{R}_x u^{(n)}$. -/
noncomputable def bluesIter (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) :
    ℕ → ℝ → ℝ → ℝ
  | 0 => bluesSpatialConv B f
  | n + 1 => bluesStep B f R (bluesIter B f R n)

@[simp]
theorem bluesIter_zero (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) :
    bluesIter B f R 0 = bluesSpatialConv B f :=
  rfl

@[simp]
theorem bluesIter_succ (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (n : ℕ) :
    bluesIter B f R (n + 1) = bluesStep B f R (bluesIter B f R n) :=
  rfl

/-- Every BLUES iterate agrees with the zeroth approximant at $t = 0$. -/
theorem bluesIter_at_zero_time (B : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (n : ℕ) (x : ℝ) :
    bluesIter B f R n x 0 = bluesSpatialConv B f x 0 := by
  cases n with
  | zero => rfl
  | succ n => simp [bluesStep_apply, bluesSpaceTimeConv_apply]

/-- Causal exponential Green function $G(\tau) = \Theta(\tau)\mathrm{e}^{-\lambda\tau}$ for
the spatially derivative-free linear operator $\mathcal{L}_t u = u_t + \lambda u$. -/
noncomputable def odeGreenFn (lam τ : ℝ) : ℝ :=
  if 0 ≤ τ then Real.exp (-lam * τ) else 0

theorem odeGreenFn_def (lam τ : ℝ) :
    odeGreenFn lam τ = if 0 ≤ τ then Real.exp (-lam * τ) else 0 :=
  rfl

@[simp]
theorem odeGreenFn_of_nonneg (lam : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    odeGreenFn lam τ = Real.exp (-lam * τ) :=
  ite_eq_left_iff.mpr (fun h ↦ absurd hτ h)

@[simp]
theorem odeGreenFn_of_neg (lam : ℝ) {τ : ℝ} (hτ : τ < 0) :
    odeGreenFn lam τ = 0 :=
  ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hτ))

/-- Single BLUES iteration step for a spatially derivative-free linear operator
$\mathcal{L}_t u = u_t + \lambda u$, mapping $u$ to
$f(x)\mathrm{e}^{-\lambda t} + \int_0^t \mathrm{e}^{-\lambda(t-s)}(\mathcal{R}_x u)(x,s)\,ds$. -/
noncomputable def bluesOdeStep (lam : ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  f x * Real.exp (-lam * t) + ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * R u x s

theorem bluesOdeStep_def (lam : ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    bluesOdeStep lam R f u x t =
      f x * Real.exp (-lam * t) + ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * R u x s :=
  rfl

@[simp]
theorem bluesOdeStep_apply (lam : ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    bluesOdeStep lam R f u x t =
      f x * Real.exp (-lam * t) + ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * R u x s :=
  rfl

/-- Sequence of BLUES approximants for $\mathcal{L}_t u = u_t + \lambda u$. -/
noncomputable def bluesOdeIter (lam : ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    ℕ → ℝ → ℝ → ℝ
  | 0 => fun x t ↦ f x * Real.exp (-lam * t)
  | n + 1 => bluesOdeStep lam R f (bluesOdeIter lam R f n)

@[simp]
theorem bluesOdeIter_zero (lam : ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    bluesOdeIter lam R f 0 x t = f x * Real.exp (-lam * t) :=
  rfl

@[simp]
theorem bluesOdeIter_succ (lam : ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ) (n : ℕ) :
    bluesOdeIter lam R f (n + 1) = bluesOdeStep lam R f (bluesOdeIter lam R f n) :=
  rfl

/-- Every iterate in the spatially derivative-free BLUES scheme satisfies the initial condition
$u^{(n)}(x, 0) = f(x)$. -/
theorem bluesOdeIter_at_zero_time (lam : ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (n : ℕ) (x : ℝ) :
    bluesOdeIter lam R f n x 0 = f x := by
  cases n with
  | zero => simp
  | succ n => simp [bluesOdeStep_apply]

/-- If iterate $k$ equals a fixed point $u$ of `bluesOdeStep`, then all iterates $n \ge k$
equal $u$. -/
theorem bluesOdeIter_eq_of_fixed {lam : ℝ} {R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {k : ℕ} (hk : bluesOdeIter lam R f k = u)
    (hfix : bluesOdeStep lam R f u = u) :
    ∀ n : ℕ, k ≤ n → bluesOdeIter lam R f n = u := by
  intro n hkn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction m with
  | zero => simpa using hk
  | succ m ih =>
      rw [← Nat.add_assoc, bluesOdeIter_succ, ih (Nat.le_add_right k m), hfix]

/-- Duhamel fixed-point identity: any smooth solution of $u_t + \lambda u = \mathcal{R}_x u$
with $u(x,0) = f(x)$ is a fixed point of `bluesOdeStep`. -/
theorem bluesOdeStep_fixed_of_pde {lam : ℝ} {R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hic : ∀ x, u x 0 = f x)
    (hpde : ∀ x s, HasDerivAt (fun τ ↦ u x τ) (R u x s - lam * u x s) s)
    (hint : ∀ x t, IntervalIntegrable
      (fun s ↦ Real.exp (-lam * (t - s)) * R u x s) volume 0 t) :
    bluesOdeStep lam R f u = u := by
  ext x t
  rw [bluesOdeStep_apply]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (-lam * (t - τ)) * u x τ)
        (Real.exp (-lam * (t - s)) * R u x s) s := by
    intro s _
    have h1 : HasDerivAt (fun τ ↦ -lam * (t - τ)) lam s := by
      convert ((hasDerivAt_id s).const_sub t).const_mul (-lam) using 1
      · ext τ
        simp only [id_eq]
      · ring
    have hexp : HasDerivAt (fun τ ↦ Real.exp (-lam * (t - τ)))
        (Real.exp (-lam * (t - s)) * lam) s :=
      (Real.hasDerivAt_exp _).comp s h1
    convert hexp.mul (hpde x s) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (hint x t)]
  simp [hic x]
  ring

end

end Papers.arxiv_2103_08356
