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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical PDE Test Cases: Reaction–Diffusion–Convection and Porous Medium Equations

Formalizes Sections 3.1 and 3.2 (`sec:ramos`, `sec:porous_medium`) of Berx and Indekeu
(`arXiv:2103.08356v4`) under standard Lean axioms, comparing exact solutions, Adomian
decomposition (ADM), variational iteration (VIM), Green-function variational iteration (GVIM),
and BLUES iteration on:

1. The reaction-diffusion-convection equation $u_t - u_{xx} + u u_x + u(u + 2) = 0$.
2. The quadratic porous medium equation with growth or decay
   $w_t - 2 w w_{xx} - 2 w_x^2 - \beta w = 0$.

## Source correspondence

- `sec:ramos`, equations `(175)`–`(299)` in `BLUESPDE21JulyResub.tex`.
- `sec:porous_medium`, equations `(312)`–`(412)` in `BLUESPDE21JulyResub.tex`.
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

private theorem hasDerivAt_exp_neg_mul (g : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun z ↦ Real.exp (-z) * g t) (-(Real.exp (-x) * g t)) x := by
  have hexp : HasDerivAt (fun z ↦ Real.exp (-z)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  convert hexp.mul_const (g t) using 1
  ring

private theorem deriv_exp_neg_mul_x (g : ℝ → ℝ) (x t : ℝ) :
    deriv (fun z ↦ Real.exp (-z) * g t) x = -(Real.exp (-x) * g t) :=
  (hasDerivAt_exp_neg_mul g x t).deriv

private theorem deriv2_exp_neg_mul_x (g : ℝ → ℝ) (x t : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ Real.exp (-z) * g t) y) x = Real.exp (-x) * g t := by
  have heq : (fun y ↦ deriv (fun z ↦ Real.exp (-z) * g t) y) =
      fun y ↦ -(Real.exp (-y) * g t) := by
    ext y; exact deriv_exp_neg_mul_x g y t
  rw [heq]
  simpa using ((hasDerivAt_exp_neg_mul g x t).neg).deriv

private theorem deriv_affine_x (a b x : ℝ) :
    deriv (fun z ↦ a * z + b) x = a :=
  ((((hasDerivAt_id x).const_mul a).add_const b).congr_deriv (by ring)).deriv

private theorem deriv2_affine_x (a b x : ℝ) :
    deriv (fun y ↦ deriv (fun z ↦ a * z + b) y) x = 0 := by
  have heq : (fun y ↦ deriv (fun z ↦ a * z + b) y) = fun _ ↦ a := by
    ext y; exact deriv_affine_x a b y
  rw [heq, deriv_const]

private theorem tendsto_exp_neg_mul_pow_atTop (k : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-2 * t) * t ^ k) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hmul := h1.mul h2
  rw [zero_mul] at hmul
  refine hmul.congr fun t ↦ ?_
  rw [mul_assoc, exp_mul_exp_eq (by ring : -t + -t = -2 * t), mul_comm]

private theorem tendsto_sum_exp_neg_mul (n : ℕ) (a : ℕ → ℝ) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ Finset.range n, a i * (Real.exp (-2 * t) * t ^ i))
      atTop (𝓝 0) := by
  induction n with
  | zero => simp
  | succ m ih =>
      have hterm : Tendsto (fun t : ℝ ↦ a m * (Real.exp (-2 * t) * t ^ m)) atTop (𝓝 0) := by
        simpa using (tendsto_exp_neg_mul_pow_atTop m).const_mul (a m)
      simpa [Finset.sum_range_succ] using ih.add hterm

private theorem tendsto_sum_range_exp (y : ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), y ^ i / (i.factorial : ℝ))
      atTop (𝓝 (Real.exp y)) := by
  have hsum : HasSum (fun i : ℕ ↦ y ^ i / (i.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  exact hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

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

/-! ### 3.1 Reaction-Diffusion-Convection Equation (`sec:ramos`) -/

/-- Nonlinear reaction-diffusion-convection PDE operator
$\mathcal{N}_{t,x} u = u_t - u_{xx} + u u_x + u(u + 2)$. -/
noncomputable def ramosPDE (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t - deriv (fun y ↦ deriv (fun z ↦ u z t) y) x +
    u x t * deriv (fun z ↦ u z t) x + u x t * (u x t + 2)

theorem ramosPDE_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    ramosPDE u x t = deriv (fun s ↦ u x s) t - deriv (fun y ↦ deriv (fun z ↦ u z t) y) x +
      u x t * deriv (fun z ↦ u z t) x + u x t * (u x t + 2) := rfl

@[simp] theorem ramosPDE_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    ramosPDE u x t = deriv (fun s ↦ u x s) t - deriv (fun y ↦ deriv (fun z ↦ u z t) y) x +
      u x t * deriv (fun z ↦ u z t) x + u x t * (u x t + 2) := rfl

/-- Exact solution $u(x,t) = \mathrm{e}^{-(x+t)}$ of the reaction-diffusion-convection PDE with
initial condition $u(x,0) = \mathrm{e}^{-x}$. -/
noncomputable def ramosExact (x t : ℝ) : ℝ := Real.exp (-(x + t))

theorem ramosExact_def (x t : ℝ) : ramosExact x t = Real.exp (-(x + t)) := rfl
@[simp] theorem ramosExact_apply (x t : ℝ) : ramosExact x t = Real.exp (-(x + t)) := rfl

/-- The exact solution satisfies $u(x,0) = \mathrm{e}^{-x}$. -/
theorem ramosExact_at_zero (x : ℝ) : ramosExact x 0 = Real.exp (-x) := by simp

private theorem ramosPDE_exp_neg_mul (g : ℝ → ℝ) (x t : ℝ) :
    ramosPDE (fun z s ↦ Real.exp (-z) * g s) x t = Real.exp (-x) * (deriv g t + g t) := by
  rw [ramosPDE_apply, deriv_exp_neg_mul_x, deriv2_exp_neg_mul_x, deriv_const_mul_field]
  ring

/-- The exact solution $u(x,t) = \mathrm{e}^{-(x+t)}$ satisfies $\mathcal{N}_{t,x} u = 0$. -/
theorem ramosExact_solves_pde (x t : ℝ) : ramosPDE ramosExact x t = 0 := by
  have heq : ramosExact = fun z s ↦ Real.exp (-z) * Real.exp (-s) := by
    ext z s; rw [ramosExact_apply, exp_mul_exp_eq (by ring : -z + -s = -(z + s))]
  rw [heq, ramosPDE_exp_neg_mul]
  have hdt : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
  rw [hdt.deriv]
  ring

/-- $n$-th ADM/VIM approximant $u^{(n)}(x,t) = \mathrm{e}^{-x}\sum_{i=0}^n (-t)^i / i!$ for the
reaction-diffusion-convection PDE. -/
noncomputable def ramosAdmIter (n : ℕ) (x t : ℝ) : ℝ :=
  Real.exp (-x) * ∑ i ∈ Finset.range (n + 1), (-t) ^ i / (i.factorial : ℝ)

theorem ramosAdmIter_def (n : ℕ) (x t : ℝ) :
    ramosAdmIter n x t =
      Real.exp (-x) * ∑ i ∈ Finset.range (n + 1), (-t) ^ i / (i.factorial : ℝ) := rfl

@[simp] theorem ramosAdmIter_apply (n : ℕ) (x t : ℝ) :
    ramosAdmIter n x t =
      Real.exp (-x) * ∑ i ∈ Finset.range (n + 1), (-t) ^ i / (i.factorial : ℝ) := rfl

/-- The ADM/VIM closed-form approximants satisfy the VIM/ADM integral recurrence. -/
theorem ramosAdmIter_recurrence (n : ℕ) (x t : ℝ) :
    ramosAdmIter (n + 1) x t =
      Real.exp (-x) -
        ∫ s in (0 : ℝ)..t,
          (-deriv (fun y ↦ deriv (fun z ↦ ramosAdmIter n z s) y) x +
            ramosAdmIter n x s * deriv (fun z ↦ ramosAdmIter n z s) x +
            ramosAdmIter n x s * (ramosAdmIter n x s + 2)) := by
  set g : ℝ → ℝ := fun s ↦ ∑ i ∈ Finset.range (n + 1), (-s) ^ i / (i.factorial : ℝ)
  have hu_eq : ramosAdmIter n = fun z τ ↦ Real.exp (-z) * g τ := by
    ext z τ; rw [ramosAdmIter_apply]
  have hint_eq :
      (∫ s in (0 : ℝ)..t,
        (-deriv (fun y ↦ deriv (fun z ↦ ramosAdmIter n z s) y) x +
          ramosAdmIter n x s * deriv (fun z ↦ ramosAdmIter n z s) x +
          ramosAdmIter n x s * (ramosAdmIter n x s + 2))) =
      ∫ s in (0 : ℝ)..t, Real.exp (-x) * g s := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hu_eq, deriv_exp_neg_mul_x g x s, deriv2_exp_neg_mul_x g x s]
    ring
  rw [hint_eq]
  set F : ℝ → ℝ := fun s ↦
    -Real.exp (-x) * ∑ i ∈ Finset.range (n + 1), (-s) ^ (i + 1) / ((i + 1).factorial : ℝ)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (Real.exp (-x) * g s) s := by
    intro s _
    have hsum : HasDerivAt
        (fun τ ↦ ∑ i ∈ Finset.range (n + 1), (-τ) ^ (i + 1) / ((i + 1).factorial : ℝ))
        (∑ i ∈ Finset.range (n + 1), -((-s) ^ i / (i.factorial : ℝ))) s := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hp : HasDerivAt (fun τ ↦ (-τ) ^ (i + 1))
          (((i + 1 : ℕ) : ℝ) * (-s) ^ i * (-1)) s :=
        (hasDerivAt_pow (i + 1) (-s)).comp s (hasDerivAt_id s).neg
      convert hp.div_const (((i + 1).factorial : ℝ)) using 1
      rw [Nat.factorial_succ]; push_cast
      have hfac : ((i + 1 : ℝ) * (i.factorial : ℝ)) ≠ 0 := by positivity
      field_simp
    convert hsum.const_mul (-Real.exp (-x)) using 1
    simp only [g, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) 0 t)]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, ramosAdmIter_apply, Finset.sum_range_succ']
  dsimp [F]; simp only [pow_zero, Nat.cast_one, div_one]; ring

/-- Convergence of the ADM/VIM approximants to the exact solution as $n \to \infty$. -/
theorem tendsto_ramosAdmIter (x t : ℝ) :
    Tendsto (fun n ↦ ramosAdmIter n x t) atTop (𝓝 (ramosExact x t)) := by
  have h : Tendsto
      (fun n : ℕ ↦ Real.exp (-x) * ∑ i ∈ Finset.range (n + 1), (-t) ^ i / (i.factorial : ℝ))
      atTop (𝓝 (Real.exp (-x) * Real.exp (-t))) :=
    (tendsto_sum_range_exp (-t)).const_mul (Real.exp (-x))
  have heq : (fun n : ℕ ↦ ramosAdmIter n x t) =
      fun n : ℕ ↦ Real.exp (-x) * ∑ i ∈ Finset.range (n + 1), (-t) ^ i / (i.factorial : ℝ) := by
    ext n; rw [ramosAdmIter_apply]
  rw [heq, ramosExact_apply, ← exp_mul_exp_eq (by ring : -x + -t = -(x + t))]
  exact h

/-- For every order $n \ge 1$, the ADM/VIM error diverges as $t \to \infty$ (line `295`). -/
theorem tendsto_ramosAdmError_atTop {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Tendsto (fun t ↦ |ramosExact x t - ramosAdmIter n x t|) atTop atTop := by
  have hex : Tendsto (fun t ↦ |ramosExact x t|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-x) * Real.exp (-t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (Real.exp (-x))
    simpa only [abs_zero] using (h0.congr fun t ↦ by
      rw [ramosExact_apply, exp_mul_exp_eq (by ring : -x + -t = -(x + t))]).abs
  set q : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ n / (n.factorial : ℝ) +
    ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i.factorial : ℝ) * t ^ (n - i))
  have hq_tail : ∀ m ≤ n, Tendsto (fun t : ℝ ↦
      ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i / ((i.factorial : ℝ) * t ^ (n - i))) atTop (𝓝 0) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
        have ht : Tendsto
            (fun t : ℝ ↦ (-1 : ℝ) ^ m / (m.factorial * t ^ (n - m))) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
            (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < m.factorial)
              (Filter.tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hm)))).const_mul ((-1 : ℝ) ^ m)
        simpa [Finset.sum_range_succ] using (ih (Nat.le_of_succ_le hm)).add ht
  have hq0 : Tendsto q atTop (𝓝 ((-1 : ℝ) ^ n / (n.factorial : ℝ))) := by
    simpa [q] using tendsto_const_nhds.add (hq_tail n le_rfl)
  have hq := hq0.abs.const_mul (Real.exp (-x))
  have hC : 0 < Real.exp (-x) * |(-1 : ℝ) ^ n / (n.factorial : ℝ)| := by positivity
  have hadm : Tendsto (fun t ↦ |ramosAdmIter n x t|) atTop atTop := by
    refine (hq.pos_mul_atTop hC (Filter.tendsto_pow_atTop (Nat.ne_zero_of_lt hn))).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_)
    have hsum : (∑ i ∈ Finset.range n, (-t) ^ i / (i.factorial : ℝ)) =
        t ^ n * ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i / ((i.factorial : ℝ) * t ^ (n - i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have : t ^ (n - i) ≠ 0 := pow_ne_zero _ ht.ne'; have : (i.factorial : ℝ) ≠ 0 := by positivity
      rw [neg_eq_neg_one_mul t, mul_pow]; field_simp
      rw [mul_comm, ← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
    have hrew : ramosAdmIter n x t = Real.exp (-x) * t ^ n * q t := by
      rw [ramosAdmIter_apply, Finset.sum_range_succ, hsum, neg_eq_neg_one_mul t, mul_pow]
      dsimp [q]; ring
    dsimp only
    rw [hrew, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos ht n)]; ring
  refine Filter.tendsto_atTop_mono (fun t ↦ ?_)
    (hadm.atTop_add (by simpa only [neg_zero] using hex.neg))
  rw [← sub_eq_add_neg, abs_sub_comm (ramosExact x t)]
  exact abs_sub_abs_le_abs_sub (ramosAdmIter n x t) (ramosExact x t)

/-- $n$-th GVIM approximant for the reaction-diffusion-convection PDE. -/
noncomputable def ramosGvimIter (n : ℕ) (x t : ℝ) : ℝ :=
  Real.exp (-x) / (2 : ℝ) ^ n +
    Real.exp (-2 * t - x) *
      ∑ i ∈ Finset.range n,
        ((2 : ℝ) ^ (n - i) - 1) / ((2 : ℝ) ^ (n - i) * (i.factorial : ℝ)) * t ^ i

theorem ramosGvimIter_def (n : ℕ) (x t : ℝ) :
    ramosGvimIter n x t =
      Real.exp (-x) / (2 : ℝ) ^ n +
        Real.exp (-2 * t - x) *
          ∑ i ∈ Finset.range n,
            ((2 : ℝ) ^ (n - i) - 1) / ((2 : ℝ) ^ (n - i) * (i.factorial : ℝ)) * t ^ i := rfl

@[simp] theorem ramosGvimIter_apply (n : ℕ) (x t : ℝ) :
    ramosGvimIter n x t =
      Real.exp (-x) / (2 : ℝ) ^ n +
        Real.exp (-2 * t - x) *
          ∑ i ∈ Finset.range n,
            ((2 : ℝ) ^ (n - i) - 1) / ((2 : ℝ) ^ (n - i) * (i.factorial : ℝ)) * t ^ i := rfl

/-- Zeroth GVIM approximant $u^{(0)}(x,t) = \mathrm{e}^{-x}$. -/
theorem ramosGvimIter_zero (x t : ℝ) : ramosGvimIter 0 x t = Real.exp (-x) := by simp

/-- First GVIM approximant $u^{(1)}(x,t) = \frac{1}{2}\mathrm{e}^{-x} +
\frac{1}{2}\mathrm{e}^{-2t-x}$. -/
theorem ramosGvimIter_one (x t : ℝ) :
    ramosGvimIter 1 x t = Real.exp (-x) / 2 + Real.exp (-2 * t - x) / 2 := by
  rw [ramosGvimIter_apply, Finset.range_one, Finset.sum_singleton]
  norm_num; ring

private theorem ramosGvimIter_at_zero (n : ℕ) (x : ℝ) :
    ramosGvimIter n x 0 = Real.exp (-x) := by
  cases n with
  | zero => simp
  | succ n =>
      rw [ramosGvimIter_apply, Finset.sum_range_succ']
      have htail :
          (∑ k ∈ Finset.range n,
            ((2 : ℝ) ^ (n + 1 - (k + 1)) - 1) /
              ((2 : ℝ) ^ (n + 1 - (k + 1)) * ((k + 1).factorial : ℝ)) * (0 : ℝ) ^ (k + 1)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp
      rw [htail]
      simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, mul_zero,
        zero_add, zero_sub]
      have hpow : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp; ring

/-- The GVIM closed-form approximants satisfy the GVIM integral recurrence
$u^{(n+1)}(x,t) = u^{(n)}(x,t) -
\int_0^t \mathrm{e}^{-2(t-s)} \mathcal{N}_{t,x} u^{(n)}(x,s)\,ds$. -/
theorem ramosGvimIter_recurrence (n : ℕ) (x t : ℝ) :
    ramosGvimIter (n + 1) x t =
      ramosGvimIter n x t -
        ∫ s in (0 : ℝ)..t, Real.exp (-2 * (t - s)) * ramosPDE (ramosGvimIter n) x s := by
  set c : ℕ → ℝ := fun i ↦
    ((2 : ℝ) ^ (n - i) - 1) / ((2 : ℝ) ^ (n - i) * (i.factorial : ℝ))
  set g : ℝ → ℝ := fun s ↦
    1 / (2 : ℝ) ^ n + Real.exp (-2 * s) * ∑ i ∈ Finset.range n, c i * s ^ i
  have hu_eq : ramosGvimIter n = fun z s ↦ Real.exp (-z) * g s := by
    ext z s; rw [ramosGvimIter_apply]; dsimp [g, c]
    rw [← exp_mul_exp_eq (by ring : -z + -2 * s = -2 * s - z)]; ring
  set F : ℝ → ℝ := fun s ↦
    Real.exp (-2 * t - x) *
      (Real.exp (2 * s) / (2 : ℝ) ^ (n + 1) +
        ∑ i ∈ Finset.range n, c i / ((i + 1 : ℕ) : ℝ) * s ^ (i + 1))
  set H : ℝ → ℝ := fun s ↦ Real.exp (-2 * (t - s)) * ramosGvimIter n x s - F s
  have hH_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt H (Real.exp (-2 * (t - s)) * ramosPDE (ramosGvimIter n) x s) s := by
    intro s _
    have hu_s : HasDerivAt (fun τ ↦ ramosGvimIter n x τ) (Real.exp (-x) * deriv g s) s := by
      rw [hu_eq]
      exact ((by fun_prop : DifferentiableAt ℝ g s).hasDerivAt).const_mul (Real.exp (-x))
    have hexp1 : HasDerivAt (fun τ ↦ Real.exp (-2 * (t - τ)))
        (Real.exp (-2 * (t - s)) * 2) s := by
      have hlin : HasDerivAt (fun τ ↦ -2 * (t - τ)) 2 s := by
        convert ((hasDerivAt_id s).const_sub t).const_mul (-2) using 1
        · ext τ; simp
        · ring
      exact (Real.hasDerivAt_exp _).comp s hlin
    have hsumF : HasDerivAt
        (fun τ ↦ ∑ i ∈ Finset.range n, c i / ((i + 1 : ℕ) : ℝ) * τ ^ (i + 1))
        (∑ i ∈ Finset.range n, c i * s ^ i) s := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      convert (hasDerivAt_pow (i + 1) s).const_mul (c i / ((i + 1 : ℕ) : ℝ)) using 1
      rw [Nat.add_sub_cancel]
      have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hF_deriv : HasDerivAt F
        (Real.exp (-2 * t - x) *
          (Real.exp (2 * s) / (2 : ℝ) ^ n + ∑ i ∈ Finset.range n, c i * s ^ i)) s := by
      have h0 := (((hasDerivAt_exp_mul 2 s).div_const ((2 : ℝ) ^ (n + 1))).add hsumF).const_mul
        (Real.exp (-2 * t - x))
      refine h0.congr_deriv ?_
      rw [pow_succ, ← div_div]; ring
    convert (hexp1.mul hu_s).sub hF_deriv using 1
    rw [hu_eq, ramosPDE_exp_neg_mul]
    have hcomb : Real.exp (-2 * (t - s)) * Real.exp (-x) =
        Real.exp (-2 * t - x) * Real.exp (2 * s) :=
      (exp_mul_exp_eq (by ring : -2 * (t - s) + -x = -2 * t - x + 2 * s)).trans
        (exp_mul_exp_eq (by ring : -2 * t - x + 2 * s = -2 * t - x + 2 * s)).symm
    have hcan : Real.exp (2 * s) * Real.exp (-2 * s) = 1 := by
      rw [exp_mul_exp_eq (by ring : 2 * s + -2 * s = 0), Real.exp_zero]
    have h_half : Real.exp (-2 * (t - s)) * (Real.exp (-x) * g s) =
        Real.exp (-2 * t - x) *
          (Real.exp (2 * s) / (2 : ℝ) ^ n + ∑ i ∈ Finset.range n, c i * s ^ i) := by
      calc
        Real.exp (-2 * (t - s)) * (Real.exp (-x) * g s)
          = (Real.exp (-2 * (t - s)) * Real.exp (-x)) *
              (1 / (2 : ℝ) ^ n + Real.exp (-2 * s) * ∑ i ∈ Finset.range n, c i * s ^ i) := by
            dsimp [g]; ring
        _ = (Real.exp (-2 * t - x) * Real.exp (2 * s)) *
              (1 / (2 : ℝ) ^ n + Real.exp (-2 * s) * ∑ i ∈ Finset.range n, c i * s ^ i) := by
            rw [hcomb]
        _ = Real.exp (-2 * t - x) * (Real.exp (2 * s) / (2 : ℝ) ^ n +
              (Real.exp (2 * s) * Real.exp (-2 * s)) * ∑ i ∈ Finset.range n, c i * s ^ i) := by
            ring
        _ = Real.exp (-2 * t - x) *
              (Real.exp (2 * s) / (2 : ℝ) ^ n + ∑ i ∈ Finset.range n, c i * s ^ i) := by
            rw [hcan, one_mul]
    linear_combination -h_half
  have hint_cont : IntervalIntegrable
      (fun s ↦ Real.exp (-2 * (t - s)) * ramosPDE (ramosGvimIter n) x s) volume 0 t := by
    have heq : (fun s ↦ Real.exp (-2 * (t - s)) * ramosPDE (ramosGvimIter n) x s) =
        fun s ↦ Real.exp (-2 * (t - s)) * (Real.exp (-x) * (deriv g s + g s)) := by
      ext s; rw [hu_eq, ramosPDE_exp_neg_mul]
    rw [heq]
    have hderiv_g : Continuous (deriv g) := by
      have hdg_eq : deriv g = fun s ↦
          (-2 * Real.exp (-2 * s)) * ∑ i ∈ Finset.range n, c i * s ^ i +
            Real.exp (-2 * s) * ∑ i ∈ Finset.range n, c i * ((i : ℝ) * s ^ (i - 1)) := by
        ext s
        have h1 : HasDerivAt (fun τ ↦ Real.exp (-2 * τ)) (-2 * Real.exp (-2 * s)) s := by
          convert hasDerivAt_exp_mul (-2) s using 1; ring
        have h2 : HasDerivAt (fun τ ↦ ∑ i ∈ Finset.range n, c i * τ ^ i)
            (∑ i ∈ Finset.range n, c i * ((i : ℝ) * s ^ (i - 1))) s :=
          HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pow i s).const_mul (c i)
        exact ((h1.mul h2).const_add (1 / (2 : ℝ) ^ n)).deriv
      rw [hdg_eq]; fun_prop
    exact (by fun_prop : Continuous fun s ↦
      Real.exp (-2 * (t - s)) * (Real.exp (-x) * (deriv g s + g s))).intervalIntegrable 0 t
  rw [integral_eq_sub_of_hasDerivAt hH_deriv hint_cont]
  have hH_t : H t = ramosGvimIter n x t - F t := by simp [H]
  have hH_0 : H 0 = Real.exp (-2 * t - x) - F 0 := by
    change Real.exp (-2 * (t - 0)) * ramosGvimIter n x 0 - F 0 = Real.exp (-2 * t - x) - F 0
    rw [ramosGvimIter_at_zero, exp_mul_exp_eq (by ring : -2 * (t - 0) + -x = -2 * t - x)]
  have hF0 : F 0 = Real.exp (-2 * t - x) * (1 / (2 : ℝ) ^ (n + 1)) := by simp [F]
  have hFt : F t = Real.exp (-x) / (2 : ℝ) ^ (n + 1) +
      Real.exp (-2 * t - x) * ∑ i ∈ Finset.range n, c i / ((i + 1 : ℕ) : ℝ) * t ^ (i + 1) := by
    dsimp [F]; rw [mul_add, ← mul_div_assoc, exp_mul_exp_eq (by ring : -2 * t - x + 2 * t = -x)]
  rw [hH_t, hH_0, hF0, hFt, ramosGvimIter_apply, Finset.sum_range_succ']
  have h0term : ((2 : ℝ) ^ (n + 1 - 0) - 1) /
      ((2 : ℝ) ^ (n + 1 - 0) * ((0 : ℕ).factorial : ℝ)) * t ^ 0 =
      1 - 1 / (2 : ℝ) ^ (n + 1) := by
    simp only [Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    have hpow : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp
  have hsum_shift :
      (∑ k ∈ Finset.range n,
        ((2 : ℝ) ^ (n + 1 - (k + 1)) - 1) /
          ((2 : ℝ) ^ (n + 1 - (k + 1)) * ((k + 1).factorial : ℝ)) * t ^ (k + 1)) =
      ∑ i ∈ Finset.range n, c i / ((i + 1 : ℕ) : ℝ) * t ^ (i + 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [c]; rw [Nat.add_sub_add_right, Nat.factorial_succ]; push_cast
    have h2 : (2 : ℝ) ^ (n - i) ≠ 0 := by positivity
    have hf : (i.factorial : ℝ) ≠ 0 := by positivity
    have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [h0term, hsum_shift]; ring

/-- Large-time asymptotic saturation
$\lim_{t\to\infty} E^{(n)}_{\mathrm{GVIM}}(x,t) = \mathrm{e}^{-x}/2^n$. -/
theorem tendsto_ramosGvimError_atTop (n : ℕ) (x : ℝ) :
    Tendsto (fun t ↦ |ramosExact x t - ramosGvimIter n x t|) atTop
      (𝓝 (Real.exp (-x) / (2 : ℝ) ^ n)) := by
  have hex : Tendsto (fun t ↦ ramosExact x t) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (Real.exp (-x))
    rw [mul_zero] at h1
    refine h1.congr fun t ↦ ?_
    rw [ramosExact_apply, pow_zero, one_mul, exp_mul_exp_eq (by ring : -x + -t = -(x + t))]
  have hsum : Tendsto
      (fun t ↦ Real.exp (-2 * t - x) *
        ∑ i ∈ Finset.range n,
          ((2 : ℝ) ^ (n - i) - 1) / ((2 : ℝ) ^ (n - i) * (i.factorial : ℝ)) * t ^ i)
      atTop (𝓝 0) := by
    refine (tendsto_sum_exp_neg_mul n fun i ↦
      Real.exp (-x) * (((2 : ℝ) ^ (n - i) - 1) / ((2 : ℝ) ^ (n - i) * (i.factorial : ℝ)))).congr
      fun t ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← exp_mul_exp_eq (by ring : -x + -2 * t = -2 * t - x)]; ring
  have hdiff : Tendsto (fun t ↦ ramosExact x t - ramosGvimIter n x t) atTop
      (𝓝 (-(Real.exp (-x) / (2 : ℝ) ^ n))) := by
    convert (hex.sub (tendsto_const_nhds (x := Real.exp (-x) / (2 : ℝ) ^ n))).sub hsum using 1
    · ext t; rw [ramosGvimIter_apply]; ring
    · congr 1; ring
  have habs := hdiff.abs
  have hpos : 0 < Real.exp (-x) / (2 : ℝ) ^ n := by positivity
  rwa [abs_neg, abs_of_pos hpos] at habs

/-- Convergence of the GVIM approximants to the exact solution as $n \to \infty$ (line `213`). -/
theorem tendsto_ramosGvimIter (x t : ℝ) :
    Tendsto (fun n ↦ ramosGvimIter n x t) atTop (𝓝 (ramosExact x t)) := by
  have hhalf : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hterm1 : Tendsto (fun n : ℕ ↦ Real.exp (-x) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_div, one_mul, inv_pow, mul_zero] using
      hhalf.const_mul (Real.exp (-x))
  have hexp_t : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, t ^ i / (i.factorial : ℝ))
      atTop (𝓝 (Real.exp t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp t).tendsto_sum_nat
  have hexp_2t : Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, (2 * t) ^ i / (i.factorial : ℝ))
      atTop (𝓝 (Real.exp (2 * t))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (2 * t)).tendsto_sum_nat
  have hsum_eq : ∀ n : ℕ,
      (∑ i ∈ Finset.range n,
        ((2 : ℝ) ^ (n - i) - 1) / ((2 : ℝ) ^ (n - i) * (i.factorial : ℝ)) * t ^ i) =
      (∑ i ∈ Finset.range n, t ^ i / (i.factorial : ℝ)) -
        (1 / 2 : ℝ) ^ n * ∑ i ∈ Finset.range n, (2 * t) ^ i / (i.factorial : ℝ) := by
    intro n
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_range.mp hi).le
    have hpow : (2 : ℝ) ^ (n - i) * (2 : ℝ) ^ i = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hin]
    have h2n : (2 : ℝ) ^ (n - i) ≠ 0 := by positivity
    have h2n' : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hfac : (i.factorial : ℝ) ≠ 0 := by positivity
    rw [mul_pow, one_div, inv_pow]
    field_simp
    rw [← hpow]
    ring
  have hlim : Tendsto (fun n : ℕ ↦ ramosGvimIter n x t) atTop
      (𝓝 (0 + Real.exp (-2 * t - x) * (Real.exp t - 0 * Real.exp (2 * t)))) := by
    have hrw : (fun n : ℕ ↦ ramosGvimIter n x t) = fun n : ℕ ↦
        Real.exp (-x) / (2 : ℝ) ^ n + Real.exp (-2 * t - x) *
          ((∑ i ∈ Finset.range n, t ^ i / (i.factorial : ℝ)) -
            (1 / 2 : ℝ) ^ n * ∑ i ∈ Finset.range n, (2 * t) ^ i / (i.factorial : ℝ)) := by
      ext n; rw [ramosGvimIter_apply, hsum_eq]
    rw [hrw]
    exact hterm1.add ((hexp_t.sub (hhalf.mul hexp_2t)).const_mul (Real.exp (-2 * t - x)))
  convert hlim using 2
  rw [zero_mul, sub_zero, zero_add, ramosExact_apply,
    exp_mul_exp_eq (by ring : -2 * t - x + t = -(x + t))]

/-- At $n = 4$ and $x = 1$, the GVIM error saturates at $(16\mathrm{e})^{-1}$ (line `299`). -/
theorem tendsto_ramosGvimError_four_one :
    Tendsto (fun t ↦ |ramosExact 1 t - ramosGvimIter 4 1 t|) atTop
      (𝓝 ((16 * Real.exp 1)⁻¹)) := by
  convert tendsto_ramosGvimError_atTop 4 1 using 2
  rw [Real.exp_neg]
  norm_num [div_eq_mul_inv, mul_comm]

/-- Residual operator $\mathcal{R}_x u = u_{xx} - u u_x - u^2$ for the BLUES split
$\mathcal{L}_t u = u_t + 2u$. -/
noncomputable def ramosResidual (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ deriv (fun z ↦ u z t) y) x - u x t * deriv (fun z ↦ u z t) x - u x t ^ 2

theorem ramosResidual_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    ramosResidual u x t =
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x - u x t * deriv (fun z ↦ u z t) x - u x t ^ 2 := rfl

@[simp] theorem ramosResidual_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    ramosResidual u x t =
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x - u x t * deriv (fun z ↦ u z t) x - u x t ^ 2 := rfl

private theorem ramosResidual_exp_neg_mul (g : ℝ → ℝ) (x t : ℝ) :
    ramosResidual (fun z s ↦ Real.exp (-z) * g s) x t = Real.exp (-x) * g t := by
  rw [ramosResidual_apply, deriv_exp_neg_mul_x, deriv2_exp_neg_mul_x]; ring

/-- Closed form $u^{(n)}(x,t) = \mathrm{e}^{-2t-x}\sum_{i=0}^n t^i / i!$ of the $n$-th BLUES
approximant for the reaction-diffusion-convection PDE. -/
noncomputable def ramosBluesClosedForm (n : ℕ) (x t : ℝ) : ℝ :=
  Real.exp (-2 * t - x) * ∑ i ∈ Finset.range (n + 1), t ^ i / (i.factorial : ℝ)

theorem ramosBluesClosedForm_def (n : ℕ) (x t : ℝ) :
    ramosBluesClosedForm n x t =
      Real.exp (-2 * t - x) * ∑ i ∈ Finset.range (n + 1), t ^ i / (i.factorial : ℝ) := rfl

@[simp] theorem ramosBluesClosedForm_apply (n : ℕ) (x t : ℝ) :
    ramosBluesClosedForm n x t =
      Real.exp (-2 * t - x) * ∑ i ∈ Finset.range (n + 1), t ^ i / (i.factorial : ℝ) := rfl

/-- By induction on $n$, the BLUES ODE iteration with $\lambda = 2$ yields the closed-form
approximants $u^{(n)}(x,t) = \mathrm{e}^{-2t-x}\sum_{i=0}^n t^i / i!$. -/
theorem bluesOdeIter_ramos (n : ℕ) :
    bluesOdeIter 2 ramosResidual (fun x ↦ Real.exp (-x)) n = ramosBluesClosedForm n := by
  induction n with
  | zero =>
      ext x t
      simp only [bluesOdeIter_zero, ramosBluesClosedForm_apply, zero_add, Finset.range_one,
        Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      exact exp_mul_exp_eq (by ring : -x + -2 * t = -2 * t - x)
  | succ n ih =>
      ext x t
      rw [bluesOdeIter_succ, ih, bluesOdeStep_apply]
      have hres : ∀ s : ℝ,
          Real.exp (-2 * (t - s)) * ramosResidual (ramosBluesClosedForm n) x s =
            Real.exp (-2 * t - x) * ∑ i ∈ Finset.range (n + 1), s ^ i / (i.factorial : ℝ) := by
        intro s
        have heq : ramosBluesClosedForm n = fun z τ ↦
            Real.exp (-z) * (Real.exp (-2 * τ) *
              ∑ i ∈ Finset.range (n + 1), τ ^ i / (i.factorial : ℝ)) := by
          ext z τ
          rw [ramosBluesClosedForm_apply, ← exp_mul_exp_eq (by ring : -z + -2 * τ = -2 * τ - z)]
          ring
        rw [heq, ramosResidual_exp_neg_mul]
        have hexp : Real.exp (-2 * (t - s)) * (Real.exp (-x) * Real.exp (-2 * s)) =
            Real.exp (-2 * t - x) := by
          rw [← mul_assoc, exp_mul_exp_eq (by ring : -2 * (t - s) + -x = -2 * t - x + 2 * s),
            exp_mul_exp_eq (by ring : -2 * t - x + 2 * s + -2 * s = -2 * t - x)]
        calc
          Real.exp (-2 * (t - s)) *
              (Real.exp (-x) * (Real.exp (-2 * s) *
                ∑ i ∈ Finset.range (n + 1), s ^ i / (i.factorial : ℝ)))
            = (Real.exp (-2 * (t - s)) * (Real.exp (-x) * Real.exp (-2 * s))) *
                ∑ i ∈ Finset.range (n + 1), s ^ i / (i.factorial : ℝ) := by ring
          _ = Real.exp (-2 * t - x) *
                ∑ i ∈ Finset.range (n + 1), s ^ i / (i.factorial : ℝ) := by rw [hexp]
      rw [intervalIntegral.integral_congr fun s _ ↦ hres s]
      set F : ℝ → ℝ := fun s ↦
        Real.exp (-2 * t - x) *
          ∑ i ∈ Finset.range (n + 1), s ^ (i + 1) / ((i + 1).factorial : ℝ)
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt F
            (Real.exp (-2 * t - x) * ∑ i ∈ Finset.range (n + 1), s ^ i / (i.factorial : ℝ)) s := by
        intro s _
        have hsum : HasDerivAt
            (fun τ ↦ ∑ i ∈ Finset.range (n + 1), τ ^ (i + 1) / ((i + 1).factorial : ℝ))
            (∑ i ∈ Finset.range (n + 1), s ^ i / (i.factorial : ℝ)) s := by
          refine HasDerivAt.fun_sum fun i _ ↦ ?_
          convert (hasDerivAt_pow (i + 1) s).div_const (((i + 1).factorial : ℝ)) using 1
          rw [Nat.factorial_succ]; push_cast
          have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        exact hsum.const_mul (Real.exp (-2 * t - x))
      rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) 0 t)]
      have hF0 : F 0 = 0 := by simp [F]
      rw [hF0, sub_zero, ramosBluesClosedForm_apply, Finset.sum_range_succ', mul_add,
        exp_mul_exp_eq (by ring : -x + -2 * t = -2 * t - x)]
      dsimp [F]; simp only [pow_zero, Nat.cast_one, div_one]; ring

/-- Convergence of the BLUES approximants to the exact solution as $n \to \infty$. -/
theorem tendsto_ramosBluesIter (x t : ℝ) :
    Tendsto (fun n ↦ ramosBluesClosedForm n x t) atTop (𝓝 (ramosExact x t)) := by
  have h : Tendsto
      (fun n : ℕ ↦ Real.exp (-2 * t - x) * ∑ i ∈ Finset.range (n + 1), t ^ i / (i.factorial : ℝ))
      atTop (𝓝 (Real.exp (-2 * t - x) * Real.exp t)) :=
    (tendsto_sum_range_exp t).const_mul (Real.exp (-2 * t - x))
  have heq : (fun n : ℕ ↦ ramosBluesClosedForm n x t) =
      fun n : ℕ ↦
        Real.exp (-2 * t - x) * ∑ i ∈ Finset.range (n + 1), t ^ i / (i.factorial : ℝ) := by
    ext n; rw [ramosBluesClosedForm_apply]
  rw [heq, ramosExact_apply, ← exp_mul_exp_eq (by ring : -2 * t - x + t = -(x + t))]
  exact h

/-- Large-time vanishing $\lim_{t\to\infty} E^{(n)}_{\mathrm{BLUES}}(x,t) = 0$ of the BLUES error
for every fixed order $n$. -/
theorem tendsto_ramosBluesError_atTop (n : ℕ) (x : ℝ) :
    Tendsto (fun t ↦ |ramosExact x t - ramosBluesClosedForm n x t|) atTop (𝓝 0) := by
  have hex : Tendsto (fun t ↦ ramosExact x t) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (Real.exp (-x))
    rw [mul_zero] at h1
    refine h1.congr fun t ↦ ?_
    rw [ramosExact_apply, pow_zero, one_mul, exp_mul_exp_eq (by ring : -x + -t = -(x + t))]
  have hblues : Tendsto (fun t ↦ ramosBluesClosedForm n x t) atTop (𝓝 0) := by
    refine (tendsto_sum_exp_neg_mul (n + 1) fun i ↦ Real.exp (-x) / (i.factorial : ℝ)).congr
      fun t ↦ ?_
    rw [ramosBluesClosedForm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← exp_mul_exp_eq (by ring : -x + -2 * t = -2 * t - x)]; ring
  have hdiff := hex.sub hblues
  rw [sub_zero] at hdiff
  simpa using hdiff.abs

/-! ### 3.2 Porous Medium Equation with Growth or Decay (`sec:porous_medium`) -/

/-- Quadratic porous medium PDE operator $w_t - 2 w w_{xx} - 2 w_x^2 - \beta w$. -/
noncomputable def porousPDE (β : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ w x s) t - 2 * w x t * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x -
    2 * (deriv (fun z ↦ w z t) x) ^ 2 - β * w x t

theorem porousPDE_def (β : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    porousPDE β w x t =
      deriv (fun s ↦ w x s) t - 2 * w x t * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x -
        2 * (deriv (fun z ↦ w z t) x) ^ 2 - β * w x t := rfl

@[simp] theorem porousPDE_apply (β : ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    porousPDE β w x t =
      deriv (fun s ↦ w x s) t - 2 * w x t * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x -
        2 * (deriv (fun z ↦ w z t) x) ^ 2 - β * w x t := rfl

/-- Exact solution $w(x,t) = (x - 2/\beta)\mathrm{e}^{\beta t} + (2/\beta)\mathrm{e}^{2\beta t}$
of the quadratic porous medium equation with initial condition $w(x,0) = x$. -/
noncomputable def porousExact (β x t : ℝ) : ℝ :=
  (x - 2 / β) * Real.exp (β * t) + (2 / β) * Real.exp (2 * β * t)

theorem porousExact_def (β x t : ℝ) :
    porousExact β x t = (x - 2 / β) * Real.exp (β * t) + (2 / β) * Real.exp (2 * β * t) := rfl

@[simp] theorem porousExact_apply (β x t : ℝ) :
    porousExact β x t = (x - 2 / β) * Real.exp (β * t) + (2 / β) * Real.exp (2 * β * t) := rfl

/-- Initial condition $w(x,0) = x$ for the porous medium exact solution. -/
theorem porousExact_at_zero (β x : ℝ) : porousExact β x 0 = x := by simp

private theorem porousPDE_affine (β : ℝ) (a b : ℝ → ℝ) (x t : ℝ) :
    porousPDE β (fun z s ↦ a s * z + b s) x t =
      deriv (fun s ↦ a s * x + b s) t - 2 * (a t) ^ 2 - β * (a t * x + b t) := by
  rw [porousPDE_apply, deriv_affine_x, deriv2_affine_x]; ring

/-- The exact solution satisfies $w_t - 2 w w_{xx} - 2 w_x^2 - \beta w = 0$ for $\beta \neq 0$. -/
theorem porousExact_solves_pde {β : ℝ} (hβ : β ≠ 0) (x t : ℝ) :
    porousPDE β (porousExact β) x t = 0 := by
  have heq : porousExact β = fun z s ↦
      Real.exp (β * s) * z + (2 / β * Real.exp (2 * β * s) - 2 / β * Real.exp (β * s)) := by
    ext z s; rw [porousExact_apply]; ring
  rw [heq, porousPDE_affine]
  have hdt : HasDerivAt
      (fun s ↦ Real.exp (β * s) * x + (2 / β * Real.exp (2 * β * s) - 2 / β * Real.exp (β * s)))
      (Real.exp (β * t) * β * x +
        (2 / β * (Real.exp (2 * β * t) * (2 * β)) - 2 / β * (Real.exp (β * t) * β))) t :=
    ((hasDerivAt_exp_mul β t).mul_const x).add
      (((hasDerivAt_exp_mul (2 * β) t).const_mul (2 / β)).sub
        ((hasDerivAt_exp_mul β t).const_mul (2 / β)))
  have hexp_dbl : Real.exp (β * t) ^ 2 = Real.exp (2 * β * t) := by
    rw [sq, exp_mul_exp_eq (by ring : β * t + β * t = 2 * β * t)]
  rw [hdt.deriv]; field_simp
  ring_nf at hexp_dbl ⊢; rw [hexp_dbl]; ring

/-- $i$-th ADM component $w_i(x,t)$ for the quadratic porous medium equation. -/
noncomputable def porousAdmTerm (β : ℝ) (i : ℕ) (x t : ℝ) : ℝ :=
  if i = 0 then x
  else 2 * ((2 : ℝ) ^ i - 1) * β ^ (i - 1) * t ^ i / (i.factorial : ℝ) +
    x * β ^ i * t ^ i / (i.factorial : ℝ)

theorem porousAdmTerm_def (β : ℝ) (i : ℕ) (x t : ℝ) :
    porousAdmTerm β i x t =
      if i = 0 then x
      else 2 * ((2 : ℝ) ^ i - 1) * β ^ (i - 1) * t ^ i / (i.factorial : ℝ) +
        x * β ^ i * t ^ i / (i.factorial : ℝ) := rfl

@[simp] theorem porousAdmTerm_zero (β x t : ℝ) : porousAdmTerm β 0 x t = x := rfl

/-- First ADM component $w_1(x,t) = 2t + \beta x t$ (eq. 319). -/
theorem porousAdmTerm_one (β x t : ℝ) :
    porousAdmTerm β 1 x t = 2 * t + β * x * t := by
  simp only [porousAdmTerm_def, one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one]; ring

/-- Second ADM component $w_2(x,t) = 3\beta t^2 + \beta^2 x t^2 / 2$ (eq. 320). -/
theorem porousAdmTerm_two (β x t : ℝ) :
    porousAdmTerm β 2 x t = 3 * β * t ^ 2 + β ^ 2 * x * (t ^ 2 / 2) := by
  simp only [porousAdmTerm_def, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, pow_one]
  norm_num [Nat.factorial]; ring

/-- Third ADM component $w_3(x,t) = \frac{7}{3}\beta^2 t^3 + \beta^3 x \frac{t^3}{6}$
(eq. 321). -/
theorem porousAdmTerm_three (β x t : ℝ) :
    porousAdmTerm β 3 x t = 7 * β ^ 2 * t ^ 3 / 3 + β ^ 3 * x * (t ^ 3 / 6) := by
  simp only [porousAdmTerm_def, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub]
  norm_num [Nat.factorial]; ring

/-- The ADM series $\sum_{i=0}^\infty w_i(x,t)$ sums to the exact solution $w(x,t)$. -/
theorem hasSum_porousAdmTerm {β : ℝ} (hβ : β ≠ 0) (x t : ℝ) :
    HasSum (fun i ↦ porousAdmTerm β i x t) (porousExact β x t) := by
  have h1 : HasSum (fun i : ℕ ↦ (x - 2 / β) * ((β * t) ^ i / (i.factorial : ℝ)))
      ((x - 2 / β) * Real.exp (β * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (β * t)).mul_left (x - 2 / β)
  have h2 : HasSum (fun i : ℕ ↦ (2 / β) * ((2 * β * t) ^ i / (i.factorial : ℝ)))
      ((2 / β) * Real.exp (2 * β * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (2 * β * t)).mul_left (2 / β)
  convert h1.add h2 using 1
  · ext i
    cases i with
    | zero =>
        simp only [porousAdmTerm_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        ring
    | succ k =>
        simp only [porousAdmTerm, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [mul_pow, mul_pow, pow_succ β k]; field_simp; ring
  · rw [porousExact_apply]

/-- Sequence of VIM approximants for the quadratic porous medium equation. -/
noncomputable def porousVimIter (β : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun x _ ↦ x
  | n + 1 => fun x t ↦
      porousVimIter β n x t - ∫ s in (0 : ℝ)..t, porousPDE β (porousVimIter β n) x s

@[simp] theorem porousVimIter_zero (β x t : ℝ) : porousVimIter β 0 x t = x := rfl

@[simp] theorem porousVimIter_succ (β : ℝ) (n : ℕ) (x t : ℝ) :
    porousVimIter β (n + 1) x t =
      porousVimIter β n x t - ∫ s in (0 : ℝ)..t, porousPDE β (porousVimIter β n) x s := rfl

private theorem porousPDE_id (β x s : ℝ) :
    porousPDE β (fun z _ ↦ z) x s = -(2 + β * x) := by
  have heq : (fun z (_ : ℝ) ↦ z) = fun z (_ : ℝ) ↦ (1 : ℝ) * z + 0 := by ext z _; ring
  rw [heq, porousPDE_affine]
  simp only [deriv_const, one_mul, add_zero, one_pow]; ring

/-- First VIM approximant $w^{(1)}(x,t) = 2t + x + \beta x t$. -/
theorem porousVimIter_one (β x t : ℝ) :
    porousVimIter β 1 x t = 2 * t + x + β * x * t := by
  have hpde : ∀ s : ℝ, porousPDE β (porousVimIter β 0) x s = -(2 + β * x) :=
    fun s ↦ porousPDE_id β x s
  rw [porousVimIter_succ, porousVimIter_zero, intervalIntegral.integral_congr fun s _ ↦ hpde s]
  simp; ring

/-- Second VIM approximant $w^{(2)}(x,t)$ in closed polynomial form. -/
theorem porousVimIter_two (β x t : ℝ) :
    porousVimIter β 2 x t =
      2 * t + 3 * β * t ^ 2 + 2 * β ^ 2 * t ^ 3 / 3 +
        x * (1 + β * t + β ^ 2 * t ^ 2 / 2) := by
  rw [porousVimIter_succ]
  have hpde : ∀ s : ℝ,
      porousPDE β (porousVimIter β 1) x s =
        -6 * β * s - 2 * β ^ 2 * s ^ 2 - β ^ 2 * x * s := by
    intro s
    have heq : porousVimIter β 1 = fun z τ ↦ (1 + β * τ) * z + 2 * τ := by
      ext z τ; rw [porousVimIter_one]; ring
    rw [heq, porousPDE_affine]
    have hdt : HasDerivAt (fun τ ↦ (1 + β * τ) * x + 2 * τ) (β * x + 2) s := by
      have h1 : HasDerivAt (fun τ ↦ 1 + β * τ) β s :=
        (((hasDerivAt_id s).const_mul β).const_add 1).congr_deriv (by ring)
      have h2 : HasDerivAt (fun τ ↦ 2 * τ) 2 s :=
        ((hasDerivAt_id s).const_mul 2).congr_deriv (by ring)
      exact (h1.mul_const x).add h2
    rw [hdt.deriv]; ring
  rw [intervalIntegral.integral_congr fun s _ ↦ hpde s]
  set F : ℝ → ℝ := fun s ↦ -3 * β * s ^ 2 - 2 * β ^ 2 * s ^ 3 / 3 - β ^ 2 * x * s ^ 2 / 2
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (-6 * β * s - 2 * β ^ 2 * s ^ 2 - β ^ 2 * x * s) s := by
    intro s _
    have hp2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hp3 : HasDerivAt (fun τ : ℝ ↦ τ ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    convert ((hp2.const_mul (-3 * β)).sub ((hp3.const_mul (2 * β ^ 2)).div_const 3)).sub
      ((hp2.const_mul (β ^ 2 * x)).div_const 2) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) 0 t),
    porousVimIter_one]
  dsimp [F]; ring

/-- Third VIM approximant $w^{(3)}(x,t)$ in closed polynomial form (eq. 345). -/
theorem porousVimIter_three (β x t : ℝ) :
    porousVimIter β 3 x t =
      2 * t + 3 * β * t ^ 2 + 7 * β ^ 2 * t ^ 3 / 3 + 2 * β ^ 3 * t ^ 4 / 3 +
        β ^ 4 * t ^ 5 / 10 +
        x * (1 + β * t + β ^ 2 * t ^ 2 / 2 + β ^ 3 * t ^ 3 / 6) := by
  rw [porousVimIter_succ]
  have hpde : ∀ s : ℝ,
      porousPDE β (porousVimIter β 2) x s =
        -5 * β ^ 2 * s ^ 2 - 8 * β ^ 3 * s ^ 3 / 3 - β ^ 4 * s ^ 4 / 2 -
          β ^ 3 * x * s ^ 2 / 2 := by
    intro s
    have heq : porousVimIter β 2 = fun z τ ↦
        (1 + β * τ + β ^ 2 * τ ^ 2 / 2) * z +
          (2 * τ + 3 * β * τ ^ 2 + 2 * β ^ 2 * τ ^ 3 / 3) := by
      ext z τ; rw [porousVimIter_two]; ring
    rw [heq, porousPDE_affine]
    have hp2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hp3 : HasDerivAt (fun τ : ℝ ↦ τ ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    have h1 : HasDerivAt (fun τ ↦ 1 + β * τ + β ^ 2 * τ ^ 2 / 2)
        (β + β ^ 2 * s) s := by
      have ha : HasDerivAt (fun τ ↦ 1 + β * τ) β s :=
        (((hasDerivAt_id s).const_mul β).const_add 1).congr_deriv (by ring)
      have hb : HasDerivAt (fun τ ↦ β ^ 2 * τ ^ 2 / 2) (β ^ 2 * s) s :=
        ((hp2.const_mul (β ^ 2)).div_const 2).congr_deriv (by ring)
      exact ha.add hb
    have h2 : HasDerivAt (fun τ ↦ 2 * τ + 3 * β * τ ^ 2 + 2 * β ^ 2 * τ ^ 3 / 3)
        (2 + 6 * β * s + 2 * β ^ 2 * s ^ 2) s := by
      have h2a : HasDerivAt (fun τ ↦ 2 * τ) 2 s :=
        ((hasDerivAt_id s).const_mul 2).congr_deriv (by ring)
      have h2b : HasDerivAt (fun τ ↦ 3 * β * τ ^ 2) (6 * β * s) s :=
        (hp2.const_mul (3 * β)).congr_deriv (by ring)
      have h2c : HasDerivAt (fun τ ↦ 2 * β ^ 2 * τ ^ 3 / 3) (2 * β ^ 2 * s ^ 2) s :=
        ((hp3.const_mul (2 * β ^ 2)).div_const 3).congr_deriv (by ring)
      exact (h2a.add h2b).add h2c
    have hdt : HasDerivAt
        (fun τ ↦ (1 + β * τ + β ^ 2 * τ ^ 2 / 2) * x +
          (2 * τ + 3 * β * τ ^ 2 + 2 * β ^ 2 * τ ^ 3 / 3))
        ((β + β ^ 2 * s) * x + (2 + 6 * β * s + 2 * β ^ 2 * s ^ 2)) s :=
      (h1.mul_const x).add h2
    rw [hdt.deriv]; ring
  rw [intervalIntegral.integral_congr fun s _ ↦ hpde s]
  set F : ℝ → ℝ := fun s ↦
    -5 * β ^ 2 * s ^ 3 / 3 - 2 * β ^ 3 * s ^ 4 / 3 - β ^ 4 * s ^ 5 / 10 -
      β ^ 3 * x * s ^ 3 / 6
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F
        (-5 * β ^ 2 * s ^ 2 - 8 * β ^ 3 * s ^ 3 / 3 - β ^ 4 * s ^ 4 / 2 -
          β ^ 3 * x * s ^ 2 / 2) s := by
    intro s _
    have hp3 : HasDerivAt (fun τ : ℝ ↦ τ ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    have hp4 : HasDerivAt (fun τ : ℝ ↦ τ ^ 4) (4 * s ^ 3) s := by simpa using hasDerivAt_pow 4 s
    have hp5 : HasDerivAt (fun τ : ℝ ↦ τ ^ 5) (5 * s ^ 4) s := by simpa using hasDerivAt_pow 5 s
    convert ((((hp3.const_mul (-5 * β ^ 2)).div_const 3).sub
        ((hp4.const_mul (2 * β ^ 3)).div_const 3)).sub
      ((hp5.const_mul (β ^ 4)).div_const 10)).sub
      ((hp3.const_mul (β ^ 3 * x)).div_const 6) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) 0 t),
    porousVimIter_two]
  dsimp [F]; ring

private theorem abs_integral_le_mul_pow_div {f : ℝ → ℝ} {C t : ℝ} {n : ℕ}
    (hf : Continuous f) (hbound : ∀ s ∈ Set.uIcc (0 : ℝ) t, |f s| ≤ C * |s| ^ n) :
    |∫ s in (0 : ℝ)..t, f s| ≤ C * |t| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hpos {g : ℝ → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) (hg : Continuous g)
      (hb : ∀ s ∈ Set.uIcc (0 : ℝ) τ, |g s| ≤ C * |s| ^ n) :
      |∫ s in (0 : ℝ)..τ, g s| ≤ C * |τ| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) τ,
        HasDerivAt (fun x ↦ C * x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (C * s ^ n) s := fun s _ ↦ by
      convert ((hasDerivAt_pow (n + 1) s).const_mul C).div_const ((n + 1 : ℕ) : ℝ) using 1
      rw [Nat.add_sub_cancel]; field_simp
    have hci : Continuous fun s : ℝ ↦ C * s ^ n := by fun_prop
    have hint := integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable 0 τ)
    simp only [zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, sub_zero] at hint
    refine (intervalIntegral.abs_integral_le_integral_abs hτ).trans
      ((intervalIntegral.integral_mono_on hτ (hg.abs.intervalIntegrable 0 τ)
        (hci.intervalIntegrable 0 τ) fun s hs ↦ by
          simpa only [abs_of_nonneg hs.1] using hb s (Set.uIcc_of_le hτ ▸ hs)).trans_eq
        (by rw [hint, abs_of_nonneg hτ]))
  rcases le_total 0 t with ht | ht
  · exact hpos ht hf hbound
  · have hcomp : (∫ s in (0 : ℝ)..-t, f (-s)) = -∫ s in (0 : ℝ)..t, f s := by
      have h := intervalIntegral.integral_comp_neg f (a := 0) (b := -t)
      rwa [neg_neg, neg_zero, intervalIntegral.integral_symm 0 t] at h
    simpa only [hcomp, abs_neg] using hpos (neg_nonneg.mpr ht)
      (by fun_prop : Continuous fun s ↦ f (-s)) fun s hs ↦ by
        rw [Set.uIcc_of_le (neg_nonneg.mpr ht)] at hs
        simpa only [abs_neg] using
          hbound (-s) (Set.uIcc_of_ge ht ▸ ⟨by linarith [hs.2], by linarith [hs.1]⟩)

private theorem continuous_integral_hasDerivAt {f : ℝ → ℝ} (hc : Continuous f) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

private noncomputable def porousVimA (β : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun t ↦ 1 + β * ∫ s in (0 : ℝ)..t, porousVimA β n s

private noncomputable def porousVimB (β : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun t ↦ ∫ s in (0 : ℝ)..t, (β * porousVimB β n s + 2 * (porousVimA β n s) ^ 2)

private theorem porousVimA_hasDerivAt (β : ℝ) : ∀ (n : ℕ) (t : ℝ),
    HasDerivAt (porousVimA β n) (Nat.casesOn n 0 fun m ↦ β * porousVimA β m t) t
  | 0, t => hasDerivAt_const t 1
  | m + 1, t =>
      have hc : Continuous (porousVimA β m) :=
        continuous_iff_continuousAt.mpr fun s ↦ (porousVimA_hasDerivAt β m s).continuousAt
      ((continuous_integral_hasDerivAt hc t).const_mul β).const_add 1

private theorem porousVimA_differentiable (β : ℝ) (n : ℕ) : Differentiable ℝ (porousVimA β n) :=
  fun t ↦ (porousVimA_hasDerivAt β n t).differentiableAt
private theorem porousVimA_continuous (β : ℝ) (n : ℕ) : Continuous (porousVimA β n) :=
  (porousVimA_differentiable β n).continuous
private theorem porousVimA_at_zero (β : ℝ) (n : ℕ) : porousVimA β n 0 = 1 := by
  cases n <;> simp [porousVimA]

private theorem porousVimB_hasDerivAt (β : ℝ) : ∀ (n : ℕ) (t : ℝ),
    HasDerivAt (porousVimB β n)
      (Nat.casesOn n 0 fun m ↦ β * porousVimB β m t + 2 * (porousVimA β m t) ^ 2) t
  | 0, t => hasDerivAt_const t 0
  | m + 1, t =>
      have := continuous_iff_continuousAt.mpr fun s ↦ (porousVimB_hasDerivAt β m s).continuousAt
      have := porousVimA_continuous β m
      continuous_integral_hasDerivAt (by fun_prop) t

private theorem porousVimB_differentiable (β : ℝ) (n : ℕ) : Differentiable ℝ (porousVimB β n) :=
  fun t ↦ (porousVimB_hasDerivAt β n t).differentiableAt
private theorem porousVimB_continuous (β : ℝ) (n : ℕ) : Continuous (porousVimB β n) :=
  (porousVimB_differentiable β n).continuous
private theorem porousVimB_at_zero (β : ℝ) (n : ℕ) : porousVimB β n 0 = 0 := by
  cases n <;> simp [porousVimB]

private theorem porousVimA_eq_sum (β : ℝ) (n : ℕ) (t : ℝ) :
    porousVimA β n t = ∑ k ∈ Finset.range (n + 1), (β * t) ^ k / (k.factorial : ℝ) := by
  induction n generalizing t with
  | zero => simp [porousVimA]
  | succ n ih =>
      rw [porousVimA.eq_2]; dsimp only
      rw [intervalIntegral.integral_congr fun s _ ↦ ih s, ← intervalIntegral.integral_const_mul]
      set F : ℝ → ℝ := fun τ ↦
        ∑ k ∈ Finset.range (n + 1), (β * τ) ^ (k + 1) / ((k + 1).factorial : ℝ)
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F
          (β * ∑ k ∈ Finset.range (n + 1), (β * s) ^ k / (k.factorial : ℝ)) s := fun s _ ↦ by
        simpa only [Finset.mul_sum] using HasDerivAt.fun_sum fun k _ ↦ by
          have hp : HasDerivAt (fun τ ↦ (β * τ) ^ (k + 1))
              (((k + 1 : ℕ) : ℝ) * (β * s) ^ k * (β * 1)) s :=
            (hasDerivAt_pow (k + 1) (β * s)).comp s ((hasDerivAt_id s).const_mul β)
          convert hp.div_const ((k + 1).factorial : ℝ) using 1
          rw [Nat.factorial_succ]; push_cast; field_simp
      rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) 0 t),
        show F 0 = 0 by simp [F], sub_zero, Finset.sum_range_succ']
      simp [F, add_comm]

private theorem porousVimIter_eq_affine (β : ℝ) (n : ℕ) (x t : ℝ) :
    porousVimIter β n x t = porousVimA β n t * x + porousVimB β n t := by
  induction n generalizing x t with
  | zero => simp [porousVimA, porousVimB]
  | succ n ih =>
      rw [porousVimIter_succ, ih x t, porousVimA.eq_2, porousVimB.eq_2]; dsimp only
      have heq : porousVimIter β n = fun z τ ↦ porousVimA β n τ * z + porousVimB β n τ := by
        ext z τ; exact ih z τ
      have := porousVimA_continuous β n; have := porousVimB_continuous β n
      have hdF : ∀ s : ℝ, HasDerivAt (fun τ ↦ porousVimA β n τ * x + porousVimB β n τ)
          ((Nat.casesOn n (0 : ℝ) fun m ↦ β * porousVimA β m s) * x +
            (Nat.casesOn n (0 : ℝ) fun m ↦ β * porousVimB β m s + 2 * porousVimA β m s ^ 2)) s :=
        fun s ↦ ((porousVimA_hasDerivAt β n s).mul_const x).add (porousVimB_hasDerivAt β n s)
      have hpde_eq : ∀ s : ℝ, porousPDE β (porousVimIter β n) x s =
          ((Nat.casesOn n (0 : ℝ) fun m ↦ β * porousVimA β m s) * x +
            (Nat.casesOn n (0 : ℝ) fun m ↦ β * porousVimB β m s + 2 * porousVimA β m s ^ 2)) -
          2 * porousVimA β n s ^ 2 - β * (porousVimA β n s * x + porousVimB β n s) := fun s ↦ by
        rw [heq, porousPDE_affine, (hdF s).deriv]
      set G : ℝ → ℝ := fun τ ↦ (porousVimA β n τ * x + porousVimB β n τ) -
        ((β * x) * (∫ s in (0 : ℝ)..τ, porousVimA β n s) +
          ∫ s in (0 : ℝ)..τ, (β * porousVimB β n s + 2 * (porousVimA β n s) ^ 2))
      have hdG : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt G (porousPDE β (porousVimIter β n) x s) s := fun s _ ↦ by
        refine ((hdF s).sub (((continuous_integral_hasDerivAt (by fun_prop) s).const_mul
          (β * x)).add (continuous_integral_hasDerivAt (by fun_prop) s))).congr_deriv ?_
        rw [hpde_eq]; ring
      have hc_pde : Continuous fun s ↦ porousPDE β (porousVimIter β n) x s := by
        simp_rw [hpde_eq]
        cases n with
        | zero => dsimp [Nat.casesOn]; fun_prop
        | succ m =>
            have := porousVimA_continuous β m; have := porousVimB_continuous β m
            dsimp [Nat.casesOn]; fun_prop
      rw [integral_eq_sub_of_hasDerivAt hdG (hc_pde.intervalIntegrable 0 t),
        show G 0 = x by simp [G, porousVimA_at_zero, porousVimB_at_zero]]
      dsimp [G]; ring

private noncomputable def porousAEx (β t : ℝ) : ℝ := Real.exp (β * t)
private noncomputable def porousBEx (β t : ℝ) : ℝ :=
  2 / β * Real.exp (2 * β * t) - 2 / β * Real.exp (β * t)

private theorem porousAEx_integral {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    porousAEx β t = 1 + β * ∫ s in (0 : ℝ)..t, porousAEx β s := by
  simp only [porousAEx, integral_exp_linear β t hβ]; field_simp; ring

private theorem porousBEx_integral {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    porousBEx β t = ∫ s in (0 : ℝ)..t, (β * porousBEx β s + 2 * (porousAEx β s) ^ 2) := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (porousBEx β) (β * porousBEx β s + 2 * (porousAEx β s) ^ 2) s := fun s _ ↦ by
    refine (((hasDerivAt_exp_mul (2 * β) s).const_mul (2 / β)).sub
      ((hasDerivAt_exp_mul β s).const_mul (2 / β))).congr_deriv ?_
    simp only [porousBEx, porousAEx, sq, exp_mul_exp_eq (by ring : β * s + β * s = 2 * β * s)]
    field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt hd ((by unfold porousBEx porousAEx; fun_prop :
    Continuous fun s ↦ β * porousBEx β s + 2 * (porousAEx β s) ^ 2).intervalIntegrable 0 t),
    show porousBEx β 0 = 0 by simp [porousBEx], sub_zero]

private theorem porousVimA_abs_le (β T : ℝ) (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (-T) T) :
    |porousVimA β n s| ≤ Real.exp (|β| * T) := by
  have hT : 0 ≤ T := (abs_nonneg s).trans (abs_le.mpr hs)
  rw [porousVimA_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ ?_).trans (Real.sum_le_exp_of_nonneg (by positivity) (n + 1)))
  simp only [abs_div, abs_pow, abs_mul, Nat.abs_cast]; gcongr; exact abs_le.mpr hs

private theorem porousVimA_sub_aEx_le {β : ℝ} (hβ : β ≠ 0) (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    ∀ s ∈ Set.Icc (-T) T,
      |porousVimA β n s - porousAEx β s| ≤
        (1 + Real.exp (|β| * T)) * (|β| * |s|) ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero =>
      intro s hs
      simp only [porousVimA, porousAEx, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
        div_one]
      refine (abs_sub 1 _).trans ?_
      rw [abs_one, abs_of_pos (Real.exp_pos _)]
      refine add_le_add_right (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)) 1
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hs) (abs_nonneg β)
  | succ n ih =>
      intro s hs
      have h0 : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
      have hce : Continuous fun u ↦ porousAEx β u := by unfold porousAEx; fun_prop
      rw [porousVimA.eq_2, porousAEx_integral hβ s]; dsimp only
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← intervalIntegral.integral_sub
        ((porousVimA_continuous β n).intervalIntegrable 0 s) (hce.intervalIntegrable 0 s), abs_mul]
      refine (mul_le_mul_of_nonneg_left (abs_integral_le_mul_pow_div
        (C := (1 + Real.exp (|β| * T)) * |β| ^ n / (n.factorial : ℝ))
        ((porousVimA_continuous β n).sub hce) fun u hu ↦ by
          have huI := ih u (Set.uIcc_subset_Icc h0 hs hu)
          rw [mul_pow] at huI; exact huI.trans_eq (by ring)) (abs_nonneg β)).trans_eq ?_
      rw [Nat.factorial_succ, mul_pow, pow_succ |β| n]; push_cast; field_simp

private theorem porousVimB_sub_bEx_le {β : ℝ} (hβ : β ≠ 0) (T : ℝ) (hT : 0 ≤ T) (n : ℕ) :
    ∀ s ∈ Set.Icc (-T) T,
      |porousVimB β n s - porousBEx β s| ≤
        (2 / |β| * (Real.exp (2 * |β| * T) + Real.exp (|β| * T)) +
          (n : ℝ) * (4 * Real.exp (|β| * T) * (1 + Real.exp (|β| * T))) / |β|) *
          (|β| * |s|) ^ n / (n.factorial : ℝ) := by
  set M := 1 + Real.exp (|β| * T); set D := 4 * Real.exp (|β| * T) * M
  set K0 := 2 / |β| * (Real.exp (2 * |β| * T) + Real.exp (|β| * T))
  have hbne : |β| ≠ 0 := abs_ne_zero.mpr hβ
  induction n with
  | zero =>
      intro s hs
      have hsT : |s| ≤ T := abs_le.mpr hs
      have h1 : β * s ≤ |β| * T := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      have h2 : 2 * β * s ≤ 2 * |β| * T :=
        (le_abs_self _).trans (by rw [abs_mul, abs_mul, abs_two]; gcongr)
      simp only [porousVimB, porousBEx, zero_sub, abs_neg, Nat.cast_zero, zero_mul, zero_div,
        add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _)]
      refine (add_le_add
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (by positivity))).trans_eq
        (by dsimp [K0]; ring)
  | succ n ih =>
      intro s hs
      have h0 : (0 : ℝ) ∈ Set.Icc (-T) T := ⟨neg_nonpos.mpr hT, hT⟩
      have := porousVimA_continuous β n; have := porousVimB_continuous β n
      have hc1 : Continuous fun u ↦ β * porousVimB β n u + 2 * porousVimA β n u ^ 2 := by fun_prop
      have hc2 : Continuous fun u ↦ β * porousBEx β u + 2 * (porousAEx β u) ^ 2 := by
        unfold porousBEx porousAEx; fun_prop
      rw [porousVimB.eq_2]; dsimp only
      rw [porousBEx_integral hβ s,
        ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 s) (hc2.intervalIntegrable 0 s)]
      refine (abs_integral_le_mul_pow_div (n := n)
        (C := (|β| * K0 + ((n + 1 : ℕ) : ℝ) * D) * |β| ^ n / (n.factorial : ℝ))
        (hc1.sub hc2) fun u hu ↦ ?_).trans_eq ?_
      · have huI := Set.uIcc_subset_Icc h0 hs hu
        have hsumA : |porousVimA β n u + porousAEx β u| ≤ 2 * Real.exp (|β| * T) := by
          have hex : Real.exp (β * u) ≤ Real.exp (|β| * T) :=
            Real.exp_le_exp.mpr
              ((le_abs_self _).trans (by rw [abs_mul]; gcongr; exact abs_le.mpr huI))
          linarith [abs_add_le (porousVimA β n u) (porousAEx β u), porousVimA_abs_le β T n huI,
            show |porousAEx β u| = Real.exp (β * u) by rw [porousAEx, abs_of_pos (Real.exp_pos _)]]
        have hB : |β * (porousVimB β n u - porousBEx β u)| ≤
            (|β| * K0 + (n : ℝ) * D) * |β| ^ n / (n.factorial : ℝ) * |u| ^ n := by
          rw [abs_mul]; refine (mul_le_mul_of_nonneg_left (ih u huI) (abs_nonneg β)).trans_eq ?_
          rw [mul_pow]; field_simp
        have hA : |2 * ((porousVimA β n u) ^ 2 - (porousAEx β u) ^ 2)| ≤
            D * |β| ^ n / (n.factorial : ℝ) * |u| ^ n := by
          rw [show (porousVimA β n u) ^ 2 - (porousAEx β u) ^ 2 =
            (porousVimA β n u - porousAEx β u) * (porousVimA β n u + porousAEx β u) by ring,
            abs_mul, abs_mul, abs_two]
          refine (mul_le_mul_of_nonneg_left (mul_le_mul (porousVimA_sub_aEx_le hβ T hT n u huI)
            hsumA (abs_nonneg _) (by positivity)) (by norm_num)).trans_eq ?_
          rw [mul_pow]; ring
        rw [Pi.sub_apply, show (β * porousVimB β n u + 2 * (porousVimA β n u) ^ 2) -
            (β * porousBEx β u + 2 * (porousAEx β u) ^ 2) =
            β * (porousVimB β n u - porousBEx β u) +
            2 * ((porousVimA β n u) ^ 2 - (porousAEx β u) ^ 2) by ring]
        exact (abs_add_le _ _).trans ((add_le_add hB hA).trans_eq (by push_cast; ring))
      · rw [Nat.factorial_succ, mul_pow, pow_succ |β| n]; push_cast; field_simp

/-- Convergence of the VIM approximants to the exact porous medium solution (line `349`). -/
theorem tendsto_porousVimIter {β : ℝ} (hβ : β ≠ 0) (x t : ℝ) :
    Tendsto (fun n ↦ porousVimIter β n x t) atTop (𝓝 (porousExact β x t)) := by
  set T := |t|; set r := |β| * |t|; set M := 1 + Real.exp (|β| * T)
  set D := 4 * Real.exp (|β| * T) * M
  set K0 := 2 / |β| * (Real.exp (2 * |β| * T) + Real.exp (|β| * T))
  have hr : Tendsto (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (NormedSpace.expSeries_div_hasSum_exp r).summable.tendsto_atTop_zero
  have hnr : Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    refine (by simpa only [mul_zero] using hr.const_mul r :
      Tendsto (fun n : ℕ ↦ r * (r ^ n / (n.factorial : ℝ))) atTop (𝓝 0)).congr fun n ↦ ?_
    rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
  have hB_top : Tendsto (fun n : ℕ ↦ (K0 + (n : ℝ) * D / |β|) * r ^ n / (n.factorial : ℝ))
      atTop (𝓝 0) :=
    (by simpa only [mul_zero, add_zero] using (hr.const_mul K0).add (hnr.const_mul (D / |β|)) :
      Tendsto (fun n : ℕ ↦ K0 * (r ^ n / (n.factorial : ℝ)) +
        (D / |β|) * ((n : ℝ) * r ^ n / (n.factorial : ℝ))) atTop (𝓝 0)).congr fun n ↦ by ring
  have sqz {f g : ℕ → ℝ} {L : ℝ} (hg : Tendsto g atTop (𝓝 0))
      (h : ∀ n, |f n - L| ≤ g n) : Tendsto f atTop (𝓝 L) := by
    simpa only [sub_add_cancel, zero_add] using ((tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
        (fun _ ↦ abs_nonneg _) h)).add_const L
  have hA := sqz (by simpa only [mul_div_assoc, mul_zero] using hr.const_mul M)
    fun n ↦ porousVimA_sub_aEx_le hβ T (abs_nonneg t) n t ⟨neg_abs_le t, le_abs_self t⟩
  have hB := sqz hB_top
    fun n ↦ porousVimB_sub_bEx_le hβ T (abs_nonneg t) n t ⟨neg_abs_le t, le_abs_self t⟩
  convert ((hA.mul_const x).add hB).congr
    (fun n ↦ (porousVimIter_eq_affine β n x t).symm) using 2
  rw [porousExact_apply, porousAEx, porousBEx]; ring

/-- Sequence of GVIM approximants for the quadratic porous medium equation. -/
noncomputable def porousGvimIter (β : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => fun x _ ↦ x
  | n + 1 => fun x t ↦
      porousGvimIter β n x t -
        ∫ s in (0 : ℝ)..t, Real.exp (β * (t - s)) * porousPDE β (porousGvimIter β n) x s

@[simp] theorem porousGvimIter_zero (β x t : ℝ) : porousGvimIter β 0 x t = x := rfl

@[simp] theorem porousGvimIter_succ (β : ℝ) (n : ℕ) (x t : ℝ) :
    porousGvimIter β (n + 1) x t =
      porousGvimIter β n x t -
        ∫ s in (0 : ℝ)..t, Real.exp (β * (t - s)) * porousPDE β (porousGvimIter β n) x s := rfl

/-- First GVIM approximant $w^{(1)}(x,t) = -\frac{2}{\beta} + \frac{2}{\beta}\mathrm{e}^{\beta t} +
x\mathrm{e}^{\beta t}$ for $\beta \neq 0$. -/
theorem porousGvimIter_one {β : ℝ} (hβ : β ≠ 0) (x t : ℝ) :
    porousGvimIter β 1 x t = -(2 / β) + 2 * Real.exp (β * t) / β + x * Real.exp (β * t) := by
  have hpde : ∀ s : ℝ, porousPDE β (porousGvimIter β 0) x s = -(2 + β * x) :=
    fun s ↦ porousPDE_id β x s
  rw [porousGvimIter_succ, porousGvimIter_zero]
  have hint_eq :
      (∫ s in (0 : ℝ)..t, Real.exp (β * (t - s)) * porousPDE β (porousGvimIter β 0) x s) =
      (-(2 + β * x)) * ∫ s in (0 : ℝ)..t, Real.exp (β * (t - s)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hpde]; ring
  have hcomp :
      (∫ s in (0 : ℝ)..t, Real.exp (β * (t - s))) = ∫ s in (0 : ℝ)..t, Real.exp (β * s) := by
    simpa using intervalIntegral.integral_comp_sub_left (fun u ↦ Real.exp (β * u)) t
      (a := 0) (b := t)
  rw [hint_eq, hcomp, integral_exp_linear β t hβ]
  field_simp; ring

private theorem porousGvimIter_two {β : ℝ} (hβ : β ≠ 0) (x t : ℝ) :
    porousGvimIter β 2 x t = porousExact β x t := by
  rw [porousGvimIter_succ]
  have hpde : ∀ s : ℝ,
      porousPDE β (porousGvimIter β 1) x s = 2 - 2 * Real.exp (2 * β * s) := by
    intro s
    have heq : porousGvimIter β 1 = fun z τ ↦
        Real.exp (β * τ) * z + (-(2 / β) + 2 * Real.exp (β * τ) / β) := by
      ext z τ; rw [porousGvimIter_one hβ]; ring
    rw [heq, porousPDE_affine]
    have hdt : HasDerivAt
        (fun τ ↦ Real.exp (β * τ) * x + (-(2 / β) + 2 * Real.exp (β * τ) / β))
        (Real.exp (β * s) * β * x + 2 * (Real.exp (β * s) * β) / β) s :=
      ((hasDerivAt_exp_mul β s).mul_const x).add
        (((hasDerivAt_exp_mul β s).const_mul 2).div_const β |>.const_add _)
    rw [hdt.deriv, sq, exp_mul_exp_eq (by ring : β * s + β * s = 2 * β * s)]
    field_simp; ring
  have hint_eq :
      (∫ s in (0 : ℝ)..t, Real.exp (β * (t - s)) * porousPDE β (porousGvimIter β 1) x s) =
      ∫ s in (0 : ℝ)..t, (2 * Real.exp (β * t) * Real.exp (-β * s) -
        2 * Real.exp (β * t) * Real.exp (β * s)) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have h1 : Real.exp (β * (t - s)) = Real.exp (β * t) * Real.exp (-β * s) :=
      (exp_mul_exp_eq (by ring : β * t + -β * s = β * (t - s))).symm
    have h2 : Real.exp (β * (t - s)) * Real.exp (2 * β * s) =
        Real.exp (β * t) * Real.exp (β * s) :=
      (exp_mul_exp_eq (by ring : β * (t - s) + 2 * β * s = β * t + β * s)).trans
        (exp_mul_exp_eq (by ring : β * t + β * s = β * t + β * s)).symm
    rw [hpde]
    linear_combination 2 * h1 - 2 * h2
  rw [hint_eq, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_exp_linear (-β) t (neg_ne_zero.mpr hβ),
    integral_exp_linear β t hβ, porousGvimIter_one hβ, porousExact_apply]
  · have hexp_neg : Real.exp (β * t) * Real.exp (-(β * t)) = 1 := by
      rw [exp_mul_exp_eq (by ring : β * t + -(β * t) = 0), Real.exp_zero]
    have hexp_dbl : Real.exp (β * t) ^ 2 = Real.exp (2 * β * t) := by
      rw [sq, exp_mul_exp_eq (by ring : β * t + β * t = 2 * β * t)]
    field_simp
    ring_nf at hexp_neg hexp_dbl ⊢; rw [hexp_neg, hexp_dbl]; ring
  · exact (Continuous.const_mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)) _).intervalIntegrable 0 t
  · exact (Continuous.const_mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)) _).intervalIntegrable 0 t

/-- The GVIM sequence reaches the exact solution in two steps and remains fixed for all
$n \ge 2$. -/
theorem porousGvimIter_eq_exact_of_two_le {β : ℝ} (hβ : β ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    porousGvimIter β n = porousExact β := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => ext x t; exact porousGvimIter_two hβ x t
  | succ m ih =>
      ext x t
      rw [← Nat.add_assoc, porousGvimIter_succ, ih (Nat.le_add_right 2 m)]
      have h0 : ∀ s : ℝ, Real.exp (β * (t - s)) * porousPDE β (porousExact β) x s = 0 := fun s ↦ by
        rw [porousExact_solves_pde hβ, mul_zero]
      rw [intervalIntegral.integral_congr fun s _ ↦ h0 s]
      simp

/-- Residual operator $\mathcal{R}_x w = 2 w w_{xx} + 2 w_x^2$ for the BLUES split
$\mathcal{L}_t w = w_t - \beta w$. -/
noncomputable def porousResidual (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  2 * w x t * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x + 2 * (deriv (fun z ↦ w z t) x) ^ 2

theorem porousResidual_def (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    porousResidual w x t =
      2 * w x t * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x + 2 * (deriv (fun z ↦ w z t) x) ^ 2 :=
  rfl

@[simp] theorem porousResidual_apply (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    porousResidual w x t =
      2 * w x t * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x + 2 * (deriv (fun z ↦ w z t) x) ^ 2 :=
  rfl

private theorem porousResidual_affine (a b : ℝ → ℝ) (x t : ℝ) :
    porousResidual (fun z s ↦ a s * z + b s) x t = 2 * (a t) ^ 2 := by
  rw [porousResidual_apply, deriv_affine_x, deriv2_affine_x]; ring

/-- Zeroth BLUES approximant $w^{(0)}(x,t) = x\mathrm{e}^{\beta t}$ for the porous medium PDE. -/
theorem bluesOdeIter_porous_zero (β x t : ℝ) :
    bluesOdeIter (-β) porousResidual (fun z ↦ z) 0 x t = x * Real.exp (β * t) := by simp

/-- First BLUES approximant $w^{(1)}(x,t)$ already equals the exact solution for $\beta \neq 0$. -/
theorem bluesOdeIter_porous_one {β : ℝ} (hβ : β ≠ 0) :
    bluesOdeIter (-β) porousResidual (fun z ↦ z) 1 = porousExact β := by
  ext x t
  rw [bluesOdeIter_succ, bluesOdeStep_apply]
  have hres : ∀ s : ℝ,
      Real.exp (-(-β) * (t - s)) *
        porousResidual (bluesOdeIter (-β) porousResidual (fun z ↦ z) 0) x s =
      2 * Real.exp (β * t) * Real.exp (β * s) := by
    intro s
    have heq : bluesOdeIter (-β) porousResidual (fun z ↦ z) 0 =
        fun z τ ↦ Real.exp (β * τ) * z + 0 := by ext z τ; rw [bluesOdeIter_porous_zero]; ring
    rw [heq, porousResidual_affine, sq]
    linear_combination 2 * Real.exp (β * s) *
      exp_mul_exp_eq (by ring : -(-β) * (t - s) + β * s = β * t)
  have hint_eq :
      (∫ s in (0 : ℝ)..t,
        Real.exp (-(-β) * (t - s)) *
          porousResidual (bluesOdeIter (-β) porousResidual (fun z ↦ z) 0) x s) =
      (2 * Real.exp (β * t)) * ∫ s in (0 : ℝ)..t, Real.exp (β * s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ hres s
  rw [hint_eq, integral_exp_linear β t hβ, porousExact_apply]
  have hexp_dbl : Real.exp (β * t) * Real.exp (β * t) = Real.exp (2 * β * t) :=
    exp_mul_exp_eq (by ring : β * t + β * t = 2 * β * t)
  field_simp
  ring_nf at hexp_dbl ⊢; linear_combination 2 * hexp_dbl

/-- Every BLUES approximant of order $n \ge 1$ equals the exact solution for $\beta \neq 0$. -/
theorem bluesOdeIter_porous_eq_exact {β : ℝ} (hβ : β ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    bluesOdeIter (-β) porousResidual (fun z ↦ z) n = porousExact β := by
  refine bluesOdeIter_eq_of_fixed (bluesOdeIter_porous_one hβ) ?_ n hn
  refine bluesOdeStep_fixed_of_pde (fun x ↦ porousExact_at_zero β x) ?_ ?_
  · intro x s
    have hdt : HasDerivAt (fun τ ↦ porousExact β x τ)
        ((x - 2 / β) * (Real.exp (β * s) * β) + 2 / β * (Real.exp (2 * β * s) * (2 * β))) s :=
      ((hasDerivAt_exp_mul β s).const_mul (x - 2 / β)).add
        ((hasDerivAt_exp_mul (2 * β) s).const_mul (2 / β))
    have hres : porousResidual (porousExact β) x s = 2 * Real.exp (2 * β * s) := by
      have heq : porousExact β = fun z τ ↦
          Real.exp (β * τ) * z + (2 / β * Real.exp (2 * β * τ) - 2 / β * Real.exp (β * τ)) := by
        ext z τ; rw [porousExact_apply]; ring
      rw [heq, porousResidual_affine, sq, exp_mul_exp_eq (by ring : β * s + β * s = 2 * β * s)]
    convert hdt using 1
    rw [hres, porousExact_apply]; field_simp; ring
  · intro x t
    have heq : (fun s ↦ Real.exp (-(-β) * (t - s)) * porousResidual (porousExact β) x s) =
        fun s ↦ Real.exp (-(-β) * (t - s)) * (2 * Real.exp (2 * β * s)) := by
      ext s
      have haff : porousExact β = fun z τ ↦
          Real.exp (β * τ) * z + (2 / β * Real.exp (2 * β * τ) - 2 / β * Real.exp (β * τ)) := by
        ext z τ; rw [porousExact_apply]; ring
      rw [haff, porousResidual_affine, sq, exp_mul_exp_eq (by ring : β * s + β * s = 2 * β * s)]
    rw [heq]
    exact Continuous.intervalIntegrable (by fun_prop) 0 t

end

end Papers.arxiv_2103_08356
