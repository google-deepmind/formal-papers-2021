module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Grzegorz Kosiorowski, Michał Misiurewicz, Georgios Piliouras,
   "Follow-the-Regularized-Leader Routes to Chaos in Routing Games", arXiv:2102.07974 (v2),
   https://arxiv.org/abs/2102.07974. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Linear Congestion Game Model and Follow-the-Regularized-Leader Dynamics

This module formalizes the two-strategy linear non-atomic congestion game model, the class
$\mathbf{SSC}$ of steep symmetric convex regularizers, the Follow-the-Regularized-Leader (FoReL)
variational update and its first-order characterization, the induced coordinate homeomorphism
$\Psi : (0, 1) \to \mathbb{R}$, the one-dimensional FoReL dynamical map
$f_{a,b} : [0, 1] \to [0, 1]$, its symmetry and globally absorbing invariant interval, the
cumulative orbit iteration formula, and the fixed-point derivative stability criterion from
*Follow-the-Regularized-Leader Routes to Chaos in Routing Games* (Bielawski, Chotibut, Falniowski,
Kosiorowski, Misiurewicz, and Piliouras, arXiv:2102.07974v2), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_07974.cost1`, `Papers.arxiv_2102_07974.cost2`,
  `Papers.arxiv_2102_07974.stageCost`, `Papers.arxiv_2102_07974.stageCost_sub_nash`,
  `Papers.arxiv_2102_07974.stageCost_nash_lt_of_ne`: linear link costs $c_1(x) = \alpha N x$
  and $c_2(1 - x) = \beta N (1 - x)$, expected stage cost, and strict social-cost optimality of the
  Nash equilibrium $x = b$.
* `Papers.arxiv_2102_07974.potentialFunction`: Rosenthal potential function
  $\Phi_{a,b}(x) = \frac{a^2}{2}((1 - b)x^2 + b(1 - x)^2)$ and its strict global minimum at $x = b$.
* `Papers.arxiv_2102_07974.auxReg`, `Papers.arxiv_2102_07974.IsSSCRegularizer`: one-dimensional
  restriction $r(x) = R(x, 1 - x)$ and the steep symmetric convex regularizer class $\mathbf{SSC}$.
* `Papers.arxiv_2102_07974.forelObjective`,
  `Papers.arxiv_2102_07974.forelObjective_argmin_iff`,
  `Papers.arxiv_2102_07974.forel_diff_eq`: FoReL cumulative regularized cost objective and its
  first-order optimality and difference equations.
* `Papers.arxiv_2102_07974.psiOf`, `Papers.arxiv_2102_07974.psiInv`,
  `Papers.arxiv_2102_07974.IsSSCRegularizer.psiHomeomorph`: link map $\Psi(x) = -r'(x)$, its
  inverse $\Psi^{-1}$ on $(0, 1)$, and the homeomorphism $(0, 1) \simeq \mathbb{R}$.
* `Papers.arxiv_2102_07974.forelMap`, `Papers.arxiv_2102_07974.flipMap`: FoReL dynamical map
  $f_{a,b}$, its fixed points, reflection conjugacy, globally absorbing invariant interval
  $[\delta, 1 - \delta] \subset (0, 1)$, cumulative iterate identity, and derivative stability
  criterion at the Nash equilibrium $x = b$.

## Source correspondence

* Section 2 (`\label{s:prelim}`), equation (1) (`\label{cost}`), Figure 1 caption
  (`\label{fig:potential_coexistence}`), equations (2)–(3) (`\label{pt1}`, `\label{reg}`):
  `cost1`, `cost2`, `stageCost`, `potentialFunction`, `auxReg`, `IsSSCRegularizer`.
* Section 3 (`\label{sec: FORLdynamics}`), equation (4) (`\label{diff_eq}`), Proposition 3.1
  (`\label{psiproperties}`), equations (5)–(7) (`\label{ab}`, `\label{eq:dyn1}`, `\label{eq:dyn2}`),
  Lemma 3.2 (`\label{lem33}`): `forelObjective_argmin_iff`, `forel_diff_eq`, `psiOf`, `psiInv`,
  `IsSSCRegularizer.psiHomeomorph`, `forelMap`, `IsSSCRegularizer.lt_forelMap_iff`,
  `IsSSCRegularizer.flipMap_comp_forelMap`, `IsSSCRegularizer.exists_absorbing_invariant_Icc`.
* Section 4, equation (9) (`\label{iter}`), and Section 6.1, equations (11)–(12)
  (`\label{fa'}`, `\label{fa'<1}`): `IsSSCRegularizer.iterate_forelMap_eq`,
  `IsSSCRegularizer.deriv_forelMap_self`, `IsSSCRegularizer.abs_deriv_forelMap_self_lt_one_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2102_07974

open Filter Topology

/-! ### Section 2: Linear Congestion Game Model and Rosenthal Potential -/

/-- Cost of the first strategy (path) in a two-strategy linear congestion game with total flow `N`,
cost proportionality coefficient `α`, and fraction `x` of players on the first path:
$c_1(x) = \alpha N x$. -/
def cost1 (α N x : ℝ) : ℝ :=
  α * N * x

theorem cost1_def (α N x : ℝ) : cost1 α N x = α * N * x :=
  rfl

@[simp, grind =]
theorem cost1_apply (α N x : ℝ) : cost1 α N x = α * N * x :=
  rfl

/-- Cost of the second strategy (path) in a two-strategy linear congestion game with total flow `N`,
cost proportionality coefficient `β`, and fraction `x` of players on the first path (so `1 - x`
choose the second path): $c_2(1 - x) = \beta N (1 - x)$. -/
def cost2 (β N x : ℝ) : ℝ :=
  β * N * (1 - x)

theorem cost2_def (β N x : ℝ) : cost2 β N x = β * N * (1 - x) :=
  rfl

@[simp, grind =]
theorem cost2_apply (β N x : ℝ) : cost2 β N x = β * N * (1 - x) :=
  rfl

/-- At the split $x = b$ with $\alpha = 1 - b$ and $\beta = b$, the costs of the two strategies
are equal. -/
theorem cost1_eq_cost2_self (b N : ℝ) : cost1 (1 - b) N b = cost2 b N b := by
  simp only [cost1_apply, cost2_apply]
  ring

/-- When $\alpha + \beta = 1$ and $N \neq 0$, the two path costs coincide if and only if $x = \beta$
(the unique Nash equilibrium split). -/
theorem cost1_eq_cost2_iff {α β N x : ℝ} (hN : N ≠ 0) (hαβ : α + β = 1) :
    cost1 α N x = cost2 β N x ↔ x = β := by
  simp only [cost1_apply, cost2_apply]
  constructor
  · intro h
    have h1 : N * ((α + β) * x - β) = 0 := by linarith
    have h2 : (α + β) * x - β = 0 := (mul_eq_zero.mp h1).resolve_left hN
    rw [hαβ, one_mul, sub_eq_zero] at h2
    exact h2
  · rintro rfl
    have hα : α = 1 - x := by linarith
    rw [hα]
    ring

/-- Expected stage cost inflicted on a population playing mixed strategy $(x, 1 - x)$ against
realized population split $(x_j, 1 - x_j)$:
$c_1(x_j) x + c_2(1 - x_j)(1 - x)$. -/
def stageCost (α β N xj x : ℝ) : ℝ :=
  cost1 α N xj * x + cost2 β N xj * (1 - x)

theorem stageCost_def (α β N xj x : ℝ) :
    stageCost α β N xj x = cost1 α N xj * x + cost2 β N xj * (1 - x) :=
  rfl

@[simp, grind =]
theorem stageCost_apply (α β N xj x : ℝ) :
    stageCost α β N xj x = α * N * xj * x + β * N * (1 - xj) * (1 - x) :=
  rfl

/-- Derivative of `stageCost α β N xj` with respect to the decision variable `x`. -/
theorem hasDerivAt_stageCost (α β N xj x : ℝ) :
    HasDerivAt (stageCost α β N xj) (N * (α * xj - β * (1 - xj))) x := by
  have h1 : HasDerivAt (fun y : ℝ => α * N * xj * y) (α * N * xj * 1) x :=
    (hasDerivAt_id x).const_mul (α * N * xj)
  have h2 : HasDerivAt (fun y : ℝ => β * N * (1 - xj) * (1 - y))
      (β * N * (1 - xj) * (0 - 1)) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul (β * N * (1 - xj))
  have h12 : HasDerivAt (stageCost α β N xj)
      (α * N * xj * 1 + β * N * (1 - xj) * (0 - 1)) x :=
    h1.add h2
  convert h12 using 1
  ring

/-- Exact quadratic excess social cost above the Nash equilibrium split $x = b$:
for $\alpha = 1 - b$ and $\beta = b$,
$\mathrm{stageCost}(1 - b, b, N, x, x) - \mathrm{stageCost}(1 - b, b, N, b, b) = N (x - b)^2$. -/
theorem stageCost_sub_nash {b N x : ℝ} :
    stageCost (1 - b) b N x x - stageCost (1 - b) b N b b = N * (x - b) ^ 2 := by
  simp only [stageCost_apply]
  ring

/-- When total flow $N > 0$, the unique Nash equilibrium split $x = b$ strictly minimizes social
cost among all population splits $x \neq b$. -/
theorem stageCost_nash_lt_of_ne {b N x : ℝ} (hN : 0 < N) (hx : x ≠ b) :
    stageCost (1 - b) b N b b < stageCost (1 - b) b N x x := by
  have hdiff : 0 < stageCost (1 - b) b N x x - stageCost (1 - b) b N b b := by
    rw [stageCost_sub_nash]
    exact mul_pos hN (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
  linarith

/-- Rosenthal potential function associated with the two-strategy linear congestion game with
parameters $a = N\varepsilon$ and $b = \beta$:
$\Phi_{a,b}(x) = \frac{a^2}{2}\left((1 - b)x^2 + b(1 - x)^2\right)$. -/
noncomputable def potentialFunction (a b x : ℝ) : ℝ :=
  (a ^ 2 / 2) * ((1 - b) * x ^ 2 + b * (1 - x) ^ 2)

theorem potentialFunction_def (a b x : ℝ) :
    potentialFunction a b x = (a ^ 2 / 2) * ((1 - b) * x ^ 2 + b * (1 - x) ^ 2) :=
  rfl

@[simp, grind =]
theorem potentialFunction_apply (a b x : ℝ) :
    potentialFunction a b x = (a ^ 2 / 2) * ((1 - b) * x ^ 2 + b * (1 - x) ^ 2) :=
  rfl

/-- The Rosenthal potential function $\Phi_{a,b}$ has derivative $a^2 (x - b)$ at every $x$. -/
theorem hasDerivAt_potentialFunction (a b x : ℝ) :
    HasDerivAt (potentialFunction a b) (a ^ 2 * (x - b)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (1 - b) * y ^ 2) ((1 - b) * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (1 - b)
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hpow : HasDerivAt (fun y : ℝ => (1 - y) ^ 2)
      (((2 : ℕ) * (1 - x) ^ (2 - 1)) * (0 - 1)) x :=
    (hasDerivAt_pow 2 (1 - x)).comp x hsub
  have h2 : HasDerivAt (fun y : ℝ => b * (1 - y) ^ 2)
      (b * (((2 : ℕ) * (1 - x) ^ (2 - 1)) * (0 - 1))) x :=
    hpow.const_mul b
  have h12 : HasDerivAt (potentialFunction a b)
      ((a ^ 2 / 2) * ((1 - b) * ((2 : ℕ) * x ^ (2 - 1)) +
        b * (((2 : ℕ) * (1 - x) ^ (2 - 1)) * (0 - 1)))) x :=
    (h1.add h2).const_mul (a ^ 2 / 2)
  convert h12 using 1
  push_cast
  ring

/-- Explicit formula for the derivative of `potentialFunction a b`. -/
@[simp, grind =]
theorem deriv_potentialFunction (a b x : ℝ) :
    deriv (potentialFunction a b) x = a ^ 2 * (x - b) :=
  (hasDerivAt_potentialFunction a b x).deriv

/-- Quadratic expansion of the potential function around the Nash equilibrium $x = b$:
$\Phi_{a,b}(x) - \Phi_{a,b}(b) = \frac{a^2}{2}(x - b)^2$. -/
theorem potentialFunction_sub_min (a b x : ℝ) :
    potentialFunction a b x - potentialFunction a b b = (a ^ 2 / 2) * (x - b) ^ 2 := by
  simp only [potentialFunction_apply]
  ring

/-- The Nash equilibrium $x = b$ is a global minimum of the potential function $\Phi_{a,b}$. -/
theorem potentialFunction_le (a b x : ℝ) :
    potentialFunction a b b ≤ potentialFunction a b x := by
  rw [← sub_nonneg, potentialFunction_sub_min]
  positivity

/-- For $a \neq 0$, the Nash equilibrium $x = b$ is the strict unique global minimizer of
$\Phi_{a,b}$. -/
theorem potentialFunction_gt_of_ne {a b x : ℝ} (ha : a ≠ 0) (hx : x ≠ b) :
    potentialFunction a b b < potentialFunction a b x := by
  rw [← sub_pos, potentialFunction_sub_min]
  have ha2 : 0 < a ^ 2 / 2 := by positivity
  have hx2 : 0 < (x - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  exact mul_pos ha2 hx2

/-! ### Subsection 2.1: Steep Symmetric Convex Regularizers ($\mathbf{SSC}$) -/

/-- One-dimensional restriction $r(x) = R(x, 1 - x)$ of a two-strategy regularizer
$R : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ to the simplex diagonal. -/
def auxReg (R : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  R (x, 1 - x)

theorem auxReg_def (R : ℝ × ℝ → ℝ) (x : ℝ) : auxReg R x = R (x, 1 - x) :=
  rfl

@[simp, grind =]
theorem auxReg_apply (R : ℝ × ℝ → ℝ) (x : ℝ) : auxReg R x = R (x, 1 - x) :=
  rfl

/-- The class $\mathbf{SSC}$ of steep symmetric convex regularizers on $(0, 1)^2$:
$R \in \mathcal{C}^2((0, 1)^2)$ is symmetric ($R(y, x) = R(x, y)$ on $(0, 1)^2$), strictly convex
along the simplex ($r''(x) > 0$ on $(0, 1)$), and steep at the boundary
($\lim_{x \to 0^+} r'(x) = -\infty$). -/
def IsSSCRegularizer (R : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 R (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, R (y, x) = R (x, y)) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < iteratedDeriv 2 (auxReg R) x) ∧
    Filter.Tendsto (deriv (auxReg R)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot

theorem isSSCRegularizer_def (R : ℝ × ℝ → ℝ) :
    IsSSCRegularizer R =
      (ContDiffOn ℝ 2 R (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, R (y, x) = R (x, y)) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < iteratedDeriv 2 (auxReg R) x) ∧
        Filter.Tendsto (deriv (auxReg R)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot) :=
  rfl

theorem isSSCRegularizer_iff (R : ℝ × ℝ → ℝ) :
    IsSSCRegularizer R ↔
      ContDiffOn ℝ 2 R (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, R (y, x) = R (x, y)) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < iteratedDeriv 2 (auxReg R) x) ∧
        Filter.Tendsto (deriv (auxReg R)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
  Iff.rfl

private theorem one_sub_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 - x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

namespace IsSSCRegularizer

variable {R : ℝ × ℝ → ℝ}

theorem contDiffOn (hR : IsSSCRegularizer R) :
    ContDiffOn ℝ 2 R (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
  hR.1

theorem symm (hR : IsSSCRegularizer R) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    R (y, x) = R (x, y) :=
  hR.2.1 x hx y hy

theorem iteratedDeriv_two_auxReg_pos (hR : IsSSCRegularizer R) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < iteratedDeriv 2 (auxReg R) x :=
  hR.2.2.1 x hx

theorem tendsto_deriv_auxReg_zero (hR : IsSSCRegularizer R) :
    Filter.Tendsto (deriv (auxReg R)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
  hR.2.2.2

/-- Symmetry of the one-dimensional regularizer $r(1 - x) = r(x)$ on $(0, 1)$. -/
theorem auxReg_one_sub (hR : IsSSCRegularizer R) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    auxReg R (1 - x) = auxReg R x := by
  simp only [auxReg_apply, sub_sub_cancel]
  exact hR.symm hx (one_sub_mem_Ioo hx)

/-- The one-dimensional restriction `auxReg R` is $\mathcal{C}^2$ at every $x \in (0, 1)$. -/
theorem contDiffAt_auxReg (hR : IsSSCRegularizer R) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (auxReg R) x := by
  have hmem : (x, 1 - x) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 :=
    ⟨hx, one_sub_mem_Ioo hx⟩
  have hR_at : ContDiffAt ℝ 2 R (x, 1 - x) :=
    hR.contDiffOn.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem)
  have h_sub : ContDiffAt ℝ 2 (fun t : ℝ => 1 - t) x :=
    ContDiffAt.sub contDiffAt_const contDiffAt_id
  have h_diag : ContDiffAt ℝ 2 (fun t : ℝ => (t, 1 - t)) x :=
    contDiffAt_id.prodMk h_sub
  exact hR_at.comp x h_diag

/-- The one-dimensional restriction `auxReg R` is $\mathcal{C}^2$ on $(0, 1)$. -/
theorem contDiffOn_auxReg (hR : IsSSCRegularizer R) :
    ContDiffOn ℝ 2 (auxReg R) (Set.Ioo 0 1) :=
  fun _ hx => (hR.contDiffAt_auxReg hx).contDiffWithinAt

/-- `auxReg R` is differentiable at every $x \in (0, 1)$. -/
theorem differentiableAt_auxReg (hR : IsSSCRegularizer R) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (auxReg R) x :=
  (hR.contDiffAt_auxReg hx).differentiableAt (by norm_num)

/-- The derivative `deriv (auxReg R)` is differentiable at every $x \in (0, 1)$. -/
theorem differentiableAt_deriv_auxReg (hR : IsSSCRegularizer R) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (deriv (auxReg R)) x := by
  have h1 : DifferentiableOn ℝ (iteratedDerivWithin 1 (auxReg R) (Set.Ioo 0 1)) (Set.Ioo 0 1) :=
    hR.contDiffOn_auxReg.differentiableOn_iteratedDerivWithin (by norm_num)
      isOpen_Ioo.uniqueDiffOn
  have heq : Set.EqOn (iteratedDerivWithin 1 (auxReg R) (Set.Ioo 0 1))
      (deriv (auxReg R)) (Set.Ioo 0 1) := by
    intro y hy
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hy, iteratedDeriv_one]
  exact ((h1.congr heq.symm) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)

/-- The second derivative `deriv (deriv (auxReg R)) x` equals `iteratedDeriv 2 (auxReg R) x`. -/
theorem deriv_deriv_auxReg (x : ℝ) :
    deriv (deriv (auxReg R)) x = iteratedDeriv 2 (auxReg R) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

/-- The first derivative $r'$ of an $\mathbf{SSC}$ regularizer is strictly increasing on
$(0, 1)$. -/
theorem strictMonoOn_deriv_auxReg (hR : IsSSCRegularizer R) :
    StrictMonoOn (deriv (auxReg R)) (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro x hx
    exact (hR.differentiableAt_deriv_auxReg hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [deriv_deriv_auxReg]
    exact hR.iteratedDeriv_two_auxReg_pos hx

/-- The one-dimensional regularizer $r(x) = R(x, 1 - x)$ of an $\mathbf{SSC}$ regularizer is
strictly convex on $(0, 1)$. -/
theorem strictConvexOn_auxReg (hR : IsSSCRegularizer R) :
    StrictConvexOn ℝ (Set.Ioo 0 1) (auxReg R) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1) ?_ ?_
  · intro x hx
    exact (hR.differentiableAt_auxReg hx).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    exact hR.strictMonoOn_deriv_auxReg

end IsSSCRegularizer

/-! ### Section 3: FoReL Objective, First-Order Optimality, and Coordinate Homeomorphism $\Psi$ -/

/-- The cumulative regularized cost objective minimized at period $n + 1$ in the FoReL update:
$\varepsilon \sum_{j=0}^n \left[c_1(x_j) y + c_2(1 - x_j)(1 - y)\right] + R(y, 1 - y)$. -/
noncomputable def forelObjective (R : ℝ × ℝ → ℝ) (α β N ε : ℝ) (x : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ε * (∑ j ∈ Finset.range (n + 1), stageCost α β N (x j) y) + auxReg R y

theorem forelObjective_def (R : ℝ × ℝ → ℝ) (α β N ε : ℝ) (x : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    forelObjective R α β N ε x n y =
      ε * (∑ j ∈ Finset.range (n + 1), stageCost α β N (x j) y) + auxReg R y :=
  rfl

@[simp, grind =]
theorem forelObjective_apply (R : ℝ × ℝ → ℝ) (α β N ε : ℝ) (x : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    forelObjective R α β N ε x n y =
      ε * (∑ j ∈ Finset.range (n + 1), stageCost α β N (x j) y) + auxReg R y :=
  rfl

/-- Difference of the FoReL objective at two points $y, z$, isolating the linear cumulative cost
slope. -/
theorem forelObjective_sub (R : ℝ × ℝ → ℝ) (α β N ε : ℝ) (x : ℕ → ℝ) (n : ℕ) (y z : ℝ) :
    forelObjective R α β N ε x n y - forelObjective R α β N ε x n z =
      (N * ε * ∑ j ∈ Finset.range (n + 1), (α * x j - β * (1 - x j))) * (y - z) +
        (auxReg R y - auxReg R z) := by
  simp only [forelObjective_apply, stageCost_apply]
  have hsum :
      (∑ j ∈ Finset.range (n + 1), (α * N * x j * y + β * N * (1 - x j) * (1 - y))) -
        (∑ j ∈ Finset.range (n + 1), (α * N * x j * z + β * N * (1 - x j) * (1 - z))) =
      (N * ∑ j ∈ Finset.range (n + 1), (α * x j - β * (1 - x j))) * (y - z) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  calc
    (ε * ∑ j ∈ Finset.range (n + 1), (α * N * x j * y + β * N * (1 - x j) * (1 - y)) +
        auxReg R y) -
      (ε * ∑ j ∈ Finset.range (n + 1), (α * N * x j * z + β * N * (1 - x j) * (1 - z)) +
        auxReg R z)
      = ε * ((∑ j ∈ Finset.range (n + 1), (α * N * x j * y + β * N * (1 - x j) * (1 - y))) -
          (∑ j ∈ Finset.range (n + 1), (α * N * x j * z + β * N * (1 - x j) * (1 - z)))) +
        (auxReg R y - auxReg R z) := by ring
    _ = (N * ε * ∑ j ∈ Finset.range (n + 1), (α * x j - β * (1 - x j))) * (y - z) +
        (auxReg R y - auxReg R z) := by rw [hsum]; ring

/-- Derivative of `forelObjective R α β N ε x n` at any point $y \in (0, 1)$. -/
theorem IsSSCRegularizer.hasDerivAt_forelObjective {R : ℝ × ℝ → ℝ} (hR : IsSSCRegularizer R)
    (α β N ε : ℝ) (x : ℕ → ℝ) (n : ℕ) {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (forelObjective R α β N ε x n)
      (N * ε * (∑ j ∈ Finset.range (n + 1), (α * x j - β * (1 - x j))) +
        deriv (auxReg R) y) y := by
  have hsum : HasDerivAt (fun z : ℝ => ∑ j ∈ Finset.range (n + 1), stageCost α β N (x j) z)
      (∑ j ∈ Finset.range (n + 1), N * (α * x j - β * (1 - x j))) y :=
    HasDerivAt.fun_sum fun j _ => hasDerivAt_stageCost α β N (x j) y
  have hlin : HasDerivAt
      (fun z : ℝ => ε * ∑ j ∈ Finset.range (n + 1), stageCost α β N (x j) z)
      (ε * ∑ j ∈ Finset.range (n + 1), N * (α * x j - β * (1 - x j))) y :=
    hsum.const_mul ε
  have h_eq :
      N * ε * (∑ j ∈ Finset.range (n + 1), (α * x j - β * (1 - x j))) + deriv (auxReg R) y =
        ε * (∑ j ∈ Finset.range (n + 1), N * (α * x j - β * (1 - x j))) + deriv (auxReg R) y := by
    rw [← Finset.mul_sum]
    ring
  rw [h_eq]
  exact hlin.add (hR.differentiableAt_auxReg hy).hasDerivAt

/-- First-order optimality characterization for the FoReL variational update: for an
$\mathbf{SSC}$ regularizer $R$, an interior point $y^* \in (0, 1)$ is the unique strict global
minimizer of `forelObjective R α β N ε x n` on $(0, 1)$ if and only if
$r'(y^*) = -N\varepsilon \sum_{j=0}^n (\alpha x_j - \beta(1 - x_j))$. -/
theorem forelObjective_argmin_iff {R : ℝ × ℝ → ℝ} (hR : IsSSCRegularizer R)
    (α β N ε : ℝ) (x : ℕ → ℝ) (n : ℕ) {y_star : ℝ} (hy_star : y_star ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ y ∈ Set.Ioo (0 : ℝ) 1, y ≠ y_star →
      forelObjective R α β N ε x n y_star < forelObjective R α β N ε x n y) ↔
    deriv (auxReg R) y_star =
      -N * ε * ∑ j ∈ Finset.range (n + 1), (α * x j - β * (1 - x j)) := by
  set C := N * ε * ∑ j ∈ Finset.range (n + 1), (α * x j - β * (1 - x j))
  constructor
  · intro hmin
    have hloc : IsLocalMin (forelObjective R α β N ε x n) y_star := by
      filter_upwards [isOpen_Ioo.mem_nhds hy_star] with y hy
      by_cases hne : y = y_star
      · rw [hne]
      · exact (hmin y hy hne).le
    have hzero : C + deriv (auxReg R) y_star = 0 :=
      hloc.hasDerivAt_eq_zero (hR.hasDerivAt_forelObjective α β N ε x n hy_star)
    linarith
  · intro hderiv y hy hne
    rw [← sub_pos, forelObjective_sub]
    rcases lt_trichotomy y_star y with hlt | rfl | hgt
    · have hIcc : Set.Icc y_star y ⊆ Set.Ioo (0 : ℝ) 1 :=
        (convex_Ioo 0 1).ordConnected.out hy_star hy
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (auxReg R) (deriv (auxReg R)) hlt
        (fun z hz => (hR.differentiableAt_auxReg (hIcc hz)).continuousAt.continuousWithinAt)
        (fun z hz => (hR.differentiableAt_auxReg
          (hIcc (Set.Ioo_subset_Icc_self hz))).hasDerivAt)
      have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := hIcc (Set.Ioo_subset_Icc_self hc)
      have hderiv_lt : deriv (auxReg R) y_star < deriv (auxReg R) c :=
        hR.strictMonoOn_deriv_auxReg hy_star hc_mem hc.1
      have hdiff : auxReg R y - auxReg R y_star = deriv (auxReg R) c * (y - y_star) :=
        ((eq_div_iff (sub_ne_zero.mpr hne)).mp hslope).symm
      rw [hdiff]
      have hpos1 : 0 < C + deriv (auxReg R) c := by linarith
      have hpos2 : 0 < y - y_star := sub_pos.mpr hlt
      calc
        0 < (C + deriv (auxReg R) c) * (y - y_star) := mul_pos hpos1 hpos2
        _ = C * (y - y_star) + deriv (auxReg R) c * (y - y_star) := by ring
    · exact False.elim (hne rfl)
    · have hIcc : Set.Icc y y_star ⊆ Set.Ioo (0 : ℝ) 1 :=
        (convex_Ioo 0 1).ordConnected.out hy hy_star
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (auxReg R) (deriv (auxReg R)) hgt
        (fun z hz => (hR.differentiableAt_auxReg (hIcc hz)).continuousAt.continuousWithinAt)
        (fun z hz => (hR.differentiableAt_auxReg
          (hIcc (Set.Ioo_subset_Icc_self hz))).hasDerivAt)
      have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := hIcc (Set.Ioo_subset_Icc_self hc)
      have hderiv_lt : deriv (auxReg R) c < deriv (auxReg R) y_star :=
        hR.strictMonoOn_deriv_auxReg hc_mem hy_star hc.2
      have hdiff : auxReg R y_star - auxReg R y = deriv (auxReg R) c * (y_star - y) :=
        ((eq_div_iff (sub_ne_zero.mpr hne.symm)).mp hslope).symm
      have hneg1 : 0 < -(C + deriv (auxReg R) c) := by linarith
      have hneg2 : 0 < y_star - y := sub_pos.mpr hgt
      have hprod : 0 < (-(C + deriv (auxReg R) c)) * (y_star - y) := mul_pos hneg1 hneg2
      linarith

/-- One-step FoReL difference equation in dual coordinates: when $\alpha + \beta = 1$ and both
$x_n$ and $x_{n+1}$ satisfy the first-order optimality condition,
$r'(x_{n+1}) = r'(x_n) - N\varepsilon(x_n - \beta)$. -/
theorem forel_diff_eq (R : ℝ × ℝ → ℝ) {α β N ε : ℝ} (hαβ : α + β = 1) (x : ℕ → ℝ) (n : ℕ)
    (hxn : deriv (auxReg R) (x n) =
      -N * ε * ∑ j ∈ Finset.range n, (α * x j - β * (1 - x j)))
    (hxn1 : deriv (auxReg R) (x (n + 1)) =
      -N * ε * ∑ j ∈ Finset.range (n + 1), (α * x j - β * (1 - x j))) :
    deriv (auxReg R) (x (n + 1)) = deriv (auxReg R) (x n) - N * ε * (x n - β) := by
  rw [hxn1, Finset.sum_range_succ, mul_add, hxn]
  have hα : α = 1 - β := by linarith
  rw [hα]
  ring

/-- The negative derivative $\Psi(x) = -r'(x)$ associated with a regularizer $R$. -/
noncomputable def psiOf (R : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (auxReg R) x

theorem psiOf_def (R : ℝ × ℝ → ℝ) (x : ℝ) : psiOf R x = -deriv (auxReg R) x :=
  rfl

theorem psiOf_apply (R : ℝ × ℝ → ℝ) (x : ℝ) : psiOf R x = -deriv (auxReg R) x :=
  rfl

namespace IsSSCRegularizer

variable {R : ℝ × ℝ → ℝ}

/-- Antisymmetry of $\Psi$ under reflection: $\Psi(1 - x) = -\Psi(x)$ for $x \in (0, 1)$. -/
theorem psiOf_one_sub (hR : IsSSCRegularizer R) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    psiOf R (1 - x) = -psiOf R x := by
  have h1x : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := one_sub_mem_Ioo hx
  have hsub : HasDerivAt (fun y : ℝ => 1 - y) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hcomp : HasDerivAt (fun y : ℝ => auxReg R (1 - y))
      (deriv (auxReg R) (1 - x) * (0 - 1)) x :=
    ((hR.differentiableAt_auxReg h1x).hasDerivAt).comp x hsub
  have heq : (fun y : ℝ => auxReg R (1 - y)) =ᶠ[nhds x] auxReg R := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact hR.auxReg_one_sub hy
  have hderiv : deriv (auxReg R) x = deriv (auxReg R) (1 - x) * (0 - 1) :=
    (heq.hasDerivAt_iff.mp hcomp).deriv
  simp only [psiOf_apply]
  linarith

/-- At the midpoint $x = 1/2$, $\Psi(1/2) = 0$. -/
theorem psiOf_half (hR : IsSSCRegularizer R) : psiOf R (1 / 2) = 0 := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h := hR.psiOf_one_sub hhalf
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at h
  linarith

/-- `psiOf R` is differentiable at every $x \in (0, 1)$. -/
theorem differentiableAt_psiOf (hR : IsSSCRegularizer R) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (psiOf R) x :=
  (hR.differentiableAt_deriv_auxReg hx).neg

/-- Explicit derivative formula $\Psi'(x) = -r''(x)$ on $(0, 1)$. -/
theorem deriv_psiOf (x : ℝ) :
    deriv (psiOf R) x = -iteratedDeriv 2 (auxReg R) x := by
  change deriv (fun y => -deriv (auxReg R) y) x = -iteratedDeriv 2 (auxReg R) x
  rw [deriv.fun_neg, deriv_deriv_auxReg]

/-- The derivative $\Psi'(x)$ is strictly negative on $(0, 1)$. -/
theorem deriv_psiOf_neg (hR : IsSSCRegularizer R) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (psiOf R) x < 0 := by
  rw [deriv_psiOf]
  exact neg_lt_zero.mpr (hR.iteratedDeriv_two_auxReg_pos hx)

/-- $\Psi$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_psiOf (hR : IsSSCRegularizer R) :
    StrictAntiOn (psiOf R) (Set.Ioo 0 1) :=
  hR.strictMonoOn_deriv_auxReg.neg

/-- $\Psi$ is continuous on $(0, 1)$. -/
theorem continuousOn_psiOf (hR : IsSSCRegularizer R) :
    ContinuousOn (psiOf R) (Set.Ioo 0 1) :=
  fun _ hx => (hR.differentiableAt_psiOf hx).continuousAt.continuousWithinAt

/-- Boundary limit $\lim_{x \to 0^+} \Psi(x) = +\infty$. -/
theorem tendsto_psiOf_zero (hR : IsSSCRegularizer R) :
    Filter.Tendsto (psiOf R) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  Filter.tendsto_neg_atBot_atTop.comp hR.tendsto_deriv_auxReg_zero

/-- Boundary limit $\lim_{x \to 1^-} \Psi(x) = -\infty$. -/
theorem tendsto_psiOf_one (hR : IsSSCRegularizer R) :
    Filter.Tendsto (psiOf R) (nhdsWithin 1 (Set.Iio 1)) Filter.atBot := by
  have hsub : Filter.Tendsto (fun x : ℝ => 1 - x)
      (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
      have h1 : Filter.Tendsto (fun x : ℝ => 1 - x) (nhds 1) (nhds (1 - 1)) :=
        hcont.tendsto 1
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
      change 0 < 1 - x
      linarith
  have hneg : Filter.Tendsto (fun x : ℝ => -psiOf R (1 - x))
      (nhdsWithin 1 (Set.Iio 1)) Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp hR.tendsto_psiOf_zero).comp hsub
  have heq : (fun x : ℝ => -psiOf R (1 - x)) =ᶠ[nhdsWithin 1 (Set.Iio 1)] psiOf R := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds zero_lt_one))
        self_mem_nhdsWithin
    filter_upwards [hIoo] with x hx
    rw [hR.psiOf_one_sub hx, neg_neg]
  exact hneg.congr' heq

/-- Surjectivity of $\Psi$ from $(0, 1)$ onto $\mathbb{R}$. -/
theorem exists_mem_Ioo_psiOf_eq (hR : IsSSCRegularizer R) (y : ℝ) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, psiOf R x = y := by
  have h_top : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      x ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ y ≤ psiOf R x := by
    have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (by norm_num)))
    exact Filter.Eventually.and hIoo (hR.tendsto_psiOf_zero.eventually_ge_atTop y)
  rcases h_top.exists with ⟨a, ha_mem, ha_ge⟩
  have h_bot : ∀ᶠ x in nhdsWithin (1 : ℝ) (Set.Iio 1),
      x ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ psiOf R x ≤ y := by
    have hIoo : Set.Ioo (1 / 2 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (by norm_num)))
        self_mem_nhdsWithin
    exact Filter.Eventually.and hIoo (hR.tendsto_psiOf_one.eventually_le_atBot y)
  rcases h_bot.exists with ⟨b, hb_mem, hb_le⟩
  have hab : a ≤ b := by linarith [ha_mem.2, hb_mem.1]
  have hIcc : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun z hz =>
    ⟨lt_of_lt_of_le ha_mem.1 hz.1, lt_of_le_of_lt hz.2 hb_mem.2⟩
  have hy_mem : y ∈ Set.Icc (psiOf R b) (psiOf R a) := ⟨hb_le, ha_ge⟩
  obtain ⟨x, hx_ab, hxy⟩ := intermediate_value_Icc' hab (hR.continuousOn_psiOf.mono hIcc) hy_mem
  exact ⟨x, hIcc hx_ab, hxy⟩

/-- The image of $(0, 1)$ under $\Psi$ is all of $\mathbb{R}$. -/
@[simp, grind =]
theorem image_psiOf_Ioo (hR : IsSSCRegularizer R) :
    psiOf R '' Set.Ioo 0 1 = Set.univ := by
  ext y
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  exact hR.exists_mem_Ioo_psiOf_eq y

end IsSSCRegularizer

/-- The inverse $\Psi^{-1} : \mathbb{R} \to (0, 1)$ of $\Psi$ on $(0, 1)$. -/
noncomputable def psiInv (R : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  Function.invFunOn (psiOf R) (Set.Ioo 0 1) y

theorem psiInv_def (R : ℝ × ℝ → ℝ) (y : ℝ) :
    psiInv R y = Function.invFunOn (psiOf R) (Set.Ioo 0 1) y :=
  rfl

namespace IsSSCRegularizer

variable {R : ℝ × ℝ → ℝ}

/-- For every $y \in \mathbb{R}$, $\Psi^{-1}(y) \in (0, 1)$. -/
theorem psiInv_mem_Ioo (hR : IsSSCRegularizer R) (y : ℝ) :
    psiInv R y ∈ Set.Ioo (0 : ℝ) 1 :=
  Function.invFunOn_mem (hR.exists_mem_Ioo_psiOf_eq y)

/-- Right inverse identity $\Psi(\Psi^{-1}(y)) = y$ for all $y \in \mathbb{R}$. -/
@[simp, grind =]
theorem psiOf_psiInv (hR : IsSSCRegularizer R) (y : ℝ) :
    psiOf R (psiInv R y) = y :=
  Function.invFunOn_eq (hR.exists_mem_Ioo_psiOf_eq y)

/-- Left inverse identity $\Psi^{-1}(\Psi(x)) = x$ for all $x \in (0, 1)$. -/
@[simp, grind =]
theorem psiInv_psiOf (hR : IsSSCRegularizer R) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    psiInv R (psiOf R x) = x :=
  hR.strictAntiOn_psiOf.injOn (hR.psiInv_mem_Ioo (psiOf R x)) hx (hR.psiOf_psiInv (psiOf R x))

/-- $\Psi^{-1} : \mathbb{R} \to \mathbb{R}$ is strictly decreasing. -/
theorem strictAnti_psiInv (hR : IsSSCRegularizer R) :
    StrictAnti (psiInv R) := by
  intro y₁ y₂ hy
  by_contra! hle
  have h1 : psiInv R y₁ ∈ Set.Ioo (0 : ℝ) 1 := hR.psiInv_mem_Ioo y₁
  have h2 : psiInv R y₂ ∈ Set.Ioo (0 : ℝ) 1 := hR.psiInv_mem_Ioo y₂
  have hpsi : psiOf R (psiInv R y₂) ≤ psiOf R (psiInv R y₁) :=
    hR.strictAntiOn_psiOf.antitoneOn h1 h2 hle
  rw [hR.psiOf_psiInv, hR.psiOf_psiInv] at hpsi
  linarith

/-- The range of $\Psi^{-1}$ is $(0, 1)$. -/
@[simp, grind =]
theorem range_psiInv (hR : IsSSCRegularizer R) :
    Set.range (psiInv R) = Set.Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact hR.psiInv_mem_Ioo y
  · intro hx
    exact ⟨psiOf R x, hR.psiInv_psiOf hx⟩

/-- $\Psi^{-1} : \mathbb{R} \to \mathbb{R}$ is continuous. -/
theorem continuous_psiInv (hR : IsSSCRegularizer R) :
    Continuous (psiInv R) := by
  have hneg : Continuous (fun y : ℝ => -psiInv R y) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    refine (hR.strictAnti_psiInv.neg.strictMonoOn Set.univ).continuousAt_of_image_mem_nhds
      Filter.univ_mem ?_
    rw [Set.image_univ]
    have hrange : Set.range (fun z : ℝ => -psiInv R z) = Set.Ioo (-1 : ℝ) 0 := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        have hw := hR.psiInv_mem_Ioo w
        exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
      · intro hz
        have hnz : -z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
        refine ⟨psiOf R (-z), ?_⟩
        change -psiInv R (psiOf R (-z)) = z
        rw [hR.psiInv_psiOf hnz, neg_neg]
    rw [hrange]
    have hy := hR.psiInv_mem_Ioo y
    exact isOpen_Ioo.mem_nhds ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa using hneg.neg

/-- $\Psi$ restricts to a homeomorphism between $(0, 1)$ and $\mathbb{R}$. -/
noncomputable def psiHomeomorph (hR : IsSSCRegularizer R) :
    Set.Ioo (0 : ℝ) 1 ≃ₜ ℝ where
  toFun x := psiOf R x.1
  invFun y := ⟨psiInv R y, hR.psiInv_mem_Ioo y⟩
  left_inv x := Subtype.ext (hR.psiInv_psiOf x.2)
  right_inv y := hR.psiOf_psiInv y
  continuous_toFun := hR.continuousOn_psiOf.comp_continuous continuous_subtype_val fun x => x.2
  continuous_invFun := hR.continuous_psiInv.subtype_mk _

@[simp, grind =]
theorem psiHomeomorph_apply (hR : IsSSCRegularizer R) (x : Set.Ioo (0 : ℝ) 1) :
    hR.psiHomeomorph x = psiOf R x.1 :=
  rfl

@[simp, grind =]
theorem psiHomeomorph_symm_coe (hR : IsSSCRegularizer R) (y : ℝ) :
    (hR.psiHomeomorph.symm y : ℝ) = psiInv R y :=
  rfl

theorem psiInv_eq_psiHomeomorph_symm (hR : IsSSCRegularizer R) (y : ℝ) :
    psiInv R y = (hR.psiHomeomorph.symm y).1 :=
  rfl

/-- Reflection symmetry of $\Psi^{-1}$: $\Psi^{-1}(-y) = 1 - \Psi^{-1}(y)$ for all
$y \in \mathbb{R}$. -/
theorem psiInv_neg (hR : IsSSCRegularizer R) (y : ℝ) :
    psiInv R (-y) = 1 - psiInv R y := by
  have h1 : 1 - psiInv R y ∈ Set.Ioo (0 : ℝ) 1 := one_sub_mem_Ioo (hR.psiInv_mem_Ioo y)
  have h2 : psiOf R (1 - psiInv R y) = -y := by
    rw [hR.psiOf_one_sub (hR.psiInv_mem_Ioo y), hR.psiOf_psiInv]
  rw [← h2, hR.psiInv_psiOf h1]

/-- At $y = 0$, $\Psi^{-1}(0) = 1/2$. -/
@[simp, grind =]
theorem psiInv_zero (hR : IsSSCRegularizer R) :
    psiInv R 0 = 1 / 2 := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  rw [← hR.psiOf_half, hR.psiInv_psiOf hhalf]

/-- Limit $\lim_{y \to +\infty} \Psi^{-1}(y) = 0$. -/
theorem tendsto_psiInv_atTop (hR : IsSSCRegularizer R) :
    Filter.Tendsto (psiInv R) Filter.atTop (nhds 0) := by
  refine tendsto_order.mpr ⟨fun l hl => ?_, fun u hu => ?_⟩
  · exact Filter.Eventually.of_forall fun y => lt_trans hl (hR.psiInv_mem_Ioo y).1
  · set u' := min u (1 / 2)
    have hu'_mem : u' ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min hu (by norm_num), lt_of_le_of_lt (min_le_right u (1 / 2)) (by norm_num)⟩
    filter_upwards [Filter.eventually_gt_atTop (psiOf R u')] with y hy
    calc
      psiInv R y < psiInv R (psiOf R u') := hR.strictAnti_psiInv hy
      _ = u' := hR.psiInv_psiOf hu'_mem
      _ ≤ u := min_le_left u (1 / 2)

/-- Limit $\lim_{y \to -\infty} \Psi^{-1}(y) = 1$. -/
theorem tendsto_psiInv_atBot (hR : IsSSCRegularizer R) :
    Filter.Tendsto (psiInv R) Filter.atBot (nhds 1) := by
  have hcomp : Filter.Tendsto (fun y : ℝ => 1 - psiInv R (-y)) Filter.atBot (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (hR.tendsto_psiInv_atTop.comp Filter.tendsto_neg_atBot_atTop)
  rw [sub_zero] at hcomp
  refine hcomp.congr fun y => ?_
  rw [hR.psiInv_neg, sub_sub_cancel]

end IsSSCRegularizer

/-! ### FoReL Dynamical Map $f_{a,b}$ and Lemma 3.2 -/

/-- The one-dimensional FoReL dynamical map $f_{a,b} : \mathbb{R} \to \mathbb{R}$ extended to
boundary values by $f_{a,b}(x) = 0$ for $x \le 0$, $f_{a,b}(x) = 1$ for $x \ge 1$, and
$f_{a,b}(x) = \Psi^{-1}(\Psi(x) + a(x - b))$ for $x \in (0, 1)$. -/
noncomputable def forelMap (R : ℝ × ℝ → ℝ) (a b x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if 1 ≤ x then 1 else psiInv R (psiOf R x + a * (x - b))

theorem forelMap_def (R : ℝ × ℝ → ℝ) (a b x : ℝ) :
    forelMap R a b x =
      if x ≤ 0 then 0 else if 1 ≤ x then 1 else psiInv R (psiOf R x + a * (x - b)) :=
  rfl

theorem forelMap_of_le_zero (R : ℝ × ℝ → ℝ) (a b : ℝ) {x : ℝ} (hx : x ≤ 0) :
    forelMap R a b x = 0 := by
  simp [forelMap, hx]

@[simp, grind =]
theorem forelMap_zero (R : ℝ × ℝ → ℝ) (a b : ℝ) :
    forelMap R a b 0 = 0 :=
  forelMap_of_le_zero R a b le_rfl

theorem forelMap_of_one_le (R : ℝ × ℝ → ℝ) (a b : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    forelMap R a b x = 1 := by
  have hnot : ¬x ≤ 0 := by linarith
  simp [forelMap, hnot, hx]

@[simp, grind =]
theorem forelMap_one (R : ℝ × ℝ → ℝ) (a b : ℝ) :
    forelMap R a b 1 = 1 :=
  forelMap_of_one_le R a b le_rfl

theorem forelMap_of_mem_Ioo (R : ℝ × ℝ → ℝ) (a b : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    forelMap R a b x = psiInv R (psiOf R x + a * (x - b)) := by
  have h1 : ¬x ≤ 0 := not_le.mpr hx.1
  have h2 : ¬1 ≤ x := not_le.mpr hx.2
  simp [forelMap, h1, h2]

/-- Reflection map $\varphi(x) = 1 - x$ on $[0, 1]$ exchanging the roles of the two strategies. -/
def flipMap (x : ℝ) : ℝ :=
  1 - x

theorem flipMap_def (x : ℝ) : flipMap x = 1 - x :=
  rfl

@[simp, grind =]
theorem flipMap_apply (x : ℝ) : flipMap x = 1 - x :=
  rfl

theorem flipMap_flipMap (x : ℝ) : flipMap (flipMap x) = x := by
  simp [flipMap]

namespace IsSSCRegularizer

variable {R : ℝ × ℝ → ℝ}

/-- `forelMap R a b` maps $(0, 1)$ into $(0, 1)$. -/
theorem forelMap_mem_Ioo (hR : IsSSCRegularizer R) (a b : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    forelMap R a b x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [forelMap_of_mem_Ioo R a b hx]
  exact hR.psiInv_mem_Ioo _

/-- `forelMap R a b` preserves the open interval $(0, 1)$. -/
theorem mapsTo_forelMap_Ioo (hR : IsSSCRegularizer R) (a b : ℝ) :
    Set.MapsTo (forelMap R a b) (Set.Ioo 0 1) (Set.Ioo 0 1) :=
  fun _ hx => hR.forelMap_mem_Ioo a b hx

/-- `forelMap R a b` preserves the closed unit interval $[0, 1]$. -/
theorem mapsTo_forelMap_Icc (hR : IsSSCRegularizer R) (a b : ℝ) :
    Set.MapsTo (forelMap R a b) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp
    · exact Set.Ioo_subset_Icc_self (hR.forelMap_mem_Ioo a b ⟨hx0, hx1⟩)

/-- In $\Psi$-coordinates, $\Psi(f_{a,b}(x)) = \Psi(x) + a(x - b)$ for all $x \in (0, 1)$. -/
@[simp, grind =]
theorem psiOf_forelMap (hR : IsSSCRegularizer R) (a b : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    psiOf R (forelMap R a b x) = psiOf R x + a * (x - b) := by
  rw [forelMap_of_mem_Ioo R a b hx, hR.psiOf_psiInv]

/-- `forelMap R a b` is continuous on $\mathbb{R}$. -/
theorem continuous_forelMap (hR : IsSSCRegularizer R) (a b : ℝ) :
    Continuous (forelMap R a b) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  rcases lt_trichotomy x₀ 0 with hx0 | rfl | hx0
  · have heq : forelMap R a b =ᶠ[nhds x₀] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx0] with x (hx : x < 0)
      exact forelMap_of_le_zero R a b hx.le
    exact continuousAt_const.congr heq.symm
  · refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun x (hx : x ≤ 0) => ?_) ?_
      · exact forelMap_of_le_zero R a b hx
      · exact forelMap_zero R a b
    · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, forelMap_zero]
      have h_inner : Filter.Tendsto (fun x : ℝ => psiOf R x + a * (x - b))
          (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
        have hlin : Filter.Tendsto (fun x : ℝ => a * (x - b))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (a * (0 - b))) :=
          ((continuous_const.mul
            (continuous_id.sub continuous_const)).continuousAt).tendsto.mono_left
            nhdsWithin_le_nhds
        exact hR.tendsto_psiOf_zero.atTop_add hlin
      have h_comp : Filter.Tendsto (fun x : ℝ => psiInv R (psiOf R x + a * (x - b)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        hR.tendsto_psiInv_atTop.comp h_inner
      have heq : (fun x : ℝ => psiInv R (psiOf R x + a * (x - b))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          forelMap R a b := by
        have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          Filter.inter_mem self_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds zero_lt_one))
        filter_upwards [hIoo] with x hx
        exact (forelMap_of_mem_Ioo R a b hx).symm
      exact h_comp.congr' heq
  · rcases lt_trichotomy x₀ 1 with hx1 | rfl | hx1
    · have hx_mem : x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hcont_inner : ContinuousAt (fun x : ℝ => psiOf R x + a * (x - b)) x₀ :=
        (hR.differentiableAt_psiOf hx_mem).continuousAt.add
          (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
      have hcont_comp : ContinuousAt
          (fun x : ℝ => psiInv R (psiOf R x + a * (x - b))) x₀ :=
        hR.continuous_psiInv.continuousAt.comp hcont_inner
      have heq : (fun x : ℝ => psiInv R (psiOf R x + a * (x - b))) =ᶠ[nhds x₀]
          forelMap R a b := by
        filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with x hx
        exact (forelMap_of_mem_Ioo R a b hx).symm
      exact hcont_comp.congr heq
    · refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
      · rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, forelMap_one]
        have h_inner : Filter.Tendsto (fun x : ℝ => psiOf R x + a * (x - b))
            (nhdsWithin 1 (Set.Iio 1)) Filter.atBot := by
          have hlin : Filter.Tendsto (fun x : ℝ => a * (x - b))
               (nhdsWithin 1 (Set.Iio 1)) (nhds (a * (1 - b))) :=
            ((continuous_const.mul
              (continuous_id.sub continuous_const)).continuousAt).tendsto.mono_left
              nhdsWithin_le_nhds
          exact hR.tendsto_psiOf_one.atBot_add hlin
        have h_comp : Filter.Tendsto (fun x : ℝ => psiInv R (psiOf R x + a * (x - b)))
            (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
          hR.tendsto_psiInv_atBot.comp h_inner
        have heq : (fun x : ℝ => psiInv R (psiOf R x + a * (x - b))) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
            forelMap R a b := by
          have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
            Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds zero_lt_one))
              self_mem_nhdsWithin
          filter_upwards [hIoo] with x hx
          exact (forelMap_of_mem_Ioo R a b hx).symm
        exact h_comp.congr' heq
      · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun x (hx : 1 ≤ x) => ?_) ?_
        · exact forelMap_of_one_le R a b hx
        · exact forelMap_one R a b
    · have heq : forelMap R a b =ᶠ[nhds x₀] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx1] with x (hx : 1 < x)
        exact forelMap_of_one_le R a b hx.le
      exact continuousAt_const.congr heq.symm

/-- `forelMap R a b` is continuous on $[0, 1]$. -/
theorem continuousOn_forelMap (hR : IsSSCRegularizer R) (a b : ℝ) :
    ContinuousOn (forelMap R a b) (Set.Icc 0 1) :=
  (hR.continuous_forelMap a b).continuousOn

/-- For $a > 0$ and $x \in (0, 1)$, $f_{a,b}(x) > x \iff x < b$. -/
theorem lt_forelMap_iff (hR : IsSSCRegularizer R) {a b x : ℝ} (ha : 0 < a)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x < forelMap R a b x ↔ x < b := by
  have hfx : forelMap R a b x ∈ Set.Ioo (0 : ℝ) 1 := hR.forelMap_mem_Ioo a b hx
  rw [← hR.strictAntiOn_psiOf.lt_iff_gt hfx hx, hR.psiOf_forelMap a b hx]
  constructor
  · intro h
    have h1 : a * (x - b) < 0 := by linarith
    have h2 : x - b < 0 := neg_of_mul_neg_right h1 ha.le
    linarith
  · intro h
    have h1 : a * (x - b) < 0 := mul_neg_of_pos_of_neg ha (sub_neg.mpr h)
    linarith

/-- For $a > 0$ and $x \in (0, 1)$, $f_{a,b}(x) < x \iff x > b$. -/
theorem forelMap_lt_iff (hR : IsSSCRegularizer R) {a b x : ℝ} (ha : 0 < a)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    forelMap R a b x < x ↔ b < x := by
  have hfx : forelMap R a b x ∈ Set.Ioo (0 : ℝ) 1 := hR.forelMap_mem_Ioo a b hx
  rw [← hR.strictAntiOn_psiOf.lt_iff_gt hx hfx, hR.psiOf_forelMap a b hx]
  constructor
  · intro h
    have h1 : 0 < a * (x - b) := by linarith
    have h2 : 0 < x - b := pos_of_mul_pos_right h1 ha.le
    linarith
  · intro h
    have h1 : 0 < a * (x - b) := mul_pos ha (sub_pos.mpr h)
    linarith

/-- For $a > 0$ and $x \in (0, 1)$, $f_{a,b}(x) = x \iff x = b$. -/
theorem forelMap_eq_self_iff (hR : IsSSCRegularizer R) {a b x : ℝ} (ha : 0 < a)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    forelMap R a b x = x ↔ x = b := by
  constructor
  · intro h
    rcases lt_trichotomy x b with hlt | rfl | hgt
    · have := (hR.lt_forelMap_iff ha hx).mpr hlt
      linarith
    · rfl
    · have := (hR.forelMap_lt_iff ha hx).mpr hgt
      linarith
  · rintro rfl
    rw [forelMap_of_mem_Ioo R a x hx, sub_self, mul_zero, add_zero, hR.psiInv_psiOf hx]

/-- The Nash equilibrium $b \in (0, 1)$ is a fixed point of $f_{a,b}$. -/
theorem forelMap_self (hR : IsSSCRegularizer R) (a : ℝ) {b : ℝ}
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    forelMap R a b b = b := by
  rw [forelMap_of_mem_Ioo R a b hb, sub_self, mul_zero, add_zero, hR.psiInv_psiOf hb]

/-- For $a > 0$ and $b \in (0, 1)$, the fixed points of $f_{a,b}$ in $[0, 1]$ are $\{0, b, 1\}$. -/
theorem fixedPoints_forelMap_inter_Icc (hR : IsSSCRegularizer R) {a b : ℝ} (ha : 0 < a)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    Function.fixedPoints (forelMap R a b) ∩ Set.Icc 0 1 = {0, b, 1} := by
  ext x
  simp only [Set.mem_inter_iff, Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_Icc,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hfix, hx0, hx1⟩
    rcases eq_or_lt_of_le hx0 with rfl | hx0'
    · left; rfl
    · rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · right; right; rfl
      · right; left
        exact (hR.forelMap_eq_self_iff ha ⟨hx0', hx1'⟩).mp hfix
  · rintro (rfl | rfl | rfl)
    · exact ⟨forelMap_zero R a b, le_rfl, zero_le_one⟩
    · exact ⟨hR.forelMap_self a hb, hb.1.le, hb.2.le⟩
    · exact ⟨forelMap_one R a b, zero_le_one, le_rfl⟩

/-- Reflection conjugacy on $(0, 1)$: $\varphi(f_{a,b}(x)) = f_{a,1-b}(\varphi(x))$ where
$\varphi(x) = 1 - x$. -/
theorem flipMap_comp_forelMap_Ioo (hR : IsSSCRegularizer R) (a b : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    flipMap (forelMap R a b x) = forelMap R a (1 - b) (flipMap x) := by
  have h1x : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := one_sub_mem_Ioo hx
  simp only [flipMap_apply, forelMap_of_mem_Ioo R a b hx, forelMap_of_mem_Ioo R a (1 - b) h1x]
  rw [← hR.psiInv_neg, hR.psiOf_one_sub hx]
  congr 1
  ring

/-- Reflection conjugacy on all of $\mathbb{R}$:
$\varphi \circ f_{a,b} = f_{a,1-b} \circ \varphi$. -/
theorem flipMap_comp_forelMap (hR : IsSSCRegularizer R) (a b : ℝ) :
    flipMap ∘ forelMap R a b = forelMap R a (1 - b) ∘ flipMap := by
  ext x
  simp only [Function.comp_apply]
  by_cases hx0 : x ≤ 0
  · have h1x : 1 ≤ 1 - x := by linarith
    simp [flipMap_apply, forelMap_of_le_zero R a b hx0, forelMap_of_one_le R a (1 - b) h1x]
  · by_cases hx1 : 1 ≤ x
    · have h1x : 1 - x ≤ 0 := by linarith
      simp [flipMap_apply, forelMap_of_one_le R a b hx1, forelMap_of_le_zero R a (1 - b) h1x]
    · exact hR.flipMap_comp_forelMap_Ioo a b ⟨not_le.mp hx0, not_le.mp hx1⟩

/-- Every iterate of `forelMap R a b` starting in $(0, 1)$ stays in $(0, 1)$. -/
theorem iterate_forelMap_mem_Ioo (hR : IsSSCRegularizer R) (a b : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (forelMap R a b)^[n] x ∈ Set.Ioo (0 : ℝ) 1 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hR.forelMap_mem_Ioo a b ih

/-- For every $a > 0$ and $b \in (0, 1)$, there exists $\delta \in (0, 1/2)$ such that the closed
subinterval $[\delta, 1 - \delta] \subset (0, 1)$ is invariant under $f_{a,b}$ and globally
absorbing on $(0, 1)$ (every orbit starting in $(0, 1)$ eventually enters and remains in
$[\delta, 1 - \delta]$). -/
theorem exists_absorbing_invariant_Icc (hR : IsSSCRegularizer R) {a b : ℝ} (ha : 0 < a)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Set.MapsTo (forelMap R a b) (Set.Icc δ (1 - δ)) (Set.Icc δ (1 - δ)) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∃ N : ℕ, ∀ n ≥ N,
        (forelMap R a b)^[n] x ∈ Set.Icc δ (1 - δ) := by
  set δ₁ := min (b / 2) ((1 - b) / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (by linarith [hb.1]) (by linarith [hb.2])
  have hδ₁_le_b : δ₁ ≤ b / 2 := min_le_left _ _
  have hδ₁_le_1b : δ₁ ≤ (1 - b) / 2 := min_le_right _ _
  have hδ₁_lt_half : δ₁ < 1 / 2 := by linarith [hb.1, hb.2]
  have hδ₁_Ioo : δ₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ₁_pos, by linarith⟩
  set M₁ := psiOf R δ₁
  have hM₁_pos : 0 < M₁ := by
    rw [← hR.psiOf_half]
    exact hR.strictAntiOn_psiOf hδ₁_Ioo ⟨by norm_num, by norm_num⟩ hδ₁_lt_half
  set M := M₁ + a
  have hM_gt_M₁ : M₁ < M := lt_add_of_pos_right M₁ ha
  have hM_pos : 0 < M := lt_trans hM₁_pos hM_gt_M₁
  set δ := psiInv R M
  have hδ_Ioo : δ ∈ Set.Ioo (0 : ℝ) 1 := hR.psiInv_mem_Ioo M
  have hδ_lt_δ₁ : δ < δ₁ := by
    have := hR.strictAnti_psiInv hM_gt_M₁
    rwa [hR.psiInv_psiOf hδ₁_Ioo] at this
  have hδ_lt_half : δ < 1 / 2 := lt_trans hδ_lt_δ₁ hδ₁_lt_half
  have hpsi_δ : psiOf R δ = M := hR.psiOf_psiInv M
  have hpsi_1δ : psiOf R (1 - δ) = -M := by
    rw [hR.psiOf_one_sub hδ_Ioo, hpsi_δ]
  have h1δ_Ioo : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := one_sub_mem_Ioo hδ_Ioo
  have h_mem_Icc_iff : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      z ∈ Set.Icc δ (1 - δ) ↔ -M ≤ psiOf R z ∧ psiOf R z ≤ M := by
    intro z hz
    rw [Set.mem_Icc, ← hR.strictAntiOn_psiOf.le_iff_ge hz hδ_Ioo,
      ← hR.strictAntiOn_psiOf.le_iff_ge h1δ_Ioo hz, hpsi_δ, hpsi_1δ, and_comm]
  have h_left_step : ∀ z ∈ Set.Ioo (0 : ℝ) δ₁,
      -M ≤ psiOf R (forelMap R a b z) ∧
        psiOf R (forelMap R a b z) ≤ psiOf R z - a * b / 2 := by
    intro z hz
    have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hz.1, lt_trans hz.2 hδ₁_Ioo.2⟩
    have hpsi_gt : M₁ < psiOf R z := hR.strictAntiOn_psiOf hz_Ioo hδ₁_Ioo hz.2
    rw [hR.psiOf_forelMap a b hz_Ioo]
    have hzb_low : -a < a * (z - b) := by
      have : -1 < z - b := by linarith [hz.1, hb.2]
      nlinarith
    have hzb_high : a * (z - b) ≤ -(a * b / 2) := by
      have : z - b ≤ -b / 2 := by linarith [hz.2, hδ₁_le_b]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  have h_right_step : ∀ z ∈ Set.Ioo (1 - δ₁) 1,
      psiOf R z + a * (1 - b) / 2 ≤ psiOf R (forelMap R a b z) ∧
        psiOf R (forelMap R a b z) ≤ M := by
    intro z hz
    have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ₁_Ioo.2, hz.1], hz.2⟩
    have h1δ₁_Ioo : 1 - δ₁ ∈ Set.Ioo (0 : ℝ) 1 := one_sub_mem_Ioo hδ₁_Ioo
    have hpsi_lt : psiOf R z < -M₁ := by
      have := hR.strictAntiOn_psiOf h1δ₁_Ioo hz_Ioo hz.1
      rwa [hR.psiOf_one_sub hδ₁_Ioo] at this
    rw [hR.psiOf_forelMap a b hz_Ioo]
    have hzb_low : a * (1 - b) / 2 ≤ a * (z - b) := by
      have : (1 - b) / 2 ≤ z - b := by linarith [hz.1, hδ₁_le_1b]
      nlinarith
    have hzb_high : a * (z - b) < a := by
      have : z - b < 1 := by linarith [hz.2, hb.1]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  have h_inv : Set.MapsTo (forelMap R a b) (Set.Icc δ (1 - δ)) (Set.Icc δ (1 - δ)) := by
    intro z hz
    have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le hδ_Ioo.1 hz.1, lt_of_le_of_lt hz.2 h1δ_Ioo.2⟩
    have hfz_Ioo : forelMap R a b z ∈ Set.Ioo (0 : ℝ) 1 := hR.forelMap_mem_Ioo a b hz_Ioo
    rw [h_mem_Icc_iff _ hfz_Ioo]
    have hz_psi := (h_mem_Icc_iff z hz_Ioo).mp hz
    by_cases h1 : z < δ₁
    · have hstep := h_left_step z ⟨hz_Ioo.1, h1⟩
      have hab_pos : 0 < a * b / 2 := by
        have := hb.1
        positivity
      exact ⟨hstep.1, by linarith [hstep.2, hz_psi.2]⟩
    · by_cases h2 : 1 - δ₁ < z
      · have hstep := h_right_step z ⟨h2, hz_Ioo.2⟩
        have ha1b_pos : 0 < a * (1 - b) / 2 := by
          have : 0 < 1 - b := sub_pos.mpr hb.2
          positivity
        exact ⟨by linarith [hstep.1, hz_psi.1], hstep.2⟩
      · have hz_mid : z ∈ Set.Icc δ₁ (1 - δ₁) := ⟨not_lt.mp h1, not_lt.mp h2⟩
        have hpsi_low : -M₁ ≤ psiOf R z := by
          rw [← hR.psiOf_one_sub hδ₁_Ioo]
          exact hR.strictAntiOn_psiOf.antitoneOn hz_Ioo (one_sub_mem_Ioo hδ₁_Ioo) hz_mid.2
        have hpsi_high : psiOf R z ≤ M₁ :=
          hR.strictAntiOn_psiOf.antitoneOn hδ₁_Ioo hz_Ioo hz_mid.1
        rw [hR.psiOf_forelMap a b hz_Ioo]
        have hzb1 : -a < a * (z - b) := by
          have : -1 < z - b := by linarith [hz_Ioo.1, hb.2]
          nlinarith
        have hzb2 : a * (z - b) < a := by
          have : z - b < 1 := by linarith [hz_Ioo.2, hb.1]
          nlinarith
        exact ⟨by linarith, by linarith⟩
  have h_stay : ∀ z, ∀ k : ℕ, z ∈ Set.Icc δ (1 - δ) →
      (forelMap R a b)^[k] z ∈ Set.Icc δ (1 - δ) := by
    intro z k hz
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact h_inv ih
  refine ⟨δ, ⟨hδ_Ioo.1, hδ_lt_half⟩, h_inv, ?_⟩
  intro x hx
  suffices h_hit : ∃ N : ℕ, (forelMap R a b)^[N] x ∈ Set.Icc δ (1 - δ) by
    rcases h_hit with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [← Nat.sub_add_cancel hn, Function.iterate_add_apply]
    exact h_stay _ (n - N) hN
  by_contra! h_never
  have h_out : ∀ k : ℕ,
      psiOf R ((forelMap R a b)^[k] x) < -M ∨ M < psiOf R ((forelMap R a b)^[k] x) := by
    intro k
    have hxk := hR.iterate_forelMap_mem_Ioo a b hx k
    have hnot := mt (h_mem_Icc_iff _ hxk).mpr (h_never k)
    push Not at hnot
    by_cases hlt : psiOf R ((forelMap R a b)^[k] x) < -M
    · exact Or.inl hlt
    · exact Or.inr (hnot (not_lt.mp hlt))
  rcases h_out 0 with h0_neg | h0_pos
  · have h_ind : ∀ k : ℕ,
        psiOf R ((forelMap R a b)^[k] x) < -M ∧
          psiOf R x + k * (a * (1 - b) / 2) ≤ psiOf R ((forelMap R a b)^[k] x) := by
      intro k
      induction k with
      | zero =>
        simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, add_zero]
        exact ⟨h0_neg, le_rfl⟩
      | succ k ih =>
        have hxk_Ioo := hR.iterate_forelMap_mem_Ioo a b hx k
        have hxk_gt : 1 - δ₁ < (forelMap R a b)^[k] x := by
          have h1 : psiOf R ((forelMap R a b)^[k] x) < psiOf R (1 - δ₁) := by
            rw [hR.psiOf_one_sub hδ₁_Ioo]
            linarith [ih.1, ha]
          exact (hR.strictAntiOn_psiOf.lt_iff_gt hxk_Ioo (one_sub_mem_Ioo hδ₁_Ioo)).mp h1
        have hstep := h_right_step _ ⟨hxk_gt, hxk_Ioo.2⟩
        rw [← Function.iterate_succ_apply' (forelMap R a b) k x] at hstep
        have hnext_neg : psiOf R ((forelMap R a b)^[k + 1] x) < -M :=
          (h_out (k + 1)).resolve_right (not_lt.mpr hstep.2)
        refine ⟨hnext_neg, ?_⟩
        push_cast
        linarith [ih.2, hstep.1]
    have hstep_pos : 0 < a * (1 - b) / 2 := by
      have : 0 < 1 - b := sub_pos.mpr hb.2
      positivity
    obtain ⟨N, hN⟩ := exists_nat_gt ((-M - psiOf R x) / (a * (1 - b) / 2))
    have hN' : -M - psiOf R x < N * (a * (1 - b) / 2) :=
      (div_lt_iff₀ hstep_pos).mp hN
    have h1 := (h_ind N).1
    have h2 := (h_ind N).2
    linarith
  · have h_ind : ∀ k : ℕ,
        M < psiOf R ((forelMap R a b)^[k] x) ∧
          psiOf R ((forelMap R a b)^[k] x) ≤ psiOf R x - k * (a * b / 2) := by
      intro k
      induction k with
      | zero =>
        simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, sub_zero]
        exact ⟨h0_pos, le_rfl⟩
      | succ k ih =>
        have hxk_Ioo := hR.iterate_forelMap_mem_Ioo a b hx k
        have hxk_lt : (forelMap R a b)^[k] x < δ₁ := by
          have h1 : psiOf R δ₁ < psiOf R ((forelMap R a b)^[k] x) := by
            linarith [ih.1, ha]
          exact (hR.strictAntiOn_psiOf.lt_iff_gt hδ₁_Ioo hxk_Ioo).mp h1
        have hstep := h_left_step _ ⟨hxk_Ioo.1, hxk_lt⟩
        rw [← Function.iterate_succ_apply' (forelMap R a b) k x] at hstep
        have hnext_pos : M < psiOf R ((forelMap R a b)^[k + 1] x) :=
          (h_out (k + 1)).resolve_left (not_lt.mpr hstep.1)
        refine ⟨hnext_pos, ?_⟩
        push_cast
        linarith [ih.2, hstep.2]
    have hstep_pos : 0 < a * b / 2 := by
      have : 0 < b := hb.1
      positivity
    obtain ⟨N, hN⟩ := exists_nat_gt ((psiOf R x - M) / (a * b / 2))
    have hN' : psiOf R x - M < N * (a * b / 2) :=
      (div_lt_iff₀ hstep_pos).mp hN
    have h1 := (h_ind N).1
    have h2 := (h_ind N).2
    linarith

/-! ### Cumulative Orbit Iteration Formula and Fixed-Point Derivative Stability -/

/-- Cumulative orbit formula in $\Psi$-coordinates:
$\Psi(f_{a,b}^n(x_0)) = \Psi(x_0) + a \sum_{k=0}^{n-1} (f_{a,b}^k(x_0) - b)$. -/
theorem psiOf_iterate_forelMap (hR : IsSSCRegularizer R) (a b : ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    psiOf R ((forelMap R a b)^[n] x₀) =
      psiOf R x₀ + a * ∑ k ∈ Finset.range n, ((forelMap R a b)^[k] x₀ - b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      hR.psiOf_forelMap a b (hR.iterate_forelMap_mem_Ioo a b hx₀ n), ih, Finset.sum_range_succ]
    ring

/-- Cumulative orbit iteration formula:
$f_{a,b}^n(x_0) = \Psi^{-1}\left(\Psi(x_0) + a \sum_{k=0}^{n-1} (f_{a,b}^k(x_0) - b)\right)$
for all $x_0 \in (0, 1)$ and $n \in \mathbb{N}$. -/
theorem iterate_forelMap_eq (hR : IsSSCRegularizer R) (a b : ℝ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (forelMap R a b)^[n] x₀ =
      psiInv R (psiOf R x₀ + a * ∑ k ∈ Finset.range n, ((forelMap R a b)^[k] x₀ - b)) := by
  rw [← hR.psiOf_iterate_forelMap a b hx₀ n,
    hR.psiInv_psiOf (hR.iterate_forelMap_mem_Ioo a b hx₀ n)]

/-- Inverse function derivative formula for $\Psi^{-1}$:
$(\Psi^{-1})'(y) = (\Psi'(\Psi^{-1}(y)))^{-1}$. -/
theorem hasDerivAt_psiInv (hR : IsSSCRegularizer R) (y : ℝ) :
    HasDerivAt (psiInv R) (deriv (psiOf R) (psiInv R y))⁻¹ y :=
  HasDerivAt.of_local_left_inverse
    hR.continuous_psiInv.continuousAt
    (hR.differentiableAt_psiOf (hR.psiInv_mem_Ioo y)).hasDerivAt
    (ne_of_lt (hR.deriv_psiOf_neg (hR.psiInv_mem_Ioo y)))
    (Filter.Eventually.of_forall hR.psiOf_psiInv)

/-- Explicit formula for `deriv (psiInv R) y`. -/
@[simp, grind =]
theorem deriv_psiInv (hR : IsSSCRegularizer R) (y : ℝ) :
    deriv (psiInv R) y = (deriv (psiOf R) (psiInv R y))⁻¹ :=
  (hR.hasDerivAt_psiInv y).deriv

/-- Derivative of the FoReL map $f_{a,b}$ at any point $x \in (0, 1)$:
$f_{a,b}'(x) = \frac{\Psi'(x) + a}{\Psi'(f_{a,b}(x))}$. -/
theorem hasDerivAt_forelMap (hR : IsSSCRegularizer R) (a b : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (forelMap R a b)
      ((deriv (psiOf R) x + a) / deriv (psiOf R) (forelMap R a b x)) x := by
  have hlin : HasDerivAt (fun z : ℝ => a * (z - b)) a x := by
    simpa using ((hasDerivAt_id x).sub_const b).const_mul a
  have hinner : HasDerivAt (fun z : ℝ => psiOf R z + a * (z - b))
      (deriv (psiOf R) x + a) x :=
    (hR.differentiableAt_psiOf hx).hasDerivAt.add hlin
  have hcomp : HasDerivAt (fun z : ℝ => psiInv R (psiOf R z + a * (z - b)))
      ((deriv (psiOf R) (psiInv R (psiOf R x + a * (x - b))))⁻¹ * (deriv (psiOf R) x + a)) x :=
    (hR.hasDerivAt_psiInv (psiOf R x + a * (x - b))).comp x hinner
  have heq : (fun z : ℝ => psiInv R (psiOf R z + a * (z - b))) =ᶠ[nhds x] forelMap R a b := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact (forelMap_of_mem_Ioo R a b hz).symm
  have hforel := heq.hasDerivAt_iff.mp hcomp
  convert hforel using 1
  rw [forelMap_of_mem_Ioo R a b hx, div_eq_inv_mul]

/-- Explicit derivative formula for $f_{a,b}'(x)$ on $(0, 1)$. -/
theorem deriv_forelMap (hR : IsSSCRegularizer R) (a b : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (forelMap R a b) x =
      (deriv (psiOf R) x + a) / deriv (psiOf R) (forelMap R a b x) :=
  (hR.hasDerivAt_forelMap a b hx).deriv

/-- Derivative of $f_{a,b}$ at the Nash equilibrium fixed point $x = b$:
$f_{a,b}'(b) = \frac{\Psi'(b) + a}{\Psi'(b)}$. -/
theorem deriv_forelMap_self (hR : IsSSCRegularizer R) (a : ℝ) {b : ℝ}
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (forelMap R a b) b = (deriv (psiOf R) b + a) / deriv (psiOf R) b := by
  rw [hR.deriv_forelMap a b hb, hR.forelMap_self a hb]

/-- Linearized stability criterion at the Nash equilibrium $b \in (0, 1)$:
$|f_{a,b}'(b)| < 1 \iff a \in (0, -2\Psi'(b))$. -/
theorem abs_deriv_forelMap_self_lt_one_iff (hR : IsSSCRegularizer R) {a b : ℝ}
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv (forelMap R a b) b| < 1 ↔ a ∈ Set.Ioo 0 (-2 * deriv (psiOf R) b) := by
  have hneg : deriv (psiOf R) b < 0 := hR.deriv_psiOf_neg hb
  have hpos : 0 < -deriv (psiOf R) b := neg_pos.mpr hneg
  rw [hR.deriv_forelMap_self a hb, abs_div, abs_of_neg hneg, div_lt_one hpos, abs_lt, Set.mem_Ioo]
  constructor <;> intro h <;> constructor <;> linarith

end IsSSCRegularizer

end Papers.arxiv_2102_07974
