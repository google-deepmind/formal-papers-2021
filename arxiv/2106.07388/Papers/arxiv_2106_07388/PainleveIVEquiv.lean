/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Błaszak, "Nonhomogeneous Dispersive
   Water Waves and Painlev\'{e} equations", arXiv:2106.07388 (v2),
   https://arxiv.org/abs/2106.07388, DOI: https://doi.org/10.46298/ocnmp.7602. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.PainleveEquations
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2106_07388.Deformations

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equivalence Between Stationary Deformed DWW `(2.12b)` and Painlevé IV `(1.3)`

Formalization of the second stationary-flow reduction in `main.tex`
(lines 347–392 of `arXiv:2106.07388v2`):

1. Setting $\gamma(x) = v(x) + 2x$, multiplying the first stationary equation by $\gamma$ yields
   the integrating-factor identity
   $$\gamma \left(\frac{1}{4}\partial_x^3 + \frac{1}{2} u \partial_x +
       \frac{1}{2}\partial_x u\right) \gamma =
     \frac{1}{4}\left(\gamma \gamma_{xx} - \frac{1}{2}\gamma_x^2 + 2 u \gamma^2\right)_x.$$
2. Integrating both stationary equations on a preconnected open set `X ⊆ ℝ` where $\gamma$ is
   nowhere vanishing produces integration constants $c, \beta_0 \in \mathbb{R}$ satisfying
   $$0 = \gamma \gamma_{xx} - \frac{1}{2}\gamma_x^2 + 2 u \gamma^2 - \beta_0, \qquad
     0 = u + \frac{3}{4} v^2 + x v - c.$$
3. Eliminating $u$ yields the single second-order ODE
   $$\gamma \gamma_{xx} = \frac{1}{2}\gamma_x^2 + \frac{3}{2}\gamma^4 - 4 x \gamma^3 +
     2(x^2 - c)\gamma^2 + \beta_0.$$
4. Applying the rescaling $\gamma(x) = -q(\tau)$, $x = \tau$, $\alpha = c$, and $\beta = \beta_0$
   establishes the two-way equivalence with the canonical fourth Painlevé equation
   $q q_{\tau\tau} = \frac{1}{2} q_\tau^2 + \frac{3}{2} q^4 + 4\tau q^3 + 2(\tau^2 - \alpha)q^2 +
   \beta$ (`ODE.IsPainleveIVOn` / `ODE.IsPainleveIV`).
5. Explicit witnesses: degenerate branch $\gamma \equiv 0$ ($v(x) = -2x$, $u(x) = -x^2 + c$),
   linear Painlevé IV witness $q(\tau) = -2\tau$ on $(0, \infty)$, and rational witness
   $q(\tau) = -2\tau - \tau^{-1}$ on $(0, \infty)$.

## Main declarations

- `Papers.arxiv_2106_07388.stationaryDWW2_integratingFactor_identity`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW2On_degenerate_branch`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW2On_iff_firstIntegrals`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW2On_iff_reducedODE`
- `Papers.arxiv_2106_07388.reducedODE_dww2_iff_isPainleveIVOn`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW2On_iff_exists_painleveIV`
- `Papers.arxiv_2106_07388.stationaryDWW2_of_isPainleveIVOn`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW2On_linear_witness`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW2On_rational_witness`

## Source correspondence

- `main.tex`, lines 347–392 (`arXiv:2106.07388v2`).

## Formalization Notes

- In `main.tex` line 372, multiplying `γ` against `((1/4) ∂_x^3 + (1/2) u ∂_x + (1/2) ∂_x u) γ`
  gives `(1/4) (γ γ_{xx} - (1/2) γ_x^2 + 2 u γ^2)_x` rather than the printed
  `(γ γ_{xx} - (1/2) γ_x^2 + u γ^2)_x` (which drops the overall factor `1/4` and halves the
  `u γ^2` term). Consequently, integrating and eliminating `u` yields
  `γ γ_{xx} = (1/2) γ_x^2 + (3/2) γ^4 - 4 x γ^3 + 2(x^2 - c) γ^2 + β`, which transforms into
  `P_{IV}` `(1.3)` simply via `γ = -q, x = τ, c = α` (whereas the rescaling
  `γ = -2^(1/4) q, x = 2^(1/4) τ, 2^(-1/2) c = α` in line 388 was chosen to compensate for the
  halved `u γ^2` term in line 372). See `README.md#formalization-notes` and
  `Papers.arxiv_2106_07388.Errata`.
-/

public section

namespace Papers.arxiv_2106_07388

open Filter ODE Set
open scoped ContDiff Topology

private lemma hasDerivAt_add_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x :=
  hf.fun_add hg

private lemma hasDerivAt_sub_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x :=
  hf.fun_sub hg

private lemma hasDerivAt_mul_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x :=
  hf.fun_mul hg

/-! ### 1. Integrating-Factor Identity and Degenerate Branch $\gamma \equiv 0$ -/

/-- Exact integrating-factor identity behind `main.tex` line 372: for $u \in C^1(X)$ and
$\gamma \in C^3(X)$ on an open set `X`,
$$\gamma \cdot (\pi_1(u) (\gamma, g_2))_1 =
  \frac{1}{4} \partial_x \left(\gamma \gamma_{xx} - \frac{1}{2}\gamma_x^2 +
    2 u \gamma^2\right).$$ -/
theorem stationaryDWW2_integratingFactor_identity {u γ g₂ : ℝ → ℝ} {X : Set ℝ}
    (hX : IsOpen X) (hu : ContDiffOn ℝ 1 u X) (hγ : ContDiffOn ℝ 3 γ X) {x : ℝ} (hx : x ∈ X) :
    γ x * (pi1 u (γ, g₂)).1 x =
      (1 / 4 : ℝ) * deriv (fun y ↦ γ y * deriv (deriv γ) y -
        (1 / 2 : ℝ) * deriv γ y ^ 2 + 2 * u y * γ y ^ 2) x := by
  have hγ1 : ContDiffOn ℝ 1 γ X := hγ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hdγ2 : ContDiffOn ℝ 2 (deriv γ) X := hγ.deriv_of_isOpen (m := 2) hX (by norm_num)
  have hdγ1 : ContDiffOn ℝ 1 (deriv γ) X := hdγ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hd2γ1 : ContDiffOn ℝ 1 (deriv (deriv γ)) X :=
    hdγ2.deriv_of_isOpen (m := 1) hX (by norm_num)
  have hux : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hγx : DifferentiableAt ℝ γ x :=
    (hγ1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hdγx : DifferentiableAt ℝ (deriv γ) x :=
    (hdγ1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2γx : DifferentiableAt ℝ (deriv (deriv γ)) x :=
    (hd2γ1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hduγ : deriv (fun y ↦ u y * γ y) x = deriv u x * γ x + u x * deriv γ x :=
    (hasDerivAt_mul_fun hux.hasDerivAt hγx.hasDerivAt).deriv
  have t1 := hasDerivAt_mul_fun hγx.hasDerivAt hd2γx.hasDerivAt
  have t2 := (hasDerivAt_mul_fun hdγx.hasDerivAt hdγx.hasDerivAt).const_mul (1 / 2 : ℝ)
  have t3 := hasDerivAt_mul_fun (hux.hasDerivAt.const_mul 2)
    (hasDerivAt_mul_fun hγx.hasDerivAt hγx.hasDerivAt)
  have hsq : (fun y ↦ γ y * deriv (deriv γ) y -
      (1 / 2 : ℝ) * deriv γ y ^ 2 + 2 * u y * γ y ^ 2) =
      fun y ↦ γ y * deriv (deriv γ) y -
        (1 / 2 : ℝ) * (deriv γ y * deriv γ y) + (2 * u y) * (γ y * γ y) := by
    ext y; ring
  have hrhs := (hasDerivAt_add_fun (hasDerivAt_sub_fun t1 t2) t3).deriv
  rw [pi1_fst_apply, hduγ, hsq, hrhs]
  dsimp only
  ring

/-- Degenerate branch $\gamma(x) = v(x) + 2x \equiv 0$: for every constant $c \in \mathbb{R}$,
$v(x) = -2x$ and $u(x) = -x^2 + c$ satisfy `IsStationaryDeformedDWW2On` globally on any open set
`X ⊆ ℝ`. -/
theorem isStationaryDeformedDWW2On_degenerate_branch (c : ℝ) {X : Set ℝ} (hX : IsOpen X) :
    IsStationaryDeformedDWW2On (fun x ↦ -x ^ 2 + c) (fun x ↦ -2 * x) X := by
  rw [isStationaryDeformedDWW2On_iff_pi1]
  have hu : ContDiffOn ℝ 1 (fun x : ℝ ↦ -x ^ 2 + c) X :=
    ((contDiffOn_id.pow 2).neg).add contDiffOn_const
  have hv : ContDiffOn ℝ 3 (fun x : ℝ ↦ -2 * x) X :=
    contDiffOn_const.mul contDiffOn_id
  refine ⟨hX, hu, hv, fun x _ ↦ ?_⟩
  have hg1 : (fun y : ℝ ↦ -2 * y + 2 * y) = fun _ ↦ 0 := by ext y; ring
  have hg2 : (fun y : ℝ ↦ (-y ^ 2 + c) + (3 / 4 : ℝ) * (-2 * y) ^ 2 + y * (-2 * y)) =
      fun _ ↦ c := by ext y; ring
  rw [hg1, hg2, pi1_fst_apply, pi1_snd_apply]
  have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := funext fun y ↦ deriv_const y 0
  have hprod0 : (fun y : ℝ ↦ (-y ^ 2 + c) * 0) = fun _ ↦ 0 := by ext y; ring
  rw [hd0, hd0, hd0, hprod0, deriv_const, deriv_const]
  exact ⟨by ring, rfl⟩

/-! ### 2. First Integrals and Elimination of $u$ on the Non-Degenerate Locus $\gamma \neq 0$ -/

/-- Equivalence between stationary `(2.12b)` on a preconnected open set `X ⊆ ℝ` with
$\gamma(x) = v(x) + 2x \neq 0$ and the integrated pair of equations (`main.tex` lines 377–380,
with the exact `2 u γ^2` coefficient). -/
theorem isStationaryDeformedDWW2On_iff_firstIntegrals {u v : ℝ → ℝ} {X : Set ℝ}
    (hconn : IsPreconnected X) (hγ_ne : ∀ x ∈ X, v x + 2 * x ≠ 0) :
    IsStationaryDeformedDWW2On u v X ↔
      IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
        ∃ c β : ℝ, ∀ x ∈ X,
          (v x + 2 * x) * deriv (deriv (fun y ↦ v y + 2 * y)) x -
            (1 / 2 : ℝ) * deriv (fun y ↦ v y + 2 * y) x ^ 2 +
            2 * u x * (v x + 2 * x) ^ 2 - β = 0 ∧
          u x + (3 / 4 : ℝ) * v x ^ 2 + x * v x - c = 0 := by
  rw [isStationaryDeformedDWW2On_iff_pi1]
  refine and_congr_right fun hX ↦ and_congr_right fun hu ↦ and_congr_right fun hv ↦ ?_
  let γ : ℝ → ℝ := fun y ↦ v y + 2 * y
  have hγ3 : ContDiffOn ℝ 3 γ X := hv.add (contDiffOn_const.mul contDiffOn_id)
  have hγ1 : ContDiffOn ℝ 1 γ X := hγ3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hdγ2 : ContDiffOn ℝ 2 (deriv γ) X := hγ3.deriv_of_isOpen (m := 2) hX (by norm_num)
  have hdγ1 : ContDiffOn ℝ 1 (deriv γ) X := hdγ2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hd2γ1 : ContDiffOn ℝ 1 (deriv (deriv γ)) X :=
    hdγ2.deriv_of_isOpen (m := 1) hX (by norm_num)
  have hv1 : ContDiffOn ℝ 1 v X := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  constructor
  · intro hpi
    have hg2_diff : DifferentiableOn ℝ (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y) X :=
      ((hu.add (contDiffOn_const.mul (hv1.pow 2))).add
        (contDiffOn_id.mul hv1)).differentiableOn one_ne_zero
    have hg2_d0 : X.EqOn (deriv (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y)) 0 := by
      intro x hx
      have h2 := (hpi x hx).2
      rw [pi1_snd_apply] at h2
      exact h2
    obtain ⟨c, hc⟩ := hX.exists_is_const_of_deriv_eq_zero hconn hg2_diff hg2_d0
    let F : ℝ → ℝ := fun y ↦ γ y * deriv (deriv γ) y -
      (1 / 2 : ℝ) * deriv γ y ^ 2 + 2 * u y * γ y ^ 2
    have hF_diff : DifferentiableOn ℝ F X :=
      (((hγ1.mul hd2γ1).sub (contDiffOn_const.mul (hdγ1.pow 2))).add
        ((contDiffOn_const.mul hu).mul (hγ1.pow 2))).differentiableOn one_ne_zero
    have hF_d0 : X.EqOn (deriv F) 0 := by
      intro x hx
      have hid := stationaryDWW2_integratingFactor_identity
        (g₂ := fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y) hX hu hγ3 hx
      have h1 := (hpi x hx).1
      change (pi1 u (γ, fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y)).1 x = 0 at h1
      rw [h1, mul_zero] at hid
      change deriv F x = 0
      linarith
    obtain ⟨β, hβ⟩ := hX.exists_is_const_of_deriv_eq_zero hconn hF_diff hF_d0
    refine ⟨c, β, fun x hx ↦ ⟨?_, ?_⟩⟩
    · have hβx : F x = β := hβ x hx
      dsimp only [F, γ] at hβx
      linarith
    · linarith [hc x hx]
  · rintro ⟨c, β, hint⟩ x hx
    have h2 : (pi1 u (γ, fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y)).2 x = 0 := by
      rw [pi1_snd_apply]
      have heq : (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y) =ᶠ[𝓝 x] fun _ ↦ c := by
        filter_upwards [hX.mem_nhds hx] with y hy
        linarith [(hint y hy).2]
      rw [heq.deriv_eq, deriv_const]
    have h1 : (pi1 u (γ, fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y)).1 x = 0 := by
      have hid := stationaryDWW2_integratingFactor_identity
        (g₂ := fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y) hX hu hγ3 hx
      have heq : (fun y ↦ γ y * deriv (deriv γ) y -
          (1 / 2 : ℝ) * deriv γ y ^ 2 + 2 * u y * γ y ^ 2) =ᶠ[𝓝 x] fun _ ↦ β := by
        filter_upwards [hX.mem_nhds hx] with y hy
        have hβy := (hint y hy).1
        dsimp only [γ]
        linarith
      rw [heq.deriv_eq, deriv_const, mul_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_left (hγ_ne x hx)
    exact ⟨h1, h2⟩

/-- Equivalence between stationary `(2.12b)` on a preconnected open set `X ⊆ ℝ` (with
$\gamma = v + 2x \neq 0$) and the reduced single ODE
$$\gamma \gamma_{xx} = \frac{1}{2} \gamma_x^2 + \frac{3}{2} \gamma^4 - 4 x \gamma^3 +
  2(x^2 - c) \gamma^2 + \beta$$
together with $u = c - \frac{3}{4} v^2 - x v$ (`main.tex` lines 381–385, repaired). -/
theorem isStationaryDeformedDWW2On_iff_reducedODE {u v : ℝ → ℝ} {X : Set ℝ}
    (hconn : IsPreconnected X) (hγ_ne : ∀ x ∈ X, v x + 2 * x ≠ 0) :
    IsStationaryDeformedDWW2On u v X ↔
      IsOpen X ∧ ContDiffOn ℝ 3 v X ∧
        ∃ c β : ℝ,
          (∀ x ∈ X, u x = c - (3 / 4 : ℝ) * v x ^ 2 - x * v x) ∧
          (∀ x ∈ X,
            (v x + 2 * x) * deriv (deriv (fun y ↦ v y + 2 * y)) x =
              (1 / 2 : ℝ) * deriv (fun y ↦ v y + 2 * y) x ^ 2 +
              (3 / 2 : ℝ) * (v x + 2 * x) ^ 4 - 4 * x * (v x + 2 * x) ^ 3 +
              2 * (x ^ 2 - c) * (v x + 2 * x) ^ 2 + β) := by
  rw [isStationaryDeformedDWW2On_iff_firstIntegrals hconn hγ_ne]
  constructor
  · rintro ⟨hX, _, hv, c, β, hint⟩
    refine ⟨hX, hv, c, β, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · linarith [(hint x hx).2]
    · obtain ⟨h1, h2⟩ := hint x hx
      have hu_eq : u x = c - (3 / 4 : ℝ) * v x ^ 2 - x * v x := by linarith
      rw [hu_eq] at h1
      linear_combination h1
  · rintro ⟨hX, hv, c, β, hu_eq, hγ_ode⟩
    have hv1 : ContDiffOn ℝ 1 v X := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hu_expr : ContDiffOn ℝ 1 (fun x ↦ c - (3 / 4 : ℝ) * v x ^ 2 - x * v x) X :=
      ((contDiffOn_const (c := c)).sub
        ((contDiffOn_const (c := (3 / 4 : ℝ))).mul (hv1.pow 2))).sub
        (contDiffOn_id.mul hv1)
    have hu_reg : ContDiffOn ℝ 1 u X := hu_expr.congr fun x hx ↦ hu_eq x hx
    refine ⟨hX, hu_reg, hv, c, β, fun x hx ↦ ⟨?_, ?_⟩⟩
    · have h1 := hu_eq x hx
      have h2 := hγ_ode x hx
      rw [h1]
      linear_combination h2
    · linarith [hu_eq x hx]

/-! ### 3. Equivalence with Painlevé IV `(1.3)` -/

private lemma deriv_neg_fun {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 1 f s) {x : ℝ} (hx : x ∈ s) :
    deriv (fun y ↦ -f y) x = -deriv f x := by
  have hfx : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  exact hfx.hasDerivAt.neg.deriv

private lemma deriv2_neg_fun {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) {x : ℝ} (hx : x ∈ s) :
    deriv (deriv (fun y ↦ -f y)) x = -deriv (deriv f) x := by
  have hf1 : ContDiffOn ℝ 1 f s := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hdf1 : ContDiffOn ℝ 1 (deriv f) s := hf.deriv_of_isOpen (m := 1) hs (by norm_num)
  have hdfx : DifferentiableAt ℝ (deriv f) x :=
    (hdf1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hev : deriv (fun y ↦ -f y) =ᶠ[𝓝 x] fun y ↦ -deriv f y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    exact deriv_neg_fun hs hf1 hy
  exact (hdfx.hasDerivAt.neg.congr_of_eventuallyEq hev).deriv

/-- Under $\gamma(x) = -q(x)$ and $\alpha = c$, $\gamma$ satisfies the reduced stationary `(2.12b)`
ODE on an open set `X` (where $\gamma \neq 0$) if and only if $q = -\gamma$ satisfies
`ODE.IsPainleveIVOn q c β X`. -/
theorem reducedODE_dww2_iff_isPainleveIVOn {γ : ℝ → ℝ} {X : Set ℝ} (hX : IsOpen X)
    (hγ_ne : ∀ x ∈ X, γ x ≠ 0) (c β : ℝ) :
    (ContDiffOn ℝ 3 γ X ∧ ∀ x ∈ X,
      γ x * deriv (deriv γ) x =
        (1 / 2 : ℝ) * deriv γ x ^ 2 + (3 / 2 : ℝ) * γ x ^ 4 -
          4 * x * γ x ^ 3 + 2 * (x ^ 2 - c) * γ x ^ 2 + β) ↔
    IsPainleveIVOn (fun τ ↦ -γ τ) c β X := by
  constructor
  · rintro ⟨hγ3, hγ_ode⟩
    have hγ2 : ContDiffOn ℝ 2 γ X := hγ3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have hγ1 : ContDiffOn ℝ 1 γ X := hγ3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    rw [isPainleveIVOn_iff]
    refine ⟨hX, hγ2.neg, fun τ hτ ↦ ?_⟩
    rw [deriv_neg_fun hX hγ1 hτ, deriv2_neg_fun hX hγ2 hτ]
    have h := hγ_ode τ hτ
    linear_combination h
  · intro hq
    have hq_ne : ∀ τ ∈ X, -γ τ ≠ 0 := fun τ hτ ↦ neg_ne_zero.mpr (hγ_ne τ hτ)
    have hq3 : ContDiffOn ℝ 3 (fun τ ↦ -γ τ) X := hq.contDiffOn_nat_of_ne_zero hq_ne 3
    have hγ3 : ContDiffOn ℝ 3 γ X := hq3.neg.congr fun x _ ↦ (neg_neg (γ x)).symm
    have hγ2 : ContDiffOn ℝ 2 γ X := hγ3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have hγ1 : ContDiffOn ℝ 1 γ X := hγ3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    refine ⟨hγ3, fun x hx ↦ ?_⟩
    have h := hq.eq hx
    change (-γ x) * deriv (deriv (fun τ ↦ -γ τ)) x =
      (1 / 2 : ℝ) * deriv (fun τ ↦ -γ τ) x ^ 2 + (3 / 2 : ℝ) * (-γ x) ^ 4 +
        4 * x * (-γ x) ^ 3 + 2 * (x ^ 2 - c) * (-γ x) ^ 2 + β at h
    rw [deriv_neg_fun hX hγ1 hx, deriv2_neg_fun hX hγ2 hx] at h
    linear_combination h

/-- Full two-way equivalence between non-degenerate stationary solutions `(u, v)` of `(2.12b)`
(where $v(x) + 2x \neq 0$ on a preconnected open set `X ⊆ ℝ`) and nowhere-vanishing local
solutions of the fourth Painlevé equation $P_{\mathrm{IV}}$ `(1.3)` (`main.tex` lines 347–392,
with repaired integration coefficients). -/
theorem isStationaryDeformedDWW2On_iff_exists_painleveIV {u v : ℝ → ℝ} {X : Set ℝ}
    (hconn : IsPreconnected X) (hγ_ne : ∀ x ∈ X, v x + 2 * x ≠ 0) :
    IsStationaryDeformedDWW2On u v X ↔
      IsOpen X ∧ ∃ α β : ℝ, ∃ q : ℝ → ℝ,
        IsPainleveIVOn q α β X ∧
        (∀ x ∈ X, v x = -q x - 2 * x) ∧
        (∀ x ∈ X, u x = α - (3 / 4 : ℝ) * v x ^ 2 - x * v x) := by
  rw [isStationaryDeformedDWW2On_iff_reducedODE hconn hγ_ne]
  constructor
  · rintro ⟨hX, hv3, c, β, hu_eq, hγ_ode⟩
    let γ : ℝ → ℝ := fun y ↦ v y + 2 * y
    have hγ3 : ContDiffOn ℝ 3 γ X := hv3.add (contDiffOn_const.mul contDiffOn_id)
    have hq := (reducedODE_dww2_iff_isPainleveIVOn (γ := γ) hX hγ_ne c β).mp ⟨hγ3, hγ_ode⟩
    refine ⟨hX, c, β, fun τ ↦ -γ τ, hq, fun x _ ↦ ?_, hu_eq⟩
    dsimp only [γ]; ring
  · rintro ⟨hX, α, β, q, hq, hv_eq, hu_eq⟩
    let γ : ℝ → ℝ := fun y ↦ v y + 2 * y
    have hq_congr : IsPainleveIVOn (fun τ ↦ -γ τ) α β X := by
      refine hq.congr ?_
      intro x hx
      dsimp only [γ]
      rw [hv_eq x hx]; ring
    obtain ⟨hγ3, hγ_ode⟩ := (reducedODE_dww2_iff_isPainleveIVOn (γ := γ) hX hγ_ne α β).mpr hq_congr
    have hv3_expr : ContDiffOn ℝ 3 (fun y ↦ γ y - 2 * y) X :=
      hγ3.sub ((contDiffOn_const (c := (2 : ℝ))).mul contDiffOn_id)
    have hv3 : ContDiffOn ℝ 3 v X := hv3_expr.congr fun y _ ↦ by dsimp only [γ]; ring
    exact ⟨hX, hv3, α, β, hu_eq, hγ_ode⟩

/-- Reverse construction: every nowhere-vanishing local Painlevé IV solution $q(\tau)$ on an open
set `X` induces a stationary solution $v(x) = -q(x) - 2x$,
$u(x) = \alpha - \frac{3}{4} v(x)^2 - x v(x)$ of `(2.12b)` on `X`. -/
theorem stationaryDWW2_of_isPainleveIVOn {q : ℝ → ℝ} {α β : ℝ} {X : Set ℝ}
    (hq : IsPainleveIVOn q α β X) (hq_ne : ∀ x ∈ X, q x ≠ 0) :
    let v := fun x : ℝ ↦ -q x - 2 * x
    IsStationaryDeformedDWW2On
      (fun x ↦ α - (3 / 4 : ℝ) * v x ^ 2 - x * v x)
      v X := by
  intro v
  have hX : IsOpen X := hq.isOpen
  let γ : ℝ → ℝ := fun y ↦ v y + 2 * y
  have hγ_ne : ∀ x ∈ X, γ x ≠ 0 := by
    intro x hx
    have hγx : γ x = -q x := by dsimp only [γ, v]; ring
    rw [hγx]
    exact neg_ne_zero.mpr (hq_ne x hx)
  have hq_congr : IsPainleveIVOn (fun τ ↦ -γ τ) α β X :=
    hq.congr fun x _ ↦ by dsimp only [γ, v]; ring
  obtain ⟨hγ3, hγ_ode⟩ := (reducedODE_dww2_iff_isPainleveIVOn (γ := γ) hX hγ_ne α β).mpr hq_congr
  have hv3_expr : ContDiffOn ℝ 3 (fun y ↦ γ y - 2 * y) X :=
    hγ3.sub ((contDiffOn_const (c := (2 : ℝ))).mul contDiffOn_id)
  have hv3 : ContDiffOn ℝ 3 v X := hv3_expr.congr fun y _ ↦ by dsimp only [γ]; ring
  have hv1 : ContDiffOn ℝ 1 v X := hv3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  let u := fun x : ℝ ↦ α - (3 / 4 : ℝ) * v x ^ 2 - x * v x
  have hu_reg : ContDiffOn ℝ 1 u X :=
    ((contDiffOn_const (c := α)).sub
      ((contDiffOn_const (c := (3 / 4 : ℝ))).mul (hv1.pow 2))).sub
      (contDiffOn_id.mul hv1)
  rw [isStationaryDeformedDWW2On_iff_pi1]
  refine ⟨hX, hu_reg, hv3, fun x hx ↦ ?_⟩
  have h2 : (pi1 u (γ, fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y)).2 x = 0 := by
    rw [pi1_snd_apply]
    have heq : (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y) = fun _ ↦ α := by
      ext y; dsimp only [u]; ring
    rw [heq, deriv_const]
  have h1 : (pi1 u (γ, fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y)).1 x = 0 := by
    have hid := stationaryDWW2_integratingFactor_identity
      (g₂ := fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + y * v y) hX hu_reg hγ3 hx
    have heq : (fun y ↦ γ y * deriv (deriv γ) y -
        (1 / 2 : ℝ) * deriv γ y ^ 2 + 2 * u y * γ y ^ 2) =ᶠ[𝓝 x] fun _ ↦ β := by
      filter_upwards [hX.mem_nhds hx] with y hy
      have hγy := hγ_ode y hy
      dsimp only [u, γ] at hγy ⊢
      linear_combination hγy
    rw [heq.deriv_eq, deriv_const, mul_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left (hγ_ne x hx)
  exact ⟨h1, h2⟩

/-- Non-vacuity witness from the linear Painlevé IV solution $q(\tau) = -2\tau$
($\alpha = 0, \beta = -2$) on $(0, \infty)$, where $\gamma(x) = 2x \neq 0$ and $v(x) = 0$. -/
theorem isStationaryDeformedDWW2On_linear_witness :
    let v := fun x : ℝ ↦ -(-2 * x) - 2 * x
    IsStationaryDeformedDWW2On
      (fun x ↦ 0 - (3 / 4 : ℝ) * v x ^ 2 - x * v x)
      v (Ioi 0) := by
  have hq : IsPainleveIVOn (fun τ : ℝ ↦ -2 * τ) 0 (-2) (Ioi 0) :=
    isPainleveIV_neg_two_mul.on isOpen_Ioi
  have hq_ne : ∀ x ∈ Ioi (0 : ℝ), -2 * x ≠ 0 := fun x hx ↦ by
    simp only [mem_Ioi] at hx
    linarith
  exact stationaryDWW2_of_isPainleveIVOn hq hq_ne

/-- Non-vacuity witness with both parameters nonzero: the rational Painlevé IV solution
$q(\tau) = -2\tau - \tau^{-1}$ ($\alpha = 1, \beta = -8$) induces a stationary solution
$v(x) = x^{-1}$, $u(x) = -\frac{3}{4} x^{-2}$ of `(2.12b)` on $(0, \infty)$. -/
theorem isStationaryDeformedDWW2On_rational_witness :
    let v := fun x : ℝ ↦ -(-2 * x - x⁻¹) - 2 * x
    IsStationaryDeformedDWW2On
      (fun x ↦ 1 - (3 / 4 : ℝ) * v x ^ 2 - x * v x)
      v (Ioi 0) := by
  have hq : IsPainleveIVOn (fun τ : ℝ ↦ -2 * τ - τ⁻¹) 1 (-8) (Ioi 0) :=
    isPainleveIVOn_neg_two_mul_sub_inv.mono (fun _ hτ ↦ ne_of_gt hτ) isOpen_Ioi
  have hq_ne : ∀ x ∈ Ioi (0 : ℝ), -2 * x - x⁻¹ ≠ 0 := by
    intro x hx
    simp only [mem_Ioi] at hx
    have hinv : 0 < x⁻¹ := inv_pos.mpr hx
    linarith
  exact stationaryDWW2_of_isPainleveIVOn hq hq_ne

end Papers.arxiv_2106_07388

end
