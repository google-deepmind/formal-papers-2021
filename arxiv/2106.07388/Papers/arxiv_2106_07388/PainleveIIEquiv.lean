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
# Equivalence Between Stationary Deformed DWW `(2.12a)` and Painlevé II `(1.1)`

Formalization of the first stationary-flow reduction in `main.tex`
(lines 306–346 of `arXiv:2106.07388v2`):

1. Integrating the stationary flow $\pi_0(\gamma_2 + \zeta) = 0$ of `(2.12a)` on an open
   preconnected domain `X ⊆ ℝ` produces two constants $c, \alpha \in \mathbb{R}$ satisfying the
   first-integral system
   $$0 = u + \frac{3}{4} v^2 + 2x + c, \qquad
     0 = \frac{1}{2} c v + \frac{1}{4} v_{xx} + \frac{3}{2} u v + \frac{5}{8} v^3 + x v - 2\alpha.$$
2. Eliminating $u$ yields the single second-order ODE
   $$\frac{1}{4} v_{xx} = \frac{1}{2} v^3 + c v + 2x v + 2\alpha.$$
3. Rescaling $v(x) = 2 q(2x + c)$ (at $c = 0$: $v = 2q$, $x = \frac{1}{2}\tau$) establishes the
   two-way equivalence with the canonical second Painlevé equation $q_{\tau\tau} = 2q^3 + \tau q +
   \alpha$ (`ODE.IsPainleveIIOn` / `ODE.IsPainleveII`).
4. Explicit rational stationary witness $v(x) = -2/(2x + 1)$ on $(-1/2, \infty)$ corresponding to
   the Yablonskii–Vorob'ev rational solution $q(\tau) = -1/\tau$ at $\alpha = 1$, $c = 1$.

## Main declarations

- `Papers.arxiv_2106_07388.stationaryDWW1_totalDeriv_identity`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW1On_iff_firstIntegrals`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW1On_iff_reducedODE`
- `Papers.arxiv_2106_07388.reducedODE_dww1_iff_isPainleveIIOn`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW1On_iff_exists_painleveII`
- `Papers.arxiv_2106_07388.stationaryDWW1_of_isPainleveIIOn`
- `Papers.arxiv_2106_07388.stationaryDWW1_of_isPainleveII`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW1On_rational_witness`

## Source correspondence

- `main.tex`, lines 306–346 (`arXiv:2106.07388v2`).

## Formalization Notes

- In `main.tex` line 330, the integrated second equation is printed as
  `0 = (1/2) c_1 v_x + (1/4) v_{xx} + (3/2) u v + (5/8) v^3 + x v - 2α`. Integrating line 322
  after substituting `u + (3/4) v^2 + 2x = -c` from line 329 yields `(1/2) c v` in place of
  `(1/2) c_1 v_x`, which is the term actually used by the author to obtain line 335
  `(1/4) v_{xx} = (1/2) v^3 + c v + 2x v + 2α`. See `README.md#formalization-notes` and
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

private lemma hasDerivAt_mul_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x :=
  hf.fun_mul hg

private lemma isOpen_affineImage (a b : ℝ) (ha : a ≠ 0) {X : Set ℝ} (hX : IsOpen X) :
    IsOpen ((fun x : ℝ ↦ a * x + b) '' X) := by
  have heq : ((fun x : ℝ ↦ a * x + b) '' X) = {τ : ℝ | a⁻¹ * (τ - b) ∈ X} := by
    ext τ
    simp only [mem_image]
    change (∃ x ∈ X, a * x + b = τ) ↔ a⁻¹ * (τ - b) ∈ X
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : a⁻¹ * (a * x + b - b) = x := by
        calc a⁻¹ * (a * x + b - b) = a⁻¹ * (a * x) := by ring
          _ = x := inv_mul_cancel_left₀ ha x
      rwa [h1]
    · intro hτ
      exact ⟨a⁻¹ * (τ - b), hτ, by
        calc a * (a⁻¹ * (τ - b)) + b = a * a⁻¹ * (τ - b) + b := by ring
          _ = 1 * (τ - b) + b := by rw [mul_inv_cancel₀ ha]
          _ = τ := by ring⟩
  rw [heq]
  exact hX.preimage (continuous_const.mul (continuous_id.sub continuous_const))

/-! ### 1. Total-Derivative Integration and First Integrals of Stationary `(2.12a)` -/

/-- Exact total-derivative identity behind the integration of stationary `(2.12a)`
(`main.tex` lines 321–332, with the repaired `(1/2) c v` term): whenever
$u(y) + \frac{3}{4} v(y)^2 + 2y + c = 0$ on an open set `X`, the first component of
$\pi_0(\gamma_2 + \zeta)$ equals the spatial derivative of
$\frac{1}{2} c v + \frac{1}{4} v_{xx} + \frac{3}{2} u v + \frac{5}{8} v^3 + x v$. -/
theorem stationaryDWW1_totalDeriv_identity {u v : ℝ → ℝ} {X : Set ℝ} (hX : IsOpen X)
    (hu : ContDiffOn ℝ 1 u X) (hv : ContDiffOn ℝ 3 v X) (c : ℝ)
    (hc : ∀ y ∈ X, u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y + c = 0) {x : ℝ} (hx : x ∈ X) :
    (pi0 v (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y,
      fun y ↦ (1 / 4 : ℝ) * deriv (deriv v) y + (3 / 2 : ℝ) * u y * v y +
        (5 / 8 : ℝ) * v y ^ 3 + y * v y)).1 x =
      deriv (fun y ↦ (1 / 2 : ℝ) * c * v y + (1 / 4 : ℝ) * deriv (deriv v) y +
        (3 / 2 : ℝ) * u y * v y + (5 / 8 : ℝ) * v y ^ 3 + y * v y) x := by
  have hv1 : ContDiffOn ℝ 1 v X := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hdv2 : ContDiffOn ℝ 2 (deriv v) X := hv.deriv_of_isOpen (m := 2) hX (by norm_num)
  have hd2v1 : ContDiffOn ℝ 1 (deriv (deriv v)) X :=
    hdv2.deriv_of_isOpen (m := 1) hX (by norm_num)
  have hux : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hvx : DifferentiableAt ℝ v x :=
    (hv1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2vx : DifferentiableAt ℝ (deriv (deriv v)) x :=
    (hd2v1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hg1_eq : (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y) =ᶠ[𝓝 x] fun _ ↦ -c := by
    filter_upwards [hX.mem_nhds hx] with y hy
    linarith [hc y hy]
  have hdg1 : deriv (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y) x = 0 := by
    rw [hg1_eq.deriv_eq, deriv_const]
  have hvg1_eq : (fun y ↦ v y * (u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y)) =ᶠ[𝓝 x]
      fun y ↦ -c * v y := by
    filter_upwards [hX.mem_nhds hx] with y hy
    have hcy : u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y = -c := by linarith [hc y hy]
    rw [hcy]
    ring
  have hdvg1 : deriv (fun y ↦ v y * (u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y)) x =
      -c * deriv v x :=
    ((hvx.hasDerivAt.const_mul (-c)).congr_of_eventuallyEq hvg1_eq).deriv
  have hid : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
  have hg2_d : HasDerivAt
      (fun y ↦ (1 / 4 : ℝ) * deriv (deriv v) y + (3 / 2 : ℝ) * (u y * v y) +
        (5 / 8 : ℝ) * v y ^ 3 + y * v y)
      ((1 / 4 : ℝ) * deriv (deriv (deriv v)) x +
        (3 / 2 : ℝ) * (deriv u x * v x + u x * deriv v x) +
        (5 / 8 : ℝ) * (3 * v x ^ 2 * deriv v x) + (1 * v x + x * deriv v x)) x :=
    hasDerivAt_add_fun
      (hasDerivAt_add_fun
        (hasDerivAt_add_fun (hd2vx.hasDerivAt.const_mul (1 / 4 : ℝ))
          ((hasDerivAt_mul_fun hux.hasDerivAt hvx.hasDerivAt).const_mul (3 / 2 : ℝ)))
        (((hvx.hasDerivAt.pow 3).congr_deriv (by ring)).const_mul (5 / 8 : ℝ)))
      (hasDerivAt_mul_fun hid hvx.hasDerivAt)
  have hg2_eq : (fun y ↦ (1 / 4 : ℝ) * deriv (deriv v) y + (3 / 2 : ℝ) * u y * v y +
        (5 / 8 : ℝ) * v y ^ 3 + y * v y) =
      fun y ↦ (1 / 4 : ℝ) * deriv (deriv v) y + (3 / 2 : ℝ) * (u y * v y) +
        (5 / 8 : ℝ) * v y ^ 3 + y * v y := by
    ext y; ring
  have hrhs_eq : (fun y ↦ (1 / 2 : ℝ) * c * v y + (1 / 4 : ℝ) * deriv (deriv v) y +
        (3 / 2 : ℝ) * u y * v y + (5 / 8 : ℝ) * v y ^ 3 + y * v y) =
      fun y ↦ (1 / 2 : ℝ) * c * v y +
        ((1 / 4 : ℝ) * deriv (deriv v) y + (3 / 2 : ℝ) * (u y * v y) +
          (5 / 8 : ℝ) * v y ^ 3 + y * v y) := by
    ext y; ring
  have hrhs_d : deriv (fun y ↦ (1 / 2 : ℝ) * c * v y + (1 / 4 : ℝ) * deriv (deriv v) y +
        (3 / 2 : ℝ) * u y * v y + (5 / 8 : ℝ) * v y ^ 3 + y * v y) x =
      (1 / 2 : ℝ) * c * deriv v x +
        ((1 / 4 : ℝ) * deriv (deriv (deriv v)) x +
          (3 / 2 : ℝ) * (deriv u x * v x + u x * deriv v x) +
          (5 / 8 : ℝ) * (3 * v x ^ 2 * deriv v x) + (1 * v x + x * deriv v x)) := by
    rw [hrhs_eq]
    exact (hasDerivAt_add_fun (hvx.hasDerivAt.const_mul ((1 / 2 : ℝ) * c)) hg2_d).deriv
  rw [pi0_fst_apply, hdg1, hdvg1, hg2_eq, hg2_d.deriv, hrhs_d]
  ring

/-- Equivalence between the stationary flow of `(2.12a)` on a preconnected open set `X ⊆ ℝ`
and the integrated pair of equations (`main.tex` lines 328–332, with the repaired `(1/2) c v`
term). -/
theorem isStationaryDeformedDWW1On_iff_firstIntegrals {u v : ℝ → ℝ} {X : Set ℝ}
    (hconn : IsPreconnected X) :
    IsStationaryDeformedDWW1On u v X ↔
      IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
        ∃ c α : ℝ, ∀ x ∈ X,
          u x + (3 / 4 : ℝ) * v x ^ 2 + 2 * x + c = 0 ∧
          (1 / 2 : ℝ) * c * v x + (1 / 4 : ℝ) * deriv (deriv v) x +
            (3 / 2 : ℝ) * u x * v x + (5 / 8 : ℝ) * v x ^ 3 + x * v x - 2 * α = 0 := by
  rw [isStationaryDeformedDWW1On_iff_pi0]
  refine and_congr_right fun hX ↦ and_congr_right fun hu ↦ and_congr_right fun hv ↦ ?_
  have hv1 : ContDiffOn ℝ 1 v X := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hd2v1 : ContDiffOn ℝ 1 (deriv (deriv v)) X :=
    (hv.deriv_of_isOpen (m := 2) hX (by norm_num)).deriv_of_isOpen (m := 1) hX (by norm_num)
  constructor
  · intro hpi
    have hg1_diff : DifferentiableOn ℝ (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y) X :=
      ((hu.add (contDiffOn_const.mul (hv1.pow 2))).add
        (contDiffOn_const.mul contDiffOn_id)).differentiableOn one_ne_zero
    have hg1_d0 : X.EqOn (deriv (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y)) 0 := by
      intro x hx
      have h2 := (hpi x hx).2
      rw [pi0_snd_apply] at h2
      exact h2
    obtain ⟨a, ha⟩ := hX.exists_is_const_of_deriv_eq_zero hconn hg1_diff hg1_d0
    have hc : ∀ x ∈ X, u x + (3 / 4 : ℝ) * v x ^ 2 + 2 * x + (-a) = 0 := by
      intro x hx
      linarith [ha x hx]
    let F : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (-a) * v y + (1 / 4 : ℝ) * deriv (deriv v) y +
      (3 / 2 : ℝ) * u y * v y + (5 / 8 : ℝ) * v y ^ 3 + y * v y
    have hF_diff : DifferentiableOn ℝ F X :=
      (((((contDiffOn_const.mul hv1).add (contDiffOn_const.mul hd2v1)).add
        ((contDiffOn_const.mul hu).mul hv1)).add
        (contDiffOn_const.mul (hv1.pow 3))).add
        (contDiffOn_id.mul hv1)).differentiableOn one_ne_zero
    have hF_d0 : X.EqOn (deriv F) 0 := by
      intro x hx
      have hid := stationaryDWW1_totalDeriv_identity hX hu hv (-a) hc hx
      exact hid.symm.trans (hpi x hx).1
    obtain ⟨b, hb⟩ := hX.exists_is_const_of_deriv_eq_zero hconn hF_diff hF_d0
    refine ⟨-a, b / 2, fun x hx ↦ ⟨hc x hx, ?_⟩⟩
    have hbx : F x = b := hb x hx
    dsimp only [F] at hbx
    linarith
  · rintro ⟨c, α, hint⟩ x hx
    have hc : ∀ y ∈ X, u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y + c = 0 :=
      fun y hy ↦ (hint y hy).1
    have h2 : (pi0 v (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y,
        fun y ↦ (1 / 4 : ℝ) * deriv (deriv v) y + (3 / 2 : ℝ) * u y * v y +
          (5 / 8 : ℝ) * v y ^ 3 + y * v y)).2 x = 0 := by
      rw [pi0_snd_apply]
      have heq : (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y) =ᶠ[𝓝 x] fun _ ↦ -c := by
        filter_upwards [hX.mem_nhds hx] with y hy
        linarith [hc y hy]
      rw [heq.deriv_eq, deriv_const]
    have h1 : (pi0 v (fun y ↦ u y + (3 / 4 : ℝ) * v y ^ 2 + 2 * y,
        fun y ↦ (1 / 4 : ℝ) * deriv (deriv v) y + (3 / 2 : ℝ) * u y * v y +
          (5 / 8 : ℝ) * v y ^ 3 + y * v y)).1 x = 0 := by
      rw [stationaryDWW1_totalDeriv_identity hX hu hv c hc hx]
      have heq : (fun y ↦ (1 / 2 : ℝ) * c * v y + (1 / 4 : ℝ) * deriv (deriv v) y +
            (3 / 2 : ℝ) * u y * v y + (5 / 8 : ℝ) * v y ^ 3 + y * v y) =ᶠ[𝓝 x]
          fun _ ↦ 2 * α := by
        filter_upwards [hX.mem_nhds hx] with y hy
        linarith [(hint y hy).2]
      rw [heq.deriv_eq, deriv_const]
    exact ⟨h1, h2⟩

/-! ### 2. Elimination of $u$ and Reduction to a Single Second-Order ODE -/

/-- Equivalence between stationary `(2.12a)` on a preconnected open set `X ⊆ ℝ` and the reduced
single ODE $\frac{1}{4} v_{xx} = \frac{1}{2} v^3 + c v + 2x v + 2\alpha$ together with the
algebraic reconstruction $u = -\frac{3}{4} v^2 - 2x - c$ (`main.tex` lines 329–336). -/
theorem isStationaryDeformedDWW1On_iff_reducedODE {u v : ℝ → ℝ} {X : Set ℝ}
    (hconn : IsPreconnected X) :
    IsStationaryDeformedDWW1On u v X ↔
      IsOpen X ∧ ContDiffOn ℝ 3 v X ∧
        ∃ c α : ℝ,
          (∀ x ∈ X, u x = -(3 / 4 : ℝ) * v x ^ 2 - 2 * x - c) ∧
          (∀ x ∈ X, (1 / 4 : ℝ) * deriv (deriv v) x =
            (1 / 2 : ℝ) * v x ^ 3 + c * v x + 2 * x * v x + 2 * α) := by
  rw [isStationaryDeformedDWW1On_iff_firstIntegrals hconn]
  constructor
  · rintro ⟨hX, _, hv, c, α, hint⟩
    refine ⟨hX, hv, c, α, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · linarith [(hint x hx).1]
    · obtain ⟨h1, h2⟩ := hint x hx
      have hu_eq : u x = -(3 / 4 : ℝ) * v x ^ 2 - 2 * x - c := by linarith
      rw [hu_eq] at h2
      linarith
  · rintro ⟨hX, hv, c, α, hu_eq, hv_ode⟩
    have hv1 : ContDiffOn ℝ 1 v X := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hu_expr : ContDiffOn ℝ 1 (fun x ↦ -(3 / 4 : ℝ) * v x ^ 2 - 2 * x - c) X :=
      (((contDiffOn_const (c := -(3 / 4 : ℝ))).mul (hv1.pow 2)).sub
        ((contDiffOn_const (c := (2 : ℝ))).mul contDiffOn_id)).sub (contDiffOn_const (c := c))
    have hu_reg : ContDiffOn ℝ 1 u X := hu_expr.congr fun x hx ↦ hu_eq x hx
    refine ⟨hX, hu_reg, hv, c, α, fun x hx ↦ ⟨?_, ?_⟩⟩
    · linarith [hu_eq x hx]
    · have h1 := hu_eq x hx
      have h2 := hv_ode x hx
      rw [h1]
      linarith

/-! ### 3. Scaling Equivalence with Painlevé II `(1.1)` -/

private lemma deriv2_smul_comp_affine {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) (k a b : ℝ) {x : ℝ} (hx : a * x + b ∈ s) :
    deriv (deriv (fun y ↦ k * f (a * y + b))) x = k * a ^ 2 * deriv (deriv f) (a * x + b) := by
  have hf1 : ContDiffOn ℝ 1 f s := hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hdf1 : ContDiffOn ℝ 1 (deriv f) s := hf.deriv_of_isOpen (m := 1) hs (by norm_num)
  have hmem : ∀ᶠ y in 𝓝 x, a * y + b ∈ s :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually
      (hs.mem_nhds hx)
  have hd1 : deriv (fun y ↦ k * f (a * y + b)) =ᶠ[𝓝 x]
      fun y ↦ k * a * deriv f (a * y + b) := by
    filter_upwards [hmem] with y hy
    have hfy : DifferentiableAt ℝ f (a * y + b) :=
      (hf1.contDiffAt (hs.mem_nhds hy)).differentiableAt one_ne_zero
    have haff : HasDerivAt (fun z : ℝ ↦ a * z + b) a y := by
      simpa using ((hasDerivAt_id y).const_mul a).add_const b
    have hcomp : HasDerivAt (f ∘ fun z ↦ a * z + b) (deriv f (a * y + b) * a) y :=
      hfy.hasDerivAt.comp y haff
    exact ((hcomp.const_mul k).congr_deriv (by ring)).deriv
  have hd2f : DifferentiableAt ℝ (deriv f) (a * x + b) :=
    (hdf1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have haff : HasDerivAt (fun z : ℝ ↦ a * z + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hcomp2 : HasDerivAt (deriv f ∘ fun z ↦ a * z + b)
      (deriv (deriv f) (a * x + b) * a) x :=
    hd2f.hasDerivAt.comp x haff
  have hd2 : HasDerivAt (fun y ↦ k * a * (deriv f ∘ fun z ↦ a * z + b) y)
      (k * a ^ 2 * deriv (deriv f) (a * x + b)) x :=
    (hcomp2.const_mul (k * a)).congr_deriv (by ring)
  exact (hd2.congr_of_eventuallyEq hd1).deriv

/-- Under the rescaling $v(x) = 2 q(2x + c)$ (`main.tex` line 339, with general integration
constant $c$ absorbed into $\tau = 2x + c$), $v$ satisfies the reduced stationary `(2.12a)` ODE
on an open set `X` if and only if $q(\tau) = \frac{1}{2} v((\tau - c)/2)$ satisfies
`ODE.IsPainleveIIOn` with parameter $\alpha$ on the affine image `(fun x ↦ 2 * x + c) '' X`. -/
theorem reducedODE_dww1_iff_isPainleveIIOn {v : ℝ → ℝ} {X : Set ℝ} (hX : IsOpen X)
    (c α : ℝ) :
    (ContDiffOn ℝ 3 v X ∧ ∀ x ∈ X, (1 / 4 : ℝ) * deriv (deriv v) x =
      (1 / 2 : ℝ) * v x ^ 3 + c * v x + 2 * x * v x + 2 * α) ↔
    IsPainleveIIOn (fun τ ↦ (1 / 2 : ℝ) * v ((1 / 2 : ℝ) * τ - (1 / 2 : ℝ) * c)) α
      ((fun x : ℝ ↦ 2 * x + c) '' X) := by
  let S : Set ℝ := (fun x : ℝ ↦ 2 * x + c) '' X
  let q : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * v ((1 / 2 : ℝ) * τ - (1 / 2 : ℝ) * c)
  have hS : IsOpen S := isOpen_affineImage 2 c (by norm_num) hX
  have hmemS : ∀ {τ : ℝ}, τ ∈ S ↔ (1 / 2 : ℝ) * τ - (1 / 2 : ℝ) * c ∈ X := by
    intro τ
    simp only [S, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      convert hx using 1
      ring
    · intro hx
      exact ⟨(1 / 2 : ℝ) * τ - (1 / 2 : ℝ) * c, hx, by ring⟩
  constructor
  · rintro ⟨hv3, hv_ode⟩
    have hv2 : ContDiffOn ℝ 2 v X := hv3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have haff_maps : MapsTo (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ + -(1 / 2 : ℝ) * c) S X := by
      intro τ hτ
      have h := hmemS.mp hτ
      convert h using 1
      ring
    have hcomp : ContDiffOn ℝ 2
        (fun τ ↦ (1 / 2 : ℝ) * v ((1 / 2 : ℝ) * τ + -(1 / 2 : ℝ) * c)) S :=
      (contDiffOn_const (c := (1 / 2 : ℝ))).mul
        (hv2.comp ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const) haff_maps)
    have hq_reg : ContDiffOn ℝ 2 q S := hcomp.congr fun τ _ ↦ by
      simp only [q]
      congr 2
      ring
    rw [isPainleveIIOn_iff]
    refine ⟨hS, hq_reg, fun τ hτ ↦ ?_⟩
    set x := (1 / 2 : ℝ) * τ - (1 / 2 : ℝ) * c with hx_def
    have hx : x ∈ X := hmemS.mp hτ
    have hx' : (1 / 2 : ℝ) * τ + -(1 / 2 : ℝ) * c ∈ X := by convert hx using 1; ring
    have hd2_inner := deriv2_smul_comp_affine hX hv2 (1 / 2 : ℝ) (1 / 2 : ℝ)
      (-(1 / 2 : ℝ) * c) hx'
    have hq_eq : (fun z ↦ (1 / 2 : ℝ) * v ((1 / 2 : ℝ) * z - (1 / 2 : ℝ) * c)) =
        fun z ↦ (1 / 2 : ℝ) * v ((1 / 2 : ℝ) * z + -(1 / 2 : ℝ) * c) := by
      ext z; congr 2; ring
    have hd2q : deriv (deriv (fun z ↦ (1 / 2 : ℝ) * v ((1 / 2 : ℝ) * z - (1 / 2 : ℝ) * c))) τ =
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 * deriv (deriv v) x := by
      rw [hq_eq, hd2_inner]
      have hlin : (1 / 2 : ℝ) * τ + -(1 / 2 : ℝ) * c = x := by rw [hx_def]; ring
      rw [hlin]
    have hvx := hv_ode x hx
    have hτ_eq : τ = 2 * x + c := by rw [hx_def]; ring
    rw [hd2q, hτ_eq]
    linarith
  · intro hq
    have hq3 : ContDiffOn ℝ 3 q S := hq.contDiffOn_nat 3
    have hmaps_back : MapsTo (fun x : ℝ ↦ 2 * x + c) X S := fun x hx ↦ ⟨x, hx, rfl⟩
    have hv_eq_q : ∀ y, v y = 2 * q (2 * y + c) := by
      intro y
      simp only [q]
      have hlin : (1 / 2 : ℝ) * (2 * y + c) - (1 / 2 : ℝ) * c = y := by ring
      rw [hlin]
      ring
    have hv3_expr : ContDiffOn ℝ 3 (fun x ↦ 2 * q (2 * x + c)) X :=
      (contDiffOn_const (c := (2 : ℝ))).mul
        (hq3.comp ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const) hmaps_back)
    have hv3 : ContDiffOn ℝ 3 v X := hv3_expr.congr fun x _ ↦ hv_eq_q x
    refine ⟨hv3, fun x hx ↦ ?_⟩
    have hτ : 2 * x + c ∈ S := ⟨x, hx, rfl⟩
    have hd2_back := deriv2_smul_comp_affine hS hq.contDiffOn 2 2 c hτ
    have hv_fun : v = fun y ↦ 2 * q (2 * y + c) := funext hv_eq_q
    have hd2v : deriv (deriv v) x = 2 * 2 ^ 2 * deriv (deriv q) (2 * x + c) := by
      rw [hv_fun, hd2_back]
    have hq_ode := hq.deriv_deriv_eq hτ
    have hqx : q (2 * x + c) = (1 / 2 : ℝ) * v x := by rw [hv_eq_q x]; ring
    rw [hd2v, hq_ode]
    change (1 / 4 : ℝ) * (2 * 2 ^ 2 * (2 * q (2 * x + c) ^ 3 + (2 * x + c) * q (2 * x + c) + α)) =
      (1 / 2 : ℝ) * v x ^ 3 + c * v x + 2 * x * v x + 2 * α
    rw [hqx]
    ring

/-- Full two-way equivalence between stationary solutions `(u, v)` of `(2.12a)` on a preconnected
open set `X ⊆ ℝ` and local solutions of the second Painlevé equation $P_{\mathrm{II}}$ `(1.1)`
(`main.tex` lines 306–346). -/
theorem isStationaryDeformedDWW1On_iff_exists_painleveII {u v : ℝ → ℝ} {X : Set ℝ}
    (hconn : IsPreconnected X) :
    IsStationaryDeformedDWW1On u v X ↔
      IsOpen X ∧ ∃ c α : ℝ, ∃ q : ℝ → ℝ,
        IsPainleveIIOn q α ((fun x : ℝ ↦ 2 * x + c) '' X) ∧
        (∀ x ∈ X, v x = 2 * q (2 * x + c)) ∧
        (∀ x ∈ X, u x = -3 * q (2 * x + c) ^ 2 - 2 * x - c) := by
  rw [isStationaryDeformedDWW1On_iff_reducedODE hconn]
  constructor
  · rintro ⟨hX, hv3, c, α, hu_eq, hv_ode⟩
    have hq : IsPainleveIIOn (fun τ ↦ (1 / 2 : ℝ) * v ((1 / 2 : ℝ) * τ - (1 / 2 : ℝ) * c)) α
        ((fun x : ℝ ↦ 2 * x + c) '' X) :=
      (reducedODE_dww1_iff_isPainleveIIOn hX c α).mp ⟨hv3, hv_ode⟩
    refine ⟨hX, c, α, fun τ ↦ (1 / 2 : ℝ) * v ((1 / 2 : ℝ) * τ - (1 / 2 : ℝ) * c), hq,
      fun x _ ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only
      have hlin : (1 / 2 : ℝ) * (2 * x + c) - (1 / 2 : ℝ) * c = x := by ring
      rw [hlin]; ring
    · dsimp only
      have hlin : (1 / 2 : ℝ) * (2 * x + c) - (1 / 2 : ℝ) * c = x := by ring
      rw [hlin, hu_eq x hx]; ring
  · rintro ⟨hX, c, α, q, hq, hv_eq, hu_eq⟩
    have hq_congr : IsPainleveIIOn (fun τ ↦ (1 / 2 : ℝ) * v ((1 / 2 : ℝ) * τ - (1 / 2 : ℝ) * c)) α
        ((fun x : ℝ ↦ 2 * x + c) '' X) := by
      refine hq.congr ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      have hlin : (1 / 2 : ℝ) * (2 * x + c) - (1 / 2 : ℝ) * c = x := by ring
      rw [hlin, hv_eq x hx]
      ring
    obtain ⟨hv3, hv_ode⟩ := (reducedODE_dww1_iff_isPainleveIIOn hX c α).mpr hq_congr
    refine ⟨hX, hv3, c, α, fun x hx ↦ ?_, hv_ode⟩
    rw [hu_eq x hx, hv_eq x hx]
    ring

/-- Reverse construction at $c = 0$ (`main.tex` lines 338–345): every local Painlevé II solution
$q(\tau)$ on an open set `S` induces a stationary solution
$v(x) = 2 q(2x)$, $u(x) = -3 q(2x)^2 - 2x$ of `(2.12a)` on $\{x \mid 2x \in S\}$. -/
theorem stationaryDWW1_of_isPainleveIIOn {q : ℝ → ℝ} {α : ℝ} {S : Set ℝ}
    (hq : IsPainleveIIOn q α S) :
    IsStationaryDeformedDWW1On
      (fun x ↦ -3 * q (2 * x) ^ 2 - 2 * x)
      (fun x ↦ 2 * q (2 * x))
      {x : ℝ | 2 * x ∈ S} := by
  let X : Set ℝ := {x : ℝ | 2 * x ∈ S}
  let v : ℝ → ℝ := fun x ↦ 2 * q (2 * x)
  have hX : IsOpen X := hq.isOpen.preimage (continuous_const.mul continuous_id)
  have himg : ((fun x : ℝ ↦ 2 * x + 0) '' X) ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [X] using hx
  have hq' : IsPainleveIIOn (fun τ ↦ (1 / 2 : ℝ) * v ((1 / 2 : ℝ) * τ - (1 / 2 : ℝ) * 0))
      α ((fun x : ℝ ↦ 2 * x + 0) '' X) := by
    refine (hq.mono himg (isOpen_affineImage 2 0 (by norm_num) hX)).congr ?_
    intro τ _
    simp only [v]
    have hlin : 2 * ((1 / 2 : ℝ) * τ - (1 / 2 : ℝ) * 0) = τ := by ring
    rw [hlin]; ring
  obtain ⟨hv3, hv_ode⟩ := (reducedODE_dww1_iff_isPainleveIIOn (v := v) hX 0 α).mpr hq'
  have hq1 : ContDiffOn ℝ 1 (fun x ↦ q (2 * x)) X :=
    (hq.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
      (contDiffOn_const.mul contDiffOn_id) (fun x hx ↦ hx)
  have hu_reg : ContDiffOn ℝ 1 (fun x ↦ -3 * q (2 * x) ^ 2 - 2 * x) X :=
    ((contDiffOn_const (c := (-3 : ℝ))).mul (hq1.pow 2)).sub
      ((contDiffOn_const (c := (2 : ℝ))).mul contDiffOn_id)
  rw [isStationaryDeformedDWW1On_iff_pi0]
  refine ⟨hX, hu_reg, hv3, fun x hx ↦ ?_⟩
  have hc : ∀ y ∈ X, (-3 * q (2 * y) ^ 2 - 2 * y) + (3 / 4 : ℝ) * v y ^ 2 +
      2 * y + 0 = 0 := fun y _ ↦ by simp only [v]; ring
  have h2 : (pi0 v
      (fun y ↦ (-3 * q (2 * y) ^ 2 - 2 * y) + (3 / 4 : ℝ) * v y ^ 2 + 2 * y,
        fun y ↦ (1 / 4 : ℝ) * deriv (deriv v) y +
          (3 / 2 : ℝ) * (-3 * q (2 * y) ^ 2 - 2 * y) * v y +
          (5 / 8 : ℝ) * v y ^ 3 + y * v y)).2 x = 0 := by
    rw [pi0_snd_apply]
    have heq : (fun y ↦ (-3 * q (2 * y) ^ 2 - 2 * y) +
        (3 / 4 : ℝ) * v y ^ 2 + 2 * y) = fun _ ↦ 0 := by
      ext y; simp only [v]; ring
    rw [heq, deriv_const]
  have h1 : (pi0 v
      (fun y ↦ (-3 * q (2 * y) ^ 2 - 2 * y) + (3 / 4 : ℝ) * v y ^ 2 + 2 * y,
        fun y ↦ (1 / 4 : ℝ) * deriv (deriv v) y +
          (3 / 2 : ℝ) * (-3 * q (2 * y) ^ 2 - 2 * y) * v y +
          (5 / 8 : ℝ) * v y ^ 3 + y * v y)).1 x = 0 := by
    rw [stationaryDWW1_totalDeriv_identity hX hu_reg hv3 0 hc hx]
    have heq : (fun y ↦ (1 / 2 : ℝ) * 0 * v y +
          (1 / 4 : ℝ) * deriv (deriv v) y +
          (3 / 2 : ℝ) * (-3 * q (2 * y) ^ 2 - 2 * y) * v y +
          (5 / 8 : ℝ) * v y ^ 3 + y * v y) =ᶠ[𝓝 x]
        fun _ ↦ 2 * α := by
      filter_upwards [hX.mem_nhds hx] with y hy
      have hvy := hv_ode y hy
      simp only [v] at hvy ⊢
      linarith
    rw [heq.deriv_eq, deriv_const]
  exact ⟨h1, h2⟩

/-- Global specialization of `stationaryDWW1_of_isPainleveIIOn` on `Set.univ`. -/
theorem stationaryDWW1_of_isPainleveII {q : ℝ → ℝ} {α : ℝ} (hq : IsPainleveII q α) :
    IsStationaryDeformedDWW1On
      (fun x ↦ -3 * q (2 * x) ^ 2 - 2 * x)
      (fun x ↦ 2 * q (2 * x))
      univ := by
  simpa using stationaryDWW1_of_isPainleveIIOn (hq.on isOpen_univ)

/-- Non-vacuity witness: the rational functions $v(x) = -2/(2x + 1)$ and
$u(x) = -3/(2x + 1)^2 - 2x - 1$ (from $q(\tau) = -1/\tau$ at $\alpha = 1$, $c = 1$) satisfy the
stationary `(2.12a)` system on $(-1/2, \infty)$. -/
theorem isStationaryDeformedDWW1On_rational_witness :
    IsStationaryDeformedDWW1On
      (fun x ↦ -3 * (-(2 * x + 1)⁻¹) ^ 2 - 2 * x - 1)
      (fun x ↦ 2 * (-(2 * x + 1)⁻¹))
      (Ioi (-(1 / 2 : ℝ))) := by
  have hconn : IsPreconnected (Ioi (-(1 / 2 : ℝ))) := isPreconnected_Ioi
  rw [isStationaryDeformedDWW1On_iff_exists_painleveII hconn]
  refine ⟨isOpen_Ioi, 1, 1, fun τ ↦ -τ⁻¹, ?_, fun x _ ↦ rfl, fun x _ ↦ rfl⟩
  have himg : ((fun x : ℝ ↦ 2 * x + 1) '' Ioi (-(1 / 2 : ℝ))) ⊆ {τ : ℝ | τ ≠ 0} := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [mem_Ioi] at hx
    change 2 * x + 1 ≠ 0
    linarith
  exact isPainleveIIOn_neg_inv.mono himg (isOpen_affineImage 2 1 (by norm_num) isOpen_Ioi)

end Papers.arxiv_2106_07388

end
