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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equivalence Between Stationary Deformed DWW `(2.12c)` and Painlevé III `(1.2)`

Formalization of the third stationary-flow reduction in `main.tex`
(lines 393–463 of `arXiv:2106.07388v2`):

1. **Matrix integrating-factor identity (`main.tex` lines 409–440)**: for general $u \in C^1(X)$
   and $v, a, b \in C^3(X)$,
   $$\begin{pmatrix} b & 0 \\ a & b \end{pmatrix} \pi_2(u, v) \begin{pmatrix} a \\ b \end{pmatrix}
     = \begin{pmatrix}
         (\frac{1}{4} b b_{xx} - \frac{1}{8} b_x^2 + \frac{1}{2} u b^2)_x \\
         (\frac{1}{4} a b_{xx} + \frac{1}{4} b a_{xx} - \frac{1}{4} a_x b_x + u a b +
           \frac{1}{2} v b^2)_x
       \end{pmatrix}.$$
2. **First integrals (`main.tex` lines 441–446)**: passing to $y = x + 1$, $a = 2y$, and
   $z(x) = (x + 1) v(x)$ on an open preconnected domain `X ⊆ (-1, ∞)` where $v \neq 0$,
   stationary `(2.12c)` `(3.4)` is equivalent to the integrated pair
   $$0 = z z_{xx} - \frac{1}{2} z_x^2 + 2 u z^2 + \delta, \qquad
     0 = \frac{1}{2}(x + 1) z_{xx} - \frac{1}{2} z_x + 2(x + 1) u z + \frac{1}{2} v z^2 +
       \frac{1}{2}\beta.$$
3. **Elimination of $u$ (`main.tex` lines 448–452, repaired)**: multiplying the first equation by
   $y = x + 1$, the second by $-z$, and adding eliminates $u$ and yields
   $$(x + 1) z z_{xx} = (x + 1) z_x^2 - z z_x + \frac{1}{x + 1} z^4 + \beta z - 2\delta (x + 1)$$
   together with $u = -\frac{1}{2 z^2}(z z_{xx} - \frac{1}{2} z_x^2 + \delta)$.
4. **Transformation to Painlevé III (`main.tex` lines 454–462)**: under
   $z = \tau q(\tau)$, $x + 1 = \frac{1}{2}\tau^2$ ($\tau = \sqrt{2(x + 1)} > 0$), this single ODE
   transforms into
   $$\tau q q_{\tau\tau} = \tau q_\tau^2 - q q_\tau + 4\tau q^4 + (2\beta) q + (-2\delta)\tau,$$
   i.e. `ODE.IsPainleveIIIOn q 0 (2 * β) 4 (-2 * δ)`, which covers the entire $(\beta', \delta')$
   family `(3.5)` of $P_{\mathrm{III}}(0, \beta', 4, \delta')$ via the linear bijection
   $(\beta', \delta') = (2\beta, -2\delta)$.
5. **Explicit witnesses**: constant Painlevé III witness $q \equiv 1$ ($\beta' = 0, \delta' = -4$)
   and irrational power-law witness $q(\tau) = \tau^{-1/3}$ ($\beta' = -4, \delta' = 0$).

## Main declarations

- `Papers.arxiv_2106_07388.pi2_matrix_integratingFactor`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW3On_iff_firstIntegrals`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW3On_iff_reducedODE`
- `Papers.arxiv_2106_07388.reducedODE_dww3_iff_isPainleveIIIOn`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW3On_iff_exists_painleveIII`
- `Papers.arxiv_2106_07388.stationaryDWW3_of_isPainleveIIIOn`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW3On_const_painleve_witness`
- `Papers.arxiv_2106_07388.isStationaryDeformedDWW3On_rpow_witness`

## Source correspondence

- `main.tex`, and lines 393–463
  (`arXiv:2106.07388v2`).

## Formalization Notes

- In `main.tex` line 451, multiplying line 444 by `y`, line 445 by `-z`, and adding gives
  `y z z_{yy} = y z_y^2 - z z_y + (1/y) z^4 + β z - 2δ y` rather than the printed
  `... + (1/2) β z + α y`. Under `z = τ q, y = (1/2) τ^2` (line 455), this becomes `(3.5)`
  `τ q q_{ττ} = τ q_τ^2 - q q_τ + 4 τ q^4 + β' q + δ' τ` after renaming the arbitrary integration
  constants `(β', δ') = (2β, -2δ)`, preserving the equivalence with `P_{III}` at `α = 0, γ = 4`.
  See `README.md#formalization-notes` and `Papers.arxiv_2106_07388.Errata`.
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

/-! ### 1. Matrix Integrating-Factor Identity (`main.tex` lines 409–440) -/

/-- Exact matrix integrating-factor identity (`main.tex` lines 410–440): for $u \in C^1(X)$ and
$v, a, b \in C^3(X)$ on an open set `X ⊆ ℝ` (in fact $v \in C^1(X)$ suffices), multiplying
$\pi_2(u, v)(a, b)$ on the left by $\begin{pmatrix} b & 0 \\ a & b \end{pmatrix}$ produces a pair
of exact spatial derivatives. -/
theorem pi2_matrix_integratingFactor {u v a b : ℝ → ℝ} {X : Set ℝ} (hX : IsOpen X)
    (hu : ContDiffOn ℝ 1 u X) (hv : ContDiffOn ℝ 1 v X)
    (ha : ContDiffOn ℝ 3 a X) (hb : ContDiffOn ℝ 3 b X) {x : ℝ} (hx : x ∈ X) :
    b x * (pi2 u v (a, b)).1 x =
      deriv (fun y ↦ (1 / 4 : ℝ) * b y * deriv (deriv b) y -
        (1 / 8 : ℝ) * deriv b y ^ 2 + (1 / 2 : ℝ) * u y * b y ^ 2) x ∧
    a x * (pi2 u v (a, b)).1 x + b x * (pi2 u v (a, b)).2 x =
      deriv (fun y ↦ (1 / 4 : ℝ) * a y * deriv (deriv b) y +
        (1 / 4 : ℝ) * b y * deriv (deriv a) y -
        (1 / 4 : ℝ) * deriv a y * deriv b y + u y * a y * b y +
        (1 / 2 : ℝ) * v y * b y ^ 2) x := by
  have ha1 := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hb1 := hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hda2 := ha.deriv_of_isOpen (m := 2) hX (by norm_num)
  have hdb2 := hb.deriv_of_isOpen (m := 2) hX (by norm_num)
  have hda1 := hda2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hdb1 := hdb2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hd2a1 := hda2.deriv_of_isOpen (m := 1) hX (by norm_num)
  have hd2b1 := hdb2.deriv_of_isOpen (m := 1) hX (by norm_num)
  have hux := (hu.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hvx := (hv.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hax := (ha1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hbx := (hb1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hdax := (hda1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hdbx := (hdb1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2ax := (hd2a1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2bx := (hd2b1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
  have hdub : deriv (fun y ↦ u y * b y) x = deriv u x * b x + u x * deriv b x :=
    (hasDerivAt_mul_fun hux.hasDerivAt hbx.hasDerivAt).deriv
  have hdua : deriv (fun y ↦ u y * a y) x = deriv u x * a x + u x * deriv a x :=
    (hasDerivAt_mul_fun hux.hasDerivAt hax.hasDerivAt).deriv
  have hdvb : deriv (fun y ↦ v y * b y) x = deriv v x * b x + v x * deriv b x :=
    (hasDerivAt_mul_fun hvx.hasDerivAt hbx.hasDerivAt).deriv
  constructor
  · have r1 := hasDerivAt_mul_fun (hbx.hasDerivAt.const_mul (1 / 4 : ℝ)) hd2bx.hasDerivAt
    have r2 := (hasDerivAt_mul_fun hdbx.hasDerivAt hdbx.hasDerivAt).const_mul (1 / 8 : ℝ)
    have r3 := hasDerivAt_mul_fun (hux.hasDerivAt.const_mul (1 / 2 : ℝ))
      (hasDerivAt_mul_fun hbx.hasDerivAt hbx.hasDerivAt)
    have heq1 : (fun y ↦ (1 / 4 : ℝ) * b y * deriv (deriv b) y -
          (1 / 8 : ℝ) * deriv b y ^ 2 + (1 / 2 : ℝ) * u y * b y ^ 2) =
        fun y ↦ ((1 / 4 : ℝ) * b y) * deriv (deriv b) y -
          (1 / 8 : ℝ) * (deriv b y * deriv b y) + ((1 / 2 : ℝ) * u y) * (b y * b y) := by
      ext y; ring
    have hrhs1 := (hasDerivAt_add_fun (hasDerivAt_sub_fun r1 r2) r3).deriv
    rw [pi2_fst_apply, hdub, heq1, hrhs1]
    dsimp only
    ring
  · have s1 := hasDerivAt_mul_fun (hax.hasDerivAt.const_mul (1 / 4 : ℝ)) hd2bx.hasDerivAt
    have s2 := hasDerivAt_mul_fun (hbx.hasDerivAt.const_mul (1 / 4 : ℝ)) hd2ax.hasDerivAt
    have s3 := hasDerivAt_mul_fun (hdax.hasDerivAt.const_mul (1 / 4 : ℝ)) hdbx.hasDerivAt
    have s4 := hasDerivAt_mul_fun (hasDerivAt_mul_fun hux.hasDerivAt hax.hasDerivAt) hbx.hasDerivAt
    have s5 := hasDerivAt_mul_fun (hvx.hasDerivAt.const_mul (1 / 2 : ℝ))
      (hasDerivAt_mul_fun hbx.hasDerivAt hbx.hasDerivAt)
    have heq2 : (fun y ↦ (1 / 4 : ℝ) * a y * deriv (deriv b) y +
          (1 / 4 : ℝ) * b y * deriv (deriv a) y -
          (1 / 4 : ℝ) * deriv a y * deriv b y + u y * a y * b y +
          (1 / 2 : ℝ) * v y * b y ^ 2) =
        fun y ↦ (((1 / 4 : ℝ) * a y) * deriv (deriv b) y +
          ((1 / 4 : ℝ) * b y) * deriv (deriv a) y -
          ((1 / 4 : ℝ) * deriv a y) * deriv b y) + (u y * a y) * b y +
          ((1 / 2 : ℝ) * v y) * (b y * b y) := by
      ext y; ring
    have hrhs2 := (hasDerivAt_add_fun
      (hasDerivAt_add_fun (hasDerivAt_sub_fun (hasDerivAt_add_fun s1 s2) s3) s4) s5).deriv
    rw [pi2_fst_apply, pi2_snd_apply, hdub, hdua, hdvb, heq2, hrhs2]
    dsimp only
    ring

/-! ### 2. First Integrals and Elimination of $u$ (`main.tex` lines 441–452) -/

private lemma contDiffOn_one_derivs_of_three {z : ℝ → ℝ} {X : Set ℝ} (hX : IsOpen X)
    (hz3 : ContDiffOn ℝ 3 z X) :
    ContDiffOn ℝ 1 z X ∧ ContDiffOn ℝ 1 (deriv z) X ∧ ContDiffOn ℝ 1 (deriv (deriv z)) X := by
  have hz1 : ContDiffOn ℝ 1 z X := hz3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hdz2 : ContDiffOn ℝ 2 (deriv z) X := hz3.deriv_of_isOpen (m := 2) hX (by norm_num)
  exact ⟨hz1, hdz2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2),
    hdz2.deriv_of_isOpen (m := 1) hX (by norm_num)⟩

/-- Equivalence between stationary `(2.12c)` `(3.4)` on a preconnected open set `X ⊆ (-1, ∞)`
(with $v(x) \neq 0$) and the integrated pair of equations (`main.tex` lines 444–446) in terms of
$z(x) = (x + 1) v(x)$ (noting $\partial_y = \partial_x$ since $y = x + 1$). -/
theorem isStationaryDeformedDWW3On_iff_firstIntegrals {u v : ℝ → ℝ} {X : Set ℝ}
    (hconn : IsPreconnected X) (hX_gt : ∀ x ∈ X, -1 < x) (hv_ne : ∀ x ∈ X, v x ≠ 0) :
    IsStationaryDeformedDWW3On u v X ↔
      IsOpen X ∧ ContDiffOn ℝ 1 u X ∧ ContDiffOn ℝ 3 v X ∧
        ∃ β δ : ℝ, ∀ x ∈ X,
          let z := fun w : ℝ ↦ (w + 1) * v w
          z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 +
            2 * u x * z x ^ 2 + δ = 0 ∧
          (1 / 2 : ℝ) * (x + 1) * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x +
            2 * (x + 1) * u x * z x + (1 / 2 : ℝ) * v x * z x ^ 2 +
            (1 / 2 : ℝ) * β = 0 := by
  rw [isStationaryDeformedDWW3On_iff_pi2]
  refine and_congr_right fun hX ↦ and_congr_right fun hu ↦ and_congr_right fun hv ↦ ?_
  let a : ℝ → ℝ := fun w ↦ 2 + 2 * w
  let z : ℝ → ℝ := fun w ↦ (w + 1) * v w
  have ha_eq : a = fun w ↦ 2 * (w + 1) := by ext w; dsimp only [a]; ring
  have hz_eq : (fun w ↦ v w + w * v w) = z := by ext w; dsimp only [z]; ring
  have ha3 : ContDiffOn ℝ 3 a X := contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
  have hz3 : ContDiffOn ℝ 3 z X := (contDiffOn_id.add contDiffOn_const).mul hv
  have hv1 : ContDiffOn ℝ 1 v X := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  obtain ⟨hz1, hdz1, hd2z1⟩ := contDiffOn_one_derivs_of_three hX hz3
  have hda : deriv a = fun _ ↦ 2 := by
    ext w
    dsimp only [a]
    exact ((hasDerivAt_const w (2 : ℝ)).add ((hasDerivAt_id w).const_mul 2)).congr_deriv
      (by ring) |>.deriv
  have hd2a : deriv (deriv a) = fun _ ↦ 0 := by
    rw [hda]; ext w; exact deriv_const w 2
  have hz_ne : ∀ x ∈ X, z x ≠ 0 := by
    intro x hx
    have hy : x + 1 ≠ 0 := by linarith [hX_gt x hx]
    exact mul_ne_zero hy (hv_ne x hx)
  let F₁ : ℝ → ℝ := fun y ↦ (1 / 4 : ℝ) * z y * deriv (deriv z) y -
    (1 / 8 : ℝ) * deriv z y ^ 2 + (1 / 2 : ℝ) * u y * z y ^ 2
  let F₂ : ℝ → ℝ := fun y ↦ (1 / 4 : ℝ) * a y * deriv (deriv z) y +
    (1 / 4 : ℝ) * z y * deriv (deriv a) y -
    (1 / 4 : ℝ) * deriv a y * deriv z y + u y * a y * z y +
    (1 / 2 : ℝ) * v y * z y ^ 2
  have hF₂_simp : ∀ y, F₂ y = (1 / 2 : ℝ) * (y + 1) * deriv (deriv z) y -
      (1 / 2 : ℝ) * deriv z y + 2 * (y + 1) * u y * z y + (1 / 2 : ℝ) * v y * z y ^ 2 := by
    intro y
    dsimp only [F₂]
    rw [hd2a, hda]
    dsimp only [a]
    ring
  constructor
  · intro hpi
    have hF₁_diff : DifferentiableOn ℝ F₁ X :=
      ((((contDiffOn_const.mul hz1).mul hd2z1).sub
        (contDiffOn_const.mul (hdz1.pow 2))).add
        ((contDiffOn_const.mul hu).mul (hz1.pow 2))).differentiableOn one_ne_zero
    have hF₂_diff : DifferentiableOn ℝ F₂ X := by
      have hexpr : ContDiffOn ℝ 1 (fun y ↦ (1 / 2 : ℝ) * (y + 1) * deriv (deriv z) y -
          (1 / 2 : ℝ) * deriv z y + 2 * (y + 1) * u y * z y + (1 / 2 : ℝ) * v y * z y ^ 2) X :=
        ((((contDiffOn_const.mul (contDiffOn_id.add contDiffOn_const)).mul hd2z1).sub
          (contDiffOn_const.mul hdz1)).add
          (((contDiffOn_const.mul (contDiffOn_id.add contDiffOn_const)).mul hu).mul hz1)).add
          ((contDiffOn_const.mul hv1).mul (hz1.pow 2))
      exact (hexpr.congr fun y _ ↦ hF₂_simp y).differentiableOn one_ne_zero
    have hF₁_d0 : X.EqOn (deriv F₁) 0 := by
      intro x hx
      have hmat := (pi2_matrix_integratingFactor hX hu hv1 ha3 hz3 hx).1
      have h1 := (hpi x hx).1
      rw [hz_eq] at h1
      change (pi2 u v (a, z)).1 x = 0 at h1
      rw [h1, mul_zero] at hmat
      exact hmat.symm
    have hF₂_d0 : X.EqOn (deriv F₂) 0 := by
      intro x hx
      have hmat := (pi2_matrix_integratingFactor hX hu hv1 ha3 hz3 hx).2
      obtain ⟨h1, h2⟩ := hpi x hx
      rw [hz_eq] at h1 h2
      change (pi2 u v (a, z)).1 x = 0 at h1
      change (pi2 u v (a, z)).2 x = 0 at h2
      rw [h1, h2, mul_zero, mul_zero, add_zero] at hmat
      exact hmat.symm
    obtain ⟨c₁, hc₁⟩ := hX.exists_is_const_of_deriv_eq_zero hconn hF₁_diff hF₁_d0
    obtain ⟨c₂, hc₂⟩ := hX.exists_is_const_of_deriv_eq_zero hconn hF₂_diff hF₂_d0
    refine ⟨-2 * c₂, -4 * c₁, fun x hx ↦ ⟨?_, ?_⟩⟩
    · have h1 := hc₁ x hx
      dsimp only [F₁, z] at h1 ⊢
      linarith
    · have h2 := hc₂ x hx
      rw [hF₂_simp x] at h2
      dsimp only [z] at h2 ⊢
      linarith
  · rintro ⟨β, δ, hint⟩ x hx
    rw [hz_eq]
    have hmat := pi2_matrix_integratingFactor hX hu hv1 ha3 hz3 hx
    have hF₁_const : F₁ =ᶠ[𝓝 x] fun _ ↦ -(1 / 4 : ℝ) * δ := by
      filter_upwards [hX.mem_nhds hx] with y hy
      have h1 := (hint y hy).1
      dsimp only [F₁, z] at h1 ⊢
      linarith
    have hF₂_const : F₂ =ᶠ[𝓝 x] fun _ ↦ -(1 / 2 : ℝ) * β := by
      filter_upwards [hX.mem_nhds hx] with y hy
      have h2 := (hint y hy).2
      rw [hF₂_simp y]
      dsimp only [z] at h2 ⊢
      linarith
    have hdF₁ : deriv F₁ x = 0 := by rw [hF₁_const.deriv_eq, deriv_const]
    have hdF₂ : deriv F₂ x = 0 := by rw [hF₂_const.deriv_eq, deriv_const]
    have hp1 : (pi2 u v (a, z)).1 x = 0 := by
      have hm1 := hmat.1
      change z x * (pi2 u v (a, z)).1 x = deriv F₁ x at hm1
      rw [hdF₁] at hm1
      exact (mul_eq_zero.mp hm1).resolve_left (hz_ne x hx)
    have hp2 : (pi2 u v (a, z)).2 x = 0 := by
      have hm2 := hmat.2
      change a x * (pi2 u v (a, z)).1 x + z x * (pi2 u v (a, z)).2 x = deriv F₂ x at hm2
      rw [hp1, mul_zero, zero_add, hdF₂] at hm2
      exact (mul_eq_zero.mp hm2).resolve_left (hz_ne x hx)
    exact ⟨hp1, hp2⟩

/-- Elimination of $u$ (`main.tex` lines 448–452, repaired): stationary `(2.12c)` on a preconnected
open set `X ⊆ (-1, ∞)` with $v \neq 0$ is equivalent to the single second-order ODE
$$(x + 1) z z_{xx} = (x + 1) z_x^2 - z z_x + \frac{1}{x + 1} z^4 + \beta z - 2\delta (x + 1)$$
for $z(x) = (x + 1) v(x)$ together with the algebraic reconstruction of $u$. -/
theorem isStationaryDeformedDWW3On_iff_reducedODE {u v : ℝ → ℝ} {X : Set ℝ}
    (hconn : IsPreconnected X) (hX_gt : ∀ x ∈ X, -1 < x) (hv_ne : ∀ x ∈ X, v x ≠ 0) :
    IsStationaryDeformedDWW3On u v X ↔
      IsOpen X ∧ ContDiffOn ℝ 3 v X ∧
        ∃ β δ : ℝ,
          let z := fun w : ℝ ↦ (w + 1) * v w
          (∀ x ∈ X, u x = -(z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 + δ) /
            (2 * z x ^ 2)) ∧
          (∀ x ∈ X, (x + 1) * z x * deriv (deriv z) x =
            (x + 1) * deriv z x ^ 2 - z x * deriv z x +
            (x + 1)⁻¹ * z x ^ 4 + β * z x - 2 * δ * (x + 1)) := by
  rw [isStationaryDeformedDWW3On_iff_firstIntegrals hconn hX_gt hv_ne]
  let z : ℝ → ℝ := fun w ↦ (w + 1) * v w
  have hz_ne : ∀ x ∈ X, z x ≠ 0 := by
    intro x hx
    exact mul_ne_zero (by linarith [hX_gt x hx]) (hv_ne x hx)
  constructor
  · rintro ⟨hX, _, hv, β, δ, hint⟩
    refine ⟨hX, hv, β, δ, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨h1, _⟩ := hint x hx
      have h2z2 : 2 * z x ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (hz_ne x hx))
      rw [eq_div_iff h2z2]
      dsimp only [z] at h1 ⊢
      linarith
    · obtain ⟨h1, h2⟩ := hint x hx
      have hy_ne : x + 1 ≠ 0 := by linarith [hX_gt x hx]
      have hzx : z x ≠ 0 := hz_ne x hx
      have hv_eq : v x = (x + 1)⁻¹ * z x := by
        dsimp only [z]
        rw [inv_mul_cancel_left₀ hy_ne]
      dsimp only [z] at h1 h2
      change (x + 1) * z x * deriv (deriv z) x =
        (x + 1) * deriv z x ^ 2 - z x * deriv z x +
        (x + 1)⁻¹ * z x ^ 4 + β * z x - 2 * δ * (x + 1)
      have hcomb : (x + 1) * (z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 +
            2 * u x * z x ^ 2 + δ) -
          z x * ((1 / 2 : ℝ) * (x + 1) * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x +
            2 * (x + 1) * u x * z x + (1 / 2 : ℝ) * v x * z x ^ 2 + (1 / 2 : ℝ) * β) = 0 := by
        rw [h1, h2, mul_zero, mul_zero, sub_self]
      rw [hv_eq] at hcomb
      linear_combination 2 * hcomb
  · rintro ⟨hX, hv, β, δ, hu_eq, hz_ode⟩
    have hz3 : ContDiffOn ℝ 3 z X := (contDiffOn_id.add contDiffOn_const).mul hv
    obtain ⟨hz1, hdz1, hd2z1⟩ := contDiffOn_one_derivs_of_three hX hz3
    have hnum : ContDiffOn ℝ 1 (fun x ↦ -(z x * deriv (deriv z) x -
        (1 / 2 : ℝ) * deriv z x ^ 2 + δ)) X :=
      (((hz1.mul hd2z1).sub ((contDiffOn_const (c := (1 / 2 : ℝ))).mul (hdz1.pow 2))).add
        (contDiffOn_const (c := δ))).neg
    have hden : ContDiffOn ℝ 1 (fun x ↦ 2 * z x ^ 2) X :=
      (contDiffOn_const (c := (2 : ℝ))).mul (hz1.pow 2)
    have hu_reg : ContDiffOn ℝ 1 u X :=
      (hnum.div hden fun x hx ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hz_ne x hx))).congr
        fun x hx ↦ hu_eq x hx
    refine ⟨hX, hu_reg, hv, β, δ, fun x hx ↦ ?_⟩
    have hzx : z x ≠ 0 := hz_ne x hx
    have h2z2 : 2 * z x ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hzx)
    have h1 : z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 +
        2 * u x * z x ^ 2 + δ = 0 := by
      have hu_x := hu_eq x hx
      dsimp only [z] at hu_x ⊢
      have hmul : u x * (2 * ((x + 1) * v x) ^ 2) =
          -(((x + 1) * v x) * deriv (deriv fun w ↦ (w + 1) * v w) x -
            (1 / 2 : ℝ) * deriv (fun w ↦ (w + 1) * v w) x ^ 2 + δ) :=
        (eq_div_iff h2z2).mp hu_x
      linarith
    refine ⟨h1, ?_⟩
    have hy_ne : x + 1 ≠ 0 := by linarith [hX_gt x hx]
    have hv_eq : v x = (x + 1)⁻¹ * z x := by
      dsimp only [z]; rw [inv_mul_cancel_left₀ hy_ne]
    have hode := hz_ode x hx
    have hcomb : z x * ((1 / 2 : ℝ) * (x + 1) * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x +
        2 * (x + 1) * u x * z x + (1 / 2 : ℝ) * v x * z x ^ 2 + (1 / 2 : ℝ) * β) = 0 := by
      rw [hv_eq]
      dsimp only [z] at h1 hode ⊢
      linear_combination (x + 1) * h1 - (1 / 2 : ℝ) * hode
    exact (mul_eq_zero.mp hcomb).resolve_left hzx

/-! ### 3. Transformation $z = \tau q$, $y = \frac{1}{2}\tau^2$ to Painlevé III `(3.5)` -/

private lemma isOpen_sqrtTwoShiftImage {X : Set ℝ} (hX : IsOpen X) (hX_gt : ∀ x ∈ X, -1 < x) :
    IsOpen ((fun x : ℝ ↦ Real.sqrt (2 * (x + 1))) '' X) := by
  have heq : ((fun x : ℝ ↦ Real.sqrt (2 * (x + 1))) '' X) =
      Ioi (0 : ℝ) ∩ {τ : ℝ | (1 / 2 : ℝ) * τ ^ 2 - 1 ∈ X} := by
    ext τ
    simp only [mem_image, mem_inter_iff, mem_Ioi]
    change (∃ x ∈ X, Real.sqrt (2 * (x + 1)) = τ) ↔ 0 < τ ∧ (1 / 2 : ℝ) * τ ^ 2 - 1 ∈ X
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hpos : 0 < 2 * (x + 1) := by linarith [hX_gt x hx]
      refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
      have hsq : Real.sqrt (2 * (x + 1)) ^ 2 = 2 * (x + 1) := Real.sq_sqrt hpos.le
      convert hx using 1
      rw [hsq]
      ring
    · rintro ⟨hτ, hx⟩
      refine ⟨(1 / 2 : ℝ) * τ ^ 2 - 1, hx, ?_⟩
      have h1 : 2 * ((1 / 2 : ℝ) * τ ^ 2 - 1 + 1) = τ ^ 2 := by ring
      rw [h1, Real.sqrt_sq hτ.le]
  rw [heq]
  exact isOpen_Ioi.inter
    (hX.preimage (((continuous_const.mul (continuous_id.pow 2)).sub continuous_const)))

private lemma contDiffOn_sqrt_pos : ContDiffOn ℝ 3 Real.sqrt (Ioi 0) := by
  have h : ContDiffOn ℝ 3 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (Ioi 0) :=
    contDiffOn_id.rpow_const_of_ne fun _ ht ↦ ne_of_gt ht
  exact h.congr fun t _ ↦ Real.sqrt_eq_rpow t

/-- Under $z(\tau) = \tau q(\tau)$ and $x + 1 = \frac{1}{2}\tau^2$ (`main.tex` lines 454–462),
$z(x)$ satisfies the reduced stationary `(2.12c)` ODE on `X ⊆ (-1, ∞)` (with $z \neq 0$) if and
only if $q(\tau) = \tau^{-1} z(\frac{1}{2}\tau^2 - 1)$ satisfies
`ODE.IsPainleveIIIOn q 0 (2 * β) 4 (-2 * δ)` on `(fun x ↦ Real.sqrt (2 * (x + 1))) '' X`. -/
theorem reducedODE_dww3_iff_isPainleveIIIOn {z : ℝ → ℝ} {X : Set ℝ} (hX : IsOpen X)
    (hX_gt : ∀ x ∈ X, -1 < x) (hz_ne : ∀ x ∈ X, z x ≠ 0) (β δ : ℝ) :
    (ContDiffOn ℝ 3 z X ∧ ∀ x ∈ X,
      (x + 1) * z x * deriv (deriv z) x =
        (x + 1) * deriv z x ^ 2 - z x * deriv z x +
          (x + 1)⁻¹ * z x ^ 4 + β * z x - 2 * δ * (x + 1)) ↔
    IsPainleveIIIOn (fun τ ↦ τ⁻¹ * z ((1 / 2 : ℝ) * τ ^ 2 - 1)) 0 (2 * β) 4 (-2 * δ)
      ((fun x : ℝ ↦ Real.sqrt (2 * (x + 1))) '' X) := by
  let S : Set ℝ := (fun x : ℝ ↦ Real.sqrt (2 * (x + 1))) '' X
  let φ : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * τ ^ 2 - 1
  let ψ : ℝ → ℝ := fun x ↦ Real.sqrt (2 * (x + 1))
  let q : ℝ → ℝ := fun τ ↦ τ⁻¹ * z (φ τ)
  have hS : IsOpen S := isOpen_sqrtTwoShiftImage hX hX_gt
  have hS_pos : ∀ τ ∈ S, 0 < τ := by
    rintro _ ⟨x, hx, rfl⟩
    exact Real.sqrt_pos.mpr (by linarith [hX_gt x hx])
  have hmemS : ∀ {τ : ℝ}, τ ∈ S ↔ 0 < τ ∧ φ τ ∈ X := by
    intro τ
    simp only [S, φ, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hpos : 0 < 2 * (x + 1) := by linarith [hX_gt x hx]
      refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
      rw [Real.sq_sqrt hpos.le]
      convert hx using 1; ring
    · rintro ⟨hτ, hx⟩
      refine ⟨φ τ, hx, ?_⟩
      dsimp only [φ]
      have h1 : 2 * ((1 / 2 : ℝ) * τ ^ 2 - 1 + 1) = τ ^ 2 := by ring
      rw [h1, Real.sqrt_sq hτ.le]
  have hφ_cd : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n φ :=
    (contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const
  constructor
  · rintro ⟨hz3, hz_ode⟩
    have hz2 : ContDiffOn ℝ 2 z X := hz3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have hz1 : ContDiffOn ℝ 1 z X := hz3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hdz2 : ContDiffOn ℝ 2 (deriv z) X := hz3.deriv_of_isOpen (m := 2) hX (by norm_num)
    have hdz1 : ContDiffOn ℝ 1 (deriv z) X := hdz2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hmaps : MapsTo φ S X := fun τ hτ ↦ (hmemS.mp hτ).2
    have hq_reg : ContDiffOn ℝ 2 q S :=
      (contDiffOn_id.inv fun τ hτ ↦ ne_of_gt (hS_pos τ hτ)).mul (hz2.comp hφ_cd.contDiffOn hmaps)
    rw [isPainleveIIIOn_iff]
    refine ⟨hS, hq_reg, fun τ hτ ↦ ?_⟩
    have hτ_pos : 0 < τ := hS_pos τ hτ
    have hτ_ne : τ ≠ 0 := hτ_pos.ne'
    have hx : φ τ ∈ X := (hmemS.mp hτ).2
    have hd1_on : ∀ s ∈ S, deriv q s = -s ^ (-2 : ℤ) * z (φ s) + deriv z (φ s) := by
      intro s hs
      have hs_pos : 0 < s := hS_pos s hs
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hxs : φ s ∈ X := (hmemS.mp hs).2
      have hzs : DifferentiableAt ℝ z (φ s) :=
        (hz1.contDiffAt (hX.mem_nhds hxs)).differentiableAt one_ne_zero
      have hφ_d : HasDerivAt φ s s := by
        dsimp only [φ]
        have hid : HasDerivAt (fun w : ℝ ↦ w) 1 s := hasDerivAt_id s
        have hsq_d : HasDerivAt (fun w : ℝ ↦ w ^ 2) (1 * s + s * 1) s := by
          simpa only [sq] using hasDerivAt_mul_fun hid hid
        exact ((hsq_d.const_mul (1 / 2 : ℝ)).sub_const 1).congr_deriv (by ring)
      have hz_comp : HasDerivAt (z ∘ φ) (deriv z (φ s) * s) s := hzs.hasDerivAt.comp s hφ_d
      have hinv_d : HasDerivAt (fun w : ℝ ↦ w⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs_ne
      have hprod : HasDerivAt q (-(s ^ 2)⁻¹ * z (φ s) + s⁻¹ * (deriv z (φ s) * s)) s :=
        hasDerivAt_mul_fun hinv_d hz_comp
      rw [hprod.deriv, zpow_neg, zpow_two]
      have hcancel : s⁻¹ * (deriv z (φ s) * s) = deriv z (φ s) := by field_simp [hs_ne]
      rw [hcancel]
      ring
    have hd1_ev : deriv q =ᶠ[𝓝 τ] fun s ↦ -s ^ (-2 : ℤ) * z (φ s) + deriv z (φ s) := by
      filter_upwards [hS.mem_nhds hτ] with s hs
      exact hd1_on s hs
    have hzs : DifferentiableAt ℝ z (φ τ) :=
      (hz1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
    have hdzs : DifferentiableAt ℝ (deriv z) (φ τ) :=
      (hdz1.contDiffAt (hX.mem_nhds hx)).differentiableAt one_ne_zero
    have hφ_d : HasDerivAt φ τ τ := by
      dsimp only [φ]
      have hid : HasDerivAt (fun w : ℝ ↦ w) 1 τ := hasDerivAt_id τ
      have hsq_d : HasDerivAt (fun w : ℝ ↦ w ^ 2) (1 * τ + τ * 1) τ := by
        simpa only [sq] using hasDerivAt_mul_fun hid hid
      exact ((hsq_d.const_mul (1 / 2 : ℝ)).sub_const 1).congr_deriv (by ring)
    have hz_comp : HasDerivAt (z ∘ φ) (deriv z (φ τ) * τ) τ := hzs.hasDerivAt.comp τ hφ_d
    have hdz_comp : HasDerivAt (deriv z ∘ φ) (deriv (deriv z) (φ τ) * τ) τ :=
      hdzs.hasDerivAt.comp τ hφ_d
    have hzpow_d : HasDerivAt (fun s : ℝ ↦ -s ^ (-2 : ℤ)) (2 * τ ^ (-3 : ℤ)) τ :=
      ((hasDerivAt_zpow (-2 : ℤ) τ (Or.inl hτ_ne)).neg).congr_deriv (by push_cast; ring)
    have hd2_has : HasDerivAt (fun s ↦ -s ^ (-2 : ℤ) * (z ∘ φ) s + (deriv z ∘ φ) s)
        ((2 * τ ^ (-3 : ℤ)) * z (φ τ) + (-τ ^ (-2 : ℤ)) * (deriv z (φ τ) * τ) +
          deriv (deriv z) (φ τ) * τ) τ :=
      hasDerivAt_add_fun (hasDerivAt_mul_fun hzpow_d hz_comp) hdz_comp
    have hd2q : deriv (deriv q) τ =
        (2 * τ ^ (-3 : ℤ)) * z (φ τ) + (-τ ^ (-2 : ℤ)) * (deriv z (φ τ) * τ) +
          deriv (deriv z) (φ τ) * τ :=
      (hd2_has.congr_of_eventuallyEq hd1_ev).deriv
    have hd1q := hd1_on τ hτ
    have hz_eq_ode := hz_ode (φ τ) hx
    have hφ_shift : φ τ + 1 = (1 / 2 : ℝ) * τ ^ 2 := by dsimp only [φ]; ring
    rw [hφ_shift] at hz_eq_ode
    have hq_def : q τ = τ⁻¹ * z (φ τ) := rfl
    change τ * q τ * deriv (deriv q) τ =
      τ * deriv q τ ^ 2 - q τ * deriv q τ + 4 * τ * q τ ^ 4 + 0 * q τ ^ 3 +
        2 * β * q τ + -2 * δ * τ
    rw [hd2q, hd1q, hq_def]
    simp only [zpow_neg, zpow_ofNat]
    have hτ2_ne : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ_ne
    have hlin_ode : τ ^ 2 * z (φ τ) * deriv (deriv z) (φ τ) =
        τ ^ 2 * deriv z (φ τ) ^ 2 - 2 * z (φ τ) * deriv z (φ τ) +
        4 * (τ ^ 2)⁻¹ * z (φ τ) ^ 4 + 2 * β * z (φ τ) - 2 * δ * τ ^ 2 := by
      have hinv2 : ((1 / 2 : ℝ) * τ ^ 2)⁻¹ = 2 * (τ ^ 2)⁻¹ := by field_simp [hτ2_ne]
      rw [hinv2] at hz_eq_ode
      linarith
    calc τ * (τ⁻¹ * z (φ τ)) *
          (2 * (τ ^ 3)⁻¹ * z (φ τ) + -(τ ^ 2)⁻¹ * (deriv z (φ τ) * τ) +
            deriv (deriv z) (φ τ) * τ)
      _ = 2 * (τ ^ 3)⁻¹ * z (φ τ) ^ 2 - τ⁻¹ * z (φ τ) * deriv z (φ τ) +
            τ⁻¹ * (τ ^ 2 * z (φ τ) * deriv (deriv z) (φ τ)) := by
          field_simp [hτ_ne]
          ring
      _ = 2 * (τ ^ 3)⁻¹ * z (φ τ) ^ 2 - τ⁻¹ * z (φ τ) * deriv z (φ τ) +
            τ⁻¹ * (τ ^ 2 * deriv z (φ τ) ^ 2 - 2 * z (φ τ) * deriv z (φ τ) +
              4 * (τ ^ 2)⁻¹ * z (φ τ) ^ 4 + 2 * β * z (φ τ) - 2 * δ * τ ^ 2) := by
          rw [hlin_ode]
      _ = τ * (-(τ ^ 2)⁻¹ * z (φ τ) + deriv z (φ τ)) ^ 2 -
            τ⁻¹ * z (φ τ) * (-(τ ^ 2)⁻¹ * z (φ τ) + deriv z (φ τ)) +
            4 * τ * (τ⁻¹ * z (φ τ)) ^ 4 + 0 * (τ⁻¹ * z (φ τ)) ^ 3 +
            2 * β * (τ⁻¹ * z (φ τ)) + -2 * δ * τ := by
          field_simp [hτ_ne]
          ring
  · intro hq
    have hq_ne : ∀ τ ∈ S, q τ ≠ 0 := by
      intro τ hτ
      have hτ_ne : τ ≠ 0 := (hS_pos τ hτ).ne'
      exact mul_ne_zero (inv_ne_zero hτ_ne) (hz_ne (φ τ) (hmemS.mp hτ).2)
    have hτ0_ne : ∀ τ ∈ S, τ ≠ 0 := fun τ hτ ↦ (hS_pos τ hτ).ne'
    have hq3 : ContDiffOn ℝ 3 q S := hq.contDiffOn_nat_of_ne_zero hτ0_ne hq_ne 3
    have hmaps_ψ : MapsTo ψ X S := fun x hx ↦ ⟨x, hx, rfl⟩
    have hψ_cd : ContDiffOn ℝ 3 ψ X := by
      have hlin : ContDiffOn ℝ 3 (fun x : ℝ ↦ 2 * (x + 1)) X :=
        contDiffOn_const.mul (contDiffOn_id.add contDiffOn_const)
      have hmaps_pos : MapsTo (fun x : ℝ ↦ 2 * (x + 1)) X (Ioi 0) := by
        intro x hx; simp only [mem_Ioi]; linarith [hX_gt x hx]
      exact contDiffOn_sqrt_pos.comp hlin hmaps_pos
    have hz_eq_q : ∀ x ∈ X, z x = ψ x * q (ψ x) := by
      intro x hx
      have hpos : 0 < 2 * (x + 1) := by linarith [hX_gt x hx]
      have hψ_pos : 0 < ψ x := Real.sqrt_pos.mpr hpos
      have hφψ : φ (ψ x) = x := by
        dsimp only [φ, ψ]
        rw [Real.sq_sqrt hpos.le]; ring
      dsimp only [q]
      rw [hφψ, mul_inv_cancel_left₀ hψ_pos.ne']
    have hz3 : ContDiffOn ℝ 3 z X :=
      (hψ_cd.mul (hq3.comp hψ_cd hmaps_ψ)).congr hz_eq_q
    refine ⟨hz3, fun x hx ↦ ?_⟩
    set τ := ψ x with hτ_def
    have hpos : 0 < 2 * (x + 1) := by linarith [hX_gt x hx]
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hpos
    have hτ_ne : τ ≠ 0 := hτ_pos.ne'
    have hτS : τ ∈ S := ⟨x, hx, rfl⟩
    have hφτ : (1 / 2 : ℝ) * τ ^ 2 - 1 = x := by
      dsimp only [τ, ψ]; rw [Real.sq_sqrt hpos.le]; ring
    have hx1 : x + 1 = (1 / 2 : ℝ) * τ ^ 2 := by linarith [hφτ]
    have hq1 : ContDiffOn ℝ 1 q S := hq.contDiffOn.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hdq1 : ContDiffOn ℝ 1 (deriv q) S :=
      hq.contDiffOn.deriv_of_isOpen (m := 1) hS (by norm_num)
    have hdz_on : ∀ w ∈ X, deriv z w = (ψ w)⁻¹ * q (ψ w) + deriv q (ψ w) := by
      intro w hw
      have hw_pos : 0 < 2 * (w + 1) := by linarith [hX_gt w hw]
      have hψw_pos : 0 < ψ w := Real.sqrt_pos.mpr hw_pos
      have hψw_ne : ψ w ≠ 0 := hψw_pos.ne'
      have hψ_d : HasDerivAt ψ (ψ w)⁻¹ w := by
        dsimp only [ψ]
        have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (t + 1)) 2 w :=
          (((hasDerivAt_id w).add_const 1).const_mul 2).congr_deriv (by ring)
        exact ((Real.hasDerivAt_sqrt hw_pos.ne').comp w hlin).congr_deriv (by field_simp [hψw_ne])
      have hqw : DifferentiableAt ℝ q (ψ w) :=
        (hq1.contDiffAt (hS.mem_nhds ⟨w, hw, rfl⟩)).differentiableAt one_ne_zero
      have hq_comp : HasDerivAt (q ∘ ψ) (deriv q (ψ w) * (ψ w)⁻¹) w := hqw.hasDerivAt.comp w hψ_d
      have hprod : HasDerivAt (fun t ↦ ψ t * (q ∘ ψ) t)
          ((ψ w)⁻¹ * q (ψ w) + ψ w * (deriv q (ψ w) * (ψ w)⁻¹)) w :=
        hasDerivAt_mul_fun hψ_d hq_comp
      have hev : z =ᶠ[𝓝 w] fun t ↦ ψ t * (q ∘ ψ) t := by
        filter_upwards [hX.mem_nhds hw] with t ht
        exact hz_eq_q t ht
      rw [(hprod.congr_of_eventuallyEq hev).deriv]
      have hcancel : ψ w * (deriv q (ψ w) * (ψ w)⁻¹) = deriv q (ψ w) := by field_simp [hψw_ne]
      rw [hcancel]
    have hdz_ev : deriv z =ᶠ[𝓝 x] fun w ↦ (ψ w)⁻¹ * q (ψ w) + deriv q (ψ w) := by
      filter_upwards [hX.mem_nhds hx] with w hw
      exact hdz_on w hw
    have hψ_d : HasDerivAt ψ τ⁻¹ x := by
      dsimp only [ψ, τ]
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (t + 1)) 2 x :=
        (((hasDerivAt_id x).add_const 1).const_mul 2).congr_deriv (by ring)
      exact ((Real.hasDerivAt_sqrt hpos.ne').comp x hlin).congr_deriv (by field_simp [hτ_ne])
    have hqx_diff : DifferentiableAt ℝ q τ :=
      (hq1.contDiffAt (hS.mem_nhds hτS)).differentiableAt one_ne_zero
    have hdqx_diff : DifferentiableAt ℝ (deriv q) τ :=
      (hdq1.contDiffAt (hS.mem_nhds hτS)).differentiableAt one_ne_zero
    have hinv_comp : HasDerivAt (fun w ↦ (ψ w)⁻¹) (-(τ ^ 2)⁻¹ * τ⁻¹) x :=
      (hasDerivAt_inv hτ_ne).comp x hψ_d
    have hq_comp : HasDerivAt (q ∘ ψ) (deriv q τ * τ⁻¹) x := hqx_diff.hasDerivAt.comp x hψ_d
    have hdq_comp : HasDerivAt (deriv q ∘ ψ) (deriv (deriv q) τ * τ⁻¹) x :=
      hdqx_diff.hasDerivAt.comp x hψ_d
    have hd2z_has : HasDerivAt (fun w ↦ (ψ w)⁻¹ * (q ∘ ψ) w + (deriv q ∘ ψ) w)
        ((-(τ ^ 2)⁻¹ * τ⁻¹) * q τ + τ⁻¹ * (deriv q τ * τ⁻¹) + deriv (deriv q) τ * τ⁻¹) x :=
      hasDerivAt_add_fun (hasDerivAt_mul_fun hinv_comp hq_comp) hdq_comp
    have hd2z : deriv (deriv z) x =
        (-(τ ^ 2)⁻¹ * τ⁻¹) * q τ + τ⁻¹ * (deriv q τ * τ⁻¹) + deriv (deriv q) τ * τ⁻¹ :=
      (hd2z_has.congr_of_eventuallyEq hdz_ev).deriv
    have hdz := hdz_on x hx
    change deriv z x = τ⁻¹ * q τ + deriv q τ at hdz
    have hzx : z x = τ * q τ := hz_eq_q x hx
    have hq_ode := hq.eq hτS
    change τ * q τ * deriv (deriv q) τ =
      τ * deriv q τ ^ 2 - q τ * deriv q τ + 4 * τ * q τ ^ 4 + 0 * q τ ^ 3 +
        2 * β * q τ + -2 * δ * τ at hq_ode
    rw [hx1, hzx, hdz, hd2z]
    have hinv2 : ((1 / 2 : ℝ) * τ ^ 2)⁻¹ = 2 * (τ ^ 2)⁻¹ := by
      have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ_ne
      field_simp [hτ2]
    rw [hinv2]
    calc (1 / 2 : ℝ) * τ ^ 2 * (τ * q τ) *
          (-(τ ^ 2)⁻¹ * τ⁻¹ * q τ + τ⁻¹ * (deriv q τ * τ⁻¹) + deriv (deriv q) τ * τ⁻¹)
      _ = -(1 / 2 : ℝ) * q τ ^ 2 + (1 / 2 : ℝ) * τ * q τ * deriv q τ +
            (1 / 2 : ℝ) * τ * (τ * q τ * deriv (deriv q) τ) := by
          field_simp [hτ_ne]
      _ = -(1 / 2 : ℝ) * q τ ^ 2 + (1 / 2 : ℝ) * τ * q τ * deriv q τ +
            (1 / 2 : ℝ) * τ * (τ * deriv q τ ^ 2 - q τ * deriv q τ +
              4 * τ * q τ ^ 4 + 0 * q τ ^ 3 + 2 * β * q τ + -2 * δ * τ) := by
          rw [hq_ode]
      _ = (1 / 2 : ℝ) * τ ^ 2 * (τ⁻¹ * q τ + deriv q τ) ^ 2 -
            τ * q τ * (τ⁻¹ * q τ + deriv q τ) +
            2 * (τ ^ 2)⁻¹ * (τ * q τ) ^ 4 + β * (τ * q τ) -
            2 * δ * ((1 / 2 : ℝ) * τ ^ 2) := by
          field_simp [hτ_ne]
          ring

/-- Full two-way equivalence between nowhere-vanishing stationary solutions `(u, v)` of `(2.12c)`
on a preconnected open set `X ⊆ (-1, ∞)` and nowhere-vanishing local solutions of the third
Painlevé equation $P_{\mathrm{III}}(0, \beta', 4, \delta')$ `(3.5)` (`main.tex` lines 393–463). -/
theorem isStationaryDeformedDWW3On_iff_exists_painleveIII {u v : ℝ → ℝ} {X : Set ℝ}
    (hconn : IsPreconnected X) (hX_gt : ∀ x ∈ X, -1 < x) (hv_ne : ∀ x ∈ X, v x ≠ 0) :
    IsStationaryDeformedDWW3On u v X ↔
      IsOpen X ∧ ∃ β' δ' : ℝ, ∃ q : ℝ → ℝ,
        IsPainleveIIIOn q 0 β' 4 δ' ((fun x : ℝ ↦ Real.sqrt (2 * (x + 1))) '' X) ∧
        (∀ x ∈ X, v x = (x + 1)⁻¹ * Real.sqrt (2 * (x + 1)) * q (Real.sqrt (2 * (x + 1)))) ∧
        (∀ x ∈ X,
          let z := fun w : ℝ ↦ (w + 1) * v w
          u x = -(z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 - (1 / 2 : ℝ) * δ') /
            (2 * z x ^ 2)) := by
  rw [isStationaryDeformedDWW3On_iff_reducedODE hconn hX_gt hv_ne]
  let z : ℝ → ℝ := fun w ↦ (w + 1) * v w
  have hz_ne : ∀ x ∈ X, z x ≠ 0 := by
    intro x hx; exact mul_ne_zero (by linarith [hX_gt x hx]) (hv_ne x hx)
  constructor
  · rintro ⟨hX, hv3, β, δ, hu_eq, hz_ode⟩
    have hz3 : ContDiffOn ℝ 3 z X := (contDiffOn_id.add contDiffOn_const).mul hv3
    have hq := (reducedODE_dww3_iff_isPainleveIIIOn (z := z) hX hX_gt hz_ne β δ).mp ⟨hz3, hz_ode⟩
    refine ⟨hX, 2 * β, -2 * δ, fun τ ↦ τ⁻¹ * z ((1 / 2 : ℝ) * τ ^ 2 - 1), hq,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only
      have hpos : 0 < 2 * (x + 1) := by linarith [hX_gt x hx]
      have hsqrt_ne : Real.sqrt (2 * (x + 1)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hy_ne : x + 1 ≠ 0 := by linarith [hX_gt x hx]
      have hsq : (1 / 2 : ℝ) * Real.sqrt (2 * (x + 1)) ^ 2 - 1 = x := by
        rw [Real.sq_sqrt hpos.le]; ring
      rw [hsq]
      dsimp only [z]
      calc v x = (1 * 1) * v x := by ring
        _ = ((x + 1)⁻¹ * (x + 1) *
              (Real.sqrt (2 * (x + 1)) * (Real.sqrt (2 * (x + 1)))⁻¹)) * v x := by
            rw [inv_mul_cancel₀ hy_ne, mul_inv_cancel₀ hsqrt_ne]
        _ = (x + 1)⁻¹ * Real.sqrt (2 * (x + 1)) *
              ((Real.sqrt (2 * (x + 1)))⁻¹ * ((x + 1) * v x)) := by ring
    · rw [hu_eq x hx]
      congr 2; ring
  · rintro ⟨hX, β', δ', q, hq, hv_eq, hu_eq⟩
    let β := (1 / 2 : ℝ) * β'
    let δ := -(1 / 2 : ℝ) * δ'
    have hβ_eq : 2 * β = β' := by dsimp only [β]; ring
    have hδ_eq : -2 * δ = δ' := by dsimp only [δ]; ring
    have hq_congr : IsPainleveIIIOn (fun τ ↦ τ⁻¹ * z ((1 / 2 : ℝ) * τ ^ 2 - 1))
        0 (2 * β) 4 (-2 * δ) ((fun x : ℝ ↦ Real.sqrt (2 * (x + 1))) '' X) := by
      rw [hβ_eq, hδ_eq]
      refine hq.congr ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only [z]
      have hpos : 0 < 2 * (x + 1) := by linarith [hX_gt x hx]
      have hsqrt_ne : Real.sqrt (2 * (x + 1)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hy_ne : x + 1 ≠ 0 := by linarith [hX_gt x hx]
      have hsq : (1 / 2 : ℝ) * Real.sqrt (2 * (x + 1)) ^ 2 - 1 = x := by
        rw [Real.sq_sqrt hpos.le]; ring
      rw [hsq, hv_eq x hx]
      field_simp [hsqrt_ne, hy_ne]
    obtain ⟨hz3, hz_ode⟩ :=
      (reducedODE_dww3_iff_isPainleveIIIOn (z := z) hX hX_gt hz_ne β δ).mpr hq_congr
    have hv3_expr : ContDiffOn ℝ 3 (fun x ↦ (x + 1)⁻¹ * z x) X :=
      ((contDiffOn_id.add contDiffOn_const).inv fun x hx ↦ by
        change x + 1 ≠ 0; linarith [hX_gt x hx]).mul hz3
    have hv3 : ContDiffOn ℝ 3 v X := hv3_expr.congr fun x hx ↦ by
      dsimp only [z]
      have hy_ne : x + 1 ≠ 0 := by linarith [hX_gt x hx]
      rw [inv_mul_cancel_left₀ hy_ne]
    refine ⟨hX, hv3, β, δ, fun x hx ↦ ?_, hz_ode⟩
    rw [hu_eq x hx]
    dsimp only [δ]
    congr 2; ring

/-- Reverse construction: every nowhere-vanishing local solution $q(\tau)$ of
$P_{\mathrm{III}}(0, \beta', 4, \delta')$ `(3.5)` on an open set `S ⊆ (0, ∞)` induces a stationary
solution of `(2.12c)` on $\{x > -1 \mid \sqrt{2(x + 1)} \in S\}$. -/
theorem stationaryDWW3_of_isPainleveIIIOn {q : ℝ → ℝ} {β' δ' : ℝ} {S : Set ℝ}
    (hq : IsPainleveIIIOn q 0 β' 4 δ' S) (hq_ne : ∀ τ ∈ S, q τ ≠ 0) :
    let X : Set ℝ := Ioi (-1) ∩ {x : ℝ | Real.sqrt (2 * (x + 1)) ∈ S}
    let v : ℝ → ℝ := fun x ↦ (x + 1)⁻¹ * Real.sqrt (2 * (x + 1)) * q (Real.sqrt (2 * (x + 1)))
    let z : ℝ → ℝ := fun w ↦ (w + 1) * v w
    IsStationaryDeformedDWW3On
      (fun x ↦ -(z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 - (1 / 2 : ℝ) * δ') /
        (2 * z x ^ 2))
      v X := by
  intro X v z
  have hX : IsOpen X := isOpen_Ioi.inter
    (hq.isOpen.preimage (Real.continuous_sqrt.comp
      (continuous_const.mul (continuous_id.add continuous_const))))
  have hX_gt : ∀ x ∈ X, -1 < x := fun x hx ↦ hx.1
  have hv_ne : ∀ x ∈ X, v x ≠ 0 := by
    intro x hx
    have hpos : 0 < 2 * (x + 1) := by linarith [hX_gt x hx]
    have hy_ne : x + 1 ≠ 0 := by linarith [hX_gt x hx]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hy_ne) (Real.sqrt_pos.mpr hpos).ne')
      (hq_ne _ hx.2)
  have hz_ne : ∀ x ∈ X, z x ≠ 0 := fun x hx ↦
    mul_ne_zero (by linarith [hX_gt x hx]) (hv_ne x hx)
  let β := (1 / 2 : ℝ) * β'
  let δ := -(1 / 2 : ℝ) * δ'
  have himg : ((fun x : ℝ ↦ Real.sqrt (2 * (x + 1))) '' X) ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩; exact hx.2
  have hq_sub : IsPainleveIIIOn (fun τ ↦ τ⁻¹ * z ((1 / 2 : ℝ) * τ ^ 2 - 1))
      0 (2 * β) 4 (-2 * δ) ((fun x : ℝ ↦ Real.sqrt (2 * (x + 1))) '' X) := by
    have hβ_eq : 2 * β = β' := by dsimp only [β]; ring
    have hδ_eq : -2 * δ = δ' := by dsimp only [δ]; ring
    rw [hβ_eq, hδ_eq]
    refine (hq.mono himg (isOpen_sqrtTwoShiftImage hX hX_gt)).congr ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [z, v]
    have hpos : 0 < 2 * (x + 1) := by linarith [hX_gt x hx]
    have hsqrt_ne : Real.sqrt (2 * (x + 1)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hy_ne : x + 1 ≠ 0 := by linarith [hX_gt x hx]
    have hsq : (1 / 2 : ℝ) * Real.sqrt (2 * (x + 1)) ^ 2 - 1 = x := by
      rw [Real.sq_sqrt hpos.le]; ring
    rw [hsq]
    field_simp [hsqrt_ne, hy_ne]
  obtain ⟨hz3, hz_ode⟩ :=
    (reducedODE_dww3_iff_isPainleveIIIOn (z := z) hX hX_gt hz_ne β δ).mpr hq_sub
  have hv3_expr : ContDiffOn ℝ 3 (fun x ↦ (x + 1)⁻¹ * z x) X :=
    ((contDiffOn_id.add contDiffOn_const).inv fun x hx ↦ by
      change x + 1 ≠ 0; linarith [hX_gt x hx]).mul hz3
  have hv3 : ContDiffOn ℝ 3 v X := hv3_expr.congr fun x hx ↦ by
    dsimp only [z]
    have hy_ne : x + 1 ≠ 0 := by linarith [hX_gt x hx]
    rw [inv_mul_cancel_left₀ hy_ne]
  let u : ℝ → ℝ := fun x ↦ -(z x * deriv (deriv z) x -
    (1 / 2 : ℝ) * deriv z x ^ 2 - (1 / 2 : ℝ) * δ') / (2 * z x ^ 2)
  obtain ⟨hz1, hdz1, hd2z1⟩ := contDiffOn_one_derivs_of_three hX hz3
  have hu_reg : ContDiffOn ℝ 1 u X :=
    ((((hz1.mul hd2z1).sub ((contDiffOn_const (c := (1 / 2 : ℝ))).mul (hdz1.pow 2))).sub
      (contDiffOn_const (c := (1 / 2 : ℝ) * δ'))).neg).div
      ((contDiffOn_const (c := (2 : ℝ))).mul (hz1.pow 2))
      (fun x hx ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (hz_ne x hx)))
  rw [isStationaryDeformedDWW3On_iff_pi2]
  refine ⟨hX, hu_reg, hv3, fun x hx ↦ ?_⟩
  let a : ℝ → ℝ := fun w ↦ 2 + 2 * w
  have hz_fun : (fun w ↦ v w + w * v w) = z := by ext w; dsimp only [z]; ring
  rw [hz_fun]
  have ha3 : ContDiffOn ℝ 3 a X := contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
  have hv1 : ContDiffOn ℝ 1 v X := hv3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hmat := pi2_matrix_integratingFactor hX hu_reg hv1 ha3 hz3 hx
  have hda : deriv a = fun _ ↦ 2 := by
    ext w; dsimp only [a]
    exact ((hasDerivAt_const w (2 : ℝ)).add ((hasDerivAt_id w).const_mul 2)).congr_deriv
      (by ring) |>.deriv
  have hd2a : deriv (deriv a) = fun _ ↦ 0 := by rw [hda]; ext w; exact deriv_const w 2
  have hF₁_ev : (fun y ↦ (1 / 4 : ℝ) * z y * deriv (deriv z) y -
      (1 / 8 : ℝ) * deriv z y ^ 2 + (1 / 2 : ℝ) * u y * z y ^ 2) =ᶠ[𝓝 x]
      fun _ ↦ -(1 / 4 : ℝ) * δ := by
    filter_upwards [hX.mem_nhds hx] with y hy
    have h2z2 : 2 * z y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (hz_ne y hy))
    have hu_y : u y * (2 * z y ^ 2) =
        -(z y * deriv (deriv z) y - (1 / 2 : ℝ) * deriv z y ^ 2 - (1 / 2 : ℝ) * δ') :=
      (eq_div_iff h2z2).mp rfl
    dsimp only [δ]
    linarith
  have hF₂_ev : (fun y ↦ (1 / 4 : ℝ) * a y * deriv (deriv z) y +
      (1 / 4 : ℝ) * z y * deriv (deriv a) y -
      (1 / 4 : ℝ) * deriv a y * deriv z y + u y * a y * z y +
      (1 / 2 : ℝ) * v y * z y ^ 2) =ᶠ[𝓝 x] fun _ ↦ -(1 / 2 : ℝ) * β := by
    filter_upwards [hX.mem_nhds hx] with y hy
    rw [hd2a, hda]
    have h2z2 : 2 * z y ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (hz_ne y hy))
    have hu_y : u y * (2 * z y ^ 2) =
        -(z y * deriv (deriv z) y - (1 / 2 : ℝ) * deriv z y ^ 2 - (1 / 2 : ℝ) * δ') :=
      (eq_div_iff h2z2).mp rfl
    have hy_ne : y + 1 ≠ 0 := by linarith [hX_gt y hy]
    have hv_y : v y = (y + 1)⁻¹ * z y := by dsimp only [z]; rw [inv_mul_cancel_left₀ hy_ne]
    have hode_y := hz_ode y hy
    have h1_y : z y * deriv (deriv z) y - (1 / 2 : ℝ) * deriv z y ^ 2 +
        2 * u y * z y ^ 2 + δ = 0 := by dsimp only [δ]; linarith
    have hcomb : z y * ((1 / 4 : ℝ) * (2 + 2 * y) * deriv (deriv z) y +
        (1 / 4 : ℝ) * z y * 0 - (1 / 4 : ℝ) * 2 * deriv z y + u y * (2 + 2 * y) * z y +
        (1 / 2 : ℝ) * ((y + 1)⁻¹ * z y) * z y ^ 2 + (1 / 2 : ℝ) * β) = 0 := by
      linear_combination (y + 1) * h1_y - (1 / 2 : ℝ) * hode_y
    have hinner := (mul_eq_zero.mp hcomb).resolve_left (hz_ne y hy)
    dsimp only [a]
    rw [hv_y]
    linarith
  have hdF₁ : deriv (fun y ↦ (1 / 4 : ℝ) * z y * deriv (deriv z) y -
      (1 / 8 : ℝ) * deriv z y ^ 2 + (1 / 2 : ℝ) * u y * z y ^ 2) x = 0 := by
    rw [hF₁_ev.deriv_eq, deriv_const]
  have hdF₂ : deriv (fun y ↦ (1 / 4 : ℝ) * a y * deriv (deriv z) y +
      (1 / 4 : ℝ) * z y * deriv (deriv a) y -
      (1 / 4 : ℝ) * deriv a y * deriv z y + u y * a y * z y +
      (1 / 2 : ℝ) * v y * z y ^ 2) x = 0 := by
    rw [hF₂_ev.deriv_eq, deriv_const]
  have hp1 : (pi2 u v (a, z)).1 x = 0 := by
    have hm1 := hmat.1
    rw [hdF₁] at hm1
    exact (mul_eq_zero.mp hm1).resolve_left (hz_ne x hx)
  have hp2 : (pi2 u v (a, z)).2 x = 0 := by
    have hm2 := hmat.2
    rw [hp1, mul_zero, zero_add, hdF₂] at hm2
    exact (mul_eq_zero.mp hm2).resolve_left (hz_ne x hx)
  exact ⟨hp1, hp2⟩

/-- Non-vacuity witness from the constant Painlevé III solution $q \equiv 1$
($\alpha = 0, \beta' = 0, \gamma = 4, \delta' = -4$), producing an explicit algebraic stationary
solution $v(x) = \sqrt{2(x + 1)}/(x + 1)$ of `(2.12c)` on $(-1, \infty)$. -/
theorem isStationaryDeformedDWW3On_const_painleve_witness :
    let v : ℝ → ℝ := fun x ↦ (x + 1)⁻¹ * Real.sqrt (2 * (x + 1)) * 1
    let z : ℝ → ℝ := fun w ↦ (w + 1) * v w
    IsStationaryDeformedDWW3On
      (fun x ↦ -(z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 - (1 / 2 : ℝ) * (-4)) /
        (2 * z x ^ 2))
      v (Ioi (-1)) := by
  have hq : IsPainleveIIIOn (fun _ : ℝ ↦ 1) 0 0 4 (-4) (Ioi 0) :=
    (isPainleveIII_const_one (by norm_num) (by norm_num)).on isOpen_Ioi
  have hst := stationaryDWW3_of_isPainleveIIIOn hq (fun _ _ ↦ one_ne_zero)
  refine hst.mono ?_ isOpen_Ioi
  intro x hx
  simp only [mem_Ioi] at hx
  exact ⟨hx, Real.sqrt_pos.mpr (by linarith)⟩

/-- Non-vacuity witness from the irrational power-law Painlevé III solution $q(\tau) = \tau^{-1/3}$
($\alpha = 0, \beta' = -4, \gamma = 4, \delta' = 0$) on $(-1, \infty)$. -/
theorem isStationaryDeformedDWW3On_rpow_witness :
    let v : ℝ → ℝ := fun x ↦
      (x + 1)⁻¹ * Real.sqrt (2 * (x + 1)) * (Real.sqrt (2 * (x + 1))) ^ (-(1 / 3 : ℝ))
    let z : ℝ → ℝ := fun w ↦ (w + 1) * v w
    IsStationaryDeformedDWW3On
      (fun x ↦ -(z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 - (1 / 2 : ℝ) * 0) /
        (2 * z x ^ 2))
      v (Ioi (-1)) := by
  have hq := isPainleveIIIOn_rpow_neg_third
  have hq_ne : ∀ τ ∈ Ioi (0 : ℝ), τ ^ (-(1 / 3 : ℝ)) ≠ 0 :=
    fun τ hτ ↦ (Real.rpow_pos_of_pos hτ _).ne'
  have hst := stationaryDWW3_of_isPainleveIIIOn hq hq_ne
  refine hst.mono ?_ isOpen_Ioi
  intro x hx
  simp only [mem_Ioi] at hx
  exact ⟨hx, Real.sqrt_pos.mpr (by linarith)⟩

end Papers.arxiv_2106_07388

end
