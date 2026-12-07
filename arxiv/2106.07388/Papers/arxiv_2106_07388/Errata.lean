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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2106_07388.Deformations
public import Papers.arxiv_2106_07388.PainleveIIEquiv
public import Papers.arxiv_2106_07388.PainleveIVEquiv
public import Papers.arxiv_2106_07388.PainleveIIIEquiv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Genuine-Carrier Counterexamples to Compiled-Source Algebraic Slips in `arXiv:2106.07388v2`

Formal verification of three genuine-carrier counterexamples witnessing intermediate algebraic
slips in `main.tex` (`arXiv:2106.07388v2`), paired with
`README.md#formalization-notes`:

1. **`main.tex` line 330** (Section 3, reduction to $P_{\mathrm{II}}$): the compiled equation prints
   $$0 = \frac{1}{2} c_1 v_x + \frac{1}{4} v_{xx} + \frac{3}{2} u v + \frac{5}{8} v^3 + x v -
     2\alpha$$
   with $v_x$ instead of $v$ in the first term. On the genuine stationary `(2.12a)` solution
   $v(x) = -2/(2x + 1)$, $u(x) = -3/(2x + 1)^2 - 2x - 1$ on $(-1/2, \infty)$ (`c = 1, α = 1`),
   no constant $c_1 \in \mathbb{R}$ can satisfy line 330 identically on $(-1/2, \infty)$, whereas
    the repaired equation (`(1/2) c v` in place of `(1/2) c_1 v_x`) holds
    (`isStationaryDeformedDWW1On_iff_firstIntegrals`).
2. **`main.tex` lines 372 & 388** (Section 3, reduction to $P_{\mathrm{IV}}$): line 372 prints
   $$\gamma \left(\frac{1}{4}\partial_x^3 + \frac{1}{2} u \partial_x +
     \frac{1}{2}\partial_x u\right) \gamma =
     \left(\gamma \gamma_{xx} - \frac{1}{2}\gamma_x^2 + u \gamma^2\right)_x,$$
   dropping the overall factor `1/4` and halving the `2 u γ^2` term, and line 388 then rescales by
   $\gamma = -2^{1/4} q$, $x = 2^{1/4}\tau$, $2^{-1/2} c = \alpha$ to absorb that halved term.
   We refute both the literal differential identity of line 372 (at $u(x) = 1, \gamma(x) = x,
   x = 1$) and the literal $2^{1/4}$-rescaled stationary lift on the rational
   $P_{\mathrm{IV}}(1, -8)$ solution $q(\tau) = -2\tau - \tau^{-1}$ on $(0, \infty)$.
3. **`main.tex` line 451** (Section 3, reduction to $P_{\mathrm{III}}$): eliminating $u$ from lines
   444–446 via $y \cdot (444) - z \cdot (445) = 0$ yields $+\beta z - 2\delta y$, whereas line 451
   prints $+\frac{1}{2}\beta z + \alpha y$ (halving $\beta$ and introducing an unbound parameter
   $\alpha$). On the genuine stationary `(2.12c)` solution induced by $q(\tau) = \tau^{-1/3}$ on
   $(-1, \infty)$ (which has integration constants $\beta = -2, \delta = 0$), line 451 with
   $\alpha = 0$ fails at $x = 0$.

## Main declarations

- `Papers.arxiv_2106_07388.counterexample_line330_vx_typo`
- `Papers.arxiv_2106_07388.counterexample_line372_integratingFactor`
- `Papers.arxiv_2106_07388.counterexample_line388_quarterPower_rescaling`
- `Papers.arxiv_2106_07388.counterexample_line451_halfBeta_typo`

## Source correspondence

- `main.tex`, lines 330, 372, 388, and 451 (`arXiv:2106.07388v2`).

## Formalization Notes

- Documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_07388

open Filter ODE Set
open scoped Topology

/-- Genuine-carrier counterexample to the literal `v_x` term in `main.tex` line 330: the rational
pair `(u, v)` on `(-1/2, ∞)` is a genuine solution of `IsStationaryDeformedDWW1On`, yet there exist
**no** constants `c₁, α ∈ ℝ` for which `0 = (1/2) c₁ v_x + (1/4) v_{xx} + (3/2) u v + (5/8) v^3 +
x v - 2α` holds on `(-1/2, ∞)`. -/
theorem counterexample_line330_vx_typo :
    let u : ℝ → ℝ := fun x ↦ -3 * (-(2 * x + 1)⁻¹) ^ 2 - 2 * x - 1
    let v : ℝ → ℝ := fun x ↦ 2 * (-(2 * x + 1)⁻¹)
    IsStationaryDeformedDWW1On u v (Ioi (-(1 / 2 : ℝ))) ∧
      ¬ ∃ c₁ α : ℝ, ∀ x ∈ Ioi (-(1 / 2 : ℝ)),
        (1 / 2 : ℝ) * c₁ * deriv v x + (1 / 4 : ℝ) * deriv (deriv v) x +
          (3 / 2 : ℝ) * u x * v x + (5 / 8 : ℝ) * v x ^ 3 + x * v x - 2 * α = 0 := by
  intro u v
  refine ⟨isStationaryDeformedDWW1On_rational_witness, ?_⟩
  rintro ⟨c₁, α, hbad⟩
  have hdv : ∀ x : ℝ, 2 * x + 1 ≠ 0 → deriv v x = 4 * ((2 * x + 1) ^ 2)⁻¹ := by
    intro x hx
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y + 1) 2 x :=
      (((hasDerivAt_id x).const_mul 2).add_const 1).congr_deriv (by ring)
    have hinv : HasDerivAt (fun y : ℝ ↦ -((2 * y + 1)⁻¹)) (2 * ((2 * x + 1) ^ 2)⁻¹) x :=
      (((hasDerivAt_inv hx).comp x hlin).neg).congr_deriv (by ring)
    have hv_d : HasDerivAt v (4 * ((2 * x + 1) ^ 2)⁻¹) x :=
      (hinv.const_mul 2).congr_deriv (by ring)
    exact hv_d.deriv
  have hd2v : ∀ x : ℝ, 2 * x + 1 ≠ 0 → deriv (deriv v) x = -16 * ((2 * x + 1) ^ 3)⁻¹ := by
    intro x hx
    have hev : deriv v =ᶠ[𝓝 x] fun y ↦ 4 * (2 * y + 1) ^ (-2 : ℤ) := by
      have hopen : IsOpen {y : ℝ | 2 * y + 1 ≠ 0} :=
        isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)
      filter_upwards [hopen.mem_nhds hx] with y hy
      rw [hdv y hy, zpow_neg, zpow_ofNat]
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y + 1) 2 x :=
      (((hasDerivAt_id x).const_mul 2).add_const 1).congr_deriv (by ring)
    have hcomp : HasDerivAt ((fun t : ℝ ↦ t ^ (-2 : ℤ)) ∘ fun y ↦ 2 * y + 1)
        ((-2 : ℤ) * (2 * x + 1) ^ (-2 - 1 : ℤ) * 2) x :=
      (hasDerivAt_zpow (-2 : ℤ) (2 * x + 1) (Or.inl hx)).comp x hlin
    have hzpow : HasDerivAt (fun y : ℝ ↦ 4 * (2 * y + 1) ^ (-2 : ℤ))
        (-16 * (2 * x + 1) ^ (-3 : ℤ)) x :=
      (hcomp.const_mul 4).congr_deriv (by push_cast; ring)
    rw [(hzpow.congr_of_eventuallyEq hev).deriv, zpow_neg, zpow_ofNat]
  have h0 := hbad 0 (by simp only [mem_Ioi]; norm_num)
  have h1 := hbad (1 / 2 : ℝ) (by simp only [mem_Ioi]; norm_num)
  have h2 := hbad 1 (by simp only [mem_Ioi]; norm_num)
  rw [hdv 0 (by norm_num), hd2v 0 (by norm_num)] at h0
  rw [hdv (1 / 2 : ℝ) (by norm_num), hd2v (1 / 2 : ℝ) (by norm_num)] at h1
  rw [hdv 1 (by norm_num), hd2v 1 (by norm_num)] at h2
  dsimp only [u, v] at h0 h1 h2
  norm_num at h0 h1 h2
  linarith

/-- Genuine-carrier counterexample to the literal differential identity printed in `main.tex`
line 372: for the smooth functions $u(x) = 1$ and $\gamma(x) = x$ at $x = 1$,
$\gamma ((1/4)\partial_x^3 + (1/2) u \partial_x + (1/2)\partial_x u)\gamma = 1 \neq 2 =
(\gamma \gamma_{xx} - (1/2)\gamma_x^2 + u \gamma^2)_x$. -/
theorem counterexample_line372_integratingFactor :
    let u : ℝ → ℝ := fun _ ↦ 1
    let γ : ℝ → ℝ := fun x ↦ x
    γ 1 * (pi1 u (γ, fun _ ↦ 0)).1 1 ≠
      deriv (fun y ↦ γ y * deriv (deriv γ) y -
        (1 / 2 : ℝ) * deriv γ y ^ 2 + u y * γ y ^ 2) 1 := by
  intro u γ
  have hdγ : deriv γ = fun _ ↦ 1 := by ext y; exact deriv_id y
  have hd2γ : deriv (deriv γ) = fun _ ↦ 0 := by rw [hdγ]; ext y; exact deriv_const y 1
  have hd3γ : deriv (deriv (deriv γ)) = fun _ ↦ 0 := by rw [hd2γ]; ext y; exact deriv_const y 0
  have huγ : (fun y ↦ u y * γ y) = γ := by ext y; dsimp only [u, γ]; ring
  rw [pi1_fst_apply]
  change γ 1 * ((1 / 4 : ℝ) * deriv (deriv (deriv γ)) 1 + (1 / 2 : ℝ) * u 1 * deriv γ 1 +
      (1 / 2 : ℝ) * deriv (fun y ↦ u y * γ y) 1) ≠
    deriv (fun y ↦ γ y * deriv (deriv γ) y - (1 / 2 : ℝ) * deriv γ y ^ 2 + u y * γ y ^ 2) 1
  rw [huγ, hd3γ, hd2γ, hdγ]
  have hrhs_eq : (fun y : ℝ ↦ γ y * 0 - (1 / 2 : ℝ) * 1 ^ 2 + u y * γ y ^ 2) =
      fun y ↦ y * y - (1 / 2 : ℝ) := by
    ext y; dsimp only [u, γ]; ring
  have hrhs_d : deriv (fun y : ℝ ↦ y * y - (1 / 2 : ℝ)) 1 = 2 := by
    have hid : HasDerivAt (fun y : ℝ ↦ y) 1 1 := hasDerivAt_id 1
    have hd : HasDerivAt (fun y : ℝ ↦ y * y - (1 / 2 : ℝ)) 2 1 :=
      ((hid.fun_mul hid).sub_const (1 / 2 : ℝ)).congr_deriv (by norm_num)
    exact hd.deriv
  rw [hrhs_eq, hrhs_d]
  dsimp only [u, γ]
  norm_num

/-- Genuine-carrier counterexample to the literal $2^{1/4}$-rescaling in `main.tex` line 388:
taking the rational $P_{\mathrm{IV}}(1, -8)$ solution $q(\tau) = -2\tau - \tau^{-1}$ on
$(0, \infty)$ (`isPainleveIVOn_neg_two_mul_sub_inv`) and substituting the literal rescaling
$\gamma(x) = -2^{1/4} q(2^{-1/4} x)$, $v(x) = \gamma(x) - 2x$, $c = 2^{1/2}\alpha = \sqrt{2}$, and
$u(x) = c - (3/4) v(x)^2 - x v(x)$ from `main.tex` lines 379 and 388 does **not** satisfy
`IsStationaryDeformedDWW2On` on $(0, \infty)$. -/
theorem counterexample_line388_quarterPower_rescaling :
    let q : ℝ → ℝ := fun τ ↦ -2 * τ - τ⁻¹
    let γ : ℝ → ℝ := fun x ↦ -((2 : ℝ) ^ (1 / 4 : ℝ)) * q ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * x)
    let v : ℝ → ℝ := fun x ↦ γ x - 2 * x
    let c : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ) * 1
    let u : ℝ → ℝ := fun x ↦ c - (3 / 4 : ℝ) * v x ^ 2 - x * v x
    IsPainleveIVOn q 1 (-8) (Ioi 0) ∧
      ¬ IsStationaryDeformedDWW2On u v (Ioi 0) := by
  intro q γ v c u
  have hq : IsPainleveIVOn q 1 (-8) (Ioi 0) :=
    isPainleveIVOn_neg_two_mul_sub_inv.mono (fun _ hτ ↦ ne_of_gt hτ) isOpen_Ioi
  refine ⟨hq, ?_⟩
  intro hst
  rw [isStationaryDeformedDWW2On_iff] at hst
  have hr2 : (2 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; norm_num
  have hrr : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hv_simp : ∀ x : ℝ, v x = (2 : ℝ) ^ (1 / 2 : ℝ) * x⁻¹ := by
    intro x
    dsimp only [v, γ, q]
    rw [mul_inv]
    calc -((2 : ℝ) ^ (1 / 4 : ℝ)) *
          (-2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * x) - ((2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ * x⁻¹) - 2 * x
      _ = 2 * ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(1 / 4 : ℝ))) * x +
            ((2 : ℝ) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹) * x⁻¹ - 2 * x := by ring
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * x⁻¹ := by rw [hrr, hr2]; ring
  have hsq2 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hu_simp : ∀ x : ℝ, x ≠ 0 → u x = -(3 / 2 : ℝ) * (x⁻¹) ^ 2 := by
    intro x hx
    dsimp only [u, c]
    rw [hv_simp x]
    calc (2 : ℝ) ^ (1 / 2 : ℝ) * 1 - (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ) * x⁻¹) ^ 2 -
          x * ((2 : ℝ) ^ (1 / 2 : ℝ) * x⁻¹)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) - (3 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 * (x⁻¹) ^ 2 -
            (2 : ℝ) ^ (1 / 2 : ℝ) * (x * x⁻¹) := by ring
      _ = -(3 / 2 : ℝ) * (x⁻¹) ^ 2 := by rw [hsq2, mul_inv_cancel₀ hx]; ring
  have h1 := (hst.2.2.2 1 (by simp only [mem_Ioi]; norm_num)).1
  rw [flowK2_fst_apply, sigmaZero_fst_apply] at h1
  have hdu1 : deriv u 1 = 3 := by
    have hev : u =ᶠ[𝓝 (1 : ℝ)] fun x ↦ -(3 / 2 : ℝ) * x ^ (-2 : ℤ) := by
      filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with x hx
      rw [hu_simp x hx, zpow_neg, zpow_ofNat, inv_pow]
    have hd : HasDerivAt (fun x : ℝ ↦ -(3 / 2 : ℝ) * x ^ (-2 : ℤ)) 3 1 :=
      ((hasDerivAt_zpow (-2 : ℤ) (1 : ℝ) (Or.inl one_ne_zero)).const_mul
        (-(3 / 2 : ℝ))).congr_deriv (by norm_num)
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hdv : ∀ x : ℝ, x ≠ 0 → deriv v x = -((2 : ℝ) ^ (1 / 2 : ℝ)) * x ^ (-2 : ℤ) := by
    intro x hx
    have hv_eq : v = fun y ↦ (2 : ℝ) ^ (1 / 2 : ℝ) * y⁻¹ := funext hv_simp
    rw [hv_eq, zpow_neg, zpow_ofNat]
    exact (((hasDerivAt_inv hx).const_mul ((2 : ℝ) ^ (1 / 2 : ℝ))).congr_deriv (by ring)).deriv
  have hd2v : ∀ x : ℝ, x ≠ 0 → deriv (deriv v) x = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-3 : ℤ) := by
    intro x hx
    have hev : deriv v =ᶠ[𝓝 x] fun y ↦ -((2 : ℝ) ^ (1 / 2 : ℝ)) * y ^ (-2 : ℤ) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy; exact hdv y hy
    have hd : HasDerivAt (fun y : ℝ ↦ -((2 : ℝ) ^ (1 / 2 : ℝ)) * y ^ (-2 : ℤ))
        (2 * (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-3 : ℤ)) x :=
      ((hasDerivAt_zpow (-2 : ℤ) x (Or.inl hx)).const_mul
        (-((2 : ℝ) ^ (1 / 2 : ℝ)))).congr_deriv (by push_cast; ring)
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hd3v1 : deriv (deriv (deriv v)) 1 = -6 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
    have hev : deriv (deriv v) =ᶠ[𝓝 (1 : ℝ)] fun y ↦ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * y ^ (-3 : ℤ) := by
      filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with y hy; exact hd2v y hy
    have hd : HasDerivAt (fun y : ℝ ↦ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * y ^ (-3 : ℤ))
        (-6 * (2 : ℝ) ^ (1 / 2 : ℝ)) 1 :=
      ((hasDerivAt_zpow (-3 : ℤ) (1 : ℝ) (Or.inl one_ne_zero)).const_mul
        (2 * (2 : ℝ) ^ (1 / 2 : ℝ))).congr_deriv (by push_cast; ring)
    exact (hd.congr_of_eventuallyEq hev).deriv
  have hdv1 : deriv v 1 = -((2 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [hdv 1 one_ne_zero]; norm_num
  rw [hd3v1, hdv1, hdu1, hu_simp 1 one_ne_zero, hv_simp 1] at h1
  have hr2_pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  norm_num at h1
  linarith

/-- Genuine-carrier counterexample to the `(1/2) β z` coefficient in `main.tex` line 451: for any
real functions `u, v` and constants `β, δ` satisfying the integrated equations (lines 444–446) at a
point `x > -1` with `z = (x + 1) v ≠ 0` and `β ≠ 0` (instantiated explicitly on the power-law
stationary `(2.12c)` witness at `x = 0`, where `β = -2, δ = 0`), the literal equation
`y z z_{xx} = y z_x^2 - z z_x + y⁻¹ z^4 + (1/2) β z - 2 δ y` (corresponding to `α = -2 δ`) fails. -/
theorem counterexample_line451_halfBeta_typo :
    let v : ℝ → ℝ := fun x ↦
      (x + 1)⁻¹ * Real.sqrt (2 * (x + 1)) * (Real.sqrt (2 * (x + 1))) ^ (-(1 / 3 : ℝ))
    let z : ℝ → ℝ := fun w ↦ (w + 1) * v w
    let u : ℝ → ℝ := fun x ↦
      -(z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 - (1 / 2 : ℝ) * 0) /
        (2 * z x ^ 2)
    IsStationaryDeformedDWW3On u v (Ioi (-1)) ∧
      ∃ β δ : ℝ,
        (∀ x ∈ Ioi (-1 : ℝ),
          z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 + 2 * u x * z x ^ 2 + δ = 0 ∧
          (1 / 2 : ℝ) * (x + 1) * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x +
            2 * (x + 1) * u x * z x + (1 / 2 : ℝ) * v x * z x ^ 2 + (1 / 2 : ℝ) * β = 0) ∧
        (0 + 1) * z 0 * deriv (deriv z) 0 ≠
          (0 + 1) * deriv z 0 ^ 2 - z 0 * deriv z 0 +
            (0 + 1)⁻¹ * z 0 ^ 4 + (1 / 2 : ℝ) * β * z 0 - 2 * δ * (0 + 1) := by
  intro v z u
  have hst : IsStationaryDeformedDWW3On u v (Ioi (-1)) := isStationaryDeformedDWW3On_rpow_witness
  refine ⟨hst, -2, 0, ?_⟩
  have hq := isPainleveIIIOn_rpow_neg_third
  have hX_gt : ∀ x ∈ Ioi (-1 : ℝ), -1 < x := fun _ hx ↦ hx
  have hv_ne : ∀ x ∈ Ioi (-1 : ℝ), v x ≠ 0 := by
    intro x hx
    have hpos : 0 < 2 * (x + 1) := by simp only [mem_Ioi] at hx; linarith
    have hy_ne : x + 1 ≠ 0 := by simp only [mem_Ioi] at hx; linarith
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hy_ne) (Real.sqrt_pos.mpr hpos).ne')
      (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hpos) _).ne'
  have hz_ne : ∀ x ∈ Ioi (-1 : ℝ), z x ≠ 0 := fun x hx ↦
    mul_ne_zero (by simp only [mem_Ioi] at hx; linarith) (hv_ne x hx)
  have himg : ((fun x : ℝ ↦ Real.sqrt (2 * (x + 1))) '' Ioi (-1)) ⊆ Ioi 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact Real.sqrt_pos.mpr (by simp only [mem_Ioi] at hx; linarith)
  have hS_open : IsOpen ((fun x : ℝ ↦ Real.sqrt (2 * (x + 1))) '' Ioi (-1)) := by
    have heq : ((fun x : ℝ ↦ Real.sqrt (2 * (x + 1))) '' Ioi (-1)) = Ioi 0 := by
      ext τ
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact Real.sqrt_pos.mpr (by linarith)
      · intro hτ
        refine ⟨(1 / 2 : ℝ) * τ ^ 2 - 1, by nlinarith, ?_⟩
        have h1 : 2 * ((1 / 2 : ℝ) * τ ^ 2 - 1 + 1) = τ ^ 2 := by ring
        rw [h1, Real.sqrt_sq hτ.le]
    rw [heq]; exact isOpen_Ioi
  have hq_congr : IsPainleveIIIOn (fun τ ↦ τ⁻¹ * z ((1 / 2 : ℝ) * τ ^ 2 - 1))
      0 (2 * (-2)) 4 (-2 * 0) ((fun x : ℝ ↦ Real.sqrt (2 * (x + 1))) '' Ioi (-1)) := by
    have h1 : (2 : ℝ) * (-2) = -4 := by norm_num
    have h2 : (-2 : ℝ) * 0 = 0 := by norm_num
    rw [h1, h2]
    refine (hq.mono himg hS_open).congr ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [z, v]
    have hpos : 0 < 2 * (x + 1) := by simp only [mem_Ioi] at hx; linarith
    have hsqrt_ne : Real.sqrt (2 * (x + 1)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hy_ne : x + 1 ≠ 0 := by simp only [mem_Ioi] at hx; linarith
    have hsq : (1 / 2 : ℝ) * Real.sqrt (2 * (x + 1)) ^ 2 - 1 = x := by
      rw [Real.sq_sqrt hpos.le]; ring
    rw [hsq]
    field_simp [hsqrt_ne, hy_ne]
  obtain ⟨_, hz_ode⟩ :=
    (reducedODE_dww3_iff_isPainleveIIIOn (z := z) isOpen_Ioi hX_gt hz_ne (-2) 0).mpr hq_congr
  have hint : ∀ x ∈ Ioi (-1 : ℝ),
      z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 + 2 * u x * z x ^ 2 + 0 = 0 ∧
      (1 / 2 : ℝ) * (x + 1) * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x +
        2 * (x + 1) * u x * z x + (1 / 2 : ℝ) * v x * z x ^ 2 + (1 / 2 : ℝ) * (-2) = 0 := by
    intro x hx
    have hzx : z x ≠ 0 := hz_ne x hx
    have h2z2 : 2 * z x ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hzx)
    have h1 : z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 +
        2 * u x * z x ^ 2 + 0 = 0 := by
      have hu_mul : u x * (2 * z x ^ 2) =
          -(z x * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x ^ 2 - (1 / 2 : ℝ) * 0) :=
        (eq_div_iff h2z2).mp rfl
      linarith
    refine ⟨h1, ?_⟩
    have hy_ne : x + 1 ≠ 0 := by simp only [mem_Ioi] at hx; linarith
    have hv_eq : v x = (x + 1)⁻¹ * z x := by dsimp only [z]; rw [inv_mul_cancel_left₀ hy_ne]
    have hode_x := hz_ode x hx
    have hcomb : z x * ((1 / 2 : ℝ) * (x + 1) * deriv (deriv z) x - (1 / 2 : ℝ) * deriv z x +
        2 * (x + 1) * u x * z x + (1 / 2 : ℝ) * v x * z x ^ 2 + (1 / 2 : ℝ) * (-2)) = 0 := by
      rw [hv_eq]
      linear_combination (x + 1) * h1 - (1 / 2 : ℝ) * hode_x
    exact (mul_eq_zero.mp hcomb).resolve_left hzx
  refine ⟨hint, ?_⟩
  intro hbad
  have htrue := hz_ode 0 (by simp only [mem_Ioi]; norm_num)
  have hz0_ne : z 0 ≠ 0 := hz_ne 0 (by simp only [mem_Ioi]; norm_num)
  have hz0_zero : z 0 = 0 := by linarith
  exact hz0_ne hz0_zero

end Papers.arxiv_2106_07388

end
