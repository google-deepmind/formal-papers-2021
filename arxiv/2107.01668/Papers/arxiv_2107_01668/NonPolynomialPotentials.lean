module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rahul Ghosh,
"Position-dependent mass Dirac equation and local Fermi velocity",
arXiv:2107.01668 (v2), https://arxiv.org/abs/2107.01668,
DOI: https://doi.org/10.1088/1751-8121/ac3ce0.
Original paper copyright (c) 2021 Rahul Ghosh, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2107_01668.FreeAndOscillator

/-!
# Non-Polynomial Rational Partner Potentials: CPRS Oscillator and Double-Well Partner

This module formalizes Section 6 of Rahul Ghosh, *Position-dependent mass Dirac equation and
local Fermi velocity* (`arXiv:2107.01668v2`, `main.tex`,
lines 326–380):

1. Effective partner potentials $V_{\mathrm{eff}}^\pm(x) = W^2 \pm v_f W' - \frac{1}{4}(v_f')^2 -
   \frac{1}{2} v_f v_f''$ (Eqs. (6.1)–(6.2)) and their auxiliary-function representations under
   $W(x) = \zeta(x) - \frac{1}{2} v_f'(x)$ (Eqs. (6.3)–(6.4)).
2. The rational Fermi-velocity profile $v_f(x) = \frac{8}{2x^2 + 1}$ with $\zeta(x) = x$, which
   generates the Cariñena–Perelomov–Rañada–Santander (CPRS) potential
   $V_{\mathrm{eff}}^-(x) = x^2 + 8 \frac{2x^2 - 1}{(2x^2 + 1)^2}$ (Eq. (6.5), ``).
3. Exact constant-mass eigenvalues $\xi_n = -3 + 2n$ ($n = 0, 3, 4, 5, \dots$) and rational
   Hermite eigenstates $\Theta_n(x) = \frac{P_n(x)}{2x^2 + 1} e^{-x^2/2}$ solving
   $-\Theta_n''(x) + V_{\mathrm{eff}}^-(x) \Theta_n(x) = \xi_n \Theta_n(x)$ across all $x \in
   \mathbb{R}$ (Eqs. (6.6)–(6.8)).
4. The upper partner rational double-well potential $V_{\mathrm{eff}}^+(x)$ (Eq. (6.9),
   ``), its even symmetry, central local maximum $V_{\mathrm{eff}}^+(0) = 264$,
   existence of symmetric off-origin critical minima $\pm x_{\min}$, and compiled discrepancy
   theorem documenting the prose numerical value on line 365 ($x_{\min} = \pm 0.964633$,
   $V_{\mathrm{eff}}^+(x_{\min}) = 3.74132$ from a $-1048$ vs $-2048$ plot-input typo).
-/

public section

namespace Papers.arxiv_2107_01668

noncomputable section

open Polynomial Set

/-! ### Section 6: Effective Potentials and Auxiliary-Function Representation (Eqs. (6.1)–(6.4)) -/

/-- Upper effective potential
$V_{\mathrm{eff}}^+(x) = W^2 + v_f W' - \frac{1}{4}(v_f')^2 - \frac{1}{2} v_f v_f''$
(`main.tex`, Eq. (6.1), line 334). -/
def effectivePotentialPlus (vf W : ℝ → ℝ) (x : ℝ) : ℝ :=
  W x ^ 2 + vf x * deriv W x - 1 / 4 * deriv vf x ^ 2 - 1 / 2 * vf x * deriv (deriv vf) x

/-- Lower effective potential
$V_{\mathrm{eff}}^-(x) = W^2 - v_f W' - \frac{1}{4}(v_f')^2 - \frac{1}{2} v_f v_f''$
(`main.tex`, Eq. (6.2), line 335). -/
def effectivePotentialMinus (vf W : ℝ → ℝ) (x : ℝ) : ℝ :=
  W x ^ 2 - vf x * deriv W x - 1 / 4 * deriv vf x ^ 2 - 1 / 2 * vf x * deriv (deriv vf) x

@[simp]
theorem effectivePotentialPlus_apply (vf W : ℝ → ℝ) (x : ℝ) :
    effectivePotentialPlus vf W x =
      W x ^ 2 + vf x * deriv W x - 1 / 4 * deriv vf x ^ 2 -
        1 / 2 * vf x * deriv (deriv vf) x := by
  rfl

@[simp]
theorem effectivePotentialMinus_apply (vf W : ℝ → ℝ) (x : ℝ) :
    effectivePotentialMinus vf W x =
      W x ^ 2 - vf x * deriv W x - 1 / 4 * deriv vf x ^ 2 -
        1 / 2 * vf x * deriv (deriv vf) x := by
  rfl

/-- Exact operator matching between Eqs. (3.8)–(3.9), Eq. (4.3), and Eqs. (6.1)–(6.2). -/
theorem pdmDirac_eq_pdmSchrodinger_effectivePotentials (vf W ψ : ℝ → ℝ) (x : ℝ)
    (hvf1 : DifferentiableAt ℝ vf x) (hψ2 : DifferentiableAt ℝ (deriv ψ) x) :
    pdmDiracUpperRealOp vf W ψ x =
        pdmSchrodingerOp (effectivePotentialPlus vf W) (inverseVelocitySqMass vf) ψ x ∧
      pdmDiracLowerRealOp vf W ψ x =
        pdmSchrodingerOp (effectivePotentialMinus vf W) (inverseVelocitySqMass vf) ψ x :=
  pdmDirac_eq_pdmSchrodinger_inverseVelocitySq vf W ψ x hvf1 hψ2

/-- Auxiliary-function parametrization $W(x) = \zeta(x) - \frac{1}{2} v_f'(x)$
(`main.tex`, line 337). -/
def auxSuperpotential (vf ζ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ζ x - 1 / 2 * deriv vf x

@[simp]
theorem auxSuperpotential_apply (vf ζ : ℝ → ℝ) (x : ℝ) :
    auxSuperpotential vf ζ x = ζ x - 1 / 2 * deriv vf x := by rfl

/-- Generalized partner effective potential identities under $W = \zeta - \frac{1}{2} v_f'$:
$V_{\mathrm{eff}}^+ = \zeta^2 - v_f' \zeta + v_f \zeta' - v_f v_f''$ and
$V_{\mathrm{eff}}^- = \zeta^2 - \frac{d}{dx}(v_f \zeta)$ (`main.tex`, Eqs. (6.3)–(6.4),
lines 339–340). -/
theorem effectivePotentials_auxSuperpotential_eq (vf ζ : ℝ → ℝ) (x : ℝ)
    (hvf2 : ContDiff ℝ 2 vf) (hζ : DifferentiableAt ℝ ζ x) :
    effectivePotentialPlus vf (auxSuperpotential vf ζ) x =
        ζ x ^ 2 - deriv vf x * ζ x + vf x * deriv ζ x - vf x * deriv (deriv vf) x ∧
      effectivePotentialMinus vf (auxSuperpotential vf ζ) x =
        ζ x ^ 2 - deriv (fun z => vf z * ζ z) x := by
  have hvf_d1 : DifferentiableAt ℝ vf x := hvf2.differentiable two_ne_zero x
  have hvf'_d1 : DifferentiableAt ℝ (deriv vf) x := hvf2.differentiable_deriv_two x
  have hdW : HasDerivAt (auxSuperpotential vf ζ)
      (deriv ζ x - 1 / 2 * deriv (deriv vf) x) x :=
    hζ.hasDerivAt.sub (hvf'_d1.hasDerivAt.const_mul (1 / 2))
  have hd_prod : HasDerivAt (fun z => vf z * ζ z)
      (deriv vf x * ζ x + vf x * deriv ζ x) x :=
    hvf_d1.hasDerivAt.mul hζ.hasDerivAt
  constructor
  · rw [effectivePotentialPlus_apply, auxSuperpotential_apply, hdW.deriv]
    ring
  · rw [effectivePotentialMinus_apply, auxSuperpotential_apply, hdW.deriv, hd_prod.deriv]
    ring

/-! ### Section 6: CPRS Rational Oscillator and Exact Gap Spectrum (Eqs. (6.5)–(6.8)) -/

/-- Rational local Fermi-velocity profile $v_f(x) = \frac{8}{2x^2 + 1}$ (`main.tex`, line 342). -/
def cprsFermiVelocity (x : ℝ) : ℝ :=
  8 / (2 * x ^ 2 + 1)

/-- Linear auxiliary function $\zeta(x) = x$ (`main.tex`, line 342). -/
def cprsAuxFunction (x : ℝ) : ℝ :=
  x

/-- CPRS rational oscillator potential
$V_{\mathrm{eff}}^-(x) = x^2 + 8 \frac{2x^2 - 1}{(2x^2 + 1)^2}$ (`main.tex`, Eq. (6.5),
``, line 344). -/
def cprsPotential (x : ℝ) : ℝ :=
  x ^ 2 + 8 * (2 * x ^ 2 - 1) / (2 * x ^ 2 + 1) ^ 2

@[simp]
theorem cprsFermiVelocity_apply (x : ℝ) :
    cprsFermiVelocity x = 8 / (2 * x ^ 2 + 1) := by rfl

@[simp]
theorem cprsAuxFunction_apply (x : ℝ) : cprsAuxFunction x = x := by rfl

@[simp]
theorem cprsPotential_apply (x : ℝ) :
    cprsPotential x = x ^ 2 + 8 * (2 * x ^ 2 - 1) / (2 * x ^ 2 + 1) ^ 2 := by rfl

private lemma cprsFermiVelocity_derivs (x : ℝ) :
    0 < 2 * x ^ 2 + 1 ∧
      ContDiff ℝ 2 cprsFermiVelocity ∧
      deriv cprsFermiVelocity x = -32 * x / (2 * x ^ 2 + 1) ^ 2 ∧
      deriv (deriv cprsFermiVelocity) x =
        (192 * x ^ 2 - 32) / (2 * x ^ 2 + 1) ^ 3 := by
  have hu_pos : ∀ z : ℝ, 0 < 2 * z ^ 2 + 1 := fun z => by positivity
  have hu_c2 : ContDiff ℝ 2 (fun z : ℝ => 2 * z ^ 2 + 1) :=
    (contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const
  have hvf_c2 : ContDiff ℝ 2 cprsFermiVelocity :=
    contDiff_const.div hu_c2 (fun z => (hu_pos z).ne')
  have hu_d : ∀ z : ℝ, HasDerivAt (fun t => 2 * t ^ 2 + 1) (4 * z) z := by
    intro z
    have hm := (hasDerivAt_id z).mul (hasDerivAt_id z)
    have h1 := (hm.const_mul 2).add_const 1
    convert h1 using 1
    · ext t; simp [sq]
    · simp; ring
  have hd1_all : ∀ z : ℝ, HasDerivAt cprsFermiVelocity (-32 * z / (2 * z ^ 2 + 1) ^ 2) z := by
    intro z
    have hq := (hasDerivAt_const z (8 : ℝ)).div (hu_d z) (hu_pos z).ne'
    convert hq using 1
    · ext t; exact cprsFermiVelocity_apply t
    · ring
  have hd1_eq : deriv cprsFermiVelocity = fun z => -32 * z / (2 * z ^ 2 + 1) ^ 2 :=
    funext fun z => (hd1_all z).deriv
  have hu2_d : HasDerivAt (fun z => (2 * z ^ 2 + 1) ^ 2)
      (2 * (2 * x ^ 2 + 1) * (4 * x)) x := by
    have hm := (hu_d x).mul (hu_d x)
    convert hm using 1
    · ext z; simp [sq]
    · ring
  have hnum_d : HasDerivAt (fun z => -32 * z) (-32) x := by
    simpa using (hasDerivAt_id x).const_mul (-32 : ℝ)
  have hd2 : HasDerivAt (fun z => -32 * z / (2 * z ^ 2 + 1) ^ 2)
      ((-32 * (2 * x ^ 2 + 1) ^ 2 - (-32 * x) * (2 * (2 * x ^ 2 + 1) * (4 * x))) /
        ((2 * x ^ 2 + 1) ^ 2) ^ 2) x :=
    hnum_d.div hu2_d (pow_ne_zero 2 (hu_pos x).ne')
  refine ⟨hu_pos x, hvf_c2, congr_fun hd1_eq x, ?_⟩
  rw [hd1_eq, hd2.deriv]
  have hne : 2 * x ^ 2 + 1 ≠ 0 := (hu_pos x).ne'
  field_simp [hne]
  ring

/-- Derivation of the CPRS potential $V_{\mathrm{eff}}^-(x) = x^2 + 8 \frac{2x^2 - 1}{(2x^2 + 1)^2}$
from $v_f(x) = \frac{8}{2x^2 + 1}$ and $\zeta(x) = x$ (`main.tex`, Eq. (6.5), line 344), together
with evenness and origin minimum $V_{\mathrm{eff}}^-(0) = -8$. -/
theorem effectivePotentialMinus_cprs_eq (x : ℝ) :
    effectivePotentialMinus cprsFermiVelocity
        (auxSuperpotential cprsFermiVelocity cprsAuxFunction) x =
      cprsPotential x ∧
      cprsPotential (-x) = cprsPotential x ∧
      cprsPotential 0 = -8 := by
  rcases cprsFermiVelocity_derivs x with ⟨hu_pos, hvf_c2, _, _⟩
  have haux := (effectivePotentials_auxSuperpotential_eq cprsFermiVelocity cprsAuxFunction x
    hvf_c2 differentiableAt_id).2
  have hu_d : HasDerivAt (fun t => 2 * t ^ 2 + 1) (4 * x) x := by
    have hm := (hasDerivAt_id x).mul (hasDerivAt_id x)
    have h1 := (hm.const_mul 2).add_const 1
    convert h1 using 1
    · ext t; simp [sq]
    · simp; ring
  have hnum_d : HasDerivAt (fun z => 8 * z) 8 x := by
    simpa using (hasDerivAt_id x).const_mul (8 : ℝ)
  have hprod_eq : (fun z => cprsFermiVelocity z * cprsAuxFunction z) =
      fun z => 8 * z / (2 * z ^ 2 + 1) := by
    ext z; simp [cprsFermiVelocity_apply, cprsAuxFunction_apply, div_mul_eq_mul_div]
  have hd_prod : deriv (fun z => cprsFermiVelocity z * cprsAuxFunction z) x =
      (8 * (2 * x ^ 2 + 1) - (8 * x) * (4 * x)) / (2 * x ^ 2 + 1) ^ 2 := by
    rw [hprod_eq]
    exact (hnum_d.div hu_d hu_pos.ne').deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [haux, hd_prod, cprsAuxFunction_apply, cprsPotential_apply]
    have hne : 2 * x ^ 2 + 1 ≠ 0 := hu_pos.ne'
    field_simp [hne]
    ring
  · simp only [cprsPotential_apply]; ring
  · simp only [cprsPotential_apply]; norm_num

/-- CPRS discrete energy eigenvalues $\xi_n = -3 + 2n$ (`main.tex`, Eq. (6.6), line 348). -/
def cprsEigenvalue (n : ℕ) : ℝ :=
  -3 + 2 * (n : ℝ)

@[simp]
theorem cprsEigenvalue_apply (n : ℕ) : cprsEigenvalue n = -3 + 2 * (n : ℝ) := by rfl

/-- Integer polynomial family $P_n \in \mathbb{Z}[X]$ underlying the CPRS eigenstates (`main.tex`,
Eq. (6.8), lines 353–357): $P_0 = 1$ and $P_n = H_n + 4n H_{n-2} + 4n(n-3) H_{n-4}$ for
$n \ge 3$. -/
def cprsPolyInt : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => hermitePhysPoly 3 + Polynomial.C 12 * hermitePhysPoly 1
  | m + 4 =>
      let n : ℤ := (m : ℤ) + 4
      hermitePhysPoly (m + 4) +
        Polynomial.C (4 * n) * hermitePhysPoly (m + 2) +
        Polynomial.C (4 * n * (n - 3)) * hermitePhysPoly m

/-- Real evaluation $P_n(x)$ of the CPRS polynomial (`main.tex`, Eq. (6.8)). -/
def cprsPolynomial (n : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (cprsPolyInt n)

/-- Verification that `cprsPolynomial` matches the exact piecewise formula in `main.tex`, Eq. (6.8)
for $n = 0$ and all $n \ge 3$. -/
theorem cprsPolynomial_formula (x : ℝ) :
    cprsPolynomial 0 x = 1 ∧
      ∀ n : ℕ, 3 ≤ n →
        cprsPolynomial n x =
          hermitePhys n x + 4 * (n : ℝ) * hermitePhys (n - 2) x +
            4 * (n : ℝ) * ((n : ℝ) - 3) * hermitePhys (n - 4) x := by
  refine ⟨by simp [cprsPolynomial, cprsPolyInt], ?_⟩
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  cases d with
  | zero =>
    simp only [cprsPolynomial, cprsPolyInt, hermitePhys_apply, map_add, map_mul, map_ofNat]
    norm_num
  | succ m =>
    have h4 : 3 + (m + 1) = m + 4 := by omega
    rw [h4]
    have hm2 : m + 4 - 2 = m + 2 := by omega
    have hm4 : m + 4 - 4 = m := by omega
    rw [hm2, hm4]
    simp only [cprsPolynomial, cprsPolyInt, hermitePhys_apply, map_add, map_sub, map_mul,
      map_ofNat, map_natCast]
    push_cast
    ring

/-- Polynomial differential equation $(2 X^2 + 1) P_n'' - 2 X (2 X^2 + 5) P_n' +
2 n (2 X^2 + 1) P_n = 0$ satisfied in $\mathbb{Z}[X]$ by `cprsPolyInt n` for $n = 0$ and all
$n \ge 3$. -/
theorem cprsPolyInt_ode {n : ℕ} (hn : n = 0 ∨ 3 ≤ n) :
    (2 * Polynomial.X ^ 2 + 1) * Polynomial.derivative (Polynomial.derivative (cprsPolyInt n)) -
        2 * Polynomial.X * (2 * Polynomial.X ^ 2 + 5) * Polynomial.derivative (cprsPolyInt n) +
        Polynomial.C (2 * (n : ℤ)) * (2 * Polynomial.X ^ 2 + 1) * cprsPolyInt n = 0 := by
  rcases hn with rfl | hn3
  · simp [cprsPolyInt]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn3
    cases d with
    | zero =>
      change (2 * Polynomial.X ^ 2 + 1) *
            Polynomial.derivative (Polynomial.derivative (cprsPolyInt 3)) -
          2 * Polynomial.X * (2 * Polynomial.X ^ 2 + 5) *
            Polynomial.derivative (cprsPolyInt 3) +
          Polynomial.C (2 * (3 : ℤ)) * (2 * Polynomial.X ^ 2 + 1) * cprsPolyInt 3 = 0
      have hH2 : hermitePhysPoly 2 = 4 * Polynomial.X ^ 2 - 2 := by
        rw [hermitePhysPoly_add_two 0, hermitePhysPoly_one, hermitePhysPoly_zero]
        simp only [Nat.cast_zero, zero_add, mul_one, map_ofNat]
        ring
      have hH3 : hermitePhysPoly 3 = 8 * Polynomial.X ^ 3 - 12 * Polynomial.X := by
        rw [hermitePhysPoly_add_two 1, hH2, hermitePhysPoly_one]
        simp only [Nat.cast_one, one_add_one_eq_two, map_mul, map_ofNat]
        ring
      have hP3 : cprsPolyInt 3 = 8 * Polynomial.X ^ 3 + 12 * Polynomial.X := by
        rw [cprsPolyInt, hH3, hermitePhysPoly_one]
        simp only [map_ofNat]
        ring
      have hdX2 : Polynomial.derivative (Polynomial.X ^ 2 : Polynomial ℤ) =
          2 * Polynomial.X := by
        simp
      have hdX3 : Polynomial.derivative (Polynomial.X ^ 3 : Polynomial ℤ) =
          3 * Polynomial.X ^ 2 := by
        simp
      have hdP3 : Polynomial.derivative (cprsPolyInt 3) = 24 * Polynomial.X ^ 2 + 12 := by
        rw [hP3, map_add,
          show (8 * Polynomial.X ^ 3 : Polynomial ℤ) = Polynomial.C 8 * Polynomial.X ^ 3 by simp,
          show (12 * Polynomial.X : Polynomial ℤ) = Polynomial.C 12 * Polynomial.X by simp,
          Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, hdX3, Polynomial.derivative_X]
        simp only [map_ofNat]
        ring
      have hddP3 : Polynomial.derivative (Polynomial.derivative (cprsPolyInt 3)) =
          48 * Polynomial.X := by
        rw [hdP3, map_add,
          show (24 * Polynomial.X ^ 2 : Polynomial ℤ) = Polynomial.C 24 * Polynomial.X ^ 2 by simp,
          show (12 : Polynomial ℤ) = Polynomial.C 12 by simp,
          Polynomial.derivative_C_mul, Polynomial.derivative_C, hdX2]
        simp only [map_ofNat]
        ring
      rw [hddP3, hdP3, hP3]
      simp only [map_mul, map_ofNat]
      ring
    | succ m =>
      have h4 : 3 + (m + 1) = m + 4 := by omega
      rw [h4]
      let H0 := hermitePhysPoly m
      let H1 := hermitePhysPoly (m + 1)
      let c_m : Polynomial ℤ := (m : Polynomial ℤ)
      have hH2 : hermitePhysPoly (m + 2) = 2 * Polynomial.X * H1 - 2 * (c_m + 1) * H0 := by
        rw [hermitePhysPoly_add_two m]
        simp only [map_mul, map_add, map_one, map_ofNat, Polynomial.C_eq_natCast]
        rfl
      have hH3 : hermitePhysPoly (m + 3) =
          2 * Polynomial.X * hermitePhysPoly (m + 2) - 2 * (c_m + 2) * H1 := by
        rw [show m + 3 = (m + 1) + 2 by omega, hermitePhysPoly_add_two (m + 1)]
        push_cast
        simp only [map_mul, map_add, map_one, map_ofNat, Polynomial.C_eq_natCast]
        dsimp only [c_m]; ring
      have hH4 : hermitePhysPoly (m + 4) =
          2 * Polynomial.X * hermitePhysPoly (m + 3) -
            2 * (c_m + 3) * hermitePhysPoly (m + 2) := by
        rw [show m + 4 = (m + 2) + 2 by omega, hermitePhysPoly_add_two (m + 2)]
        push_cast
        simp only [map_mul, map_add, map_one, map_ofNat, Polynomial.C_eq_natCast]
        dsimp only [c_m]; ring
      have hdH0 : Polynomial.derivative H0 = 2 * Polynomial.X * H0 - H1 := by
        dsimp only [H0, H1]; rw [hermitePhysPoly_succ]; ring
      have hddH0 : Polynomial.derivative (Polynomial.derivative H0) =
          2 * Polynomial.X * (2 * Polynomial.X * H0 - H1) - 2 * c_m * H0 := by
        have hode := hermitePhysPoly_ode m
        simp only [map_mul, map_ofNat, Polynomial.C_eq_natCast] at hode
        dsimp only [H0, c_m]
        have h1 : Polynomial.derivative (Polynomial.derivative H0) =
            2 * Polynomial.X * Polynomial.derivative H0 - 2 * (m : Polynomial ℤ) * H0 := by
          linear_combination hode
        rw [h1, hdH0]
      have hdH2 : Polynomial.derivative (hermitePhysPoly (m + 2)) = 2 * (c_m + 2) * H1 := by
        rw [show m + 2 = (m + 1) + 1 by omega, derivative_hermitePhysPoly_succ (m + 1)]
        push_cast
        simp only [map_mul, map_add, map_one, map_ofNat, Polynomial.C_eq_natCast]
        dsimp only [c_m]; ring
      have hddH2 : Polynomial.derivative (Polynomial.derivative (hermitePhysPoly (m + 2))) =
          4 * (c_m + 2) * (c_m + 1) * H0 := by
        rw [hdH2, show (2 * (c_m + 2) : Polynomial ℤ) = Polynomial.C (2 * ((m : ℤ) + 2)) by
          dsimp only [c_m]
          simp only [map_mul, map_add, map_ofNat, Polynomial.C_eq_natCast],
          Polynomial.derivative_C_mul, derivative_hermitePhysPoly_succ m]
        simp only [map_mul, map_add, map_one, map_ofNat, Polynomial.C_eq_natCast]
        dsimp only [c_m]; ring
      have hdH4 : Polynomial.derivative (hermitePhysPoly (m + 4)) =
          2 * (c_m + 4) * hermitePhysPoly (m + 3) := by
        rw [show m + 4 = (m + 3) + 1 by omega, derivative_hermitePhysPoly_succ (m + 3)]
        push_cast
        simp only [map_mul, map_add, map_one, map_ofNat, Polynomial.C_eq_natCast]
        dsimp only [c_m]; ring
      have hddH4 : Polynomial.derivative (Polynomial.derivative (hermitePhysPoly (m + 4))) =
          4 * (c_m + 4) * (c_m + 3) * hermitePhysPoly (m + 2) := by
        rw [hdH4, show (2 * (c_m + 4) : Polynomial ℤ) = Polynomial.C (2 * ((m : ℤ) + 4)) by
          dsimp only [c_m]
          simp only [map_mul, map_add, map_ofNat, Polynomial.C_eq_natCast],
          Polynomial.derivative_C_mul, show m + 3 = (m + 2) + 1 by omega,
          derivative_hermitePhysPoly_succ (m + 2)]
        push_cast
        simp only [map_mul, map_add, map_one, map_ofNat, Polynomial.C_eq_natCast]
        dsimp only [c_m]; ring
      have hP : cprsPolyInt (m + 4) =
          hermitePhysPoly (m + 4) +
            4 * (c_m + 4) * hermitePhysPoly (m + 2) +
            4 * (c_m + 4) * (c_m + 1) * H0 := by
        dsimp only [cprsPolyInt, H0, c_m]
        simp only [map_mul, map_add, map_sub, map_ofNat, Polynomial.C_eq_natCast]
        ring
      have hdP : Polynomial.derivative (cprsPolyInt (m + 4)) =
          Polynomial.derivative (hermitePhysPoly (m + 4)) +
            4 * (c_m + 4) * Polynomial.derivative (hermitePhysPoly (m + 2)) +
            4 * (c_m + 4) * (c_m + 1) * Polynomial.derivative H0 := by
        dsimp only [cprsPolyInt, H0, c_m]
        rw [map_add, map_add, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
        simp only [map_mul, map_add, map_sub, map_ofNat, Polynomial.C_eq_natCast]
        ring
      have hddP : Polynomial.derivative (Polynomial.derivative (cprsPolyInt (m + 4))) =
          Polynomial.derivative (Polynomial.derivative (hermitePhysPoly (m + 4))) +
            4 * (c_m + 4) *
              Polynomial.derivative (Polynomial.derivative (hermitePhysPoly (m + 2))) +
            4 * (c_m + 4) * (c_m + 1) * Polynomial.derivative (Polynomial.derivative H0) := by
        have hdP_C : Polynomial.derivative (cprsPolyInt (m + 4)) =
            Polynomial.derivative (hermitePhysPoly (m + 4)) +
              Polynomial.C (4 * ((m : ℤ) + 4)) *
                Polynomial.derivative (hermitePhysPoly (m + 2)) +
              Polynomial.C (4 * ((m : ℤ) + 4) * ((m : ℤ) + 1)) *
                Polynomial.derivative H0 := by
          have hsub : (m : ℤ) + 4 - 3 = (m : ℤ) + 1 := by ring
          dsimp only [cprsPolyInt, H0]
          rw [hsub, map_add, map_add, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
        rw [hdP_C, map_add, map_add, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul]
        dsimp only [c_m]
        simp only [map_mul, map_add, map_one, map_ofNat, Polynomial.C_eq_natCast]
      have hc_top : Polynomial.C (2 * (((m + 4 : ℕ) : ℤ))) = 2 * (c_m + 4) := by
        dsimp only [c_m]
        push_cast
        simp only [map_mul, map_add, map_ofNat, Polynomial.C_eq_natCast]
      rw [hc_top, hddP, hdP, hP, hddH4, hddH2, hddH0, hdH4, hdH2, hdH0, hH4, hH3, hH2]
      ring

/-- CPRS eigenstates $\Theta_n(x) = \frac{P_n(x)}{2x^2 + 1} e^{-x^2/2}$ (`main.tex`, Eq. (6.7),
line 349). -/
def cprsWavefunction (n : ℕ) (x : ℝ) : ℝ :=
  cprsPolynomial n x / (2 * x ^ 2 + 1) * Real.exp (-(x ^ 2 / 2))

/-- Exact constant-mass Schrödinger eigenvalue theorem for the CPRS potential (Eqs. (6.5)–(6.8)):
for $n = 0$ and every $n \ge 3$, $-\Theta_n''(x) + V_{\mathrm{eff}}^-(x) \Theta_n(x) =
(-3 + 2n) \Theta_n(x)$ across all $x \in \mathbb{R}$, with normalized origin value
$\Theta_0(0) = 1$. -/
theorem cprsWavefunction_schrodinger_eq {n : ℕ} (hn : n = 0 ∨ 3 ≤ n) (x : ℝ) :
    -deriv (deriv (cprsWavefunction n)) x + cprsPotential x * cprsWavefunction n x =
        cprsEigenvalue n * cprsWavefunction n x ∧
      cprsWavefunction 0 0 = 1 := by
  refine ⟨?_, ?_⟩
  · have hu_pos : ∀ z : ℝ, 0 < 2 * z ^ 2 + 1 := fun z => by positivity
    have hP_d1 : ∀ z, HasDerivAt (cprsPolynomial n)
        (Polynomial.aeval z (Polynomial.derivative (cprsPolyInt n))) z :=
      fun z => (cprsPolyInt n).hasDerivAt_aeval z
    have hP'_d1 : HasDerivAt
        (fun z => Polynomial.aeval z (Polynomial.derivative (cprsPolyInt n)))
        (Polynomial.aeval x (Polynomial.derivative (Polynomial.derivative (cprsPolyInt n)))) x :=
      (Polynomial.derivative (cprsPolyInt n)).hasDerivAt_aeval x
    have hu_d : ∀ z : ℝ, HasDerivAt (fun t => 2 * t ^ 2 + 1) (4 * z) z := by
      intro z
      have hm := (hasDerivAt_id z).mul (hasDerivAt_id z)
      have h1 := (hm.const_mul 2).add_const 1
      convert h1 using 1
      · ext t; simp [sq]
      · simp; ring
    have hexp_d : ∀ z : ℝ, HasDerivAt (fun t => Real.exp (-(t ^ 2 / 2)))
        (-z * Real.exp (-(z ^ 2 / 2))) z := by
      intro z
      have hm := (hasDerivAt_id z).mul (hasDerivAt_id z)
      have hsq : HasDerivAt (fun t => t ^ 2) (2 * z) z := by
        convert hm using 1
        · ext t; simp [sq]
        · simp; ring
      have harg : HasDerivAt (fun t => -(t ^ 2 / 2)) (-z) z := by
        convert (hsq.div_const 2).neg using 1
        ring
      have he := harg.exp
      convert he using 1
      ring
    let P1 : ℝ → ℝ := fun z => Polynomial.aeval z (Polynomial.derivative (cprsPolyInt n))
    let P2x : ℝ :=
      Polynomial.aeval x (Polynomial.derivative (Polynomial.derivative (cprsPolyInt n)))
    let num1 : ℝ → ℝ := fun z =>
      (2 * z ^ 2 + 1) * P1 z - (z * (2 * z ^ 2 + 5)) * cprsPolynomial n z
    have hd1_all : ∀ z, HasDerivAt (cprsWavefunction n)
        (num1 z / (2 * z ^ 2 + 1) ^ 2 * Real.exp (-(z ^ 2 / 2))) z := by
      intro z
      have hQ_d : HasDerivAt (fun t => cprsPolynomial n t / (2 * t ^ 2 + 1))
          ((P1 z * (2 * z ^ 2 + 1) - cprsPolynomial n z * (4 * z)) /
            (2 * z ^ 2 + 1) ^ 2) z :=
        (hP_d1 z).div (hu_d z) (hu_pos z).ne'
      have hm := hQ_d.mul (hexp_d z)
      convert hm using 1
      · ext t; rfl
      · dsimp only [num1]
        have hne : 2 * z ^ 2 + 1 ≠ 0 := (hu_pos z).ne'
        field_simp [hne]
        ring
    have hd1_eq : deriv (cprsWavefunction n) = fun z =>
        (num1 z / (2 * z ^ 2 + 1) ^ 2) * Real.exp (-(z ^ 2 / 2)) :=
      funext fun z => (hd1_all z).deriv
    have hcubic_d : HasDerivAt (fun z => z * (2 * z ^ 2 + 5)) (6 * x ^ 2 + 5) x := by
      have hm := (hasDerivAt_id x).mul (hasDerivAt_id x)
      have hq : HasDerivAt (fun z => 2 * z ^ 2 + 5) (4 * x) x := by
        convert (hm.const_mul 2).add_const 5 using 1
        · ext t; simp [sq]
        · simp; ring
      have hp := (hasDerivAt_id x).mul hq
      convert hp using 1
      · ext t; simp
      · simp; ring
    have hnum1_d : HasDerivAt num1
        ((4 * x) * P1 x + (2 * x ^ 2 + 1) * P2x -
          ((6 * x ^ 2 + 5) * cprsPolynomial n x + (x * (2 * x ^ 2 + 5)) * P1 x)) x :=
      ((hu_d x).mul hP'_d1).sub (hcubic_d.mul (hP_d1 x))
    have hu2_d : HasDerivAt (fun z => (2 * z ^ 2 + 1) ^ 2)
        (8 * x * (2 * x ^ 2 + 1)) x := by
      have hm := (hu_d x).mul (hu_d x)
      convert hm using 1
      · ext z; simp [sq]
      · ring
    have hrat_d : HasDerivAt (fun z => num1 z / (2 * z ^ 2 + 1) ^ 2)
        ((((4 * x) * P1 x + (2 * x ^ 2 + 1) * P2x -
              ((6 * x ^ 2 + 5) * cprsPolynomial n x + (x * (2 * x ^ 2 + 5)) * P1 x)) *
            (2 * x ^ 2 + 1) ^ 2 -
          num1 x * (8 * x * (2 * x ^ 2 + 1))) /
          ((2 * x ^ 2 + 1) ^ 2) ^ 2) x :=
      hnum1_d.div hu2_d (pow_ne_zero 2 (hu_pos x).ne')
    have hd2 : deriv (deriv (cprsWavefunction n)) x =
        ((((4 * x) * P1 x + (2 * x ^ 2 + 1) * P2x -
              ((6 * x ^ 2 + 5) * cprsPolynomial n x + (x * (2 * x ^ 2 + 5)) * P1 x)) *
            (2 * x ^ 2 + 1) ^ 2 -
          num1 x * (8 * x * (2 * x ^ 2 + 1))) /
          ((2 * x ^ 2 + 1) ^ 2) ^ 2) * Real.exp (-(x ^ 2 / 2)) +
        (num1 x / (2 * x ^ 2 + 1) ^ 2) * (-x * Real.exp (-(x ^ 2 / 2))) := by
      rw [hd1_eq]
      exact (hrat_d.mul (hexp_d x)).deriv
    have hpoly_ode := congr_arg (Polynomial.aeval x) (cprsPolyInt_ode hn)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_natCast, map_zero,
      Polynomial.aeval_X] at hpoly_ode
    have hP2_rel : (2 * x ^ 2 + 1) * P2x =
        2 * x * (2 * x ^ 2 + 5) * P1 x -
          2 * (n : ℝ) * (2 * x ^ 2 + 1) * cprsPolynomial n x := by
      dsimp only [P1, P2x, cprsPolynomial]
      linarith
    rw [hP2_rel] at hd2
    rw [hd2, cprsPotential_apply, cprsWavefunction, cprsEigenvalue_apply]
    dsimp only [num1]
    have hne : 2 * x ^ 2 + 1 ≠ 0 := (hu_pos x).ne'
    field_simp [hne]
    ring
  · simp [cprsWavefunction, cprsPolynomial, cprsPolyInt]

/-! ### Section 6: Rational Double-Well Partner Potential (Eq. (6.9) & Qualitative Profile) -/

/-- Extended rational double-well partner potential
$V_{\mathrm{eff}}^+(x) = x^2 + \frac{8}{2x^2 + 1} + \frac{32x^2}{(2x^2 + 1)^2} +
\frac{256}{(2x^2 + 1)^3} - \frac{2048x^2}{(2x^2 + 1)^4}$
(`main.tex`, Eq. (6.9), ``, line 363). -/
def doubleWellPotential (x : ℝ) : ℝ :=
  x ^ 2 + 8 / (2 * x ^ 2 + 1) + 32 * x ^ 2 / (2 * x ^ 2 + 1) ^ 2 +
    256 / (2 * x ^ 2 + 1) ^ 3 - 2048 * x ^ 2 / (2 * x ^ 2 + 1) ^ 4

@[simp]
theorem doubleWellPotential_apply (x : ℝ) :
    doubleWellPotential x =
      x ^ 2 + 8 / (2 * x ^ 2 + 1) + 32 * x ^ 2 / (2 * x ^ 2 + 1) ^ 2 +
        256 / (2 * x ^ 2 + 1) ^ 3 - 2048 * x ^ 2 / (2 * x ^ 2 + 1) ^ 4 := by
  rfl

/-- Exact derivation of `doubleWellPotential` as the upper partner effective potential
$V_{\mathrm{eff}}^+(x)$ for $v_f(x) = \frac{8}{2x^2 + 1}$ and $\zeta(x) = x$
(`main.tex`, Eq. (6.9), line 363). -/
theorem effectivePotentialPlus_cprs_eq_doubleWell (x : ℝ) :
    effectivePotentialPlus cprsFermiVelocity
        (auxSuperpotential cprsFermiVelocity cprsAuxFunction) x =
      doubleWellPotential x := by
  rcases cprsFermiVelocity_derivs x with ⟨hu_pos, hvf_c2, hd1, hd2⟩
  have haux := (effectivePotentials_auxSuperpotential_eq cprsFermiVelocity cprsAuxFunction x
    hvf_c2 differentiableAt_id).1
  have hd_aux : deriv cprsAuxFunction x = 1 := by
    change deriv (fun z : ℝ => z) x = 1
    exact deriv_id x
  rw [haux, hd1, hd2, hd_aux, cprsFermiVelocity_apply, cprsAuxFunction_apply,
    doubleWellPotential_apply]
  have hne : 2 * x ^ 2 + 1 ≠ 0 := hu_pos.ne'
  field_simp [hne]
  ring

private lemma hasDerivAt_doubleWellPotential (x : ℝ) :
    HasDerivAt doubleWellPotential
      (2 * x - 32 * x / (2 * x ^ 2 + 1) ^ 2 + 64 * x / (2 * x ^ 2 + 1) ^ 2 -
        256 * x ^ 3 / (2 * x ^ 2 + 1) ^ 3 - 3072 * x / (2 * x ^ 2 + 1) ^ 4 -
        4096 * x / (2 * x ^ 2 + 1) ^ 4 + 32768 * x ^ 3 / (2 * x ^ 2 + 1) ^ 5) x := by
  have hu_pos : 0 < 2 * x ^ 2 + 1 := by positivity
  have hu_ne : 2 * x ^ 2 + 1 ≠ 0 := hu_pos.ne'
  have hx2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
    have hm := (hasDerivAt_id x).mul (hasDerivAt_id x)
    convert hm using 1
    · ext z; simp [sq]
    · simp; ring
  have hu : HasDerivAt (fun z : ℝ => 2 * z ^ 2 + 1) (4 * x) x := by
    convert (hx2.const_mul 2).add_const 1 using 1
    ring
  have hu2 : HasDerivAt (fun z : ℝ => (2 * z ^ 2 + 1) ^ 2) (8 * x * (2 * x ^ 2 + 1)) x := by
    convert hu.mul hu using 1
    · ext z; simp [sq]
    · ring
  have hu3 : HasDerivAt (fun z : ℝ => (2 * z ^ 2 + 1) ^ 3)
      (12 * x * (2 * x ^ 2 + 1) ^ 2) x := by
    convert hu2.mul hu using 1
    · ext z; simp only [Pi.mul_apply]; ring
    · ring
  have hu4 : HasDerivAt (fun z : ℝ => (2 * z ^ 2 + 1) ^ 4)
      (16 * x * (2 * x ^ 2 + 1) ^ 3) x := by
    convert hu3.mul hu using 1
    · ext z; simp only [Pi.mul_apply]; ring
    · ring
  have ht2 : HasDerivAt (fun z : ℝ => 8 / (2 * z ^ 2 + 1))
      (-32 * x / (2 * x ^ 2 + 1) ^ 2) x := by
    convert (hasDerivAt_const x (8 : ℝ)).div hu hu_ne using 1
    ring
  have ht3 : HasDerivAt (fun z : ℝ => 32 * z ^ 2 / (2 * z ^ 2 + 1) ^ 2)
      (64 * x / (2 * x ^ 2 + 1) ^ 2 - 256 * x ^ 3 / (2 * x ^ 2 + 1) ^ 3) x := by
    convert (hx2.const_mul 32).div hu2 (pow_ne_zero 2 hu_ne) using 1
    field_simp [hu_ne]
    ring
  have ht4 : HasDerivAt (fun z : ℝ => 256 / (2 * z ^ 2 + 1) ^ 3)
      (-3072 * x / (2 * x ^ 2 + 1) ^ 4) x := by
    convert (hasDerivAt_const x (256 : ℝ)).div hu3 (pow_ne_zero 3 hu_ne) using 1
    field_simp [hu_ne]
    ring
  have ht5 : HasDerivAt (fun z : ℝ => 2048 * z ^ 2 / (2 * z ^ 2 + 1) ^ 4)
      (4096 * x / (2 * x ^ 2 + 1) ^ 4 - 32768 * x ^ 3 / (2 * x ^ 2 + 1) ^ 5) x := by
    convert (hx2.const_mul 2048).div hu4 (pow_ne_zero 4 hu_ne) using 1
    field_simp [hu_ne]
    ring
  have hall := (((hx2.add ht2).add ht3).add ht4).sub ht5
  convert hall using 1
  · ext z; exact doubleWellPotential_apply z
  · ring

private def doubleWellSlope (u : ℝ) : ℝ :=
  2 - 96 / u ^ 2 + 128 / u ^ 3 + 9216 / u ^ 4 - 16384 / u ^ 5

private def doubleWellSlopeDeriv (u : ℝ) : ℝ :=
  192 / u ^ 3 - 384 / u ^ 4 - 36864 / u ^ 5 + 81920 / u ^ 6

private lemma deriv_doubleWellPotential_eq (x : ℝ) :
    deriv doubleWellPotential x = x * doubleWellSlope (2 * x ^ 2 + 1) := by
  have hu_ne : 2 * x ^ 2 + 1 ≠ 0 := by positivity
  rw [(hasDerivAt_doubleWellPotential x).deriv, doubleWellSlope]
  field_simp [hu_ne]
  ring

private lemma hasDerivAt_doubleWellSlope {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt doubleWellSlope (doubleWellSlopeDeriv u) u := by
  have h0 : HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 u := hasDerivAt_const u 2
  have h2 : HasDerivAt (fun t : ℝ => 96 / t ^ 2) (-192 / u ^ 3) u := by
    refine ((hasDerivAt_const u (96 : ℝ)).fun_div (hasDerivAt_pow 2 u)
      (pow_ne_zero 2 hu)).congr_deriv ?_
    norm_num
    field_simp [hu]
    ring
  have h3 : HasDerivAt (fun t : ℝ => 128 / t ^ 3) (-384 / u ^ 4) u := by
    refine ((hasDerivAt_const u (128 : ℝ)).fun_div (hasDerivAt_pow 3 u)
      (pow_ne_zero 3 hu)).congr_deriv ?_
    norm_num
    field_simp [hu]
    ring
  have h4 : HasDerivAt (fun t : ℝ => 9216 / t ^ 4) (-36864 / u ^ 5) u := by
    refine ((hasDerivAt_const u (9216 : ℝ)).fun_div (hasDerivAt_pow 4 u)
      (pow_ne_zero 4 hu)).congr_deriv ?_
    norm_num
    field_simp [hu]
    ring
  have h5 : HasDerivAt (fun t : ℝ => 16384 / t ^ 5) (-81920 / u ^ 6) u := by
    refine ((hasDerivAt_const u (16384 : ℝ)).fun_div (hasDerivAt_pow 5 u)
      (pow_ne_zero 5 hu)).congr_deriv ?_
    norm_num
    field_simp [hu]
    ring
  have hall := (((h0.sub h2).add h3).add h4).sub h5
  refine (hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  dsimp only [doubleWellSlopeDeriv]
  ring

private lemma hasDerivAt_deriv_doubleWellPotential (x : ℝ) :
    HasDerivAt (deriv doubleWellPotential)
      (doubleWellSlope (2 * x ^ 2 + 1) +
        4 * x ^ 2 * doubleWellSlopeDeriv (2 * x ^ 2 + 1)) x := by
  have hu_pos : 0 < 2 * x ^ 2 + 1 := by positivity
  have hu_ne : 2 * x ^ 2 + 1 ≠ 0 := hu_pos.ne'
  have hx2 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hu_d : HasDerivAt (fun z : ℝ => 2 * z ^ 2 + 1) (4 * x) x := by
    convert (hx2.const_mul 2).add_const 1 using 1
    ring
  have hcomp : HasDerivAt (fun z : ℝ => doubleWellSlope (2 * z ^ 2 + 1))
      (doubleWellSlopeDeriv (2 * x ^ 2 + 1) * (4 * x)) x := by
    change HasDerivAt (doubleWellSlope ∘ fun z : ℝ => 2 * z ^ 2 + 1) _ x
    exact (hasDerivAt_doubleWellSlope hu_ne).comp x hu_d
  have hmul : HasDerivAt (fun z : ℝ => z * doubleWellSlope (2 * z ^ 2 + 1))
      (1 * doubleWellSlope (2 * x ^ 2 + 1) +
        x * (doubleWellSlopeDeriv (2 * x ^ 2 + 1) * (4 * x))) x :=
    (hasDerivAt_id x).mul hcomp
  refine (hmul.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => deriv_doubleWellPotential_eq z)).congr_deriv ?_
  ring

open scoped Topology in
private lemma isLocalMin_of_deriv_eq_zero_of_deriv2_pos {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ∀ x, DifferentiableAt ℝ f x) (hd1 : deriv f x₀ = 0)
    (hd2 : DifferentiableAt ℝ (deriv f) x₀) (hd2_pos : 0 < deriv (deriv f) x₀) :
    IsLocalMin f x₀ := by
  have htend : Filter.Tendsto (slope (deriv f) x₀) (𝓝[≠] x₀) (𝓝 (deriv (deriv f) x₀)) :=
    hasDerivAt_iff_tendsto_slope.mp hd2.hasDerivAt
  have hev : ∀ᶠ c in 𝓝[≠] x₀, 0 < slope (deriv f) x₀ c :=
    htend.eventually (eventually_gt_nhds hd2_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun x hx_dist => ?_⟩
  rw [Real.dist_eq] at hx_dist
  rcases lt_trichotomy x x₀ with hx_lt | rfl | hx_gt
  · have hcont : ContinuousOn f (Icc x x₀) :=
      fun z _ => (hf z).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Ioo x x₀, HasDerivAt f (deriv f z) z :=
      fun z _ => (hf z).hasDerivAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hx_lt hcont hderiv
    have hc_dist : dist c x₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_mem.2)]
      rw [abs_of_neg (sub_neg.mpr hx_lt)] at hx_dist
      linarith [hc_mem.1]
    have hslope : 0 < slope (deriv f) x₀ c := hδ hc_dist hc_mem.2.ne
    rw [slope_def_field, hd1, sub_zero] at hslope
    have hc_sub_neg : c - x₀ < 0 := sub_neg.mpr hc_mem.2
    rw [lt_div_iff_of_neg hc_sub_neg, zero_mul] at hslope
    have hx_sub_pos : 0 < x₀ - x := sub_pos.mpr hx_lt
    have hdiff : f x₀ - f x = deriv f c * (x₀ - x) := by
      rw [hc_eq, div_mul_cancel₀ _ hx_sub_pos.ne']
    have hneg : deriv f c * (x₀ - x) < 0 := mul_neg_of_neg_of_pos hslope hx_sub_pos
    linarith
  · exact le_rfl
  · have hcont : ContinuousOn f (Icc x₀ x) :=
      fun z _ => (hf z).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Ioo x₀ x, HasDerivAt f (deriv f z) z :=
      fun z _ => (hf z).hasDerivAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hx_gt hcont hderiv
    have hc_dist : dist c x₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_mem.1)]
      rw [abs_of_pos (sub_pos.mpr hx_gt)] at hx_dist
      linarith [hc_mem.2]
    have hslope : 0 < slope (deriv f) x₀ c := hδ hc_dist hc_mem.1.ne'
    rw [slope_def_field, hd1, sub_zero] at hslope
    have hc_sub_pos : 0 < c - x₀ := sub_pos.mpr hc_mem.1
    rw [lt_div_iff₀ hc_sub_pos, zero_mul] at hslope
    have hx_sub_pos : 0 < x - x₀ := sub_pos.mpr hx_gt
    have hdiff : f x - f x₀ = deriv f c * (x - x₀) := by
      rw [hc_eq, div_mul_cancel₀ _ hx_sub_pos.ne']
    have hpos : 0 < deriv f c * (x - x₀) := mul_pos hslope hx_sub_pos
    linarith

private lemma isLocalMax_of_deriv_eq_zero_of_deriv2_neg {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ∀ x, DifferentiableAt ℝ f x) (hd1 : deriv f x₀ = 0)
    (hd2 : DifferentiableAt ℝ (deriv f) x₀) (hd2_neg : deriv (deriv f) x₀ < 0) :
    IsLocalMax f x₀ := by
  have hmin : IsLocalMin (-f) x₀ := by
    refine isLocalMin_of_deriv_eq_zero_of_deriv2_pos (fun x => (hf x).neg) ?_ ?_ ?_
    · rw [deriv.neg, hd1, neg_zero]
    · rw [deriv.neg']
      exact hd2.neg
    · rw [deriv.neg', show (fun x => -deriv f x) = -(deriv f) from rfl, deriv.neg]
      exact neg_pos.mpr hd2_neg
  have hmax : IsLocalMax (fun x => -(-f) x) x₀ := hmin.neg
  rwa [show (fun x => -(-f) x) = f from funext fun x => neg_neg (f x)] at hmax

/-- Qualitative double-well profile properties of $V_{\mathrm{eff}}^+(x)$ (`main.tex`, line 365):
even symmetry, central local maximum $V_{\mathrm{eff}}^+(0) = 264$ with
$(V_{\mathrm{eff}}^+)'(0) = 0$ and $(V_{\mathrm{eff}}^+)''(0) < 0$, and existence of symmetric
off-origin local minima $\pm x_{\min}$ with $x_{\min} \in (3/5, 2/3)$,
$(V_{\mathrm{eff}}^+)'(\pm x_{\min}) = 0$, $(V_{\mathrm{eff}}^+)''(\pm x_{\min}) > 0$, and
$V_{\mathrm{eff}}^+(x_{\min}) < -25$. -/
theorem doubleWellPotential_profile_properties :
    (∀ x, doubleWellPotential (-x) = doubleWellPotential x) ∧
      doubleWellPotential 0 = 264 ∧
      deriv doubleWellPotential 0 = 0 ∧
      deriv (deriv doubleWellPotential) 0 < 0 ∧
      IsLocalMax doubleWellPotential 0 ∧
      ∃ x_min ∈ Set.Ioo (3 / 5 : ℝ) (2 / 3 : ℝ),
        deriv doubleWellPotential x_min = 0 ∧
          deriv doubleWellPotential (-x_min) = 0 ∧
          0 < deriv (deriv doubleWellPotential) x_min ∧
          0 < deriv (deriv doubleWellPotential) (-x_min) ∧
          IsLocalMin doubleWellPotential x_min ∧
          IsLocalMin doubleWellPotential (-x_min) ∧
          doubleWellPotential x_min < -25 := by
  have hd0 : deriv doubleWellPotential 0 = 0 := by
    rw [deriv_doubleWellPotential_eq, doubleWellSlope]
    norm_num
  have hd2_0_neg : deriv (deriv doubleWellPotential) 0 < 0 := by
    rw [(hasDerivAt_deriv_doubleWellPotential 0).deriv, doubleWellSlope, doubleWellSlopeDeriv]
    norm_num
  have hdiff_all : ∀ z : ℝ, DifferentiableAt ℝ doubleWellPotential z :=
    fun z => (hasDerivAt_doubleWellPotential z).differentiableAt
  have hmax0 : IsLocalMax doubleWellPotential 0 :=
    isLocalMax_of_deriv_eq_zero_of_deriv2_neg hdiff_all hd0
      (hasDerivAt_deriv_doubleWellPotential 0).differentiableAt hd2_0_neg
  refine ⟨?_, ?_, hd0, hd2_0_neg, hmax0, ?_⟩
  · intro x; simp only [doubleWellPotential_apply]; ring
  · simp only [doubleWellPotential_apply]; norm_num
  · have hd_cont : Continuous (deriv doubleWellPotential) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_deriv_doubleWellPotential x).continuousAt
    have hd_left : deriv doubleWellPotential (157 / 250 : ℝ) < 0 := by
      rw [deriv_doubleWellPotential_eq, doubleWellSlope]; norm_num
    have hd_right : 0 < deriv doubleWellPotential (3141 / 5000 : ℝ) := by
      rw [deriv_doubleWellPotential_eq, doubleWellSlope]; norm_num
    have h0_mem : (0 : ℝ) ∈ Set.Icc (deriv doubleWellPotential (157 / 250))
        (deriv doubleWellPotential (3141 / 5000)) := ⟨hd_left.le, hd_right.le⟩
    obtain ⟨x_min, hx_mem, hx_zero⟩ := intermediate_value_Icc (by norm_num)
      hd_cont.continuousOn h0_mem
    have hx_gt : (157 / 250 : ℝ) < x_min :=
      lt_of_le_of_ne hx_mem.1 (fun h => by rw [← h] at hx_zero; linarith)
    have hx_lt : x_min < (3141 / 5000 : ℝ) :=
      lt_of_le_of_ne hx_mem.2 (fun h => by rw [h] at hx_zero; linarith)
    have hx_neg_zero : deriv doubleWellPotential (-x_min) = 0 := by
      have h0 := hx_zero
      rw [deriv_doubleWellPotential_eq] at h0 ⊢
      rw [show (-x_min) ^ 2 = x_min ^ 2 by ring]
      linear_combination -h0
    have hx2_lo : (157 / 250 : ℝ) ^ 2 < x_min ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num), abs_of_pos (by linarith)]; exact hx_gt)
    have hx2_hi : x_min ^ 2 < (3141 / 5000 : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by linarith), abs_of_pos (by norm_num)]; exact hx_lt)
    let u : ℝ := 2 * x_min ^ 2 + 1
    have hu_lo : (17887 / 10000 : ℝ) < u := by dsimp [u]; nlinarith
    have hu_hi : u < (17893 / 10000 : ℝ) := by dsimp [u]; nlinarith
    have hu_pos : 0 < u := by linarith
    have hu2_lo : (17887 / 10000 : ℝ) ^ 2 < u ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num), abs_of_pos hu_pos]; exact hu_lo)
    have hu2_hi : u ^ 2 < (17893 / 10000 : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hu_pos, abs_of_pos (by norm_num)]; exact hu_hi)
    have hu3_lo : (17887 / 10000 : ℝ) ^ 3 < u ^ 3 :=
      pow_lt_pow_left₀ hu_lo (by norm_num) (by decide)
    have hu4_hi : u ^ 4 < (17893 / 10000 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hu_hi hu_pos.le (by decide)
    have hslope_zero : doubleWellSlope u = 0 := by
      have hmul0 : x_min * doubleWellSlope u = 0 := by
        rw [← deriv_doubleWellPotential_eq]
        exact hx_zero
      exact (mul_eq_zero.mp hmul0).resolve_left (by linarith)
    have hpoly_bound : (0 : ℝ) < 192 * (17887 / 10000 : ℝ) ^ 3 -
        384 * (17893 / 10000 : ℝ) ^ 2 - 36864 * (17893 / 10000 : ℝ) + 81920 := by
      norm_num
    have hnum_pos : 0 < 192 * u ^ 3 - 384 * u ^ 2 - 36864 * u + 81920 := by
      linarith [hu3_lo, hu2_hi, hu_hi, hpoly_bound]
    have hsloped_eq : doubleWellSlopeDeriv u =
        (192 * u ^ 3 - 384 * u ^ 2 - 36864 * u + 81920) / u ^ 6 := by
      rw [doubleWellSlopeDeriv]
      field_simp [hu_pos.ne']
    have hsloped_pos : 0 < doubleWellSlopeDeriv u := by
      rw [hsloped_eq]
      exact div_pos hnum_pos (pow_pos hu_pos 6)
    have hd2_xmin_eq : deriv (deriv doubleWellPotential) x_min =
        4 * x_min ^ 2 * doubleWellSlopeDeriv u := by
      rw [(hasDerivAt_deriv_doubleWellPotential x_min).deriv]
      change doubleWellSlope u + 4 * x_min ^ 2 * doubleWellSlopeDeriv u =
        4 * x_min ^ 2 * doubleWellSlopeDeriv u
      rw [hslope_zero, zero_add]
    have hd2_xmin_pos : 0 < deriv (deriv doubleWellPotential) x_min := by
      rw [hd2_xmin_eq]
      exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith))) hsloped_pos
    have hd2_neg_xmin_eq : deriv (deriv doubleWellPotential) (-x_min) =
        deriv (deriv doubleWellPotential) x_min := by
      rw [(hasDerivAt_deriv_doubleWellPotential (-x_min)).deriv,
        (hasDerivAt_deriv_doubleWellPotential x_min).deriv,
        show (-x_min) ^ 2 = x_min ^ 2 by ring]
    have hd2_neg_xmin_pos : 0 < deriv (deriv doubleWellPotential) (-x_min) := by
      rw [hd2_neg_xmin_eq]
      exact hd2_xmin_pos
    have hmin_pos : IsLocalMin doubleWellPotential x_min :=
      isLocalMin_of_deriv_eq_zero_of_deriv2_pos hdiff_all hx_zero
        (hasDerivAt_deriv_doubleWellPotential x_min).differentiableAt hd2_xmin_pos
    have hmin_neg : IsLocalMin doubleWellPotential (-x_min) :=
      isLocalMin_of_deriv_eq_zero_of_deriv2_pos hdiff_all hx_neg_zero
        (hasDerivAt_deriv_doubleWellPotential (-x_min)).differentiableAt hd2_neg_xmin_pos
    have hval : doubleWellPotential x_min < -25 := by
      have h1 : 8 / u < 8 / (17887 / 10000 : ℝ) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hu_lo
      have h2 : 32 * x_min ^ 2 / u ^ 2 <
          32 * (3141 / 5000 : ℝ) ^ 2 / (17887 / 10000 : ℝ) ^ 2 := by
        have hnum : 32 * x_min ^ 2 < 32 * (3141 / 5000 : ℝ) ^ 2 := by linarith
        exact div_lt_div₀ hnum (le_of_lt hu2_lo) (by norm_num) (by positivity)
      have h3 : 256 / u ^ 3 < 256 / (17887 / 10000 : ℝ) ^ 3 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hu3_lo
      have h4 : 2048 * (157 / 250 : ℝ) ^ 2 / (17893 / 10000 : ℝ) ^ 4 <
          2048 * x_min ^ 2 / u ^ 4 := by
        have hnum : 2048 * (157 / 250 : ℝ) ^ 2 < 2048 * x_min ^ 2 := by linarith
        exact div_lt_div₀ hnum (le_of_lt hu4_hi) (by positivity) (by positivity)
      have hsum : (3141 / 5000 : ℝ) ^ 2 + 8 / (17887 / 10000 : ℝ) +
          32 * (3141 / 5000 : ℝ) ^ 2 / (17887 / 10000 : ℝ) ^ 2 +
          256 / (17887 / 10000 : ℝ) ^ 3 -
          2048 * (157 / 250 : ℝ) ^ 2 / (17893 / 10000 : ℝ) ^ 4 < -25 := by norm_num
      rw [doubleWellPotential_apply]
      change x_min ^ 2 + 8 / u + 32 * x_min ^ 2 / u ^ 2 + 256 / u ^ 3 -
        2048 * x_min ^ 2 / u ^ 4 < -25
      linarith
    exact ⟨x_min, ⟨by linarith, by linarith⟩, hx_zero, hx_neg_zero,
      hd2_xmin_pos, hd2_neg_xmin_pos, hmin_pos, hmin_neg, hval⟩

/-- Compiled discrepancy witness for the prose numerical minimum remark in `main.tex`, line 365:
at $x = 0.964633$, the exact potential $V_{\mathrm{eff}}^+(x)$ of Eq. (6.9) evaluates to a
strictly negative value ($\approx -10.14644 < 0 \neq 3.74132$) and is not a critical point
($(V_{\mathrm{eff}}^+)'(0.964633) > 0$). -/
theorem doubleWell_prose_minimum_discrepancy :
    doubleWellPotential (964633 / 1000000) < 0 ∧
      doubleWellPotential (964633 / 1000000) ≠ 374132 / 100000 ∧
      deriv doubleWellPotential (964633 / 1000000) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [doubleWellPotential_apply]; norm_num
  · rw [doubleWellPotential_apply]; norm_num
  · rw [(hasDerivAt_doubleWellPotential (964633 / 1000000)).deriv]; norm_num

end

end Papers.arxiv_2107_01668

end
