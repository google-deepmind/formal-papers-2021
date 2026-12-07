module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Comment on `Exact solution of
   the position-dependent effective mass and angular frequency Schr\"odinger equation: harmonic
   oscillator model with quantized confinement parameter'", arXiv:2105.02707 (v2),
   https://arxiv.org/abs/2105.02707. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShiftedWeight
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2105_02707.PointCanonical
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Exact Bound States of the Constant-Mass Rosen–Morse II Potential

Formalization of the constant-mass Rosen–Morse II potential, its bound-state energies,
Jacobi-polynomial wavefunctions, `L²(ℝ)` normalization, `B = 0` Gegenbauer specialization, and
source discrepancy counterexamples from `main.tex`
(`arXiv:2105.02707v2`, standard Lean axioms).

## Main declarations

* `rosenMorseIIPotential`, `rosenMorseIIEnergy`: constant-mass Rosen–Morse II potential `U(u)` and
  bound-state eigenvalues `ε_n`.
* `rosenMorseIINorm`, `rosenMorseIIWavefunction`, `rosenMorseIIWavefunction_contDiff`,
  `rosenMorseIIWavefunction_schrodinger`, `rosenMorseIIWavefunction_norm_sq`: Jacobi-polynomial
  bound-state wavefunctions, `C²` regularity, Schrödinger equation, and `L²(ℝ)` normalization.
* `rosenMorseIIWavefunctionGegenbauer`, `rosenMorseIIWavefunction_zero_eq_gegenbauer`,
  `rosenMorseIIWavefunctionGegenbauer_schrodinger`, `rosenMorseIIWavefunctionGegenbauer_norm_sq`:
  repaired `B = 0` Gegenbauer specialization (`tanh u` argument).
* `rosenMorseII_bound_nonempty_iff`, `rosenMorseII_bound_condition_counterexample`,
  `rosenMorseII_literal_eq17_counterexample`, `rosenMorseII_nonvacuity_witness`: sharp parameter
  regime, counterexamples, and non-vacuity witness.

## Source correspondence

* Eq. (12) `` (L131–133): `rosenMorseIIPotential` with repaired parameter
  regime `0 < A`, `|B| < A ^ 2` (`rosenMorseII_bound_nonempty_iff`,
  `rosenMorseII_bound_condition_counterexample`).
* Eq. (13) (L138–140): `rosenMorseIIEnergy` for `(n : ℝ) < A - Real.sqrt |B|`.
* Eqs. (14)–(15) (L144–155): `rosenMorseIINorm`, `rosenMorseIIWavefunction`,
  `rosenMorseIIWavefunction_contDiff`, and `rosenMorseIIWavefunction_schrodinger`.
* Eq. (16) (L160): `rosenMorseIIWavefunction_norm_sq` (`∫ u : ℝ, (φ_n u) ^ 2 = 1`).
* Eq. (17) `` (L165–172): `rosenMorseIIWavefunctionGegenbauer` (repaired argument
  `Real.tanh u`), `rosenMorseIIWavefunction_zero_eq_gegenbauer`,
  `rosenMorseIIWavefunctionGegenbauer_schrodinger`, `rosenMorseIIWavefunctionGegenbauer_norm_sq`,
  and `rosenMorseII_literal_eq17_counterexample` (`rosenMorseIIWavefunctionGegenbauerLiteral`).

## Formalization Notes

See `README.md#formalization-notes`:
* Erratum 1 (`main.tex:132`, ``): Eq. (12) writes `B < A^2` instead of
  `0 < A ∧ |B| < A^2` (`rosenMorseII_bound_condition_counterexample`,
  `rosenMorseII_bound_nonempty_iff`).
* Erratum 2 (`main.tex:169`, ``): Eq. (17) writes `C_n^{(A - n + 1/2)}(u)` instead of
  `C_n^{(A - n + 1/2)}(tanh u)` (`rosenMorseII_literal_eq17_counterexample`).
-/

public section

namespace Papers.arxiv_2105_02707

open Filter MeasureTheory Polynomial Set
open scoped ContDiff

/-! ### 1. Potential, Energies, Normalization, and Wavefunctions -/

/-- The constant-mass Rosen–Morse II potential `U(u) = -A(A + 1) sech² u + 2B tanh u` on `ℝ`. -/
noncomputable def rosenMorseIIPotential (A B u : ℝ) : ℝ :=
  -A * (A + 1) * (Real.cosh u)⁻¹ ^ 2 + 2 * B * Real.tanh u

/-- Unapplied definitional formula for `rosenMorseIIPotential`. -/
theorem rosenMorseIIPotential_def (A B : ℝ) :
    rosenMorseIIPotential A B = fun u ↦
      -A * (A + 1) * (Real.cosh u)⁻¹ ^ 2 + 2 * B * Real.tanh u := by
  rfl

/-- Applied definitional formula for `rosenMorseIIPotential`. -/
@[simp, grind =]
theorem rosenMorseIIPotential_apply (A B u : ℝ) :
    rosenMorseIIPotential A B u =
      -A * (A + 1) * (Real.cosh u)⁻¹ ^ 2 + 2 * B * Real.tanh u := by
  rfl

/-- Bound-state energy eigenvalue `ε_n = -(A - n)² - B² / (A - n)²` for the Rosen–Morse II
potential. -/
noncomputable def rosenMorseIIEnergy (A B : ℝ) (n : ℕ) : ℝ :=
  -(A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2

/-- Unapplied definitional formula for `rosenMorseIIEnergy`. -/
theorem rosenMorseIIEnergy_def :
    rosenMorseIIEnergy = fun A B (n : ℕ) ↦ -(A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2 := by
  rfl

/-- Applied definitional formula for `rosenMorseIIEnergy`. -/
@[simp, grind =]
theorem rosenMorseIIEnergy_apply (A B : ℝ) (n : ℕ) :
    rosenMorseIIEnergy A B n = -(A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2 := by
  rfl

/-- Specialization of `rosenMorseIIEnergy` at `B = 0`. -/
theorem rosenMorseIIEnergy_zero (A : ℝ) (n : ℕ) :
    rosenMorseIIEnergy A 0 n = -(A - (n : ℝ)) ^ 2 := by
  simp

/-- Normalization constant `𝒩_n` for the Rosen–Morse II bound-state wavefunction. -/
noncomputable def rosenMorseIINorm (A B : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) - A) *
    Real.sqrt ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) *
      ((A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2) /
      ((A - (n : ℝ)) * Real.Gamma (A + 1 + B / (A - (n : ℝ))) *
        Real.Gamma (A + 1 - B / (A - (n : ℝ)))))

/-- Unapplied definitional formula for `rosenMorseIINorm`. -/
theorem rosenMorseIINorm_def :
    rosenMorseIINorm = fun A B (n : ℕ) ↦
      (2 : ℝ) ^ ((n : ℝ) - A) *
        Real.sqrt ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) *
          ((A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2) /
          ((A - (n : ℝ)) * Real.Gamma (A + 1 + B / (A - (n : ℝ))) *
            Real.Gamma (A + 1 - B / (A - (n : ℝ))))) := by
  rfl

/-- Applied definitional formula for `rosenMorseIINorm`. -/
@[simp, grind =]
theorem rosenMorseIINorm_apply (A B : ℝ) (n : ℕ) :
    rosenMorseIINorm A B n =
      (2 : ℝ) ^ ((n : ℝ) - A) *
        Real.sqrt ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) *
          ((A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2) /
          ((A - (n : ℝ)) * Real.Gamma (A + 1 + B / (A - (n : ℝ))) *
            Real.Gamma (A + 1 - B / (A - (n : ℝ))))) := by
  rfl

/-- Bound-state wavefunction `φ_n(u)` for the Rosen–Morse II potential in Jacobi-polynomial
form. -/
noncomputable def rosenMorseIIWavefunction (A B : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  rosenMorseIINorm A B n *
    (1 - Real.tanh u) ^ ((A - (n : ℝ) + B / (A - (n : ℝ))) / 2) *
    (1 + Real.tanh u) ^ ((A - (n : ℝ) - B / (A - (n : ℝ))) / 2) *
    (jacobiPoly ℝ
      (A - (n : ℝ) + B / (A - (n : ℝ)))
      (A - (n : ℝ) - B / (A - (n : ℝ))) n).eval (Real.tanh u)

/-- Unapplied definitional formula for `rosenMorseIIWavefunction`. -/
theorem rosenMorseIIWavefunction_def (A B : ℝ) (n : ℕ) :
    rosenMorseIIWavefunction A B n = fun u ↦
      rosenMorseIINorm A B n *
        (1 - Real.tanh u) ^ ((A - (n : ℝ) + B / (A - (n : ℝ))) / 2) *
        (1 + Real.tanh u) ^ ((A - (n : ℝ) - B / (A - (n : ℝ))) / 2) *
        (jacobiPoly ℝ
          (A - (n : ℝ) + B / (A - (n : ℝ)))
          (A - (n : ℝ) - B / (A - (n : ℝ))) n).eval (Real.tanh u) := by
  rfl

/-- Applied definitional formula for `rosenMorseIIWavefunction`. -/
@[simp, grind =]
theorem rosenMorseIIWavefunction_apply (A B : ℝ) (n : ℕ) (u : ℝ) :
    rosenMorseIIWavefunction A B n u =
      rosenMorseIINorm A B n *
        (1 - Real.tanh u) ^ ((A - (n : ℝ) + B / (A - (n : ℝ))) / 2) *
        (1 + Real.tanh u) ^ ((A - (n : ℝ) - B / (A - (n : ℝ))) / 2) *
        (jacobiPoly ℝ
          (A - (n : ℝ) + B / (A - (n : ℝ)))
          (A - (n : ℝ) - B / (A - (n : ℝ))) n).eval (Real.tanh u) := by
  rfl

/-- Repaired Gegenbauer specialization (`B = 0`) of the Rosen–Morse II bound-state wavefunction,
evaluating `gegenbauerPoly ℝ (A - n + 1 / 2) n` at `Real.tanh u`. -/
noncomputable def rosenMorseIIWavefunctionGegenbauer (A : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Real.Gamma (2 * A - 2 * (n : ℝ) + 1) /
      ((2 : ℝ) ^ (A - (n : ℝ)) * Real.Gamma (A - (n : ℝ) + 1)) *
    Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / Real.Gamma (2 * A - (n : ℝ) + 1)) *
    (Real.cosh u)⁻¹ ^ (A - (n : ℝ)) *
    (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval (Real.tanh u)

/-- Unapplied definitional formula for `rosenMorseIIWavefunctionGegenbauer`. -/
theorem rosenMorseIIWavefunctionGegenbauer_def (A : ℝ) (n : ℕ) :
    rosenMorseIIWavefunctionGegenbauer A n = fun u ↦
      Real.Gamma (2 * A - 2 * (n : ℝ) + 1) /
          ((2 : ℝ) ^ (A - (n : ℝ)) * Real.Gamma (A - (n : ℝ) + 1)) *
        Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / Real.Gamma (2 * A - (n : ℝ) + 1)) *
        (Real.cosh u)⁻¹ ^ (A - (n : ℝ)) *
        (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval (Real.tanh u) := by
  rfl

/-- Applied definitional formula for `rosenMorseIIWavefunctionGegenbauer`. -/
@[simp, grind =]
theorem rosenMorseIIWavefunctionGegenbauer_apply (A : ℝ) (n : ℕ) (u : ℝ) :
    rosenMorseIIWavefunctionGegenbauer A n u =
      Real.Gamma (2 * A - 2 * (n : ℝ) + 1) /
          ((2 : ℝ) ^ (A - (n : ℝ)) * Real.Gamma (A - (n : ℝ) + 1)) *
        Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / Real.Gamma (2 * A - (n : ℝ) + 1)) *
        (Real.cosh u)⁻¹ ^ (A - (n : ℝ)) *
        (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval (Real.tanh u) := by
  rfl

/-- Literal formula printed in `` of the source paper, evaluating
`gegenbauerPoly ℝ (A - n + 1 / 2) n` at `u` rather than `Real.tanh u`. -/
noncomputable def rosenMorseIIWavefunctionGegenbauerLiteral (A : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Real.Gamma (2 * A - 2 * (n : ℝ) + 1) /
      ((2 : ℝ) ^ (A - (n : ℝ)) * Real.Gamma (A - (n : ℝ) + 1)) *
    Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / Real.Gamma (2 * A - (n : ℝ) + 1)) *
    (Real.cosh u)⁻¹ ^ (A - (n : ℝ)) *
    (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval u

/-- Unapplied definitional formula for `rosenMorseIIWavefunctionGegenbauerLiteral`. -/
theorem rosenMorseIIWavefunctionGegenbauerLiteral_def (A : ℝ) (n : ℕ) :
    rosenMorseIIWavefunctionGegenbauerLiteral A n = fun u ↦
      Real.Gamma (2 * A - 2 * (n : ℝ) + 1) /
          ((2 : ℝ) ^ (A - (n : ℝ)) * Real.Gamma (A - (n : ℝ) + 1)) *
        Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / Real.Gamma (2 * A - (n : ℝ) + 1)) *
        (Real.cosh u)⁻¹ ^ (A - (n : ℝ)) *
        (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval u := by
  rfl

/-- Applied definitional formula for `rosenMorseIIWavefunctionGegenbauerLiteral`. -/
@[simp, grind =]
theorem rosenMorseIIWavefunctionGegenbauerLiteral_apply (A : ℝ) (n : ℕ) (u : ℝ) :
    rosenMorseIIWavefunctionGegenbauerLiteral A n u =
      Real.Gamma (2 * A - 2 * (n : ℝ) + 1) /
          ((2 : ℝ) ^ (A - (n : ℝ)) * Real.Gamma (A - (n : ℝ) + 1)) *
        Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / Real.Gamma (2 * A - (n : ℝ) + 1)) *
        (Real.cosh u)⁻¹ ^ (A - (n : ℝ)) *
        (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval u := by
  rfl

/-! ### 2. Regularity and the Constant-Mass Schrödinger Equation -/

private lemma one_sub_tanh_pos (u : ℝ) : 0 < 1 - Real.tanh u :=
  sub_pos.mpr (Real.tanh_lt_one u)

private lemma one_add_tanh_pos (u : ℝ) : 0 < 1 + Real.tanh u := by
  linarith [Real.neg_one_lt_tanh u]

private lemma one_sub_tanh_sq_eq (u : ℝ) : 1 - Real.tanh u ^ 2 = (Real.cosh u)⁻¹ ^ 2 := by
  rw [Real.one_sub_tanh_sq, one_div, inv_pow]

private lemma hasDerivAt_tanh_sub_sq (u : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh u ^ 2) u := by
  rw [Real.one_sub_tanh_sq]
  exact Real.hasDerivAt_tanh u

/-- Every Rosen–Morse II wavefunction `rosenMorseIIWavefunction A B n` is `C²` on `ℝ`. -/
theorem rosenMorseIIWavefunction_contDiff (A B : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (rosenMorseIIWavefunction A B n) := by
  rw [rosenMorseIIWavefunction_def]
  set α : ℝ := A - (n : ℝ) + B / (A - (n : ℝ))
  set β : ℝ := A - (n : ℝ) - B / (A - (n : ℝ))
  have h1 : ContDiff ℝ 2 (fun u : ℝ ↦ (1 - Real.tanh u) ^ (α / 2)) :=
    (contDiff_const.sub Real.contDiff_tanh).rpow_const_of_ne
      (fun u ↦ (one_sub_tanh_pos u).ne')
  have h2 : ContDiff ℝ 2 (fun u : ℝ ↦ (1 + Real.tanh u) ^ (β / 2)) :=
    (contDiff_const.add Real.contDiff_tanh).rpow_const_of_ne
      (fun u ↦ (one_add_tanh_pos u).ne')
  have h3 : ContDiff ℝ 2 (fun u : ℝ ↦ (jacobiPoly ℝ α β n).eval (Real.tanh u)) := by
    have heq : (fun u : ℝ ↦ (jacobiPoly ℝ α β n).eval (Real.tanh u)) =
        fun u : ℝ ↦ aeval (Real.tanh u) (jacobiPoly ℝ α β n) := by
      ext u
      simp [aeval_def]
    rw [heq]
    exact ((jacobiPoly ℝ α β n).contDiff_aeval (n := (2 : ℕ∞ω))).comp Real.contDiff_tanh
  exact ((contDiff_const.mul h1).mul h2).mul h3

private lemma hasDerivAt_jacobiWeight_mul_poly (α β : ℝ) (R : ℝ[X]) (u : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        (1 - Real.tanh x) ^ (α / 2) * (1 + Real.tanh x) ^ (β / 2) *
          R.eval (Real.tanh x))
      ((1 - Real.tanh u) ^ (α / 2) * (1 + Real.tanh u) ^ (β / 2) *
        (((β - α) / 2 - (α + β) / 2 * Real.tanh u) * R.eval (Real.tanh u) +
          (1 - Real.tanh u ^ 2) * R.derivative.eval (Real.tanh u))) u := by
  have ht := hasDerivAt_tanh_sub_sq u
  have hm_pos : 0 < 1 - Real.tanh u := one_sub_tanh_pos u
  have hp_pos : 0 < 1 + Real.tanh u := one_add_tanh_pos u
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 - Real.tanh x) ^ (α / 2))
      (-(α / 2) * (1 + Real.tanh u) * (1 - Real.tanh u) ^ (α / 2)) u := by
    have hr :=
      ((hasDerivAt_const u (1 : ℝ)).fun_sub ht).rpow_const (p := α / 2) (Or.inl hm_pos.ne')
    refine hr.congr_deriv ?_
    rw [Real.rpow_sub_one hm_pos.ne']
    have hne : 1 - Real.tanh u ≠ 0 := hm_pos.ne'
    have hsq : 1 - Real.tanh u ^ 2 = (1 - Real.tanh u) * (1 + Real.tanh u) := by ring
    rw [hsq]
    field_simp
    ring
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 + Real.tanh x) ^ (β / 2))
      ((β / 2) * (1 - Real.tanh u) * (1 + Real.tanh u) ^ (β / 2)) u := by
    have hr :=
      ((hasDerivAt_const u (1 : ℝ)).fun_add ht).rpow_const (p := β / 2) (Or.inl hp_pos.ne')
    refine hr.congr_deriv ?_
    rw [Real.rpow_sub_one hp_pos.ne']
    have hne : 1 + Real.tanh u ≠ 0 := hp_pos.ne'
    have hsq : 1 - Real.tanh u ^ 2 = (1 - Real.tanh u) * (1 + Real.tanh u) := by ring
    rw [hsq]
    field_simp
    ring
  have h3 : HasDerivAt (fun x : ℝ ↦ R.eval (Real.tanh x))
      (R.derivative.eval (Real.tanh u) * (1 - Real.tanh u ^ 2)) u :=
    (R.hasDerivAt (Real.tanh u)).comp u ht
  refine ((h1.fun_mul h2).fun_mul h3).congr_deriv ?_
  ring

/-- Constant-mass Schrödinger equation for `rosenMorseIIWavefunction` whenever `A ≠ n`. -/
theorem rosenMorseIIWavefunction_schrodinger {A B : ℝ} {n : ℕ}
    (hn : (n : ℝ) ≠ A) (u : ℝ) :
    ODE.schrodingerOp (rosenMorseIIPotential A B) (rosenMorseIIWavefunction A B n) u =
      rosenMorseIIEnergy A B n * rosenMorseIIWavefunction A B n u := by
  set α : ℝ := A - (n : ℝ) + B / (A - (n : ℝ))
  set β : ℝ := A - (n : ℝ) - B / (A - (n : ℝ))
  set P : ℝ[X] := jacobiPoly ℝ α β n
  set ψ₀ : ℝ → ℝ := fun x ↦
    (1 - Real.tanh x) ^ (α / 2) * (1 + Real.tanh x) ^ (β / 2) * P.eval (Real.tanh x)
  have hwf : rosenMorseIIWavefunction A B n = fun x ↦ rosenMorseIINorm A B n * ψ₀ x := by
    ext x
    rw [rosenMorseIIWavefunction_apply]
    ring
  rw [hwf, ODE.schrodingerOp_smul, mul_left_comm]
  congr 1
  set Q : ℝ[X] :=
    (C ((β - α) / 2) - C ((α + β) / 2) * X) * P + (1 - X ^ 2) * P.derivative
  have hderiv1 : deriv ψ₀ = fun x ↦
      (1 - Real.tanh x) ^ (α / 2) * (1 + Real.tanh x) ^ (β / 2) * Q.eval (Real.tanh x) := by
    ext x
    rw [(hasDerivAt_jacobiWeight_mul_poly α β P x).deriv]
    simp [Q]
  have hderiv2 : deriv (deriv ψ₀) u =
      (1 - Real.tanh u) ^ (α / 2) * (1 + Real.tanh u) ^ (β / 2) *
        (((β - α) / 2 - (α + β) / 2 * Real.tanh u) * Q.eval (Real.tanh u) +
          (1 - Real.tanh u ^ 2) * Q.derivative.eval (Real.tanh u)) := by
    rw [hderiv1]
    exact (hasDerivAt_jacobiWeight_mul_poly α β Q u).deriv
  have hode := congrArg (eval (Real.tanh u)) (jacobiPoly_ode ℝ α β n)
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one, eval_zero] at hode
  have hQ' : Q.derivative =
      -C ((α + β) / 2) * P + (C ((β - α) / 2) - C ((α + β) / 2 + 2) * X) * P.derivative +
        (1 - X ^ 2) * P.derivative.derivative := by
    dsimp only [Q]
    simp only [derivative_mul, derivative_sub, derivative_C,
      derivative_X, derivative_one, derivative_X_pow, zero_sub, zero_mul, mul_one, zero_add,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_add, map_ofNat]
    ring
  have hQd_eval : Q.derivative.eval (Real.tanh u) =
      -((α + β) / 2) * P.eval (Real.tanh u) +
        ((β - α) / 2 - ((α + β) / 2 + 2) * Real.tanh u) * P.derivative.eval (Real.tanh u) +
        (1 - Real.tanh u ^ 2) * P.derivative.derivative.eval (Real.tanh u) := by
    rw [hQ']
    simp only [eval_add, eval_mul, eval_sub, eval_neg, eval_C, eval_X, eval_one, eval_pow]
  have hQ_eval : Q.eval (Real.tanh u) =
      ((β - α) / 2 - (α + β) / 2 * Real.tanh u) * P.eval (Real.tanh u) +
        (1 - Real.tanh u ^ 2) * P.derivative.eval (Real.tanh u) := by
    simp [Q]
  have hsech : (Real.cosh u)⁻¹ ^ 2 = 1 - Real.tanh u ^ 2 := (one_sub_tanh_sq_eq u).symm
  have hAne : A - (n : ℝ) ≠ 0 := sub_ne_zero.mpr hn.symm
  have hαβ_sum : α + β = 2 * (A - (n : ℝ)) := by dsimp [α, β]; ring
  have hαβ_diff : β - α = -(2 * B / (A - (n : ℝ))) := by dsimp [α, β]; ring
  rw [ODE.schrodingerOp_apply, hderiv2, rosenMorseIIPotential_apply, rosenMorseIIEnergy_apply,
    hsech, hQd_eval, hQ_eval]
  dsimp only [ψ₀]
  have hpoly :
      -(((β - α) / 2 - (α + β) / 2 * Real.tanh u) *
            (((β - α) / 2 - (α + β) / 2 * Real.tanh u) * P.eval (Real.tanh u) +
              (1 - Real.tanh u ^ 2) * P.derivative.eval (Real.tanh u)) +
          (1 - Real.tanh u ^ 2) *
            (-((α + β) / 2) * P.eval (Real.tanh u) +
              ((β - α) / 2 - ((α + β) / 2 + 2) * Real.tanh u) * P.derivative.eval (Real.tanh u) +
              (1 - Real.tanh u ^ 2) * P.derivative.derivative.eval (Real.tanh u))) +
        (-A * (A + 1) * (1 - Real.tanh u ^ 2) + 2 * B * Real.tanh u) * P.eval (Real.tanh u) =
      (-(A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2) * P.eval (Real.tanh u) := by
    have hsplit :
        (1 - Real.tanh u ^ 2) *
            ((1 - Real.tanh u ^ 2) * P.derivative.derivative.eval (Real.tanh u) +
              (β - α - (α + β + 2) * Real.tanh u) * P.derivative.eval (Real.tanh u)) =
          -(1 - Real.tanh u ^ 2) * ((n : ℝ) * ((n : ℝ) + α + β + 1) * P.eval (Real.tanh u)) := by
      linear_combination (1 - Real.tanh u ^ 2) * hode
    have halg :
        -(((β - α) / 2 - (α + β) / 2 * Real.tanh u) ^ 2 * P.eval (Real.tanh u) -
            (1 - Real.tanh u ^ 2) * ((α + β) / 2) * P.eval (Real.tanh u) +
            (1 - Real.tanh u ^ 2) *
              ((1 - Real.tanh u ^ 2) * P.derivative.derivative.eval (Real.tanh u) +
                (β - α - (α + β + 2) * Real.tanh u) * P.derivative.eval (Real.tanh u))) +
          (-A * (A + 1) * (1 - Real.tanh u ^ 2) + 2 * B * Real.tanh u) * P.eval (Real.tanh u) =
        (-(A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2) * P.eval (Real.tanh u) := by
      rw [hsplit, hαβ_sum, hαβ_diff]
      field_simp [hAne]
      ring
    linear_combination halg
  linear_combination (1 - Real.tanh u) ^ (α / 2) * (1 + Real.tanh u) ^ (β / 2) * hpoly

/-- Bound-state corollary of `rosenMorseIIWavefunction_schrodinger` under `(n : ℝ) < A - √|B|`. -/
theorem rosenMorseIIWavefunction_schrodinger_bound {A B : ℝ} {n : ℕ}
    (hn : (n : ℝ) < A - Real.sqrt |B|) (u : ℝ) :
    ODE.schrodingerOp (rosenMorseIIPotential A B) (rosenMorseIIWavefunction A B n) u =
      rosenMorseIIEnergy A B n * rosenMorseIIWavefunction A B n u := by
  have hne : (n : ℝ) ≠ A := by linarith [Real.sqrt_nonneg |B|]
  exact rosenMorseIIWavefunction_schrodinger hne u

/-! ### 3. L²(ℝ) Normalization and Gegenbauer Specialization -/

private lemma alpha_pos_of_bound {A B : ℝ} {n : ℕ} (hn : (n : ℝ) < A - Real.sqrt |B|) :
    0 < A - (n : ℝ) + B / (A - (n : ℝ)) := by
  have hsub : 0 < A - (n : ℝ) := by linarith [Real.sqrt_nonneg |B|]
  have hsq : |B| < (A - (n : ℝ)) ^ 2 := by
    have hlt : Real.sqrt |B| < A - (n : ℝ) := by linarith
    have hs : (Real.sqrt |B|) ^ 2 < (A - (n : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg |B|) two_ne_zero
    rwa [Real.sq_sqrt (abs_nonneg B)] at hs
  have hneg : -(A - (n : ℝ)) ^ 2 < B := (abs_lt.mp hsq).1
  have hdiv : -(A - (n : ℝ)) < B / (A - (n : ℝ)) := by
    rw [lt_div_iff₀ hsub]
    nlinarith
  linarith

private lemma beta_pos_of_bound {A B : ℝ} {n : ℕ} (hn : (n : ℝ) < A - Real.sqrt |B|) :
    0 < A - (n : ℝ) - B / (A - (n : ℝ)) := by
  have hsub : 0 < A - (n : ℝ) := by linarith [Real.sqrt_nonneg |B|]
  have hsq : |B| < (A - (n : ℝ)) ^ 2 := by
    have hlt : Real.sqrt |B| < A - (n : ℝ) := by linarith
    have hs : (Real.sqrt |B|) ^ 2 < (A - (n : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hlt (Real.sqrt_nonneg |B|) two_ne_zero
    rwa [Real.sq_sqrt (abs_nonneg B)] at hs
  have hpos : B < (A - (n : ℝ)) ^ 2 := (abs_lt.mp hsq).2
  have hdiv : B / (A - (n : ℝ)) < A - (n : ℝ) := by
    rw [div_lt_iff₀ hsub]
    nlinarith
  linarith

private lemma rosenMorseIIWavefunction_sq_eq (A B : ℝ) (n : ℕ) (u : ℝ) :
    let α := A - (n : ℝ) + B / (A - (n : ℝ))
    let β := A - (n : ℝ) - B / (A - (n : ℝ))
    |(Real.cosh u)⁻¹ ^ 2| •
        (rosenMorseIINorm A B n ^ 2 *
          ((1 - Real.tanh u) ^ (α - 1) * (1 + Real.tanh u) ^ (β - 1) *
            ((jacobiPoly ℝ α β n).eval (Real.tanh u)) ^ 2)) =
      (rosenMorseIIWavefunction A B n u) ^ 2 := by
  intro α β
  have hm_pos : 0 < 1 - Real.tanh u := one_sub_tanh_pos u
  have hp_pos : 0 < 1 + Real.tanh u := one_add_tanh_pos u
  have hm_sq :
      ((1 - Real.tanh u) ^ (α / 2)) ^ 2 = (1 - Real.tanh u) * (1 - Real.tanh u) ^ (α - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
    norm_num
    conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hm_pos, Real.rpow_one]
  have hp_sq :
      ((1 + Real.tanh u) ^ (β / 2)) ^ 2 = (1 + Real.tanh u) * (1 + Real.tanh u) ^ (β - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    norm_num
    conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add hp_pos, Real.rpow_one]
  rw [smul_eq_mul, abs_of_nonneg (sq_nonneg _), ← one_sub_tanh_sq_eq u,
    show 1 - Real.tanh u ^ 2 = (1 - Real.tanh u) * (1 + Real.tanh u) by ring,
    rosenMorseIIWavefunction_apply]
  change (1 - Real.tanh u) * (1 + Real.tanh u) *
      (rosenMorseIINorm A B n ^ 2 *
        ((1 - Real.tanh u) ^ (α - 1) * (1 + Real.tanh u) ^ (β - 1) *
          ((jacobiPoly ℝ α β n).eval (Real.tanh u)) ^ 2)) =
    (rosenMorseIINorm A B n *
      (1 - Real.tanh u) ^ (α / 2) * (1 + Real.tanh u) ^ (β / 2) *
      (jacobiPoly ℝ α β n).eval (Real.tanh u)) ^ 2
  calc
    (1 - Real.tanh u) * (1 + Real.tanh u) *
        (rosenMorseIINorm A B n ^ 2 *
          ((1 - Real.tanh u) ^ (α - 1) * (1 + Real.tanh u) ^ (β - 1) *
            ((jacobiPoly ℝ α β n).eval (Real.tanh u)) ^ 2)) =
        rosenMorseIINorm A B n ^ 2 *
          ((1 - Real.tanh u) * (1 - Real.tanh u) ^ (α - 1)) *
          ((1 + Real.tanh u) * (1 + Real.tanh u) ^ (β - 1)) *
          ((jacobiPoly ℝ α β n).eval (Real.tanh u)) ^ 2 := by ring
    _ = rosenMorseIINorm A B n ^ 2 * ((1 - Real.tanh u) ^ (α / 2)) ^ 2 *
          ((1 + Real.tanh u) ^ (β / 2)) ^ 2 *
          ((jacobiPoly ℝ α β n).eval (Real.tanh u)) ^ 2 := by rw [← hm_sq, ← hp_sq]
    _ = (rosenMorseIINorm A B n *
          (1 - Real.tanh u) ^ (α / 2) * (1 + Real.tanh u) ^ (β / 2) *
          (jacobiPoly ℝ α β n).eval (Real.tanh u)) ^ 2 := by ring

/-- Exact `L²(ℝ)` integrability and unit normalization for `rosenMorseIIWavefunction A B n`
under the bound-state condition `(n : ℝ) < A - Real.sqrt |B|`. -/
theorem rosenMorseIIWavefunction_norm_sq {A B : ℝ} {n : ℕ}
    (hn : (n : ℝ) < A - Real.sqrt |B|) :
    Integrable (fun u : ℝ ↦ (rosenMorseIIWavefunction A B n u) ^ 2) ∧
      ∫ u : ℝ, (rosenMorseIIWavefunction A B n u) ^ 2 = 1 := by
  set α : ℝ := A - (n : ℝ) + B / (A - (n : ℝ))
  set β : ℝ := A - (n : ℝ) - B / (A - (n : ℝ))
  set P : ℝ[X] := jacobiPoly ℝ α β n
  have hα : 0 < α := alpha_pos_of_bound hn
  have hβ : 0 < β := beta_pos_of_bound hn
  have hsub : 0 < A - (n : ℝ) := by linarith [Real.sqrt_nonneg |B|]
  have hderiv : ∀ u ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) Set.univ u := by
    intro u _
    have h := Real.hasDerivAt_tanh u
    rw [one_div, ← inv_pow] at h
    exact h.hasDerivWithinAt
  have hne : ∀ u ∈ (Set.univ : Set ℝ), (Real.cosh u)⁻¹ ^ 2 ≠ 0 := by
    intro u _
    positivity
  let g : ℝ → ℝ := fun t ↦
    rosenMorseIINorm A B n ^ 2 * ((1 - t) ^ (α - 1) * (1 + t) ^ (β - 1) * (P.eval t) ^ 2)
  have hint_g : IntegrableOn g (Ioo (-1 : ℝ) 1) := by
    have hI : IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) ^ (α - 1) * (1 + t) ^ (β - 1) * (P.eval t) ^ 2)
        volume (-1) 1 :=
      intervalIntegrable_jacobiWeight_mul (by linarith) (by linarith)
        ((Polynomial.continuous (p := P)).pow 2).continuousOn
    have hIg : IntervalIntegrable g volume (-1) 1 := hI.const_mul (rosenMorseIINorm A B n ^ 2)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hIg
    exact hIg
  have hint_eq : (fun u : ℝ ↦ |(Real.cosh u)⁻¹ ^ 2| • g (Real.tanh u)) =
      fun u : ℝ ↦ (rosenMorseIIWavefunction A B n u) ^ 2 := by
    ext u
    exact rosenMorseIIWavefunction_sq_eq A B n u
  have hint : Integrable (fun u : ℝ ↦ (rosenMorseIIWavefunction A B n u) ^ 2) := by
    rw [← integrableOn_univ, ← hint_eq,
      ← integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv
        Real.tanh_injective.injOn g,
      Real.tanh_bijOn.image_eq]
    exact hint_g
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ, ← hint_eq,
    ← integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
      Real.tanh_injective.injOn g,
    Real.tanh_bijOn.image_eq, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul, integral_jacobiPoly_shifted_weight_sq hα hβ n]
  have hrad_num : 0 < (n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) *
      ((A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2) := by
    have hdiff_pos : 0 < (A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2 := by
      have hmul : 0 < α * β := mul_pos hα hβ
      have heq : α * β = (A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2 := by
        dsimp [α, β]
        field_simp [hsub.ne']
        ring
      linarith
    have hΓ1 : 0 < Real.Gamma (2 * A - (n : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hnf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    positivity
  have hrad_den : 0 < (A - (n : ℝ)) * Real.Gamma (A + 1 + B / (A - (n : ℝ))) *
      Real.Gamma (A + 1 - B / (A - (n : ℝ))) := by
    have hΓα : 0 < Real.Gamma (A + 1 + B / (A - (n : ℝ))) := by
      rw [show A + 1 + B / (A - (n : ℝ)) = (n : ℝ) + α + 1 by dsimp [α]; ring]
      exact Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hΓβ : 0 < Real.Gamma (A + 1 - B / (A - (n : ℝ))) := by
      rw [show A + 1 - B / (A - (n : ℝ)) = (n : ℝ) + β + 1 by dsimp [β]; ring]
      exact Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    positivity
  have hnorm_sq : rosenMorseIINorm A B n ^ 2 =
      ((2 : ℝ) ^ ((n : ℝ) - A)) ^ 2 *
        ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) *
          ((A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2) /
          ((A - (n : ℝ)) * Real.Gamma (A + 1 + B / (A - (n : ℝ))) *
            Real.Gamma (A + 1 - B / (A - (n : ℝ))))) := by
    rw [rosenMorseIINorm_apply, mul_pow, Real.sq_sqrt (div_pos hrad_num hrad_den).le]
  have hpow2 : ((2 : ℝ) ^ ((n : ℝ) - A)) ^ 2 * (2 : ℝ) ^ (α + β - 1) =
      (2 : ℝ)⁻¹ := by
    have hsum : α + β = 2 * (A - (n : ℝ)) := by dsimp [α, β]; ring
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hsum,
      ← Real.rpow_add two_pos]
    push_cast
    rw [show ((n : ℝ) - A) * 2 + (2 * (A - (n : ℝ)) - 1) = -1 by ring, Real.rpow_neg_one]
  have hΓα_eq : (n : ℝ) + α + 1 = A + 1 + B / (A - (n : ℝ)) := by dsimp [α]; ring
  have hΓβ_eq : (n : ℝ) + β + 1 = A + 1 - B / (A - (n : ℝ)) := by dsimp [β]; ring
  have hΓsum_eq : (n : ℝ) + α + β + 1 = 2 * A - (n : ℝ) + 1 := by dsimp [α, β]; ring
  have hαβ_sum : α + β = 2 * (A - (n : ℝ)) := by dsimp [α, β]; ring
  have hαβ_mul : α * β = (A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2 := by
    dsimp [α, β]
    field_simp [hsub.ne']
    ring
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hΓsum_ne : Real.Gamma (2 * A - (n : ℝ) + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hΓα_ne : Real.Gamma (A + 1 + B / (A - (n : ℝ))) ≠ 0 := by
    rw [← hΓα_eq]
    exact (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hΓβ_ne : Real.Gamma (A + 1 - B / (A - (n : ℝ))) ≠ 0 := by
    rw [← hΓβ_eq]
    exact (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hdiff_ne : (A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2 ≠ 0 := by
    rw [← hαβ_mul]
    exact (mul_pos hα hβ).ne'
  rw [hnorm_sq, hΓα_eq, hΓβ_eq, hΓsum_eq, mul_assoc (n.factorial : ℝ) α β, hαβ_mul]
  set G1 : ℝ := Real.Gamma (2 * A - (n : ℝ) + 1)
  set G2 : ℝ := Real.Gamma (A + 1 + B / (A - (n : ℝ)))
  set G3 : ℝ := Real.Gamma (A + 1 - B / (A - (n : ℝ)))
  set D : ℝ := (A - (n : ℝ)) ^ 2 - B ^ 2 / (A - (n : ℝ)) ^ 2
  have hprod :
      ((2 : ℝ) ^ ((n : ℝ) - A)) ^ 2 *
          ((n.factorial : ℝ) * G1 * D / ((A - (n : ℝ)) * G2 * G3)) *
        (2 ^ (α + β - 1) * ((α + β) * G2 * G3) / ((n.factorial : ℝ) * D * G1)) =
      (((2 : ℝ) ^ ((n : ℝ) - A)) ^ 2 * (2 : ℝ) ^ (α + β - 1)) *
        ((α + β) / (A - (n : ℝ))) := by
    field_simp [hnf, hsub.ne', hΓsum_ne, hΓα_ne, hΓβ_ne, hdiff_ne]
  rw [hprod, hpow2, hαβ_sum]
  field_simp [hsub.ne']

/-- At `B = 0` and `(n : ℝ) < A`, `rosenMorseIIWavefunction A 0 n` agrees pointwise with the
repaired Gegenbauer specialization `rosenMorseIIWavefunctionGegenbauer A n`. -/
theorem rosenMorseIIWavefunction_zero_eq_gegenbauer {A : ℝ} {n : ℕ} (hn : (n : ℝ) < A) (u : ℝ) :
    rosenMorseIIWavefunction A 0 n u = rosenMorseIIWavefunctionGegenbauer A n u := by
  have hsub : 0 < A - (n : ℝ) := sub_pos.mpr hn
  have hlam : 0 < A - (n : ℝ) + 1 / 2 := by linarith
  have hbridge := congrArg (eval (Real.tanh u))
    (gegenbauerPoly_eq_jacobiPoly_gamma hlam n)
  simp only [eval_mul, eval_C] at hbridge
  have hlam1 : (n : ℝ) + 2 * (A - (n : ℝ) + 1 / 2) = 2 * A - (n : ℝ) + 1 := by ring
  have hlam2 : A - (n : ℝ) + 1 / 2 + 1 / 2 = A - (n : ℝ) + 1 := by ring
  have hlam3 : 2 * (A - (n : ℝ) + 1 / 2) = 2 * A - 2 * (n : ℝ) + 1 := by ring
  have hlam4 : (n : ℝ) + (A - (n : ℝ) + 1 / 2) + 1 / 2 = A + 1 := by ring
  have hlam5 : A - (n : ℝ) + 1 / 2 - 1 / 2 = A - (n : ℝ) := by ring
  rw [hlam1, hlam2, hlam3, hlam4, hlam5] at hbridge
  have hm_pos : 0 < 1 - Real.tanh u := one_sub_tanh_pos u
  have hp_pos : 0 < 1 + Real.tanh u := one_add_tanh_pos u
  have hcosh_pos : 0 < (Real.cosh u)⁻¹ := inv_pos.mpr (Real.cosh_pos u)
  have hwt : (1 - Real.tanh u) ^ ((A - (n : ℝ)) / 2) *
      (1 + Real.tanh u) ^ ((A - (n : ℝ)) / 2) = (Real.cosh u)⁻¹ ^ (A - (n : ℝ)) := by
    rw [← Real.mul_rpow hm_pos.le hp_pos.le,
      show (1 - Real.tanh u) * (1 + Real.tanh u) = 1 - Real.tanh u ^ 2 by ring,
      one_sub_tanh_sq_eq, ← Real.rpow_natCast ((Real.cosh u)⁻¹) 2,
      ← Real.rpow_mul hcosh_pos.le]
    congr 1
    ring
  have hΓ2An1_pos : 0 < Real.Gamma (2 * A - (n : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hΓAp1_pos : 0 < Real.Gamma (A + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hΓ2A2n1_pos : 0 < Real.Gamma (2 * A - 2 * (n : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hΓAn1_pos : 0 < Real.Gamma (A - (n : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hnorm_lhs : rosenMorseIINorm A 0 n =
      (2 : ℝ) ^ ((n : ℝ) - A) *
        Real.sqrt ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) * (A - (n : ℝ))) /
        Real.Gamma (A + 1) := by
    rw [rosenMorseIINorm_apply, zero_div, add_zero, sub_zero, zero_pow two_ne_zero, zero_div,
      sub_zero]
    have hdiv : (n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) * (A - (n : ℝ)) ^ 2 /
        ((A - (n : ℝ)) * Real.Gamma (A + 1) * Real.Gamma (A + 1)) =
        ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) * (A - (n : ℝ))) /
          (Real.Gamma (A + 1)) ^ 2 := by
      field_simp [hsub.ne', hΓAp1_pos.ne']
    rw [hdiv, Real.sqrt_div (by positivity), Real.sqrt_sq hΓAp1_pos.le]
    ring
  have hsqrt_rhs :
      Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / Real.Gamma (2 * A - (n : ℝ) + 1)) *
          Real.Gamma (2 * A - (n : ℝ) + 1) =
        Real.sqrt ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) * (A - (n : ℝ))) := by
    set G : ℝ := Real.Gamma (2 * A - (n : ℝ) + 1)
    have hsq_pos : 0 < Real.sqrt G := Real.sqrt_pos.mpr hΓ2An1_pos
    calc
      Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / G) * G =
          (Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ)) / Real.sqrt G) *
            (Real.sqrt G * Real.sqrt G) := by
        rw [Real.sqrt_div (by positivity), Real.mul_self_sqrt hΓ2An1_pos.le]
      _ = Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ)) * Real.sqrt G := by
        field_simp [hsq_pos.ne']
      _ = Real.sqrt ((n.factorial : ℝ) * G * (A - (n : ℝ))) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        ring
  have hpow2 : (2 : ℝ) ^ ((n : ℝ) - A) = ((2 : ℝ) ^ (A - (n : ℝ)))⁻¹ := by
    rw [show (n : ℝ) - A = -(A - (n : ℝ)) by ring, Real.rpow_neg (by norm_num)]
  rw [rosenMorseIIWavefunction_apply, rosenMorseIIWavefunctionGegenbauer_apply, hbridge, zero_div,
    add_zero, sub_zero, hnorm_lhs, hpow2]
  calc
    ((2 : ℝ) ^ (A - (n : ℝ)))⁻¹ *
          Real.sqrt ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) * (A - (n : ℝ))) /
          Real.Gamma (A + 1) *
        (1 - Real.tanh u) ^ ((A - (n : ℝ)) / 2) *
        (1 + Real.tanh u) ^ ((A - (n : ℝ)) / 2) *
        (jacobiPoly ℝ (A - (n : ℝ)) (A - (n : ℝ)) n).eval (Real.tanh u) =
        ((2 : ℝ) ^ (A - (n : ℝ)))⁻¹ *
          Real.sqrt ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) * (A - (n : ℝ))) /
          Real.Gamma (A + 1) *
          ((1 - Real.tanh u) ^ ((A - (n : ℝ)) / 2) * (1 + Real.tanh u) ^ ((A - (n : ℝ)) / 2)) *
          (jacobiPoly ℝ (A - (n : ℝ)) (A - (n : ℝ)) n).eval (Real.tanh u) := by ring
    _ = ((2 : ℝ) ^ (A - (n : ℝ)))⁻¹ *
          Real.sqrt ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) * (A - (n : ℝ))) /
          Real.Gamma (A + 1) *
          (Real.cosh u)⁻¹ ^ (A - (n : ℝ)) *
          (jacobiPoly ℝ (A - (n : ℝ)) (A - (n : ℝ)) n).eval (Real.tanh u) := by rw [hwt]
    _ = Real.Gamma (2 * A - 2 * (n : ℝ) + 1) /
          ((2 : ℝ) ^ (A - (n : ℝ)) * Real.Gamma (A - (n : ℝ) + 1)) *
          (Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / Real.Gamma (2 * A - (n : ℝ) + 1)) *
            Real.Gamma (2 * A - (n : ℝ) + 1)) *
          (Real.cosh u)⁻¹ ^ (A - (n : ℝ)) *
          (Real.Gamma (A - (n : ℝ) + 1) /
            (Real.Gamma (2 * A - 2 * (n : ℝ) + 1) * Real.Gamma (A + 1)) *
            (jacobiPoly ℝ (A - (n : ℝ)) (A - (n : ℝ)) n).eval (Real.tanh u)) := by
        rw [hsqrt_rhs]
        field_simp [hΓAp1_pos.ne', hΓ2A2n1_pos.ne', hΓAn1_pos.ne',
          (Real.rpow_pos_of_pos two_pos (A - (n : ℝ))).ne']
    _ = Real.Gamma (2 * A - 2 * (n : ℝ) + 1) /
          ((2 : ℝ) ^ (A - (n : ℝ)) * Real.Gamma (A - (n : ℝ) + 1)) *
          Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / Real.Gamma (2 * A - (n : ℝ) + 1)) *
          (Real.cosh u)⁻¹ ^ (A - (n : ℝ)) *
          (Real.Gamma (2 * A - (n : ℝ) + 1) * Real.Gamma (A - (n : ℝ) + 1) /
            (Real.Gamma (2 * A - 2 * (n : ℝ) + 1) * Real.Gamma (A + 1)) *
            (jacobiPoly ℝ (A - (n : ℝ)) (A - (n : ℝ)) n).eval (Real.tanh u)) := by ring

/-- `C²` regularity of `rosenMorseIIWavefunctionGegenbauer` for `(n : ℝ) < A`. -/
theorem rosenMorseIIWavefunctionGegenbauer_contDiff {A : ℝ} {n : ℕ} (hn : (n : ℝ) < A) :
    ContDiff ℝ 2 (rosenMorseIIWavefunctionGegenbauer A n) := by
  have heq : rosenMorseIIWavefunctionGegenbauer A n = rosenMorseIIWavefunction A 0 n :=
    funext fun u ↦ (rosenMorseIIWavefunction_zero_eq_gegenbauer hn u).symm
  rw [heq]
  exact rosenMorseIIWavefunction_contDiff A 0 n

/-- Constant-mass Schrödinger equation for the `B = 0` Gegenbauer specialization
`rosenMorseIIWavefunctionGegenbauer A n` when `(n : ℝ) < A`. -/
theorem rosenMorseIIWavefunctionGegenbauer_schrodinger {A : ℝ} {n : ℕ}
    (hn : (n : ℝ) < A) (u : ℝ) :
    ODE.schrodingerOp (rosenMorseIIPotential A 0)
        (rosenMorseIIWavefunctionGegenbauer A n) u =
      -(A - (n : ℝ)) ^ 2 * rosenMorseIIWavefunctionGegenbauer A n u := by
  have heq : rosenMorseIIWavefunctionGegenbauer A n = rosenMorseIIWavefunction A 0 n :=
    funext fun x ↦ (rosenMorseIIWavefunction_zero_eq_gegenbauer hn x).symm
  rw [heq, ← rosenMorseIIEnergy_zero A n]
  exact rosenMorseIIWavefunction_schrodinger (ne_of_lt hn) u

/-- Exact `L²(ℝ)` integrability and unit normalization for `rosenMorseIIWavefunctionGegenbauer`
when `(n : ℝ) < A`. -/
theorem rosenMorseIIWavefunctionGegenbauer_norm_sq {A : ℝ} {n : ℕ} (hn : (n : ℝ) < A) :
    Integrable (fun u : ℝ ↦ (rosenMorseIIWavefunctionGegenbauer A n u) ^ 2) ∧
      ∫ u : ℝ, (rosenMorseIIWavefunctionGegenbauer A n u) ^ 2 = 1 := by
  have heq : rosenMorseIIWavefunctionGegenbauer A n = rosenMorseIIWavefunction A 0 n :=
    funext fun x ↦ (rosenMorseIIWavefunction_zero_eq_gegenbauer hn x).symm
  rw [heq]
  have hbd : (n : ℝ) < A - Real.sqrt |(0 : ℝ)| := by simpa using hn
  exact rosenMorseIIWavefunction_norm_sq hbd

/-! ### 4. Source Discrepancies Analysis and Non-Vacuity Witnesses -/

/-- Exactness of the repaired bound-state parameter condition: there exists at least one bound
state `n : ℕ` with `(n : ℝ) < A - Real.sqrt |B|` if and only if `0 < A` and `|B| < A ^ 2`. -/
theorem rosenMorseII_bound_nonempty_iff (A B : ℝ) :
    (∃ n : ℕ, (n : ℝ) < A - Real.sqrt |B|) ↔ 0 < A ∧ |B| < A ^ 2 := by
  constructor
  · rintro ⟨n, hn⟩
    have hlt : Real.sqrt |B| < A := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hA : 0 < A := lt_of_le_of_lt (Real.sqrt_nonneg |B|) hlt
    have hsq : |B| < A ^ 2 := by
      have hs := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg |B|) two_ne_zero
      rwa [Real.sq_sqrt (abs_nonneg B)] at hs
    exact ⟨hA, hsq⟩
  · rintro ⟨hA, hB⟩
    refine ⟨0, ?_⟩
    have hlt : Real.sqrt |B| < A := (Real.sqrt_lt' hA).mpr hB
    simpa using hlt

/-- **Erratum 1 counterexample**: at `A = 2, B = -5`, the literal inequality `B < A ^ 2` printed
in `` holds (`-5 < 4` with `0 < 2`), yet `A - √|B| < 0` leaves no bound-state
indices `n : ℕ` and makes the `n = 0` normalization radicand factor `(A - n)^2 - B^2 / (A - n)^2`
negative (`4 - 25 / 4 < 0`), confirming the necessity of the repaired condition `|B| < A ^ 2`. -/
theorem rosenMorseII_bound_condition_counterexample :
    (0 : ℝ) < 2 ∧ (-5 : ℝ) < (2 : ℝ) ^ 2 ∧
      (¬ ∃ n : ℕ, (n : ℝ) < 2 - Real.sqrt |(-5 : ℝ)|) ∧
      (2 - (0 : ℝ)) ^ 2 - (-5 : ℝ) ^ 2 / (2 - (0 : ℝ)) ^ 2 < 0 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  rintro ⟨n, hn⟩
  have h5 : |(-5 : ℝ)| = 5 := by norm_num
  have hsq : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [h5] at hn
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Erratum 2 counterexample**: at `A = 2, B = 0, n = 1, u = 1`, the literal ``
(Eq. (17)) formula evaluating `gegenbauerPoly ℝ (3 / 2) 1` at `u` instead of `Real.tanh u` fails to
satisfy the constant-mass Rosen–Morse II Schrödinger equation. -/
theorem rosenMorseII_literal_eq17_counterexample :
    ODE.schrodingerOp (rosenMorseIIPotential 2 0)
        (rosenMorseIIWavefunctionGegenbauerLiteral 2 1) 1 ≠
      rosenMorseIIEnergy 2 0 1 *
        rosenMorseIIWavefunctionGegenbauerLiteral 2 1 1 := by
  set c : ℝ :=
    Real.Gamma (2 * (2 : ℝ) - 2 * (1 : ℝ) + 1) /
        ((2 : ℝ) ^ ((2 : ℝ) - 1) * Real.Gamma ((2 : ℝ) - 1 + 1)) *
      Real.sqrt (((2 : ℝ) - 1) * ((1 : ℕ).factorial : ℝ) / Real.Gamma (2 * (2 : ℝ) - 1 + 1))
  have hc_val : c = 1 / Real.sqrt 6 := by
    dsimp [c]
    have h3 : 2 * (2 : ℝ) - 2 * (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    have h2 : (2 : ℝ) - 1 + 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
    have h4 : 2 * (2 : ℝ) - 1 + 1 = ((3 : ℕ) : ℝ) + 1 := by norm_num
    rw [h3, h2, h4, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
      Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hc_pos : 0 < c := by
    rw [hc_val]
    positivity
  let f : ℝ → ℝ := fun x ↦ x * (Real.cosh x)⁻¹
  have hlit : rosenMorseIIWavefunctionGegenbauerLiteral 2 1 = fun x ↦ (3 * c) * f x := by
    ext x
    rw [rosenMorseIIWavefunctionGegenbauerLiteral_apply]
    have hlam : (2 : ℝ) - ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    have hexp : (2 : ℝ) - ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [hlam, hexp, gegenbauerPoly_one]
    simp only [eval_mul, eval_C, eval_X, Real.rpow_one]
    dsimp only [f, c]
    norm_num
    ring
  have hf1 : deriv f = fun x ↦ (1 - x * Real.tanh x) * (Real.cosh x)⁻¹ := by
    ext x
    have h : HasDerivAt f
        (1 * (Real.cosh x)⁻¹ + x * (-Real.tanh x * (Real.cosh x)⁻¹)) x :=
      (hasDerivAt_id x).fun_mul (Real.hasDerivAt_inv_cosh x)
    rw [h.deriv]
    ring
  have hf2 : deriv (deriv f) 1 =
      (-2 * Real.tanh 1 + (1 - 2 * (Real.cosh 1)⁻¹ ^ 2)) * (Real.cosh 1)⁻¹ := by
    rw [hf1]
    have htanh : HasDerivAt (fun x : ℝ ↦ 1 - x * Real.tanh x)
        (-(Real.tanh 1 + 1 * (1 / Real.cosh 1 ^ 2))) 1 := by
      have hmul := (hasDerivAt_id (1 : ℝ)).fun_mul (Real.hasDerivAt_tanh 1)
      have hsub := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub hmul
      refine hsub.congr_deriv ?_
      simp
    have htot := htanh.fun_mul (Real.hasDerivAt_inv_cosh 1)
    rw [htot.deriv]
    have hsq : Real.tanh 1 ^ 2 = 1 - (Real.cosh 1)⁻¹ ^ 2 := by
      linarith [one_sub_tanh_sq_eq 1]
    rw [one_div, ← inv_pow]
    linear_combination (Real.cosh 1)⁻¹ * hsq
  have hgap : Real.tanh 1 - 2 * (Real.cosh 1)⁻¹ ^ 2 ≠ 0 := by
    have hcosh_pos : 0 < Real.cosh 1 := Real.cosh_pos 1
    have hsinh2_lt : Real.sinh 2 < 4 := by
      rw [Real.sinh_eq]
      have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp2 : Real.exp 2 < 7.4 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      have hexp_neg2 : 0 < Real.exp (-2) := Real.exp_pos (-2)
      linarith
    have hmul_lt : Real.sinh 1 * Real.cosh 1 < 2 := by
      have h2 : Real.sinh 2 = 2 * Real.sinh 1 * Real.cosh 1 := by
        rw [show (2 : ℝ) = 2 * 1 by norm_num, Real.sinh_two_mul]
        ring
      linarith
    intro heq
    have hzero : Real.tanh 1 * Real.cosh 1 ^ 2 - 2 = 0 := by
      calc
        Real.tanh 1 * Real.cosh 1 ^ 2 - 2 =
            (Real.tanh 1 - 2 * (Real.cosh 1)⁻¹ ^ 2) * Real.cosh 1 ^ 2 := by
          field_simp [hcosh_pos.ne']
        _ = 0 := by rw [heq, zero_mul]
    rw [Real.tanh_eq_sinh_div_cosh] at hzero
    have heq2 : Real.sinh 1 * Real.cosh 1 = 2 := by
      field_simp [hcosh_pos.ne'] at hzero
      linarith
    linarith
  rw [hlit, ODE.schrodingerOp_smul, rosenMorseIIEnergy_zero, ODE.schrodingerOp_apply,
    hf2, rosenMorseIIPotential_apply]
  intro heq
  have hrem : 2 * (3 * c) * (Real.cosh 1)⁻¹ * (Real.tanh 1 - 2 * (Real.cosh 1)⁻¹ ^ 2) = 0 := by
    have h1 : (3 * c) * (-((-2 * Real.tanh 1 + (1 - 2 * (Real.cosh 1)⁻¹ ^ 2)) * (Real.cosh 1)⁻¹) +
        (-2 * (2 + 1) * (Real.cosh 1)⁻¹ ^ 2 + 2 * 0 * Real.tanh 1) * f 1) =
        -((2 : ℝ) - ((1 : ℕ) : ℝ)) ^ 2 * ((3 * c) * f 1) := heq
    dsimp only [f] at h1
    linear_combination h1
  have hcosh_ne : (Real.cosh 1)⁻¹ ≠ 0 := (inv_pos.mpr (Real.cosh_pos 1)).ne'
  have hc3_ne : 3 * c ≠ 0 := by positivity
  rcases mul_eq_zero.mp hrem with h0 | hgap'
  · rcases mul_eq_zero.mp h0 with h1 | hcosh0
    · exact hc3_ne (by linarith)
    · exact hcosh_ne hcosh0
  · exact hgap hgap'

/-- Non-vacuity witness for the bound-state regime (`A = 3`, `B = 1`, `n = 1`): confirms the
parameter inequalities `0 < A`, `|B| < A ^ 2`, `(n : ℝ) < A - Real.sqrt |B|`, the Schrödinger
eigenvalue equation at `u = 1`, and unit `L²(ℝ)` normalization. -/
theorem rosenMorseII_nonvacuity_witness :
    (0 : ℝ) < 3 ∧ |(1 : ℝ)| < (3 : ℝ) ^ 2 ∧ ((1 : ℕ) : ℝ) < 3 - Real.sqrt |(1 : ℝ)| ∧
      ODE.schrodingerOp (rosenMorseIIPotential 3 1) (rosenMorseIIWavefunction 3 1 1) 1 =
        rosenMorseIIEnergy 3 1 1 * rosenMorseIIWavefunction 3 1 1 1 ∧
      Integrable (fun u : ℝ ↦ (rosenMorseIIWavefunction 3 1 1 u) ^ 2) ∧
      ∫ u : ℝ, (rosenMorseIIWavefunction 3 1 1 u) ^ 2 = 1 := by
  have hbd : ((1 : ℕ) : ℝ) < 3 - Real.sqrt |(1 : ℝ)| := by norm_num
  have hnorm := rosenMorseIIWavefunction_norm_sq hbd
  refine ⟨by norm_num, by norm_num, hbd,
    rosenMorseIIWavefunction_schrodinger (by norm_num) 1, hnorm.1, hnorm.2⟩

end Papers.arxiv_2105_02707
