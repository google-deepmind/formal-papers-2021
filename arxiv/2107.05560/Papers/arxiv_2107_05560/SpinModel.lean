module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Q. Song, J. D. H. Smith, L. Luo, J.
   Wang, "Geometric pumping and dephasing at topological phase transition", arXiv:2107.05560,
   https://arxiv.org/abs/2107.05560, DOI: https://doi.org/10.1103/PhysRevB.105.035101. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo

/-!
# Spin-1/2 Model, Time-Reversal Symmetry, and Fibonacci Polynomial Powers

This module formalizes the spin-1/2 models and exact algebraic decompositions for geometric
pumping and dephasing at a topological phase transition under standard Lean axioms, following
Song, Smith, Luo, and Wang (`arXiv:2107.05560v3`).

## Main declarations

* **1D spin-1/2 model and `Z₂` index**: `magneticField1D`, `spin1DHamiltonian`,
  `isHermitian_spin1DHamiltonian`, `energyUp1D`, `exists_gap1D_eq_zero`, `z2Index1D`,
  `z2Index1D_pos`, `z2Index1D_neg`, `z2Index1D_mem`, `state1D`, `normSq_state1D`,
  `hasDerivAt_state1D`, and `schrodinger_state1D`.
* **Axis-angle `SU(2)` rotations and time reversal**: `rotMat`, `rotMat_mem_SU2`, `rotSU2`,
  `rotMat_mul`, `rotSU2_pow`, `rotSU2_zpow`, `rotSU2_comm`, `continuous_rotSU2`,
  `rotMat_add_four_pi`, `diagPhaseMat`, `timeReversalConj`, `timeReversalConj_pauli`,
  `timeReversalConj_rotMat`, `timeReversalConj_rotMat_mul_diagPhase_iff`, `evolOpMat`,
  `evolOpMat_mem_SU2`, `evolOp`, `evolOpMat_eq_rotMat_mul_diagPhaseMat`, and
  `evolOpMat_factorization`.
* **Cayley-Hamilton and Fibonacci polynomial powers**: `trace_evolOpMat`, `det_evolOpMat`,
  `evolOpMat_sq`, `tildeEvolOpMat`, `tildeEvolOpMat_apply`, `tildeLambda`, `tildeLambda_def`,
  `tildeEvolOpMat_sq`, `tildeEvolOpMat_pow_add_two`, `tildeEvolOpMat_pow_eq`,
  `evolOpMat_pow_zero_one`, `evolOpMat_pow_one_zero`, and `normSq_evolOpMat_pow_one_zero`.

## Source correspondence

* Main text (1D spin-1/2 model, Eq. (1)): `magneticField1D`, `spin1DHamiltonian`, `energyUp1D`,
  `z2Index1D`, `state1D`, and `schrodinger_state1D`.
* Main text & Appendix A (Eq. (3), Eqs. (8)-(14)): `rotMat`, `rotSU2`, `diagPhaseMat`,
  `timeReversalConj`, `evolOpMat`, `evolOp`, and `evolOpMat_factorization`.
* Appendix D (Eqs. (21)-(26)): `evolOpMat_sq`, `tildeEvolOpMat`, `tildeLambda`,
  `tildeEvolOpMat_sq`, `tildeEvolOpMat_pow_eq`, `evolOpMat_pow_zero_one`,
  `evolOpMat_pow_one_zero`, and `normSq_evolOpMat_pow_one_zero`.

## Formalization Notes

* In Eq. (26) of `Ad_Pump_8.tex` (Appendix D), the off-diagonal entry `(U^n)_{1,2}` is written as
  `i^{n+1} F_n(tildeLambda) e^{i Phi} sin(Theta / 2)`, omitting the azimuthal phase factor
  `e^{-i Omega}`. Checking `n = 1` against Eq. (3) gives `U_{1,2} = -sin(Theta / 2) e^{-i(Omega -
  Phi)}`. Both `evolOpMat_pow_zero_one` and `evolOpMat_pow_one_zero` state and prove the exact
  formulas including `e^{∓ i Omega}`; the squared modulus `normSq_evolOpMat_pow_one_zero` is
  independent of `Omega`.
-/

@[expose] public section

namespace Papers.arxiv_2107_05560

open Complex Matrix
open scoped ComplexConjugate

/-! ### 1D spin-1/2 model and `Z₂` index -/

/-- The 1D cyclic magnetic field amplitude `B_z(t) = B₀ (a + cos (ω t))`. -/
noncomputable def magneticField1D (B0 a ω t : ℝ) : ℝ :=
  B0 * (a + Real.cos (ω * t))

/-- Unfolding lemma for `magneticField1D`. -/
theorem magneticField1D_def (B0 a ω t : ℝ) :
    magneticField1D B0 a ω t = B0 * (a + Real.cos (ω * t)) := rfl

@[continuity, fun_prop]
theorem continuous_magneticField1D (B0 a ω : ℝ) : Continuous (magneticField1D B0 a ω) := by
  unfold magneticField1D
  fun_prop

/-- The 1D spin-1/2 Hamiltonian `H(t) = -μ_B B_z(t) σ_z`. -/
noncomputable def spin1DHamiltonian (μB B0 a ω t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(((μB * magneticField1D B0 a ω t : ℝ) : ℂ) • TauCeti.pauli ![0, 0, 1])

/-- Explicit matrix entries of `spin1DHamiltonian`. -/
theorem spin1DHamiltonian_apply (μB B0 a ω t : ℝ) :
    spin1DHamiltonian μB B0 a ω t =
      !![-((μB * magneticField1D B0 a ω t : ℝ) : ℂ), 0;
         0, ((μB * magneticField1D B0 a ω t : ℝ) : ℂ)] := by
  rw [spin1DHamiltonian, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The 1D spin-1/2 Hamiltonian is Hermitian. -/
theorem isHermitian_spin1DHamiltonian (μB B0 a ω t : ℝ) :
    (spin1DHamiltonian μB B0 a ω t).IsHermitian := by
  rw [spin1DHamiltonian_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Expectation energy `E_↑(t) = ⟨↑ | H(t) | ↑⟩ = -μ_B B_z(t)` of the spin-up state. -/
noncomputable def energyUp1D (μB B0 a ω t : ℝ) : ℝ :=
  -(μB * magneticField1D B0 a ω t)

/-- Unfolding lemma for `energyUp1D`. -/
theorem energyUp1D_def (μB B0 a ω t : ℝ) :
    energyUp1D μB B0 a ω t = -(μB * magneticField1D B0 a ω t) := rfl

@[continuity, fun_prop]
theorem continuous_energyUp1D (μB B0 a ω : ℝ) : Continuous (energyUp1D μB B0 a ω) := by
  unfold energyUp1D
  fun_prop

/-- The spin-up energy `energyUp1D` equals the real part of the `(0, 0)` matrix entry of
`spin1DHamiltonian`. -/
theorem energyUp1D_eq_re_spin1DHamiltonian (μB B0 a ω t : ℝ) :
    energyUp1D μB B0 a ω t = (spin1DHamiltonian μB B0 a ω t 0 0).re := by
  rw [spin1DHamiltonian_apply, energyUp1D]
  simp

/-- The `(0, 0)` entry of `spin1DHamiltonian` equals `(energyUp1D μB B0 a ω t : ℂ)`. -/
@[simp]
theorem spin1DHamiltonian_zero_zero (μB B0 a ω t : ℝ) :
    spin1DHamiltonian μB B0 a ω t 0 0 = (energyUp1D μB B0 a ω t : ℂ) := by
  rw [spin1DHamiltonian_apply, energyUp1D]
  simp

/-- When `|a| ≤ 1` and `ω ≠ 0`, `Real.cos (ω * t) = -a` admits a real solution `t`. -/
private theorem exists_cos_mul_eq_neg {a ω : ℝ} (ha : |a| ≤ 1) (hω : ω ≠ 0) :
    ∃ t : ℝ, Real.cos (ω * t) = -a := by
  refine ⟨Real.arccos (-a) / ω, ?_⟩
  rw [mul_div_cancel₀ _ hω]
  have hle := abs_le.mp ha
  exact Real.cos_arccos (by linarith) (by linarith)

/-- When `|a| ≤ 1` and `ω ≠ 0`, the 1D energy gap `2 μ_B B_z(t)` closes at some time `t`. -/
theorem exists_gap1D_eq_zero (μB B0 : ℝ) {a ω : ℝ} (ha : |a| ≤ 1) (hω : ω ≠ 0) :
    ∃ t : ℝ, 2 * μB * magneticField1D B0 a ω t = 0 := by
  obtain ⟨t, ht⟩ := exists_cos_mul_eq_neg ha hω
  refine ⟨t, ?_⟩
  simp [magneticField1D, ht]

/-- At zero frequency `ω = 0`, the gap vanishes identically when `a = -1`. -/
theorem gap1D_eq_zero_of_omega_zero (μB B0 t : ℝ) :
    2 * μB * magneticField1D B0 (-1) 0 t = 0 := by
  simp [magneticField1D]

/-- For nonzero `μ_B` and `B₀`, the 1D energy gap closes for some `t` if and only if either
`ω ≠ 0` with `|a| ≤ 1`, or `ω = 0` with `a = -1`. -/
theorem exists_gap1D_eq_zero_iff {μB B0 a ω : ℝ} (hμ : μB ≠ 0) (hB : B0 ≠ 0) :
    (∃ t : ℝ, 2 * μB * magneticField1D B0 a ω t = 0) ↔
      (ω ≠ 0 ∧ |a| ≤ 1) ∨ (ω = 0 ∧ a = -1) := by
  constructor
  · rintro ⟨t, ht⟩
    have hsum : a + Real.cos (ω * t) = 0 := by
      have hmul : (2 * μB * B0) * (a + Real.cos (ω * t)) = 0 := by
        simpa [magneticField1D, mul_assoc] using ht
      have hpre : 2 * μB * B0 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hμ) hB
      exact (mul_eq_zero.mp hmul).resolve_left hpre
    have hcos : Real.cos (ω * t) = -a := eq_neg_of_add_eq_zero_right hsum
    by_cases hω : ω = 0
    · right
      refine ⟨hω, ?_⟩
      simp [hω] at hcos
      linarith
    · left
      refine ⟨hω, ?_⟩
      rw [← abs_neg, ← hcos]
      exact Real.abs_cos_le_one (ω * t)
  · rintro (⟨hω, ha⟩ | ⟨rfl, rfl⟩)
    · exact exists_gap1D_eq_zero μB B0 ha hω
    · exact ⟨0, gap1D_eq_zero_of_omega_zero μB B0 0⟩

/-- The `Z₂` topological index `(1 / π) arccos (sign s)` associated with `s = B_z σ_z`. -/
noncomputable def z2Index1D (s : ℝ) : ℝ :=
  (1 / Real.pi) * Real.arccos (Real.sign s)

/-- Unfolding lemma for `z2Index1D`. -/
theorem z2Index1D_def (s : ℝ) :
    z2Index1D s = (1 / Real.pi) * Real.arccos (Real.sign s) := rfl

/-- For `s > 0`, the 1D `Z₂` index equals `0`. -/
theorem z2Index1D_pos {s : ℝ} (hs : 0 < s) : z2Index1D s = 0 := by
  simp [z2Index1D, Real.sign_of_pos hs]

/-- For `s < 0`, the 1D `Z₂` index equals `1`. -/
theorem z2Index1D_neg {s : ℝ} (hs : s < 0) : z2Index1D s = 1 := by
  simp [z2Index1D, Real.sign_of_neg hs]

/-- For any nonzero `s`, the 1D `Z₂` index takes values in `{0, 1}`. -/
theorem z2Index1D_mem {s : ℝ} (hs : s ≠ 0) : z2Index1D s ∈ ({0, 1} : Set ℝ) := by
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · simp [z2Index1D_neg hlt]
  · simp [z2Index1D_pos hgt]

/-- Exact time-evolved 1D spinor state starting in `|↑⟩ = (1, 0)ᵀ`. -/
noncomputable def state1D (μB B0 a ω t : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..t, energyUp1D μB B0 a ω τ : ℝ) : ℂ)), 0]

/-- The 1D spinor state `state1D` has unit norm squared at every time `t`. -/
theorem normSq_state1D (μB B0 a ω t : ℝ) :
    ‖state1D μB B0 a ω t 0‖ ^ 2 + ‖state1D μB B0 a ω t 1‖ ^ 2 = 1 := by
  simp only [state1D, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have hnorm :
      ‖Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..t, energyUp1D μB B0 a ω τ : ℝ) : ℂ))‖ =
        1 := by
    rw [show -Complex.I * ((∫ τ in (0 : ℝ)..t, energyUp1D μB B0 a ω τ : ℝ) : ℂ) =
      ((-(∫ τ in (0 : ℝ)..t, energyUp1D μB B0 a ω τ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hnorm, one_pow]

/-- Componentwise derivative of the spin-up component of `state1D`. -/
theorem hasDerivAt_state1D_zero (μB B0 a ω t : ℝ) :
    HasDerivAt (fun τ => state1D μB B0 a ω τ 0)
      (-Complex.I * (energyUp1D μB B0 a ω t : ℂ) * state1D μB B0 a ω t 0) t := by
  have hc : Continuous (energyUp1D μB B0 a ω) := continuous_energyUp1D μB B0 a ω
  have hint : HasDerivAt (fun u : ℝ => ∫ τ in (0 : ℝ)..u, energyUp1D μB B0 a ω τ)
      (energyUp1D μB B0 a ω t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hintC :
      HasDerivAt (fun u : ℝ => ((∫ τ in (0 : ℝ)..u, energyUp1D μB B0 a ω τ : ℝ) : ℂ))
        ((energyUp1D μB B0 a ω t : ℝ) : ℂ) t :=
    hint.ofReal_comp
  have hexp :
      HasDerivAt
        (fun u : ℝ =>
          Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..u, energyUp1D μB B0 a ω τ : ℝ) : ℂ)))
        (Complex.exp (-Complex.I * ((∫ τ in (0 : ℝ)..t, energyUp1D μB B0 a ω τ : ℝ) : ℂ)) *
          (-Complex.I * (energyUp1D μB B0 a ω t : ℂ))) t :=
    (hintC.const_mul (-Complex.I)).cexp
  simpa [state1D, mul_comm, mul_assoc, mul_left_comm] using hexp

/-- Componentwise derivative of the spin-down component of `state1D`. -/
theorem hasDerivAt_state1D_one (μB B0 a ω t : ℝ) :
    HasDerivAt (fun τ => state1D μB B0 a ω τ 1) 0 t := by
  simpa [state1D] using hasDerivAt_const t (0 : ℂ)

/-- Vector-valued derivative of `state1D`: `∂_t |φ(t)⟩ = -i H(t) |φ(t)⟩`. -/
theorem hasDerivAt_state1D (μB B0 a ω t : ℝ) :
    HasDerivAt (state1D μB B0 a ω)
      (-Complex.I • (spin1DHamiltonian μB B0 a ω t).mulVec (state1D μB B0 a ω t)) t := by
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  constructor
  · have h0 :
        (-Complex.I • (spin1DHamiltonian μB B0 a ω t).mulVec (state1D μB B0 a ω t)) 0 =
          -Complex.I * (energyUp1D μB B0 a ω t : ℂ) * state1D μB B0 a ω t 0 := by
      rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        spin1DHamiltonian_apply]
      simp [energyUp1D, state1D]
      ring
    rw [h0]
    exact hasDerivAt_state1D_zero μB B0 a ω t
  · have h1 :
        (-Complex.I • (spin1DHamiltonian μB B0 a ω t).mulVec (state1D μB B0 a ω t)) 1 = 0 := by
      rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        spin1DHamiltonian_apply]
      simp [state1D]
    rw [h1]
    exact hasDerivAt_state1D_one μB B0 a ω t

/-- `state1D` satisfies the time-dependent Schrödinger equation `i ∂_t |φ(t)⟩ = H(t) |φ(t)⟩`. -/
theorem schrodinger_state1D (μB B0 a ω t : ℝ) :
    Complex.I • deriv (state1D μB B0 a ω) t =
      (spin1DHamiltonian μB B0 a ω t).mulVec (state1D μB B0 a ω t) := by
  rw [(hasDerivAt_state1D μB B0 a ω t).deriv, smul_smul, mul_neg, Complex.I_mul_I,
    neg_neg, one_smul]

/-! ### Axis-angle rotations, time-reversal symmetry, and evolution operator -/

/-- Spin-1/2 `SU(2)` rotation matrix of angle `δ` about the unit axis with polar angle `α` and
azimuthal angle `β`. -/
noncomputable def rotMat (α β δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.cos (δ / 2) - Complex.I * Complex.sin (δ / 2) * Complex.cos α,
     -Complex.I * Complex.sin (δ / 2) * Complex.sin α * Complex.exp (-Complex.I * β);
     -Complex.I * Complex.sin (δ / 2) * Complex.sin α * Complex.exp (Complex.I * β),
     Complex.cos (δ / 2) + Complex.I * Complex.sin (δ / 2) * Complex.cos α]

/-- Unfolding lemma for `rotMat`. -/
theorem rotMat_apply (α β δ : ℝ) :
    rotMat α β δ =
      !![Complex.cos (δ / 2) - Complex.I * Complex.sin (δ / 2) * Complex.cos α,
         -Complex.I * Complex.sin (δ / 2) * Complex.sin α * Complex.exp (-Complex.I * β);
         -Complex.I * Complex.sin (δ / 2) * Complex.sin α * Complex.exp (Complex.I * β),
         Complex.cos (δ / 2) + Complex.I * Complex.sin (δ / 2) * Complex.cos α] := rfl

private noncomputable def unitAxis (α β : ℝ) : Fin 3 → ℝ :=
  ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α]

private theorem unitAxis_dot_self (α β : ℝ) :
    unitAxis α β ⬝ᵥ unitAxis α β = 1 := by
  calc
    unitAxis α β ⬝ᵥ unitAxis α β
      = Real.sin α ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) + Real.cos α ^ 2 := by
        simp only [unitAxis, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
    _ = Real.sin α ^ 2 * 1 + Real.cos α ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = 1 := by rw [mul_one, Real.sin_sq_add_cos_sq]

/-- Axis-angle expansion `rotMat α β δ = cos (δ / 2) • 1 - i sin (δ / 2) • pauli (n(α, β))`. -/
theorem rotMat_eq_pauli (α β δ : ℝ) :
    rotMat α β δ =
      (Real.cos (δ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (δ / 2) : ℂ)) •
          TauCeti.pauli ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α] := by
  have hcosδ : Complex.cos ((δ : ℂ) / 2) = (Real.cos (δ / 2) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos]
  have hsinδ : Complex.sin ((δ : ℂ) / 2) = (Real.sin (δ / 2) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sin]
  have hexp_pos :
      Complex.exp (Complex.I * (β : ℂ)) = (Real.cos β : ℂ) + Complex.I * (Real.sin β : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm]
  have hexp_neg :
      Complex.exp (-Complex.I * (β : ℂ)) = (Real.cos β : ℂ) - Complex.I * (Real.sin β : ℂ) := by
    rw [show -Complex.I * (β : ℂ) = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm]
    ring
  have h0 : (![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α] : Fin 3 → ℝ) 0 =
      Real.sin α * Real.cos β := rfl
  have h1 : (![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α] : Fin 3 → ℝ) 1 =
      Real.sin α * Real.sin β := rfl
  have h2 : (![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α] : Fin 3 → ℝ) 2 =
      Real.cos α := rfl
  rw [rotMat_apply, TauCeti.pauli_apply, h0, h1, h2, hexp_pos, hexp_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hcosδ, hsinδ, ← Complex.ofReal_cos, ← Complex.ofReal_sin] <;>
    ring

/-- Rotation by angle `0` is the identity matrix. -/
@[simp]
theorem rotMat_zero (α β : ℝ) : rotMat α β 0 = 1 := by
  rw [rotMat_eq_pauli]
  simp

/-- Multiplication of rotations sharing the same axis adds their rotation angles. -/
theorem rotMat_mul (α β δ δ' : ℝ) :
    rotMat α β δ * rotMat α β δ' = rotMat α β (δ + δ') := by
  rw [rotMat_eq_pauli, rotMat_eq_pauli, rotMat_eq_pauli]
  have hp :
      TauCeti.pauli (unitAxis α β) * TauCeti.pauli (unitAxis α β) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [TauCeti.pauli_mul_self, unitAxis_dot_self, Complex.ofReal_one, one_smul]
  have hcos :
      Real.cos ((δ + δ') / 2) =
        Real.cos (δ / 2) * Real.cos (δ' / 2) - Real.sin (δ / 2) * Real.sin (δ' / 2) := by
    rw [add_div, Real.cos_add]
  have hsin :
      Real.sin ((δ + δ') / 2) =
        Real.sin (δ / 2) * Real.cos (δ' / 2) + Real.cos (δ / 2) * Real.sin (δ' / 2) := by
    rw [add_div, Real.sin_add]
  simp only [unitAxis] at hp
  calc
    ((Real.cos (δ / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (δ / 2) : ℂ)) •
          TauCeti.pauli ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α]) *
      ((Real.cos (δ' / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (δ' / 2) : ℂ)) •
          TauCeti.pauli ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α])
      = ((Real.cos (δ / 2) : ℂ) * (Real.cos (δ' / 2) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          (Complex.I * ((Real.sin (δ / 2) : ℂ) * (Real.cos (δ' / 2) : ℂ) +
            (Real.cos (δ / 2) : ℂ) * (Real.sin (δ' / 2) : ℂ))) •
            TauCeti.pauli ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α] +
          ((Complex.I * (Real.sin (δ / 2) : ℂ)) * (Complex.I * (Real.sin (δ' / 2) : ℂ))) •
            (TauCeti.pauli ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α] *
             TauCeti.pauli ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α]) := by
        simp only [sub_mul, mul_sub, smul_mul_smul_comm, mul_one, one_mul]
        module
    _ = ((Real.cos (δ / 2) * Real.cos (δ' / 2) - Real.sin (δ / 2) * Real.sin (δ' / 2) : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * ((Real.sin (δ / 2) * Real.cos (δ' / 2) +
          Real.cos (δ / 2) * Real.sin (δ' / 2) : ℝ) : ℂ)) •
            TauCeti.pauli ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α] := by
        rw [hp]
        have hi : (Complex.I * (Real.sin (δ / 2) : ℂ)) * (Complex.I * (Real.sin (δ' / 2) : ℂ)) =
            -((Real.sin (δ / 2) * Real.sin (δ' / 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul]
          calc
            Complex.I * (Real.sin (δ / 2) : ℂ) * (Complex.I * (Real.sin (δ' / 2) : ℂ))
              = (Complex.I * Complex.I) * ((Real.sin (δ / 2) : ℂ) * (Real.sin (δ' / 2) : ℂ)) := by
                ring
            _ = -((Real.sin (δ / 2) : ℂ) * (Real.sin (δ' / 2) : ℂ)) := by
                rw [Complex.I_mul_I, neg_one_mul]
        rw [hi]
        simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
        module
    _ = (Real.cos ((δ + δ') / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin ((δ + δ') / 2) : ℂ)) •
          TauCeti.pauli ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α] := by
        rw [hcos, hsin]

/-- The conjugate transpose of `rotMat α β δ` is `rotMat α β (-δ)`. -/
theorem star_rotMat (α β δ : ℝ) : star (rotMat α β δ) = rotMat α β (-δ) := by
  rw [rotMat_eq_pauli, rotMat_eq_pauli]
  have hP :
      star (TauCeti.pauli ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α]) =
        TauCeti.pauli ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α] :=
    TauCeti.isHermitian_pauli _
  rw [star_sub, star_smul, star_smul, star_one, hP, neg_div, Real.cos_neg, Real.sin_neg]
  have hcos : star (Real.cos (δ / 2) : ℂ) = (Real.cos (δ / 2) : ℂ) := Complex.conj_ofReal _
  have hsin :
      star (Complex.I * (Real.sin (δ / 2) : ℂ)) = -(Complex.I * (Real.sin (δ / 2) : ℂ)) := by
    rw [star_mul, RCLike.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  simp only [hcos, hsin, Complex.ofReal_neg, mul_neg, neg_smul, sub_neg_eq_add]

/-- The determinant of `rotMat α β δ` is `1`. -/
@[simp]
theorem det_rotMat (α β δ : ℝ) : (rotMat α β δ).det = 1 := by
  rw [rotMat_apply, Matrix.det_fin_two_of]
  have hexp : Complex.exp (-Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (β : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  have hcs_α : Complex.cos (α : ℂ) ^ 2 + Complex.sin (α : ℂ) ^ 2 = 1 := by
    rw [Complex.cos_sq_add_sin_sq]
  have hcs_δ : Complex.cos ((δ : ℂ) / 2) ^ 2 + Complex.sin ((δ : ℂ) / 2) ^ 2 = 1 := by
    rw [Complex.cos_sq_add_sin_sq]
  calc
    (Complex.cos ((δ : ℂ) / 2) - Complex.I * Complex.sin ((δ : ℂ) / 2) * Complex.cos α) *
        (Complex.cos ((δ : ℂ) / 2) + Complex.I * Complex.sin ((δ : ℂ) / 2) * Complex.cos α) -
      (-Complex.I * Complex.sin ((δ : ℂ) / 2) * Complex.sin α * Complex.exp (-Complex.I * β)) *
        (-Complex.I * Complex.sin ((δ : ℂ) / 2) * Complex.sin α * Complex.exp (Complex.I * β))
      = Complex.cos ((δ : ℂ) / 2) ^ 2 -
          (Complex.I * Complex.I) * Complex.sin ((δ : ℂ) / 2) ^ 2 * Complex.cos α ^ 2 -
          (Complex.I * Complex.I) * Complex.sin ((δ : ℂ) / 2) ^ 2 * Complex.sin α ^ 2 *
            (Complex.exp (-Complex.I * β) * Complex.exp (Complex.I * β)) := by ring
    _ = Complex.cos ((δ : ℂ) / 2) ^ 2 +
          Complex.sin ((δ : ℂ) / 2) ^ 2 * (Complex.cos α ^ 2 + Complex.sin α ^ 2) := by
        rw [Complex.I_mul_I, hexp]
        ring
    _ = 1 := by rw [hcs_α, mul_one, hcs_δ]

/-- Every axis-angle rotation matrix `rotMat α β δ` lies in `SU(2)`. -/
theorem rotMat_mem_SU2 (α β δ : ℝ) :
    rotMat α β δ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, det_rotMat α β δ⟩
  rw [Matrix.mem_unitaryGroup_iff, star_rotMat, rotMat_mul, add_neg_cancel, rotMat_zero]

/-- Axis-angle rotation `rotMat α β δ` packaged as an element of `TauCeti.SU2`. -/
noncomputable def rotSU2 (α β δ : ℝ) : TauCeti.SU2 :=
  ⟨rotMat α β δ, rotMat_mem_SU2 α β δ⟩

@[simp]
theorem coe_rotSU2 (α β δ : ℝ) :
    (rotSU2 α β δ : Matrix (Fin 2) (Fin 2) ℂ) = rotMat α β δ := rfl

@[simp]
theorem rotSU2_zero (α β : ℝ) : rotSU2 α β 0 = 1 :=
  Subtype.ext (rotMat_zero α β)

@[simp]
theorem rotSU2_mul (α β δ δ' : ℝ) :
    rotSU2 α β δ * rotSU2 α β δ' = rotSU2 α β (δ + δ') :=
  Subtype.ext (rotMat_mul α β δ δ')

@[simp]
theorem rotSU2_inv (α β δ : ℝ) : (rotSU2 α β δ)⁻¹ = rotSU2 α β (-δ) :=
  inv_eq_of_mul_eq_one_right (by rw [rotSU2_mul, add_neg_cancel, rotSU2_zero])

/-- Powers of a fixed-axis rotation multiply the angle by `n : ℕ`. -/
@[simp]
theorem rotSU2_pow (α β δ : ℝ) (n : ℕ) :
    rotSU2 α β δ ^ n = rotSU2 α β (n * δ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, rotSU2_mul, Nat.cast_succ, add_mul, one_mul]

/-- Integer powers of a fixed-axis rotation multiply the angle by `n : ℤ`. -/
@[simp]
theorem rotSU2_zpow (α β δ : ℝ) (n : ℤ) :
    rotSU2 α β δ ^ n = rotSU2 α β (n * δ) := by
  cases n with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, rotSU2_pow, rotSU2_inv, Int.cast_negSucc, neg_mul, Nat.cast_add,
      Nat.cast_one]

/-- Rotations about the same axis commute in `SU(2)`. -/
theorem rotSU2_comm (α β δ δ' : ℝ) :
    rotSU2 α β δ * rotSU2 α β δ' = rotSU2 α β δ' * rotSU2 α β δ := by
  rw [rotSU2_mul, rotSU2_mul, add_comm]

/-- `rotMat α β` is continuous in the rotation angle `δ`. -/
@[continuity, fun_prop]
theorem continuous_rotMat (α β : ℝ) : Continuous (rotMat α β) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [rotMat_apply, Matrix.of_apply] <;> fun_prop

/-- `rotSU2 α β` is continuous in the rotation angle `δ`. -/
@[continuity, fun_prop]
theorem continuous_rotSU2 (α β : ℝ) : Continuous (rotSU2 α β) :=
  continuous_induced_rng.mpr (continuous_rotMat α β)

/-- Spinor rotations have period `4π` in the rotation angle `δ`. -/
theorem rotMat_add_four_pi (α β δ : ℝ) :
    rotMat α β (δ + 4 * Real.pi) = rotMat α β δ := by
  rw [rotMat_eq_pauli, rotMat_eq_pauli]
  have hcos : Real.cos ((δ + 4 * Real.pi) / 2) = Real.cos (δ / 2) := by
    rw [show (δ + 4 * Real.pi) / 2 = δ / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hsin : Real.sin ((δ + 4 * Real.pi) / 2) = Real.sin (δ / 2) := by
    rw [show (δ + 4 * Real.pi) / 2 = δ / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi]
  rw [hcos, hsin]

/-- Diagonal phase matrix `diag (e^{-i Γ}, e^{i Γ'})`. -/
noncomputable def diagPhaseMat (Γ Γ' : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * Γ), 0; 0, Complex.exp (Complex.I * Γ')]

/-- Unfolding lemma for `diagPhaseMat`. -/
theorem diagPhaseMat_apply (Γ Γ' : ℝ) :
    diagPhaseMat Γ Γ' = !![Complex.exp (-Complex.I * Γ), 0; 0, Complex.exp (Complex.I * Γ')] :=
  rfl

/-- Multiplication of diagonal phase matrices adds their phase parameters. -/
theorem diagPhaseMat_mul (Γ₁ Γ₁' Γ₂ Γ₂' : ℝ) :
    diagPhaseMat Γ₁ Γ₁' * diagPhaseMat Γ₂ Γ₂' = diagPhaseMat (Γ₁ + Γ₂) (Γ₁' + Γ₂') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagPhaseMat, ← Complex.exp_add, mul_add, push_cast]

/-- A symmetric diagonal phase matrix `diagPhaseMat Γ Γ` lies in `SU(2)`. -/
theorem diagPhaseMat_mem_SU2 (Γ : ℝ) :
    diagPhaseMat Γ Γ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h : diagPhaseMat Γ Γ = (TauCeti.SU2.torusExp (-Γ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    rw [TauCeti.SU2.coe_torusExp]
    fin_cases i <;> fin_cases j <;> simp [diagPhaseMat, mul_comm]
  rw [h]
  exact (TauCeti.SU2.torusExp (-Γ)).2

/-- Time-reversal conjugation `T M T⁻¹` for `T = -i σ_y K`, where `K` is complex conjugation. -/
noncomputable def timeReversalConj (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I • TauCeti.pauli ![0, 1, 0]) * M.map star * (Complex.I • TauCeti.pauli ![0, 1, 0])

/-- Closed entrywise formula for `timeReversalConj`. -/
theorem timeReversalConj_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    timeReversalConj M = !![star (M 1 1), -star (M 1 0); -star (M 0 1), star (M 0 0)] := by
  rw [timeReversalConj]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Time-reversal conjugation negates the spin-1/2 Zeeman Hamiltonian `H = -B · σ`. -/
theorem timeReversalConj_pauli (B : Fin 3 → ℝ) :
    timeReversalConj (-(TauCeti.pauli B)) = -(-(TauCeti.pauli B)) := by
  rw [timeReversalConj_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, star_sub, star_add, star_mul] <;> ring

/-- Time-reversal conjugation preserves every axis-angle rotation `rotMat α β δ`. -/
theorem timeReversalConj_rotMat (α β δ : ℝ) :
    timeReversalConj (rotMat α β δ) = rotMat α β δ := by
  have hcos (r : ℝ) : star (Complex.cos (r : ℂ)) = Complex.cos (r : ℂ) := by
    rw [← Complex.ofReal_cos, RCLike.star_def, Complex.conj_ofReal]
  have hsin (r : ℝ) : star (Complex.sin (r : ℂ)) = Complex.sin (r : ℂ) := by
    rw [← Complex.ofReal_sin, RCLike.star_def, Complex.conj_ofReal]
  have hcosδ : star (Complex.cos ((δ : ℂ) / 2)) = Complex.cos ((δ : ℂ) / 2) := by
    rw [show (δ : ℂ) / 2 = ((δ / 2 : ℝ) : ℂ) by push_cast; ring, hcos]
  have hsinδ : star (Complex.sin ((δ : ℂ) / 2)) = Complex.sin ((δ : ℂ) / 2) := by
    rw [show (δ : ℂ) / 2 = ((δ / 2 : ℝ) : ℂ) by push_cast; ring, hsin]
  have hexp_pos :
      star (Complex.exp (Complex.I * (β : ℂ))) = Complex.exp (-Complex.I * (β : ℂ)) := by
    rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hexp_neg :
      star (Complex.exp (-(Complex.I * (β : ℂ)))) = Complex.exp (Complex.I * (β : ℂ)) := by
    rw [RCLike.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul, neg_neg]
  rw [timeReversalConj_apply, rotMat_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hcosδ, hsinδ, hcos, hsin, hexp_pos, hexp_neg]
  ring

/-- Time-reversal conjugation is multiplicative. -/
theorem timeReversalConj_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    timeReversalConj (A * B) = timeReversalConj A * timeReversalConj B := by
  rw [timeReversalConj_apply, timeReversalConj_apply, timeReversalConj_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, star_add, star_mul] <;> ring

/-- Time-reversal invariance of `rotMat α β δ * diagPhaseMat Γ Γ'` holds if and only if
`exp (i Γ) = exp (i Γ')`. -/
theorem timeReversalConj_rotMat_mul_diagPhase_iff (α β δ Γ Γ' : ℝ) :
    timeReversalConj (rotMat α β δ * diagPhaseMat Γ Γ') = rotMat α β δ * diagPhaseMat Γ Γ' ↔
      Complex.exp (Complex.I * Γ) = Complex.exp (Complex.I * Γ') := by
  have hdiag : timeReversalConj (diagPhaseMat Γ Γ') = diagPhaseMat Γ' Γ := by
    rw [timeReversalConj_apply, diagPhaseMat_apply, diagPhaseMat_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [RCLike.star_def, ← Complex.exp_conj, neg_neg]
  rw [timeReversalConj_mul, timeReversalConj_rotMat, hdiag]
  constructor
  · intro h
    have hmul : rotMat α β δ * diagPhaseMat Γ' Γ = rotMat α β δ * diagPhaseMat Γ Γ' := h
    have heq : diagPhaseMat Γ' Γ = diagPhaseMat Γ Γ' := by
      have := congrArg (fun M => star (rotMat α β δ) * M) hmul
      have hL : star (rotMat α β δ) * rotMat α β δ = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp
          (Matrix.specialUnitaryGroup_le_unitaryGroup (rotMat_mem_SU2 α β δ))
      simpa [← mul_assoc, hL] using this
    have h11 := congrFun (congrFun heq 1) 1
    simpa [diagPhaseMat_apply] using h11
  · intro h
    have heq : diagPhaseMat Γ' Γ = diagPhaseMat Γ Γ' := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagPhaseMat_apply, Complex.exp_neg, h]
    rw [heq]

/-- Time-reversal invariance forces `rotMat α β δ * diagPhaseMat Γ Γ'` to lie in `SU(2)`. -/
theorem rotMat_mul_diagPhase_mem_SU2_of_timeReversalConj {α β δ Γ Γ' : ℝ}
    (h :
      timeReversalConj (rotMat α β δ * diagPhaseMat Γ Γ') = rotMat α β δ * diagPhaseMat Γ Γ') :
    rotMat α β δ * diagPhaseMat Γ Γ' ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hexp : Complex.exp (Complex.I * Γ) = Complex.exp (Complex.I * Γ') :=
    (timeReversalConj_rotMat_mul_diagPhase_iff α β δ Γ Γ').mp h
  have hdiag : diagPhaseMat Γ Γ' = diagPhaseMat Γ Γ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagPhaseMat_apply, hexp]
  rw [hdiag]
  exact Submonoid.mul_mem _ (rotMat_mem_SU2 α β δ) (diagPhaseMat_mem_SU2 Γ)

/-- One-loop evolution operator `U(Θ, Ω, Φ)` in the instantaneous eigenbasis. -/
noncomputable def evolOpMat (Θ Ω Φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Real.cos (Θ / 2) * Complex.exp (-Complex.I * Φ),
     -Real.sin (Θ / 2) * Complex.exp (-Complex.I * (Ω - Φ));
     Real.sin (Θ / 2) * Complex.exp (Complex.I * (Ω - Φ)),
     Real.cos (Θ / 2) * Complex.exp (Complex.I * Φ)]

/-- Unfolding lemma for `evolOpMat`. -/
theorem evolOpMat_apply (Θ Ω Φ : ℝ) :
    evolOpMat Θ Ω Φ =
      !![Real.cos (Θ / 2) * Complex.exp (-Complex.I * Φ),
         -Real.sin (Θ / 2) * Complex.exp (-Complex.I * (Ω - Φ));
         Real.sin (Θ / 2) * Complex.exp (Complex.I * (Ω - Φ)),
         Real.cos (Θ / 2) * Complex.exp (Complex.I * Φ)] := rfl

/-- Factorization of `evolOpMat` as an axis-angle rotation followed by a diagonal phase matrix. -/
theorem evolOpMat_eq_rotMat_mul_diagPhaseMat (Θ Ω Φ : ℝ) :
    evolOpMat Θ Ω Φ =
      rotMat (Real.pi / 2) (Ω + Real.pi / 2) Θ * diagPhaseMat Φ Φ := by
  have hpi_cos : Complex.cos ((Real.pi : ℂ) / 2) = 0 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos, Real.cos_pi_div_two,
      Complex.ofReal_zero]
  have hpi_sin : Complex.sin ((Real.pi : ℂ) / 2) = 1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sin, Real.sin_pi_div_two,
      Complex.ofReal_one]
  have hexp_pos :
      Complex.exp (Complex.I * ((Ω + Real.pi / 2 : ℝ) : ℂ)) =
        Complex.I * Complex.exp (Complex.I * (Ω : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
    ring
  have hexp_neg :
      Complex.exp (-Complex.I * ((Ω + Real.pi / 2 : ℝ) : ℂ)) =
        -Complex.I * Complex.exp (-Complex.I * (Ω : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
    ring
  have hcosΘ : (Real.cos (Θ / 2) : ℂ) = Complex.cos ((Θ : ℂ) / 2) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_cos]
  have hsinΘ : (Real.sin (Θ / 2) : ℂ) = Complex.sin ((Θ : ℂ) / 2) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_sin]
  have hpi2 : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by push_cast; ring
  have hphase01 :
      Complex.exp (-Complex.I * ((Ω : ℂ) - Φ)) =
        Complex.exp (-Complex.I * Ω) * Complex.exp (Complex.I * Φ) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hphase10 :
      Complex.exp (Complex.I * ((Ω : ℂ) - Φ)) =
        Complex.exp (Complex.I * Ω) * Complex.exp (-Complex.I * Φ) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [evolOpMat_apply, rotMat_apply, diagPhaseMat_apply, hphase01, hphase10, hexp_pos, hexp_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hcosΘ, hsinΘ, hpi2, hpi_cos, hpi_sin] <;>
    · ring_nf
      simp [Complex.I_sq]

/-- The one-loop evolution matrix `evolOpMat Θ Ω Φ` lies in `SU(2)`. -/
theorem evolOpMat_mem_SU2 (Θ Ω Φ : ℝ) :
    evolOpMat Θ Ω Φ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [evolOpMat_eq_rotMat_mul_diagPhaseMat]
  exact Submonoid.mul_mem _ (rotMat_mem_SU2 (Real.pi / 2) (Ω + Real.pi / 2) Θ)
    (diagPhaseMat_mem_SU2 Φ)

/-- The one-loop evolution operator packaged as an element of `TauCeti.SU2`. -/
noncomputable def evolOp (Θ Ω Φ : ℝ) : TauCeti.SU2 :=
  ⟨evolOpMat Θ Ω Φ, evolOpMat_mem_SU2 Θ Ω Φ⟩

@[simp]
theorem coe_evolOp (Θ Ω Φ : ℝ) :
    (evolOp Θ Ω Φ : Matrix (Fin 2) (Fin 2) ℂ) = evolOpMat Θ Ω Φ := rfl

/-- Piecewise decomposition of the loop evolution operator into two straight segments `U₁, U₂` and
an adiabatic arc segment `U_c`, with total dynamical/geometric phase `Φ = Φ₁ + Φ₂ + Γ`. -/
theorem evolOpMat_factorization (Θ Ω Φ Φ1 Φ2 Γ : ℝ) (hΦ : Φ = Φ1 + Φ2 + Γ) :
    let R := rotMat (Real.pi / 2) (Ω + Real.pi / 2) Θ
    let U1 := diagPhaseMat Φ1 Φ1
    let Uc := R * diagPhaseMat Γ Γ
    let U2 := R * diagPhaseMat Φ2 Φ2 * Rᴴ
    U2 * Uc * U1 = evolOpMat Θ Ω Φ := by
  intro R U1 Uc U2
  have hunit : Rᴴ * R = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (Matrix.specialUnitaryGroup_le_unitaryGroup
        (rotMat_mem_SU2 (Real.pi / 2) (Ω + Real.pi / 2) Θ))
  calc
    U2 * Uc * U1
      = (R * diagPhaseMat Φ2 Φ2 * (Rᴴ * R)) * diagPhaseMat Γ Γ * diagPhaseMat Φ1 Φ1 := by
        simp only [U1, Uc, U2, mul_assoc]
    _ = R * (diagPhaseMat Φ2 Φ2 * diagPhaseMat Γ Γ * diagPhaseMat Φ1 Φ1) := by
        rw [hunit, mul_one]
        simp only [mul_assoc]
    _ = R * diagPhaseMat (Φ2 + Γ + Φ1) (Φ2 + Γ + Φ1) := by
        rw [diagPhaseMat_mul, diagPhaseMat_mul]
    _ = R * diagPhaseMat Φ Φ := by
        rw [hΦ]
        ring_nf
    _ = evolOpMat Θ Ω Φ := (evolOpMat_eq_rotMat_mul_diagPhaseMat Θ Ω Φ).symm

/-! ### Cayley–Hamilton and Fibonacci polynomial powers -/

/-- The trace of `evolOpMat Θ Ω Φ` is `2 cos (Θ / 2) cos Φ`. -/
@[simp]
theorem trace_evolOpMat (Θ Ω Φ : ℝ) :
    (evolOpMat Θ Ω Φ).trace = 2 * (Real.cos (Θ / 2) : ℂ) * (Real.cos Φ : ℂ) := by
  rw [Matrix.trace_fin_two, evolOpMat_apply]
  have htwo : Complex.exp (-Complex.I * (Φ : ℂ)) + Complex.exp (Complex.I * (Φ : ℂ)) =
      2 * (Real.cos Φ : ℂ) := by
    rw [show -Complex.I * (Φ : ℂ) = (-(Φ : ℂ)) * Complex.I by ring,
      show Complex.I * (Φ : ℂ) = (Φ : ℂ) * Complex.I by ring,
      add_comm, ← Complex.two_cos, Complex.ofReal_cos]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc
    (Real.cos (Θ / 2) : ℂ) * Complex.exp (-Complex.I * (Φ : ℂ)) +
        (Real.cos (Θ / 2) : ℂ) * Complex.exp (Complex.I * (Φ : ℂ))
      = (Real.cos (Θ / 2) : ℂ) *
          (Complex.exp (-Complex.I * (Φ : ℂ)) + Complex.exp (Complex.I * (Φ : ℂ))) := by ring
    _ = 2 * (Real.cos (Θ / 2) : ℂ) * (Real.cos Φ : ℂ) := by
        rw [htwo]
        ring

/-- The determinant of `evolOpMat Θ Ω Φ` is `1`. -/
@[simp]
theorem det_evolOpMat (Θ Ω Φ : ℝ) : (evolOpMat Θ Ω Φ).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp (evolOpMat_mem_SU2 Θ Ω Φ)).2

/-- Cayley-Hamilton quadratic relation for `evolOpMat`. -/
theorem evolOpMat_sq (Θ Ω Φ : ℝ) :
    (evolOpMat Θ Ω Φ) ^ 2 =
      ((2 * Real.cos (Θ / 2) * Real.cos Φ : ℝ) : ℂ) • evolOpMat Θ Ω Φ - 1 := by
  have hmul := Matrix.mul_adjugate (evolOpMat Θ Ω Φ)
  rw [Matrix.adjugate_fin_two_eq_trace_smul_one_sub, det_evolOpMat, trace_evolOpMat, one_smul,
    mul_sub, mul_smul_comm, mul_one, ← sq] at hmul
  have htr : ((2 * Real.cos (Θ / 2) * Real.cos Φ : ℝ) : ℂ) =
      2 * (Real.cos (Θ / 2) : ℂ) * (Real.cos Φ : ℂ) := by
    push_cast
    ring
  rw [htr]
  have h1 := sub_eq_iff_eq_add.mp hmul
  rw [add_comm] at h1
  exact eq_sub_iff_add_eq.mpr h1.symm

/-- The `-i`-rescaled evolution matrix `tildeU = -i U`. -/
noncomputable def tildeEvolOpMat (Θ Ω Φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -Complex.I • evolOpMat Θ Ω Φ

/-- Unfolding lemma for `tildeEvolOpMat`. -/
theorem tildeEvolOpMat_apply (Θ Ω Φ : ℝ) :
    tildeEvolOpMat Θ Ω Φ = -Complex.I • evolOpMat Θ Ω Φ := rfl

/-- Unfolding `evolOpMat` in terms of `tildeEvolOpMat`: `U = i tildeU`. -/
theorem evolOpMat_eq_I_smul_tildeEvolOpMat (Θ Ω Φ : ℝ) :
    evolOpMat Θ Ω Φ = Complex.I • tildeEvolOpMat Θ Ω Φ := by
  rw [tildeEvolOpMat, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- The Fibonacci recurrence parameter `tildeLambda = -2 i cos (Θ / 2) cos Φ`. -/
noncomputable def tildeLambda (Θ Φ : ℝ) : ℂ :=
  -2 * Complex.I * Real.cos (Θ / 2) * Real.cos Φ

/-- Unfolding lemma for `tildeLambda`. -/
theorem tildeLambda_def (Θ Φ : ℝ) :
    tildeLambda Θ Φ = -2 * Complex.I * Real.cos (Θ / 2) * Real.cos Φ := rfl

/-- `tildeLambda` equals `-i tr (U)`. -/
theorem tildeLambda_eq_neg_I_mul_trace (Θ Ω Φ : ℝ) :
    tildeLambda Θ Φ = -Complex.I * (evolOpMat Θ Ω Φ).trace := by
  rw [tildeLambda, trace_evolOpMat]
  ring

/-- Quadratic recurrence relation for `tildeEvolOpMat`. -/
theorem tildeEvolOpMat_sq (Θ Ω Φ : ℝ) :
    (tildeEvolOpMat Θ Ω Φ) ^ 2 = tildeLambda Θ Φ • tildeEvolOpMat Θ Ω Φ + 1 := by
  rw [tildeEvolOpMat, sq, smul_mul_smul_comm, neg_mul_neg, Complex.I_mul_I, ← sq, evolOpMat_sq,
    neg_one_smul, neg_sub]
  have htr : ((2 * Real.cos (Θ / 2) * Real.cos Φ : ℝ) : ℂ) =
      2 * (Real.cos (Θ / 2) : ℂ) * (Real.cos Φ : ℂ) := by
    push_cast
    ring
  rw [htr, tildeLambda]
  have hsmul :
      (-2 * Complex.I * (Real.cos (Θ / 2) : ℂ) * (Real.cos Φ : ℂ)) •
        (-Complex.I • evolOpMat Θ Ω Φ) =
      -(2 * (Real.cos (Θ / 2) : ℂ) * (Real.cos Φ : ℂ)) • evolOpMat Θ Ω Φ := by
    rw [smul_smul]
    congr 1
    calc
      (-2 * Complex.I * (Real.cos (Θ / 2) : ℂ) * (Real.cos Φ : ℂ)) * -Complex.I
        = (Complex.I * Complex.I) * (2 * (Real.cos (Θ / 2) : ℂ) * (Real.cos Φ : ℂ)) := by ring
      _ = -(2 * (Real.cos (Θ / 2) : ℂ) * (Real.cos Φ : ℂ)) := by
          rw [Complex.I_mul_I, neg_one_mul]
  rw [hsmul, sub_eq_add_neg, add_comm, neg_smul]

/-- Three-term Fibonacci matrix recurrence for powers of `tildeEvolOpMat`. -/
theorem tildeEvolOpMat_pow_add_two (Θ Ω Φ : ℝ) (n : ℕ) :
    (tildeEvolOpMat Θ Ω Φ) ^ (n + 2) =
      tildeLambda Θ Φ • (tildeEvolOpMat Θ Ω Φ) ^ (n + 1) + (tildeEvolOpMat Θ Ω Φ) ^ n := by
  rw [add_comm n 2, pow_add, tildeEvolOpMat_sq, add_mul, one_mul, smul_mul_assoc, ← pow_succ']

private theorem tildeEvolOpMat_pow_succ_eq (Θ Ω Φ : ℝ) (m : ℕ) :
    (tildeEvolOpMat Θ Ω Φ) ^ (m + 1) =
      (Polynomial.fibonacciPoly ℂ (m + 1)).eval (tildeLambda Θ Φ) • tildeEvolOpMat Θ Ω Φ +
        (Polynomial.fibonacciPoly ℂ m).eval (tildeLambda Θ Φ) • 1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, tildeEvolOpMat_sq, Polynomial.fibonacciPoly_two,
      Polynomial.fibonacciPoly_one, Polynomial.eval_X, Polynomial.eval_one, one_smul]
  | more m ih0 ih1 =>
    have hF2 :
        (Polynomial.fibonacciPoly ℂ (m + 2)).eval (tildeLambda Θ Φ) =
          tildeLambda Θ Φ * (Polynomial.fibonacciPoly ℂ (m + 1)).eval (tildeLambda Θ Φ) +
            (Polynomial.fibonacciPoly ℂ m).eval (tildeLambda Θ Φ) := by
      simp [Polynomial.fibonacciPoly_add_two]
    rw [show m + 1 + 1 = m + 2 from rfl] at ih1
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl, tildeEvolOpMat_pow_add_two, ih1, ih0,
      Polynomial.fibonacciPoly_add_two ℂ (m + 1), show m + 1 + 1 = m + 2 from rfl,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    simp only [add_smul, smul_add, smul_smul]
    rw [add_add_add_comm]
    simp only [← add_smul, hF2]

/-- Fibonacci polynomial expansion of powers of `tildeEvolOpMat` for all `n ≥ 1`. -/
theorem tildeEvolOpMat_pow_eq (Θ Ω Φ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (tildeEvolOpMat Θ Ω Φ) ^ n =
      (Polynomial.fibonacciPoly ℂ n).eval (tildeLambda Θ Φ) • tildeEvolOpMat Θ Ω Φ +
        (Polynomial.fibonacciPoly ℂ (n - 1)).eval (tildeLambda Θ Φ) • 1 := by
  cases n with
  | zero => omega
  | succ m => simpa using tildeEvolOpMat_pow_succ_eq Θ Ω Φ m

/-- Exact `(0, 1)` entry of `(evolOpMat Θ Ω Φ) ^ n` for every `n : ℕ`. -/
theorem evolOpMat_pow_zero_one (Θ Ω Φ : ℝ) (n : ℕ) :
    ((evolOpMat Θ Ω Φ) ^ n) 0 1 =
      Complex.I ^ (n + 1) * (Polynomial.fibonacciPoly ℂ n).eval (tildeLambda Θ Φ) *
        Complex.exp (-Complex.I * (Ω - Φ)) * Real.sin (Θ / 2) := by
  cases n with
  | zero => simp
  | succ m =>
    have hpow :
        (evolOpMat Θ Ω Φ) ^ (m + 1) =
          Complex.I ^ (m + 1) • (tildeEvolOpMat Θ Ω Φ) ^ (m + 1) := by
      rw [evolOpMat_eq_I_smul_tildeEvolOpMat, smul_pow]
    rw [hpow, tildeEvolOpMat_pow_eq Θ Ω Φ (Nat.succ_pos m)]
    have h01 : (tildeEvolOpMat Θ Ω Φ) 0 1 =
        Complex.I * Real.sin (Θ / 2) * Complex.exp (-Complex.I * (Ω - Φ)) := by
      simp [tildeEvolOpMat, evolOpMat_apply]
      ring
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne, ne_eq, zero_ne_one,
      not_false_eq_true, smul_eq_mul, mul_zero, add_zero, h01, pow_succ]
    ring

/-- Exact `(1, 0)` entry of `(evolOpMat Θ Ω Φ) ^ n` for every `n : ℕ`. -/
theorem evolOpMat_pow_one_zero (Θ Ω Φ : ℝ) (n : ℕ) :
    ((evolOpMat Θ Ω Φ) ^ n) 1 0 =
      -(Complex.I ^ (n + 1)) * (Polynomial.fibonacciPoly ℂ n).eval (tildeLambda Θ Φ) *
        Complex.exp (Complex.I * (Ω - Φ)) * Real.sin (Θ / 2) := by
  cases n with
  | zero => simp
  | succ m =>
    have hpow :
        (evolOpMat Θ Ω Φ) ^ (m + 1) =
          Complex.I ^ (m + 1) • (tildeEvolOpMat Θ Ω Φ) ^ (m + 1) := by
      rw [evolOpMat_eq_I_smul_tildeEvolOpMat, smul_pow]
    rw [hpow, tildeEvolOpMat_pow_eq Θ Ω Φ (Nat.succ_pos m)]
    have h10 : (tildeEvolOpMat Θ Ω Φ) 1 0 =
        -Complex.I * Real.sin (Θ / 2) * Complex.exp (Complex.I * (Ω - Φ)) := by
      simp [tildeEvolOpMat, evolOpMat_apply]
      ring
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne, ne_eq, one_ne_zero,
      not_false_eq_true, smul_eq_mul, mul_zero, add_zero, h10, pow_succ]
    ring

/-- Squared modulus of the `(1, 0)` entry of `(evolOpMat Θ Ω Φ) ^ n`, which is independent of
`Ω`. -/
theorem normSq_evolOpMat_pow_one_zero (Θ Ω Φ : ℝ) (n : ℕ) :
    ‖((evolOpMat Θ Ω Φ) ^ n) 1 0‖ ^ 2 =
      ‖(Polynomial.fibonacciPoly ℂ n).eval (tildeLambda Θ Φ)‖ ^ 2 * Real.sin (Θ / 2) ^ 2 := by
  rw [evolOpMat_pow_one_zero]
  have hexp : ‖Complex.exp (Complex.I * ((Ω : ℂ) - (Φ : ℂ)))‖ = 1 := by
    rw [show Complex.I * ((Ω : ℂ) - (Φ : ℂ)) = ((Ω - Φ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_I, one_pow, one_mul, hexp, mul_one,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Squared modulus of the `(0, 1)` entry of `(evolOpMat Θ Ω Φ) ^ n`, which is independent of
`Ω`. -/
theorem normSq_evolOpMat_pow_zero_one (Θ Ω Φ : ℝ) (n : ℕ) :
    ‖((evolOpMat Θ Ω Φ) ^ n) 0 1‖ ^ 2 =
      ‖(Polynomial.fibonacciPoly ℂ n).eval (tildeLambda Θ Φ)‖ ^ 2 * Real.sin (Θ / 2) ^ 2 := by
  rw [evolOpMat_pow_zero_one]
  have hexp : ‖Complex.exp (-Complex.I * ((Ω : ℂ) - (Φ : ℂ)))‖ = 1 := by
    rw [show -Complex.I * ((Ω : ℂ) - (Φ : ℂ)) = ((-(Ω - Φ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, hexp, mul_one,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- `evolOpMat Θ Ω Φ ^ n` is diagonal if and only if either `F_n(tildeLambda) = 0` or
`sin (Θ / 2) = 0`. -/
theorem isDiag_evolOpMat_pow_iff (Θ Ω Φ : ℝ) (n : ℕ) :
    ((evolOpMat Θ Ω Φ) ^ n).IsDiag ↔
      (Polynomial.fibonacciPoly ℂ n).eval (tildeLambda Θ Φ) = 0 ∨ Real.sin (Θ / 2) = 0 := by
  have hi : Complex.I ^ (n + 1) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hexp : Complex.exp (Complex.I * ((Ω : ℂ) - (Φ : ℂ))) ≠ 0 := Complex.exp_ne_zero _
  constructor
  · intro hdiag
    have h10 : ((evolOpMat Θ Ω Φ) ^ n) 1 0 = 0 := hdiag (by decide)
    rw [evolOpMat_pow_one_zero] at h10
    rcases mul_eq_zero.mp h10 with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd (neg_eq_zero.mp h'') hi
        · exact Or.inl h''
      · exact absurd h' hexp
    · exact Or.inr (Complex.ofReal_eq_zero.mp h)
  · rintro (hF | hsin) i j hij
    · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · simp [evolOpMat_pow_zero_one, hF]
      · simp [evolOpMat_pow_one_zero, hF]
    · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      · simp [evolOpMat_pow_zero_one, hsin]
      · simp [evolOpMat_pow_one_zero, hsin]

end Papers.arxiv_2107_05560
