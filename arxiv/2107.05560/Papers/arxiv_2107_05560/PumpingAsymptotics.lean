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

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2107_05560.EulerAxisAngle
public import Papers.arxiv_2107_05560.MPFErgodic

import PaperLib.Dynamics.Ergodic.UniqueErgodicity
import PaperLib.NumberTheory.FibonacciPolynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Finite-Cycle Pumping Rates, Ergodic Subgroups, Asymptotics, and Geometric Pumping

This module formalizes the finite-cycle pumping probability, ergodic subgroup and Kronecker–Weyl
trajectory deduction, asymptotic Cesàro limit `pInf`, and phase-averaged geometric pumping ceiling
`pGeom ≤ 1 / 2` for the spin-1/2 model of Song, Smith, Luo, and Wang (`arXiv:2107.05560v3`) in Lean
under standard Lean axioms.

## Main declarations

* **Finite-cycle pumping rate**: `pumpingRate`, `pumpingRate_zero`, `pumpingRate_nonneg`,
  `pumpingRate_le_one`, `pumpingRate_indep_omega`, `pumpingRate_neg_theta`,
  `pumpingRate_add_pi`, `pumpingRate_zero_theta`, `pumpingRate_pi_theta_two`.
* **Ergodic fixed-axis subgroup and asymptotic pumping rate**: `rotCircleMat`, `rotCircleHom`,
  `fixedAxisSubgroup`, `fixedAxisEquiv`, `ergodic_fixedAxisSubgroup_iff`, `pInf`,
  `pInf_nonneg`, `pInf_le_half`, `pInf_neg_theta`, `pInf_add_pi`, `pInf_zero_left`,
  `pInf_pi_left`, `pInf_pi_div_two_right`, `normSq_evolOpMat_pow_one_zero_eq_pInf_mul`,
  `pumpingRate_tendsto_pInf`, and `pumpingRate_tendsto_via_kroneckerWeyl`.
* **Averaged geometric pumping**: `pGeom`, `pGeom_zero`, `pGeom_pi`, `pGeom_neg`,
  `pGeom_eq_of_mem_Icc`, `pGeom_eq`, `pGeom_nonneg`, and `pGeom_le_half`.

## Source correspondence

* Section 2 (Eq. (2), discrete symmetries): `pumpingRate`, `pumpingRate_neg_theta`,
  `pumpingRate_add_pi`, `pumpingRate_indep_omega`.
* Appendix C (Eq. (15) and Kronecker–Weyl trajectory deduction): `rotCircleHom`,
  `fixedAxisSubgroup`, `ergodic_fixedAxisSubgroup_iff`, and `pumpingRate_tendsto_via_kroneckerWeyl`.
* Section 2 (Eqs. (6)-(7)): `pInf`, `pumpingRate_tendsto_pInf`, `pGeom`,
  `pGeom_eq_of_mem_Icc`, `pGeom_le_half`, and `pGeom_pi`.

## Formalization Notes

* In Section 2 of `Ad_Pump_8.tex` (paragraph following Eq. (3)), the text states that for `1D`
  (`Θ = π` or `0`), `p_n` is an integer for arbitrary `Φ`. While each single-cycle transition
  probability `‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2` lies in `{0, 1}`, the `n`-cycle Cesàro
  average `pumpingRate n Real.pi Ω Φ` takes non-integer rational values for `n ≥ 2` (for
  example, `pumpingRate_pi_theta_two` proves `pumpingRate 2 Real.pi Ω Φ = 1 / 2`).
* In Section 2 of `Ad_Pump_8.tex` (after Definition 2 and the discussion of Fig. 2(b)), the
  text asserts that `p_n` diverges at stable points—claiming that the subsequence `n = m * N`
  for a stable point of order `N` converges to `0` and that `pInf` converges only on the
  unstable set. While the individual cycle probabilities `‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2`
  are periodic at stable points, their Cesàro averages `pumpingRate n Θ Ω Φ` converge along the
  full sequence (and every subsequence) to `pInf Θ Φ` for every `(Θ, Ω, Φ) ∈ ℝ³`, as proved
  unconditionally in `pumpingRate_tendsto_pInf` (with concrete stable-point witnesses
  `pumpingRate_even_stable_pi_div_two` and `pumpingRate_mul_three_stable_pi_div_four`).
-/

@[expose] public section

namespace Papers.arxiv_2107_05560

open Complex Filter Matrix MeasureTheory Set
open scoped Topology ComplexConjugate

/-! ### 1. Finite-cycle pumping rate and symmetries -/

/-- The `n`-cycle averaged pumping rate `p_n(Θ, Ω, Φ)` defined by averaging the excited-state
occupation probability `‖(U^j)_{1,0}‖^2` over cycles `j = 1, ..., n`. -/
noncomputable def pumpingRate (n : ℕ) (Θ Ω Φ : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2

/-- Unfolding lemma for `pumpingRate`. -/
theorem pumpingRate_def (n : ℕ) (Θ Ω Φ : ℝ) :
    pumpingRate n Θ Ω Φ =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2 := rfl

/-- At `n = 0`, `pumpingRate` vanishes. -/
@[simp]
theorem pumpingRate_zero (Θ Ω Φ : ℝ) : pumpingRate 0 Θ Ω Φ = 0 := by
  simp [pumpingRate]

/-- Expression for `pumpingRate` in terms of the Fibonacci polynomials evaluated at
`tildeLambda Θ Φ`. -/
theorem pumpingRate_eq_sum_fibonacci (n : ℕ) (Θ Ω Φ : ℝ) :
    pumpingRate n Θ Ω Φ =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n,
        ‖(Polynomial.fibonacciPoly ℂ j).eval (tildeLambda Θ Φ)‖ ^ 2 * Real.sin (Θ / 2) ^ 2 := by
  rw [pumpingRate]
  congr 1
  exact Finset.sum_congr rfl fun j _ => normSq_evolOpMat_pow_one_zero Θ Ω Φ j

/-- `pumpingRate` is always nonnegative. -/
theorem pumpingRate_nonneg (n : ℕ) (Θ Ω Φ : ℝ) : 0 ≤ pumpingRate n Θ Ω Φ := by
  rw [pumpingRate]
  positivity

private theorem normSq_unitary_zero_zero_add_one_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 = 1 := by
  have hstar : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  have h00 : (star M * M) 0 0 = 1 := by rw [hstar]; rfl
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
  have h00_re := congrArg Complex.re h00
  simp only [Matrix.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.one_re, Complex.add_re] at h00_re
  have hnorm (z : ℂ) : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hnorm (M 0 0), hnorm (M 1 0)] at h00_re
  exact h00_re

private theorem normSq_unitary_one_zero_le_one {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖M 1 0‖ ^ 2 ≤ 1 := by
  linarith [normSq_unitary_zero_zero_add_one_zero hM, sq_nonneg ‖M 0 0‖]

/-- Every finite-cycle pumping rate satisfies `pumpingRate n Θ Ω Φ ≤ 1`. -/
theorem pumpingRate_le_one (n : ℕ) (Θ Ω Φ : ℝ) : pumpingRate n Θ Ω Φ ≤ 1 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [pumpingRate]
    have hsum :
        ∑ j ∈ Finset.Icc 1 (m + 1), ‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) := by
      calc
        ∑ j ∈ Finset.Icc 1 (m + 1), ‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2
            ≤ ∑ _j ∈ Finset.Icc 1 (m + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => normSq_unitary_one_zero_le_one ?_
          exact Matrix.specialUnitaryGroup_le_unitaryGroup
            (Submonoid.pow_mem _ (evolOpMat_mem_SU2 Θ Ω Φ) j)
        _ = ((m + 1 : ℕ) : ℝ) := by simp
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc
      (1 / ((m + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc 1 (m + 1), ‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2
          ≤ (1 / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hpos.ne'

/-- `pumpingRate` is independent of the azimuthal parameter `Ω`. -/
theorem pumpingRate_indep_omega (n : ℕ) (Θ Ω Φ : ℝ) :
    pumpingRate n Θ Ω Φ = pumpingRate n Θ 0 Φ := by
  simp only [pumpingRate_eq_sum_fibonacci]

/-- `pumpingRate` is even in the polar angle `Θ`. -/
theorem pumpingRate_neg_theta (n : ℕ) (Θ Ω Φ : ℝ) :
    pumpingRate n (-Θ) Ω Φ = pumpingRate n Θ Ω Φ := by
  have hlam : tildeLambda (-Θ) Φ = tildeLambda Θ Φ := by
    simp [tildeLambda_def, neg_div, Real.cos_neg]
  have hsin : Real.sin ((-Θ) / 2) ^ 2 = Real.sin (Θ / 2) ^ 2 := by
    rw [neg_div, Real.sin_neg, neg_sq]
  simp only [pumpingRate_eq_sum_fibonacci, hlam, hsin]

/-- Parity of the Fibonacci polynomials: `F_{m+1}(-x) = (-1)^m * F_{m+1}(x)` over any
commutative ring. -/
private theorem fibonacciPoly_succ_eval_neg {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    (Polynomial.fibonacciPoly R (m + 1)).eval (-x) =
      (-1) ^ m * (Polynomial.fibonacciPoly R (m + 1)).eval x := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 + 1 : ℕ) = 2 from rfl, Polynomial.fibonacciPoly_two]
    simp
  | more m ih0 ih1 =>
    rw [show m + 2 + 1 = (m + 1) + 2 from rfl, Polynomial.fibonacciPoly_add_two,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      show m + 1 + 1 = m + 2 from rfl, ih1, ih0, Polynomial.fibonacciPoly_add_two]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, pow_succ']
    ring

/-- The complex modulus of `F_n(z)` is invariant under `z ↦ -z`. -/
private theorem norm_fibonacciPoly_eval_neg (n : ℕ) (z : ℂ) :
    ‖(Polynomial.fibonacciPoly ℂ n).eval (-z)‖ = ‖(Polynomial.fibonacciPoly ℂ n).eval z‖ := by
  cases n with
  | zero => simp
  | succ m =>
    rw [fibonacciPoly_succ_eval_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- `pumpingRate` is `π`-periodic in the dynamical phase `Φ`. -/
theorem pumpingRate_add_pi (n : ℕ) (Θ Ω Φ : ℝ) :
    pumpingRate n Θ Ω (Φ + Real.pi) = pumpingRate n Θ Ω Φ := by
  have hlam : tildeLambda Θ (Φ + Real.pi) = -(tildeLambda Θ Φ) := by
    simp [tildeLambda_def, Real.cos_add_pi]
  simp only [pumpingRate_eq_sum_fibonacci, hlam, norm_fibonacciPoly_eval_neg]

/-- At `Θ = 0`, `pumpingRate` vanishes for all `n`, `Ω`, `Φ`. -/
@[simp]
theorem pumpingRate_zero_theta (n : ℕ) (Ω Φ : ℝ) : pumpingRate n 0 Ω Φ = 0 := by
  simp [pumpingRate_eq_sum_fibonacci]

/-- At `Θ = π` and `n = 2`, `pumpingRate 2 Real.pi Ω Φ = 1 / 2` (a non-integer rational). -/
theorem pumpingRate_pi_theta_two (Ω Φ : ℝ) : pumpingRate 2 Real.pi Ω Φ = 1 / 2 := by
  have hlam : tildeLambda Real.pi Φ = 0 := by simp [tildeLambda_def, Real.cos_pi_div_two]
  have hsin : Real.sin (Real.pi / 2) ^ 2 = 1 := by simp [Real.sin_pi_div_two]
  rw [pumpingRate_eq_sum_fibonacci, hlam, hsin, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide), Polynomial.fibonacciPoly_one, Polynomial.fibonacciPoly_two]
  norm_num

/-! ### 2. Ergodic fixed-axis subgroup and asymptotic pumping rate -/

private noncomputable def unitAxisVec (α β : ℝ) : Fin 3 → ℝ :=
  ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α]

private lemma unitAxisVec_dot_self (α β : ℝ) :
    unitAxisVec α β ⬝ᵥ unitAxisVec α β = 1 := by
  calc
    unitAxisVec α β ⬝ᵥ unitAxisVec α β
      = Real.sin α ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) + Real.cos α ^ 2 := by
        simp only [unitAxisVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]

/-- Spinor matrix associated with axis `(α, β)` and circle parameter `z = exp (i δ / 2)`. -/
noncomputable def rotCircleMat (α β : ℝ) (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((z : ℂ).re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * ((z : ℂ).im : ℂ)) •
      TauCeti.pauli ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α]

private lemma rotCircleMat_exp (α β η : ℝ) :
    rotCircleMat α β (Circle.exp η) = rotMat α β (2 * η) := by
  have hexp : (Circle.exp η : ℂ) = (Real.cos η : ℂ) + (Real.sin η : ℂ) * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (Circle.exp η : ℂ).re = Real.cos η := by
    rw [hexp]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero]
    ring
  have him : (Circle.exp η : ℂ).im = Real.sin η := by
    rw [hexp]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_one, zero_mul, add_zero, zero_add]
  rw [rotCircleMat, rotMat_eq_pauli, show (2 * η) / 2 = η by ring, hre, him]

/-- Every matrix `rotCircleMat α β z` belongs to `SU(2)`. -/
theorem rotCircleMat_mem_SU2 (α β : ℝ) (z : Circle) :
    rotCircleMat α β z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨η, rfl⟩ := Circle.exp_surjective z
  rw [rotCircleMat_exp]
  exact rotMat_mem_SU2 α β (2 * η)

/-- Continuous monoid homomorphism embedding `Circle` into `TauCeti.SU2` as the fixed-axis
rotation subgroup with axis angles `(α, β)` via `exp (i δ / 2) ↦ rotSU2 α β δ`. -/
noncomputable def rotCircleHom (α β : ℝ) : Circle →* TauCeti.SU2 where
  toFun z := ⟨rotCircleMat α β z, rotCircleMat_mem_SU2 α β z⟩
  map_one' := by
    apply Subtype.ext
    simp [← Circle.exp_zero, rotCircleMat_exp]
  map_mul' z w := by
    obtain ⟨η₁, rfl⟩ := Circle.exp_surjective z
    obtain ⟨η₂, rfl⟩ := Circle.exp_surjective w
    apply Subtype.ext
    rw [← Circle.exp_add, Submonoid.coe_mul]
    simp only [rotCircleMat_exp, rotMat_mul]
    ring_nf

@[simp]
theorem rotCircleHom_exp (α β η : ℝ) :
    rotCircleHom α β (Circle.exp η) = rotSU2 α β (2 * η) :=
  Subtype.ext (rotCircleMat_exp α β η)

/-- Evaluating `rotCircleHom α β` at `Circle.exp (δ / 2)` yields `rotSU2 α β δ`. -/
theorem rotCircleHom_exp_half (α β δ : ℝ) :
    rotCircleHom α β (Circle.exp (δ / 2)) = rotSU2 α β δ := by
  simp [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Continuity of `rotCircleHom α β`. -/
theorem continuous_rotCircleHom (α β : ℝ) : Continuous (rotCircleHom α β) := by
  refine continuous_induced_rng.mpr ?_
  have hre : Continuous fun z : Circle => ((z : ℂ).re : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp continuous_subtype_val)
  have him : Continuous fun z : Circle => Complex.I * ((z : ℂ).im : ℂ) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_im.comp continuous_subtype_val))
  exact (hre.smul continuous_const).sub
    (him.smul (continuous_const (y := TauCeti.pauli
      ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α])))

/-- Injectivity of `rotCircleHom α β`. -/
theorem injective_rotCircleHom (α β : ℝ) : Function.Injective (rotCircleHom α β) := by
  intro z w h
  have hmat : rotCircleMat α β z = rotCircleMat α β w := congrArg Subtype.val h
  have htr : (rotCircleMat α β z).trace = (rotCircleMat α β w).trace :=
    congrArg Matrix.trace hmat
  have htr_val (u : Circle) : (rotCircleMat α β u).trace = 2 * ((u : ℂ).re : ℂ) := by
    simp [rotCircleMat, Matrix.trace_sub, Matrix.trace_smul, TauCeti.trace_pauli, mul_comm]
  rw [htr_val z, htr_val w] at htr
  have hre : (z : ℂ).re = (w : ℂ).re :=
    Complex.ofReal_injective (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) htr)
  have hpauli_sq :
      TauCeti.pauli (unitAxisVec α β) * TauCeti.pauli (unitAxisVec α β) = 1 := by
    rw [TauCeti.pauli_mul_self, unitAxisVec_dot_self, Complex.ofReal_one, one_smul]
  have htr_p :
      (TauCeti.pauli (unitAxisVec α β) * rotCircleMat α β z).trace =
        (TauCeti.pauli (unitAxisVec α β) * rotCircleMat α β w).trace :=
    congrArg (fun M => (TauCeti.pauli (unitAxisVec α β) * M).trace) hmat
  have htr_p_val (u : Circle) :
      (TauCeti.pauli (unitAxisVec α β) * rotCircleMat α β u).trace =
        -2 * Complex.I * ((u : ℂ).im : ℂ) := by
    change (TauCeti.pauli (unitAxisVec α β) * (((u : ℂ).re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (Complex.I * ((u : ℂ).im : ℂ)) • TauCeti.pauli (unitAxisVec α β))).trace = _
    rw [mul_sub, mul_smul_comm, mul_one, mul_smul_comm, hpauli_sq,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, TauCeti.trace_pauli,
      Matrix.trace_one, Fintype.card_fin]
    simp; ring
  rw [htr_p_val z, htr_p_val w] at htr_p
  have him : (z : ℂ).im = (w : ℂ).im :=
    Complex.ofReal_injective
      (mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero) htr_p)
  exact Circle.ext (Complex.ext hre him)

/-- The fixed-axis rotation subgroup `{rotSU2 α β δ | δ ∈ ℝ}` inside `TauCeti.SU2`. -/
noncomputable def fixedAxisSubgroup (α β : ℝ) : Subgroup TauCeti.SU2 :=
  (rotCircleHom α β).range

theorem rotSU2_mem_fixedAxisSubgroup (α β δ : ℝ) :
    rotSU2 α β δ ∈ fixedAxisSubgroup α β :=
  ⟨Circle.exp (δ / 2), rotCircleHom_exp_half α β δ⟩

/-- Topological group isomorphism between `Circle` and `fixedAxisSubgroup α β`. -/
noncomputable def fixedAxisEquiv (α β : ℝ) : Circle ≃ₜ* fixedAxisSubgroup α β where
  __ := MonoidHom.ofInjective (injective_rotCircleHom α β)
  continuous_toFun := (continuous_rotCircleHom α β).subtype_mk _
  continuous_invFun :=
    (Continuous.homeoOfEquivCompactToT2
      (f := (MonoidHom.ofInjective (injective_rotCircleHom α β)).toEquiv)
      ((continuous_rotCircleHom α β).subtype_mk _)).continuous_invFun

instance (α β : ℝ) : CompactSpace (fixedAxisSubgroup α β) :=
  (fixedAxisEquiv α β).toHomeomorph.compactSpace

instance (α β : ℝ) : IsMulCommutative (fixedAxisSubgroup α β) :=
  .of_setLike_mul_comm <| by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]

private lemma denseRange_homeomorph_comp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (f : Z → X) :
    DenseRange (e ∘ f) ↔ DenseRange f :=
  ⟨fun h => by
      simpa [Function.comp_def] using e.symm.surjective.denseRange.comp h e.symm.continuous,
    fun h => e.surjective.denseRange.comp h e.continuous⟩

/-- Left rotation by `rotSU2 α β δ` on `fixedAxisSubgroup α β` is ergodic with respect to its
normalized Haar probability measure if and only if `δ / π` is irrational. -/
theorem ergodic_fixedAxisSubgroup_iff (α β δ : ℝ) :
    Ergodic ((⟨rotSU2 α β δ, rotSU2_mem_fixedAxisSubgroup α β δ⟩ : fixedAxisSubgroup α β) * ·)
        (MeasureTheory.Measure.haarProbMeasure (fixedAxisSubgroup α β)) ↔
      Irrational (δ / Real.pi) := by
  have : SecondCountableTopology (fixedAxisSubgroup α β) :=
    (fixedAxisEquiv α β).symm.toHomeomorph.isEmbedding.secondCountableTopology
  let g : fixedAxisSubgroup α β := ⟨rotSU2 α β δ, rotSU2_mem_fixedAxisSubgroup α β δ⟩
  rw [compactGroup_ergodic_leftMul_iff_denseRange g]
  have hg_eq : fixedAxisEquiv α β (Circle.exp (δ / 2)) = g :=
    Subtype.ext (rotCircleHom_exp_half α β δ)
  have hdense_iff :
      DenseRange (fun n : ℤ => g ^ n) ↔
        DenseRange (fun n : ℤ => (Circle.exp (δ / 2)) ^ n) := by
    rw [← hg_eq]
    have heq :
        (fun n : ℤ => fixedAxisEquiv α β (Circle.exp (δ / 2)) ^ n) =
          fixedAxisEquiv α β ∘ fun n : ℤ => (Circle.exp (δ / 2)) ^ n := by
      ext n; simp [map_zpow]
    rw [heq]
    exact denseRange_homeomorph_comp (fixedAxisEquiv α β).toHomeomorph _
  rw [hdense_iff]
  let _ : Fact (0 < (2 * Real.pi)) := ⟨by positivity⟩
  have hcircle :
      (fun n : ℤ => (Circle.exp (δ / 2)) ^ n) =
        (AddCircle.homeomorphCircle (mul_ne_zero two_ne_zero Real.pi_ne_zero)) ∘
          (fun n : ℤ => n • ((δ / 2 : ℝ) : AddCircle (2 * Real.pi))) := by
    ext n
    simp only [Function.comp_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zsmul,
      AddCircle.toCircle_apply_mk, div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_mul]
  rw [hcircle,
    denseRange_homeomorph_comp
      (AddCircle.homeomorphCircle (mul_ne_zero two_ne_zero Real.pi_ne_zero)) _,
    AddCircle.denseRange_zsmul_coe_iff]
  have hdiv : (δ / 2) / (2 * Real.pi) = ((1 / 4 : ℚ) : ℝ) * (δ / Real.pi) := by
    push_cast; ring
  rw [hdiv]
  exact ⟨fun h => (irrational_ratCast_mul_iff.mp h).2,
    fun h => irrational_ratCast_mul_iff.mpr ⟨by norm_num, h⟩⟩

/-- The asymptotic pumping rate `p_∞(Θ, Φ) = (1 / 2) * sin(Θ / 2)^2 / (1 - cos(Θ / 2)^2 * cos Φ^2)`.
-/
noncomputable def pInf (Θ Φ : ℝ) : ℝ :=
  (1 / 2) * (Real.sin (Θ / 2) ^ 2 / (1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2))

/-- Unfolding lemma for `pInf`. -/
theorem pInf_def (Θ Φ : ℝ) :
    pInf Θ Φ =
      (1 / 2) * (Real.sin (Θ / 2) ^ 2 / (1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2)) := rfl

private lemma one_sub_cos_sq_mul_cos_sq_ge_sin_sq (Θ Φ : ℝ) :
    Real.sin (Θ / 2) ^ 2 ≤ 1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 := by
  have hcos : Real.cos Φ ^ 2 ≤ 1 := Real.cos_sq_le_one Φ
  have hmul : Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 ≤ Real.cos (Θ / 2) ^ 2 := by
    nlinarith [sq_nonneg (Real.cos (Θ / 2))]
  linarith [Real.sin_sq_add_cos_sq (Θ / 2)]

/-- `pInf Θ Φ` is always nonnegative. -/
theorem pInf_nonneg (Θ Φ : ℝ) : 0 ≤ pInf Θ Φ := by
  rw [pInf]
  have hden : 0 ≤ 1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 :=
    (sq_nonneg (Real.sin (Θ / 2))).trans (one_sub_cos_sq_mul_cos_sq_ge_sin_sq Θ Φ)
  positivity

/-- `pInf Θ Φ` satisfies the upper bound `pInf Θ Φ ≤ 1 / 2`. -/
theorem pInf_le_half (Θ Φ : ℝ) : pInf Θ Φ ≤ 1 / 2 := by
  rw [pInf]
  have hle := one_sub_cos_sq_mul_cos_sq_ge_sin_sq Θ Φ
  by_cases hden : 1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 = 0
  · rw [hden, div_zero, mul_zero]; norm_num
  · have hpos : 0 < 1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 :=
      lt_of_le_of_ne ((sq_nonneg _).trans hle) (Ne.symm hden)
    linarith [(div_le_one hpos).mpr hle]

/-- `pInf` is even in `Θ`. -/
theorem pInf_neg_theta (Θ Φ : ℝ) : pInf (-Θ) Φ = pInf Θ Φ := by
  simp [pInf, neg_div, Real.sin_neg, Real.cos_neg]

/-- `pInf` is `π`-periodic in `Φ`. -/
theorem pInf_add_pi (Θ Φ : ℝ) : pInf Θ (Φ + Real.pi) = pInf Θ Φ := by
  simp [pInf, Real.cos_add_pi]

/-- `pInf` is `2π`-periodic in `Θ`. -/
theorem pInf_add_two_pi (Θ Φ : ℝ) : pInf (Θ + 2 * Real.pi) Φ = pInf Θ Φ := by
  have hdiv : (Θ + 2 * Real.pi) / 2 = Θ / 2 + Real.pi := by ring
  simp [pInf, hdiv, Real.sin_add_pi, Real.cos_add_pi]

/-- At `Θ = 0`, `pInf 0 Φ = 0`. -/
@[simp]
theorem pInf_zero_left (Φ : ℝ) : pInf 0 Φ = 0 := by simp [pInf]

/-- At `Θ = π`, `pInf Real.pi Φ = 1 / 2`. -/
@[simp]
theorem pInf_pi_left (Φ : ℝ) : pInf Real.pi Φ = 1 / 2 := by
  simp [pInf, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- At `Φ = π / 2`, `pInf Θ (Real.pi / 2) = (1 / 2) * Real.sin (Θ / 2) ^ 2`. -/
@[simp]
theorem pInf_pi_div_two_right (Θ : ℝ) :
    pInf Θ (Real.pi / 2) = (1 / 2) * Real.sin (Θ / 2) ^ 2 := by
  simp [pInf, Real.cos_pi_div_two]

/-- Exact trigonometric formula for the `j`-cycle excited-state probability whenever
`1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 ≠ 0`:
`‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2 = pInf Θ Φ * (1 - Real.cos (j * axisDelta Θ Φ))`. -/
theorem normSq_evolOpMat_pow_one_zero_eq_pInf_mul {Θ Φ : ℝ}
    (hden : 1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 ≠ 0) (Ω : ℝ) (j : ℕ) :
    ‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2 = pInf Θ Φ * (1 - Real.cos (j * axisDelta Θ Φ)) := by
  cases j with
  | zero => simp
  | succ m =>
    let ψ : ℝ := axisDelta Θ Φ / 2
    have hψ_cos : Real.cos ψ = Real.cos (Θ / 2) * Real.cos Φ := cos_axisDelta_div_two Θ Φ
    have hψ_sin_sq : Real.sin ψ ^ 2 = 1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 := by
      rw [Real.sin_sq, hψ_cos, mul_pow]
    have hψ_sin_ne : Real.sin ψ ≠ 0 := fun hs =>
      hden (by rw [← hψ_sin_sq, hs, zero_pow two_ne_zero])
    have hlam : tildeLambda Θ Φ = 2 * Complex.I * (Real.cos (Real.pi - ψ) : ℂ) := by
      rw [tildeLambda_def, Real.cos_pi_sub, hψ_cos]; push_cast; ring
    have hF :
        ‖(Polynomial.fibonacciPoly ℂ (m + 1)).eval (tildeLambda Θ Φ)‖ =
          ‖(Polynomial.Chebyshev.U ℝ m).eval (Real.cos (Real.pi - ψ))‖ := by
      rw [hlam, Polynomial.eval_fibonacciPoly_succ_two_mul_I_mul, norm_mul, norm_pow,
        Complex.norm_I, one_pow, one_mul,
        ← Polynomial.Chebyshev.map_U (R := ℝ) (R' := ℂ) Complex.ofRealHom]
      change ‖(Polynomial.map Complex.ofRealHom (Polynomial.Chebyshev.U ℝ ↑m)).eval
        (Complex.ofRealHom (Real.cos (Real.pi - ψ)))‖ = _
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
      exact Complex.norm_real _
    have hcheb :
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (Real.pi - ψ)) *
          Real.sin (Real.pi - ψ) = Real.sin (((m + 1 : ℕ) : ℝ) * (Real.pi - ψ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using Polynomial.Chebyshev.U_real_cos (Real.pi - ψ) m
    have hsin_mul_sub :
        Real.sin (((m + 1 : ℕ) : ℝ) * (Real.pi - ψ)) ^ 2 =
          Real.sin (((m + 1 : ℕ) : ℝ) * ψ) ^ 2 := by
      have harg : ((m + 1 : ℕ) : ℝ) * (Real.pi - ψ) =
          ((m + 1 : ℕ) : ℝ) * Real.pi - ((m + 1 : ℕ) : ℝ) * ψ := by ring
      rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      simp only [zero_mul, zero_sub, neg_sq, mul_pow, ← pow_mul, mul_comm (m + 1) 2]
      rw [pow_mul]; norm_num
    have hU_sq :
        ((Polynomial.Chebyshev.U ℝ m).eval (Real.cos (Real.pi - ψ))) ^ 2 =
          Real.sin (((m + 1 : ℕ) : ℝ) * ψ) ^ 2 / Real.sin ψ ^ 2 := by
      rw [Real.sin_pi_sub] at hcheb
      refine eq_div_of_mul_eq (pow_ne_zero 2 hψ_sin_ne) ?_
      calc
        ((Polynomial.Chebyshev.U ℝ m).eval (Real.cos (Real.pi - ψ))) ^ 2 * Real.sin ψ ^ 2
          = ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos (Real.pi - ψ)) *
              Real.sin ψ) ^ 2 := by ring
        _ = Real.sin (((m + 1 : ℕ) : ℝ) * (Real.pi - ψ)) ^ 2 := by rw [hcheb]
        _ = Real.sin (((m + 1 : ℕ) : ℝ) * ψ) ^ 2 := hsin_mul_sub
    have hsin_half :
        Real.sin (((m + 1 : ℕ) : ℝ) * ψ) ^ 2 =
          (1 - Real.cos (((m + 1 : ℕ) : ℝ) * axisDelta Θ Φ)) / 2 := by
      rw [Real.sin_sq_eq_half_sub, show 2 * (((m + 1 : ℕ) : ℝ) * ψ) =
        ((m + 1 : ℕ) : ℝ) * axisDelta Θ Φ by dsimp only [ψ]; ring]
      ring
    rw [normSq_evolOpMat_pow_one_zero, hF, Real.norm_eq_abs, sq_abs, hU_sq, hsin_half,
      hψ_sin_sq, pInf]
    ring

private lemma geom_sum_Icc_one_mul (z : ℂ) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, z ^ j) * (z - 1) = z * (z ^ n - 1) := by
  have hIcc : ∑ j ∈ Finset.Icc 1 n, z ^ j = z * ∑ k ∈ Finset.range n, z ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      nth_rw 1 [show j = 1 + (j - 1) by omega, pow_add, pow_one]
  rw [hIcc, mul_assoc, geom_sum_mul]

private lemma sum_Icc_cos_re (θ : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, (Complex.exp (Complex.I * θ)) ^ j).re =
      ∑ j ∈ Finset.Icc 1 n, Real.cos (j * θ) := by
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow : (Complex.exp (Complex.I * θ)) ^ j = Complex.exp (((j * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero]
  ring

private lemma cesaro_cos_tendsto_zero {θ : ℝ} (hz : Complex.exp (Complex.I * θ) ≠ 1) :
    Filter.Tendsto
      (fun n : ℕ => (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, Real.cos (j * θ))
      Filter.atTop (𝓝 0) := by
  let z : ℂ := Complex.exp (Complex.I * θ)
  have hznorm : ‖z‖ = 1 := by
    simp only [z, mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
  have hbound : ∀ n : ℕ, |∑ j ∈ Finset.Icc 1 n, Real.cos (j * θ)| ≤ 2 / ‖z - 1‖ := fun n => by
    let S : ℂ := ∑ j ∈ Finset.Icc 1 n, z ^ j
    have h1 : ‖S * (z - 1)‖ = ‖z * (z ^ n - 1)‖ := congrArg norm (geom_sum_Icc_one_mul z n)
    rw [norm_mul, norm_mul, hznorm, one_mul] at h1
    have hle2 : ‖z ^ n - 1‖ ≤ 2 := by
      have : ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      rw [norm_pow, hznorm, one_pow, norm_one] at this; linarith
    have hS_norm : ‖S‖ ≤ 2 / ‖z - 1‖ :=
      (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).mpr (h1 ▸ hle2)
    rw [← sum_Icc_cos_re θ n]
    exact (Complex.abs_re_le_norm S).trans hS_norm
  have hlim :
      Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ)) * (2 / ‖z - 1‖)) Filter.atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_one_div_atTop_nhds_zero_nat.mul_const (2 / ‖z - 1‖))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim.neg) hlim ?_ ?_
  · intro n
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hbound n)).1 (by positivity : (0 : ℝ) ≤ 1 / n)
    simpa [one_div] using h1
  · intro n
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hbound n)).2 (by positivity : (0 : ℝ) ≤ 1 / n)
    simpa [one_div] using h2

/-- **Asymptotic Cesàro pumping rate**: for every `(Θ, Ω, Φ) ∈ ℝ³`, the `n`-cycle averaged
pumping rate `pumpingRate n Θ Ω Φ` converges as `n → ∞` to `pInf Θ Φ`. -/
theorem pumpingRate_tendsto_pInf (Θ Ω Φ : ℝ) :
    Filter.Tendsto (fun n => pumpingRate n Θ Ω Φ) Filter.atTop (𝓝 (pInf Θ Φ)) := by
  by_cases hsin : Real.sin (Θ / 2) = 0
  · have hp : ∀ n, pumpingRate n Θ Ω Φ = 0 := fun n => by
      simp [pumpingRate_eq_sum_fibonacci, hsin]
    have hinf : pInf Θ Φ = 0 := by simp [pInf, hsin]
    simp [hp, hinf]
  · have hden_pos : 0 < 1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 :=
      lt_of_lt_of_le (sq_pos_iff.mpr hsin) (one_sub_cos_sq_mul_cos_sq_ge_sin_sq Θ Φ)
    have hden : 1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 ≠ 0 := hden_pos.ne'
    have heq :
        ∀ n : ℕ, 1 ≤ n →
          pumpingRate n Θ Ω Φ =
            pInf Θ Φ *
              (1 - (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, Real.cos (j * axisDelta Θ Φ)) := by
      intro n hn
      rw [pumpingRate]
      have hsum :
          ∑ j ∈ Finset.Icc 1 n, ‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2 =
            pInf Θ Φ * ((n : ℝ) - ∑ j ∈ Finset.Icc 1 n, Real.cos (j * axisDelta Θ Φ)) := by
        calc
          ∑ j ∈ Finset.Icc 1 n, ‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2
            = ∑ j ∈ Finset.Icc 1 n, pInf Θ Φ * (1 - Real.cos (j * axisDelta Θ Φ)) :=
              Finset.sum_congr rfl fun j _ => normSq_evolOpMat_pow_one_zero_eq_pInf_mul hden Ω j
          _ = pInf Θ Φ * ((n : ℝ) - ∑ j ∈ Finset.Icc 1 n, Real.cos (j * axisDelta Θ Φ)) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib]; simp
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hsum]; field_simp [hn0]; simp [mul_comm]
    have hz_ne : Complex.exp (Complex.I * (axisDelta Θ Φ : ℂ)) ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hreal : axisDelta Θ Φ = k * (2 * Real.pi) := by
        apply Complex.ofReal_injective
        apply mul_left_cancel₀ Complex.I_ne_zero
        calc
          Complex.I * (axisDelta Θ Φ : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = Complex.I * ((k * (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
      have hψ_cos_abs : |Real.cos (Θ / 2) * Real.cos Φ| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]
        nlinarith [sq (Real.cos (Θ / 2) * Real.cos Φ), hden_pos]
      have hlt_pi : 0 < axisDelta Θ Φ ∧ axisDelta Θ Φ < 2 * Real.pi := by
        have h1' := Real.arccos_pos.mpr (abs_lt.mp hψ_cos_abs).2
        have h2' := Real.arccos_lt_pi.mpr (abs_lt.mp hψ_cos_abs).1
        rw [axisDelta_def]; exact ⟨by linarith, by linarith⟩
      rw [hreal] at hlt_pi
      have hk1 : 0 < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < k)
      have hk2 : k < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
      omega
    have hprod :
        Filter.Tendsto
          (fun n : ℕ =>
            pInf Θ Φ * (1 - (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, Real.cos (j * axisDelta Θ Φ)))
          Filter.atTop (𝓝 (pInf Θ Φ)) := by
      simpa [sub_zero, mul_one] using
        (tendsto_const_nhds (x := pInf Θ Φ)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (cesaro_cos_tendsto_zero hz_ne))
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (heq n hn).symm

private lemma sum_Icc_cos_eq_zero_of_exp_pow_eq_one {θ : ℝ} {n : ℕ}
    (hz : Complex.exp (Complex.I * θ) ≠ 1) (hn : Complex.exp (Complex.I * θ) ^ n = 1) :
    ∑ j ∈ Finset.Icc 1 n, Real.cos (j * θ) = 0 := by
  have hmul := geom_sum_Icc_one_mul (Complex.exp (Complex.I * θ)) n
  rw [hn, sub_self, mul_zero] at hmul
  have hS : ∑ j ∈ Finset.Icc 1 n, Complex.exp (Complex.I * θ) ^ j = 0 :=
    (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hz)
  rw [← sum_Icc_cos_re θ n, hS, Complex.zero_re]

/-- Concrete order-2 stable point witness: at `(Θ, Ω, Φ) = (π / 2, 0, π / 2)` (stable of order
2), the even subsequence `n = 2 * m` satisfies `pumpingRate (2 * m) (π / 2) 0 (π / 2) = 1 / 4 =
pInf (π / 2) (π / 2)` for every `m ≥ 1`. -/
theorem pumpingRate_even_stable_pi_div_two {m : ℕ} (hm : 1 ≤ m) :
    pumpingRate (2 * m) (Real.pi / 2) 0 (Real.pi / 2) = 1 / 4 ∧
      pInf (Real.pi / 2) (Real.pi / 2) = 1 / 4 := by
  have hden : 1 - Real.cos ((Real.pi / 2) / 2) ^ 2 * Real.cos (Real.pi / 2) ^ 2 ≠ 0 := by
    simp [Real.cos_pi_div_two]
  have hsin : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hp : pInf (Real.pi / 2) (Real.pi / 2) = 1 / 4 := by
    rw [pInf, Real.cos_pi_div_two, show (Real.pi / 2) / 2 = Real.pi / 4 by ring, hsin]; norm_num
  refine ⟨?_, hp⟩
  have hdelta : axisDelta (Real.pi / 2) (Real.pi / 2) = Real.pi := by
    rw [axisDelta_def, Real.cos_pi_div_two, mul_zero, Real.arccos_zero]; ring
  have hz : Complex.exp (Complex.I * Real.pi) ≠ 1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]; norm_num
  have hzn : Complex.exp (Complex.I * Real.pi) ^ (2 * m) = 1 := by
    rw [mul_comm, Complex.exp_pi_mul_I, pow_mul]; norm_num
  have hcos_sum := sum_Icc_cos_eq_zero_of_exp_pow_eq_one hz hzn
  have hsum :
      ∑ j ∈ Finset.Icc 1 (2 * m), ‖((evolOpMat (Real.pi / 2) 0 (Real.pi / 2)) ^ j) 1 0‖ ^ 2 =
        (m : ℝ) * (1 / 2) := by
    calc
      ∑ j ∈ Finset.Icc 1 (2 * m), ‖((evolOpMat (Real.pi / 2) 0 (Real.pi / 2)) ^ j) 1 0‖ ^ 2
        = ∑ j ∈ Finset.Icc 1 (2 * m), (1 / 4 : ℝ) * (1 - Real.cos ((j : ℝ) * Real.pi)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [normSq_evolOpMat_pow_one_zero_eq_pInf_mul hden 0 j, hp, hdelta]
      _ = (1 / 4 : ℝ) * (((2 * m : ℕ) : ℝ) - 0) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcos_sum]; simp
      _ = (m : ℝ) * (1 / 2) := by push_cast; ring
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pumpingRate, hsum]; push_cast; field_simp [hm0]; norm_num

/-- Concrete order-3 stable point witness: at `(Θ, Ω, Φ) = (π / 2, 0, π / 4)` (where
`cos(Θ / 2) * cos Φ = 1 / 2 = cos(π / 3)`, so `F_3(tildeLambda) = 0`), the subsequence
`n = 3 * m` satisfies `pumpingRate (3 * m) (π / 2) 0 (π / 4) = 1 / 3 = pInf (π / 2) (π / 4)` for
every `m ≥ 1`. -/
theorem pumpingRate_mul_three_stable_pi_div_four {m : ℕ} (hm : 1 ≤ m) :
    ((evolOpMat (Real.pi / 2) 0 (Real.pi / 4)) ^ 3).IsDiag ∧
      pumpingRate (3 * m) (Real.pi / 2) 0 (Real.pi / 4) = 1 / 3 ∧
      pInf (Real.pi / 2) (Real.pi / 4) = 1 / 3 := by
  have hcos_prod : Real.cos ((Real.pi / 2) / 2) * Real.cos (Real.pi / 4) = 1 / 2 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, ← sq, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hlam : tildeLambda (Real.pi / 2) (Real.pi / 4) = -Complex.I := by
    rw [tildeLambda_def]
    calc
      -2 * Complex.I * (Real.cos ((Real.pi / 2) / 2) : ℂ) * (Real.cos (Real.pi / 4) : ℂ)
        = -2 * Complex.I * ((Real.cos ((Real.pi / 2) / 2) * Real.cos (Real.pi / 4) : ℝ) : ℂ) := by
          push_cast; ring
      _ = -Complex.I := by rw [hcos_prod]; push_cast; ring
  have hdiag : ((evolOpMat (Real.pi / 2) 0 (Real.pi / 4)) ^ 3).IsDiag := by
    rw [isDiag_evolOpMat_pow_iff]; left; rw [hlam, Polynomial.fibonacciPoly_three]; simp
  have hsin_sq : Real.sin ((Real.pi / 2) / 2) ^ 2 = 1 / 2 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hsq_cos : Real.cos ((Real.pi / 2) / 2) ^ 2 * Real.cos (Real.pi / 4) ^ 2 = 1 / 4 := by
    calc
      Real.cos ((Real.pi / 2) / 2) ^ 2 * Real.cos (Real.pi / 4) ^ 2
        = (Real.cos ((Real.pi / 2) / 2) * Real.cos (Real.pi / 4)) ^ 2 := by ring
      _ = 1 / 4 := by rw [hcos_prod]; norm_num
  have hden : 1 - Real.cos ((Real.pi / 2) / 2) ^ 2 * Real.cos (Real.pi / 4) ^ 2 ≠ 0 := by
    rw [hsq_cos]; norm_num
  have hp : pInf (Real.pi / 2) (Real.pi / 4) = 1 / 3 := by
    rw [pInf, hsin_sq, hsq_cos]; norm_num
  refine ⟨hdiag, ?_, hp⟩
  have hdelta : axisDelta (Real.pi / 2) (Real.pi / 4) = 2 * Real.pi / 3 := by
    have harc : Real.arccos (1 / 2) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    rw [axisDelta_def, hcos_prod, harc]; ring
  have hz : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, Complex.one_re] at hre
    have hcos2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    linarith
  have hzn : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) ^ (3 * m) = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : ((3 * m : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hcos_sum := sum_Icc_cos_eq_zero_of_exp_pow_eq_one hz hzn
  have hsum :
      ∑ j ∈ Finset.Icc 1 (3 * m), ‖((evolOpMat (Real.pi / 2) 0 (Real.pi / 4)) ^ j) 1 0‖ ^ 2 =
        (m : ℝ) := by
    calc
      ∑ j ∈ Finset.Icc 1 (3 * m), ‖((evolOpMat (Real.pi / 2) 0 (Real.pi / 4)) ^ j) 1 0‖ ^ 2
        = ∑ j ∈ Finset.Icc 1 (3 * m),
            (1 / 3 : ℝ) * (1 - Real.cos ((j : ℝ) * (2 * Real.pi / 3))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [normSq_evolOpMat_pow_one_zero_eq_pInf_mul hden 0 j, hp, hdelta]
      _ = (1 / 3 : ℝ) * (((3 * m : ℕ) : ℝ) - 0) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcos_sum]; simp
      _ = (m : ℝ) := by push_cast; ring
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pumpingRate, hsum]; push_cast; field_simp [hm0]

/-- **Kronecker–Weyl ergodic trajectory limit**: whenever `evolOpMat Θ Ω Φ = rotMat α β δ` and
`δ / π` is irrational, left translation on `AddCircle (2 * π)` is uniquely ergodic and the
Cesàro pumping rates converge via the trajectory integral to
`(1 / 2) * Real.sin α ^ 2 = pInf Θ Φ`. -/
theorem pumpingRate_tendsto_via_kroneckerWeyl {Θ Ω Φ α β δ : ℝ}
    (hrot : evolOpMat Θ Ω Φ = rotMat α β δ) (hirr : Irrational (δ / Real.pi)) :
    Filter.Tendsto (fun n => pumpingRate n Θ Ω Φ) Filter.atTop
        (𝓝 ((∫ η in (0 : ℝ)..(2 * Real.pi), (Real.sin α * Real.sin (η / 2)) ^ 2) /
          (2 * Real.pi))) ∧
      (∫ η in (0 : ℝ)..(2 * Real.pi), (Real.sin α * Real.sin (η / 2)) ^ 2) / (2 * Real.pi) =
        (1 / 2) * Real.sin α ^ 2 ∧
      (1 / 2) * Real.sin α ^ 2 = pInf Θ Φ := by
  let _ : Fact (0 < (2 * Real.pi)) := ⟨by positivity⟩
  let fRaw (η : ℝ) : ℝ := (Real.sin α * Real.sin (η / 2)) ^ 2
  have hf_per : Function.Periodic fRaw (2 * Real.pi) := fun η => by
    dsimp only [fRaw]
    rw [add_div, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
      Real.sin_add_pi, mul_neg, neg_sq]
  have hf_wd : ∀ a b : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * Real.pi)) a b →
      fRaw a = fRaw b := by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hab
    have hba : b = a + k • (2 * Real.pi) := by linarith [hk.symm]
    rw [hba]
    exact (hf_per.zsmul k a).symm
  have hf_cont : Continuous fRaw := by fun_prop
  let fCirc : C(AddCircle (2 * Real.pi), ℝ) :=
    ⟨Quotient.lift fRaw hf_wd, hf_cont.quotient_lift hf_wd⟩
  have hord : addOrderOf (δ : AddCircle (2 * Real.pi)) = 0 := by
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff,
      show δ / (2 * Real.pi) = ((1 / 2 : ℚ) : ℝ) * (δ / Real.pi) by push_cast; ring]
    exact irrational_ratCast_mul_iff.mpr ⟨by norm_num, hirr⟩
  have hpt := (AddCircle.tendstoUniformly_cesaro_add_left hord fCirc).tendsto_at
    (δ : AddCircle (2 * Real.pi))
  have hint_circ :
      ∫ x : AddCircle (2 * Real.pi), fCirc x ∂AddCircle.haarAddCircle =
        (∫ η in (0 : ℝ)..(2 * Real.pi), fRaw η) / (2 * Real.pi) := by
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 fCirc, zero_add]
    have hcongr :
        ∫ η in (0 : ℝ)..(2 * Real.pi), fCirc (η : AddCircle (2 * Real.pi)) =
          ∫ η in (0 : ℝ)..(2 * Real.pi), fRaw η :=
      intervalIntegral.integral_congr fun η _ => rfl
    rw [hcongr, inv_mul_eq_div]
  have hcesaro_eq :
      ∀ n : ℕ,
        pumpingRate n Θ Ω Φ =
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
            fCirc ((δ : AddCircle (2 * Real.pi)) + k • (δ : AddCircle (2 * Real.pi))) := by
    intro n
    rw [pumpingRate, one_div]; congr 1
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hj1 : j = 1 + (j - 1) := by omega
      have harg :
          (δ : AddCircle (2 * Real.pi)) + (j - 1) • (δ : AddCircle (2 * Real.pi)) =
            (((j : ℝ) * δ : ℝ) : AddCircle (2 * Real.pi)) := by
        have hk : (1 + (j - 1) : ℕ) • (δ : AddCircle (2 * Real.pi)) =
            (δ : AddCircle (2 * Real.pi)) + (j - 1) • (δ : AddCircle (2 * Real.pi)) := by
          rw [add_nsmul, one_nsmul]
        rw [← hk, ← hj1, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      rw [harg]
      change ‖((evolOpMat Θ Ω Φ) ^ j) 1 0‖ ^ 2 = fRaw ((j : ℝ) * δ)
      have hpow : (evolOpMat Θ Ω Φ) ^ j = rotMat α β ((j : ℝ) * δ) := by
        have hsu2 : (evolOp Θ Ω Φ) ^ j = rotSU2 α β ((j : ℝ) * δ) := by
          rw [← rotSU2_pow]; congr 1; exact Subtype.ext hrot
        exact congrArg Subtype.val hsu2
      rw [hpow, rotMat_apply]
      have hexp_norm : ‖Complex.exp (Complex.I * (β : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I β
      have hsin_eq : Complex.sin ((((j : ℝ) * δ : ℝ) : ℂ) / 2) =
          (Real.sin (((j : ℝ) * δ) / 2) : ℂ) := by
        rw [show ((((j : ℝ) * δ : ℝ) : ℂ) / 2) = ((((j : ℝ) * δ) / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sin]
      have hsin_α : Complex.sin (α : ℂ) = (Real.sin α : ℂ) := (Complex.ofReal_sin α).symm
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        hsin_eq, hsin_α, norm_mul, norm_neg, Complex.norm_I, one_mul, hexp_norm, mul_one,
        Complex.norm_real, Real.norm_eq_abs, fRaw, mul_pow, sq_abs]
      ring
  have htend_eq : Filter.Tendsto (fun n => pumpingRate n Θ Ω Φ) Filter.atTop
      (𝓝 ((∫ η in (0 : ℝ)..(2 * Real.pi), (Real.sin α * Real.sin (η / 2)) ^ 2) /
        (2 * Real.pi))) := by
    rw [← hint_circ]; exact hpt.congr fun n => (hcesaro_eq n).symm
  have htraj := trajectory_integral_eq α
  have hlim_eq :
      (∫ η in (0 : ℝ)..(2 * Real.pi), (Real.sin α * Real.sin (η / 2)) ^ 2) / (2 * Real.pi) =
        pInf Θ Φ :=
    tendsto_nhds_unique htend_eq (pumpingRate_tendsto_pInf Θ Ω Φ)
  exact ⟨htend_eq, htraj, htraj ▸ hlim_eq⟩

/-! ### 3. Phase-averaged geometric pumping `p_G` and the `1 / 2` ceiling -/

/-- Phase-averaged geometric pumping `p_G(Θ) = (1 / π) ∫_{-π/2}^{π/2} p_∞(Θ, Φ) dΦ`. -/
noncomputable def pGeom (Θ : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ Φ in (-Real.pi / 2)..(Real.pi / 2), pInf Θ Φ

/-- Unfolding lemma for `pGeom`. -/
theorem pGeom_def (Θ : ℝ) :
    pGeom Θ = (1 / Real.pi) * ∫ Φ in (-Real.pi / 2)..(Real.pi / 2), pInf Θ Φ := rfl

/-- At `Θ = 0`, `pGeom 0 = 0`. -/
@[simp]
theorem pGeom_zero : pGeom 0 = 0 := by simp [pGeom]

/-- At `Θ = π`, `pGeom Real.pi = 1 / 2`. -/
@[simp]
theorem pGeom_pi : pGeom Real.pi = 1 / 2 := by
  rw [pGeom]
  have hint : ∫ _Φ in (-Real.pi / 2)..(Real.pi / 2), pInf Real.pi _Φ = Real.pi / 2 := by
    simp only [pInf_pi_left, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hint]; field_simp [Real.pi_ne_zero]

/-- `pGeom` is even in `Θ`. -/
theorem pGeom_neg (Θ : ℝ) : pGeom (-Θ) = pGeom Θ := by simp only [pGeom, pInf_neg_theta]

/-- `pGeom` is `2π`-periodic in `Θ`. -/
theorem pGeom_add_two_pi (Θ : ℝ) : pGeom (Θ + 2 * Real.pi) = pGeom Θ := by
  simp only [pGeom, pInf_add_two_pi]

private lemma pGeom_eq_of_mem_Ioo {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 Real.pi) :
    pGeom Θ = (1 / 2) * Real.sin (Θ / 2) := by
  let s : ℝ := Real.sin (Θ / 2)
  let c : ℝ := Real.cos (Θ / 2)
  have hΘ_half : Θ / 2 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨half_pos hΘ.1, div_lt_div_of_pos_right hΘ.2 two_pos⟩
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hΘ_half.1
    (lt_trans hΘ_half.2 (half_lt_self Real.pi_pos))
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hΘ_half.1], hΘ_half.2⟩
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (Θ / 2)
  let g : ℝ → ℝ := fun Φ => s * Real.arctan (Real.tan Φ / s)
  let g' : ℝ → ℝ := fun Φ => s ^ 2 / (1 - c ^ 2 * Real.cos Φ ^ 2)
  have hden_pos : ∀ Φ : ℝ, 0 < 1 - c ^ 2 * Real.cos Φ ^ 2 := fun Φ => by
    have hcos : Real.cos Φ ^ 2 ≤ 1 := Real.cos_sq_le_one Φ
    nlinarith [sq_pos_iff.mpr hs.ne', sq_nonneg c]
  have hint_cont : Continuous g' :=
    continuous_const.div (continuous_const.sub (continuous_const.mul (Real.continuous_cos.pow 2)))
      fun Φ => (hden_pos Φ).ne'
  have hderiv : ∀ Φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2), HasDerivAt g (g' Φ) Φ := by
    intro Φ hΦ
    have hΦ' : Φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by simpa [neg_div] using hΦ
    have hcos_ne : Real.cos Φ ≠ 0 := (Real.cos_pos_of_mem_Ioo hΦ').ne'
    have hdiv : HasDerivAt (fun x => Real.tan x / s) ((1 / Real.cos Φ ^ 2) / s) Φ :=
      (Real.hasDerivAt_tan_of_mem_Ioo hΦ').div_const s
    have hmul := hdiv.arctan.const_mul s
    have hval : s * (1 / (1 + (Real.tan Φ / s) ^ 2) * ((1 / Real.cos Φ ^ 2) / s)) = g' Φ := by
      have hsc_tan : (1 + (Real.tan Φ / s) ^ 2) * (s ^ 2 * Real.cos Φ ^ 2) =
          1 - c ^ 2 * Real.cos Φ ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]
        have hsin_cos : Real.sin Φ ^ 2 + Real.cos Φ ^ 2 = 1 := Real.sin_sq_add_cos_sq Φ
        have h1 : (1 + (Real.sin Φ / Real.cos Φ / s) ^ 2) * (s ^ 2 * Real.cos Φ ^ 2) =
            s ^ 2 * Real.cos Φ ^ 2 + Real.sin Φ ^ 2 := by field_simp [hcos_ne, hs.ne']
        have h2 : (1 : ℝ) - c ^ 2 * Real.cos Φ ^ 2 =
            (1 - c ^ 2) * Real.cos Φ ^ 2 + (1 - Real.cos Φ ^ 2) := by ring
        rw [h1, h2, show (1 : ℝ) - c ^ 2 = s ^ 2 by linarith,
          show (1 : ℝ) - Real.cos Φ ^ 2 = Real.sin Φ ^ 2 by linarith]
      have hden_ne : 1 - c ^ 2 * Real.cos Φ ^ 2 ≠ 0 := (hden_pos Φ).ne'
      have h1plus_ne : 1 + (Real.tan Φ / s) ^ 2 ≠ 0 := by positivity
      calc
        s * (1 / (1 + (Real.tan Φ / s) ^ 2) * ((1 / Real.cos Φ ^ 2) / s))
          = s ^ 2 / ((1 + (Real.tan Φ / s) ^ 2) * (s ^ 2 * Real.cos Φ ^ 2)) := by
            field_simp [hs.ne', hcos_ne, h1plus_ne]
        _ = s ^ 2 / (1 - c ^ 2 * Real.cos Φ ^ 2) := by rw [hsc_tan]
    exact hmul.congr_deriv hval
  have htend_left : Filter.Tendsto g (𝓝[>] (-Real.pi / 2)) (𝓝 (s * (-(Real.pi / 2)))) := by
    have ht1 : Filter.Tendsto Real.tan (𝓝[>] (-Real.pi / 2)) Filter.atBot := by
      simpa [neg_div] using Real.tendsto_tan_neg_pi_div_two
    exact tendsto_const_nhds.mul ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (ht1.atBot_div_const hs))
  have htend_right : Filter.Tendsto g (𝓝[<] (Real.pi / 2)) (𝓝 (s * (Real.pi / 2))) :=
    tendsto_const_nhds.mul ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (Real.tendsto_tan_pi_div_two.atTop_div_const hs))
  have hint_g' : ∫ Φ in (-Real.pi / 2)..(Real.pi / 2), g' Φ = s * Real.pi := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (by linarith [Real.pi_pos]) hderiv (hint_cont.intervalIntegrable _ _)
      htend_left htend_right
    linarith
  have hint_eq : ∫ Φ in (-Real.pi / 2)..(Real.pi / 2), pInf Θ Φ = (1 / 2) * (s * Real.pi) := by
    rw [show (∫ Φ in (-Real.pi / 2)..(Real.pi / 2), pInf Θ Φ) =
        ∫ Φ in (-Real.pi / 2)..(Real.pi / 2), (1 / 2 : ℝ) * g' Φ from
      intervalIntegral.integral_congr fun Φ _ => rfl,
      intervalIntegral.integral_const_mul, hint_g']
  rw [pGeom, hint_eq]
  change (1 / Real.pi) * ((1 / 2) * (Real.sin (Θ / 2) * Real.pi)) = (1 / 2) * Real.sin (Θ / 2)
  field_simp [Real.pi_ne_zero]

/-- **Averaged geometric pumping formula**: for `Θ ∈ [0, π]`,
`pGeom Θ = (1 / 2) * Real.sin (Θ / 2)`. -/
theorem pGeom_eq_of_mem_Icc {Θ : ℝ} (hΘ : Θ ∈ Set.Icc 0 Real.pi) :
    pGeom Θ = (1 / 2) * Real.sin (Θ / 2) := by
  rcases eq_or_lt_of_le hΘ.1 with rfl | h0
  · simp
  · rcases eq_or_lt_of_le hΘ.2 with rfl | hpi
    · simp [Real.sin_pi_div_two]
    · exact pGeom_eq_of_mem_Ioo ⟨h0, hpi⟩

private lemma pGeom_periodic : Function.Periodic pGeom (2 * Real.pi) := pGeom_add_two_pi

/-- Closed formula for `pGeom Θ` across all real `Θ`: `pGeom Θ = (1 / 2) * |Real.sin (Θ / 2)|`. -/
theorem pGeom_eq (Θ : ℝ) : pGeom Θ = (1 / 2) * |Real.sin (Θ / 2)| := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊Θ / (2 * Real.pi)⌋
  let r : ℝ := Θ - (k : ℝ) * (2 * Real.pi)
  have hr0 : 0 ≤ r := by
    have hmul : (k : ℝ) * (2 * Real.pi) ≤ Θ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
    dsimp [r]; linarith
  have hr2pi : r < 2 * Real.pi := by
    have hmul : Θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    dsimp [r]; linarith
  have hp_eq : pGeom Θ = pGeom r := by
    have hΘ : Θ = r + k • (2 * Real.pi) := by dsimp [r]; rw [zsmul_eq_mul]; ring
    nth_rw 1 [hΘ]; exact pGeom_periodic.zsmul k r
  have hsin_eq : |Real.sin (Θ / 2)| = |Real.sin (r / 2)| := by
    have hdiv : Θ / 2 = r / 2 + (k : ℤ) * Real.pi := by dsimp [r]; ring
    rw [hdiv, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow,
      one_mul]
  rw [hp_eq, hsin_eq]
  by_cases hrpi : r ≤ Real.pi
  · rw [pGeom_eq_of_mem_Icc ⟨hr0, hrpi⟩,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
  · have hmem : 2 * Real.pi - r ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have hp_sym : pGeom r = pGeom (2 * Real.pi - r) := by
      rw [← pGeom_neg (2 * Real.pi - r), show -(2 * Real.pi - r) = r - 2 * Real.pi by ring]
      exact (pGeom_periodic.sub_eq r).symm
    have hsin_sym : Real.sin ((2 * Real.pi - r) / 2) = Real.sin (r / 2) := by
      rw [show (2 * Real.pi - r) / 2 = Real.pi - r / 2 by ring, Real.sin_pi_sub]
    rw [hp_sym, pGeom_eq_of_mem_Icc hmem, hsin_sym,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]

/-- `pGeom Θ` is always nonnegative. -/
theorem pGeom_nonneg (Θ : ℝ) : 0 ≤ pGeom Θ := by rw [pGeom_eq]; positivity

/-- **Geometric pumping ceiling**: `pGeom Θ ≤ 1 / 2` for every `Θ : ℝ`, attaining its maximum
`1 / 2` at `Θ = π`. -/
theorem pGeom_le_half (Θ : ℝ) : pGeom Θ ≤ 1 / 2 := by
  rw [pGeom_eq]; linarith [Real.abs_sin_le_one (Θ / 2)]

end Papers.arxiv_2107_05560
