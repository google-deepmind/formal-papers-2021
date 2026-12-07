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

public import Papers.arxiv_2107_05560.SpinModel

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Euler-Angle Parametrization, Axis-Angle Correspondence, and Trajectory Integral

This module formalizes the Euler-angle matrix parametrization `eulerMat` of `SU(2)`, the exact
Euler-angle and axis-angle realizations of the loop evolution operator `evolOpMat`, and the
trajectory average integral of Appendix C (`arXiv:2107.05560v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_05560.eulerMat`, `Papers.arxiv_2107_05560.eulerMat_apply`,
  `Papers.arxiv_2107_05560.eulerMat_eq_diag_mul_rotMat_mul_diag`,
  `Papers.arxiv_2107_05560.eulerMat_mem_SU2`, `Papers.arxiv_2107_05560.det_eulerMat`,
  `Papers.arxiv_2107_05560.eulerSU2`, `Papers.arxiv_2107_05560.evolOpMat_eq_eulerMat`,
  `Papers.arxiv_2107_05560.evolOpMat_ne_eulerMat_source`,
  `Papers.arxiv_2107_05560.axisAngle_of_rotMat_eq_eulerMat`: Euler-angle parametrization of
  `SU(2)` and exact bridge to `evolOpMat` and `rotMat`.
* `Papers.arxiv_2107_05560.axisAlpha`, `Papers.arxiv_2107_05560.axisBeta`,
  `Papers.arxiv_2107_05560.axisDelta`, `Papers.arxiv_2107_05560.cos_axisDelta_div_two`,
  `Papers.arxiv_2107_05560.sin_axisDelta_mul_cos_axisAlpha`,
  `Papers.arxiv_2107_05560.sin_axisDelta_mul_sin_axisAlpha`,
  `Papers.arxiv_2107_05560.evolOpMat_eq_rotMat`,
  `Papers.arxiv_2107_05560.exists_rotMat_eq_evolOpMat`: canonical fixed-axis representation of
  `evolOpMat`.
* `Papers.arxiv_2107_05560.trajectory_integral_eq`,
  `Papers.arxiv_2107_05560.trajectory_integral_ratio_eq`: constant-density integral over the
  spin-rotation circle.

## Source correspondence

Corresponds to `Ad_Pump_8.tex` (`arXiv:2107.05560`), Appendix C:
* Eq. (16): `eulerMat`, `eulerMat_mem_SU2`, `eulerSU2`.
* Eq. (17): `axisAngle_of_rotMat_eq_eulerMat`.
* Eq. (18) (repaired): `evolOpMat_eq_eulerMat`, `evolOpMat_ne_eulerMat_source`.
* Axis-angle reduction & Eq. (19): `axisAlpha`, `axisBeta`, `axisDelta`, `evolOpMat_eq_rotMat`,
  `exists_rotMat_eq_evolOpMat`, `trajectory_integral_eq`, `trajectory_integral_ratio_eq`.

## Formalization Notes

* In Eq. (18) of `Ad_Pump_8.tex` (Appendix C), the Euler-angle correspondence is written as
  `φ = 2 * Φ + Ω - π / 2`, `θ = Θ`, `ψ = -Ω + π / 2`, which produces
  `(eulerMat φ θ ψ) 0 1 = sin (Θ / 2) * exp (-i * (Ω + Φ))` instead of
  `(evolOpMat Θ Ω Φ) 0 1 = -sin (Θ / 2) * exp (-i * (Ω - Φ))` (witnessed by
  `evolOpMat_ne_eulerMat_source`). The exact identity proved in `evolOpMat_eq_eulerMat` is
  `evolOpMat Θ Ω Φ = eulerMat (Ω + π / 2) Θ (2 * Φ - Ω - π / 2)`.
-/

@[expose] public section

namespace Papers.arxiv_2107_05560

open Complex Matrix

/-- Euler-angle parametrization `R(φ, θ, ψ)` of `SU(2)` matrices. -/
noncomputable def eulerMat (φ θ ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Real.cos (θ / 2) * Complex.exp (-Complex.I * ((φ + ψ) / 2)),
     -Complex.I * Real.sin (θ / 2) * Complex.exp (Complex.I * ((ψ - φ) / 2));
     -Complex.I * Real.sin (θ / 2) * Complex.exp (Complex.I * ((φ - ψ) / 2)),
     Real.cos (θ / 2) * Complex.exp (Complex.I * ((φ + ψ) / 2))]

/-- Unfolding lemma for `eulerMat`. -/
theorem eulerMat_apply (φ θ ψ : ℝ) :
    eulerMat φ θ ψ =
      !![Real.cos (θ / 2) * Complex.exp (-Complex.I * ((φ + ψ) / 2)),
         -Complex.I * Real.sin (θ / 2) * Complex.exp (Complex.I * ((ψ - φ) / 2));
         -Complex.I * Real.sin (θ / 2) * Complex.exp (Complex.I * ((φ - ψ) / 2)),
         Real.cos (θ / 2) * Complex.exp (Complex.I * ((φ + ψ) / 2))] := rfl

/-- Factorization of `eulerMat φ θ ψ` as `diagPhaseMat (φ / 2) (φ / 2) * rotMat (π / 2) 0 θ *
diagPhaseMat (ψ / 2) (ψ / 2)`. -/
theorem eulerMat_eq_diag_mul_rotMat_mul_diag (φ θ ψ : ℝ) :
    eulerMat φ θ ψ =
      diagPhaseMat (φ / 2) (φ / 2) * rotMat (Real.pi / 2) 0 θ *
        diagPhaseMat (ψ / 2) (ψ / 2) := by
  have hexp1 : Complex.exp (-Complex.I * (((φ + ψ : ℝ) / 2 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((ψ / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (Complex.I * (((ψ - φ : ℝ) / 2 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((φ / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ψ / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp3 : Complex.exp (Complex.I * (((φ - ψ : ℝ) / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((ψ / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp4 : Complex.exp (Complex.I * (((φ + ψ : ℝ) / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ψ / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpi2c : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hpi2s : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hcosθ : Complex.cos ((θ : ℂ) / 2) = (Real.cos (θ / 2) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_cos]
  have hsinθ : Complex.sin ((θ : ℂ) / 2) = (Real.sin (θ / 2) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_sin]
  rw [eulerMat_apply, diagPhaseMat_apply, rotMat_apply, diagPhaseMat_apply,
    show (((φ : ℂ) + ψ) / 2) = (((φ + ψ : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    show (((ψ : ℂ) - φ) / 2) = (((ψ - φ : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    show (((φ : ℂ) - ψ) / 2) = (((φ - ψ : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    hexp1, hexp2, hexp3, hexp4, hpi2c, hpi2s, hcosθ, hsinθ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc, mul_left_comm, mul_comm]

/-- Every Euler-angle matrix `eulerMat φ θ ψ` lies in `SU(2)`. -/
theorem eulerMat_mem_SU2 (φ θ ψ : ℝ) :
    eulerMat φ θ ψ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [eulerMat_eq_diag_mul_rotMat_mul_diag]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (diagPhaseMat_mem_SU2 (φ / 2)) (rotMat_mem_SU2 (Real.pi / 2) 0 θ))
    (diagPhaseMat_mem_SU2 (ψ / 2))

/-- The determinant of `eulerMat φ θ ψ` equals `1`. -/
@[simp]
theorem det_eulerMat (φ θ ψ : ℝ) : (eulerMat φ θ ψ).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp (eulerMat_mem_SU2 φ θ ψ)).2

/-- Euler-angle matrix packaged as an element of `TauCeti.SU2`. -/
noncomputable def eulerSU2 (φ θ ψ : ℝ) : TauCeti.SU2 :=
  ⟨eulerMat φ θ ψ, eulerMat_mem_SU2 φ θ ψ⟩

/-- Unfolding lemma for `eulerSU2`. -/
theorem eulerSU2_def (φ θ ψ : ℝ) :
    eulerSU2 φ θ ψ = ⟨eulerMat φ θ ψ, eulerMat_mem_SU2 φ θ ψ⟩ := rfl

@[simp]
theorem coe_eulerSU2 (φ θ ψ : ℝ) :
    (eulerSU2 φ θ ψ : Matrix (Fin 2) (Fin 2) ℂ) = eulerMat φ θ ψ := rfl

/-- Exact Euler-angle identification of the loop evolution matrix `evolOpMat Θ Ω Φ`:
`evolOpMat Θ Ω Φ = eulerMat (Ω + π / 2) Θ (2 * Φ - Ω - π / 2)`. -/
theorem evolOpMat_eq_eulerMat (Θ Ω Φ : ℝ) :
    evolOpMat Θ Ω Φ = eulerMat (Ω + Real.pi / 2) Θ (2 * Φ - Ω - Real.pi / 2) := by
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_neg : Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi : ℂ) / 2) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hadd :
      (((Ω + Real.pi / 2 : ℝ) : ℂ) + ((2 * Φ - Ω - Real.pi / 2 : ℝ) : ℂ)) / 2 = (Φ : ℂ) := by
    push_cast; ring
  have hsub1 :
      Complex.I * ((((2 * Φ - Ω - Real.pi / 2 : ℝ) : ℂ) - ((Ω + Real.pi / 2 : ℝ) : ℂ)) / 2) =
        -Complex.I * ((Ω : ℂ) - Φ) + -Complex.I * ((Real.pi : ℂ) / 2) := by
    push_cast; ring
  have hsub2 :
      Complex.I * ((((Ω + Real.pi / 2 : ℝ) : ℂ) - ((2 * Φ - Ω - Real.pi / 2 : ℝ) : ℂ)) / 2) =
        Complex.I * ((Ω : ℂ) - Φ) + Complex.I * ((Real.pi : ℂ) / 2) := by
    push_cast; ring
  rw [evolOpMat_apply, eulerMat_apply, hadd, hsub1, hsub2, Complex.exp_add, Complex.exp_add,
    hexp_neg, hexp_pos]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq]

/-- Counterexample showing that the Euler-angle assignment
`φ = 2 * Φ + Ω - π / 2, θ = Θ, ψ = -Ω + π / 2` does not match `evolOpMat` at
`Θ = π / 2, Φ = π / 4`. -/
theorem evolOpMat_ne_eulerMat_source (Ω : ℝ) :
    evolOpMat (Real.pi / 2) Ω (Real.pi / 4) ≠
      eulerMat (2 * (Real.pi / 4) + Ω - Real.pi / 2) (Real.pi / 2) (-Ω + Real.pi / 2) := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [evolOpMat_apply, eulerMat_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
  have hsin_ne : (Real.sin ((Real.pi / 2) / 2) : ℂ) ≠ 0 := by
    have hsin : (0 : ℝ) < Real.sin (Real.pi / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring]
    exact Complex.ofReal_ne_zero.mpr hsin.ne'
  have harg1 :
      -Complex.I * ((Ω : ℂ) - ((Real.pi / 4 : ℝ) : ℂ)) =
        -Complex.I * (Ω : ℂ) + Complex.I * ((Real.pi : ℂ) / 4) := by push_cast; ring
  have harg2 :
      Complex.I * (((((-Ω + Real.pi / 2 : ℝ) : ℂ) -
          ((2 * (Real.pi / 4) + Ω - Real.pi / 2 : ℝ) : ℂ)) / 2)) =
        -Complex.I * (Ω : ℂ) + Complex.I * ((Real.pi : ℂ) / 4) := by push_cast; ring
  rw [harg1, harg2, Complex.exp_add] at h01
  have hexp_ne :
      Complex.exp (-Complex.I * (Ω : ℂ)) * Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hcancel :
      (-(Real.sin ((Real.pi / 2) / 2) : ℂ)) =
        (-Complex.I) * (Real.sin ((Real.pi / 2) / 2) : ℂ) := by
    have h01' :
        (-(Real.sin ((Real.pi / 2) / 2) : ℂ)) *
            (Complex.exp (-Complex.I * (Ω : ℂ)) *
              Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) =
          ((-Complex.I) * (Real.sin ((Real.pi / 2) / 2) : ℂ)) *
            (Complex.exp (-Complex.I * (Ω : ℂ)) *
              Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))) := by
      simpa [mul_assoc] using h01
    exact mul_right_cancel₀ hexp_ne h01'
  have hneg1 : (-1 : ℂ) = -Complex.I :=
    mul_right_cancel₀ hsin_ne (by simpa using hcancel)
  have him := congrArg Complex.im hneg1
  simp at him

/-- Axis-angle vs Euler-angle correspondence: whenever `rotMat α β δ = eulerMat φ θ ψ`, the
angles satisfy the exact trigonometric relations linking `(α, β, δ)` and `(φ, θ, ψ)`. -/
theorem axisAngle_of_rotMat_eq_eulerMat {α β δ φ θ ψ : ℝ}
    (h : rotMat α β δ = eulerMat φ θ ψ) :
    Real.cos (δ / 2) = Real.cos (θ / 2) * Real.cos ((φ + ψ) / 2) ∧
      Real.sin (δ / 2) * Real.cos α = Real.cos (θ / 2) * Real.sin ((φ + ψ) / 2) ∧
      (1 - Real.cos (θ / 2) ^ 2 * Real.cos ((φ + ψ) / 2) ^ 2 ≠ 0 →
        Real.cos α ^ 2 =
          (Real.cos (θ / 2) ^ 2 * Real.sin ((φ + ψ) / 2) ^ 2) /
            (1 - Real.cos (θ / 2) ^ 2 * Real.cos ((φ + ψ) / 2) ^ 2)) ∧
      (Real.sin (θ / 2) ≠ 0 → ∃ n : ℤ, β = (φ - ψ) / 2 + n * Real.pi) := by
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  simp only [rotMat_apply, eulerMat_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h00 h10
  have hexp_split :
      Complex.exp (-Complex.I * (((φ : ℂ) + ψ) / 2)) =
        (Real.cos ((φ + ψ) / 2) : ℂ) - Complex.I * (Real.sin ((φ + ψ) / 2) : ℂ) := by
    rw [show -Complex.I * (((φ : ℂ) + ψ) / 2) = ((-((φ + ψ) / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hcosδ : Complex.cos ((δ : ℂ) / 2) = (Real.cos (δ / 2) : ℂ) := by
    rw [show (δ : ℂ) / 2 = ((δ / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
  have hsinδ : Complex.sin ((δ : ℂ) / 2) = (Real.sin (δ / 2) : ℂ) := by
    rw [show (δ : ℂ) / 2 = ((δ / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
  have hcosα : Complex.cos (α : ℂ) = (Real.cos α : ℂ) := (Complex.ofReal_cos α).symm
  have hsinα : Complex.sin (α : ℂ) = (Real.sin α : ℂ) := (Complex.ofReal_sin α).symm
  rw [hcosδ, hsinδ, hcosα, hexp_split] at h00
  have hre : Real.cos (δ / 2) = Real.cos (θ / 2) * Real.cos ((φ + ψ) / 2) := by
    have h00re := congrArg Complex.re h00
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul] at h00re
    exact h00re
  have him : Real.sin (δ / 2) * Real.cos α = Real.cos (θ / 2) * Real.sin ((φ + ψ) / 2) := by
    have h00im := congrArg Complex.im h00
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, add_zero, one_mul, zero_mul, zero_sub] at h00im
    linarith
  refine ⟨hre, him, ?_, ?_⟩
  · intro hden
    have hsin_sq :
        Real.sin (δ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 * Real.cos ((φ + ψ) / 2) ^ 2 := by
      rw [Real.sin_sq, hre, mul_pow]
    have hmul_sq :
        Real.sin (δ / 2) ^ 2 * Real.cos α ^ 2 =
          Real.cos (θ / 2) ^ 2 * Real.sin ((φ + ψ) / 2) ^ 2 := by
      calc
        Real.sin (δ / 2) ^ 2 * Real.cos α ^ 2 = (Real.sin (δ / 2) * Real.cos α) ^ 2 := by ring
        _ = (Real.cos (θ / 2) * Real.sin ((φ + ψ) / 2)) ^ 2 := by rw [him]
        _ = Real.cos (θ / 2) ^ 2 * Real.sin ((φ + ψ) / 2) ^ 2 := by ring
    rw [hsin_sq] at hmul_sq
    exact eq_div_of_mul_eq hden (by linarith)
  · intro hθ
    rw [hsinδ, hsinα] at h10
    have hcancel :
        ((Real.sin (δ / 2) * Real.sin α : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ)) =
          (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (((φ - ψ) / 2 : ℝ) : ℂ)) := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
      calc
        (-Complex.I : ℂ) *
            (((Real.sin (δ / 2) * Real.sin α : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ)))
          = -Complex.I * (Real.sin (δ / 2) : ℂ) * (Real.sin α : ℂ) *
              Complex.exp (Complex.I * (β : ℂ)) := by push_cast; ring
        _ = -Complex.I * (Real.sin (θ / 2) : ℂ) *
              Complex.exp (Complex.I * (((φ : ℂ) - ψ) / 2)) := h10
        _ = (-Complex.I : ℂ) *
              ((Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (((φ - ψ) / 2 : ℝ) : ℂ))) := by
            push_cast; ring
    have hnorm_eq : |Real.sin (δ / 2) * Real.sin α| = |Real.sin (θ / 2)| := by
      have hn := congrArg norm hcancel
      have he1 : ‖Complex.exp (Complex.I * (β : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I β
      have he2 : ‖Complex.exp (Complex.I * (((φ - ψ) / 2 : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I ((φ - ψ) / 2)
      simp only [norm_mul, he1, he2, mul_one, Complex.norm_real, Real.norm_eq_abs] at hn
      rw [abs_mul]; exact hn
    have hsin_c : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    rcases abs_eq_abs.mp hnorm_eq with hpos | hneg
    · rw [hpos] at hcancel
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hsin_c hcancel)
      refine ⟨2 * k, ?_⟩
      have hdiv : (β : ℂ) = (((φ - ψ) / 2 : ℝ) : ℂ) + ((2 * k : ℤ) : ℂ) * (Real.pi : ℂ) := by
        apply mul_left_cancel₀ Complex.I_ne_zero
        calc
          Complex.I * (β : ℂ) =
              Complex.I * (((φ - ψ) / 2 : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = Complex.I * ((((φ - ψ) / 2 : ℝ) : ℂ) + ((2 * k : ℤ) : ℂ) * (Real.pi : ℂ)) := by
              push_cast; ring
      exact_mod_cast hdiv
    · rw [hneg] at hcancel
      have hexp : Complex.exp (Complex.I * (β : ℂ)) =
          Complex.exp (Complex.I * (((φ - ψ) / 2 + Real.pi : ℝ) : ℂ)) := by
        apply mul_left_cancel₀ hsin_c
        calc
          (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (β : ℂ))
            = -((-(Real.sin (θ / 2) : ℂ)) * Complex.exp (Complex.I * (β : ℂ))) := by ring
          _ = -((Real.sin (θ / 2) : ℂ) *
                Complex.exp (Complex.I * (((φ - ψ) / 2 : ℝ) : ℂ))) := by
              rw [← Complex.ofReal_neg, ← hcancel]
          _ = (Real.sin (θ / 2) : ℂ) *
                Complex.exp (Complex.I * (((φ - ψ) / 2 + Real.pi : ℝ) : ℂ)) := by
              rw [Complex.ofReal_add, mul_add, Complex.exp_add,
                show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
                Complex.exp_pi_mul_I]
              ring
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      refine ⟨2 * k + 1, ?_⟩
      have hdiv :
          (β : ℂ) = (((φ - ψ) / 2 : ℝ) : ℂ) + ((2 * k + 1 : ℤ) : ℂ) * (Real.pi : ℂ) := by
        apply mul_left_cancel₀ Complex.I_ne_zero
        calc
          Complex.I * (β : ℂ)
            = Complex.I * (((φ - ψ) / 2 + Real.pi : ℝ) : ℂ) +
                (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = Complex.I *
                ((((φ - ψ) / 2 : ℝ) : ℂ) + ((2 * k + 1 : ℤ) : ℂ) * (Real.pi : ℂ)) := by
              push_cast; ring
      exact_mod_cast hdiv

/-- Canonical axis polar angle `α(Θ, Φ)` representing `evolOpMat Θ Ω Φ` as a fixed-axis
rotation. -/
noncomputable def axisAlpha (Θ Φ : ℝ) : ℝ :=
  Complex.arg (((Real.cos (Θ / 2) * Real.sin Φ : ℝ) : ℂ) + Complex.I * (Real.sin (Θ / 2) : ℂ))

/-- Unfolding lemma for `axisAlpha`. -/
theorem axisAlpha_def (Θ Φ : ℝ) :
    axisAlpha Θ Φ =
      Complex.arg
        (((Real.cos (Θ / 2) * Real.sin Φ : ℝ) : ℂ) + Complex.I * (Real.sin (Θ / 2) : ℂ)) :=
  rfl

/-- Canonical axis azimuthal angle `β(Ω, Φ)` representing `evolOpMat Θ Ω Φ` as a fixed-axis
rotation. -/
noncomputable def axisBeta (Ω Φ : ℝ) : ℝ :=
  Ω - Φ + Real.pi / 2

/-- Unfolding lemma for `axisBeta`. -/
theorem axisBeta_def (Ω Φ : ℝ) : axisBeta Ω Φ = Ω - Φ + Real.pi / 2 := rfl

/-- Canonical rotation angle `δ(Θ, Φ) = 2 arccos (cos (Θ / 2) cos Φ)` in `[0, 2π]`. -/
noncomputable def axisDelta (Θ Φ : ℝ) : ℝ :=
  2 * Real.arccos (Real.cos (Θ / 2) * Real.cos Φ)

/-- Unfolding lemma for `axisDelta`. -/
theorem axisDelta_def (Θ Φ : ℝ) :
    axisDelta Θ Φ = 2 * Real.arccos (Real.cos (Θ / 2) * Real.cos Φ) := rfl

private lemma abs_cos_half_mul_cos_le_one (Θ Φ : ℝ) :
    |Real.cos (Θ / 2) * Real.cos Φ| ≤ 1 := by
  rw [abs_mul]
  calc
    |Real.cos (Θ / 2)| * |Real.cos Φ| ≤ 1 * |Real.cos Φ| :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    _ = |Real.cos Φ| := one_mul _
    _ ≤ 1 := Real.abs_cos_le_one _

private lemma norm_axisVec (Θ Φ : ℝ) :
    ‖((Real.cos (Θ / 2) * Real.sin Φ : ℝ) : ℂ) + Complex.I * (Real.sin (Θ / 2) : ℂ)‖ =
      Real.sin (axisDelta Θ Φ / 2) := by
  have hdelta : axisDelta Θ Φ / 2 = Real.arccos (Real.cos (Θ / 2) * Real.cos Φ) := by
    simp [axisDelta]
  have hsin_eq :
      Real.sin (axisDelta Θ Φ / 2) = √(1 - (Real.cos (Θ / 2) * Real.cos Φ) ^ 2) := by
    rw [hdelta, Real.sin_arccos]
  have hsq :
      (Real.cos (Θ / 2) * Real.sin Φ) ^ 2 + Real.sin (Θ / 2) ^ 2 =
        1 - (Real.cos (Θ / 2) * Real.cos Φ) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq Φ
    have h2 := Real.sin_sq_add_cos_sq (Θ / 2)
    nlinarith [sq (Real.cos (Θ / 2)), sq (Real.cos Φ), sq (Real.sin Φ), sq (Real.sin (Θ / 2))]
  have hre :
      (((Real.cos (Θ / 2) * Real.sin Φ : ℝ) : ℂ) + Complex.I * (Real.sin (Θ / 2) : ℂ)).re =
        Real.cos (Θ / 2) * Real.sin Φ := by
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
  have him :
      (((Real.cos (Θ / 2) * Real.sin Φ : ℝ) : ℂ) + Complex.I * (Real.sin (Θ / 2) : ℂ)).im =
        Real.sin (Θ / 2) := by
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
  have hnorm_sq :
      ‖((Real.cos (Θ / 2) * Real.sin Φ : ℝ) : ℂ) + Complex.I * (Real.sin (Θ / 2) : ℂ)‖ ^ 2 =
        1 - (Real.cos (Θ / 2) * Real.cos Φ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq, hsq]
  rw [hsin_eq, ← Real.sqrt_sq (norm_nonneg _), hnorm_sq]

/-- `Real.cos (axisDelta Θ Φ / 2) = Real.cos (Θ / 2) * Real.cos Φ`. -/
theorem cos_axisDelta_div_two (Θ Φ : ℝ) :
    Real.cos (axisDelta Θ Φ / 2) = Real.cos (Θ / 2) * Real.cos Φ := by
  have hle := abs_le.mp (abs_cos_half_mul_cos_le_one Θ Φ)
  rw [axisDelta, show (2 * Real.arccos (Real.cos (Θ / 2) * Real.cos Φ)) / 2 =
    Real.arccos (Real.cos (Θ / 2) * Real.cos Φ) by ring]
  exact Real.cos_arccos hle.1 hle.2

/-- `Real.sin (axisDelta Θ Φ / 2) * Real.cos (axisAlpha Θ Φ) = Real.cos (Θ / 2) * Real.sin Φ`. -/
theorem sin_axisDelta_mul_cos_axisAlpha (Θ Φ : ℝ) :
    Real.sin (axisDelta Θ Φ / 2) * Real.cos (axisAlpha Θ Φ) = Real.cos (Θ / 2) * Real.sin Φ := by
  let z : ℂ := ((Real.cos (Θ / 2) * Real.sin Φ : ℝ) : ℂ) + Complex.I * (Real.sin (Θ / 2) : ℂ)
  have hre : z.re = Real.cos (Θ / 2) * Real.sin Φ := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
  have hn : Real.sin (axisDelta Θ Φ / 2) = ‖z‖ := (norm_axisVec Θ Φ).symm
  change Real.sin (axisDelta Θ Φ / 2) * Real.cos (Complex.arg z) = Real.cos (Θ / 2) * Real.sin Φ
  rw [hn]
  by_cases hz : z = 0
  · have hz0 : z.re = 0 := by rw [hz]; rfl
    rw [hz, norm_zero, zero_mul, ← hre, hz0]
  · rw [Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz), hre]

/-- `Real.sin (axisDelta Θ Φ / 2) * Real.sin (axisAlpha Θ Φ) = Real.sin (Θ / 2)`. -/
theorem sin_axisDelta_mul_sin_axisAlpha (Θ Φ : ℝ) :
    Real.sin (axisDelta Θ Φ / 2) * Real.sin (axisAlpha Θ Φ) = Real.sin (Θ / 2) := by
  let z : ℂ := ((Real.cos (Θ / 2) * Real.sin Φ : ℝ) : ℂ) + Complex.I * (Real.sin (Θ / 2) : ℂ)
  have him : z.im = Real.sin (Θ / 2) := by
    simp only [z, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
  have hn : Real.sin (axisDelta Θ Φ / 2) = ‖z‖ := (norm_axisVec Θ Φ).symm
  change Real.sin (axisDelta Θ Φ / 2) * Real.sin (Complex.arg z) = Real.sin (Θ / 2)
  rw [hn]
  by_cases hz : z = 0
  · have hz0 : z.im = 0 := by rw [hz]; rfl
    rw [hz, norm_zero, zero_mul, ← him, hz0]
  · rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz), him]

/-- Exact axis-angle realization of `evolOpMat Θ Ω Φ` for all `(Θ, Ω, Φ) ∈ ℝ³`:
`evolOpMat Θ Ω Φ = rotMat (axisAlpha Θ Φ) (axisBeta Ω Φ) (axisDelta Θ Φ)`. -/
theorem evolOpMat_eq_rotMat (Θ Ω Φ : ℝ) :
    evolOpMat Θ Ω Φ = rotMat (axisAlpha Θ Φ) (axisBeta Ω Φ) (axisDelta Θ Φ) := by
  have hcosδ : Complex.cos ((axisDelta Θ Φ : ℂ) / 2) = (Real.cos (Θ / 2) * Real.cos Φ : ℂ) := by
    rw [show (axisDelta Θ Φ : ℂ) / 2 = ((axisDelta Θ Φ / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, cos_axisDelta_div_two]
    push_cast; rfl
  have hsin_cos :
      Complex.sin ((axisDelta Θ Φ : ℂ) / 2) * Complex.cos (axisAlpha Θ Φ : ℂ) =
        ((Real.cos (Θ / 2) * Real.sin Φ : ℝ) : ℂ) := by
    rw [show (axisDelta Θ Φ : ℂ) / 2 = ((axisDelta Θ Φ / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_mul,
      sin_axisDelta_mul_cos_axisAlpha]
  have hsin_sin :
      Complex.sin ((axisDelta Θ Φ : ℂ) / 2) * Complex.sin (axisAlpha Θ Φ : ℂ) =
        (Real.sin (Θ / 2) : ℂ) := by
    rw [show (axisDelta Θ Φ : ℂ) / 2 = ((axisDelta Θ Φ / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.ofReal_mul,
      sin_axisDelta_mul_sin_axisAlpha]
  have hexp_beta_pos :
      Complex.exp (Complex.I * (axisBeta Ω Φ : ℂ)) =
        Complex.I * Complex.exp (Complex.I * ((Ω : ℂ) - Φ)) := by
    rw [axisBeta, Complex.ofReal_add, Complex.ofReal_sub, mul_add, Complex.exp_add,
      show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp; ring
  have hexp_beta_neg :
      Complex.exp (-Complex.I * (axisBeta Ω Φ : ℂ)) =
        -Complex.I * Complex.exp (-Complex.I * ((Ω : ℂ) - Φ)) := by
    rw [axisBeta, Complex.ofReal_add, Complex.ofReal_sub, mul_add, Complex.exp_add,
      show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp; ring
  have hexp_phi_neg :
      Complex.exp (-Complex.I * (Φ : ℂ)) = (Real.cos Φ : ℂ) - Complex.I * (Real.sin Φ : ℂ) := by
    rw [show -Complex.I * (Φ : ℂ) = ((-Φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp_phi_pos :
      Complex.exp (Complex.I * (Φ : ℂ)) = (Real.cos Φ : ℂ) + Complex.I * (Real.sin Φ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [evolOpMat_apply, rotMat_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  · rw [hexp_phi_neg, hcosδ, mul_assoc, hsin_cos]; push_cast; ring
  · rw [show -Complex.I * Complex.sin ((axisDelta Θ Φ : ℂ) / 2) * Complex.sin (axisAlpha Θ Φ : ℂ) =
      -Complex.I * (Complex.sin ((axisDelta Θ Φ : ℂ) / 2) * Complex.sin (axisAlpha Θ Φ : ℂ)) by
        ring, hsin_sin, hexp_beta_neg]
    ring_nf; simp [Complex.I_sq]
  · rw [show -Complex.I * Complex.sin ((axisDelta Θ Φ : ℂ) / 2) * Complex.sin (axisAlpha Θ Φ : ℂ) =
      -Complex.I * (Complex.sin ((axisDelta Θ Φ : ℂ) / 2) * Complex.sin (axisAlpha Θ Φ : ℂ)) by
        ring, hsin_sin, hexp_beta_pos]
    ring_nf; simp [Complex.I_sq]
  · rw [hexp_phi_pos, hcosδ, mul_assoc, hsin_cos]; push_cast; ring

/-- Existence of axis-angle parameters `(α, β, δ)` realizing `evolOpMat Θ Ω Φ = rotMat α β δ`
with the axis-angle identities linking `(α, β, δ)` and `(Θ, Ω, Φ)`. -/
theorem exists_rotMat_eq_evolOpMat (Θ Ω Φ : ℝ) :
    ∃ α β δ : ℝ,
      evolOpMat Θ Ω Φ = rotMat α β δ ∧
      Real.cos (δ / 2) = Real.cos (Θ / 2) * Real.cos Φ ∧
      Real.sin (δ / 2) * Real.cos α = Real.cos (Θ / 2) * Real.sin Φ ∧
      Real.sin (δ / 2) * Real.sin α = Real.sin (Θ / 2) ∧
      β = Ω - Φ + Real.pi / 2 ∧
      (1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 ≠ 0 →
        Real.cos α ^ 2 =
          (Real.cos (Θ / 2) ^ 2 * Real.sin Φ ^ 2) /
            (1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2) ∧
        (1 / 2) * Real.sin α ^ 2 =
          (1 / 2) * (Real.sin (Θ / 2) ^ 2 / (1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2))) := by
  refine ⟨axisAlpha Θ Φ, axisBeta Ω Φ, axisDelta Θ Φ, evolOpMat_eq_rotMat Θ Ω Φ,
    cos_axisDelta_div_two Θ Φ, sin_axisDelta_mul_cos_axisAlpha Θ Φ,
    sin_axisDelta_mul_sin_axisAlpha Θ Φ, rfl, ?_⟩
  intro hden
  have hsin_sq : Real.sin (axisDelta Θ Φ / 2) ^ 2 = 1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2 := by
    rw [Real.sin_sq, cos_axisDelta_div_two, mul_pow]
  have hcos_sq :
      Real.cos (axisAlpha Θ Φ) ^ 2 =
        (Real.cos (Θ / 2) ^ 2 * Real.sin Φ ^ 2) /
          (1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2) :=
    eq_div_of_mul_eq hden <| by
      rw [← hsin_sq, show Real.cos (axisAlpha Θ Φ) ^ 2 * Real.sin (axisDelta Θ Φ / 2) ^ 2 =
        (Real.sin (axisDelta Θ Φ / 2) * Real.cos (axisAlpha Θ Φ)) ^ 2 by ring,
        sin_axisDelta_mul_cos_axisAlpha]; ring
  have hsinα_sq :
      Real.sin (axisAlpha Θ Φ) ^ 2 =
        Real.sin (Θ / 2) ^ 2 / (1 - Real.cos (Θ / 2) ^ 2 * Real.cos Φ ^ 2) :=
    eq_div_of_mul_eq hden <| by
      rw [← hsin_sq, show Real.sin (axisAlpha Θ Φ) ^ 2 * Real.sin (axisDelta Θ Φ / 2) ^ 2 =
        (Real.sin (axisDelta Θ Φ / 2) * Real.sin (axisAlpha Θ Φ)) ^ 2 by ring,
        sin_axisDelta_mul_sin_axisAlpha]
  exact ⟨hcos_sq, congrArg ((1 / 2 : ℝ) * ·) hsinα_sq⟩

/-- Trajectory integral identity:
`(∫ η in 0..2π, (sin α * sin (η / 2)) ^ 2) / (2π) = (1 / 2) * sin α ^ 2`. -/
theorem trajectory_integral_eq (α : ℝ) :
    (∫ η in (0 : ℝ)..(2 * Real.pi), (Real.sin α * Real.sin (η / 2)) ^ 2) / (2 * Real.pi) =
      (1 / 2) * Real.sin α ^ 2 := by
  have hint_sin : ∫ η in (0 : ℝ)..(2 * Real.pi), Real.sin (η / 2) ^ 2 = Real.pi := by
    have hcomp := intervalIntegral.inv_mul_integral_comp_div
      (f := fun u : ℝ => Real.sin u ^ 2) (a := (0 : ℝ)) (b := 2 * Real.pi) (2 : ℝ)
    have hpi : ∫ u in (0 : ℝ)..Real.pi, Real.sin u ^ 2 = Real.pi / 2 := by simp
    have hsub : (2 : ℝ)⁻¹ * ∫ η in (0 : ℝ)..(2 * Real.pi), Real.sin (η / 2) ^ 2 =
        ∫ u in (0 : ℝ)..Real.pi, Real.sin u ^ 2 := by
      simpa [zero_div, mul_div_cancel_left₀ _ (two_ne_zero)] using hcomp
    linarith
  rw [show (∫ η in (0 : ℝ)..(2 * Real.pi), (Real.sin α * Real.sin (η / 2)) ^ 2) =
      ∫ η in (0 : ℝ)..(2 * Real.pi), Real.sin α ^ 2 * Real.sin (η / 2) ^ 2 from
    intervalIntegral.integral_congr fun η _ => by ring,
    intervalIntegral.integral_const_mul, hint_sin]
  field_simp [Real.pi_ne_zero]

/-- Constant-density ratio form of the trajectory integral: for any nonzero density `ρ`,
`(∫ η in 0..2π, (sin α * sin (η / 2)) ^ 2 * ρ) / (∫ η in 0..2π, ρ) = (1 / 2) * sin α ^ 2`. -/
theorem trajectory_integral_ratio_eq (α : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (∫ η in (0 : ℝ)..(2 * Real.pi), (Real.sin α * Real.sin (η / 2)) ^ 2 * ρ) /
        (∫ _η in (0 : ℝ)..(2 * Real.pi), ρ) =
      (1 / 2) * Real.sin α ^ 2 := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_div_mul_right _ _ hρ]
  exact trajectory_integral_eq α

end Papers.arxiv_2107_05560
