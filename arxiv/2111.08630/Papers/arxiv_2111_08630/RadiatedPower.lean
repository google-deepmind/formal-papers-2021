module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Multi-User Continuous-Aperture MIMO", arXiv:2111.08630
   (v1), https://arxiv.org/abs/2111.08630, DOI: https://doi.org/10.1109/JSAC.2023.3288244.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_08630.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Electromagnetic Propagation, Poynting Flux, and Radiated Power Bounds

This module establishes the time-harmonic and Helmholtz propagation properties of the
continuous-aperture MIMO electromagnetic model, the algebraic and norm properties of the
far-field transverse projection operator, the expectation identity for the radial Poynting flux
under unit-covariance symbols, and the solid-angle upper bounds relating physical radiated power
to the aperture pattern power budget under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_08630.monochromaticCurrent_periodic`, `electricField_combinedCurrent`,
  `planeWaveField`, `satisfiesHelmholtzAt_planeWave`: time periodicity of monochromatic
  currents, linearity of Green's electric field operator over multi-user currents, and
  transverse plane-wave solutions of the vector Helmholtz wave equation.
* `Papers.arxiv_2111_08630.isHermitian_transverseProj`, `transverseProj_mul_self`,
  `posSemidef_transverseProj`, `norm_matAct_transverseProj_le`,
  `frobenius_norm_sq_transverseProj`, `norm_sphericalDir`, `transverseProj_smul_pos`: algebraic,
  spectral, operator-norm, Frobenius-norm, and scale-invariance properties of the transverse
  dyadic projector and unit spherical directions.
* `Papers.arxiv_2111_08630.poyntingScalar`, `IsUnitCovarianceSymbols`,
  `expected_poyntingScalar_eq`: radial Poynting magnitude and its expectation decomposition
  under mutually uncorrelated unit-power transmitted symbols.
* `Papers.arxiv_2111_08630.radiatedPowerAtRadius`, `radiatedPower`,
  `radiatedPowerAtRadius_eq_radiatedPower`, `tendsto_radiatedPowerAtRadius`,
  `solidAngle_integral_sin`, `farFieldKernel_frobenius_integral_eq`,
  `radiatedPower_le_transmitPower`, `radiatedPower_le_of_isPowerFeasible`: far-field solid-angle
  radiation power, exact radius-independence for `r > 0`, solid-angle Frobenius kernel identity,
  and upper bounds in terms of the aperture pattern power constraint.

## Source correspondence

* `arXiv:2111.08630v3`, Section II, equations `\label{eqn:js}`,
  and Lemma 1.
* `arXiv:2111.08630v3`, Appendix A, equations `\label{eqn:Prad}`, and `\label{eqn:Prad_inequality}`.
-/

namespace Papers.arxiv_2111_08630

open MeasureTheory Complex Matrix
open scoped ComplexConjugate ENNReal ComplexOrder Matrix.Norms.Frobenius

public section

/-! ### Monochromatic Currents and Vector Helmholtz Solutions -/

/-- Time-harmonic monochromatic current density is periodic in time with period `1 / f` whenever
the carrier frequency `f` is nonzero. -/
theorem monochromaticCurrent_periodic (j : Space3 → FieldVec) {f : ℝ} (hf : f ≠ 0)
    (t : ℝ) (s : Space3) :
    monochromaticCurrent j f (t + 1 / f) s = monochromaticCurrent j f t s := by
  ext i
  rw [monochromaticCurrent_apply, monochromaticCurrent_apply]
  have hfreq : 2 * Real.pi * f * (t + 1 / f) = 2 * Real.pi * f * t + 2 * Real.pi := by
    have hft : f * (1 / f) = 1 := mul_one_div_cancel hf
    calc
      2 * Real.pi * f * (t + 1 / f) = 2 * Real.pi * f * t + 2 * Real.pi * (f * (1 / f)) := by
        ring
      _ = 2 * Real.pi * f * t + 2 * Real.pi := by rw [hft, mul_one]
  have hexp :
      Complex.exp (-Complex.I * ((2 * Real.pi * f * (t + 1 / f) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((2 * Real.pi * f * t : ℝ) : ℂ)) := by
    rw [hfreq, Complex.ofReal_add]
    have hsplit :
        -Complex.I * (((2 * Real.pi * f * t : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ)) =
          -Complex.I * ((2 * Real.pi * f * t : ℝ) : ℂ) - 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [hsplit, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I,
      inv_one, mul_one]
  simpa using congrArg (fun z : ℂ ↦ (z * j s i).re) hexp

/-- Linearity of the Green's electric field integral operator over a multi-user linear pattern
superposition when each individual user integrand is `μ`-integrable. -/
theorem electricField_combinedCurrent {K : ℕ} (μ : Measure Space3)
    (G : Space3 → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec)
    (x : Fin K → ℂ) (r : Space3)
    (hint : ∀ k : Fin K, Integrable (fun s ↦ matAct (G r s) (θ k s)) μ) :
    electricField μ G (combinedCurrent θ x) r =
      ∑ k : Fin K, x k • electricField μ G (θ k) r := by
  rw [electricField_def]
  have hlin :
      (fun s ↦ matAct (G r s) (combinedCurrent θ x s)) =
        fun s ↦ ∑ k : Fin K, x k • matAct (G r s) (θ k s) := by
    funext s
    rw [combinedCurrent_def, matAct_def, map_sum]
    simp [matAct_def]
  rw [hlin, integral_finsetSum Finset.univ
    (f := fun k s ↦ x k • matAct (G r s) (θ k s)) fun k _ ↦ (hint k).smul (x k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul, electricField_def]

/-- Monochromatic plane-wave electric field `e(r) = exp(i κᵀ r) e₀` with real wavevector `κ`
and constant complex polarization vector `e₀`. -/
noncomputable def planeWaveField (κ : Space3) (e₀ : FieldVec) (r : Space3) : FieldVec :=
  Complex.exp (Complex.I * ∑ i : Fin 3, (κ i : ℂ) * (r i : ℂ)) • e₀

lemma planeWaveField_def (κ : Space3) (e₀ : FieldVec) :
    planeWaveField κ e₀ =
      fun r ↦ Complex.exp (Complex.I * ∑ i : Fin 3, (κ i : ℂ) * (r i : ℂ)) • e₀ := by
  rfl

@[simp]
lemma planeWaveField_apply (κ : Space3) (e₀ : FieldVec) (r : Space3) :
    planeWaveField κ e₀ r =
      Complex.exp (Complex.I * ∑ i : Fin 3, (κ i : ℂ) * (r i : ℂ)) • e₀ := by
  rfl

private noncomputable def wavePhaseCLM (κ : Space3) : Space3 →L[ℝ] ℂ :=
  ∑ i : Fin 3,
    (ContinuousLinearMap.lsmul ℝ ℂ (Complex.I * (κ i : ℂ))).comp
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i))

private lemma wavePhaseCLM_apply (κ r : Space3) :
    wavePhaseCLM κ r = Complex.I * ∑ i : Fin 3, (κ i : ℂ) * (r i : ℂ) := by
  simp [wavePhaseCLM, Finset.mul_sum, mul_assoc]

private lemma hasFDerivAt_planeWaveField (κ : Space3) (v : FieldVec) (r : Space3) :
    HasFDerivAt (planeWaveField κ v)
      (((ContinuousLinearMap.lsmul ℝ ℂ (E := FieldVec)).flip v).comp
        (Complex.exp (wavePhaseCLM κ r) • wavePhaseCLM κ)) r := by
  have hphase :
      HasFDerivAt (fun s : Space3 ↦ Complex.exp (wavePhaseCLM κ s))
        (Complex.exp (wavePhaseCLM κ r) • wavePhaseCLM κ) r :=
    (wavePhaseCLM κ).hasFDerivAt.cexp
  have hfun :
      planeWaveField κ v =
        fun s : Space3 ↦
          ((ContinuousLinearMap.lsmul ℝ ℂ (E := FieldVec)).flip v)
            (Complex.exp (wavePhaseCLM κ s)) := by
    funext s
    simp [planeWaveField_apply, wavePhaseCLM_apply]
  rw [hfun]
  exact (((ContinuousLinearMap.lsmul ℝ ℂ (E := FieldVec)).flip v).hasFDerivAt.comp r hphase)

private noncomputable def waveCross (κ : Space3) (v : FieldVec) : FieldVec :=
  Complex.I • fieldVecMk
    ((κ 1 : ℂ) * v 2 - (κ 2 : ℂ) * v 1)
    ((κ 2 : ℂ) * v 0 - (κ 0 : ℂ) * v 2)
    ((κ 0 : ℂ) * v 1 - (κ 1 : ℂ) * v 0)

private lemma curlVec_planeWaveField (κ : Space3) (v : FieldVec) :
    curlVec (planeWaveField κ v) = planeWaveField κ (waveCross κ v) := by
  funext r
  rw [curlVec_def, (hasFDerivAt_planeWaveField κ v r).fderiv]
  ext j
  fin_cases j <;>
    · simp [waveCross, planeWaveField_apply, wavePhaseCLM_apply, Fin.sum_univ_three]
      ring

private lemma norm_sq_space3_eq_sum (κ : Space3) :
    ‖κ‖ ^ 2 = κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖κ i‖),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- At zero source current `j = 0`, the right-hand side of the vector Helmholtz equation
vanishes identically. -/
@[simp]
theorem helmholtzRHS_zero (κ₀ Z₀ : ℝ) (r : Space3) :
    helmholtzRHS κ₀ Z₀ 0 r = 0 := by
  rw [helmholtzRHS_def]
  simp

/-- A transverse plane wave `e(r) = exp(i κᵀ r) e₀` with `‖κ‖ = κ₀` and `κᵀ e₀ = 0` annihilates
the left-hand side of the homogeneous vector Helmholtz operator everywhere on `ℝ³`. -/
theorem helmholtzLHS_planeWaveField {κ₀ : ℝ} {κ : Space3} {e₀ : FieldVec}
    (hκ : ‖κ‖ = κ₀) (htrans : ∑ i : Fin 3, (κ i : ℂ) * e₀ i = 0) (r : Space3) :
    helmholtzLHS κ₀ (planeWaveField κ e₀) r = 0 := by
  rw [helmholtzLHS_def, curlVec_planeWaveField, curlVec_planeWaveField]
  have hnormC :
      (κ 0 : ℂ) ^ 2 + (κ 1 : ℂ) ^ 2 + (κ 2 : ℂ) ^ 2 = (κ₀ : ℂ) ^ 2 := by
    have hR : κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2 = κ₀ ^ 2 := by
      rw [← norm_sq_space3_eq_sum, hκ]
    exact_mod_cast hR
  have htrans3 : (κ 0 : ℂ) * e₀ 0 + (κ 1 : ℂ) * e₀ 1 + (κ 2 : ℂ) * e₀ 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using htrans
  have hcross2 : waveCross κ (waveCross κ e₀) = ((κ₀ : ℂ) ^ 2) • e₀ := by
    ext j
    fin_cases j
    · change waveCross κ (waveCross κ e₀) 0 = (((κ₀ : ℂ) ^ 2) • e₀) 0
      simp only [waveCross, PiLp.smul_apply, smul_eq_mul, fieldVecMk_zero, fieldVecMk_one,
        fieldVecMk_two]
      rw [show Complex.I * ((κ 1 : ℂ) * (Complex.I * ((κ 0 : ℂ) * e₀ 1 - (κ 1 : ℂ) * e₀ 0)) -
          (κ 2 : ℂ) * (Complex.I * ((κ 2 : ℂ) * e₀ 0 - (κ 0 : ℂ) * e₀ 2))) =
          (Complex.I * Complex.I) *
            ((κ 1 : ℂ) * ((κ 0 : ℂ) * e₀ 1 - (κ 1 : ℂ) * e₀ 0) -
              (κ 2 : ℂ) * ((κ 2 : ℂ) * e₀ 0 - (κ 0 : ℂ) * e₀ 2)) by ring, Complex.I_mul_I,
        show (-1 : ℂ) * ((κ 1 : ℂ) * ((κ 0 : ℂ) * e₀ 1 - (κ 1 : ℂ) * e₀ 0) -
            (κ 2 : ℂ) * ((κ 2 : ℂ) * e₀ 0 - (κ 0 : ℂ) * e₀ 2)) =
          ((κ 0 : ℂ) ^ 2 + (κ 1 : ℂ) ^ 2 + (κ 2 : ℂ) ^ 2) * e₀ 0 -
            (κ 0 : ℂ) * ((κ 0 : ℂ) * e₀ 0 + (κ 1 : ℂ) * e₀ 1 + (κ 2 : ℂ) * e₀ 2) by ring,
        hnormC, htrans3]
      ring
    · change waveCross κ (waveCross κ e₀) 1 = (((κ₀ : ℂ) ^ 2) • e₀) 1
      simp only [waveCross, PiLp.smul_apply, smul_eq_mul, fieldVecMk_zero, fieldVecMk_one,
        fieldVecMk_two]
      rw [show Complex.I * ((κ 2 : ℂ) * (Complex.I * ((κ 1 : ℂ) * e₀ 2 - (κ 2 : ℂ) * e₀ 1)) -
          (κ 0 : ℂ) * (Complex.I * ((κ 0 : ℂ) * e₀ 1 - (κ 1 : ℂ) * e₀ 0))) =
          (Complex.I * Complex.I) *
            ((κ 2 : ℂ) * ((κ 1 : ℂ) * e₀ 2 - (κ 2 : ℂ) * e₀ 1) -
              (κ 0 : ℂ) * ((κ 0 : ℂ) * e₀ 1 - (κ 1 : ℂ) * e₀ 0)) by ring, Complex.I_mul_I,
        show (-1 : ℂ) * ((κ 2 : ℂ) * ((κ 1 : ℂ) * e₀ 2 - (κ 2 : ℂ) * e₀ 1) -
            (κ 0 : ℂ) * ((κ 0 : ℂ) * e₀ 1 - (κ 1 : ℂ) * e₀ 0)) =
          ((κ 0 : ℂ) ^ 2 + (κ 1 : ℂ) ^ 2 + (κ 2 : ℂ) ^ 2) * e₀ 1 -
            (κ 1 : ℂ) * ((κ 0 : ℂ) * e₀ 0 + (κ 1 : ℂ) * e₀ 1 + (κ 2 : ℂ) * e₀ 2) by ring,
        hnormC, htrans3]
      ring
    · change waveCross κ (waveCross κ e₀) 2 = (((κ₀ : ℂ) ^ 2) • e₀) 2
      simp only [waveCross, PiLp.smul_apply, smul_eq_mul, fieldVecMk_zero, fieldVecMk_one,
        fieldVecMk_two]
      rw [show Complex.I * ((κ 0 : ℂ) * (Complex.I * ((κ 2 : ℂ) * e₀ 0 - (κ 0 : ℂ) * e₀ 2)) -
          (κ 1 : ℂ) * (Complex.I * ((κ 1 : ℂ) * e₀ 2 - (κ 2 : ℂ) * e₀ 1))) =
          (Complex.I * Complex.I) *
            ((κ 0 : ℂ) * ((κ 2 : ℂ) * e₀ 0 - (κ 0 : ℂ) * e₀ 2) -
              (κ 1 : ℂ) * ((κ 1 : ℂ) * e₀ 2 - (κ 2 : ℂ) * e₀ 1)) by ring, Complex.I_mul_I,
        show (-1 : ℂ) * ((κ 0 : ℂ) * ((κ 2 : ℂ) * e₀ 0 - (κ 0 : ℂ) * e₀ 2) -
            (κ 1 : ℂ) * ((κ 1 : ℂ) * e₀ 2 - (κ 2 : ℂ) * e₀ 1)) =
          ((κ 0 : ℂ) ^ 2 + (κ 1 : ℂ) ^ 2 + (κ 2 : ℂ) ^ 2) * e₀ 2 -
            (κ 2 : ℂ) * ((κ 0 : ℂ) * e₀ 0 + (κ 1 : ℂ) * e₀ 1 + (κ 2 : ℂ) * e₀ 2) by ring,
        hnormC, htrans3]
      ring
  rw [hcross2, planeWaveField_apply, planeWaveField_apply, smul_comm, sub_self]

/-- Every transverse monochromatic plane wave `e(r) = exp(i κᵀ r) e₀` with `‖κ‖ = κ₀` and
`∑ i, κ_i e_{0,i} = 0` satisfies the homogeneous vector Helmholtz wave equation at every point
`r ∈ ℝ³`. -/
theorem satisfiesHelmholtzAt_planeWave {κ₀ : ℝ} (Z₀ : ℝ) {κ : Space3} {e₀ : FieldVec}
    (hκ : ‖κ‖ = κ₀) (htrans : ∑ i : Fin 3, (κ i : ℂ) * e₀ i = 0) (r : Space3) :
    SatisfiesHelmholtzAt κ₀ Z₀
      (fun s ↦ Complex.exp (Complex.I * ∑ i : Fin 3, (κ i : ℂ) * (s i : ℂ)) • e₀) 0 r := by
  rw [satisfiesHelmholtzAt_iff, ← planeWaveField_def, helmholtzLHS_planeWaveField hκ htrans r,
    helmholtzRHS_zero]

/-- Non-vacuity witness for the homogeneous vector Helmholtz equation: for every `κ₀ ≥ 0` and
impedance `Z₀`, there exists a nonzero transverse plane wave satisfying `SatisfiesHelmholtzAt`
everywhere on `ℝ³`. -/
theorem exists_nontrivial_planeWave_helmholtz {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀) (Z₀ : ℝ) :
    ∃ (κ : Space3) (e₀ : FieldVec),
      ‖κ‖ = κ₀ ∧ e₀ ≠ 0 ∧ (∑ i : Fin 3, (κ i : ℂ) * e₀ i = 0) ∧
        ∀ r : Space3, SatisfiesHelmholtzAt κ₀ Z₀ (planeWaveField κ e₀) 0 r := by
  have hnorm : ‖space3Mk κ₀ 0 0‖ = κ₀ := by
    have hsq : ‖space3Mk κ₀ 0 0‖ ^ 2 = κ₀ ^ 2 := by rw [norm_sq_space3_eq_sum]; simp
    nlinarith [norm_nonneg (space3Mk κ₀ 0 0)]
  have htr : ∑ i : Fin 3, ((space3Mk κ₀ 0 0 i : ℝ) : ℂ) * fieldVecMk 0 1 0 i = 0 := by
    simp [Fin.sum_univ_three]
  refine ⟨space3Mk κ₀ 0 0, fieldVecMk 0 1 0, hnorm, ?_, htr, fun r ↦ ?_⟩
  · intro hzero
    have h1 : fieldVecMk 0 1 0 1 = (0 : FieldVec) 1 := congrArg (fun v ↦ v 1) hzero
    simp at h1
  · rw [planeWaveField_def]
    exact satisfiesHelmholtzAt_planeWave Z₀ hnorm htr r

/-! ### Transverse Projector and Spherical Far-Field Geometry -/

/-- The transverse dyadic projection matrix `I₃ - d dᵀ / ‖d‖²` is Hermitian for all `d ∈ ℝ³`. -/
theorem isHermitian_transverseProj (d : Space3) : (transverseProj d).IsHermitian := by
  by_cases hd : d = 0
  · rw [hd, transverseProj_zero]
    exact Matrix.isHermitian_one
  · rw [transverseProj_of_ne_zero hd]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm, mul_comm]

/-- The transverse dyadic projection matrix `I₃ - d dᵀ / ‖d‖²` is idempotent (`P² = P`) for
every `d ∈ ℝ³`. -/
theorem transverseProj_mul_self (d : Space3) :
    transverseProj d * transverseProj d = transverseProj d := by
  by_cases hd : d = 0
  · rw [hd, transverseProj_zero, mul_one]
  · rw [transverseProj_of_ne_zero hd]
    set c : ℂ := (((‖d‖ ^ 2 : ℝ) : ℂ))⁻¹
    set M : ChannelMat := Matrix.of fun i j ↦ (d i : ℂ) * (d j : ℂ)
    have hsum : ∑ k : Fin 3, (d k : ℂ) ^ 2 = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
      have hR : ∑ k : Fin 3, d k ^ 2 = ‖d‖ ^ 2 := by
        rw [norm_sq_space3_eq_sum, Fin.sum_univ_three, add_assoc]
      exact_mod_cast hR
    have hdnz : ((‖d‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
    have hMM : M * M = ((‖d‖ ^ 2 : ℝ) : ℂ) • M := by
      ext i j
      simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        ∑ k : Fin 3, (d i : ℂ) * (d k : ℂ) * ((d k : ℂ) * (d j : ℂ))
          = (∑ k : Fin 3, (d k : ℂ) ^ 2) * ((d i : ℂ) * (d j : ℂ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
        _ = ((‖d‖ ^ 2 : ℝ) : ℂ) * ((d i : ℂ) * (d j : ℂ)) := by rw [hsum]
    have hP2 : (c • M) * (c • M) = c • M := by
      rw [smul_mul_smul_comm, hMM, smul_smul]
      have hc : c * c * ((‖d‖ ^ 2 : ℝ) : ℂ) = c := by dsimp [c]; field_simp [hdnz]
      rw [hc]
    rw [sub_mul, one_mul, mul_sub, mul_one, hP2]
    abel

/-- The transverse dyadic projection matrix is positive semidefinite for every `d ∈ ℝ³`. -/
theorem posSemidef_transverseProj (d : Space3) : (transverseProj d).PosSemidef := by
  have hfac : transverseProj d = (transverseProj d)ᴴ * transverseProj d := by
    rw [(isHermitian_transverseProj d).eq, transverseProj_mul_self]
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self (transverseProj d)

/-- Orthogonal projection contraction: acting by `transverseProj d` never increases the
Euclidean norm on `ℂ³`. -/
theorem norm_matAct_transverseProj_le (d : Space3) (v : FieldVec) :
    ‖matAct (transverseProj d) v‖ ≤ ‖v‖ := by
  set w : FieldVec := matAct (transverseProj d) v
  by_cases hw : ‖w‖ = 0
  · rw [hw]
    exact norm_nonneg v
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have hidem : inner ℂ w w = inner ℂ w v := by
      calc
        inner ℂ w w = inner ℂ (matAct (transverseProj d)ᴴ w) v := by
          simpa [w] using inner_matAct_adj w (transverseProj d) v
        _ = inner ℂ (matAct (transverseProj d * transverseProj d) v) v := by
          rw [(isHermitian_transverseProj d).eq, matAct_mul]
        _ = inner ℂ w v := by rw [transverseProj_mul_self]
    have hsq : ‖w‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by
      calc
        ‖w‖ ^ 2 = RCLike.re (inner ℂ w w) := (inner_self_eq_norm_sq w).symm
        _ = (inner ℂ w v).re := by rw [hidem]; rfl
        _ ≤ ‖inner ℂ w v‖ := Complex.re_le_norm (inner ℂ w v)
        _ ≤ ‖w‖ * ‖v‖ := norm_inner_le_norm w v
    nlinarith

private lemma frobenius_norm_sq_eq_sum (A : ChannelMat) :
    ‖A‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

/-- For any nonzero displacement `d ≠ 0`, the squared Frobenius norm of the rank-two projector
`transverseProj d` equals `2`. -/
theorem frobenius_norm_sq_transverseProj {d : Space3} (hd : d ≠ 0) :
    ‖transverseProj d‖ ^ 2 = 2 := by
  set P : ChannelMat := transverseProj d
  have hH : Pᴴ = P := isHermitian_transverseProj d
  have hP2 : P * P = P := transverseProj_mul_self d
  have htrace :
      ∑ i : Fin 3, ∑ j : Fin 3, ‖P i j‖ ^ 2 = (Matrix.trace P).re := by
    have hentry : ∀ i j : Fin 3, ‖P i j‖ ^ 2 = (conj (P i j) * P i j).re := by
      intro i j
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hentry]
    have hre :
        (∑ i : Fin 3, ∑ j : Fin 3, (conj (P i j) * P i j).re) =
          (∑ j : Fin 3, ∑ i : Fin 3, conj (P i j) * P i j).re := by
      rw [Finset.sum_comm]
      simp
    rw [hre]
    have hmul :
        (∑ j : Fin 3, ∑ i : Fin 3, conj (P i j) * P i j) = Matrix.trace (Pᴴ * P) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hmul, hH, hP2]
  rw [frobenius_norm_sq_eq_sum, htrace]
  have hsum : ∑ i : Fin 3, (d i : ℂ) * (d i : ℂ) = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
    have hR : ∑ i : Fin 3, d i * d i = ‖d‖ ^ 2 := by
      rw [norm_sq_space3_eq_sum, Fin.sum_univ_three]
      ring
    exact_mod_cast hR
  have hdnz : ((‖d‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
  have htrP : Matrix.trace P = 2 := by
    rw [show P = transverseProj d from rfl, transverseProj_of_ne_zero hd]
    simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      mul_one, ← Finset.mul_sum, hsum, inv_mul_cancel₀ hdnz]
    norm_num
  rw [htrP]
  norm_num

/-- Every spherical direction `(cos φ sin ϕ, sin φ sin ϕ, cos ϕ)` has unit Euclidean norm. -/
@[simp]
theorem norm_sphericalDir (ϕ φ : ℝ) : ‖sphericalDir ϕ φ‖ = 1 := by
  have hsq : ‖sphericalDir ϕ φ‖ ^ 2 = 1 := by
    rw [sphericalDir_def, norm_sq_space3_eq_sum]
    simp only [space3Mk_zero, space3Mk_one, space3Mk_two]
    calc
      (Real.cos φ * Real.sin ϕ) ^ 2 + (Real.sin φ * Real.sin ϕ) ^ 2 + Real.cos ϕ ^ 2
        = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * Real.sin ϕ ^ 2 + Real.cos ϕ ^ 2 := by ring
      _ = 1 * Real.sin ϕ ^ 2 + Real.cos ϕ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = Real.sin ϕ ^ 2 + Real.cos ϕ ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq ϕ
  nlinarith [norm_nonneg (sphericalDir ϕ φ)]

/-- A spherical direction vector is never zero. -/
theorem sphericalDir_ne_zero (ϕ φ : ℝ) : sphericalDir ϕ φ ≠ 0 := by
  intro h
  have hnorm : ‖sphericalDir ϕ φ‖ = 0 := by simp [h]
  linarith [norm_sphericalDir ϕ φ]

/-- Positive radial scaling leaves `transverseProj` invariant: `transverseProj (r • d) =
transverseProj d` for all `r > 0` and `d ∈ ℝ³`. -/
theorem transverseProj_smul_pos {r : ℝ} (hr : 0 < r) (d : Space3) :
    transverseProj (r • d) = transverseProj d := by
  by_cases hd : d = 0
  · simp [hd]
  · have hrd : r • d ≠ 0 := smul_ne_zero hr.ne' hd
    rw [transverseProj_of_ne_zero hrd, transverseProj_of_ne_zero hd]
    have hnorm : ‖r • d‖ ^ 2 = r ^ 2 * ‖d‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hdC : ((‖d‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, PiLp.smul_apply,
      smul_eq_mul, hnorm, Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp [hrC, hdC]

/-! ### Expected Poynting Flux and Far-Field Radiated Power -/

/-- Time-averaged radial Poynting flux magnitude `(1 / (2 Z₀)) ‖e‖²` of an electric field vector
`e ∈ ℂ³` in a medium with intrinsic impedance `Z₀`. -/
noncomputable def poyntingScalar (Z₀ : ℝ) (e : FieldVec) : ℝ :=
  (1 / (2 * Z₀)) * ‖e‖ ^ 2

lemma poyntingScalar_def (Z₀ : ℝ) (e : FieldVec) :
    poyntingScalar Z₀ e = (1 / (2 * Z₀)) * ‖e‖ ^ 2 := by rfl

@[simp]
lemma poyntingScalar_zero (Z₀ : ℝ) : poyntingScalar Z₀ 0 = 0 := by
  simp [poyntingScalar]

/-- Hermitian inner-product representation `S = (1 / (2 Z₀)) Re(eᴴ e)` of the radial Poynting
scalar. -/
theorem poyntingScalar_eq_re_inner (Z₀ : ℝ) (e : FieldVec) :
    poyntingScalar Z₀ e = (1 / (2 * Z₀)) * (inner ℂ e e).re := by
  rw [poyntingScalar_def]
  have hre : (inner ℂ e e).re = ‖e‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) e
  rw [hre]

/-- Deterministic expansion of the Poynting scalar induced by a multi-user pattern superposition
into diagonal power terms and off-diagonal cross-correlation terms. -/
theorem poyntingScalar_electricField_combinedCurrent {K : ℕ} (μ : Measure Space3) (Z₀ : ℝ)
    (G : Space3 → Space3 → ChannelMat) (θ : Fin K → Space3 → FieldVec) (x : Fin K → ℂ)
    (r : Space3) (hint : ∀ k : Fin K, Integrable (fun s ↦ matAct (G r s) (θ k s)) μ) :
    poyntingScalar Z₀ (electricField μ G (combinedCurrent θ x) r) =
      (1 / (2 * Z₀)) * (∑ k : Fin K, ‖x k‖ ^ 2 * ‖electricField μ G (θ k) r‖ ^ 2) +
        (1 / (2 * Z₀)) *
          ∑ j : Fin K, ∑ j' ∈ Finset.univ.erase j,
            (conj (x j) * x j' *
              inner ℂ (electricField μ G (θ j) r) (electricField μ G (θ j') r)).re := by
  set v : Fin K → FieldVec := fun k ↦ electricField μ G (θ k) r
  rw [poyntingScalar_eq_re_inner, electricField_combinedCurrent μ G θ x r hint]
  have hexp :
      (inner ℂ (∑ j : Fin K, x j • v j) (∑ j' : Fin K, x j' • v j')).re =
        (∑ k : Fin K, ‖x k‖ ^ 2 * ‖v k‖ ^ 2) +
          ∑ j : Fin K, ∑ j' ∈ Finset.univ.erase j,
            (conj (x j) * x j' * inner ℂ (v j) (v j')).re := by
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.re_sum]
    have hsplit :
        ∀ j : Fin K,
          (∑ j' : Fin K, (conj (x j) * (x j' * inner ℂ (v j) (v j'))).re) =
            ‖x j‖ ^ 2 * ‖v j‖ ^ 2 +
              ∑ j' ∈ Finset.univ.erase j, (conj (x j) * x j' * inner ℂ (v j) (v j')).re := by
      intro j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · have hmul :
            conj (x j) * (x j * inner ℂ (v j) (v j)) =
              ((‖x j‖ ^ 2 : ℝ) : ℂ) * inner ℂ (v j) (v j) := by
          rw [← mul_assoc, mul_comm (conj (x j)) (x j), Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        rw [hmul, Complex.re_ofReal_mul]
        have hv : (inner ℂ (v j) (v j)).re = ‖v j‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (v j)
        rw [hv]
      · refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [mul_assoc]
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hexp, mul_add]

/-- Stochastic symbol covariance condition `𝔼[x xᴴ] = I_K` on a probability space `(Ω, ℙ)`:
each user symbol stream belongs to `L²(ℙ)` and satisfies `𝔼[conj(X_j) X_{j'}] = δ_{j,j'}`. -/
def IsUnitCovarianceSymbols {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) {K : ℕ}
    (X : Ω → Fin K → ℂ) : Prop :=
  IsProbabilityMeasure ℙ ∧
    (∀ k : Fin K, MemLp (fun ω ↦ X ω k) 2 ℙ) ∧
    ∀ j j' : Fin K, ∫ ω, conj (X ω j) * X ω j' ∂ℙ = if j = j' then 1 else 0

@[simp]
lemma isUnitCovarianceSymbols_iff {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) {K : ℕ}
    (X : Ω → Fin K → ℂ) :
    IsUnitCovarianceSymbols ℙ X ↔
      IsProbabilityMeasure ℙ ∧
        (∀ k : Fin K, MemLp (fun ω ↦ X ω k) 2 ℙ) ∧
        ∀ j j' : Fin K, ∫ ω, conj (X ω j) * X ω j' ∂ℙ = if j = j' then 1 else 0 := by
  rfl

/-- Under unit-covariance symbol modulation `𝔼[x xᴴ] = I_K`, off-diagonal cross terms vanish in
expectation and the expected radial Poynting scalar equals the sum of per-user field intensities
scaled by `1 / (2 Z₀)`. -/
theorem expected_poyntingScalar_eq {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {K : ℕ} (X : Ω → Fin K → ℂ) (hX : IsUnitCovarianceSymbols ℙ X)
    (μ : Measure Space3) (Z₀ : ℝ) (G : Space3 → Space3 → ChannelMat)
    (θ : Fin K → Space3 → FieldVec) (r : Space3)
    (hint : ∀ k : Fin K, Integrable (fun s ↦ matAct (G r s) (θ k s)) μ) :
    (∫ ω, poyntingScalar Z₀ (electricField μ G (fun s ↦ combinedCurrent θ (X ω) s) r) ∂ℙ) =
      (1 / (2 * Z₀)) * ∑ k : Fin K, ‖electricField μ G (θ k) r‖ ^ 2 := by
  rcases hX with ⟨_, hL2, hcov⟩
  set v : Fin K → FieldVec := fun k ↦ electricField μ G (θ k) r
  have hint_pair : ∀ j j' : Fin K, Integrable (fun ω ↦ conj (X ω j) * X ω j') ℙ := by
    intro j j'
    have hconj : MemLp (fun ω ↦ conj (X ω j)) 2 ℙ := (hL2 j).star
    exact hconj.integrable_mul (hL2 j')
  have hpoint :
      (fun ω ↦ poyntingScalar Z₀ (electricField μ G (combinedCurrent θ (X ω)) r)) =
        fun ω ↦ (1 / (2 * Z₀)) *
          ∑ j : Fin K, ∑ j' : Fin K,
            (conj (X ω j) * X ω j' * inner ℂ (v j) (v j')).re := by
    funext ω
    rw [poyntingScalar_eq_re_inner, electricField_combinedCurrent μ G θ (X ω) r hint, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.re_sum]
    rfl
  change (∫ ω, poyntingScalar Z₀ (electricField μ G (combinedCurrent θ (X ω)) r) ∂ℙ) = _
  rw [hpoint]
  have hint_term :
      ∀ j j' : Fin K,
        Integrable (fun ω ↦ (conj (X ω j) * X ω j' * inner ℂ (v j) (v j')).re) ℙ := by
    intro j j'
    exact Complex.reCLM.integrable_comp ((hint_pair j j').mul_const (inner ℂ (v j) (v j')))
  rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun j' _ ↦ hint_term j j']
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j' _ ↦ hint_term j j']
  have heval :
      ∀ j' : Fin K,
        (∫ ω, (conj (X ω j) * X ω j' * inner ℂ (v j) (v j')).re ∂ℙ) =
          if j = j' then ‖v j‖ ^ 2 else 0 := by
    intro j'
    have hc : Integrable (fun ω ↦ conj (X ω j) * X ω j' * inner ℂ (v j) (v j')) ℙ :=
      (hint_pair j j').mul_const (inner ℂ (v j) (v j'))
    have hre_eq :
        (∫ ω, (conj (X ω j) * X ω j' * inner ℂ (v j) (v j')).re ∂ℙ) =
          (∫ ω, conj (X ω j) * X ω j' * inner ℂ (v j) (v j') ∂ℙ).re :=
      integral_re hc
    rw [hre_eq, integral_mul_const, hcov j j']
    split_ifs with hjj'
    · subst hjj'
      rw [one_mul]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (v j)
    · simp
  simp_rw [heval]
  simp [v]

/-- Spherical solid-angle integral of the expected far-field Poynting flux at radius `r` over
elevation `ϕ ∈ [0, π)` and azimuth `φ ∈ [-π, π)`. -/
noncomputable def radiatedPowerAtRadius (μ : Measure Space3) (κ₀ Z₀ r : ℝ) {K : ℕ}
    (θ : Fin K → Space3 → FieldVec) : ℝ :=
  ∫ ϕ in Set.Ico 0 Real.pi, ∫ φ in Set.Ico (-Real.pi) Real.pi,
    (1 / (2 * Z₀)) *
      (∑ k : Fin K, ‖∫ s, matAct (farFieldGreen κ₀ Z₀ r ϕ φ s) (θ k s) ∂μ‖ ^ 2) *
      r ^ 2 * Real.sin ϕ

lemma radiatedPowerAtRadius_def (μ : Measure Space3) (κ₀ Z₀ r : ℝ) {K : ℕ}
    (θ : Fin K → Space3 → FieldVec) :
    radiatedPowerAtRadius μ κ₀ Z₀ r θ =
      ∫ ϕ in Set.Ico 0 Real.pi, ∫ φ in Set.Ico (-Real.pi) Real.pi,
        (1 / (2 * Z₀)) *
          (∑ k : Fin K, ‖∫ s, matAct (farFieldGreen κ₀ Z₀ r ϕ φ s) (θ k s) ∂μ‖ ^ 2) *
          r ^ 2 * Real.sin ϕ := by rfl

/-- Asymptotic far-field physical radiation power `P_rad` obtained by integrating the plane-wave
projected aperture response over the `4π` solid angle. -/
noncomputable def radiatedPower (μ : Measure Space3) (κ₀ Z₀ : ℝ) {K : ℕ}
    (θ : Fin K → Space3 → FieldVec) : ℝ :=
  (κ₀ ^ 2 * Z₀ / (32 * Real.pi ^ 2)) *
    ∫ ϕ in Set.Ico 0 Real.pi, ∫ φ in Set.Ico (-Real.pi) Real.pi,
      (∑ k : Fin K,
        ‖∫ s, Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ)) •
          matAct (transverseProj (sphericalDir ϕ φ)) (θ k s) ∂μ‖ ^ 2) * Real.sin ϕ

lemma radiatedPower_def (μ : Measure Space3) (κ₀ Z₀ : ℝ) {K : ℕ}
    (θ : Fin K → Space3 → FieldVec) :
    radiatedPower μ κ₀ Z₀ θ =
      (κ₀ ^ 2 * Z₀ / (32 * Real.pi ^ 2)) *
        ∫ ϕ in Set.Ico 0 Real.pi, ∫ φ in Set.Ico (-Real.pi) Real.pi,
          (∑ k : Fin K,
            ‖∫ s, Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ)) •
              matAct (transverseProj (sphericalDir ϕ φ)) (θ k s) ∂μ‖ ^ 2) * Real.sin ϕ := by rfl

private lemma norm_exp_neg_I_ofReal (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have heq : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I (-x)

private lemma norm_exp_I_ofReal_mul_ofReal (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  have heq : Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I (a * b)

/-- Under the asymptotic far-field Green's function, the spherical flux integral at every
positive radius `r > 0` equals `radiatedPower`, since the `1 / r²` decay cancels the spherical
surface element `r²`. -/
theorem radiatedPowerAtRadius_eq_radiatedPower (μ : Measure Space3) (κ₀ Z₀ : ℝ)
    {r : ℝ} (hr : 0 < r) {K : ℕ} (θ : Fin K → Space3 → FieldVec) :
    radiatedPowerAtRadius μ κ₀ Z₀ r θ = radiatedPower μ κ₀ Z₀ θ := by
  rw [radiatedPowerAtRadius_def, radiatedPower_def]
  set c₀ : ℂ :=
    (Complex.I * (κ₀ : ℂ) * (Z₀ : ℂ) / (4 * Real.pi)) *
      (Complex.exp (Complex.I * (κ₀ : ℂ) * (r : ℂ)) / (r : ℂ))
  have hc₀_norm : ‖c₀‖ ^ 2 = (κ₀ ^ 2 * Z₀ ^ 2 / (16 * Real.pi ^ 2)) / r ^ 2 := by
    dsimp [c₀]
    rw [norm_mul, norm_div, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, norm_exp_I_ofReal_mul_ofReal,
      show ‖(4 * Real.pi : ℂ)‖ = 4 * Real.pi by
        rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)],
      Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hsqk : ‖κ₀‖ ^ 2 = κ₀ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have hsqZ : ‖Z₀‖ ^ 2 = Z₀ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    calc
      (‖κ₀‖ * ‖Z₀‖ / (4 * Real.pi) * (1 / r)) ^ 2
        = ‖κ₀‖ ^ 2 * ‖Z₀‖ ^ 2 / (16 * Real.pi ^ 2) / r ^ 2 := by ring
      _ = κ₀ ^ 2 * Z₀ ^ 2 / (16 * Real.pi ^ 2) / r ^ 2 := by rw [hsqk, hsqZ]
  have hcoef :
      (1 / (2 * Z₀)) * ‖c₀‖ ^ 2 * r ^ 2 = κ₀ ^ 2 * Z₀ / (32 * Real.pi ^ 2) := by
    rw [hc₀_norm]
    by_cases hZ : Z₀ = 0
    · simp [hZ]
    · have hrne : r ≠ 0 := hr.ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hZ, hrne, hpi]
      ring
  have hterm :
      ∀ (ϕ φ : ℝ) (k : Fin K),
        ‖∫ s, matAct (farFieldGreen κ₀ Z₀ r ϕ φ s) (θ k s) ∂μ‖ ^ 2 =
          ‖c₀‖ ^ 2 *
            ‖∫ s, Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ)) •
              matAct (transverseProj (sphericalDir ϕ φ)) (θ k s) ∂μ‖ ^ 2 := by
    intro ϕ φ k
    have hgreen :
        (fun s ↦ matAct (farFieldGreen κ₀ Z₀ r ϕ φ s) (θ k s)) =
          fun s ↦ c₀ • (Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ)) •
            matAct (transverseProj (sphericalDir ϕ φ)) (θ k s)) := by
      funext s
      rw [farFieldGreen_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hr.ne' h),
        transverseProj_smul_pos hr, matAct_smul_left, smul_smul]
    rw [hgreen, integral_smul, norm_smul, mul_pow]
  have hinter :
      ∀ ϕ φ : ℝ,
        (1 / (2 * Z₀)) *
            (∑ k : Fin K, ‖∫ s, matAct (farFieldGreen κ₀ Z₀ r ϕ φ s) (θ k s) ∂μ‖ ^ 2) *
            r ^ 2 * Real.sin ϕ =
          (κ₀ ^ 2 * Z₀ / (32 * Real.pi ^ 2)) *
            ((∑ k : Fin K,
              ‖∫ s, Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ)) •
                matAct (transverseProj (sphericalDir ϕ φ)) (θ k s) ∂μ‖ ^ 2) * Real.sin ϕ) := by
    intro ϕ φ
    simp_rw [hterm ϕ φ, ← Finset.mul_sum]
    set S : ℝ :=
      ∑ k : Fin K,
        ‖∫ s, Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ)) •
          matAct (transverseProj (sphericalDir ϕ φ)) (θ k s) ∂μ‖ ^ 2
    calc
      (1 / (2 * Z₀)) * (‖c₀‖ ^ 2 * S) * r ^ 2 * Real.sin ϕ
        = ((1 / (2 * Z₀)) * ‖c₀‖ ^ 2 * r ^ 2) * (S * Real.sin ϕ) := by ring
      _ = (κ₀ ^ 2 * Z₀ / (32 * Real.pi ^ 2)) * (S * Real.sin ϕ) := by rw [hcoef]
  simp_rw [hinter, integral_const_mul]

/-- Taking `r → ∞` (`Filter.atTop`) of the far-field spherical Poynting integral recovers
`radiatedPower`. -/
theorem tendsto_radiatedPowerAtRadius (μ : Measure Space3) (κ₀ Z₀ : ℝ) {K : ℕ}
    (θ : Fin K → Space3 → FieldVec) :
    Filter.Tendsto (fun r ↦ radiatedPowerAtRadius μ κ₀ Z₀ r θ) Filter.atTop
      (nhds (radiatedPower μ κ₀ Z₀ θ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with r hr
  exact (radiatedPowerAtRadius_eq_radiatedPower μ κ₀ Z₀ hr θ).symm

/-! ### Solid-Angle Geometric Integral and Radiated Power Upper Bounds -/

private lemma integral_Ico_const_azimuth (c : ℝ) :
    (∫ _φ in Set.Ico (-Real.pi) Real.pi, c) = 2 * Real.pi * c := by
  rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith [Real.pi_pos]), sub_neg_eq_add,
    ← two_mul, smul_eq_mul]

/-- The spherical solid-angle integral `∫_0^π ∫_{-π}^π sin ϕ dφ dϕ` over the unit sphere equals
`4π` steradians. -/
theorem solidAngle_integral_sin :
    (∫ ϕ in Set.Ico 0 Real.pi, ∫ _φ in Set.Ico (-Real.pi) Real.pi, Real.sin ϕ) =
      4 * Real.pi := by
  simp_rw [integral_Ico_const_azimuth]
  rw [integral_const_mul, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le, integral_sin, Real.cos_zero, Real.cos_pi]
  ring

/-- Exact evaluation of the solid-angle and aperture Frobenius-norm integral of the far-field
plane-wave projection kernel (`= 8π μ.real Set.univ`). -/
theorem farFieldKernel_frobenius_integral_eq (μ : Measure Space3) (κ₀ : ℝ) :
    (∫ ϕ in Set.Ico 0 Real.pi, ∫ φ in Set.Ico (-Real.pi) Real.pi,
      (∫ s, ‖Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ)) •
        transverseProj (sphericalDir ϕ φ)‖ ^ 2 ∂μ) * Real.sin ϕ) =
      8 * Real.pi * μ.real Set.univ := by
  have hinner :
      ∀ ϕ φ : ℝ,
        (∫ s, ‖Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ)) •
          transverseProj (sphericalDir ϕ φ)‖ ^ 2 ∂μ) = 2 * μ.real Set.univ := by
    intro ϕ φ
    have hpt :
        (fun s : Space3 ↦
          ‖Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ)) •
            transverseProj (sphericalDir ϕ φ)‖ ^ 2) = fun _ ↦ (2 : ℝ) := by
      funext s
      rw [norm_smul, norm_exp_neg_I_ofReal, one_mul,
        frobenius_norm_sq_transverseProj (sphericalDir_ne_zero ϕ φ)]
    rw [hpt, integral_const, smul_eq_mul, mul_comm]
  simp_rw [hinner, integral_const_mul, solidAngle_integral_sin]
  ring

/-- For a finite aperture measure with `0 < μ(Set.univ)`, the far-field Frobenius kernel double
integral is strictly positive and finite (`= 8π μ.real Set.univ > 0`), and the `r`-dependent
version converges to this positive finite limit as `r → ∞`. -/
theorem farFieldKernel_frobenius_integral_pos_and_tendsto (μ : Measure Space3)
    [IsFiniteMeasure μ] (hμ : 0 < μ Set.univ) (κ₀ : ℝ) :
    0 < 8 * Real.pi * μ.real Set.univ ∧
      Filter.Tendsto
        (fun r : ℝ ↦
          ∫ ϕ in Set.Ico 0 Real.pi, ∫ φ in Set.Ico (-Real.pi) Real.pi,
            (∫ s, ‖Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ)) •
              transverseProj (r • sphericalDir ϕ φ)‖ ^ 2 ∂μ) * Real.sin ϕ)
        Filter.atTop (nhds (8 * Real.pi * μ.real Set.univ)) := by
  have hreal_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos hμ.ne' (measure_ne_top μ Set.univ)
  refine ⟨by positivity, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with r hr
  simp_rw [transverseProj_smul_pos hr]
  exact (farFieldKernel_frobenius_integral_eq μ κ₀).symm

private lemma integral_le_of_le_of_nonneg {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg : Integrable g ν) (hfg : ∀ x, f x ≤ g x) :
    ∫ x, f x ∂ν ≤ ∫ x, g x ∂ν := by
  by_cases hf : Integrable f ν
  · exact integral_mono hf hg hfg
  · rw [integral_undef hf]
    exact integral_nonneg hg0

private lemma sq_integral_le_measureReal_mul_integral_sq (μ : Measure Space3)
    [IsFiniteMeasure μ] {g : Space3 → ℝ} (hg1 : Integrable g μ)
    (hg2 : Integrable (fun s ↦ g s ^ 2) μ) :
    (∫ s, g s ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ s, g s ^ 2 ∂μ := by
  set M : ℝ := μ.real Set.univ
  set I : ℝ := ∫ s, g s ∂μ
  by_cases hM : M = 0
  · have hμ0 : μ Set.univ = 0 := by
      have htop : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
      exact (ENNReal.toReal_eq_zero_iff (μ Set.univ)).mp hM |>.resolve_right htop
    have hzero : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    simp [I, M, hzero]
  · have hMpos : 0 < M := lt_of_le_of_ne measureReal_nonneg (Ne.symm hM)
    set c : ℝ := I / M
    have hint_sub : Integrable (fun s ↦ g s ^ 2 - 2 * c * g s) μ :=
      hg2.sub (hg1.const_mul (2 * c))
    have hint_c : Integrable (fun _ : Space3 ↦ c ^ 2) μ := integrable_const (c ^ 2)
    have hnonneg : 0 ≤ ∫ s, ((g s ^ 2 - 2 * c * g s) + c ^ 2) ∂μ := by
      refine integral_nonneg fun s ↦ ?_
      have hsq : (g s - c) ^ 2 = (g s ^ 2 - 2 * c * g s) + c ^ 2 := by ring
      rw [← hsq]
      exact sq_nonneg (g s - c)
    rw [integral_add hint_sub hint_c, integral_sub hg2 (hg1.const_mul (2 * c)),
      integral_const_mul, integral_const, smul_eq_mul] at hnonneg
    have halg :
        M * ((∫ s, g s ^ 2 ∂μ - 2 * c * I) + M * c ^ 2) =
          M * (∫ s, g s ^ 2 ∂μ) - I ^ 2 := by
      dsimp [c]
      field_simp [hM]
      ring
    have hmul : 0 ≤ M * (∫ s, g s ^ 2 ∂μ) - I ^ 2 := by
      rw [← halg]
      exact mul_nonneg hMpos.le hnonneg
    linarith

/-- Total pattern transmit power is always nonnegative. -/
theorem transmitPower_nonneg {K : ℕ} (μ : Measure Space3) (θ : Fin K → Space3 → FieldVec) :
    0 ≤ transmitPower μ θ := by
  rw [transmitPower_def]
  exact Finset.sum_nonneg fun k _ ↦ integral_nonneg fun s ↦ sq_nonneg ‖θ k s‖

/-- Sharp operator-norm upper bound on the asymptotic radiated power `P_rad` in terms of the
aperture measure `μ.real Set.univ` and total pattern power `transmitPower μ θ`. -/
theorem radiatedPower_le_transmitPower (μ : Measure Space3) [IsFiniteMeasure μ]
    (κ₀ : ℝ) {Z₀ : ℝ} (hZ₀ : 0 ≤ Z₀) {K : ℕ} (θ : Fin K → Space3 → FieldVec)
    (hθ : ∀ k : Fin K, MemLp (θ k) 2 μ) :
    radiatedPower μ κ₀ Z₀ θ ≤
      (κ₀ ^ 2 * Z₀ * μ.real Set.univ / (8 * Real.pi)) * transmitPower μ θ := by
  rw [radiatedPower_def]
  let V : Fin K → ℝ → ℝ → FieldVec := fun k ϕ φ ↦
    ∫ s, Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ)) •
      matAct (transverseProj (sphericalDir ϕ φ)) (θ k s) ∂μ
  set C : ℝ := μ.real Set.univ * transmitPower μ θ
  have hC0 : 0 ≤ C := mul_nonneg measureReal_nonneg (transmitPower_nonneg μ θ)
  have hsum_bound : ∀ ϕ φ : ℝ, (∑ k : Fin K, ‖V k ϕ φ‖ ^ 2) ≤ C := by
    intro ϕ φ
    have hk_bound : ∀ k : Fin K, ‖V k ϕ φ‖ ^ 2 ≤ μ.real Set.univ * ∫ s, ‖θ k s‖ ^ 2 ∂μ := by
      intro k
      have hnorm_mem : MemLp (fun s ↦ ‖θ k s‖) 2 μ := (hθ k).norm
      have hg1 : Integrable (fun s ↦ ‖θ k s‖) μ := hnorm_mem.integrable one_le_two
      have hg2 : Integrable (fun s ↦ ‖θ k s‖ ^ 2) μ := hnorm_mem.integrable_sq
      have hle_int : ‖V k ϕ φ‖ ≤ ∫ s, ‖θ k s‖ ∂μ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_le_of_le_of_nonneg (fun s ↦ norm_nonneg (θ k s)) hg1 fun s ↦ ?_
        rw [norm_smul, norm_exp_neg_I_ofReal, one_mul]
        exact norm_matAct_transverseProj_le (sphericalDir ϕ φ) (θ k s)
      exact (pow_le_pow_left₀ (norm_nonneg _) hle_int 2).trans
        (sq_integral_le_measureReal_mul_integral_sq μ hg1 hg2)
    calc
      (∑ k : Fin K, ‖V k ϕ φ‖ ^ 2)
        ≤ ∑ k : Fin K, μ.real Set.univ * ∫ s, ‖θ k s‖ ^ 2 ∂μ :=
          Finset.sum_le_sum fun k _ ↦ hk_bound k
      _ = C := by rw [← Finset.mul_sum, ← transmitPower_def]
  have haz_bound :
      ∀ ϕ ∈ Set.Ico 0 Real.pi,
        (∫ φ in Set.Ico (-Real.pi) Real.pi, (∑ k : Fin K, ‖V k ϕ φ‖ ^ 2) * Real.sin ϕ) ≤
          ∫ _φ in Set.Ico (-Real.pi) Real.pi, C * Real.sin ϕ := by
    intro ϕ hϕ
    have hsin0 : 0 ≤ Real.sin ϕ := Real.sin_nonneg_of_nonneg_of_le_pi hϕ.1 hϕ.2.le
    have hconst_int :
        Integrable (fun _ : ℝ ↦ C * Real.sin ϕ)
          (volume.restrict (Set.Ico (-Real.pi) Real.pi)) := by
      have : Fact (volume (Set.Ico (-Real.pi) Real.pi) < ⊤) := ⟨measure_Ico_lt_top⟩
      exact integrable_const (C * Real.sin ϕ)
    exact integral_le_of_le_of_nonneg (fun _ ↦ mul_nonneg hC0 hsin0) hconst_int fun φ ↦
      mul_le_mul_of_nonneg_right (hsum_bound ϕ φ) hsin0
  have houter_int :
      Integrable (fun ϕ : ℝ ↦ ∫ _φ in Set.Ico (-Real.pi) Real.pi, C * Real.sin ϕ)
        (volume.restrict (Set.Ico 0 Real.pi)) := by
    simp_rw [integral_Ico_const_azimuth]
    have hsin_int : IntegrableOn Real.sin (Set.Ico 0 Real.pi) volume :=
      Real.continuous_sin.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    exact hsin_int.const_mul C |>.const_mul (2 * Real.pi)
  have hdouble_le :
      (∫ ϕ in Set.Ico 0 Real.pi, ∫ φ in Set.Ico (-Real.pi) Real.pi,
        (∑ k : Fin K, ‖V k ϕ φ‖ ^ 2) * Real.sin ϕ) ≤ 4 * Real.pi * C := by
    have h1 :
        (∫ ϕ in Set.Ico 0 Real.pi, ∫ φ in Set.Ico (-Real.pi) Real.pi,
          (∑ k : Fin K, ‖V k ϕ φ‖ ^ 2) * Real.sin ϕ) ≤
          ∫ ϕ in Set.Ico 0 Real.pi, ∫ _φ in Set.Ico (-Real.pi) Real.pi, C * Real.sin ϕ := by
      by_cases hf :
          Integrable
            (fun ϕ : ℝ ↦ ∫ φ in Set.Ico (-Real.pi) Real.pi,
              (∑ k : Fin K, ‖V k ϕ φ‖ ^ 2) * Real.sin ϕ)
            (volume.restrict (Set.Ico 0 Real.pi))
      · exact setIntegral_mono_on hf houter_int measurableSet_Ico haz_bound
      · rw [integral_undef hf]
        refine setIntegral_nonneg measurableSet_Ico fun ϕ hϕ ↦ ?_
        rw [integral_Ico_const_azimuth]
        exact mul_nonneg (by positivity) (mul_nonneg hC0
          (Real.sin_nonneg_of_nonneg_of_le_pi hϕ.1 hϕ.2.le))
    have h2 :
        (∫ ϕ in Set.Ico 0 Real.pi, ∫ _φ in Set.Ico (-Real.pi) Real.pi, C * Real.sin ϕ) =
          4 * Real.pi * C := by
      simp_rw [integral_const_mul, solidAngle_integral_sin]
      ring
    exact h1.trans_eq h2
  have hpref : 0 ≤ κ₀ ^ 2 * Z₀ / (32 * Real.pi ^ 2) := by positivity
  calc
    (κ₀ ^ 2 * Z₀ / (32 * Real.pi ^ 2)) *
        ∫ ϕ in Set.Ico 0 Real.pi, ∫ φ in Set.Ico (-Real.pi) Real.pi,
          (∑ k : Fin K, ‖V k ϕ φ‖ ^ 2) * Real.sin ϕ
      ≤ (κ₀ ^ 2 * Z₀ / (32 * Real.pi ^ 2)) * (4 * Real.pi * C) :=
        mul_le_mul_of_nonneg_left hdouble_le hpref
    _ = (κ₀ ^ 2 * Z₀ * μ.real Set.univ / (8 * Real.pi)) * transmitPower μ θ := by
        dsimp [C]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
        ring

/-- Frobenius Cauchy–Schwarz upper bound matching the product of the solid-angle Frobenius
kernel integral and the total pattern power `transmitPower μ θ`. -/
theorem radiatedPower_le_frobenius_integral_mul_transmitPower (μ : Measure Space3)
    [IsFiniteMeasure μ] (κ₀ : ℝ) {Z₀ : ℝ} (hZ₀ : 0 ≤ Z₀) {K : ℕ}
    (θ : Fin K → Space3 → FieldVec) (hθ : ∀ k : Fin K, MemLp (θ k) 2 μ) :
    radiatedPower μ κ₀ Z₀ θ ≤
      (κ₀ ^ 2 * Z₀ / (32 * Real.pi ^ 2)) *
        (∫ ϕ in Set.Ico 0 Real.pi, ∫ φ in Set.Ico (-Real.pi) Real.pi,
          (∫ s, ‖Complex.exp (-Complex.I * (inner ℝ (planeWaveVector κ₀ ϕ φ) s : ℂ)) •
            transverseProj (sphericalDir ϕ φ)‖ ^ 2 ∂μ) * Real.sin ϕ) *
        transmitPower μ θ := by
  rw [farFieldKernel_frobenius_integral_eq]
  refine (radiatedPower_le_transmitPower μ κ₀ hZ₀ θ hθ).trans ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have htp : 0 ≤ transmitPower μ θ := transmitPower_nonneg μ θ
  have hnum : 0 ≤ κ₀ ^ 2 * Z₀ * μ.real Set.univ * transmitPower μ θ :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg κ₀) hZ₀) measureReal_nonneg) htp
  have heq :
      (κ₀ ^ 2 * Z₀ / (32 * Real.pi ^ 2)) * (8 * Real.pi * μ.real Set.univ) *
          transmitPower μ θ =
        (κ₀ ^ 2 * Z₀ * μ.real Set.univ / (4 * Real.pi)) * transmitPower μ θ := by
    field_simp [hpi.ne']
    ring
  rw [heq]
  have hdiff :
      (κ₀ ^ 2 * Z₀ * μ.real Set.univ / (4 * Real.pi)) * transmitPower μ θ -
        (κ₀ ^ 2 * Z₀ * μ.real Set.univ / (8 * Real.pi)) * transmitPower μ θ =
          (κ₀ ^ 2 * Z₀ * μ.real Set.univ * transmitPower μ θ) / (8 * Real.pi) := by
    field_simp [hpi.ne']
    ring
  linarith [div_nonneg hnum (by positivity : (0 : ℝ) ≤ 8 * Real.pi)]

/-- Evaluated Frobenius Cauchy–Schwarz bound on `radiatedPower` with prefactor
`κ₀² Z₀ μ(S_T) / (4π)`. -/
theorem radiatedPower_le_four_pi_transmitPower (μ : Measure Space3) [IsFiniteMeasure μ]
    (κ₀ : ℝ) {Z₀ : ℝ} (hZ₀ : 0 ≤ Z₀) {K : ℕ} (θ : Fin K → Space3 → FieldVec)
    (hθ : ∀ k : Fin K, MemLp (θ k) 2 μ) :
    radiatedPower μ κ₀ Z₀ θ ≤
      (κ₀ ^ 2 * Z₀ * μ.real Set.univ / (4 * Real.pi)) * transmitPower μ θ := by
  have h := radiatedPower_le_frobenius_integral_mul_transmitPower μ κ₀ hZ₀ θ hθ
  rw [farFieldKernel_frobenius_integral_eq] at h
  refine h.trans_eq ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Physical radiated power upper bound under the multi-user aperture power budget
`IsPowerFeasible μ P_T θ` (sharp operator-norm constant `κ₀² Z₀ μ(S_T) / (8π)`). -/
theorem radiatedPower_le_of_isPowerFeasible (μ : Measure Space3) [IsFiniteMeasure μ]
    (κ₀ : ℝ) {Z₀ : ℝ} (hZ₀ : 0 ≤ Z₀) {P_T : ℝ} {K : ℕ}
    (θ : Fin K → Space3 → FieldVec) (hfeas : IsPowerFeasible μ P_T θ) :
    radiatedPower μ κ₀ Z₀ θ ≤
      (κ₀ ^ 2 * Z₀ * μ.real Set.univ / (8 * Real.pi)) * P_T := by
  rw [isPowerFeasible_iff] at hfeas
  refine (radiatedPower_le_transmitPower μ κ₀ hZ₀ θ hfeas.1).trans ?_
  have hcoef : 0 ≤ κ₀ ^ 2 * Z₀ * μ.real Set.univ / (8 * Real.pi) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg κ₀) hZ₀) measureReal_nonneg)
      (by positivity)
  exact mul_le_mul_of_nonneg_left hfeas.2 hcoef

/-- Physical radiated power upper bound under `IsPowerFeasible μ P_T θ` with the Frobenius
Cauchy–Schwarz constant `κ₀² Z₀ μ(S_T) / (4π)`. -/
theorem radiatedPower_le_four_pi_of_isPowerFeasible (μ : Measure Space3) [IsFiniteMeasure μ]
    (κ₀ : ℝ) {Z₀ : ℝ} (hZ₀ : 0 ≤ Z₀) {P_T : ℝ} {K : ℕ}
    (θ : Fin K → Space3 → FieldVec) (hfeas : IsPowerFeasible μ P_T θ) :
    radiatedPower μ κ₀ Z₀ θ ≤
      (κ₀ ^ 2 * Z₀ * μ.real Set.univ / (4 * Real.pi)) * P_T := by
  rw [isPowerFeasible_iff] at hfeas
  refine (radiatedPower_le_four_pi_transmitPower μ κ₀ hZ₀ θ hfeas.1).trans ?_
  have hcoef : 0 ≤ κ₀ ^ 2 * Z₀ * μ.real Set.univ / (4 * Real.pi) :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg κ₀) hZ₀) measureReal_nonneg)
      (by positivity)
  exact mul_le_mul_of_nonneg_left hfeas.2 hcoef

end

end Papers.arxiv_2111_08630
