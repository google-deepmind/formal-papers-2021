module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ethan R. Burnett and Hanspeter Schaub, "Spacecraft Relative Motion Dynamics and Control Using
Fundamental Solution Constants", arXiv:2112.02678 (v1), https://arxiv.org/abs/2112.02678.
Original paper copyright (c) 2021 Ethan R. Burnett and Hanspeter Schaub, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Gravitational Potential, Acceleration, Gravity-Gradient Matrices, and Jerk under $J_2$

Formalization of the $J_2$-perturbed Keplerian gravitational potential, acceleration, exact
gravity-gradient matrices, jerk identity, and specific mechanical energy conservation from
Section 4.2 of Burnett and Schaub (`arXiv:2112.02678v1`), on `EuclideanSpace ℝ (Fin 3)` and
`Matrix (Fin 3) (Fin 3) ℝ`.

## Main declarations

- **Potentials and accelerations**:
  `Papers.arxiv_2112_02678.keplerPotential`,
  `Papers.arxiv_2112_02678.j2Potential`,
  `Papers.arxiv_2112_02678.keplerAccel`,
  `Papers.arxiv_2112_02678.j2PerturbAccel`,
  `Papers.arxiv_2112_02678.j2TotalAccel`.
- **Exact gradient identities**:
  `Papers.arxiv_2112_02678.hasFDerivAt_keplerPotential`,
  `Papers.arxiv_2112_02678.hasFDerivAt_j2Potential`,
  `Papers.arxiv_2112_02678.hasFDerivAt_j2TotalPotential`.
- **Gravity-gradient matrices and Fréchet derivatives**:
  `Papers.arxiv_2112_02678.keplerGradMat`,
  `Papers.arxiv_2112_02678.j2PerturbGradMat`,
  `Papers.arxiv_2112_02678.j2TotalGradMat`,
  `Papers.arxiv_2112_02678.hasFDerivAt_keplerAccel`,
  `Papers.arxiv_2112_02678.hasFDerivAt_j2PerturbAccel`,
  `Papers.arxiv_2112_02678.hasFDerivAt_j2TotalAccel`.
- **Symmetry, harmonicity, and counterexample**:
  `Papers.arxiv_2112_02678.isSymm_keplerGradMat`,
  `Papers.arxiv_2112_02678.isSymm_j2PerturbGradMat`,
  `Papers.arxiv_2112_02678.isSymm_j2TotalGradMat`,
  `Papers.arxiv_2112_02678.trace_keplerGradMat`,
  `Papers.arxiv_2112_02678.trace_j2PerturbGradMat`,
  `Papers.arxiv_2112_02678.trace_j2TotalGradMat`,
  `Papers.arxiv_2112_02678.not_hasFDerivAt_j2TotalAccel_j2PerturbGradMat`.
- **Jerk identities and energy conservation**:
  `Papers.arxiv_2112_02678.hasDerivAt_j2PerturbAccel_comp`,
  `Papers.arxiv_2112_02678.hasDerivAt_j2TotalAccel_comp`,
  `Papers.arxiv_2112_02678.hasDerivAt_specificEnergy_j2Total`.
- **Concrete Earth-orbit witness**:
  `Papers.arxiv_2112_02678.earthOrbit_j2_witness`.

## Source correspondence

Read against `Burnett_JGCD_arXiv_winter2021.tex`
(`arXiv:2112.02678v1`):
- Section 4.2, Eq. (64): `keplerAccel`, `j2PerturbAccel`, `j2TotalAccel`,
  `hasFDerivAt_keplerPotential`, `hasFDerivAt_j2Potential`, `hasFDerivAt_j2TotalPotential`.
- Section 4.2, Eq. (65): `keplerGradMat`, `j2PerturbGradMat`, `j2TotalGradMat`,
  `hasFDerivAt_keplerAccel`, `hasFDerivAt_j2PerturbAccel`, `hasFDerivAt_j2TotalAccel`,
  `not_hasFDerivAt_j2TotalAccel_j2PerturbGradMat`.
- Section 4.2, Eq. (66): `hasDerivAt_j2PerturbAccel_comp`,
  `hasDerivAt_j2TotalAccel_comp`.

## Formalization notes

- Section 4.2, Eq. (65) (`arXiv:2112.02678v1`): the displayed formula for
  `\nabla_{\bm{r}}\ddot{\bm{r}}` matches the $J_2$ perturbation gravity-gradient matrix
  `j2PerturbGradMat` and omits the Keplerian two-body gravity-gradient term `keplerGradMat`
  when `\ddot{\bm{r}}` denotes the full $J_2$-perturbed acceleration `j2TotalAccel`.
  `not_hasFDerivAt_j2TotalAccel_j2PerturbGradMat` proves that `j2PerturbGradMat` is not the
  Fréchet derivative of `j2TotalAccel` whenever `μ ≠ 0` and `rv ≠ 0`, while
  `hasFDerivAt_j2PerturbAccel` and `hasFDerivAt_j2TotalAccel` establish the exact derivatives.
  See `README.md` (`## Formalization Notes`) for further details.
-/

public section

open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2112_02678

section PotentialsAndAccels

/-- Newtonian two-body gravitational potential `μ / ‖rv‖` (positive sign convention, so
`∇U = keplerAccel`). -/
noncomputable def keplerPotential (μ : ℝ) (rv : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  μ / ‖rv‖

/-- Definitional equality for `keplerPotential`. -/
theorem keplerPotential_def (μ : ℝ) (rv : EuclideanSpace ℝ (Fin 3)) :
    keplerPotential μ rv = μ / ‖rv‖ := by
  rfl

/-- $J_2$ zonal harmonic disturbing gravitational potential
`-(μ * J₂ * R^2) / (2 * ‖rv‖^3) * (3 * (⟪rv, K⟫ / ‖rv‖)^2 - 1)` (positive sign convention,
so `∇U_J2 = j2PerturbAccel`). -/
noncomputable def j2Potential (μ J₂ R : ℝ) (K rv : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(μ * J₂ * R ^ 2) / (2 * ‖rv‖ ^ 3) * (3 * (⟪rv, K⟫_ℝ / ‖rv‖) ^ 2 - 1)

/-- Definitional equality for `j2Potential`. -/
theorem j2Potential_def (μ J₂ R : ℝ) (K rv : EuclideanSpace ℝ (Fin 3)) :
    j2Potential μ J₂ R K rv =
      -(μ * J₂ * R ^ 2) / (2 * ‖rv‖ ^ 3) * (3 * (⟪rv, K⟫_ℝ / ‖rv‖) ^ 2 - 1) := by
  rfl

/-- Newtonian two-body Keplerian acceleration `-(μ / ‖rv‖^3) • rv`. -/
noncomputable def keplerAccel (μ : ℝ) (rv : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -(μ / ‖rv‖ ^ 3) • rv

/-- Definitional equality for `keplerAccel`. -/
theorem keplerAccel_def (μ : ℝ) (rv : EuclideanSpace ℝ (Fin 3)) :
    keplerAccel μ rv = -(μ / ‖rv‖ ^ 3) • rv := by
  rfl

/-- $J_2$ zonal harmonic perturbation acceleration from Eq. (64):
`-(3 * μ * J₂ * R^2 / (2 * ‖rv‖^4)) • ((1 - 5 * ⟪rhat, K⟫^2) • rhat + (2 * ⟪rhat, K⟫) • K)`
where `rhat = ‖rv‖⁻¹ • rv`. -/
noncomputable def j2PerturbAccel (μ J₂ R : ℝ) (K rv : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -(3 * μ * J₂ * R ^ 2 / (2 * ‖rv‖ ^ 4)) •
    ((1 - 5 * ⟪‖rv‖⁻¹ • rv, K⟫_ℝ ^ 2) • (‖rv‖⁻¹ • rv) +
      (2 * ⟪‖rv‖⁻¹ • rv, K⟫_ℝ) • K)

/-- Definitional equality for `j2PerturbAccel`. -/
theorem j2PerturbAccel_def (μ J₂ R : ℝ) (K rv : EuclideanSpace ℝ (Fin 3)) :
    j2PerturbAccel μ J₂ R K rv =
      -(3 * μ * J₂ * R ^ 2 / (2 * ‖rv‖ ^ 4)) •
        ((1 - 5 * ⟪‖rv‖⁻¹ • rv, K⟫_ℝ ^ 2) • (‖rv‖⁻¹ • rv) +
          (2 * ⟪‖rv‖⁻¹ • rv, K⟫_ℝ) • K) := by
  rfl

/-- Total $J_2$-perturbed Keplerian gravitational acceleration `keplerAccel + j2PerturbAccel`
from Eq. (64). -/
noncomputable def j2TotalAccel (μ J₂ R : ℝ) (K rv : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  keplerAccel μ rv + j2PerturbAccel μ J₂ R K rv

/-- Definitional equality for `j2TotalAccel`. -/
theorem j2TotalAccel_def (μ J₂ R : ℝ) (K rv : EuclideanSpace ℝ (Fin 3)) :
    j2TotalAccel μ J₂ R K rv = keplerAccel μ rv + j2PerturbAccel μ J₂ R K rv := by
  rfl

end PotentialsAndAccels

section CalculusHelpers

private lemma hasFDerivAt_norm_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsqrt := hsq.sqrt hsq_ne
  have hcongr : (fun y : E ↦ √(‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ := by
    ext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [hcongr, Real.sqrt_sq (norm_nonneg x)] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp

private lemma hasFDerivAt_norm_zpow_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℤ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ m) ((m * ‖x‖ ^ (m - 2)) • innerSL ℝ x) x := by
  have hnorm : HasFDerivAt (fun y : E ↦ ‖y‖) ((‖x‖⁻¹) • innerSL ℝ x) x :=
    hasFDerivAt_norm_ne hx
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hzpow : HasDerivAt (fun t : ℝ ↦ t ^ m) ((m : ℝ) * ‖x‖ ^ (m - 1)) ‖x‖ :=
    hasDerivAt_zpow m ‖x‖ (Or.inl hnorm_ne)
  have hcomp := hzpow.comp_hasFDerivAt x hnorm
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hpow : ‖x‖ ^ (m - 1) * ‖x‖⁻¹ = ‖x‖ ^ (m - 2) := by
    rw [← zpow_neg_one, ← zpow_add₀ hnorm_ne]
    ring_nf
  calc
    (m : ℝ) * ‖x‖ ^ (m - 1) * (‖x‖⁻¹ * ⟪x, v⟫_ℝ) =
        (m : ℝ) * (‖x‖ ^ (m - 1) * ‖x‖⁻¹) * ⟪x, v⟫_ℝ := by ring
    _ = (m : ℝ) * ‖x‖ ^ (m - 2) * ⟪x, v⟫_ℝ := by rw [hpow]

private lemma hasFDerivAt_inv_norm_pow_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ (‖y‖ ^ k)⁻¹) ((-(k : ℝ) / ‖x‖ ^ (k + 2)) • innerSL ℝ x) x := by
  have hcomp := hasFDerivAt_norm_zpow_ne (-(k : ℤ)) hx
  have hfun : (fun y : E ↦ ‖y‖ ^ (-(k : ℤ))) = fun y : E ↦ (‖y‖ ^ k)⁻¹ := by
    ext y
    simp [zpow_neg, zpow_natCast]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hpow : ‖x‖ ^ (-(k : ℤ) - 2) = (‖x‖ ^ (k + 2))⁻¹ := by
    have h1 : (-(k : ℤ) - 2) = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, zpow_neg, zpow_natCast]
  rw [Int.cast_neg, Int.cast_natCast, hpow]
  ring

end CalculusHelpers

section PotentialGradients

/-- **Keplerian potential gradient.** For `rv ≠ 0`, the Fréchet derivative of
`keplerPotential μ` at `rv` is `innerSL ℝ (keplerAccel μ rv)`. -/
theorem hasFDerivAt_keplerPotential (μ : ℝ) {rv : EuclideanSpace ℝ (Fin 3)} (hrv : rv ≠ 0) :
    HasFDerivAt (keplerPotential μ) (innerSL ℝ (keplerAccel μ rv)) rv := by
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖⁻¹)
      ((-1 / ‖rv‖ ^ 3) • innerSL ℝ rv) rv := by
    simpa only [pow_one, Nat.cast_one] using hasFDerivAt_inv_norm_pow_ne 1 hrv
  have hfun : keplerPotential μ = fun y ↦ μ * ‖y‖⁻¹ := by
    ext y
    simp [keplerPotential_def, div_eq_mul_inv]
  rw [hfun]
  refine (hinv.const_mul μ).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, keplerAccel_def, real_inner_smul_left]
  ring

/-- **$J_2$ potential gradient.** For `rv ≠ 0`, the Fréchet derivative of
`j2Potential μ J₂ R K` at `rv` is `innerSL ℝ (j2PerturbAccel μ J₂ R K rv)`. -/
theorem hasFDerivAt_j2Potential (μ J₂ R : ℝ) (K : EuclideanSpace ℝ (Fin 3))
    {rv : EuclideanSpace ℝ (Fin 3)} (hrv : rv ≠ 0) :
    HasFDerivAt (j2Potential μ J₂ R K) (innerSL ℝ (j2PerturbAccel μ J₂ R K rv)) rv := by
  have hrnorm : ‖rv‖ ≠ 0 := norm_ne_zero_iff.mpr hrv
  have hinv3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ ^ 3)⁻¹)
      ((-3 / ‖rv‖ ^ 5) • innerSL ℝ rv) rv := by
    simpa using hasFDerivAt_inv_norm_pow_ne 3 hrv
  have hinv5 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ ^ 5)⁻¹)
      ((-5 / ‖rv‖ ^ 7) • innerSL ℝ rv) rv := by
    simpa using hasFDerivAt_inv_norm_pow_ne 5 hrv
  have hdot : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, K⟫_ℝ) (innerSL ℝ K) rv := by
    simpa [real_inner_comm] using (innerSL ℝ K).hasFDerivAt
  have hdot_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, K⟫_ℝ ^ 2)
      ((2 * ⟪rv, K⟫_ℝ) • innerSL ℝ K) rv := by
    simpa [pow_one, smul_smul, mul_comm] using hdot.pow 2
  have hterm1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ ^ 5)⁻¹ * ⟪y, K⟫_ℝ ^ 2)
      ((‖rv‖ ^ 5)⁻¹ • ((2 * ⟪rv, K⟫_ℝ) • innerSL ℝ K) +
        ⟪rv, K⟫_ℝ ^ 2 • ((-5 / ‖rv‖ ^ 7) • innerSL ℝ rv)) rv :=
    hinv5.mul hdot_sq
  let c : ℝ := -(μ * J₂ * R ^ 2) / 2
  have hfun : j2Potential μ J₂ R K =
      fun y ↦ c * (3 * ((‖y‖ ^ 5)⁻¹ * ⟪y, K⟫_ℝ ^ 2) - (‖y‖ ^ 3)⁻¹) := by
    ext y
    simp only [j2Potential_def, c]
    ring
  rw [hfun]
  have hcomb := ((hterm1.const_mul 3).sub hinv3).const_mul c
  refine hcomb.congr_fderiv ?_
  ext v
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, innerSL_apply_apply,
    j2PerturbAccel_def, inner_add_right, real_inner_smul_right, real_inner_comm]
  simp only [c]
  field_simp
  ring

/-- **Total $J_2$-perturbed potential gradient.** For `rv ≠ 0`, the Fréchet derivative of
`keplerPotential μ + j2Potential μ J₂ R K` at `rv` is `innerSL ℝ (j2TotalAccel μ J₂ R K rv)`. -/
theorem hasFDerivAt_j2TotalPotential (μ J₂ R : ℝ) (K : EuclideanSpace ℝ (Fin 3))
    {rv : EuclideanSpace ℝ (Fin 3)} (hrv : rv ≠ 0) :
    HasFDerivAt (fun x ↦ keplerPotential μ x + j2Potential μ J₂ R K x)
      (innerSL ℝ (j2TotalAccel μ J₂ R K rv)) rv := by
  have htot := (hasFDerivAt_keplerPotential μ hrv).add (hasFDerivAt_j2Potential μ J₂ R K hrv)
  refine htot.congr_fderiv ?_
  ext v
  simp [j2TotalAccel_def]

end PotentialGradients

section GravityGradientMatrices

/-- Keplerian gravity-gradient matrix
`(μ / ‖rv‖^3) • (3 • vecMulVec rhat.ofLp rhat.ofLp - 1)` where `rhat = ‖rv‖⁻¹ • rv`. -/
noncomputable def keplerGradMat (μ : ℝ) (rv : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let rhat := ‖rv‖⁻¹ • rv
  (μ / ‖rv‖ ^ 3) • (3 • Matrix.vecMulVec rhat.ofLp rhat.ofLp - 1)

/-- Definitional equality for `keplerGradMat`. -/
theorem keplerGradMat_def (μ : ℝ) (rv : EuclideanSpace ℝ (Fin 3)) :
    keplerGradMat μ rv =
      (μ / ‖rv‖ ^ 3) • (3 • Matrix.vecMulVec (‖rv‖⁻¹ • rv).ofLp (‖rv‖⁻¹ • rv).ofLp - 1) := by
  rfl

/-- $J_2$ perturbation gravity-gradient matrix from Eq. (65):
`-(3 * μ * J₂ * R^2 / (2 * ‖rv‖^5)) • ((1 - 5 * s^2) • 1 + 2 • K Kᵀ`
`+ 5 * (7 * s^2 - 1) • rhat rhatᵀ - 10 * s • (K rhatᵀ + rhat Kᵀ))` where `rhat = ‖rv‖⁻¹ • rv`
and `s = ⟪K, rhat⟫`. -/
noncomputable def j2PerturbGradMat (μ J₂ R : ℝ) (K rv : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let rhat := ‖rv‖⁻¹ • rv
  let s := ⟪K, rhat⟫_ℝ
  (-(3 * μ * J₂ * R ^ 2 / (2 * ‖rv‖ ^ 5))) •
    ((1 - 5 * s ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + 2 • Matrix.vecMulVec K.ofLp K.ofLp +
      (5 * (7 * s ^ 2 - 1)) • Matrix.vecMulVec rhat.ofLp rhat.ofLp -
      (10 * s) • (Matrix.vecMulVec K.ofLp rhat.ofLp + Matrix.vecMulVec rhat.ofLp K.ofLp))

/-- Definitional equality for `j2PerturbGradMat`. -/
theorem j2PerturbGradMat_def (μ J₂ R : ℝ) (K rv : EuclideanSpace ℝ (Fin 3)) :
    j2PerturbGradMat μ J₂ R K rv =
      (-(3 * μ * J₂ * R ^ 2 / (2 * ‖rv‖ ^ 5))) •
        ((1 - 5 * ⟪K, ‖rv‖⁻¹ • rv⟫_ℝ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          2 • Matrix.vecMulVec K.ofLp K.ofLp +
          (5 * (7 * ⟪K, ‖rv‖⁻¹ • rv⟫_ℝ ^ 2 - 1)) •
            Matrix.vecMulVec (‖rv‖⁻¹ • rv).ofLp (‖rv‖⁻¹ • rv).ofLp -
          (10 * ⟪K, ‖rv‖⁻¹ • rv⟫_ℝ) •
            (Matrix.vecMulVec K.ofLp (‖rv‖⁻¹ • rv).ofLp +
              Matrix.vecMulVec (‖rv‖⁻¹ • rv).ofLp K.ofLp)) := by
  rfl

/-- Total $J_2$-perturbed gravity-gradient matrix
`keplerGradMat μ rv + j2PerturbGradMat μ J₂ R K rv`. -/
noncomputable def j2TotalGradMat (μ J₂ R : ℝ) (K rv : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  keplerGradMat μ rv + j2PerturbGradMat μ J₂ R K rv

/-- Definitional equality for `j2TotalGradMat`. -/
theorem j2TotalGradMat_def (μ J₂ R : ℝ) (K rv : EuclideanSpace ℝ (Fin 3)) :
    j2TotalGradMat μ J₂ R K rv = keplerGradMat μ rv + j2PerturbGradMat μ J₂ R K rv := by
  rfl

private lemma toEuclideanLin_vecMulVec_apply (u w v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (Matrix.vecMulVec u.ofLp w.ofLp) v = ⟪w, v⟫_ℝ • u := by
  ext i
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_apply_eq_sum,
    Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma toEuclideanLin_keplerGradMat_apply (μ : ℝ) (rv v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (keplerGradMat μ rv) v =
      (μ / ‖rv‖ ^ 3) • (3 • (⟪‖rv‖⁻¹ • rv, v⟫_ℝ • (‖rv‖⁻¹ • rv)) - v) := by
  rw [keplerGradMat_def, map_smul, map_sub, map_nsmul, Matrix.toLpLin_one,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    toEuclideanLin_vecMulVec_apply]

private lemma toEuclideanLin_j2PerturbGradMat_apply (μ J₂ R : ℝ)
    (K rv v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.toEuclideanLin (j2PerturbGradMat μ J₂ R K rv) v =
      -(3 * μ * J₂ * R ^ 2 / (2 * ‖rv‖ ^ 5)) •
        ((1 - 5 * ⟪K, ‖rv‖⁻¹ • rv⟫_ℝ ^ 2) • v + (2 * ⟪K, v⟫_ℝ) • K +
          (5 * (7 * ⟪K, ‖rv‖⁻¹ • rv⟫_ℝ ^ 2 - 1) * ⟪‖rv‖⁻¹ • rv, v⟫_ℝ) • (‖rv‖⁻¹ • rv) -
          (10 * ⟪K, ‖rv‖⁻¹ • rv⟫_ℝ) •
            (⟪‖rv‖⁻¹ • rv, v⟫_ℝ • K + ⟪K, v⟫_ℝ • (‖rv‖⁻¹ • rv))) := by
  rw [j2PerturbGradMat_def]
  simp only [map_smul, map_sub, map_add, Matrix.toLpLin_one, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    toEuclideanLin_vecMulVec_apply, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat,
    mul_assoc]

/-- **Keplerian gravity-gradient Fréchet derivative.** For `rv ≠ 0`, the Fréchet derivative of
`keplerAccel μ` at `rv` is `(keplerGradMat μ rv).toEuclideanLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_keplerAccel (μ : ℝ) {rv : EuclideanSpace ℝ (Fin 3)} (hrv : rv ≠ 0) :
    HasFDerivAt (keplerAccel μ)
      (Matrix.toEuclideanLin (keplerGradMat μ rv)).toContinuousLinearMap rv := by
  have hinv3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ ^ 3)⁻¹)
      ((-3 / ‖rv‖ ^ 5) • innerSL ℝ rv) rv := by
    simpa using hasFDerivAt_inv_norm_pow_ne 3 hrv
  have hfun : keplerAccel μ = fun y ↦ (-μ * (‖y‖ ^ 3)⁻¹) • y := by
    ext y i
    simp [keplerAccel_def, div_eq_mul_inv]
  rw [hfun]
  have hsmul := (hinv3.const_mul (-μ)).smul (hasFDerivAt_id rv)
  refine hsmul.congr_fderiv ?_
  ext v i
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply,
    toEuclideanLin_keplerGradMat_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, real_inner_smul_left, id_eq]
  have hnorm_ne : ‖rv‖ ≠ 0 := norm_ne_zero_iff.mpr hrv
  field_simp
  ring

/-- **$J_2$ perturbation gravity-gradient Fréchet derivative.** For `rv ≠ 0`, the Fréchet
derivative of `j2PerturbAccel μ J₂ R K` at `rv` is
`(j2PerturbGradMat μ J₂ R K rv).toEuclideanLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_j2PerturbAccel (μ J₂ R : ℝ) (K : EuclideanSpace ℝ (Fin 3))
    {rv : EuclideanSpace ℝ (Fin 3)} (hrv : rv ≠ 0) :
    HasFDerivAt (j2PerturbAccel μ J₂ R K)
      (Matrix.toEuclideanLin (j2PerturbGradMat μ J₂ R K rv)).toContinuousLinearMap rv := by
  have hnorm_ne : ‖rv‖ ≠ 0 := norm_ne_zero_iff.mpr hrv
  have hinv5 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ ^ 5)⁻¹)
      ((-5 / ‖rv‖ ^ 7) • innerSL ℝ rv) rv := by
    simpa using hasFDerivAt_inv_norm_pow_ne 5 hrv
  have hinv7 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ ^ 7)⁻¹)
      ((-7 / ‖rv‖ ^ 9) • innerSL ℝ rv) rv := by
    simpa using hasFDerivAt_inv_norm_pow_ne 7 hrv
  have hdot : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, K⟫_ℝ) (innerSL ℝ K) rv := by
    simpa [real_inner_comm] using (innerSL ℝ K).hasFDerivAt
  have hdot_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, K⟫_ℝ ^ 2)
      ((2 * ⟪rv, K⟫_ℝ) • innerSL ℝ K) rv := by
    simpa [pow_one, smul_smul, mul_comm] using hdot.pow 2
  let c : ℝ := -(3 * μ * J₂ * R ^ 2 / 2)
  have hfun : j2PerturbAccel μ J₂ R K = fun y ↦
      c • ((‖y‖ ^ 5)⁻¹ • y -
        (5 * ((‖y‖ ^ 7)⁻¹ * ⟪y, K⟫_ℝ ^ 2)) • y +
        (2 * ((‖y‖ ^ 5)⁻¹ * ⟪y, K⟫_ℝ)) • K) := by
    ext y i
    simp only [j2PerturbAccel_def, c, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
      smul_eq_mul, real_inner_smul_left]
    ring
  rw [hfun]
  have h1 := hinv5.smul (hasFDerivAt_id rv)
  have h2 := ((hinv7.mul hdot_sq).const_mul 5).smul (hasFDerivAt_id rv)
  have h3 := ((hinv5.mul hdot).const_mul 2).smul_const K
  have htot := ((h1.sub h2).add h3).const_smul c
  refine htot.congr_fderiv ?_
  ext v i
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', innerSL_apply_apply,
    toEuclideanLin_j2PerturbGradMat_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
    smul_eq_mul, real_inner_smul_right, real_inner_comm, id_eq, Pi.mul_apply]
  simp only [c]
  field_simp
  ring

/-- **Total $J_2$-perturbed gravity-gradient Fréchet derivative.** For `rv ≠ 0`, the Fréchet
derivative of `j2TotalAccel μ J₂ R K` at `rv` is
`(j2TotalGradMat μ J₂ R K rv).toEuclideanLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_j2TotalAccel (μ J₂ R : ℝ) (K : EuclideanSpace ℝ (Fin 3))
    {rv : EuclideanSpace ℝ (Fin 3)} (hrv : rv ≠ 0) :
    HasFDerivAt (j2TotalAccel μ J₂ R K)
      (Matrix.toEuclideanLin (j2TotalGradMat μ J₂ R K rv)).toContinuousLinearMap rv := by
  have htot := (hasFDerivAt_keplerAccel μ hrv).add (hasFDerivAt_j2PerturbAccel μ J₂ R K hrv)
  refine htot.congr_fderiv ?_
  ext v
  simp [j2TotalGradMat_def]

end GravityGradientMatrices

section SymmetryAndHarmonicity

/-- Symmetry of the Keplerian gravity-gradient matrix `keplerGradMat μ rv`. -/
theorem isSymm_keplerGradMat (μ : ℝ) (rv : EuclideanSpace ℝ (Fin 3)) :
    (keplerGradMat μ rv).IsSymm := by
  rw [keplerGradMat_def]
  refine Matrix.IsSymm.smul ?_ _
  refine Matrix.IsSymm.sub ?_ Matrix.isSymm_one
  refine Matrix.IsSymm.smul ?_ _
  exact Matrix.IsSymm.ext fun i j ↦ mul_comm _ _

/-- Symmetry of the $J_2$ perturbation gravity-gradient matrix `j2PerturbGradMat μ J₂ R K rv`. -/
theorem isSymm_j2PerturbGradMat (μ J₂ R : ℝ) (K rv : EuclideanSpace ℝ (Fin 3)) :
    (j2PerturbGradMat μ J₂ R K rv).IsSymm := by
  rw [j2PerturbGradMat_def]
  refine Matrix.IsSymm.smul ?_ _
  refine Matrix.IsSymm.sub ?_ ?_
  · refine Matrix.IsSymm.add ?_ ?_
    · refine Matrix.IsSymm.add ?_ ?_
      · exact Matrix.IsSymm.smul Matrix.isSymm_one _
      · exact Matrix.IsSymm.smul (Matrix.IsSymm.ext fun i j ↦ mul_comm _ _) _
    · refine Matrix.IsSymm.smul ?_ _
      exact Matrix.IsSymm.ext fun i j ↦ mul_comm _ _
  · refine Matrix.IsSymm.smul ?_ _
    exact Matrix.IsSymm.ext fun i j ↦ by simp [Matrix.vecMulVec_apply]; ring

/-- Symmetry of the total $J_2$-perturbed gravity-gradient matrix `j2TotalGradMat μ J₂ R K rv`. -/
theorem isSymm_j2TotalGradMat (μ J₂ R : ℝ) (K rv : EuclideanSpace ℝ (Fin 3)) :
    (j2TotalGradMat μ J₂ R K rv).IsSymm :=
  (isSymm_keplerGradMat μ rv).add (isSymm_j2PerturbGradMat μ J₂ R K rv)

private lemma dotProduct_self_ofLp (v : EuclideanSpace ℝ (Fin 3)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private lemma dotProduct_ofLp_eq_inner (u v : EuclideanSpace ℝ (Fin 3)) :
    u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℝ := by
  simp [dotProduct, PiLp.inner_apply, mul_comm]

/-- **Harmonicity (Laplace equation) of the Keplerian potential.** For `rv ≠ 0`,
`keplerGradMat μ rv` is traceless (`trace = 0`). -/
theorem trace_keplerGradMat (μ : ℝ) {rv : EuclideanSpace ℝ (Fin 3)} (hrv : rv ≠ 0) :
    (keplerGradMat μ rv).trace = 0 := by
  have hnorm_ne : ‖rv‖ ≠ 0 := norm_ne_zero_iff.mpr hrv
  have hrhat_sq : (‖rv‖⁻¹ • rv).ofLp ⬝ᵥ (‖rv‖⁻¹ • rv).ofLp = 1 := by
    rw [dotProduct_self_ofLp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnorm_ne, one_pow]
  rw [keplerGradMat_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_vecMulVec, Matrix.trace_one, Fintype.card_fin, hrhat_sq]
  norm_num

/-- **Harmonicity (Laplace equation) of the $J_2$ potential.** For `rv ≠ 0` and unit polar axis
`‖K‖ = 1`, `j2PerturbGradMat μ J₂ R K rv` is traceless (`trace = 0`). -/
theorem trace_j2PerturbGradMat (μ J₂ R : ℝ) {K rv : EuclideanSpace ℝ (Fin 3)}
    (hK : ‖K‖ = 1) (hrv : rv ≠ 0) :
    (j2PerturbGradMat μ J₂ R K rv).trace = 0 := by
  have hnorm_ne : ‖rv‖ ≠ 0 := norm_ne_zero_iff.mpr hrv
  have hrhat_sq : (‖rv‖⁻¹ • rv).ofLp ⬝ᵥ (‖rv‖⁻¹ • rv).ofLp = 1 := by
    rw [dotProduct_self_ofLp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnorm_ne, one_pow]
  have hK_sq : K.ofLp ⬝ᵥ K.ofLp = 1 := by
    rw [dotProduct_self_ofLp, hK, one_pow]
  have hKr : K.ofLp ⬝ᵥ (‖rv‖⁻¹ • rv).ofLp = ⟪K, ‖rv‖⁻¹ • rv⟫_ℝ :=
    dotProduct_ofLp_eq_inner _ _
  have hrK : (‖rv‖⁻¹ • rv).ofLp ⬝ᵥ K.ofLp = ⟪K, ‖rv‖⁻¹ • rv⟫_ℝ := by
    rw [dotProduct_comm, hKr]
  simp only [j2PerturbGradMat_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_one, Fintype.card_fin, Matrix.trace_vecMulVec, smul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  rw [hK_sq, hrhat_sq, hKr, hrK]
  ring

/-- **Harmonicity (Laplace equation) of the total $J_2$-perturbed potential.** For `rv ≠ 0` and
unit polar axis `‖K‖ = 1`, `j2TotalGradMat μ J₂ R K rv` is traceless (`trace = 0`). -/
theorem trace_j2TotalGradMat (μ J₂ R : ℝ) {K rv : EuclideanSpace ℝ (Fin 3)}
    (hK : ‖K‖ = 1) (hrv : rv ≠ 0) :
    (j2TotalGradMat μ J₂ R K rv).trace = 0 := by
  rw [j2TotalGradMat_def, Matrix.trace_add, trace_keplerGradMat μ hrv,
    trace_j2PerturbGradMat μ J₂ R hK hrv, add_zero]

/-- **Counterexample showing Eq. (65) omits the Newtonian two-body gravity-gradient term.**
Whenever `μ ≠ 0` and `rv ≠ 0`, `j2PerturbGradMat μ J₂ R K rv` is NOT the Fréchet derivative of
`j2TotalAccel μ J₂ R K` at `rv`, because `keplerGradMat μ rv` evaluates on `rv` to
`(2 * μ / ‖rv‖^3) • rv ≠ 0`. -/
theorem not_hasFDerivAt_j2TotalAccel_j2PerturbGradMat {μ : ℝ} (J₂ R : ℝ)
    (K : EuclideanSpace ℝ (Fin 3)) {rv : EuclideanSpace ℝ (Fin 3)} (hμ : μ ≠ 0) (hrv : rv ≠ 0) :
    ¬ HasFDerivAt (j2TotalAccel μ J₂ R K)
        (Matrix.toEuclideanLin (j2PerturbGradMat μ J₂ R K rv)).toContinuousLinearMap rv := by
  intro hbad
  have hgood := hasFDerivAt_j2TotalAccel μ J₂ R K hrv
  have heq := hgood.unique hbad
  have hdiff : Matrix.toEuclideanLin (keplerGradMat μ rv) rv = 0 := by
    have hclm := DFunLike.congr_fun heq rv
    simp only [LinearMap.coe_toContinuousLinearMap', j2TotalGradMat_def, map_add] at hclm
    exact add_eq_right.mp hclm
  have hnorm_ne : ‖rv‖ ≠ 0 := norm_ne_zero_iff.mpr hrv
  have heval : Matrix.toEuclideanLin (keplerGradMat μ rv) rv = (2 * μ / ‖rv‖ ^ 3) • rv := by
    rw [toEuclideanLin_keplerGradMat_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
      smul_smul, ← Nat.cast_smul_eq_nsmul ℝ 3, Nat.cast_ofNat, smul_smul]
    have hcoeff : 3 * (‖rv‖⁻¹ * ‖rv‖ ^ 2 * ‖rv‖⁻¹) = 3 := by
      field_simp
    rw [hcoeff]
    calc
      (μ / ‖rv‖ ^ 3) • ((3 : ℝ) • rv - rv) = (μ / ‖rv‖ ^ 3) • ((3 - 1 : ℝ) • rv) := by
        congr 1
        rw [sub_smul, one_smul]
      _ = (2 * μ / ‖rv‖ ^ 3) • rv := by
        rw [smul_smul]
        congr 1
        ring
  rw [heval, smul_eq_zero] at hdiff
  rcases hdiff with hc | hrv0
  · have hpos : (0 : ℝ) < ‖rv‖ ^ 3 := pow_pos (norm_pos_iff.mpr hrv) 3
    have h2μ : 2 * μ = 0 := (div_eq_zero_iff.mp hc).resolve_right hpos.ne'
    exact hμ (mul_eq_zero.mp h2μ |>.resolve_left two_ne_zero)
  · exact hrv hrv0

end SymmetryAndHarmonicity

section JerkAndEnergy

/-- **$J_2$ perturbation jerk by the chain rule.** If `HasDerivAt r v t` and `r t ≠ 0`, then
`fun s ↦ j2PerturbAccel μ J₂ R K (r s)` has derivative `(j2PerturbGradMat μ J₂ R K (r t)) v`
at `t`. -/
theorem hasDerivAt_j2PerturbAccel_comp (μ J₂ R : ℝ) (K : EuclideanSpace ℝ (Fin 3))
    {r : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt r v t) (hrt : r t ≠ 0) :
    HasDerivAt (fun s ↦ j2PerturbAccel μ J₂ R K (r s))
      (Matrix.toEuclideanLin (j2PerturbGradMat μ J₂ R K (r t)) v) t :=
  (hasFDerivAt_j2PerturbAccel μ J₂ R K hrt).comp_hasDerivAt t hr

/-- **Total $J_2$-perturbed jerk identity (repaired Eq. (66)).** If
`HasDerivAt r v t` and `r t ≠ 0`, then `fun s ↦ j2TotalAccel μ J₂ R K (r s)` has derivative
`(j2TotalGradMat μ J₂ R K (r t)) v` at `t`. -/
theorem hasDerivAt_j2TotalAccel_comp (μ J₂ R : ℝ) (K : EuclideanSpace ℝ (Fin 3))
    {r : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt r v t) (hrt : r t ≠ 0) :
    HasDerivAt (fun s ↦ j2TotalAccel μ J₂ R K (r s))
      (Matrix.toEuclideanLin (j2TotalGradMat μ J₂ R K (r t)) v) t :=
  (hasFDerivAt_j2TotalAccel μ J₂ R K hrt).comp_hasDerivAt t hr

/-- **Specific mechanical energy conservation in the $J_2$-perturbed Kepler problem.** Along any
orbit satisfying `r'(t) = v(t)` and `v'(t) = j2TotalAccel μ J₂ R K (r t)` with `r t ≠ 0`, the
specific mechanical energy
`(1 / 2) * ‖v s‖^2 - (keplerPotential μ (r s) + j2Potential μ J₂ R K (r s))` has zero time
derivative at `t`. -/
theorem hasDerivAt_specificEnergy_j2Total (μ J₂ R : ℝ) (K : EuclideanSpace ℝ (Fin 3))
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt r (v t) t) (hv : HasDerivAt v (j2TotalAccel μ J₂ R K (r t)) t)
    (hrt : r t ≠ 0) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2 -
      (keplerPotential μ (r s) + j2Potential μ J₂ R K (r s))) 0 t := by
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2)
      (⟪v t, j2TotalAccel μ J₂ R K (r t)⟫_ℝ) t := by
    have hnsq := (hv.norm_sq).const_mul (1 / 2 : ℝ)
    convert hnsq using 1
    ring
  have hpot : HasDerivAt (fun s ↦ keplerPotential μ (r s) + j2Potential μ J₂ R K (r s))
      (⟪j2TotalAccel μ J₂ R K (r t), v t⟫_ℝ) t := by
    change HasDerivAt ((fun x ↦ keplerPotential μ x + j2Potential μ J₂ R K x) ∘ r)
      ((innerSL ℝ (j2TotalAccel μ J₂ R K (r t))) (v t)) t
    exact (hasFDerivAt_j2TotalPotential μ J₂ R K hrt).comp_hasDerivAt t hr
  have henergy := hkin.sub hpot
  convert henergy using 1
  rw [real_inner_comm (v t) _, sub_self]

end JerkAndEnergy

section EarthOrbitWitness

/-- **Concrete Earth-orbit witness.** Instantiates `μ = 1`, `J₂ = 1 / 1000`, `R = 1`, polar axis
`K = !₂[0, 0, 1]`, and position `rv = !₂[1, 0, 1]` (`‖rv‖ = √2 ≠ 0`), jointly verifying potential
gradients, gravity-gradient derivatives, symmetry, tracelessness, discrepancy counterexample,
chain-rule jerk, and mechanical energy conservation. -/
theorem earthOrbit_j2_witness :
    let μ : ℝ := 1
    let J₂ : ℝ := 1 / 1000
    let R : ℝ := 1
    let K : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    let rv : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1]
    let v : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]
    let r : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ rv + t • v
    let vel : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ v + t • j2TotalAccel μ J₂ R K rv
    ‖K‖ = 1 ∧ rv ≠ 0 ∧
      HasFDerivAt (keplerPotential μ) (innerSL ℝ (keplerAccel μ rv)) rv ∧
      HasFDerivAt (j2Potential μ J₂ R K) (innerSL ℝ (j2PerturbAccel μ J₂ R K rv)) rv ∧
      HasFDerivAt (fun x ↦ keplerPotential μ x + j2Potential μ J₂ R K x)
        (innerSL ℝ (j2TotalAccel μ J₂ R K rv)) rv ∧
      HasFDerivAt (keplerAccel μ)
        (Matrix.toEuclideanLin (keplerGradMat μ rv)).toContinuousLinearMap rv ∧
      HasFDerivAt (j2PerturbAccel μ J₂ R K)
        (Matrix.toEuclideanLin (j2PerturbGradMat μ J₂ R K rv)).toContinuousLinearMap rv ∧
      HasFDerivAt (j2TotalAccel μ J₂ R K)
        (Matrix.toEuclideanLin (j2TotalGradMat μ J₂ R K rv)).toContinuousLinearMap rv ∧
      (keplerGradMat μ rv).IsSymm ∧
      (j2PerturbGradMat μ J₂ R K rv).IsSymm ∧
      (j2TotalGradMat μ J₂ R K rv).IsSymm ∧
      (keplerGradMat μ rv).trace = 0 ∧
      (j2PerturbGradMat μ J₂ R K rv).trace = 0 ∧
      (j2TotalGradMat μ J₂ R K rv).trace = 0 ∧
      ¬ HasFDerivAt (j2TotalAccel μ J₂ R K)
          (Matrix.toEuclideanLin (j2PerturbGradMat μ J₂ R K rv)).toContinuousLinearMap rv ∧
      HasDerivAt (fun s ↦ j2TotalAccel μ J₂ R K (r s))
        (Matrix.toEuclideanLin (j2TotalGradMat μ J₂ R K (r 0)) v) 0 ∧
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖vel s‖ ^ 2 -
        (keplerPotential μ (r s) + j2Potential μ J₂ R K (r s))) 0 0 := by
  intro μ J₂ R K rv v r vel
  have hK : ‖K‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [K, Fin.sum_univ_three]
  have hrv : rv ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
    simp [rv] at hcoord
  have hr0 : r 0 = rv := by simp [r]
  have hvel0 : vel 0 = v := by simp [vel]
  have hr_deriv : HasDerivAt r (vel 0) 0 := by
    rw [hvel0]
    simpa [r] using ((hasDerivAt_const 0 rv).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v))
  have hvel_deriv : HasDerivAt vel (j2TotalAccel μ J₂ R K (r 0)) 0 := by
    rw [hr0]
    simpa [vel] using ((hasDerivAt_const 0 v).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (j2TotalAccel μ J₂ R K rv)))
  have hr0_ne : r 0 ≠ 0 := by simpa [hr0] using hrv
  have hjerk : HasDerivAt (fun s ↦ j2TotalAccel μ J₂ R K (r s))
      (Matrix.toEuclideanLin (j2TotalGradMat μ J₂ R K (r 0)) v) 0 := by
    simpa [hvel0] using hasDerivAt_j2TotalAccel_comp μ J₂ R K hr_deriv hr0_ne
  refine ⟨hK, hrv,
    hasFDerivAt_keplerPotential μ hrv,
    hasFDerivAt_j2Potential μ J₂ R K hrv,
    hasFDerivAt_j2TotalPotential μ J₂ R K hrv,
    hasFDerivAt_keplerAccel μ hrv,
    hasFDerivAt_j2PerturbAccel μ J₂ R K hrv,
    hasFDerivAt_j2TotalAccel μ J₂ R K hrv,
    isSymm_keplerGradMat μ rv,
    isSymm_j2PerturbGradMat μ J₂ R K rv,
    isSymm_j2TotalGradMat μ J₂ R K rv,
    trace_keplerGradMat μ hrv,
    trace_j2PerturbGradMat μ J₂ R hK hrv,
    trace_j2TotalGradMat μ J₂ R hK hrv,
    not_hasFDerivAt_j2TotalAccel_j2PerturbGradMat J₂ R K one_ne_zero hrv,
    hjerk,
    hasDerivAt_specificEnergy_j2Total μ J₂ R K hr_deriv hvel_deriv hr0_ne⟩

end EarthOrbitWitness

end Papers.arxiv_2112_02678
