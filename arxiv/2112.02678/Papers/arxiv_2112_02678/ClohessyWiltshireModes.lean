module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ethan R. Burnett and Hanspeter Schaub, "Spacecraft Relative Motion Dynamics and Control Using
Fundamental Solution Constants", arXiv:2112.02678 (v1), https://arxiv.org/abs/2112.02678.
Original paper copyright (c) 2021 Ethan R. Burnett and Hanspeter Schaub, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.ClohessyWiltshire
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Clohessy–Wiltshire Fundamental Modal Solutions and Control Input Matrix

Formalization of the real-valued Clohessy–Wiltshire (CW) fundamental modal decomposition for a
circular chief orbit of mean motion $n \neq 0$, reusing `Dynamics.cwGenerator`, `Dynamics.cwSTM`,
and `Dynamics.cwThrustInputMat` from `PaperLib.Optimization.Control.ClohessyWiltshire`.

## Main declarations

- `cwModalMatrix`, `cwMode`, `cwModalState`, `cwModalState_eq_sum`: $6 \times 6$ fundamental modal
  matrix $\Psi_{\mathrm{CW}}(n, t)$, modal columns $\psi_i(t)$, and superposition
  $x_{\mathrm{CW}}(t) = \sum_i c_i \psi_i(t)$.
- `cwModalConstants`, `cwModalMatrixZeroInv`, `cwModalMatrixInv`, `cwModalMatrix_eq_cwSTM_mul_zero`,
  `cwModalMatrix_mul_inv`, `cwModalMatrixInv_mul`, `isUnit_cwModalMatrix`, `cwModalMatrix_inv_eq`,
  `det_cwModalMatrix`: modal constants $c = \Psi_{\mathrm{CW}}(0)^{-1} x_0$, inverse
  $\Psi_{\mathrm{CW}}(t)^{-1} = \Psi_{\mathrm{CW}}(0)^{-1} \Phi_{\mathrm{CW}}(-t)$, `Dynamics.cwSTM`
  factorization, and constant determinant $\det \Psi_{\mathrm{CW}}(n, t) = 4 / (3 n^2)$.
- `hasDerivAt_cwModalMatrix_entry`, `hasDerivAt_cwModalMatrix`, `hasDerivAt_cwMode`,
  `hasDerivAt_cwModalState`, `eq_cwModalState_of_hasDerivAt`: fundamental ODEs and
  uniqueness/completeness of CW modal solutions.
- `cwMode_outOfPlane_planar_zero`, `cwMode_planar_outOfPlane_zero`, `cwModalState_periodic_iff`,
  `cwModalConstants_drift_eq_zero_iff`, `cwModalState_periodic_iff_no_drift`,
  `cw_nodrift_nonlinear_energy_ne`, `cwMode_zero_eq`, `cwMode_one_radial`, `cwMode_one_alongTrack`,
  `cwMode_two_ellipse`, `cwMode_three_ellipse`, `cwMode_oscillatory_ellipse`: decoupling,
  periodicity, linearized no-drift condition $\dot{y}_0 + 2 n x_0 = 0$, nonlinear energy
  discrepancy, and mode shapes.
- `cwControlInputMatrix`, `cwControlInputClosedForm`, `cwControlInputMatrix_eq_closedForm`,
  `cwControlInputMatrix_row_one`, `hasDerivAt_cwModalConstants_controlled`: modal control input
  matrix $B_c(t) = \Psi_{\mathrm{CW}}(t)^{-1} B_x$ (with constant drift row $[0, -3, 0]$) and
  variation-of-parameters equation $\dot{c} = B_c(t) u(t)$.
- `witness_cwModal_leo`: concrete circular-orbit witness at $n = 10^{-3}\,\mathrm{rad/s}$.

## Source correspondence

Formalized from `Burnett_JGCD_arXiv_winter2021.tex` (`arXiv:2112.02678v1`):
- Eq. (14): `cwModalState`, `cwModalState_eq_sum`.
- Eq. (15): `cwModalMatrix`, `cwMode`, `cwModalMatrix_eq_cwSTM_mul_zero`,
  `hasDerivAt_cwModalMatrix`, `det_cwModalMatrix`.
- Eq. (16): `cwModalConstants`, `cwModalMatrixZeroInv`, `cwModalMatrixInv`,
  `cwModalMatrix_zero_mulVec_cwModalConstants`, `cwModalConstants_cwModalMatrix_zero_mulVec`,
  `cwModalMatrix_inv_eq`.
- Eqs. (31), (52): `cwControlInputMatrix`, `cwControlInputClosedForm`,
  `cwControlInputMatrix_eq_closedForm`, `cwControlInputMatrix_row_one`,
  `hasDerivAt_cwModalConstants_controlled`.
- Section 4.1 (linearized CW no-drift condition $\dot{y} + 2 n x = 0$ vs. $\delta a = 0$):
  `cwModalState_periodic_iff`, `cwModalConstants_drift_eq_zero_iff`,
  `cwModalState_periodic_iff_no_drift`, `cw_nodrift_nonlinear_energy_ne`.
-/

public section

namespace Papers.arxiv_2112_02678

open Matrix

/-! ### Clohessy–Wiltshire fundamental modal matrix and modal superposition -/

section ModalMatrix

/-- Real-valued $6 \times 6$ Clohessy–Wiltshire fundamental modal matrix $\Psi_{\mathrm{CW}}(n, t)$
for chief circular-orbit mean motion $n$ and elapsed time $t$. -/
noncomputable def cwModalMatrix (n t : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then -(2 / (3 * n))
    else if i.1 = 0 ∧ j.1 = 2 then -(Real.cos (n * t) / n)
    else if i.1 = 0 ∧ j.1 = 3 then Real.sin (n * t) / n
    else if i.1 = 1 ∧ j.1 = 0 then 1
    else if i.1 = 1 ∧ j.1 = 1 then t
    else if i.1 = 1 ∧ j.1 = 2 then 2 * Real.sin (n * t) / n
    else if i.1 = 1 ∧ j.1 = 3 then 2 * Real.cos (n * t) / n
    else if i.1 = 2 ∧ j.1 = 4 then 2 * Real.sin (n * t) / n
    else if i.1 = 2 ∧ j.1 = 5 then 2 * Real.cos (n * t) / n
    else if i.1 = 3 ∧ j.1 = 2 then Real.sin (n * t)
    else if i.1 = 3 ∧ j.1 = 3 then Real.cos (n * t)
    else if i.1 = 4 ∧ j.1 = 1 then 1
    else if i.1 = 4 ∧ j.1 = 2 then 2 * Real.cos (n * t)
    else if i.1 = 4 ∧ j.1 = 3 then -(2 * Real.sin (n * t))
    else if i.1 = 5 ∧ j.1 = 4 then 2 * Real.cos (n * t)
    else if i.1 = 5 ∧ j.1 = 5 then -(2 * Real.sin (n * t))
    else 0

/-- Definitional characterization of `cwModalMatrix`. -/
theorem cwModalMatrix_def (n t : ℝ) : cwModalMatrix n t = Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then -(2 / (3 * n))
    else if i.1 = 0 ∧ j.1 = 2 then -(Real.cos (n * t) / n)
    else if i.1 = 0 ∧ j.1 = 3 then Real.sin (n * t) / n
    else if i.1 = 1 ∧ j.1 = 0 then 1
    else if i.1 = 1 ∧ j.1 = 1 then t
    else if i.1 = 1 ∧ j.1 = 2 then 2 * Real.sin (n * t) / n
    else if i.1 = 1 ∧ j.1 = 3 then 2 * Real.cos (n * t) / n
    else if i.1 = 2 ∧ j.1 = 4 then 2 * Real.sin (n * t) / n
    else if i.1 = 2 ∧ j.1 = 5 then 2 * Real.cos (n * t) / n
    else if i.1 = 3 ∧ j.1 = 2 then Real.sin (n * t)
    else if i.1 = 3 ∧ j.1 = 3 then Real.cos (n * t)
    else if i.1 = 4 ∧ j.1 = 1 then 1
    else if i.1 = 4 ∧ j.1 = 2 then 2 * Real.cos (n * t)
    else if i.1 = 4 ∧ j.1 = 3 then -(2 * Real.sin (n * t))
    else if i.1 = 5 ∧ j.1 = 4 then 2 * Real.cos (n * t)
    else if i.1 = 5 ∧ j.1 = 5 then -(2 * Real.sin (n * t))
    else 0 := by rfl

@[simp, grind =]
lemma cwModalMatrix_apply (n t : ℝ) (i j : Fin 6) : cwModalMatrix n t i j =
    if i.1 = 0 ∧ j.1 = 1 then -(2 / (3 * n))
    else if i.1 = 0 ∧ j.1 = 2 then -(Real.cos (n * t) / n)
    else if i.1 = 0 ∧ j.1 = 3 then Real.sin (n * t) / n
    else if i.1 = 1 ∧ j.1 = 0 then 1
    else if i.1 = 1 ∧ j.1 = 1 then t
    else if i.1 = 1 ∧ j.1 = 2 then 2 * Real.sin (n * t) / n
    else if i.1 = 1 ∧ j.1 = 3 then 2 * Real.cos (n * t) / n
    else if i.1 = 2 ∧ j.1 = 4 then 2 * Real.sin (n * t) / n
    else if i.1 = 2 ∧ j.1 = 5 then 2 * Real.cos (n * t) / n
    else if i.1 = 3 ∧ j.1 = 2 then Real.sin (n * t)
    else if i.1 = 3 ∧ j.1 = 3 then Real.cos (n * t)
    else if i.1 = 4 ∧ j.1 = 1 then 1
    else if i.1 = 4 ∧ j.1 = 2 then 2 * Real.cos (n * t)
    else if i.1 = 4 ∧ j.1 = 3 then -(2 * Real.sin (n * t))
    else if i.1 = 5 ∧ j.1 = 4 then 2 * Real.cos (n * t)
    else if i.1 = 5 ∧ j.1 = 5 then -(2 * Real.sin (n * t))
    else 0 := by rfl

/-- The $i$-th Clohessy–Wiltshire fundamental mode $\psi_{\mathrm{CW}, i}(n, t)$ (column $i$ of
`cwModalMatrix`). -/
noncomputable def cwMode (n : ℝ) (i : Fin 6) (t : ℝ) : Fin 6 → ℝ := fun j ↦ cwModalMatrix n t j i

/-- Definitional characterization of `cwMode`. -/
theorem cwMode_def (n : ℝ) (i : Fin 6) (t : ℝ) :
    cwMode n i t = fun j ↦ cwModalMatrix n t j i := by rfl

@[simp, grind =]
lemma cwMode_apply (n : ℝ) (i : Fin 6) (t : ℝ) (j : Fin 6) :
    cwMode n i t j = cwModalMatrix n t j i := by rfl

/-- Linear modal superposition $x_{\mathrm{CW}}(t) = \Psi_{\mathrm{CW}}(n, t) c$ for modal
constants $c \in \mathbb{R}^6$. -/
noncomputable def cwModalState (n : ℝ) (c : Fin 6 → ℝ) (t : ℝ) : Fin 6 → ℝ := cwModalMatrix n t *ᵥ c

/-- Definitional characterization of `cwModalState`. -/
theorem cwModalState_def (n : ℝ) (c : Fin 6 → ℝ) (t : ℝ) :
    cwModalState n c t = cwModalMatrix n t *ᵥ c := by rfl

@[simp, grind =]
lemma cwModalState_apply (n : ℝ) (c : Fin 6 → ℝ) (t : ℝ) (j : Fin 6) :
    cwModalState n c t j = ∑ i : Fin 6, cwModalMatrix n t j i * c i := by rfl

/-- Modal superposition identity $x_{\mathrm{CW}}(t) = \sum_{i=0}^{5} c_i \psi_i(t)$. -/
theorem cwModalState_eq_sum (n : ℝ) (c : Fin 6 → ℝ) (t : ℝ) :
    cwModalState n c t = ∑ i : Fin 6, c i • cwMode n i t := by
  ext j
  simp only [cwModalState_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cwMode_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end ModalMatrix

/-! ### Initial modal constants, exact inverse matrix, STM factorization, and determinant -/

section ModalConstantsAndInverse

/-- Clohessy–Wiltshire modal constants $c = \Psi_{\mathrm{CW}}(n, 0)^{-1} x_0$ expressed in terms
of the initial relative state $x_0 = (x_0, y_0, z_0, \dot{x}_0, \dot{y}_0, \dot{z}_0)^T$. -/
noncomputable def cwModalConstants (n : ℝ) (x₀ : Fin 6 → ℝ) : Fin 6 → ℝ := fun i ↦
  if i.1 = 0 then x₀ 1 - (2 / n) * x₀ 3
  else if i.1 = 1 then -(6 * n) * x₀ 0 - 3 * x₀ 4
  else if i.1 = 2 then 3 * n * x₀ 0 + 2 * x₀ 4
  else if i.1 = 3 then x₀ 3
  else if i.1 = 4 then x₀ 5 / 2
  else (n / 2) * x₀ 2

/-- Definitional characterization of `cwModalConstants`. -/
theorem cwModalConstants_def (n : ℝ) (x₀ : Fin 6 → ℝ) :
    cwModalConstants n x₀ = fun i ↦
      if i.1 = 0 then x₀ 1 - (2 / n) * x₀ 3
      else if i.1 = 1 then -(6 * n) * x₀ 0 - 3 * x₀ 4
      else if i.1 = 2 then 3 * n * x₀ 0 + 2 * x₀ 4
      else if i.1 = 3 then x₀ 3
      else if i.1 = 4 then x₀ 5 / 2
      else (n / 2) * x₀ 2 := by rfl

@[simp, grind =]
lemma cwModalConstants_apply (n : ℝ) (x₀ : Fin 6 → ℝ) (i : Fin 6) :
    cwModalConstants n x₀ i =
      if i.1 = 0 then x₀ 1 - (2 / n) * x₀ 3
      else if i.1 = 1 then -(6 * n) * x₀ 0 - 3 * x₀ 4
      else if i.1 = 2 then 3 * n * x₀ 0 + 2 * x₀ 4
      else if i.1 = 3 then x₀ 3
      else if i.1 = 4 then x₀ 5 / 2
      else (n / 2) * x₀ 2 := by rfl

/-- Exact matrix representation $\Psi_{\mathrm{CW}}(n, 0)^{-1}$ of `cwModalConstants`. -/
noncomputable def cwModalMatrixZeroInv (n : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 1 then 1
    else if i.1 = 0 ∧ j.1 = 3 then -(2 / n)
    else if i.1 = 1 ∧ j.1 = 0 then -(6 * n)
    else if i.1 = 1 ∧ j.1 = 4 then -3
    else if i.1 = 2 ∧ j.1 = 0 then 3 * n
    else if i.1 = 2 ∧ j.1 = 4 then 2
    else if i.1 = 3 ∧ j.1 = 3 then 1
    else if i.1 = 4 ∧ j.1 = 5 then 1 / 2
    else if i.1 = 5 ∧ j.1 = 2 then n / 2
    else 0

/-- Definitional characterization of `cwModalMatrixZeroInv`. -/
theorem cwModalMatrixZeroInv_def (n : ℝ) :
    cwModalMatrixZeroInv n = Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 1 then 1
      else if i.1 = 0 ∧ j.1 = 3 then -(2 / n)
      else if i.1 = 1 ∧ j.1 = 0 then -(6 * n)
      else if i.1 = 1 ∧ j.1 = 4 then -3
      else if i.1 = 2 ∧ j.1 = 0 then 3 * n
      else if i.1 = 2 ∧ j.1 = 4 then 2
      else if i.1 = 3 ∧ j.1 = 3 then 1
      else if i.1 = 4 ∧ j.1 = 5 then 1 / 2
      else if i.1 = 5 ∧ j.1 = 2 then n / 2
      else 0 := by rfl

@[simp, grind =]
lemma cwModalMatrixZeroInv_apply (n : ℝ) (i j : Fin 6) :
    cwModalMatrixZeroInv n i j =
      if i.1 = 0 ∧ j.1 = 1 then 1
      else if i.1 = 0 ∧ j.1 = 3 then -(2 / n)
      else if i.1 = 1 ∧ j.1 = 0 then -(6 * n)
      else if i.1 = 1 ∧ j.1 = 4 then -3
      else if i.1 = 2 ∧ j.1 = 0 then 3 * n
      else if i.1 = 2 ∧ j.1 = 4 then 2
      else if i.1 = 3 ∧ j.1 = 3 then 1
      else if i.1 = 4 ∧ j.1 = 5 then 1 / 2
      else if i.1 = 5 ∧ j.1 = 2 then n / 2
      else 0 := by rfl

/-- Action of `cwModalMatrixZeroInv` on an initial state vector equals `cwModalConstants`. -/
@[simp]
theorem cwModalMatrixZeroInv_mulVec (n : ℝ) (x₀ : Fin 6 → ℝ) :
    cwModalMatrixZeroInv n *ᵥ x₀ = cwModalConstants n x₀ := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, cwModalMatrixZeroInv_apply,
      cwModalConstants_apply] <;>
    ring

/-- Exact time-dependent inverse $\Psi_{\mathrm{CW}}(n, t)^{-1} =
\Psi_{\mathrm{CW}}(n, 0)^{-1} \Phi_{\mathrm{CW}}(n, -t)$ of `cwModalMatrix`. -/
noncomputable def cwModalMatrixInv (n t : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  cwModalMatrixZeroInv n * Dynamics.cwSTM n (-t)

/-- Definitional characterization of `cwModalMatrixInv`. -/
theorem cwModalMatrixInv_def (n t : ℝ) :
    cwModalMatrixInv n t = cwModalMatrixZeroInv n * Dynamics.cwSTM n (-t) := by rfl

@[simp, grind =]
lemma cwModalMatrixInv_apply (n t : ℝ) (i j : Fin 6) :
    cwModalMatrixInv n t i j = (cwModalMatrixZeroInv n * Dynamics.cwSTM n (-t)) i j := by rfl

@[simp]
lemma cwModalMatrixInv_zero (n : ℝ) : cwModalMatrixInv n 0 = cwModalMatrixZeroInv n := by
  rw [cwModalMatrixInv_def, neg_zero, Dynamics.cwSTM_zero, mul_one]

/-- For nonzero mean motion $n$, `cwModalMatrix n 0 * cwModalMatrixZeroInv n = 1`. -/
theorem cwModalMatrix_zero_mul_zeroInv {n : ℝ} (hn : n ≠ 0) :
    cwModalMatrix n 0 * cwModalMatrixZeroInv n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [cwModalMatrix_apply, cwModalMatrixZeroInv_apply, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.mod_succ, Nat.reduceMod, Fin.ext_iff,
      and_self, and_false, false_and, ↓reduceIte, one_ne_zero, zero_ne_one, Nat.reduceEqDiff,
      OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, Real.cos_zero, Real.sin_zero,
      mul_zero, zero_mul, add_zero, zero_add] <;>
    (solve | norm_num | field_simp [hn] | (field_simp [hn]; ring))

/-- For nonzero mean motion $n$, `cwModalMatrixZeroInv n * cwModalMatrix n 0 = 1`. -/
theorem cwModalMatrixZeroInv_mul_zero {n : ℝ} (hn : n ≠ 0) :
    cwModalMatrixZeroInv n * cwModalMatrix n 0 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [cwModalMatrix_apply, cwModalMatrixZeroInv_apply, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.mod_succ, Nat.reduceMod, Fin.ext_iff,
      and_self, and_false, false_and, ↓reduceIte, one_ne_zero, zero_ne_one, Nat.reduceEqDiff,
      OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, Real.cos_zero, Real.sin_zero,
      mul_zero, zero_mul, add_zero, zero_add] <;>
    (solve | norm_num | field_simp [hn] | (field_simp [hn]; ring))

/-- Evaluating the modal state at $t = 0$ with `cwModalConstants n x₀` recovers `x₀`. -/
theorem cwModalMatrix_zero_mulVec_cwModalConstants {n : ℝ} (hn : n ≠ 0) (x₀ : Fin 6 → ℝ) :
    cwModalMatrix n 0 *ᵥ cwModalConstants n x₀ = x₀ := by
  rw [← cwModalMatrixZeroInv_mulVec, Matrix.mulVec_mulVec, cwModalMatrix_zero_mul_zeroInv hn,
    Matrix.one_mulVec]

/-- Applying `cwModalConstants` to `cwModalMatrix n 0 *ᵥ c` recovers the modal constants `c`. -/
theorem cwModalConstants_cwModalMatrix_zero_mulVec {n : ℝ} (hn : n ≠ 0) (c : Fin 6 → ℝ) :
    cwModalConstants n (cwModalMatrix n 0 *ᵥ c) = c := by
  rw [← cwModalMatrixZeroInv_mulVec, Matrix.mulVec_mulVec, cwModalMatrixZeroInv_mul_zero hn,
    Matrix.one_mulVec]

/-- Factorization of the fundamental modal matrix through `Dynamics.cwSTM`:
for $n \neq 0$, $\Psi_{\mathrm{CW}}(n, t) = \Phi_{\mathrm{CW}}(n, t) \Psi_{\mathrm{CW}}(n, 0)$. -/
theorem cwModalMatrix_eq_cwSTM_mul_zero {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    cwModalMatrix n t = Dynamics.cwSTM n t * cwModalMatrix n 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    simp only [cwModalMatrix_apply, Dynamics.cwSTM_apply, Dynamics.cwPhiRR_apply,
      Dynamics.cwPhiRV_apply, Dynamics.cwPhiVR_apply, Dynamics.cwPhiVV_apply, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.mod_succ, Nat.reduceMod,
      Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.lt_add_one, Nat.reduceLT, Nat.reduceSub, tsub_self,
      lt_self_iff_false, ↓reduceDIte, and_self, and_false, and_true, ↓reduceIte, one_ne_zero,
      zero_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat,
      OfNat.ofNat_ne_zero, OfNat.ofNat_eq_ofNat, Real.cos_zero, Real.sin_zero,
      mul_zero, zero_mul, add_zero, zero_add] <;>
    (solve | ring | (field_simp [hn]; ring))

/-- Right inverse identity: for $n \neq 0$,
$\Psi_{\mathrm{CW}}(n, t) \Psi_{\mathrm{CW}}(n, t)^{-1} = I_6$. -/
theorem cwModalMatrix_mul_inv {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    cwModalMatrix n t * cwModalMatrixInv n t = 1 := by
  rw [cwModalMatrix_eq_cwSTM_mul_zero hn t, cwModalMatrixInv_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (cwModalMatrix n 0), cwModalMatrix_zero_mul_zeroInv hn, Matrix.one_mul,
    Dynamics.cwSTM_mul_neg hn t]

/-- Left inverse identity: for $n \neq 0$,
$\Psi_{\mathrm{CW}}(n, t)^{-1} \Psi_{\mathrm{CW}}(n, t) = I_6$. -/
theorem cwModalMatrixInv_mul {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    cwModalMatrixInv n t * cwModalMatrix n t = 1 := by
  rw [cwModalMatrix_eq_cwSTM_mul_zero hn t, cwModalMatrixInv_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Dynamics.cwSTM n (-t)), Dynamics.cwSTM_neg_mul hn t, Matrix.one_mul,
    cwModalMatrixZeroInv_mul_zero hn]

/-- For nonzero mean motion $n$, `cwModalMatrix n t` is a unit in $M_6(\mathbb{R})$. -/
theorem isUnit_cwModalMatrix {n : ℝ} (hn : n ≠ 0) (t : ℝ) : IsUnit (cwModalMatrix n t) :=
  ⟨⟨cwModalMatrix n t, cwModalMatrixInv n t, cwModalMatrix_mul_inv hn t,
    cwModalMatrixInv_mul hn t⟩, rfl⟩

/-- Explicit matrix inverse of `cwModalMatrix` for $n \neq 0$. -/
theorem cwModalMatrix_inv_eq {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    (cwModalMatrix n t)⁻¹ = cwModalMatrixInv n t :=
  Matrix.inv_eq_left_inv (cwModalMatrixInv_mul hn t)

private def cwModalRowEquiv : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 ≃ Fin 6 where
  toFun
    | Sum.inl (Sum.inl i) => if i.1 = 0 then 1 else 3
    | Sum.inl (Sum.inr i) => if i.1 = 0 then 0 else 4
    | Sum.inr i => if i.1 = 0 then 2 else 5
  invFun k :=
    if k.1 = 0 then Sum.inl (Sum.inr 0) else if k.1 = 1 then Sum.inl (Sum.inl 0)
    else if k.1 = 2 then Sum.inr 0 else if k.1 = 3 then Sum.inl (Sum.inl 1)
    else if k.1 = 4 then Sum.inl (Sum.inr 1) else Sum.inr 1
  left_inv x := by rcases x with (i | i) | i <;> fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def cwModalColEquiv : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 ≃ Fin 6 where
  toFun
    | Sum.inl (Sum.inl i) => if i.1 = 0 then 0 else 3
    | Sum.inl (Sum.inr i) => if i.1 = 0 then 1 else 2
    | Sum.inr i => if i.1 = 0 then 4 else 5
  invFun k :=
    if k.1 = 0 then Sum.inl (Sum.inl 0) else if k.1 = 1 then Sum.inl (Sum.inr 0)
    else if k.1 = 2 then Sum.inl (Sum.inr 1) else if k.1 = 3 then Sum.inl (Sum.inl 1)
    else if k.1 = 4 then Sum.inr 0 else Sum.inr 1
  left_inv x := by rcases x with (i | i) | i <;> fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma cwModalRowCol_sign :
    Equiv.Perm.sign (cwModalRowEquiv.symm.trans cwModalColEquiv) = 1 := by decide

/-- Exact determinant of `cwModalMatrix` at $t = 0$: $\det \Psi_{\mathrm{CW}}(n, 0) = 4 / (3 n^2)$
for $n \neq 0$. -/
theorem det_cwModalMatrix_zero {n : ℝ} (hn : n ≠ 0) :
    (cwModalMatrix n 0).det = 4 / (3 * n ^ 2) := by
  let σ : Equiv.Perm (Fin 6) := cwModalRowEquiv.symm.trans cwModalColEquiv
  have hσ_sign : (Equiv.Perm.sign σ : ℝ) = 1 := by
    change ((Equiv.Perm.sign (cwModalRowEquiv.symm.trans cwModalColEquiv) : ℤ) : ℝ) = 1
    rw [cwModalRowCol_sign]; norm_num
  let M : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ℝ :=
    (cwModalMatrix n 0).submatrix cwModalRowEquiv cwModalColEquiv
  have hM_det : M.det = (cwModalMatrix n 0).det := by
    have h1 : M = ((cwModalMatrix n 0).submatrix id σ).submatrix cwModalRowEquiv
        cwModalRowEquiv := by ext a b; simp [M, σ]
    rw [h1, Matrix.det_submatrix_equiv_self, Matrix.det_permute', hσ_sign, one_mul]
  rw [← hM_det]
  have h12 : Matrix.toBlocks₁₂ M = 0 := by
    ext i j; rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.toBlocks₁₂, cwModalRowEquiv, cwModalColEquiv, cwModalMatrix_apply]
  have hM_eq : M = Matrix.fromBlocks (Matrix.toBlocks₁₁ M) 0 (Matrix.toBlocks₂₁ M)
      (Matrix.toBlocks₂₂ M) := by rw [← h12]; exact (Matrix.fromBlocks_toBlocks M).symm
  rw [hM_eq, Matrix.det_fromBlocks_zero₁₂]
  let P : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.toBlocks₁₁ M
  have hP12 : Matrix.toBlocks₁₂ P = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, M, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, cwModalRowEquiv, cwModalColEquiv,
        cwModalMatrix_apply]
  have hP_eq : P = Matrix.fromBlocks (Matrix.toBlocks₁₁ P) 0 (Matrix.toBlocks₂₁ P)
      (Matrix.toBlocks₂₂ P) := by rw [← hP12]; exact (Matrix.fromBlocks_toBlocks P).symm
  have hB1 : (Matrix.toBlocks₁₁ P).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [P, M, Matrix.toBlocks₁₁, cwModalRowEquiv, cwModalColEquiv, cwModalMatrix_apply]
  have hB2 : (Matrix.toBlocks₂₂ P).det = -(1 / (3 * n)) := by
    rw [Matrix.det_fin_two]
    simp [P, M, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, cwModalRowEquiv, cwModalColEquiv,
      cwModalMatrix_apply]
    field_simp [hn]; ring
  have hB3 : (Matrix.toBlocks₂₂ M).det = -(4 / n) := by
    rw [Matrix.det_fin_two]
    simp [M, Matrix.toBlocks₂₂, cwModalRowEquiv, cwModalColEquiv, cwModalMatrix_apply]
    field_simp [hn]; ring
  change P.det * (Matrix.toBlocks₂₂ M).det = 4 / (3 * n ^ 2)
  rw [hP_eq, Matrix.det_fromBlocks_zero₁₂, hB1, hB2, hB3]
  field_simp [hn]

/-- Time-independent determinant of `cwModalMatrix`: for $n \neq 0$ and all $t \in \mathbb{R}$,
$\det \Psi_{\mathrm{CW}}(n, t) = 4 / (3 n^2)$. -/
theorem det_cwModalMatrix {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    (cwModalMatrix n t).det = 4 / (3 * n ^ 2) := by
  rw [cwModalMatrix_eq_cwSTM_mul_zero hn t, Matrix.det_mul, Dynamics.det_cwSTM hn t, one_mul,
    det_cwModalMatrix_zero hn]

end ModalConstantsAndInverse

/-! ### Fundamental ODE, uniqueness, and completeness of CW modal solutions -/

section FundamentalODE

/-- Entrywise fundamental matrix differential equation: for $n \neq 0$,
$\frac{d}{dt} \Psi_{\mathrm{CW}}(n, t)_{ij} =
(A_{\mathrm{CW}}(n) \Psi_{\mathrm{CW}}(n, t))_{ij}$. -/
theorem hasDerivAt_cwModalMatrix_entry {n : ℝ} (hn : n ≠ 0) (t : ℝ) (i j : Fin 6) :
    HasDerivAt (fun s ↦ cwModalMatrix n s i j)
      ((Dynamics.cwGenerator n * cwModalMatrix n t) i j) t := by
  have hfun : (fun s ↦ cwModalMatrix n s i j) =
      fun s ↦ ∑ k : Fin 6, Dynamics.cwSTM n s i k * cwModalMatrix n 0 k j := by
    funext s; rw [cwModalMatrix_eq_cwSTM_mul_zero hn s, Matrix.mul_apply]
  rw [hfun]
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin 6, Dynamics.cwSTM n s i k * cwModalMatrix n 0 k j)
      (∑ k : Fin 6, (Dynamics.cwGenerator n * Dynamics.cwSTM n t) i k *
        cwModalMatrix n 0 k j) t :=
    HasDerivAt.fun_sum fun k _ ↦ (Dynamics.hasDerivAt_cwSTM hn t i k).mul_const _
  refine hsum.congr_deriv ?_
  rw [cwModalMatrix_eq_cwSTM_mul_zero hn t, ← Matrix.mul_assoc, Matrix.mul_apply]

/-- Matrix-valued fundamental differential equation (as a map $t \mapsto \Psi_{\mathrm{CW}}(n, t)$
in the function space `Fin 6 → Fin 6 → ℝ`): for $n \neq 0$,
$\frac{d}{dt} \Psi_{\mathrm{CW}}(n, t) = A_{\mathrm{CW}}(n) \Psi_{\mathrm{CW}}(n, t)$. -/
theorem hasDerivAt_cwModalMatrix {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    HasDerivAt (fun s i j ↦ cwModalMatrix n s i j)
      (fun i j ↦ (Dynamics.cwGenerator n * cwModalMatrix n t) i j) t :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_cwModalMatrix_entry hn t i j

/-- Each individual fundamental mode `cwMode n i` solves the linearized Clohessy–Wiltshire ODE
$\dot{\psi}_i(t) = A_{\mathrm{CW}}(n) \psi_i(t)$ for $n \neq 0$. -/
theorem hasDerivAt_cwMode {n : ℝ} (hn : n ≠ 0) (i : Fin 6) (t : ℝ) :
    HasDerivAt (cwMode n i) (Dynamics.cwGenerator n *ᵥ cwMode n i t) t := by
  rw [hasDerivAt_pi]; intro j
  refine (hasDerivAt_cwModalMatrix_entry hn t j i).congr_deriv ?_
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, cwMode_apply]

/-- Every linear modal superposition `cwModalState n c` solves the linearized Clohessy–Wiltshire
ODE $\dot{x}(t) = A_{\mathrm{CW}}(n) x(t)$ for $n \neq 0$. -/
theorem hasDerivAt_cwModalState {n : ℝ} (hn : n ≠ 0) (c : Fin 6 → ℝ) (t : ℝ) :
    HasDerivAt (cwModalState n c) (Dynamics.cwGenerator n *ᵥ cwModalState n c t) t := by
  rw [hasDerivAt_pi]; intro i
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin 6, cwModalMatrix n s i k * c k)
      (∑ k : Fin 6, (Dynamics.cwGenerator n * cwModalMatrix n t) i k * c k) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_cwModalMatrix_entry hn t i k).mul_const (c k)
  refine hsum.congr_deriv ?_
  change ∑ k : Fin 6, (Dynamics.cwGenerator n * cwModalMatrix n t) i k * c k =
    (Dynamics.cwGenerator n *ᵥ (cwModalMatrix n t *ᵥ c)) i
  rw [Matrix.mulVec_mulVec]; rfl

/-- Completeness and uniqueness of the Clohessy–Wiltshire modal decomposition: for $n \neq 0$,
every global solution $x : \mathbb{R} \to \mathbb{R}^6$ of $\dot{x} = A_{\mathrm{CW}}(n) x$
equals `cwModalState n (cwModalConstants n (x 0))`. -/
theorem eq_cwModalState_of_hasDerivAt {n : ℝ} (hn : n ≠ 0) {x : ℝ → Fin 6 → ℝ}
    (hx : ∀ t : ℝ, HasDerivAt x (Dynamics.cwGenerator n *ᵥ x t) t) (t : ℝ) :
    x t = cwModalState n (cwModalConstants n (x 0)) t := by
  let g : ℝ → Fin 6 → ℝ := fun τ ↦ Dynamics.cwSTM n (t - τ) *ᵥ x τ
  have hg : ∀ τ : ℝ, HasDerivAt g 0 τ := by
    intro τ
    have h1 := Dynamics.hasDerivAt_cwSTM_sub_mulVec hn (T := t) (hx τ)
    simpa only [sub_self, Matrix.mulVec_zero] using h1
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun τ ↦ (hg τ).differentiableAt) (fun τ ↦ (hg τ).deriv) t 0
  have hx_stm : x t = Dynamics.cwSTM n t *ᵥ x 0 := by
    simpa only [g, sub_self, Dynamics.cwSTM_zero, Matrix.one_mulVec, sub_zero] using hconst
  rw [hx_stm, cwModalState_def, cwModalMatrix_eq_cwSTM_mul_zero hn t, ← Matrix.mulVec_mulVec,
    cwModalMatrix_zero_mulVec_cwModalConstants hn (x 0)]

end FundamentalODE

/-! ### Geometric decomposition, periodicity, linearized no-drift condition, and mode shapes -/

section GeometryAndPeriodicity

/-- Out-of-plane modes (`i = 4` or `i = 5`) have zero planar components
(`j ∈ {0, 1, 3, 4}`, i.e., $x, y, \dot{x}, \dot{y}$). -/
theorem cwMode_outOfPlane_planar_zero (n t : ℝ) {i j : Fin 6}
    (hi : i = 4 ∨ i = 5) (hj : j ≠ 2 ∧ j ≠ 5) :
    cwMode n i t j = 0 := by
  rcases hi with rfl | rfl <;> fin_cases j <;> simp_all [cwMode_apply, cwModalMatrix_apply]

/-- Planar modes (`i.1 < 4`, i.e., `i ∈ {0, 1, 2, 3}`) have zero out-of-plane components
(`j = 2` or `j = 5`, i.e., $z, \dot{z}$). -/
theorem cwMode_planar_outOfPlane_zero (n t : ℝ) {i j : Fin 6}
    (hi : i.1 < 4) (hj : j = 2 ∨ j = 5) :
    cwMode n i t j = 0 := by
  rcases hj with rfl | rfl <;> fin_cases i <;> simp_all [cwMode_apply, cwModalMatrix_apply]

/-- Out-of-plane state coordinates $(z, \dot{z})$ depend solely on modal constants $c_4, c_5$. -/
theorem cwModalState_outOfPlane_eq (n : ℝ) (c : Fin 6 → ℝ) (t : ℝ) :
    cwModalState n c t 2 = (2 * Real.sin (n * t) / n) * c 4 + (2 * Real.cos (n * t) / n) * c 5 ∧
      cwModalState n c t 5 = (2 * Real.cos (n * t)) * c 4 - (2 * Real.sin (n * t)) * c 5 := by
  constructor
  · simp [cwModalState_apply, Fin.sum_univ_six, cwModalMatrix_apply]
  · simp [cwModalState_apply, Fin.sum_univ_six, cwModalMatrix_apply]; ring

/-- After one chief orbital period $T = 2\pi / n$, the modal state shifts exclusively in the
along-track coordinate $y$ by $c_1 \cdot (2\pi / n)$. -/
theorem cwModalState_add_period {n : ℝ} (hn : n ≠ 0) (c : Fin 6 → ℝ) (t : ℝ) (j : Fin 6) :
    cwModalState n c (t + 2 * Real.pi / n) j =
      cwModalState n c t j + if j = 1 then (2 * Real.pi / n) * c 1 else 0 := by
  have harg : n * (t + 2 * Real.pi / n) = n * t + 2 * Real.pi := by
    field_simp [hn]
  fin_cases j <;>
    simp [cwModalState_apply, Fin.sum_univ_six, cwModalMatrix_apply, harg,
      Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

/-- Periodicity characterization: for $n \neq 0$, `cwModalState n c` is $(2\pi / n)$-periodic if
and only if the drift constant $c_1$ vanishes. -/
theorem cwModalState_periodic_iff {n : ℝ} (hn : n ≠ 0) (c : Fin 6 → ℝ) :
    (∀ t : ℝ, cwModalState n c (t + 2 * Real.pi / n) = cwModalState n c t) ↔ c 1 = 0 := by
  constructor
  · intro hper
    have h1 := congr_fun (hper 0) 1
    rw [cwModalState_add_period hn c 0 1] at h1
    simp only [↓reduceIte, add_eq_left, mul_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero,
      Real.pi_ne_zero, or_self, hn, false_or] at h1
    exact h1
  · intro hc1 t
    ext j
    rw [cwModalState_add_period hn c t j, hc1, mul_zero, ite_self, add_zero]

/-- Linearized CW no-drift condition: the drift modal constant $c_1$ vanishes if and only if
$\dot{y}_0 + 2 n x_0 = 0$. -/
theorem cwModalConstants_drift_eq_zero_iff (n : ℝ) (x₀ : Fin 6 → ℝ) :
    cwModalConstants n x₀ 1 = 0 ↔ x₀ 4 + 2 * n * x₀ 0 = 0 := by
  simp only [cwModalConstants_apply, Fin.val_one, one_ne_zero, ↓reduceIte]
  constructor <;> intro h <;> linarith

/-- Equivalence between orbital periodicity of the Clohessy–Wiltshire relative motion and the
linearized no-drift condition $\dot{y}_0 + 2 n x_0 = 0$ for $n \neq 0$. -/
theorem cwModalState_periodic_iff_no_drift {n : ℝ} (hn : n ≠ 0) (x₀ : Fin 6 → ℝ) :
    (∀ t : ℝ, cwModalState n (cwModalConstants n x₀) (t + 2 * Real.pi / n) =
      cwModalState n (cwModalConstants n x₀) t) ↔ x₀ 4 + 2 * n * x₀ 0 = 0 := by
  rw [cwModalState_periodic_iff hn, cwModalConstants_drift_eq_zero_iff]

/-- **Nonlinear specific-energy discrepancy under the linearized CW no-drift condition
(Section 4.1)**: for a circular chief orbit of radius $r_0 > 0$, gravitational parameter $\mu > 0$,
and mean motion $n = \sqrt{\mu / r_0^3}$, a radially displaced deputy at initial LVLH state
$x_0 = (x, 0, 0, 0, -2 n x, 0)^T$ with $r_0 + x > 0$ satisfies the linearized CW no-drift
condition $c_1 = 0$ ($\dot{y}_0 + 2 n x_0 = 0$), yet its nonlinear specific mechanical energy
$e_{\mathrm{dep}} = \frac{1}{2}(n(r_0 + x) + \dot{y}_0)^2 - \frac{\mu}{r_0 + x}$ differs from
the chief's energy $e_{\mathrm{ch}} = -\frac{\mu}{2 r_0}$ by
$\frac{\mu x^2 (x - r_0)}{2 r_0^3 (r_0 + x)} \neq 0$ whenever $x \neq 0$ and $x < r_0$. -/
theorem cw_nodrift_nonlinear_energy_ne {μ r₀ rx : ℝ} (hμ : 0 < μ) (hr₀ : 0 < r₀)
    (hrx_pos : 0 < r₀ + rx) (hrx_ne : rx ≠ 0) (hrx_lt : rx < r₀) :
    let n : ℝ := Real.sqrt (μ / r₀ ^ 3)
    let x₀ : Fin 6 → ℝ := ![rx, 0, 0, 0, -(2 * n * rx), 0]
    let eDeputy : ℝ := (1 / 2 : ℝ) * (n * (r₀ + x₀ 0) + x₀ 4) ^ 2 - μ / (r₀ + x₀ 0)
    let eChief : ℝ := -(μ / (2 * r₀))
    cwModalConstants n x₀ 1 = 0 ∧
      eDeputy - eChief = μ * rx ^ 2 * (rx - r₀) / (2 * r₀ ^ 3 * (r₀ + rx)) ∧
      eDeputy ≠ eChief := by
  intro n x₀ eDeputy eChief
  have hn_sq : n ^ 2 = μ / r₀ ^ 3 := Real.sq_sqrt (div_pos hμ (pow_pos hr₀ 3)).le
  have hc1 : cwModalConstants n x₀ 1 = 0 :=
    (cwModalConstants_drift_eq_zero_iff n x₀).mpr (by
      simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_four,
        Matrix.tail_cons, Matrix.head_cons]
      ring)
  have hdiff : eDeputy - eChief = μ * rx ^ 2 * (rx - r₀) / (2 * r₀ ^ 3 * (r₀ + rx)) := by
    simp only [eDeputy, eChief, x₀, Matrix.cons_val_zero, Matrix.cons_val_four,
      Matrix.tail_cons, Matrix.head_cons]
    have hvel : n * (r₀ + rx) + -(2 * n * rx) = n * (r₀ - rx) := by ring
    rw [hvel, mul_pow, hn_sq]
    field_simp [hr₀.ne', hrx_pos.ne']
    ring
  have hne : eDeputy ≠ eChief := fun heq ↦ by
    have h0 : μ * rx ^ 2 * (rx - r₀) / (2 * r₀ ^ 3 * (r₀ + rx)) = 0 := by
      rw [← hdiff, heq, sub_self]
    have hnum_ne : μ * rx ^ 2 * (rx - r₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hμ.ne' (pow_ne_zero 2 hrx_ne)) (sub_ne_zero.mpr hrx_lt.ne)
    have hden_ne : 2 * r₀ ^ 3 * (r₀ + rx) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr₀.ne')) hrx_pos.ne'
    exact div_ne_zero hnum_ne hden_ne h0
  exact ⟨hc1, hdiff, hne⟩

/-- Mode 0 is a constant unit along-track offset $\psi_0(t) = (0, 1, 0, 0, 0, 0)^T$. -/
theorem cwMode_zero_eq (n t : ℝ) : cwMode n 0 t = Pi.single 1 1 := by
  ext j; fin_cases j <;> simp

/-- Mode 1 has constant radial offset $x = -2 / (3 n)$. -/
theorem cwMode_one_radial (n t : ℝ) : cwMode n 1 t 0 = -(2 / (3 * n)) := by simp

/-- Mode 1 has linear secular along-track drift $y(t) = t$ and velocity $\dot{y}(t) = 1$. -/
theorem cwMode_one_alongTrack (n t : ℝ) : cwMode n 1 t 1 = t ∧ cwMode n 1 t 4 = 1 := by simp

/-- Mode 2 traces a centered 2:1 relative ellipse $4 x^2 + y^2 = 4 / n^2$ in the $(x, y)$ plane
for $n \neq 0$. -/
theorem cwMode_two_ellipse {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    4 * (cwMode n 2 t 0) ^ 2 + (cwMode n 2 t 1) ^ 2 = 4 / n ^ 2 := by
  have : n ≠ 0 := hn
  have hx : cwMode n 2 t 0 = -(Real.cos (n * t) / n) := by simp
  have hy : cwMode n 2 t 1 = 2 * Real.sin (n * t) / n := by simp
  rw [hx, hy]
  calc 4 * (-(Real.cos (n * t) / n)) ^ 2 + (2 * Real.sin (n * t) / n) ^ 2
      = 4 * (Real.sin (n * t) ^ 2 + Real.cos (n * t) ^ 2) / n ^ 2 := by ring
    _ = 4 / n ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Mode 3 traces a centered 2:1 relative ellipse $4 x^2 + y^2 = 4 / n^2$ in the $(x, y)$ plane
for $n \neq 0$. -/
theorem cwMode_three_ellipse {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    4 * (cwMode n 3 t 0) ^ 2 + (cwMode n 3 t 1) ^ 2 = 4 / n ^ 2 := by
  have : n ≠ 0 := hn
  have hx : cwMode n 3 t 0 = Real.sin (n * t) / n := by simp
  have hy : cwMode n 3 t 1 = 2 * Real.cos (n * t) / n := by simp
  rw [hx, hy]
  calc 4 * (Real.sin (n * t) / n) ^ 2 + (2 * Real.cos (n * t) / n) ^ 2
      = 4 * (Real.sin (n * t) ^ 2 + Real.cos (n * t) ^ 2) / n ^ 2 := by ring
    _ = 4 / n ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Any superposition of planar oscillatory modes 2 and 3 traces a centered 2:1 relative ellipse
$4 x^2 + y^2 = 4 (c_2^2 + c_3^2) / n^2$ for $n \neq 0$. -/
theorem cwMode_oscillatory_ellipse {n : ℝ} (hn : n ≠ 0) (c₂ c₃ t : ℝ) :
    4 * (c₂ * cwMode n 2 t 0 + c₃ * cwMode n 3 t 0) ^ 2 +
      (c₂ * cwMode n 2 t 1 + c₃ * cwMode n 3 t 1) ^ 2 = 4 * (c₂ ^ 2 + c₃ ^ 2) / n ^ 2 := by
  have : n ≠ 0 := hn
  have hx2 : cwMode n 2 t 0 = -(Real.cos (n * t) / n) := by simp
  have hy2 : cwMode n 2 t 1 = 2 * Real.sin (n * t) / n := by simp
  have hx3 : cwMode n 3 t 0 = Real.sin (n * t) / n := by simp
  have hy3 : cwMode n 3 t 1 = 2 * Real.cos (n * t) / n := by simp
  rw [hx2, hy2, hx3, hy3]
  calc 4 * (c₂ * -(Real.cos (n * t) / n) + c₃ * (Real.sin (n * t) / n)) ^ 2 +
        (c₂ * (2 * Real.sin (n * t) / n) + c₃ * (2 * Real.cos (n * t) / n)) ^ 2
      = 4 * (c₂ ^ 2 + c₃ ^ 2) * (Real.sin (n * t) ^ 2 + Real.cos (n * t) ^ 2) / n ^ 2 := by ring
    _ = 4 * (c₂ ^ 2 + c₃ ^ 2) / n ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Out-of-plane modes 4 and 5 satisfy the harmonic oscillator phase-space invariant
$(n z)^2 + \dot{z}^2 = 4$ for $n \neq 0$. -/
theorem cwMode_outOfPlane_harmonic_invariant {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    (n * cwMode n 4 t 2) ^ 2 + (cwMode n 4 t 5) ^ 2 = 4 ∧
      (n * cwMode n 5 t 2) ^ 2 + (cwMode n 5 t 5) ^ 2 = 4 := by
  have hz4 : cwMode n 4 t 2 = 2 * Real.sin (n * t) / n := by simp
  have hv4 : cwMode n 4 t 5 = 2 * Real.cos (n * t) := by simp
  have hz5 : cwMode n 5 t 2 = 2 * Real.cos (n * t) / n := by simp
  have hv5 : cwMode n 5 t 5 = -(2 * Real.sin (n * t)) := by simp
  rw [hz4, hv4, hz5, hv5]
  constructor
  · calc (n * (2 * Real.sin (n * t) / n)) ^ 2 + (2 * Real.cos (n * t)) ^ 2
        = 4 * (Real.sin (n * t) ^ 2 + Real.cos (n * t) ^ 2) := by field_simp [hn]; ring
      _ = 4 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  · calc (n * (2 * Real.cos (n * t) / n)) ^ 2 + (-(2 * Real.sin (n * t))) ^ 2
        = 4 * (Real.sin (n * t) ^ 2 + Real.cos (n * t) ^ 2) := by field_simp [hn]; ring
      _ = 4 := by rw [Real.sin_sq_add_cos_sq, mul_one]

end GeometryAndPeriodicity

/-! ### Clohessy–Wiltshire modal control input matrix and variation of parameters -/

section ModalControl

/-- Clohessy–Wiltshire modal control input matrix $B_c(n, t) = \Psi_{\mathrm{CW}}(n, t)^{-1} B_x$,
where $B_x = [0_{3 \times 3}; I_{3 \times 3}] = \mathrm{cwThrustInputMat}(1)$. -/
noncomputable def cwControlInputMatrix (n t : ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  cwModalMatrixInv n t * Dynamics.cwThrustInputMat 1

/-- Definitional characterization of `cwControlInputMatrix`. -/
theorem cwControlInputMatrix_def (n t : ℝ) :
    cwControlInputMatrix n t = cwModalMatrixInv n t * Dynamics.cwThrustInputMat 1 := by rfl

@[simp, grind =]
lemma cwControlInputMatrix_apply (n t : ℝ) (i : Fin 6) (j : Fin 3) :
    cwControlInputMatrix n t i j =
      (cwModalMatrixInv n t * Dynamics.cwThrustInputMat 1) i j := by rfl

/-- Exact closed-form expression for the Clohessy–Wiltshire modal control input matrix
$B_c(n, t) = \Psi_{\mathrm{CW}}(n, t)^{-1} B_x$, whose drift row 1 is $[0, -3, 0]$. -/
noncomputable def cwControlInputClosedForm (n t : ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then -(2 / n)
    else if i.1 = 0 ∧ j.1 = 1 then 3 * t
    else if i.1 = 1 ∧ j.1 = 1 then -3
    else if i.1 = 2 ∧ j.1 = 0 then Real.sin (n * t)
    else if i.1 = 2 ∧ j.1 = 1 then 2 * Real.cos (n * t)
    else if i.1 = 3 ∧ j.1 = 0 then Real.cos (n * t)
    else if i.1 = 3 ∧ j.1 = 1 then -(2 * Real.sin (n * t))
    else if i.1 = 4 ∧ j.1 = 2 then Real.cos (n * t) / 2
    else if i.1 = 5 ∧ j.1 = 2 then -(Real.sin (n * t) / 2)
    else 0

/-- Definitional characterization of `cwControlInputClosedForm`. -/
theorem cwControlInputClosedForm_def (n t : ℝ) : cwControlInputClosedForm n t = Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then -(2 / n)
    else if i.1 = 0 ∧ j.1 = 1 then 3 * t
    else if i.1 = 1 ∧ j.1 = 1 then -3
    else if i.1 = 2 ∧ j.1 = 0 then Real.sin (n * t)
    else if i.1 = 2 ∧ j.1 = 1 then 2 * Real.cos (n * t)
    else if i.1 = 3 ∧ j.1 = 0 then Real.cos (n * t)
    else if i.1 = 3 ∧ j.1 = 1 then -(2 * Real.sin (n * t))
    else if i.1 = 4 ∧ j.1 = 2 then Real.cos (n * t) / 2
    else if i.1 = 5 ∧ j.1 = 2 then -(Real.sin (n * t) / 2)
    else 0 := by rfl

@[simp, grind =]
lemma cwControlInputClosedForm_apply (n t : ℝ) (i : Fin 6) (j : Fin 3) :
    cwControlInputClosedForm n t i j =
      if i.1 = 0 ∧ j.1 = 0 then -(2 / n)
      else if i.1 = 0 ∧ j.1 = 1 then 3 * t
      else if i.1 = 1 ∧ j.1 = 1 then -3
      else if i.1 = 2 ∧ j.1 = 0 then Real.sin (n * t)
      else if i.1 = 2 ∧ j.1 = 1 then 2 * Real.cos (n * t)
      else if i.1 = 3 ∧ j.1 = 0 then Real.cos (n * t)
      else if i.1 = 3 ∧ j.1 = 1 then -(2 * Real.sin (n * t))
      else if i.1 = 4 ∧ j.1 = 2 then Real.cos (n * t) / 2
      else if i.1 = 5 ∧ j.1 = 2 then -(Real.sin (n * t) / 2)
      else 0 := by rfl

/-- Forward product identity $\Psi_{\mathrm{CW}}(n, t) B_{c,\mathrm{closed}}(n, t) = B_x$
for $n \neq 0$. -/
theorem cwModalMatrix_mul_controlInputClosedForm {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    cwModalMatrix n t * cwControlInputClosedForm n t = Dynamics.cwThrustInputMat 1 := by
  have hsc : Real.sin (n * t) ^ 2 = 1 - Real.cos (n * t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (n * t)]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    simp only [cwModalMatrix_apply, cwControlInputClosedForm_apply,
      Dynamics.cwThrustInputMat_apply, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.one_mod, Nat.mod_succ, Nat.reduceMod, Nat.reduceAdd, and_self, and_false,
      and_true, ↓reduceIte, one_ne_zero, zero_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self,
      OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_eq_ofNat,
      inv_one, mul_zero, zero_mul, add_zero, zero_add] <;>
    (solve | ring | (field_simp [hn]; ring) | (field_simp [hn]; ring_nf; rw [hsc]; ring))

/-- Exact closed-form evaluation of `cwControlInputMatrix`: for $n \neq 0$,
$\Psi_{\mathrm{CW}}(n, t)^{-1} B_x = B_{c,\mathrm{closed}}(n, t)$. -/
theorem cwControlInputMatrix_eq_closedForm {n : ℝ} (hn : n ≠ 0) (t : ℝ) :
    cwControlInputMatrix n t = cwControlInputClosedForm n t := by
  rw [cwControlInputMatrix_def, ← cwModalMatrix_mul_controlInputClosedForm hn t,
    ← Matrix.mul_assoc, cwModalMatrixInv_mul hn t, Matrix.one_mul]

/-- The drift-mode row (row 1) of `cwControlInputMatrix` is time-independent and equals
$[0, -3, 0]$ for all $t \in \mathbb{R}$ and $n \neq 0$. -/
theorem cwControlInputMatrix_row_one {n : ℝ} (hn : n ≠ 0) (t : ℝ) (j : Fin 3) :
    cwControlInputMatrix n t 1 j = if j = 1 then -3 else 0 := by
  rw [cwControlInputMatrix_eq_closedForm hn t]
  fin_cases j <;> simp [cwControlInputClosedForm_apply]

/-- Variation-of-parameters control dynamics in CW modal constant space: if $x(t)$ satisfies the
controlled Clohessy–Wiltshire ODE $\dot{x} = A_{\mathrm{CW}}(n) x + B_x u(t)$ at time $t$, then
the osculating modal constants $c(t) = \Psi_{\mathrm{CW}}(n, t)^{-1} x(t)$ satisfy
$\dot{c}(t) = B_c(n, t) u(t)$. -/
theorem hasDerivAt_cwModalConstants_controlled {n : ℝ} (hn : n ≠ 0) {x : ℝ → Fin 6 → ℝ}
    {u : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hx : HasDerivAt x
      (Dynamics.cwGenerator n *ᵥ x t + Dynamics.cwThrustInputMat 1 *ᵥ u t) t) :
    HasDerivAt (fun τ ↦ cwModalMatrixInv n τ *ᵥ x τ)
      (cwControlInputMatrix n t *ᵥ u t) t := by
  have hstm := Dynamics.hasDerivAt_cwSTM_sub_mulVec hn (T := 0) hx
  simp only [zero_sub, add_sub_cancel_left] at hstm
  rw [hasDerivAt_pi]; intro i
  have hfun : (fun τ ↦ (cwModalMatrixInv n τ *ᵥ x τ) i) =
      fun τ ↦ ∑ k : Fin 6, cwModalMatrixZeroInv n i k * (Dynamics.cwSTM n (-τ) *ᵥ x τ) k := by
    funext τ; rw [cwModalMatrixInv_def, ← Matrix.mulVec_mulVec]; rfl
  rw [hfun]
  have hsum : HasDerivAt
      (fun τ ↦ ∑ k : Fin 6, cwModalMatrixZeroInv n i k * (Dynamics.cwSTM n (-τ) *ᵥ x τ) k)
      (∑ k : Fin 6, cwModalMatrixZeroInv n i k *
        (Dynamics.cwSTM n (-t) *ᵥ (Dynamics.cwThrustInputMat 1 *ᵥ u t)) k) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pi.mp hstm k).const_mul _
  refine hsum.congr_deriv ?_
  change (cwModalMatrixZeroInv n *ᵥ
    (Dynamics.cwSTM n (-t) *ᵥ (Dynamics.cwThrustInputMat 1 *ᵥ u t))) i =
    (cwControlInputMatrix n t *ᵥ u t) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, cwControlInputMatrix_def, cwModalMatrixInv_def]

end ModalControl

/-! ### Concrete circular-orbit witness -/

section ConcreteWitness

/-- Joint intended-domain witness on a low-Earth circular reference orbit with mean motion
$n = 10^{-3}\,\mathrm{rad/s}$ and a non-drifting initial relative state
$x_0 = (100, 50, 20, 0, -1/5, 1/10)^T$ satisfying $\dot{y}_0 + 2 n x_0 = 0$: verifies
invertibility, exact determinant $4 / (3 n^2) = 4 \times 10^6 / 3$, modal recovery at $t = 0$,
fundamental ODE satisfaction, $(2\pi / n)$-periodicity, 2:1 ellipse geometry, and the
time-independent drift control row $[0, -3, 0]$. -/
theorem witness_cwModal_leo :
    let n : ℝ := 1 / 1000
    let x₀ : Fin 6 → ℝ := ![100, 50, 20, 0, -(1 / 5), 1 / 10]
    IsUnit (cwModalMatrix n 100) ∧
      (cwModalMatrix n 100).det = 4000000 / 3 ∧
      cwModalMatrix n 0 *ᵥ cwModalConstants n x₀ = x₀ ∧
      (∀ t : ℝ, HasDerivAt (cwModalState n (cwModalConstants n x₀))
        (Dynamics.cwGenerator n *ᵥ cwModalState n (cwModalConstants n x₀) t) t) ∧
      (∀ t : ℝ, cwModalState n (cwModalConstants n x₀) (t + 2 * Real.pi / n) =
        cwModalState n (cwModalConstants n x₀) t) ∧
      4 * (cwMode n 2 100 0) ^ 2 + (cwMode n 2 100 1) ^ 2 = 4000000 ∧
      cwControlInputMatrix n 100 1 0 = 0 ∧
      cwControlInputMatrix n 100 1 1 = -3 ∧
      cwControlInputMatrix n 100 1 2 = 0 := by
  intro n x₀
  have hn : n ≠ 0 := by norm_num [n]
  have hnodrift : x₀ 4 + 2 * n * x₀ 0 = 0 := by norm_num [n, x₀]
  refine ⟨isUnit_cwModalMatrix hn 100, ?_, cwModalMatrix_zero_mulVec_cwModalConstants hn x₀,
    fun t ↦ hasDerivAt_cwModalState hn (cwModalConstants n x₀) t,
    (cwModalState_periodic_iff_no_drift hn x₀).mpr hnodrift, ?_, ?_, ?_, ?_⟩
  · rw [det_cwModalMatrix hn 100]; norm_num [n]
  · rw [cwMode_two_ellipse hn 100]; norm_num [n]
  · rw [cwControlInputMatrix_row_one hn 100 0]; simp
  · rw [cwControlInputMatrix_row_one hn 100 1]; simp
  · rw [cwControlInputMatrix_row_one hn 100 2]; simp

end ConcreteWitness

end Papers.arxiv_2112_02678
