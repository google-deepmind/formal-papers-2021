module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald S. Passman, "On the counterexamples
   to the unit conjecture for group rings", arXiv:2108.06570, https://arxiv.org/abs/2108.06570.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_06570.MatrixRepresentation
public import Papers.arxiv_2108_06570.UnitFamilies
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Determinants of Murray's Unit Matrices and Matrix-Representation Bridge

This module connects the group-ring units $u_{n,t,w}, u'_{n,t,w} \in \mathbb{F}_d[\mathfrak{G}]$
to their $4 \times 4$ Laurent matrix images $U_{d,n,t,w}, U'_{d,n,t,w} \in
M_4(\mathbb{F}_d[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}])$ under `promislowMatrixRingHom (ZMod d)`, and
proves Passman's Proposition 1 ($\det U = \det U' = 1$) together with its $(n, t, w)$
generalization for all primes $d$ and all $n \in \mathbb{N}$ (handling both $n$ even and $n$ odd
when $d = 2$), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_06570.promislowMatrixRingHom_murrayUnitGen`,
  `promislowMatrixRingHom_murrayUnitInvGen`, `promislowMatrixRingHom_murrayUnit`,
  `promislowMatrixRingHom_murrayUnitInv`, `promislowMatrixRingHom_gardamUnit`: matrix images of
  the generalized, primary, and Gardam units and their explicit inverses.
* `Papers.arxiv_2108_06570.matUGen_mul_matUInvGen`, `matUInvGen_mul_matUGen`,
  `isUnit_matUGen`, `matU_mul_matUInv`, `matUInv_mul_matU`, `isUnit_matU`: two-sided matrix
  invertibility in characteristic $d$.
* `Papers.arxiv_2108_06570.evalZOneAlgHom_mapMatrix_matHGen_of_two_lt`,
  `evalZOneAlgHom_mapMatrix_matHGen_two_of_even`,
  `evalZOneAlgHom_mapMatrix_matHGen_two_of_odd`: behavior of $\overline{H}$ under $z \mapsto 1$
  for $d > 2$ and for $d = 2$ according to the parity of $n$.
* `Papers.arxiv_2108_06570.det_matUGen`, `det_matUInvGen`: generalized determinant identities
  $\det U_{d,n,t,w} = \det U'_{d,n,t,w} = 1$.
* `Papers.arxiv_2108_06570.det_matU`, `det_matUInv`,
  `det_promislowMatrixRingHom_murrayUnit`, `det_promislowMatrixRingHom_gardamUnit`: Passman's
  Proposition 1 ($\det U = \det U' = 1$).
* `Papers.arxiv_2108_06570.passman_main_results_nonvacuous`: simultaneous non-vacuity witness
  verifying all hypotheses and conclusions on concrete intended-domain objects.

## Source correspondence

All references are to D. S. Passman, *On the Counterexamples to the Unit Conjecture for Group
Rings*, `arXiv:2108.06570v2` (`main.tex`):
* Lines 102–150: Proposition 1 (`det_matU`, `det_matUInv`), proved via specialization to
  $z = 1$ (`det_evalZOneAlgHom_mapMatrix_matUGen`) and $x = y = -1$
  (`det_evalXYNegOneAlgHom_mapMatrix_matUGen`).
* Lines 202–205: extension of Proposition 1 to the triply infinite $(n, t, w)$ family, including
  the parity distinction $\overline{H} = 0$ ($n$ even) versus $\overline{H} = I$ ($n$ odd) at
  $d = 2$ (`evalZOneAlgHom_mapMatrix_matHGen_two_of_even`,
  `evalZOneAlgHom_mapMatrix_matHGen_two_of_odd`, `det_matUGen`, `det_matUInvGen`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06570

/-! ### 1. Matrix-Representation Images and Two-Sided Matrix Invertibility -/

section MatrixBridge

/-- Under `promislowMatrixRingHom (ZMod d)`, `elemHGen d n t` maps to `matHGen d n t`. -/
@[simp]
theorem promislowMatrixRingHom_elemHGen (d n : ℕ) (t : ℤ) :
    promislowMatrixRingHom (ZMod d) (elemHGen d n t) = matHGen d n t := by
  rw [elemHGen_def, matHGen_def]
  simp only [map_mul, map_pow, map_sub, map_one, map_sum, promislowMatrixRingHom_single_genZ_zpow]

/-- Under `promislowMatrixRingHom (ZMod d)`, `murrayUnitGen d n t w` maps to `matUGen d n t w`. -/
@[simp]
theorem promislowMatrixRingHom_murrayUnitGen (d n : ℕ) (t w : ℤ) :
    promislowMatrixRingHom (ZMod d) (murrayUnitGen d n t w) = matUGen d n t w := by
  rw [murrayUnitGen_def, elemPGen_def, elemQGen_def, elemRGen_def, elemSGen_def,
    matUGen_def, matPGen_def, matQGen_def, matRGen_def, matSGen_def]
  simp only [map_add, map_mul, map_one, map_ofNat,
    promislowMatrixRingHom_single_genA, promislowMatrixRingHom_single_genB,
    promislowMatrixRingHom_single_genC, promislowMatrixRingHom_single_genX,
    promislowMatrixRingHom_single_genX_inv, promislowMatrixRingHom_single_genY,
    promislowMatrixRingHom_single_genY_inv, promislowMatrixRingHom_single_genZ_zpow,
    promislowMatrixRingHom_elemHGen]

/-- Under `promislowMatrixRingHom (ZMod d)`, `murrayUnitInvGen d n t w` maps to
`matUInvGen d n t w`. -/
@[simp]
theorem promislowMatrixRingHom_murrayUnitInvGen (d n : ℕ) (t w : ℤ) :
    promislowMatrixRingHom (ZMod d) (murrayUnitInvGen d n t w) = matUInvGen d n t w := by
  rw [murrayUnitInvGen_def, elemPInvGen_def, elemQInvGen_def, elemRInvGen_def, elemSInvGen_def,
    elemQGen_def, elemRGen_def, matUInvGen_def, matPInvGen_def, matQInvGen_def, matRInvGen_def,
    matSInvGen_def, matQGen_def, matRGen_def]
  simp only [map_add, map_neg, map_mul, map_one, map_ofNat,
    promislowMatrixRingHom_single_genA, promislowMatrixRingHom_single_genB,
    promislowMatrixRingHom_single_genC, promislowMatrixRingHom_single_genX,
    promislowMatrixRingHom_single_genX_inv, promislowMatrixRingHom_single_genY,
    promislowMatrixRingHom_single_genY_inv, promislowMatrixRingHom_single_genZ_zpow,
    promislowMatrixRingHom_elemHGen]

/-- Under `promislowMatrixRingHom (ZMod d)`, Murray's unit `murrayUnit d t w` maps to `matU d t w`.
-/
@[simp]
theorem promislowMatrixRingHom_murrayUnit (d : ℕ) (t w : ℤ) :
    promislowMatrixRingHom (ZMod d) (murrayUnit d t w) = matU d t w := by
  rw [← murrayUnitGen_one, promislowMatrixRingHom_murrayUnitGen, matUGen_one]

/-- Under `promislowMatrixRingHom (ZMod d)`, `murrayUnitInv d t w` maps to `matUInv d t w`. -/
@[simp]
theorem promislowMatrixRingHom_murrayUnitInv (d : ℕ) (t w : ℤ) :
    promislowMatrixRingHom (ZMod d) (murrayUnitInv d t w) = matUInv d t w := by
  rw [← murrayUnitInvGen_one, promislowMatrixRingHom_murrayUnitInvGen, matUInvGen_one]

/-- Under `promislowMatrixRingHom (ZMod d)`, the base Murray unit `murrayUnit0 d` maps to
`matU d 0 0`. -/
@[simp]
theorem promislowMatrixRingHom_murrayUnit0 (d : ℕ) :
    promislowMatrixRingHom (ZMod d) (murrayUnit0 d) = matU d 0 0 := by
  rw [← murrayUnit_zero_zero, promislowMatrixRingHom_murrayUnit]

/-- Under `promislowMatrixRingHom (ZMod 2)`, Gardam's unit `gardamUnit` maps to `matU 2 0 0`. -/
@[simp]
theorem promislowMatrixRingHom_gardamUnit :
    promislowMatrixRingHom (ZMod 2) gardamUnit = matU 2 0 0 := by
  rw [gardamUnit_def, promislowMatrixRingHom_murrayUnit0]

/-- Right matrix invertibility: $U_{d,n,t,w} U'_{d,n,t,w} = I_4$ for every prime $d$. -/
theorem matUGen_mul_matUInvGen (d n : ℕ) [Fact d.Prime] (t w : ℤ) :
    matUGen d n t w * matUInvGen d n t w = 1 := by
  rw [← promislowMatrixRingHom_murrayUnitGen, ← promislowMatrixRingHom_murrayUnitInvGen,
    ← map_mul, murrayUnitGen_mul_inv, map_one]

/-- Left matrix invertibility: $U'_{d,n,t,w} U_{d,n,t,w} = I_4$ for every prime $d$. -/
theorem matUInvGen_mul_matUGen (d n : ℕ) [Fact d.Prime] (t w : ℤ) :
    matUInvGen d n t w * matUGen d n t w = 1 := by
  rw [← promislowMatrixRingHom_murrayUnitInvGen, ← promislowMatrixRingHom_murrayUnitGen,
    ← map_mul, murrayUnitInvGen_mul_self, map_one]

/-- Every generalized matrix `matUGen d n t w` is a two-sided unit in
$M_4(\mathbb{F}_d[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}])$ for prime $d$. -/
theorem isUnit_matUGen (d n : ℕ) [Fact d.Prime] (t w : ℤ) : IsUnit (matUGen d n t w) :=
  isUnit_iff_exists.mpr
    ⟨matUInvGen d n t w, matUGen_mul_matUInvGen d n t w, matUInvGen_mul_matUGen d n t w⟩

/-- The determinant of `matUGen d n t w` is a unit in
$\mathbb{F}_d[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}]$ for every prime $d$. -/
theorem isUnit_det_matUGen (d n : ℕ) [Fact d.Prime] (t w : ℤ) :
    IsUnit (Matrix.det (matUGen d n t w)) :=
  isUnit_iff_exists.mpr
    ⟨Matrix.det (matUInvGen d n t w),
      by rw [← Matrix.det_mul, matUGen_mul_matUInvGen, Matrix.det_one],
      by rw [← Matrix.det_mul, matUInvGen_mul_matUGen, Matrix.det_one]⟩

/-- Right matrix invertibility for the primary $(d, t, w)$ family: $U U' = I_4$. -/
theorem matU_mul_matUInv (d : ℕ) [Fact d.Prime] (t w : ℤ) :
    matU d t w * matUInv d t w = 1 := by
  simpa [matUGen_one, matUInvGen_one] using matUGen_mul_matUInvGen d 1 t w

/-- Left matrix invertibility for the primary $(d, t, w)$ family: $U' U = I_4$. -/
theorem matUInv_mul_matU (d : ℕ) [Fact d.Prime] (t w : ℤ) :
    matUInv d t w * matU d t w = 1 := by
  simpa [matUGen_one, matUInvGen_one] using matUInvGen_mul_matUGen d 1 t w

/-- Every primary matrix `matU d t w` is a unit in
$M_4(\mathbb{F}_d[x^{\pm 1}, y^{\pm 1}, z^{\pm 1}])$ for prime $d$. -/
theorem isUnit_matU (d : ℕ) [Fact d.Prime] (t w : ℤ) : IsUnit (matU d t w) := by
  simpa [matUGen_one] using isUnit_matUGen d 1 t w

end MatrixBridge

/-! ### 2. Proposition 1 and Generalized $(n, t, w)$ Determinant Identities -/

section Determinants

/-- Under $z \mapsto 1$, the generalized matrix $H_{d,n,t}$ vanishes whenever $d > 2$. -/
theorem evalZOneAlgHom_mapMatrix_matHGen_of_two_lt {d : ℕ} (hd : 2 < d) (n : ℕ) (t : ℤ) :
    (evalZOneAlgHom (ZMod d)).mapMatrix (matHGen d n t) = 0 := by
  have hd0 : d - 2 ≠ 0 := by omega
  rw [matHGen_def]
  simp only [map_mul, map_pow, map_sub, map_one, evalZOneAlgHom_mapMatrix_matZPow, sub_self,
    zero_pow hd0, zero_mul]

/-- At $d = 2$ and $n$ even, $H_{2,n,t}$ specializes under $z \mapsto 1$ to $0$. -/
theorem evalZOneAlgHom_mapMatrix_matHGen_two_of_even {n : ℕ} (hn : Even n) (t : ℤ) :
    (evalZOneAlgHom (ZMod 2)).mapMatrix (matHGen 2 n t) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h2M : (2 : Matrix (Fin 4) (Fin 4) (Laurent2 (ZMod 2))) = 0 := by
    ext m l; simp [Matrix.ofNat_apply, AddMonoidAlgebra.ofNat_def, h2]
  rw [matHGen_def]
  simp only [Nat.sub_self, pow_zero, one_mul, map_sum, evalZOneAlgHom_mapMatrix_matZPow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rcases hn with ⟨k, rfl⟩
  rw [Nat.cast_add, ← two_mul, h2M, zero_mul]

/-- At $d = 2$ and $n$ odd, $H_{2,n,t}$ specializes under $z \mapsto 1$ to the identity matrix
$I_4$. -/
theorem evalZOneAlgHom_mapMatrix_matHGen_two_of_odd {n : ℕ} (hn : Odd n) (t : ℤ) :
    (evalZOneAlgHom (ZMod 2)).mapMatrix (matHGen 2 n t) = 1 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h2M : (2 : Matrix (Fin 4) (Fin 4) (Laurent2 (ZMod 2))) = 0 := by
    ext m l; simp [Matrix.ofNat_apply, AddMonoidAlgebra.ofNat_def, h2]
  rw [matHGen_def]
  simp only [Nat.sub_self, pow_zero, one_mul, map_sum, evalZOneAlgHom_mapMatrix_matZPow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rcases hn with ⟨k, rfl⟩
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2M, zero_mul, zero_add, Nat.cast_one]

/-- Under $x, y \mapsto -1$, the determinant of `matUGen d n t w` specializes to $1$ for every
prime $d$, every $n \in \mathbb{N}$, and all $t, w \in \mathbb{Z}$. -/
theorem det_evalXYNegOneAlgHom_mapMatrix_matUGen (d n : ℕ) [Fact d.Prime] (t w : ℤ) :
    evalXYNegOneAlgHom (ZMod d) (Matrix.det (matUGen d n t w)) = 1 := by
  have hmat : (evalXYNegOneAlgHom (ZMod d)).mapMatrix (matUGen d n t w) =
      (evalXYNegOneAlgHom (ZMod d)).mapMatrix (matZPow (ZMod d) (2 * t - 1) * matC (ZMod d)) := by
    rw [matUGen_def, matPGen_def, matQGen_def, matRGen_def, matSGen_def]
    simp only [map_add, map_mul, map_one, map_ofNat, evalXYNegOneAlgHom_mapMatrix_matX,
      evalXYNegOneAlgHom_mapMatrix_matXInv, evalXYNegOneAlgHom_mapMatrix_matY,
      evalXYNegOneAlgHom_mapMatrix_matYInv, add_neg_cancel, mul_zero, zero_mul, add_zero,
      zero_add]
    have h4s : (4 : Laurent1 (ZMod d)) + (-1) + (-1) + (-1) + (-1) = 0 := by norm_num
    have h4 : (4 : Matrix (Fin 4) (Fin 4) (Laurent1 (ZMod d))) + (-1) + (-1) + (-1) + (-1) = 0 := by
      ext m l; by_cases hml : m = l <;> simp [Matrix.add_apply, Matrix.ofNat_apply, hml, h4s]
    rw [h4, zero_mul, add_zero]
  change (evalXYNegOneAlgHom (ZMod d)).toRingHom (Matrix.det (matUGen d n t w)) = 1
  rw [RingHom.map_det]
  change Matrix.det ((evalXYNegOneAlgHom (ZMod d)).mapMatrix (matUGen d n t w)) = 1
  rw [hmat]
  change Matrix.det
    ((evalXYNegOneAlgHom (ZMod d)).toRingHom.mapMatrix
      (matZPow (ZMod d) (2 * t - 1) * matC (ZMod d))) = 1
  rw [← RingHom.map_det, Matrix.det_mul, det_matZPow, det_matC, mul_one, map_one]

private lemma det_charTwo_scaled_matrix_eq {R : Type*} [CommRing R] (x xi y yi : R)
    (hxxi : x * xi = 1) (hyyi : y * yi = 1) :
    Matrix.diagonal ![x * y, x * y, x ^ 2 * y ^ 2, x * y ^ 2] *
      (((1 + Matrix.diagonal ![x, x, xi, xi]) *
          (Matrix.diagonal ![xi, xi, x, x] + Matrix.diagonal ![yi, y, yi, y])) *
        Matrix.of ![![0, 1, 0, 0], ![x, 0, 0, 0], ![0, 0, 0, xi * y], ![0, 0, yi, 0]] +
      ((1 + Matrix.diagonal ![yi, y, yi, y]) *
          (Matrix.diagonal ![x, x, xi, xi] + Matrix.diagonal ![y, yi, y, yi])) *
        Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![y, 0, 0, 0], ![0, yi, 0, 0]] +
      (1 + Matrix.diagonal ![x, x, xi, xi] + Matrix.diagonal ![xi, xi, x, x] +
          Matrix.diagonal ![y, yi, y, yi] + Matrix.diagonal ![yi, y, yi, y]) *
        Matrix.of ![![0, 0, 0, 1], ![0, 0, x, 0], ![0, xi, 0, 0], ![1, 0, 0, 0]]) =
    Matrix.of
      ![![0, (1 + x) * (y + x), (y + 1) * x * (x + y),
          x * y + x ^ 2 * y + y + x * y ^ 2 + x],
        ![(1 + x) * (1 + x * y) * (x * y), 0,
          (x + x ^ 2 + 1 + x * y) * (x * y) + x ^ 2, (1 + y) * (x ^ 2 * y + x)],
        ![(y + 1) * (1 + x * y) * (x * y ^ 2),
          (x + x ^ 2 + 1 + x * y) * y ^ 2 + x * y, 0, (x + 1) * (x * y + 1) * y ^ 2],
        ![x * y ^ 2 + x ^ 2 * y ^ 2 + y ^ 2 + x * y ^ 3 + x * y,
          (1 + y) * (y + x), (x + 1) * (x + y) * y, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.add_apply, Fin.sum_univ_four]
  · linear_combination (1 + x) * y * hxxi + (1 + x) * x * hyyi
  · linear_combination x * (x + y) * hyyi
  · linear_combination y * hxxi + x * hyyi
  · linear_combination x * y * (1 + x) * hxxi
  · linear_combination x * y * hxxi + x ^ 2 * hyyi
  · linear_combination x * (1 + y) * hyyi
  · linear_combination x * y ^ 2 * (1 + y) * hxxi +
      (x * y ^ 2 * (xi + y) + (x - 1) * y ^ 2 * (x * xi + x * y)) * hyyi
  · linear_combination y ^ 2 * (x + x * xi + 1 + x ^ 2 + x * y) * hxxi +
      x * y * hxxi + x ^ 2 * y * xi * hyyi
  · linear_combination y ^ 2 * (x + x * xi + 1) * (x * y + 1) * hxxi +
      y ^ 2 * x ^ 2 * (1 + xi) * xi * hyyi
  · linear_combination y ^ 2 * hxxi + x * y * hyyi
  · linear_combination (1 + y) * y ^ 2 * yi * hxxi + (1 + y) * (y + x * y * yi + x) * hyyi
  · linear_combination y ^ 2 * (x + y) * yi * hxxi + (1 + x) * (x + y) * y * hyyi

private theorem det_charTwo_poly_aux {R : Type*} [CommRing R] (x xi y yi : R)
    (hxxi : x * xi = 1) (hyyi : y * yi = 1) (h2R : (2 : R) = 0) :
    Matrix.det
      (((1 + Matrix.diagonal ![x, x, xi, xi]) *
          (Matrix.diagonal ![xi, xi, x, x] + Matrix.diagonal ![yi, y, yi, y])) *
        Matrix.of ![![0, 1, 0, 0], ![x, 0, 0, 0], ![0, 0, 0, xi * y], ![0, 0, yi, 0]] +
      ((1 + Matrix.diagonal ![yi, y, yi, y]) *
          (Matrix.diagonal ![x, x, xi, xi] + Matrix.diagonal ![y, yi, y, yi])) *
        Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![y, 0, 0, 0], ![0, yi, 0, 0]] +
      (1 + Matrix.diagonal ![x, x, xi, xi] + Matrix.diagonal ![xi, xi, x, x] +
          Matrix.diagonal ![y, yi, y, yi] + Matrix.diagonal ![yi, y, yi, y]) *
        Matrix.of ![![0, 0, 0, 1], ![0, 0, x, 0], ![0, xi, 0, 0], ![1, 0, 0, 0]]) = 1 := by
  have hu : IsUnit (x ^ 5 * y ^ 6) :=
    ((isUnit_iff_exists.mpr ⟨xi, hxxi, mul_comm x xi ▸ hxxi⟩).pow 5).mul
      ((isUnit_iff_exists.mpr ⟨yi, hyyi, mul_comm y yi ▸ hyyi⟩).pow 6)
  apply hu.mul_left_cancel
  have hscale :
      (x ^ 5 * y ^ 6) *
        Matrix.det
          (((1 + Matrix.diagonal ![x, x, xi, xi]) *
              (Matrix.diagonal ![xi, xi, x, x] + Matrix.diagonal ![yi, y, yi, y])) *
            Matrix.of ![![0, 1, 0, 0], ![x, 0, 0, 0], ![0, 0, 0, xi * y], ![0, 0, yi, 0]] +
          ((1 + Matrix.diagonal ![yi, y, yi, y]) *
              (Matrix.diagonal ![x, x, xi, xi] + Matrix.diagonal ![y, yi, y, yi])) *
            Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![y, 0, 0, 0], ![0, yi, 0, 0]] +
          (1 + Matrix.diagonal ![x, x, xi, xi] + Matrix.diagonal ![xi, xi, x, x] +
              Matrix.diagonal ![y, yi, y, yi] + Matrix.diagonal ![yi, y, yi, y]) *
            Matrix.of ![![0, 0, 0, 1], ![0, 0, x, 0], ![0, xi, 0, 0], ![1, 0, 0, 0]]) =
      Matrix.det
        (Matrix.diagonal ![x * y, x * y, x ^ 2 * y ^ 2, x * y ^ 2] *
          (((1 + Matrix.diagonal ![x, x, xi, xi]) *
              (Matrix.diagonal ![xi, xi, x, x] + Matrix.diagonal ![yi, y, yi, y])) *
            Matrix.of ![![0, 1, 0, 0], ![x, 0, 0, 0], ![0, 0, 0, xi * y], ![0, 0, yi, 0]] +
          ((1 + Matrix.diagonal ![yi, y, yi, y]) *
              (Matrix.diagonal ![x, x, xi, xi] + Matrix.diagonal ![y, yi, y, yi])) *
            Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![y, 0, 0, 0], ![0, yi, 0, 0]] +
          (1 + Matrix.diagonal ![x, x, xi, xi] + Matrix.diagonal ![xi, xi, x, x] +
              Matrix.diagonal ![y, yi, y, yi] + Matrix.diagonal ![yi, y, yi, y]) *
            Matrix.of ![![0, 0, 0, 1], ![0, 0, x, 0], ![0, xi, 0, 0], ![1, 0, 0, 0]])) := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]
    ring
  have hcast : ∀ (n : ℕ) [n.AtLeastTwo], (OfNat.ofNat n : R) = ((n % 2 : ℕ) : R) := fun n _ ↦ by
    change (n : R) = ((n % 2 : ℕ) : R)
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2R, zero_mul, zero_add]
  rw [hscale, det_charTwo_scaled_matrix_eq x xi y yi hxxi hyyi, det_matrix_fin_four]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue, zero_mul, zero_sub, sub_zero,
    add_zero, mul_one]
  ring_nf
  simp only [hcast]
  linear_combination -(x ^ 5 * y ^ 6) * h2R

private theorem det_charTwo_reduced_matU :
    Matrix.det
      (((1 + (evalZOneAlgHom (ZMod 2)).mapMatrix (matX (ZMod 2))) *
          ((evalZOneAlgHom (ZMod 2)).mapMatrix (matXInv (ZMod 2)) +
            (evalZOneAlgHom (ZMod 2)).mapMatrix (matYInv (ZMod 2)))) *
        (evalZOneAlgHom (ZMod 2)).mapMatrix (matA (ZMod 2)) +
      ((1 + (evalZOneAlgHom (ZMod 2)).mapMatrix (matYInv (ZMod 2))) *
          ((evalZOneAlgHom (ZMod 2)).mapMatrix (matX (ZMod 2)) +
            (evalZOneAlgHom (ZMod 2)).mapMatrix (matY (ZMod 2)))) *
        (evalZOneAlgHom (ZMod 2)).mapMatrix (matB (ZMod 2)) +
      (1 + (evalZOneAlgHom (ZMod 2)).mapMatrix (matX (ZMod 2)) +
          (evalZOneAlgHom (ZMod 2)).mapMatrix (matXInv (ZMod 2)) +
          (evalZOneAlgHom (ZMod 2)).mapMatrix (matY (ZMod 2)) +
          (evalZOneAlgHom (ZMod 2)).mapMatrix (matYInv (ZMod 2))) *
        (evalZOneAlgHom (ZMod 2)).mapMatrix (matC (ZMod 2))) = 1 := by
  let x : Laurent2 (ZMod 2) := AddMonoidAlgebra.single (1, 0) (1 : ZMod 2)
  let xi : Laurent2 (ZMod 2) := AddMonoidAlgebra.single (-1, 0) (1 : ZMod 2)
  let y : Laurent2 (ZMod 2) := AddMonoidAlgebra.single (0, 1) (1 : ZMod 2)
  let yi : Laurent2 (ZMod 2) := AddMonoidAlgebra.single (0, -1) (1 : ZMod 2)
  have hX : (evalZOneAlgHom (ZMod 2)).mapMatrix (matX (ZMod 2)) =
      Matrix.diagonal ![x, x, xi, xi] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matX_def, laurentX_def, laurentXInv_def, x, xi]
  have hXI : (evalZOneAlgHom (ZMod 2)).mapMatrix (matXInv (ZMod 2)) =
      Matrix.diagonal ![xi, xi, x, x] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matXInv_def, laurentX_def, laurentXInv_def, x, xi]
  have hY : (evalZOneAlgHom (ZMod 2)).mapMatrix (matY (ZMod 2)) =
      Matrix.diagonal ![y, yi, y, yi] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matY_def, laurentY_def, laurentYInv_def, y, yi]
  have hYI : (evalZOneAlgHom (ZMod 2)).mapMatrix (matYInv (ZMod 2)) =
      Matrix.diagonal ![yi, y, yi, y] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matYInv_def, laurentY_def, laurentYInv_def, y, yi]
  have hA : (evalZOneAlgHom (ZMod 2)).mapMatrix (matA (ZMod 2)) =
      Matrix.of ![![0, 1, 0, 0], ![x, 0, 0, 0], ![0, 0, 0, xi * y], ![0, 0, yi, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matA_def, laurentX_def, x, xi, y, yi, AddMonoidAlgebra.single_mul_single]
  have hB : (evalZOneAlgHom (ZMod 2)).mapMatrix (matB (ZMod 2)) =
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![y, 0, 0, 0], ![0, yi, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matB_def, laurentY_def, laurentYInv_def, y, yi]
  have hC : (evalZOneAlgHom (ZMod 2)).mapMatrix (matC (ZMod 2)) =
      Matrix.of ![![0, 0, 0, 1], ![0, 0, x, 0], ![0, xi, 0, 0], ![1, 0, 0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matC_def, laurentX_def, laurentZ_def, x, xi, ← Prod.mk_zero_zero,
        evalZOneAlgHom_single, AddMonoidAlgebra.one_def]
  have hxxi : x * xi = 1 := by
    simp [x, xi, AddMonoidAlgebra.single_mul_single, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]
  have hyyi : y * yi = 1 := by
    simp [y, yi, AddMonoidAlgebra.single_mul_single, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]
  have h2L : (2 : Laurent2 (ZMod 2)) = 0 := by
    ext p
    have h2Z : (2 : ZMod 2) = 0 := rfl
    simp [AddMonoidAlgebra.ofNat_def, h2Z]
  rw [hX, hXI, hY, hYI, hA, hB, hC]
  exact det_charTwo_poly_aux x xi y yi hxxi hyyi h2L

/-- Under $z \mapsto 1$, the determinant of `matUGen d n t w` specializes to $1$ for every prime
$d$, every $n \in \mathbb{N}$ (both even and odd at $d = 2$), and all $t, w \in \mathbb{Z}$. -/
theorem det_evalZOneAlgHom_mapMatrix_matUGen (d n : ℕ) [Fact d.Prime] (t w : ℤ) :
    evalZOneAlgHom (ZMod d) (Matrix.det (matUGen d n t w)) = 1 := by
  have hPrime : d.Prime := Fact.out
  rcases eq_or_lt_of_le hPrime.two_le with rfl | hd
  · rcases Nat.even_or_odd n with hn | hn
    · have hmat : (evalZOneAlgHom (ZMod 2)).mapMatrix (matUGen 2 n t w) =
          (evalZOneAlgHom (ZMod 2)).mapMatrix (matC (ZMod 2)) := by
        rw [matUGen_def, matPGen_def, matQGen_def, matRGen_def, matSGen_def]
        simp only [map_add, map_mul, map_one, evalZOneAlgHom_mapMatrix_matZPow,
          evalZOneAlgHom_mapMatrix_matHGen_two_of_even hn t, mul_zero, zero_mul, add_zero,
          zero_add, one_mul]
      change (evalZOneAlgHom (ZMod 2)).toRingHom (Matrix.det (matUGen 2 n t w)) = 1
      rw [RingHom.map_det]
      change Matrix.det ((evalZOneAlgHom (ZMod 2)).mapMatrix (matUGen 2 n t w)) = 1
      rw [hmat]
      change Matrix.det ((evalZOneAlgHom (ZMod 2)).toRingHom.mapMatrix (matC (ZMod 2))) = 1
      rw [← RingHom.map_det, det_matC, map_one]
    · have h2' : (1 : ZMod 2) + 1 = 0 := rfl
      have h2L : (1 : Laurent2 (ZMod 2)) + 1 = 0 := by
        rw [AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add, h2',
          AddMonoidAlgebra.single_zero]
      have h2 : (1 : Matrix (Fin 4) (Fin 4) (Laurent2 (ZMod 2))) + 1 = 0 := by
        ext m l
        fin_cases m <;> fin_cases l <;> simp [Matrix.add_apply, h2L]
      have h4' : (4 : ZMod 2) = 0 := rfl
      have h4 : (4 : Matrix (Fin 4) (Fin 4) (Laurent2 (ZMod 2))) = 0 := by
        ext m l
        fin_cases m <;> fin_cases l <;>
          simp [Matrix.ofNat_apply, AddMonoidAlgebra.ofNat_def, h4']
      have hmat : (evalZOneAlgHom (ZMod 2)).mapMatrix (matUGen 2 n t w) =
          ((1 + (evalZOneAlgHom (ZMod 2)).mapMatrix (matX (ZMod 2))) *
              ((evalZOneAlgHom (ZMod 2)).mapMatrix (matXInv (ZMod 2)) +
                (evalZOneAlgHom (ZMod 2)).mapMatrix (matYInv (ZMod 2)))) *
            (evalZOneAlgHom (ZMod 2)).mapMatrix (matA (ZMod 2)) +
          ((1 + (evalZOneAlgHom (ZMod 2)).mapMatrix (matYInv (ZMod 2))) *
              ((evalZOneAlgHom (ZMod 2)).mapMatrix (matX (ZMod 2)) +
                (evalZOneAlgHom (ZMod 2)).mapMatrix (matY (ZMod 2)))) *
            (evalZOneAlgHom (ZMod 2)).mapMatrix (matB (ZMod 2)) +
          (1 + (evalZOneAlgHom (ZMod 2)).mapMatrix (matX (ZMod 2)) +
              (evalZOneAlgHom (ZMod 2)).mapMatrix (matXInv (ZMod 2)) +
              (evalZOneAlgHom (ZMod 2)).mapMatrix (matY (ZMod 2)) +
              (evalZOneAlgHom (ZMod 2)).mapMatrix (matYInv (ZMod 2))) *
            (evalZOneAlgHom (ZMod 2)).mapMatrix (matC (ZMod 2)) := by
        rw [matUGen_def, matPGen_def, matQGen_def, matRGen_def, matSGen_def]
        simp only [map_add, map_mul, map_one, map_ofNat, evalZOneAlgHom_mapMatrix_matZPow,
          evalZOneAlgHom_mapMatrix_matHGen_two_of_odd hn t, h2, h4, mul_zero, add_zero,
          zero_add, one_mul, mul_one, ← add_assoc]
      change (evalZOneAlgHom (ZMod 2)).toRingHom (Matrix.det (matUGen 2 n t w)) = 1
      rw [RingHom.map_det]
      change Matrix.det ((evalZOneAlgHom (ZMod 2)).mapMatrix (matUGen 2 n t w)) = 1
      rw [hmat]
      exact det_charTwo_reduced_matU
  · have hmat : (evalZOneAlgHom (ZMod d)).mapMatrix (matUGen d n t w) =
        (evalZOneAlgHom (ZMod d)).mapMatrix (matC (ZMod d)) := by
      rw [matUGen_def, matPGen_def, matQGen_def, matRGen_def, matSGen_def]
      simp only [map_add, map_mul, map_one, evalZOneAlgHom_mapMatrix_matZPow,
        evalZOneAlgHom_mapMatrix_matHGen_of_two_lt hd n t, mul_zero, zero_mul, add_zero,
        zero_add, one_mul]
    change (evalZOneAlgHom (ZMod d)).toRingHom (Matrix.det (matUGen d n t w)) = 1
    rw [RingHom.map_det]
    change Matrix.det ((evalZOneAlgHom (ZMod d)).mapMatrix (matUGen d n t w)) = 1
    rw [hmat]
    change Matrix.det ((evalZOneAlgHom (ZMod d)).toRingHom.mapMatrix (matC (ZMod d))) = 1
    rw [← RingHom.map_det, det_matC, map_one]

/-- **Generalized Proposition 1**: for every prime $d$, every $n \in \mathbb{N}$, and all
$t, w \in \mathbb{Z}$, the $4 \times 4$ Laurent matrix $U_{d,n,t,w}$ has determinant $1$. -/
theorem det_matUGen (d n : ℕ) [Fact d.Prime] (t w : ℤ) :
    Matrix.det (matUGen d n t w) = 1 :=
  eq_one_of_isUnit_of_evalZOne_of_evalXYNegOne
    (isUnit_det_matUGen d n t w)
    (det_evalZOneAlgHom_mapMatrix_matUGen d n t w)
    (det_evalXYNegOneAlgHom_mapMatrix_matUGen d n t w)

/-- **Generalized Proposition 1 (inverse matrix)**: for every prime $d$, every $n \in \mathbb{N}$,
and all $t, w \in \mathbb{Z}$, the inverse matrix $U'_{d,n,t,w}$ has determinant $1$. -/
theorem det_matUInvGen (d n : ℕ) [Fact d.Prime] (t w : ℤ) :
    Matrix.det (matUInvGen d n t w) = 1 := by
  have hmul := congrArg Matrix.det (matUGen_mul_matUInvGen d n t w)
  rw [Matrix.det_mul, det_matUGen, one_mul, Matrix.det_one] at hmul
  exact hmul

/-- **Proposition 1 (Passman, `arXiv:2108.06570v2`)**: for every prime $d$ and all
$t, w \in \mathbb{Z}$, Murray's matrix $U$ has determinant $1$. -/
theorem det_matU (d : ℕ) [Fact d.Prime] (t w : ℤ) :
    Matrix.det (matU d t w) = 1 := by
  simpa [matUGen_one] using det_matUGen d 1 t w

/-- **Proposition 1 (Passman, `arXiv:2108.06570v2`)**: for every prime $d$ and all
$t, w \in \mathbb{Z}$, the inverse matrix $U'$ has determinant $1$. -/
theorem det_matUInv (d : ℕ) [Fact d.Prime] (t w : ℤ) :
    Matrix.det (matUInv d t w) = 1 := by
  simpa [matUInvGen_one] using det_matUInvGen d 1 t w

/-- Every Murray unit `murrayUnit d t w` maps under `promislowMatrixRingHom (ZMod d)` to a
matrix of determinant $1$. -/
theorem det_promislowMatrixRingHom_murrayUnit (d : ℕ) [Fact d.Prime] (t w : ℤ) :
    Matrix.det (promislowMatrixRingHom (ZMod d) (murrayUnit d t w)) = 1 := by
  rw [promislowMatrixRingHom_murrayUnit, det_matU]

/-- Gardam's unit in $\mathbb{F}_2[\mathfrak{G}]$ maps under `promislowMatrixRingHom (ZMod 2)`
to a matrix of determinant $1$. -/
theorem det_promislowMatrixRingHom_gardamUnit :
    Matrix.det (promislowMatrixRingHom (ZMod 2) gardamUnit) = 1 := by
  rw [promislowMatrixRingHom_gardamUnit, det_matU]

end Determinants

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Joint non-vacuity verification on concrete intended-domain objects: the Promislow group
$\mathfrak{G}$ is torsion-free (`IsMulTorsionFree PromislowGroup`), Gardam's unit ($d = 2, n = 1,
t = 0, w = 0$), the even-$n$ unit ($d = 2, n = 2, t = 1, w = -1$), and the odd-characteristic
unit ($d = 3, n = 2, t = 1, w = -1$) simultaneously satisfy nontriviality, two-sided
invertibility, pairwise distinctness, and unit-determinant $4 \times 4$ matrix representations. -/
theorem passman_main_results_nonvacuous :
    IsMulTorsionFree PromislowGroup ∧
      IsNontrivialGroupRingUnit gardamUnit ∧
      IsNontrivialGroupRingUnit (murrayUnitGen 2 2 1 (-1)) ∧
      IsNontrivialGroupRingUnit (murrayUnitGen 3 2 1 (-1)) ∧
      gardamUnit ≠ murrayUnitGen 2 2 1 (-1) ∧
      Matrix.det (promislowMatrixRingHom (ZMod 2) gardamUnit) = 1 ∧
      Matrix.det (promislowMatrixRingHom (ZMod 2) (murrayUnitGen 2 2 1 (-1))) = 1 ∧
      Matrix.det (promislowMatrixRingHom (ZMod 3) (murrayUnitGen 3 2 1 (-1))) = 1 := by
  refine ⟨isMulTorsionFree_promislowGroup,
    isNontrivialGroupRingUnit_gardamUnit,
    isNontrivialGroupRingUnit_murrayUnitGen (d := 2) (by omega) 1 (-1),
    isNontrivialGroupRingUnit_murrayUnitGen (d := 3) (by omega) 1 (-1),
    ?_,
    det_promislowMatrixRingHom_gardamUnit,
    ?_, ?_⟩
  · intro h
    rw [gardamUnit_def, ← murrayUnit_zero_zero, ← murrayUnitGen_one] at h
    have hinj := @murrayUnitGen_injective 2 _ ⟨⟨1, le_rfl⟩, 0, 0⟩ ⟨⟨2, by omega⟩, 1, -1⟩ h
    have hn : (1 : ℕ) = 2 := congrArg (fun p : {n : ℕ // 1 ≤ n} × ℤ × ℤ ↦ p.1.1) hinj
    omega
  · rw [promislowMatrixRingHom_murrayUnitGen, det_matUGen]
  · rw [promislowMatrixRingHom_murrayUnitGen, det_matUGen]

end NonVacuity

end Papers.arxiv_2108_06570
