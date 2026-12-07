module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Ekholm, Piotr Kucharski, Pietro
   Longhi, "Knot homologies and generalized quiver partition functions", arXiv:2108.12645 (v2),
   https://arxiv.org/abs/2108.12645. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.List.Intervals
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Papers.arxiv_2108_12645.Defs

import PaperLib.Algebra.Bialgebra.SkewPairing
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Torus Operators and Generalized Quantum $A$-Polynomials

Quantum torus representations on `MvPowerSeries (Fin m) K` and `AddMonoidAlgebra K (Fin m →₀ ℤ)`,
normal-ordered noncommutative quiver operators (`X_i`, `X'_i`), $\hat y$-disk conjugation operators
(`diskConjOp`, `diskConjInvOp`, `refinedPsiTermPow`), and quantum $A$-polynomial recursion
relations for refined and unrefined generalized quiver partition functions.

## Main declarations

- `xOp`, `yZPowOp`, `yOp`, `normalOrder`, `quantumTorusRep`: quantum torus actions and vacuum
  normal ordering on formal power series and Laurent polynomials.
- `XOp`, `XPrimeOp`, `commute_XPrimeOp`, `psiTermPow`, `normalOrder_psiTermPow_XOp`,
  `normalOrder_psiTermPow_XPrimeOp`, `unrefined_normalOrder_eq_partitionFunction`: noncommutative
  quiver node operators and normal-ordered unrefined partition functions under `IsQGeneric`.
- `diskConjFactor`, `diskConjInvFactor`, `diskConjOp`, `diskConjInvOp`, `diskConjEquiv`,
  `diskConjOp_refinedPartitionFunction`, `diskConjInvOp_partitionFunction`, `refinedPsiTermPow`,
  `normalOrder_refinedPsiTermPow_XOp`, `normalOrder_refinedPsiTermPow_XPrimeOp`,
  `refined_normalOrder_eq_refinedPartitionFunction`: $\hat y$-disk conjugation operators and
  conjugated normal-ordered refined partition functions under `IsQTGeneric`.
- `unrefinedCurveOp`, `denomClearOp`, `refinedAPolyOp`, `unrefinedCurveOp_apply_partitionFunction`,
  `denomClearOp_mul_conj_unrefinedCurveOp_eq_refinedAPolyOp`,
  `refinedAPolyOp_apply_refinedPartitionFunction`: unrefined quantum curve annihilation, operator
  conjugation derivation of polynomial quantum $A$-polynomials, and annihilation of
  `Q.refinedPartitionFunction q t`.
- `twiceAroundQuiver`, `twiceAroundSeries`, `twiceAroundQuiver_quantumAPoly`,
  `twiceAroundSeries_quantumAPoly`, `twiceAroundQuiver_swapped_diskConj_ne`,
  `twiceAroundQuiver_swapped_diskConj_ne_rat`: explicit twice-around basic disk series, recursion,
  and conjugation-order check.

## Source correspondence

Formalizes Sections 4.1 (`eq:PQ-operator-form`, `eq:q-dilog-Psi`, `eq:one-disk-operator`,
`eq:IP-operator-generalized`, `eq:generalized-X-variables`, `eq:single-disk-refined-generalized`,
`eq:single-disk-refined-generalized-unframed`, `eq:operator-CO`,
`eq:generalized-IP-operator-refined`), 4.2 (`eq:single-node-unrefined-quantum-curve`,
`eq:X-variables-symmetrized-generalized`, `eq:quantum A-polynomial`, `eq:unrefined-quantum-curve`),
and 4.2.1 (`eq:conjectured t-deformation`, `eq:quantum A-polynomial-twice-disk`) of
`arXiv:2108.12645v2`, under standard Lean axioms.

## Formalization Notes

- In `eq:X-variables-symmetrized-generalized`, the printed product
  $\hat y_i^{C_{ii}\mu_i^2} \prod_{j=i}^m \hat y_j^{\mu_i\mu_j C_{ij}}$ omits $j < i$ and
  double-counts $j = i$; `XPrimeOp` takes a single product over all $j$.
- In `eq:single-node-unrefined-quantum-curve`, `eq:quantum A-polynomial`, and
  `eq:unrefined-quantum-curve`, shifting $\Psi_{q^{\mu_i}}(X'_i)$ carries a factor
  $q^{\mu_i} X'_i$; `unrefinedCurveOp` and `refinedAPolyOp` include this $q^{\mu_i}$ prefactor.
- In `eq:single-disk-refined-generalized-unframed` (line 1433) and the display for
  $\Xi_{q^{\mu_i}}$ (line 1465), conjugation is printed as $\mathcal{O}_d \Psi \mathcal{O}_d^{-1}$,
  whereas the derivation on lines 1400 and 1423 and the conjugated annihilator on line 1499 use
  $\mathcal{O}_d^{-1} (\cdots) \mathcal{O}_d$; `refinedPsiTermPow` uses
  `diskConjInvOp * psiTermPow * diskConjOp`, and `twiceAroundQuiver_swapped_diskConj_ne_rat` shows
  that the swapped order does not reproduce `refinedCoeff`.
-/

public section

namespace Papers.arxiv_2108_12645

open QAnalogue
open MvPowerSeries (coeff monomial X_def X_pow_eq coeff_monomial coeff_monomial_mul
  coeff_monomial_same coeff_monomial_ne coeff_one coeff_smul monomial_mul_monomial)

variable {K : Type*} [Field K] {m : ℕ}

local notation "PS" => MvPowerSeries (Fin m) K
local notation "PSEnd" => Module.End K (MvPowerSeries (Fin m) K)
local notation "Laur" => AddMonoidAlgebra K (Fin m →₀ ℤ)
local notation "LaurEnd" => Module.End K (AddMonoidAlgebra K (Fin m →₀ ℤ))

section PowerSeriesOperators

/-- Left multiplication by `MvPowerSeries.X i` on `MvPowerSeries (Fin m) K`. -/
noncomputable def xOp (i : Fin m) : PSEnd := LinearMap.mulLeft K (MvPowerSeries.X i)
lemma xOp_def (i : Fin m) : (xOp i : PSEnd) = LinearMap.mulLeft K (MvPowerSeries.X i) := by rfl
@[simp] lemma xOp_apply (i : Fin m) (f : PS) : xOp i f = MvPowerSeries.X i * f := by rfl
lemma coeff_xOp (i : Fin m) (f : PS) (d : Fin m →₀ ℕ) :
    coeff d (xOp i f) =
      if Finsupp.single i 1 ≤ d then coeff (d - Finsupp.single i 1) f else 0 := by
  rw [xOp_apply, X_def, coeff_monomial_mul, one_mul]
lemma xOp_pow_apply (i : Fin m) (n : ℕ) (f : PS) : (xOp i ^ n) f = MvPowerSeries.X i ^ n * f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, xOp_apply, ih, pow_succ', mul_assoc]
/-- The multiplication operators `xOp i` and `xOp j` commute pairwise. -/
theorem commute_xOp (i j : Fin m) : Commute (xOp i : PSEnd) (xOp j) := by
  ext f d; simp only [mul_apply_eq_comp, xOp_apply, ← mul_assoc, mul_comm (MvPowerSeries.X i)]

/-- The `q`-dilation operator `ŷ_i^k` scaling the `d`-th coefficient by `q^(2 * k * d_i)`. -/
noncomputable def yZPowOp (q : Kˣ) (i : Fin m) (k : ℤ) : PSEnd where
  toFun f := fun d ↦ ((q ^ (2 * k * (d i : ℤ)) : Kˣ) : K) * coeff d f
  map_add' _ _ := by ext d; exact mul_add _ _ _
  map_smul' _ _ := by ext d; exact mul_left_comm _ _ _
lemma yZPowOp_def (q : Kˣ) (i : Fin m) (k : ℤ) (f : PS) :
    yZPowOp q i k f = fun d ↦ ((q ^ (2 * k * (d i : ℤ)) : Kˣ) : K) * coeff d f := by rfl
@[simp] lemma coeff_yZPowOp (q : Kˣ) (i : Fin m) (k : ℤ) (f : PS) (d : Fin m →₀ ℕ) :
    coeff d (yZPowOp q i k f) = ((q ^ (2 * k * (d i : ℤ)) : Kˣ) : K) * coeff d f := by rfl
@[simp] theorem yZPowOp_zero (q : Kˣ) (i : Fin m) : yZPowOp q i 0 = 1 := by ext f d; simp
@[simp] lemma yZPowOp_one (q : Kˣ) (i : Fin m) (k : ℤ) : yZPowOp q i k (1 : PS) = 1 := by
  classical ext d; simp only [coeff_yZPowOp, coeff_one]; split_ifs with h <;> simp [h]
/-- Exponent additivity `ŷ_i^(a + b) = ŷ_i^a * ŷ_i^b`. -/
theorem yZPowOp_add (q : Kˣ) (i : Fin m) (a b : ℤ) :
    yZPowOp q i (a + b) = yZPowOp q i a * yZPowOp q i b := by
  ext f d; simp only [mul_apply_eq_comp, coeff_yZPowOp, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  congr 3; ring
/-- All `q`-dilation operators `yZPowOp` commute pairwise. -/
theorem commute_yZPowOp (q : Kˣ) (i j : Fin m) (a b : ℤ) :
    Commute (yZPowOp q i a) (yZPowOp q j b) := by
  ext f d; simp only [mul_apply_eq_comp, coeff_yZPowOp]; ring

/-- The basic `q`-shift operator `ŷ_i = yZPowOp q i 1`. -/
noncomputable def yOp (q : Kˣ) (i : Fin m) : PSEnd := yZPowOp q i 1
lemma yOp_def (q : Kˣ) (i : Fin m) : yOp q i = yZPowOp q i 1 := by rfl
@[simp] lemma coeff_yOp (q : Kˣ) (i : Fin m) (f : PS) (d : Fin m →₀ ℕ) :
    coeff d (yOp q i f) = ((q ^ (2 * (d i : ℤ)) : Kˣ) : K) * coeff d f := by simp [yOp_def]
lemma yOp_pow (q : Kˣ) (i : Fin m) (n : ℕ) : yOp q i ^ n = yZPowOp q i (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, yOp_def, ← yZPowOp_add, Nat.cast_succ]

/-- The inverse `q`-shift operator `ŷ_i⁻¹ = yZPowOp q i (-1)`. -/
noncomputable def yInvOp (q : Kˣ) (i : Fin m) : PSEnd := yZPowOp q i (-1)
lemma yInvOp_def (q : Kˣ) (i : Fin m) : yInvOp q i = yZPowOp q i (-1) := by rfl

/-- `yOp q i` packaged as a unit of `Module.End K (MvPowerSeries (Fin m) K)`. -/
noncomputable def yUnitOp (q : Kˣ) (i : Fin m) : PSEndˣ where
  val := yOp q i
  inv := yInvOp q i
  val_inv := by rw [yOp_def, yInvOp_def, ← yZPowOp_add, add_neg_cancel, yZPowOp_zero]
  inv_val := by rw [yOp_def, yInvOp_def, ← yZPowOp_add, neg_add_cancel, yZPowOp_zero]
@[simp] lemma val_yUnitOp (q : Kˣ) (i : Fin m) : ((yUnitOp q i : PSEndˣ) : PSEnd) = yOp q i := by
  rfl
@[simp] lemma val_inv_yUnitOp (q : Kˣ) (i : Fin m) :
    (((yUnitOp q i)⁻¹ : PSEndˣ) : PSEnd) = yInvOp q i := by rfl

/-- Quantum torus `q`-commutation `ŷ_i^k x_i = q^(2k) x_i ŷ_i^k`. -/
theorem yZPowOp_mul_xOp_same (q : Kˣ) (i : Fin m) (k : ℤ) :
    yZPowOp q i k * xOp i = ((q ^ (2 * k) : Kˣ) : K) • (xOp i * yZPowOp q i k) := by
  ext f d
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, coeff_yZPowOp, coeff_smul, coeff_xOp]
  split_ifs with h
  · rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 3; push_cast [Nat.cast_sub (Finsupp.single_le_iff.mp h)]; ring
  · simp
/-- `yZPowOp q i k` commutes with `xOp j` for `i ≠ j`. -/
theorem yZPowOp_mul_xOp_ne (q : Kˣ) {i j : Fin m} (h : i ≠ j) (k : ℤ) :
    yZPowOp q i k * xOp j = xOp j * yZPowOp q i k := by
  ext f d; simp only [mul_apply_eq_comp, coeff_yZPowOp, coeff_xOp]
  split_ifs <;> simp [Finsupp.single_eq_of_ne h]
/-- `yOp q i` and `xOp i` satisfy `ŷ_i x_i = q^2 x_i ŷ_i`. -/
theorem yOp_mul_xOp_same (q : Kˣ) (i : Fin m) :
    yOp q i * xOp i = (q : K) ^ 2 • (xOp i * yOp q i) := by
  simpa [yOp_def, Units.val_pow_eq_pow_val] using yZPowOp_mul_xOp_same q i 1
/-- `yOp q i` commutes with `xOp j` for `i ≠ j`. -/
theorem yOp_mul_xOp_ne (q : Kˣ) {i j : Fin m} (h : i ≠ j) :
    yOp q i * xOp j = xOp j * yOp q i := yZPowOp_mul_xOp_ne q h 1
/-- Commuting `yZPowOp q i k` past `xOp i ^ d` via `y_mul_pow_of_qCommute`. -/
theorem yZPowOp_mul_xOp_pow_same (q : Kˣ) (i : Fin m) (k : ℤ) (d : ℕ) :
    yZPowOp q i k * xOp i ^ d =
      ((q ^ (2 * k * (d : ℤ)) : Kˣ) : K) • (xOp i ^ d * yZPowOp q i k) := by
  simpa [Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul] using
    _root_.y_mul_pow_of_qCommute (yZPowOp_mul_xOp_same q i k) d

/-- Normal-ordering identity `(x_i ŷ_i^k)^d = q^(k * d * (d - 1)) • (x_i^d ŷ_i^(k * d))`. -/
theorem xOp_mul_yZPowOp_pow (q : Kˣ) (i : Fin m) (k : ℤ) (d : ℕ) :
    (xOp i * yZPowOp q i k) ^ d =
      ((q ^ (k * ((d : ℤ) * (d - 1))) : Kˣ) : K) • (xOp i ^ d * yZPowOp q i (k * d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ih, smul_mul_assoc, mul_assoc (xOp i ^ d), ← mul_assoc (yZPowOp q i (k * d)),
      yZPowOp_mul_xOp_same, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc (xOp i),
      ← mul_assoc (xOp i ^ d) (xOp i), ← pow_succ, ← yZPowOp_add, ← Units.val_mul, ← zpow_add]
    congr 2 <;> (congr 2; push_cast; ring)

/-- Vacuum normal ordering `:P: = P 1` on endomorphisms of `MvPowerSeries (Fin m) K`. -/
noncomputable def normalOrder (P : PSEnd) : PS := P 1
lemma normalOrder_def : (normalOrder : PSEnd → PS) = fun P ↦ P 1 := by rfl
lemma normalOrder_apply (P : PSEnd) : normalOrder P = P 1 := by rfl
@[simp] lemma normalOrder_smul (c : K) (P : PSEnd) : normalOrder (c • P) = c • normalOrder P := by
  rfl
@[simp] theorem normalOrder_mul_yZPowOp (P : PSEnd) (q : Kˣ) (i : Fin m) (k : ℤ) :
    normalOrder (P * yZPowOp q i k) = normalOrder P := by
  rw [normalOrder_apply, mul_apply_eq_comp, yZPowOp_one, normalOrder_apply]
@[simp] theorem normalOrder_xOp_pow (i : Fin m) (d : ℕ) :
    normalOrder (xOp i ^ d : PSEnd) = MvPowerSeries.X i ^ d := by
  rw [normalOrder_apply, xOp_pow_apply, mul_one]
theorem normalOrder_xOp_pow_mul_yZPowOp (q : Kˣ) (i : Fin m) (d : ℕ) (k : ℤ) :
    normalOrder (xOp i ^ d * yZPowOp q i k) = MvPowerSeries.X i ^ d := by simp

end PowerSeriesOperators

section QuantumTorusRepresentation

/-- Lattice translation `x_i` on `AddMonoidAlgebra K (Fin m →₀ ℤ)`. -/
noncomputable def laurentXOp (i : Fin m) : LaurEnd :=
  LinearMap.mulLeft K (AddMonoidAlgebra.single (Finsupp.single i 1) (1 : K))
lemma laurentXOp_def (i : Fin m) :
    (laurentXOp i : LaurEnd) =
      LinearMap.mulLeft K (AddMonoidAlgebra.single (Finsupp.single i 1) (1 : K)) := by rfl
@[simp] lemma laurentXOp_single (i : Fin m) (d : Fin m →₀ ℤ) (c : K) :
    laurentXOp i (AddMonoidAlgebra.single d c) =
      AddMonoidAlgebra.single (Finsupp.single i 1 + d) c := by
  rw [laurentXOp_def, LinearMap.mulLeft_apply, AddMonoidAlgebra.single_mul_single, one_mul]

/-- Invertible lattice translation `x_i` as a unit on Laurent polynomials. -/
noncomputable def laurentXUnitOp (i : Fin m) : LaurEndˣ where
  val := laurentXOp i
  inv := LinearMap.mulLeft K (AddMonoidAlgebra.single (Finsupp.single i (-1)) (1 : K))
  val_inv := AddMonoidAlgebra.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [laurentXOp_def, AddMonoidAlgebra.single_mul_single, ← add_assoc]
  inv_val := AddMonoidAlgebra.lhom_ext' fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [laurentXOp_def, AddMonoidAlgebra.single_mul_single, ← add_assoc]
@[simp] lemma val_laurentXUnitOp (i : Fin m) :
    ((laurentXUnitOp i : LaurEndˣ) : LaurEnd) = laurentXOp i := by rfl

/-- The `q`-dilation operator `ŷ_i^k` on `AddMonoidAlgebra K (Fin m →₀ ℤ)`. -/
noncomputable def laurentYZPowOp (q : Kˣ) (i : Fin m) (k : ℤ) : LaurEnd :=
  (Finsupp.lsum K fun d : Fin m →₀ ℤ ↦ (AddMonoidAlgebra.lsingle (R := K) d).comp
    (LinearMap.lsmul K K ((q ^ (2 * k * d i) : Kˣ) : K))).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
lemma laurentYZPowOp_def (q : Kˣ) (i : Fin m) (k : ℤ) :
    laurentYZPowOp q i k = (Finsupp.lsum K fun d : Fin m →₀ ℤ ↦
      (AddMonoidAlgebra.lsingle (R := K) d).comp
        (LinearMap.lsmul K K ((q ^ (2 * k * d i) : Kˣ) : K))).comp
      (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap := by rfl
@[simp] lemma laurentYZPowOp_single (q : Kˣ) (i : Fin m) (k : ℤ) (d : Fin m →₀ ℤ) (c : K) :
    laurentYZPowOp q i k (AddMonoidAlgebra.single d c) =
      AddMonoidAlgebra.single d (((q ^ (2 * k * d i) : Kˣ) : K) * c) := by
  simp [laurentYZPowOp_def]

/-- The basic `q`-shift operator `ŷ_i` on `AddMonoidAlgebra K (Fin m →₀ ℤ)`. -/
noncomputable def laurentYOp (q : Kˣ) (i : Fin m) : LaurEnd := laurentYZPowOp q i 1
lemma laurentYOp_def (q : Kˣ) (i : Fin m) : laurentYOp q i = laurentYZPowOp q i 1 := by rfl

private lemma laurentYZPowOp_mul_eq_one (q : Kˣ) (i : Fin m) {a b : ℤ} (h : a + b = 0) :
    laurentYZPowOp q i a * laurentYZPowOp q i b = 1 :=
  AddMonoidAlgebra.lhom_ext' fun d ↦ LinearMap.ext fun c ↦ by
    simp only [LinearMap.comp_apply, AddMonoidAlgebra.lsingle_apply, mul_apply_eq_comp,
      one_apply_eq_self, laurentYZPowOp_single, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    rw [show 2 * a * d i + 2 * b * d i = 2 * (a + b) * d i by ring, h]; simp

/-- Invertible `q`-shift operator `ŷ_i` on `AddMonoidAlgebra K (Fin m →₀ ℤ)`. -/
noncomputable def laurentYUnitOp (q : Kˣ) (i : Fin m) : LaurEndˣ where
  val := laurentYOp q i
  inv := laurentYZPowOp q i (-1)
  val_inv := laurentYZPowOp_mul_eq_one q i (add_neg_cancel 1)
  inv_val := laurentYZPowOp_mul_eq_one q i (neg_add_cancel 1)
@[simp] lemma val_laurentYUnitOp (q : Kˣ) (i : Fin m) :
    ((laurentYUnitOp q i : LaurEndˣ) : LaurEnd) = laurentYOp q i := by rfl

/-- Quantum torus `q^2`-commutation relation on `AddMonoidAlgebra K (Fin m →₀ ℤ)`. -/
theorem laurentYOp_mul_laurentXOp_same (q : Kˣ) (i : Fin m) :
    laurentYOp q i * laurentXOp i = ((q ^ 2 : Kˣ) : K) • (laurentXOp i * laurentYOp q i) := by
  refine AddMonoidAlgebra.lhom_ext' fun d ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, AddMonoidAlgebra.lsingle_apply, mul_apply_eq_comp,
    LinearMap.smul_apply, laurentXOp_single, laurentYOp_def, laurentYZPowOp_single,
    AddMonoidAlgebra.smul_single, smul_eq_mul, ← mul_assoc, ← Units.val_mul, ← zpow_natCast,
    ← zpow_add]
  congr 2; rw [show (Finsupp.single i (1 : ℤ) + d) i = 1 + d i by simp]; congr 2; ring

/-- Canonical `QuantumTorus (q ^ 2)` representation on `AddMonoidAlgebra K (Fin m →₀ ℤ)`. -/
noncomputable def quantumTorusRep (q : Kˣ) (i : Fin m) :
    QuantumTorus (q ^ 2 : Kˣ) →ₐ[K] LaurEnd :=
  QuantumTorus.lift (laurentXUnitOp i) (laurentYUnitOp q i)
    (by simpa [val_laurentXUnitOp, val_laurentYUnitOp] using laurentYOp_mul_laurentXOp_same q i)
lemma quantumTorusRep_def (q : Kˣ) (i : Fin m) :
    quantumTorusRep q i = QuantumTorus.lift (laurentXUnitOp i) (laurentYUnitOp q i)
      (by simpa [val_laurentXUnitOp, val_laurentYUnitOp] using
        laurentYOp_mul_laurentXOp_same q i) := by rfl
@[simp] theorem quantumTorusRep_x (q : Kˣ) (i : Fin m) :
    quantumTorusRep q i (QuantumTorus.x (q ^ 2)) = laurentXOp i := by
  rw [quantumTorusRep_def, QuantumTorus.lift_x, val_laurentXUnitOp]
@[simp] theorem quantumTorusRep_y (q : Kˣ) (i : Fin m) :
    quantumTorusRep q i (QuantumTorus.y (q ^ 2)) = laurentYOp q i := by
  rw [quantumTorusRep_def, QuantumTorus.lift_y, val_laurentYUnitOp]

end QuantumTorusRepresentation

section QuiverOperators

private lemma coeff_listProd_diag {α : Type*} (l : List α) (g : α → PSEnd)
    (lam : α → (Fin m →₀ ℕ) → K) (hg : ∀ a f d, coeff d (g a f) = lam a d * coeff d f)
    (f : PS) (d : Fin m →₀ ℕ) :
    coeff d ((l.map g).prod f) = (l.map fun a ↦ lam a d).prod * coeff d f := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, hg, ih, mul_assoc]

private lemma coeff_listProd_yZPowOp (q : Kˣ) (l : List (Fin m)) (w : Fin m → ℤ)
    (f : PS) (d : Fin m →₀ ℕ) :
    coeff d ((l.map fun j ↦ yZPowOp q j (w j)).prod f) =
      ((q ^ (2 * (l.map fun j ↦ w j * (d j : ℤ)).sum) : Kˣ) : K) * coeff d f := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, coeff_yZPowOp, ih, ← mul_assoc,
      ← Units.val_mul, ← zpow_add, List.map_cons, List.sum_cons]; congr 3; ring

private lemma listProd_yZPowOp_mul (q : Kˣ) (l : List (Fin m)) (w₁ w₂ : Fin m → ℤ) :
    (l.map fun j ↦ yZPowOp q j (w₁ j)).prod * (l.map fun j ↦ yZPowOp q j (w₂ j)).prod =
      (l.map fun j ↦ yZPowOp q j (w₁ j + w₂ j)).prod := by
  ext f d; simp only [mul_apply_eq_comp, coeff_listProd_yZPowOp, ← mul_assoc, ← Units.val_mul,
    ← zpow_add]; congr 3; rw [← mul_add]; congr 1
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ← ih]; ring

private lemma listProd_yZPowOp_mul_xOp_ite (q : Kˣ) (l : List (Fin m)) (hl : l.Nodup)
    (w : Fin m → ℤ) (j : Fin m) :
    (l.map fun k ↦ yZPowOp q k (w k)).prod * xOp j =
      ((q ^ (2 * if j ∈ l then w j else 0) : Kˣ) : K) •
        (xOp j * (l.map fun k ↦ yZPowOp q k (w k)).prod) := by
  classical induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, mul_assoc, ih hl.2, mul_smul_comm, ← mul_assoc]
    by_cases haj : a = j
    · subst haj; rw [yZPowOp_mul_xOp_same, smul_mul_assoc, smul_smul, mul_assoc]; simp [hl.1]
    · rw [yZPowOp_mul_xOp_ne q haj, mul_assoc]; simp [Ne.symm haj]

private lemma xOp_mul_listProd_yZPowOp_pow (q : Kˣ) (i : Fin m) (l : List (Fin m))
    (hl : l.Nodup) (hi : i ∈ l) (w : Fin m → ℤ) (n : ℕ) :
    (xOp i * (l.map fun j ↦ yZPowOp q j (w j)).prod) ^ n =
      ((q ^ (w i * ((n : ℤ) * (n - 1))) : Kˣ) : K) •
        (xOp i ^ n * (l.map fun j ↦ yZPowOp q j (w j * n)).prod) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm := listProd_yZPowOp_mul_xOp_ite q l hl (fun j ↦ w j * n) i
    simp only [hi, ↓reduceIte] at hcomm
    rw [pow_succ, ih, smul_mul_assoc, mul_assoc (xOp i ^ n), ← mul_assoc (List.prod _), hcomm,
      smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc (xOp i),
      ← mul_assoc (xOp i ^ n) (xOp i), ← pow_succ, listProd_yZPowOp_mul, ← Units.val_mul,
      ← zpow_add]
    refine congrArg₂ (· • ·) (by congr 2; push_cast; ring) (congrArg (xOp i ^ _ * List.prod ·)
      (List.map_congr_left fun _ _ ↦ by congr 1; push_cast; ring))

/-- Noncommutative quiver operator `X_i` associated to node `i` of a generalized quiver. -/
noncomputable def XOp (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) : PSEnd :=
  ((-1 : K) ^ Q.diagWeight i * ((q ^ (Q.quadWeight i i - (Q.mult i : ℤ)) : Kˣ) : K)) •
    (xOp i * yZPowOp q i (Q.quadWeight i i) *
      (((List.finRange m).filter (· < i)).map fun j ↦ yZPowOp q j (Q.quadWeight i j)).prod)
lemma XOp_def (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) :
    XOp Q q i = ((-1 : K) ^ Q.diagWeight i *
      ((q ^ (Q.quadWeight i i - (Q.mult i : ℤ)) : Kˣ) : K)) • (xOp i *
        yZPowOp q i (Q.quadWeight i i) *
        (((List.finRange m).filter (· < i)).map fun j ↦ yZPowOp q j (Q.quadWeight i j)).prod) :=
  by rfl

/-- Symmetrized quiver operator `X'_i` containing all `ŷ_j^(C_{ij} μ_i μ_j)` factors. -/
noncomputable def XPrimeOp (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) : PSEnd :=
  ((-1 : K) ^ Q.diagWeight i * ((q ^ (Q.quadWeight i i - (Q.mult i : ℤ)) : Kˣ) : K)) •
    (xOp i * ((List.finRange m).map fun j ↦ yZPowOp q j (Q.quadWeight i j)).prod)
lemma XPrimeOp_def (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) :
    XPrimeOp Q q i = ((-1 : K) ^ Q.diagWeight i *
      ((q ^ (Q.quadWeight i i - (Q.mult i : ℤ)) : Kˣ) : K)) •
      (xOp i * ((List.finRange m).map fun j ↦ yZPowOp q j (Q.quadWeight i j)).prod) := by rfl

/-- For a symmetric generalized quiver, the symmetrized operators `X'_i` commute pairwise. -/
theorem commute_XPrimeOp {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric) (q : Kˣ)
    (i j : Fin m) : Commute (XPrimeOp Q q i) (XPrimeOp Q q j) := by
  have hL : ∀ a b : Fin m,
      (xOp a * ((List.finRange m).map fun k ↦ yZPowOp q k (Q.quadWeight a k)).prod) *
        (xOp b * ((List.finRange m).map fun k ↦ yZPowOp q k (Q.quadWeight b k)).prod) =
        ((q ^ (2 * Q.quadWeight a b) : Kˣ) : K) • ((xOp a * xOp b) * ((List.finRange m).map
          fun k ↦ yZPowOp q k (Q.quadWeight a k + Q.quadWeight b k)).prod) := fun a b ↦ by
    have hcomm := listProd_yZPowOp_mul_xOp_ite q (List.finRange m) (List.nodup_finRange m)
      (fun k ↦ Q.quadWeight a k) b
    simp only [List.mem_finRange, ↓reduceIte] at hcomm
    rw [mul_assoc (xOp a), ← mul_assoc ((List.finRange m).map _).prod, hcomm, smul_mul_assoc,
      mul_smul_comm, mul_assoc (xOp b), ← mul_assoc (xOp a) (xOp b), listProd_yZPowOp_mul]
  rw [Commute, SemiconjBy, XPrimeOp_def, XPrimeOp_def, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, hL i j, hL j i, smul_smul, smul_smul]
  refine congrArg₂ (· • ·) (by rw [Q.quadWeight_symm hSym i j]; ring)
    (congrArg₂ (· * List.prod ·) (commute_xOp i j).eq
      (List.map_congr_left fun _ _ ↦ by rw [add_comm]))

/-- Degree-`d` operator summand in the descending ordered product of quantum dilogarithms. -/
noncomputable def psiTermPow (Q : GeneralizedQuiver m) (q : Kˣ) (opFam : Fin m → PSEnd)
    (d : Fin m →₀ ℕ) : PSEnd :=
  ((Finset.univ.sort (· ≥ ·)).map fun i ↦ (((q ^ ((Q.mult i : ℕ) * d i) : Kˣ) : K) /
    qPochhammer ((q : K) ^ (2 * (Q.mult i : ℕ))) ((q : K) ^ (2 * (Q.mult i : ℕ))) (d i)) •
    (opFam i ^ d i)).prod
lemma psiTermPow_def (Q : GeneralizedQuiver m) (q : Kˣ) (opFam : Fin m → PSEnd) (d : Fin m →₀ ℕ) :
    psiTermPow Q q opFam d = ((Finset.univ.sort (· ≥ ·)).map fun i ↦
      (((q ^ ((Q.mult i : ℕ) * d i) : Kˣ) : K) / qPochhammer ((q : K) ^ (2 * (Q.mult i : ℕ)))
        ((q : K) ^ (2 * (Q.mult i : ℕ))) (d i)) • (opFam i ^ d i)).prod := by rfl

private lemma normalOrder_psiTermPow_of_listFam {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric)
    {q : Kˣ} (hq : IsQGeneric q) (L : Fin m → List (Fin m)) (hNodup : ∀ i, (L i).Nodup)
    (hMem : ∀ i j, j ≤ i → j ∈ L i) (opFam : Fin m → PSEnd)
    (hop : ∀ i, opFam i = ((-1 : K) ^ Q.diagWeight i *
      ((q ^ (Q.quadWeight i i - (Q.mult i : ℤ)) : Kˣ) : K)) •
      (xOp i * ((L i).map fun j ↦ yZPowOp q j (Q.quadWeight i j)).prod)) (d : Fin m →₀ ℕ) :
    normalOrder (psiTermPow Q q opFam d) = monomial d (Q.unrefinedCoeff q d) := by
  classical
  let P : Fin m → K := fun i ↦
    qPochhammer ((q : K) ^ (2 * (Q.mult i : ℕ))) ((q : K) ^ (2 * (Q.mult i : ℕ))) (d i)
  have hP_ne : ∀ i : Fin m, P i ≠ 0 := fun i ↦
    qPochhammer_self_ne_zero_of_isQGeneric hq (Q.mult i) (d i)
  let W : Fin m → Fin m → ℤ := fun i j ↦ Q.quadWeight i j * (d i : ℤ) * (d j : ℤ)
  have hfs : ∀ (s : Finset (Fin m)) (j : Fin m),
      (∑ i ∈ s, Finsupp.single i (d i)) j = if j ∈ s then d j else 0 := fun s j ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
                          split_ifs <;> simp_all
  have hstep : ∀ (l : List (Fin m)), l.Pairwise (· > ·) →
      (∏ i ∈ l.toFinset, P i) •
        ((l.map fun i ↦ (((q ^ ((Q.mult i : ℕ) * d i) : Kˣ) : K) / P i) •
          (opFam i ^ d i)).prod 1) =
        monomial (∑ i ∈ l.toFinset, Finsupp.single i (d i))
          ((-1 : K) ^ (∑ i ∈ l.toFinset, Q.diagWeight i * (d i : ℤ)) *
            (q : K) ^ (∑ i ∈ l.toFinset, ∑ j ∈ l.toFinset, W i j)) := by
    intro l hl; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hl
      have hat : a ∉ t.toFinset := fun h ↦ lt_irrefl a (hl.1 a (List.mem_toFinset.mp h))
      have hmon : ∀ e r, ((L a).map fun j ↦ yZPowOp q j (Q.quadWeight a j * d a)).prod
          (monomial e r) = monomial e (((q ^ (2 * ((L a).map fun j ↦
            Q.quadWeight a j * (d a : ℤ) * (e j : ℤ)).sum) : Kˣ) : K) * r) := fun e r ↦ by
        ext u; rw [coeff_listProd_yZPowOp, coeff_monomial, coeff_monomial]
        split_ifs with h <;> [exact h ▸ rfl; simp]
      rw [List.toFinset_cons, Finset.prod_insert hat, mul_smul, List.map_cons, List.prod_cons,
        mul_apply_eq_comp, ← map_smul, ih hl.2, LinearMap.smul_apply, smul_smul,
        mul_div_cancel₀ _ (hP_ne a), hop a, smul_pow,
        xOp_mul_listProd_yZPowOp_pow q a (L a) (hNodup a) (hMem a a le_rfl), smul_smul,
        LinearMap.smul_apply, smul_smul, mul_apply_eq_comp, hmon, xOp_pow_apply, X_pow_eq,
        monomial_mul_monomial, one_mul, ← map_smul, smul_eq_mul]
      have hsum_La : ((L a).map fun j ↦ Q.quadWeight a j * (d a : ℤ) *
          (((∑ i ∈ t.toFinset, Finsupp.single i (d i)) j : ℕ) : ℤ)).sum =
            ∑ j ∈ t.toFinset, W a j := by
        rw [← List.sum_toFinset _ (hNodup a), ← Finset.sum_subset (fun j hj ↦
          List.mem_toFinset.mpr (hMem a j (le_of_lt (hl.1 j (List.mem_toFinset.mp hj)))))
          (fun j _ hj ↦ by simp [hfs, hj])]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [W, hfs, hj]
      have hQins : ∑ i ∈ insert a t.toFinset, ∑ j ∈ insert a t.toFinset, W i j =
          W a a + 2 * (∑ j ∈ t.toFinset, W a j) + ∑ i ∈ t.toFinset, ∑ j ∈ t.toFinset, W i j := by
        simp_rw [Finset.sum_insert hat, Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl fun j _ ↦ show W j a = W a j by
          simp only [W, Q.quadWeight_symm hSym j a]; ring]; ring
      congr 1
      · rw [Finset.sum_insert hat]
      · rw [Finset.sum_insert hat, hsum_La, hQins, zpow_add₀ (by norm_num : (-1 : K) ≠ 0),
          zpow_add₀ q.ne_zero, zpow_add₀ q.ne_zero, mul_pow]
        simp only [Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul]
        have hq3 : (q : K) ^ (((Q.mult a : ℕ) * d a : ℕ) : ℤ) *
            (q : K) ^ ((Q.quadWeight a a - (Q.mult a : ℤ)) * (d a : ℤ)) *
            (q : K) ^ (Q.quadWeight a a * ((d a : ℤ) * ((d a : ℤ) - 1))) = (q : K) ^ W a a := by
          rw [← zpow_add₀ q.ne_zero, ← zpow_add₀ q.ne_zero]
          congr 1; simp only [W]; push_cast; ring
        rw [← hq3]; ring
  have hmain := hstep (Finset.univ.sort (· ≥ ·))
    (((Finset.pairwise_sort Finset.univ (· ≥ ·)).and (Finset.sort_nodup _ _)).imp
      fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2))
  rw [show (Finset.univ.sort (· ≥ ·) : List (Fin m)).toFinset = Finset.univ by ext i; simp,
    show ∑ i : Fin m, Finsupp.single i (d i) = d by ext j; simp,
    ← GeneralizedQuiver.diagExp_def, ← GeneralizedQuiver.quadExp_def] at hmain
  have hinv : (∏ i : Fin m, (P i)⁻¹) * (∏ i : Fin m, P i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (hP_ne i)
  have hmul := congrArg ((∏ i : Fin m, (P i)⁻¹) • ·) hmain
  rw [smul_smul, hinv, one_smul, ← map_smul, smul_eq_mul, mul_comm] at hmul
  rw [normalOrder_apply, psiTermPow_def]
  simpa [P, GeneralizedQuiver.unrefinedCoeff_def] using hmul

/-- Normal ordering of `psiTermPow` with `XOp` equals the `d`-th monomial of `P_Q(x; q)`. -/
theorem normalOrder_psiTermPow_XOp {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric)
    {q : Kˣ} (hq : IsQGeneric q) (d : Fin m →₀ ℕ) :
    normalOrder (psiTermPow Q q (XOp Q q) d) = monomial d (Q.unrefinedCoeff q d) :=
  normalOrder_psiTermPow_of_listFam hSym hq (fun i ↦ i :: (List.finRange m).filter (· < i))
    (fun i ↦ List.nodup_cons.mpr ⟨by simp, (List.nodup_finRange m).filter _⟩)
    (fun i j hj ↦ (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ List.mem_cons_self) fun h ↦
      List.mem_cons_of_mem _ (by simp [h]))
    (XOp Q q) (fun i ↦ by rw [XOp_def, List.map_cons, List.prod_cons, mul_assoc]) d

/-- Normal ordering of `psiTermPow` with `XPrimeOp` equals the `d`-th monomial of `P_Q(x; q)`. -/
theorem normalOrder_psiTermPow_XPrimeOp {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric)
    {q : Kˣ} (hq : IsQGeneric q) (d : Fin m →₀ ℕ) :
    normalOrder (psiTermPow Q q (XPrimeOp Q q) d) = monomial d (Q.unrefinedCoeff q d) :=
  normalOrder_psiTermPow_of_listFam hSym hq (fun _ ↦ List.finRange m)
    (fun _ ↦ List.nodup_finRange m) (fun _ j _ ↦ List.mem_finRange j) (XPrimeOp Q q)
    (fun _ ↦ rfl) d

/-- Both `XOp` and `XPrimeOp` reproduce `Q.unrefinedCoeff q d` at degree `d` and vanish at
every degree `e ≠ d` under normal ordering. -/
theorem unrefined_normalOrder_eq_partitionFunction {Q : GeneralizedQuiver m}
    (hSym : Q.IsSymmetric) {q : Kˣ} (hq : IsQGeneric q) (d : Fin m →₀ ℕ) :
    (coeff d (normalOrder (psiTermPow Q q (XOp Q q) d)) = Q.unrefinedCoeff q d ∧
      ∀ e ≠ d, coeff e (normalOrder (psiTermPow Q q (XOp Q q) d)) = 0) ∧
    (coeff d (normalOrder (psiTermPow Q q (XPrimeOp Q q) d)) = Q.unrefinedCoeff q d ∧
      ∀ e ≠ d, coeff e (normalOrder (psiTermPow Q q (XPrimeOp Q q) d)) = 0) := by
  rw [normalOrder_psiTermPow_XOp hSym hq d, normalOrder_psiTermPow_XPrimeOp hSym hq d]
  exact ⟨⟨coeff_monomial_same d _, fun _ h ↦ coeff_monomial_ne h _⟩,
    ⟨coeff_monomial_same d _, fun _ h ↦ coeff_monomial_ne h _⟩⟩

private lemma qPochhammer_even_step_ne_zero {q : Kˣ} (hq : IsQGeneric q) (μ : ℕ+) {r : ℕ}
    (hr : 1 ≤ r) (n : ℕ) :
    qPochhammer ((q : K) ^ (2 * r)) ((q : K) ^ (2 * (μ : ℕ))) n ≠ 0 := by
  rw [qPochhammer_def]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  rw [sub_ne_zero, ← pow_mul, ← pow_add,
    show 2 * r + 2 * (μ : ℕ) * j = 2 * (r + (μ : ℕ) * j) by ring]
  exact (hq.pow_two_mul_ne_one (by omega)).symm

private lemma qPochhammer_refined_step_ne_zero {q t : Kˣ} (hqt : IsQTGeneric q t) (μ : ℕ+)
    (σ : ℤˣ) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    qPochhammer (-((t : K) ^ (σ : ℤ)) * (q : K) ^ (2 * r)) ((q : K) ^ (2 * (μ : ℕ))) n ≠ 0 := by
  rw [qPochhammer_def]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  rw [sub_ne_zero]
  have hne := ((isQTGeneric_iff q t).mp hqt).2 (r + (μ : ℕ) * j) σ (by omega)
  have hexp : -((t : K) ^ (σ : ℤ)) * (q : K) ^ (2 * r) * ((q : K) ^ (2 * (μ : ℕ))) ^ j =
      -((q : K) ^ (2 * (r + (μ : ℕ) * j))) * (t : K) ^ (σ : ℤ) := by
    rw [← pow_mul, show 2 * (r + (μ : ℕ) * j) = 2 * r + 2 * (μ : ℕ) * j by ring, pow_add]; ring
  rw [hexp]; exact hne.symm

/-- Normalized degree-`n` eigenvalue `∏_{1 ≤ r < μ} (q^(2r); q^(2μ))_n / (-t^σ q^(2r); q^(2μ))_n`
of the single-node `ŷ`-disk conjugation operator `O_μ(q, t^σ, ŷ^μ) / O_μ(q, t^σ, 1)`. -/
noncomputable def diskConjFactor (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) (n : ℕ) : K :=
  ∏ r ∈ Finset.Ico 1 (μ : ℕ),
    qPochhammer ((q : K) ^ (2 * r)) ((q : K) ^ (2 * (μ : ℕ))) n /
      qPochhammer (-((t : K) ^ (σ : ℤ)) * (q : K) ^ (2 * r)) ((q : K) ^ (2 * (μ : ℕ))) n
lemma diskConjFactor_def (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) (n : ℕ) :
    diskConjFactor μ σ q t n = ∏ r ∈ Finset.Ico 1 (μ : ℕ),
      qPochhammer ((q : K) ^ (2 * r)) ((q : K) ^ (2 * (μ : ℕ))) n /
        qPochhammer (-((t : K) ^ (σ : ℤ)) * (q : K) ^ (2 * r))
          ((q : K) ^ (2 * (μ : ℕ))) n := by rfl
@[simp] lemma diskConjFactor_zero (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) :
    diskConjFactor μ σ q t 0 = 1 := by simp [diskConjFactor_def]

/-- Inverse degree-`n` eigenvalue `∏_{1 ≤ r < μ} (-t^σ q^(2r); q^(2μ))_n / (q^(2r); q^(2μ))_n`
of the single-node `ŷ`-disk conjugation operator. -/
noncomputable def diskConjInvFactor (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) (n : ℕ) : K :=
  ∏ r ∈ Finset.Ico 1 (μ : ℕ),
    qPochhammer (-((t : K) ^ (σ : ℤ)) * (q : K) ^ (2 * r)) ((q : K) ^ (2 * (μ : ℕ))) n /
      qPochhammer ((q : K) ^ (2 * r)) ((q : K) ^ (2 * (μ : ℕ))) n
lemma diskConjInvFactor_def (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) (n : ℕ) :
    diskConjInvFactor μ σ q t n = ∏ r ∈ Finset.Ico 1 (μ : ℕ),
      qPochhammer (-((t : K) ^ (σ : ℤ)) * (q : K) ^ (2 * r)) ((q : K) ^ (2 * (μ : ℕ))) n /
        qPochhammer ((q : K) ^ (2 * r)) ((q : K) ^ (2 * (μ : ℕ))) n := by rfl
@[simp] lemma diskConjInvFactor_zero (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) :
    diskConjInvFactor μ σ q t 0 = 1 := by simp [diskConjInvFactor_def]

/-- Under `IsQTGeneric q t`, `diskConjFactor` and `diskConjInvFactor` are multiplicative
inverses at every degree `n`. -/
theorem diskConjFactor_mul_diskConjInvFactor (μ : ℕ+) (σ : ℤˣ) {q t : Kˣ}
    (hqt : IsQTGeneric q t) (n : ℕ) :
    diskConjFactor μ σ q t n * diskConjInvFactor μ σ q t n = 1 := by
  rw [diskConjFactor_def, diskConjInvFactor_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun r hr ↦ ?_
  rw [Finset.mem_Ico] at hr
  have hq0 := qPochhammer_even_step_ne_zero hqt.isQGeneric μ hr.1 n
  have ht0 := qPochhammer_refined_step_ne_zero hqt μ σ hr.1 n
  rw [div_mul_div_comm, mul_comm (qPochhammer ((q : K) ^ (2 * r)) _ _),
    div_self (mul_ne_zero ht0 hq0)]

private lemma diskConjFactor_neg_one (μ : ℕ+) (σ : ℤˣ) {q : Kˣ} (hq : IsQGeneric q) (n : ℕ) :
    diskConjFactor μ σ q (-1) n = 1 := by
  have hσ : ((-1 : Kˣ) : K) ^ (σ : ℤ) = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rw [diskConjFactor_def]
  refine Finset.prod_eq_one fun r hr ↦ ?_
  rw [Finset.mem_Ico] at hr; rw [hσ, neg_neg, one_mul]
  exact div_self (qPochhammer_even_step_ne_zero hq μ hr.1 n)

private lemma diskConjInvFactor_neg_one (μ : ℕ+) (σ : ℤˣ) {q : Kˣ} (hq : IsQGeneric q) (n : ℕ) :
    diskConjInvFactor μ σ q (-1) n = 1 := by
  have hσ : ((-1 : Kˣ) : K) ^ (σ : ℤ) = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rw [diskConjInvFactor_def]
  refine Finset.prod_eq_one fun r hr ↦ ?_
  rw [Finset.mem_Ico] at hr; rw [hσ, neg_neg, one_mul]
  exact div_self (qPochhammer_even_step_ne_zero hq μ hr.1 n)

/-- Diagonal `ŷ`-disk conjugation operator scaling the `d`-th coefficient by
`∏_i diskConjFactor μ_i σ_i q t d_i`. -/
noncomputable def diskConjOp (Q : GeneralizedQuiver m) (q t : Kˣ) : PSEnd where
  toFun f := fun d ↦ (∏ i : Fin m, diskConjFactor (Q.mult i) (Q.signs i) q t (d i)) * coeff d f
  map_add' _ _ := by ext d; exact mul_add _ _ _
  map_smul' _ _ := by ext d; exact mul_left_comm _ _ _
lemma diskConjOp_def (Q : GeneralizedQuiver m) (q t : Kˣ) (f : PS) :
    diskConjOp Q q t f =
      fun d ↦ (∏ i : Fin m, diskConjFactor (Q.mult i) (Q.signs i) q t (d i)) * coeff d f := by rfl
@[simp] lemma coeff_diskConjOp (Q : GeneralizedQuiver m) (q t : Kˣ) (f : PS) (d : Fin m →₀ ℕ) :
    coeff d (diskConjOp Q q t f) =
      (∏ i : Fin m, diskConjFactor (Q.mult i) (Q.signs i) q t (d i)) * coeff d f := by rfl
@[simp] lemma diskConjOp_one (Q : GeneralizedQuiver m) (q t : Kˣ) :
    diskConjOp Q q t (1 : PS) = 1 := by
  classical ext d; simp only [coeff_diskConjOp, coeff_one]; split_ifs with h <;> simp [h]

/-- Inverse diagonal `ŷ`-disk conjugation operator scaling the `d`-th coefficient by
`∏_i diskConjInvFactor μ_i σ_i q t d_i`. -/
noncomputable def diskConjInvOp (Q : GeneralizedQuiver m) (q t : Kˣ) : PSEnd where
  toFun f := fun d ↦
    (∏ i : Fin m, diskConjInvFactor (Q.mult i) (Q.signs i) q t (d i)) * coeff d f
  map_add' _ _ := by ext d; exact mul_add _ _ _
  map_smul' _ _ := by ext d; exact mul_left_comm _ _ _
lemma diskConjInvOp_def (Q : GeneralizedQuiver m) (q t : Kˣ) (f : PS) :
    diskConjInvOp Q q t f =
      fun d ↦ (∏ i : Fin m, diskConjInvFactor (Q.mult i) (Q.signs i) q t (d i)) * coeff d f := by
  rfl
@[simp] lemma coeff_diskConjInvOp (Q : GeneralizedQuiver m) (q t : Kˣ) (f : PS) (d : Fin m →₀ ℕ) :
    coeff d (diskConjInvOp Q q t f) =
      (∏ i : Fin m, diskConjInvFactor (Q.mult i) (Q.signs i) q t (d i)) * coeff d f := by rfl
@[simp] lemma diskConjInvOp_one (Q : GeneralizedQuiver m) (q t : Kˣ) :
    diskConjInvOp Q q t (1 : PS) = 1 := by
  classical ext d; simp only [coeff_diskConjInvOp, coeff_one]; split_ifs with h <;> simp [h]

/-- Under `IsQTGeneric q t`, `diskConjOp Q q t * diskConjInvOp Q q t = 1`. -/
theorem diskConjOp_mul_diskConjInvOp {Q : GeneralizedQuiver m} {q t : Kˣ}
    (hqt : IsQTGeneric q t) :
    diskConjOp Q q t * diskConjInvOp Q q t = 1 := by
  ext f d
  simp only [mul_apply_eq_comp, one_apply_eq_self, coeff_diskConjOp, coeff_diskConjInvOp,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.prod_eq_one fun i _ ↦
    diskConjFactor_mul_diskConjInvFactor (Q.mult i) (Q.signs i) hqt (d i), one_mul]

/-- Under `IsQTGeneric q t`, `diskConjInvOp Q q t * diskConjOp Q q t = 1`. -/
theorem diskConjInvOp_mul_diskConjOp {Q : GeneralizedQuiver m} {q t : Kˣ}
    (hqt : IsQTGeneric q t) :
    diskConjInvOp Q q t * diskConjOp Q q t = 1 := by
  ext f d
  simp only [mul_apply_eq_comp, one_apply_eq_self, coeff_diskConjOp, coeff_diskConjInvOp,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  rw [Finset.prod_eq_one fun i _ ↦ by
    rw [mul_comm, diskConjFactor_mul_diskConjInvFactor (Q.mult i) (Q.signs i) hqt (d i)], one_mul]

/-- Linear equivalence on `MvPowerSeries (Fin m) K` induced by `diskConjOp` and `diskConjInvOp`
for generic `(q, t)`. -/
noncomputable def diskConjEquiv (Q : GeneralizedQuiver m) {q t : Kˣ} (hqt : IsQTGeneric q t) :
    PS ≃ₗ[K] PS :=
  LinearEquiv.ofLinearMap (diskConjOp Q q t) (diskConjInvOp Q q t)
    (diskConjOp_mul_diskConjInvOp hqt) (diskConjInvOp_mul_diskConjOp hqt)
@[simp] lemma diskConjEquiv_apply (Q : GeneralizedQuiver m) {q t : Kˣ} (hqt : IsQTGeneric q t)
    (f : PS) : diskConjEquiv Q hqt f = diskConjOp Q q t f := by rfl
@[simp] lemma diskConjEquiv_symm_apply (Q : GeneralizedQuiver m) {q t : Kˣ}
    (hqt : IsQTGeneric q t) (f : PS) : (diskConjEquiv Q hqt).symm f = diskConjInvOp Q q t f := by
  rfl

/-- In the unrefined limit `t = -1` for generic `q`, `diskConjOp` reduces to the identity. -/
theorem diskConjOp_neg_one {Q : GeneralizedQuiver m} {q : Kˣ} (hq : IsQGeneric q) :
    diskConjOp Q q (-1) = 1 := by
  ext f d
  simp only [coeff_diskConjOp, one_apply_eq_self]
  rw [Finset.prod_eq_one fun i _ ↦ diskConjFactor_neg_one (Q.mult i) (Q.signs i) hq (d i), one_mul]

/-- In the unrefined limit `t = -1` for generic `q`, `diskConjInvOp` reduces to the identity. -/
theorem diskConjInvOp_neg_one {Q : GeneralizedQuiver m} {q : Kˣ} (hq : IsQGeneric q) :
    diskConjInvOp Q q (-1) = 1 := by
  ext f d
  simp only [coeff_diskConjInvOp, one_apply_eq_self]
  rw [Finset.prod_eq_one fun i _ ↦
    diskConjInvFactor_neg_one (Q.mult i) (Q.signs i) hq (d i), one_mul]

/-- Applying `diskConjInvOp` to the unrefined partition function `P_Q(x; q)` yields the refined
partition function `P_{Q,t}(x; q)` for generic `(q, t)`. -/
theorem diskConjInvOp_partitionFunction {Q : GeneralizedQuiver m} {q t : Kˣ}
    (hqt : IsQTGeneric q t) :
    diskConjInvOp Q q t (Q.partitionFunction q) = Q.refinedPartitionFunction q t := by
  ext d
  rw [coeff_diskConjInvOp, GeneralizedQuiver.coeff_partitionFunction,
    GeneralizedQuiver.coeff_refinedPartitionFunction, GeneralizedQuiver.unrefinedCoeff_def,
    GeneralizedQuiver.refinedCoeff_def, mul_comm (∏ i : Fin m, _), mul_assoc,
    ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [refinedFactor_eq_unrefined_mul_ratio (Q.mult i) (Q.signs i) q t (d i)
    (qPochhammer_refined_ne_zero_of_isQTGeneric hqt (Q.mult i) (Q.signs i) (d i)),
    diskConjInvFactor_def]

/-- Applying `diskConjOp` to the refined partition function `P_{Q,t}(x; q)` recovers the unrefined
partition function `P_Q(x; q)` for generic `(q, t)`. -/
theorem diskConjOp_refinedPartitionFunction {Q : GeneralizedQuiver m} {q t : Kˣ}
    (hqt : IsQTGeneric q t) :
    diskConjOp Q q t (Q.refinedPartitionFunction q t) = Q.partitionFunction q := by
  rw [← diskConjInvOp_partitionFunction hqt, ← mul_apply_eq_comp,
    diskConjOp_mul_diskConjInvOp hqt, one_apply_eq_self]

/-- Degree-`d` refined operator summand obtained by conjugating `psiTermPow` by `diskConjOp`. -/
noncomputable def refinedPsiTermPow (Q : GeneralizedQuiver m) (q t : Kˣ)
    (opFam : Fin m → PSEnd) (d : Fin m →₀ ℕ) : PSEnd :=
  diskConjInvOp Q q t * psiTermPow Q q opFam d * diskConjOp Q q t
lemma refinedPsiTermPow_def (Q : GeneralizedQuiver m) (q t : Kˣ) (opFam : Fin m → PSEnd)
    (d : Fin m →₀ ℕ) :
    refinedPsiTermPow Q q t opFam d =
      diskConjInvOp Q q t * psiTermPow Q q opFam d * diskConjOp Q q t := by rfl

/-- Descending product of node-wise conjugated dilogarithm degree-`d_i` summands telescopes to
`refinedPsiTermPow`. -/
theorem prod_conj_psiNode_eq_refinedPsiTermPow {Q : GeneralizedQuiver m} {q t : Kˣ}
    (hqt : IsQTGeneric q t) (opFam : Fin m → PSEnd) (d : Fin m →₀ ℕ) :
    ((Finset.univ.sort (· ≥ ·)).map fun i ↦ diskConjInvOp Q q t *
      ((((q ^ ((Q.mult i : ℕ) * d i) : Kˣ) : K) /
        qPochhammer ((q : K) ^ (2 * (Q.mult i : ℕ)))
          ((q : K) ^ (2 * (Q.mult i : ℕ))) (d i)) • (opFam i ^ d i)) *
      diskConjOp Q q t).prod = refinedPsiTermPow Q q t opFam d := by
  have htel : ∀ (l : List (Fin m)) (g : Fin m → PSEnd),
      (l.map fun i ↦ diskConjInvOp Q q t * g i * diskConjOp Q q t).prod =
        diskConjInvOp Q q t * (l.map g).prod * diskConjOp Q q t := fun l g ↦ by
    induction l with
    | nil => simp [diskConjInvOp_mul_diskConjOp hqt]
    | cons a s ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
      calc (diskConjInvOp Q q t * g a * diskConjOp Q q t) *
            (diskConjInvOp Q q t * (s.map g).prod * diskConjOp Q q t)
          = diskConjInvOp Q q t * g a * (diskConjOp Q q t * diskConjInvOp Q q t) *
              (s.map g).prod * diskConjOp Q q t := by simp only [mul_assoc]
        _ = diskConjInvOp Q q t * (g a * (s.map g).prod) * diskConjOp Q q t := by
              rw [diskConjOp_mul_diskConjInvOp hqt, mul_one, mul_assoc (diskConjInvOp Q q t)]
  rw [refinedPsiTermPow_def, psiTermPow_def, htel]

private lemma diskConjInvOp_monomial_unrefinedCoeff {Q : GeneralizedQuiver m} {q t : Kˣ}
    (hqt : IsQTGeneric q t) (d : Fin m →₀ ℕ) :
    diskConjInvOp Q q t (monomial d (Q.unrefinedCoeff q d)) =
      monomial d (Q.refinedCoeff q t d) := by
  classical ext e
  rw [coeff_diskConjInvOp, coeff_monomial, coeff_monomial]
  split_ifs with hed
  · subst hed
    have hc := congrArg (coeff e) (diskConjInvOp_partitionFunction (Q := Q) hqt)
    simpa [coeff_diskConjInvOp] using hc
  · simp

/-- Normal ordering of `refinedPsiTermPow` with `XOp` equals the `d`-th monomial of
`P_{Q,t}(x; q)`. -/
theorem normalOrder_refinedPsiTermPow_XOp {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric)
    {q t : Kˣ} (hqt : IsQTGeneric q t) (d : Fin m →₀ ℕ) :
    normalOrder (refinedPsiTermPow Q q t (XOp Q q) d) = monomial d (Q.refinedCoeff q t d) := by
  rw [normalOrder_apply, refinedPsiTermPow_def, mul_apply_eq_comp, diskConjOp_one,
    mul_apply_eq_comp, ← normalOrder_apply, normalOrder_psiTermPow_XOp hSym hqt.isQGeneric d,
    diskConjInvOp_monomial_unrefinedCoeff hqt d]

/-- Normal ordering of `refinedPsiTermPow` with `XPrimeOp` equals the `d`-th monomial of
`P_{Q,t}(x; q)`. -/
theorem normalOrder_refinedPsiTermPow_XPrimeOp {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric)
    {q t : Kˣ} (hqt : IsQTGeneric q t) (d : Fin m →₀ ℕ) :
    normalOrder (refinedPsiTermPow Q q t (XPrimeOp Q q) d) =
      monomial d (Q.refinedCoeff q t d) := by
  rw [normalOrder_apply, refinedPsiTermPow_def, mul_apply_eq_comp, diskConjOp_one,
    mul_apply_eq_comp, ← normalOrder_apply, normalOrder_psiTermPow_XPrimeOp hSym hqt.isQGeneric d,
    diskConjInvOp_monomial_unrefinedCoeff hqt d]

/-- Under normal ordering, `refinedPsiTermPow` with either `XOp` or `XPrimeOp` reproduces
`Q.refinedCoeff q t d` at degree `d` and vanishes at every degree `e ≠ d`. -/
theorem refined_normalOrder_eq_refinedPartitionFunction {Q : GeneralizedQuiver m}
    (hSym : Q.IsSymmetric) {q t : Kˣ} (hqt : IsQTGeneric q t) (d : Fin m →₀ ℕ) :
    (coeff d (normalOrder (refinedPsiTermPow Q q t (XOp Q q) d)) = Q.refinedCoeff q t d ∧
      ∀ e ≠ d, coeff e (normalOrder (refinedPsiTermPow Q q t (XOp Q q) d)) = 0) ∧
    (coeff d (normalOrder (refinedPsiTermPow Q q t (XPrimeOp Q q) d)) = Q.refinedCoeff q t d ∧
      ∀ e ≠ d, coeff e (normalOrder (refinedPsiTermPow Q q t (XPrimeOp Q q) d)) = 0) := by
  rw [normalOrder_refinedPsiTermPow_XOp hSym hqt d,
    normalOrder_refinedPsiTermPow_XPrimeOp hSym hqt d]
  exact ⟨⟨coeff_monomial_same d _, fun _ h ↦ coeff_monomial_ne h _⟩,
    ⟨coeff_monomial_same d _, fun _ h ↦ coeff_monomial_ne h _⟩⟩

end QuiverOperators

section QuantumAPolynomials

/-- Polynomial quantum `A`-polynomial operator `Â_i` annihilating `P_{Q,t}(x; q)`. -/
noncomputable def refinedAPolyOp (Q : GeneralizedQuiver m) (q t : Kˣ) (i : Fin m) : PSEnd :=
  ((List.range (Q.mult i : ℕ)).map fun k ↦
    (1 : PSEnd) - ((q⁻¹ ^ (2 * k) : Kˣ) : K) • (yOp q i ^ (Q.mult i : ℕ))).prod
  - ((List.Ico 1 (Q.mult i : ℕ)).map fun k ↦ (1 : PSEnd) +
      ((q⁻¹ ^ (2 * k) * t ^ (Q.signs i : ℤ) : Kˣ) : K) • (yOp q i ^ (Q.mult i : ℕ))).prod
    * (((q ^ (Q.mult i : ℕ) : Kˣ) : K) • XPrimeOp Q q i)
lemma refinedAPolyOp_def (Q : GeneralizedQuiver m) (q t : Kˣ) (i : Fin m) :
    refinedAPolyOp Q q t i = ((List.range (Q.mult i : ℕ)).map fun k ↦
        (1 : PSEnd) - ((q⁻¹ ^ (2 * k) : Kˣ) : K) • (yOp q i ^ (Q.mult i : ℕ))).prod
      - ((List.Ico 1 (Q.mult i : ℕ)).map fun k ↦ (1 : PSEnd) +
          ((q⁻¹ ^ (2 * k) * t ^ (Q.signs i : ℤ) : Kˣ) : K) • (yOp q i ^ (Q.mult i : ℕ))).prod
        * (((q ^ (Q.mult i : ℕ) : Kˣ) : K) • XPrimeOp Q q i) := by rfl

/-- Unrefined quantum curve operator `1 - ŷ_i^(μ_i) - q^(μ_i) X'_i`. -/
noncomputable def unrefinedCurveOp (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) : PSEnd :=
  (1 : PSEnd) - yOp q i ^ (Q.mult i : ℕ) - ((q ^ (Q.mult i : ℕ) : Kˣ) : K) • XPrimeOp Q q i
lemma unrefinedCurveOp_def (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) :
    unrefinedCurveOp Q q i =
      (1 : PSEnd) - yOp q i ^ (Q.mult i : ℕ) - ((q ^ (Q.mult i : ℕ) : Kˣ) : K) • XPrimeOp Q q i :=
  by rfl

/-- Polynomial denominator-clearing operator `∏_{1 ≤ k < μ_i} (1 - q^(-2k) ŷ_i^(μ_i))` converting
the rational `diskConjOp`-conjugate of `unrefinedCurveOp` into `refinedAPolyOp`. -/
noncomputable def denomClearOp (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) : PSEnd :=
  ((List.Ico 1 (Q.mult i : ℕ)).map fun k ↦
    (1 : PSEnd) - ((q⁻¹ ^ (2 * k) : Kˣ) : K) • (yOp q i ^ (Q.mult i : ℕ))).prod
lemma denomClearOp_def (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) :
    denomClearOp Q q i = ((List.Ico 1 (Q.mult i : ℕ)).map fun k ↦
      (1 : PSEnd) - ((q⁻¹ ^ (2 * k) : Kˣ) : K) • (yOp q i ^ (Q.mult i : ℕ))).prod := by rfl

private lemma val_inv_pow_mul_zpow (q : Kˣ) (a : ℕ) (b : ℤ) :
    ((q⁻¹ ^ a : Kˣ) : K) * ((q ^ b : Kˣ) : K) = (q : K) ^ (b - a) := by
  rw [← Units.val_mul, ← zpow_natCast, inv_zpow', ← zpow_add, Units.val_zpow_eq_zpow_val]
  congr 1; ring

private lemma coeff_one_add_smul_yOp_pow (q : Kˣ) (i : Fin m) (μ : ℕ) (c : K) (f : PS)
    (d : Fin m →₀ ℕ) :
    coeff d (((1 + c • (yOp q i ^ μ) : PSEnd)) f) =
      (1 + c * ((q ^ (2 * (μ : ℤ) * (d i : ℤ)) : Kˣ) : K)) * coeff d f := by
  simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, yOp_pow, map_add,
    coeff_smul, coeff_yZPowOp]; ring
private lemma coeff_one_sub_smul_yOp_pow (q : Kˣ) (i : Fin m) (μ : ℕ) (c : K) (f : PS)
    (d : Fin m →₀ ℕ) :
    coeff d (((1 - c • (yOp q i ^ μ) : PSEnd)) f) =
      (1 - c * ((q ^ (2 * (μ : ℤ) * (d i : ℤ)) : Kˣ) : K)) * coeff d f := by
  simpa [sub_eq_add_neg, neg_smul] using coeff_one_add_smul_yOp_pow q i μ (-c) f d
private lemma coeff_one_sub_yOp_pow (q : Kˣ) (i : Fin m) (μ : ℕ) (f : PS) (d : Fin m →₀ ℕ) :
    coeff d (((1 - yOp q i ^ μ : PSEnd)) f) =
      (1 - ((q ^ (2 * (μ : ℤ) * (d i : ℤ)) : Kˣ) : K)) * coeff d f := by
  simpa using coeff_one_sub_smul_yOp_pow q i μ (1 : K) f d

private lemma denomClearOp_mul_one_sub_yOp_pow (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) :
    denomClearOp Q q i * ((1 : PSEnd) - yOp q i ^ (Q.mult i : ℕ)) =
      ((List.range (Q.mult i : ℕ)).map fun k ↦
        (1 : PSEnd) - ((q⁻¹ ^ (2 * k) : Kˣ) : K) • (yOp q i ^ (Q.mult i : ℕ))).prod := by
  rw [denomClearOp_def, show List.range (Q.mult i : ℕ) = 0 :: List.Ico 1 (Q.mult i : ℕ) by
    rw [← List.Ico.zero_bot, ← List.Ico.append_consecutive (Nat.zero_le 1) (Q.mult i).pos]; rfl,
    List.map_cons, List.prod_cons]
  ext g d
  simp only [mul_apply_eq_comp, coeff_one_sub_smul_yOp_pow, coeff_one_sub_yOp_pow,
    coeff_listProd_diag _ _ _ (fun k g e ↦ coeff_one_sub_smul_yOp_pow q i _ _ g e),
    mul_zero, pow_zero, Units.val_one, one_mul]; ring

private lemma coeff_qPow_smul_XPrimeOp (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) (g : PS)
    {d : Fin m →₀ ℕ} (hle : Finsupp.single i 1 ≤ d) :
    coeff d ((((q ^ (Q.mult i : ℕ) : Kˣ) : K) • XPrimeOp Q q i) g) =
      ((-1 : K) ^ Q.diagWeight i *
        ((q ^ (Q.quadWeight i i + 2 * ∑ j : Fin m, Q.quadWeight i j *
          ((d - Finsupp.single i 1 : Fin m →₀ ℕ) j : ℤ)) : Kˣ) : K)) *
        coeff (d - Finsupp.single i 1) g := by
  rw [XPrimeOp_def, smul_smul, LinearMap.smul_apply, mul_apply_eq_comp, coeff_smul, coeff_xOp,
    ite_eq_left_iff.mpr fun h ↦ absurd hle h, coeff_listProd_yZPowOp,
    ← List.sum_toFinset _ (List.nodup_finRange m),
    show (List.finRange m).toFinset = Finset.univ by ext j; simp, ← mul_assoc, ← mul_assoc]
  congr 1; simp only [Units.val_zpow_eq_zpow_val, ← zpow_natCast]
  change (q : K) ^ ((Q.mult i : ℕ) : ℤ) * (-1 : K) ^ Q.diagWeight i *
      (q : K) ^ (Q.quadWeight i i - (Q.mult i : ℤ)) * (q : K) ^ (2 * _) = _
  rw [mul_comm ((q : K) ^ ((Q.mult i : ℕ) : ℤ)), mul_assoc ((-1 : K) ^ _),
    mul_assoc ((-1 : K) ^ _), ← zpow_add₀ q.ne_zero, ← zpow_add₀ q.ne_zero]; congr 2; ring

/-- Unrefined quantum curve equation: for a symmetric generalized quiver `Q` and generic `q`,
`(1 - ŷ_i^(μ_i) - q^(μ_i) X'_i) P_Q(x; q) = 0`. -/
theorem unrefinedCurveOp_apply_partitionFunction {Q : GeneralizedQuiver m}
    (hSym : Q.IsSymmetric) {q : Kˣ} (hq : IsQGeneric q) (i : Fin m) :
    unrefinedCurveOp Q q i (Q.partitionFunction q) = 0 := by
  classical ext d
  rw [map_zero, unrefinedCurveOp_def, LinearMap.sub_apply, map_sub, sub_eq_zero,
    coeff_one_sub_yOp_pow, GeneralizedQuiver.coeff_partitionFunction]
  by_cases hdi : d i = 0
  · rw [hdi, Nat.cast_zero, mul_zero, zpow_zero, Units.val_one, sub_self, zero_mul,
      XPrimeOp_def, smul_smul, LinearMap.smul_apply, mul_apply_eq_comp, coeff_smul, coeff_xOp,
      ite_eq_right_iff.mpr fun h ↦ by have := Finsupp.single_le_iff.mp h; omega, mul_zero]
  · set e : Fin m →₀ ℕ := d - Finsupp.single i 1
    set S := ∑ j : Fin m, Q.quadWeight i j * (e j : ℤ)
    set P : Fin m → ℕ → K := fun j k ↦
      qPochhammer ((q : K) ^ (2 * (Q.mult j : ℕ))) ((q : K) ^ (2 * (Q.mult j : ℕ))) k
    have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hdi)
    have hde : d = e + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hdi_eq : d i = e i + 1 := by rw [hde]; simp
    rw [coeff_qPow_smul_XPrimeOp Q q i _ hle, GeneralizedQuiver.coeff_partitionFunction,
      GeneralizedQuiver.unrefinedCoeff_def, GeneralizedQuiver.unrefinedCoeff_def]
    have hdiag : (-1 : K) ^ Q.diagExp d = (-1 : K) ^ Q.diagWeight i * (-1 : K) ^ Q.diagExp e := by
      rw [hde, Q.diagExp_add, Q.diagExp_single, Nat.cast_one, mul_one,
        zpow_add₀ (by norm_num : (-1 : K) ≠ 0), mul_comm]
    have hquad : (q : K) ^ Q.quadExp d =
        ((q ^ (Q.quadWeight i i + 2 * S) : Kˣ) : K) * (q : K) ^ Q.quadExp e := by
      rw [hde, Q.quadExp_add_single hSym e i, Units.val_zpow_eq_zpow_val, ← zpow_add₀ q.ne_zero]
      congr 1; ring
    have hprod_d : ∏ j : Fin m, (P j (d j))⁻¹ =
        (P i (e i + 1))⁻¹ * ∏ j ∈ Finset.univ.erase i, (P j (e j))⁻¹ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hdi_eq]
      exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
        rw [hde, Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj),
          add_zero])
    have hfac_eq : ((q ^ (2 * (Q.mult i : ℤ) * ((e i + 1 : ℕ) : ℤ)) : Kˣ) : K) =
        (q : K) ^ (2 * (Q.mult i : ℕ)) * ((q : K) ^ (2 * (Q.mult i : ℕ))) ^ e i := by
      rw [Units.val_zpow_eq_zpow_val, ← pow_mul, ← pow_add, ← zpow_natCast]
      congr 1; push_cast; ring
    have hfac_ne : 1 - ((q ^ (2 * (Q.mult i : ℤ) * ((e i + 1 : ℕ) : ℤ)) : Kˣ) : K) ≠ 0 := by
      rw [hfac_eq, ← pow_mul, ← pow_add, sub_ne_zero,
        show 2 * (Q.mult i : ℕ) + 2 * (Q.mult i : ℕ) * e i =
          2 * ((Q.mult i : ℕ) * (e i + 1)) by ring]
      exact (hq.pow_two_mul_ne_one (Nat.mul_pos (Q.mult i).pos (Nat.succ_pos _))).symm
    have hP_step : (1 - ((q ^ (2 * (Q.mult i : ℤ) * ((e i + 1 : ℕ) : ℤ)) : Kˣ) : K)) *
        (P i (e i + 1))⁻¹ = (P i (e i))⁻¹ := by
      dsimp only [P]; rw [qPochhammer_succ_right, ← hfac_eq, mul_inv, mul_comm,
        inv_mul_cancel_right₀ hfac_ne]
    change _ * (_ * ∏ j : Fin m, (P j (d j))⁻¹) = _ * (_ * ∏ j : Fin m, (P j (e j))⁻¹)
    rw [hdiag, hquad, hprod_d, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hdi_eq]
    calc (1 - ((q ^ (2 * (Q.mult i : ℤ) * ((e i + 1 : ℕ) : ℤ)) : Kˣ) : K)) *
            ((-1 : K) ^ Q.diagWeight i * (-1 : K) ^ Q.diagExp e *
              (((q ^ (Q.quadWeight i i + 2 * S) : Kˣ) : K) * (q : K) ^ Q.quadExp e) *
              ((P i (e i + 1))⁻¹ * ∏ j ∈ Finset.univ.erase i, (P j (e j))⁻¹))
        = (-1 : K) ^ Q.diagWeight i * ((q ^ (Q.quadWeight i i + 2 * S) : Kˣ) : K) *
            ((-1 : K) ^ Q.diagExp e * (q : K) ^ Q.quadExp e *
              (((1 - ((q ^ (2 * (Q.mult i : ℤ) * ((e i + 1 : ℕ) : ℤ)) : Kˣ) : K)) *
                (P i (e i + 1))⁻¹) *
                ∏ j ∈ Finset.univ.erase i, (P j (e j))⁻¹)) := by ring
      _ = _ := by rw [hP_step]

private lemma denomClear_mul_diskConj_step (μ : ℕ+) (σ : ℤˣ) {q t : Kˣ}
    (hqt : IsQTGeneric q t) (n : ℕ) :
    (∏ k ∈ Finset.Ico 1 (μ : ℕ),
      (1 - ((q⁻¹ ^ (2 * k) : Kˣ) : K) * ((q ^ (2 * (μ : ℤ) * ((n + 1 : ℕ) : ℤ)) : Kˣ) : K))) *
      diskConjInvFactor μ σ q t (n + 1) * diskConjFactor μ σ q t n =
    ∏ k ∈ Finset.Ico 1 (μ : ℕ),
      (1 + ((q⁻¹ ^ (2 * k) * t ^ (σ : ℤ) : Kˣ) : K) *
        ((q ^ (2 * (μ : ℤ) * ((n + 1 : ℕ) : ℤ)) : Kˣ) : K)) := by
  set N : ℤ := 2 * (μ : ℤ) * ((n + 1 : ℕ) : ℤ)
  have hratio : diskConjInvFactor μ σ q t (n + 1) * diskConjFactor μ σ q t n =
      ∏ k ∈ Finset.Ico 1 (μ : ℕ),
        (1 + ((q⁻¹ ^ (2 * k) * t ^ (σ : ℤ) : Kˣ) : K) * ((q ^ N : Kˣ) : K)) /
          (1 - ((q⁻¹ ^ (2 * k) : Kˣ) : K) * ((q ^ N : Kˣ) : K)) := by
    rw [diskConjInvFactor_def, diskConjFactor_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun r _ ↦ (μ : ℕ) - r)
      (fun _ hr ↦ by simp only [Finset.mem_Ico] at hr ⊢; omega)
      (fun _ h₁ _ h₂ _ ↦ by simp only [Finset.mem_Ico] at h₁ h₂; omega)
      (fun k hk ↦ ⟨(μ : ℕ) - k, by simp only [Finset.mem_Ico] at hk ⊢; omega,
        by simp only [Finset.mem_Ico] at hk; omega⟩) fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have hA := qPochhammer_refined_step_ne_zero hqt μ σ hr.1 n
    have hB := qPochhammer_even_step_ne_zero hqt.isQGeneric μ hr.1 n
    have hexp : ((q⁻¹ ^ (2 * ((μ : ℕ) - r)) : Kˣ) : K) * ((q ^ N : Kˣ) : K) =
        (q : K) ^ (2 * r) * ((q : K) ^ (2 * (μ : ℕ))) ^ n := by
      rw [val_inv_pow_mul_zpow, ← pow_mul, ← pow_add, ← zpow_natCast]; congr 1
      push_cast [N, Nat.cast_sub (le_of_lt hr.2)]; ring
    rw [qPochhammer_succ_right, qPochhammer_succ_right, div_mul_div_comm,
      mul_comm (qPochhammer _ _ n * _) (qPochhammer _ _ n),
      ← mul_assoc (qPochhammer ((q : K) ^ (2 * r)) _ n),
      mul_right_comm (qPochhammer ((q : K) ^ (2 * r)) _ n) _
        (qPochhammer (-((t : K) ^ (σ : ℤ)) * (q : K) ^ (2 * r)) _ n),
      mul_div_mul_left _ _ (mul_ne_zero hB hA),
      Units.val_mul, mul_right_comm ((q⁻¹ ^ _ : Kˣ) : K), hexp, Units.val_zpow_eq_zpow_val]
    congr 1; ring
  rw [mul_assoc, hratio, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hle : k ≤ (μ : ℕ) * (n + 1) :=
    le_trans (le_of_lt hk.2) (Nat.le_mul_of_pos_right _ (by omega))
  have hv_ne : 1 - ((q⁻¹ ^ (2 * k) : Kˣ) : K) * ((q ^ N : Kˣ) : K) ≠ 0 := by
    rw [val_inv_pow_mul_zpow, sub_ne_zero,
      show N - (2 * k : ℕ) = ((2 * ((μ : ℕ) * (n + 1) - k) : ℕ) : ℤ) by
        push_cast [N, Nat.cast_sub hle]; ring, zpow_natCast]
    exact (hqt.isQGeneric.pow_two_mul_ne_one (by
      have := Nat.le_mul_of_pos_right (μ : ℕ) (by omega : 0 < n + 1); omega)).symm
  exact mul_div_cancel₀ _ hv_ne

/-- Operator conjugation identity: clearing denominators on the `diskConjOp`-conjugate of
`unrefinedCurveOp Q q i` yields the polynomial quantum `A`-polynomial operator
`refinedAPolyOp Q q t i`. -/
theorem denomClearOp_mul_conj_unrefinedCurveOp_eq_refinedAPolyOp
    {Q : GeneralizedQuiver m} {q t : Kˣ} (hqt : IsQTGeneric q t) (i : Fin m) :
    denomClearOp Q q i * (diskConjInvOp Q q t * unrefinedCurveOp Q q i * diskConjOp Q q t) =
      refinedAPolyOp Q q t i := by
  have hdiag_conj : diskConjInvOp Q q t * ((1 : PSEnd) - yOp q i ^ (Q.mult i : ℕ)) *
      diskConjOp Q q t = (1 : PSEnd) - yOp q i ^ (Q.mult i : ℕ) := by
    ext f d
    simp only [mul_apply_eq_comp, coeff_diskConjInvOp, coeff_one_sub_yOp_pow, coeff_diskConjOp]
    have hmul : (∏ j : Fin m, diskConjInvFactor (Q.mult j) (Q.signs j) q t (d j)) *
        (∏ j : Fin m, diskConjFactor (Q.mult j) (Q.signs j) q t (d j)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ ↦ by
        rw [mul_comm, diskConjFactor_mul_diskConjInvFactor (Q.mult j) (Q.signs j) hqt (d j)]
    calc (∏ j : Fin m, diskConjInvFactor (Q.mult j) (Q.signs j) q t (d j)) *
          ((1 - ((q ^ (2 * (Q.mult i : ℤ) * (d i : ℤ)) : Kˣ) : K)) *
            ((∏ j : Fin m, diskConjFactor (Q.mult j) (Q.signs j) q t (d j)) * coeff d f))
        = ((∏ j : Fin m, diskConjInvFactor (Q.mult j) (Q.signs j) q t (d j)) *
            (∏ j : Fin m, diskConjFactor (Q.mult j) (Q.signs j) q t (d j))) *
            ((1 - ((q ^ (2 * (Q.mult i : ℤ) * (d i : ℤ)) : Kˣ) : K)) * coeff d f) := by ring
      _ = _ := by rw [hmul, one_mul]
  have hX_conj : denomClearOp Q q i * (diskConjInvOp Q q t *
      (((q ^ (Q.mult i : ℕ) : Kˣ) : K) • XPrimeOp Q q i) * diskConjOp Q q t) =
      ((List.Ico 1 (Q.mult i : ℕ)).map fun k ↦ (1 : PSEnd) +
        ((q⁻¹ ^ (2 * k) * t ^ (Q.signs i : ℤ) : Kˣ) : K) • (yOp q i ^ (Q.mult i : ℕ))).prod *
        (((q ^ (Q.mult i : ℕ) : Kˣ) : K) • XPrimeOp Q q i) := by
    classical ext f d
    rw [denomClearOp_def, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp,
      coeff_listProd_diag _ _ _ (fun k g e ↦ coeff_one_sub_smul_yOp_pow q i _ _ g e),
      coeff_listProd_diag _ _ _ (fun k g e ↦ coeff_one_add_smul_yOp_pow q i _ _ g e),
      ← List.prod_toFinset _ (List.Ico.nodup _ _), ← List.prod_toFinset _ (List.Ico.nodup _ _),
      show (List.Ico 1 (Q.mult i : ℕ)).toFinset = Finset.Ico 1 (Q.mult i : ℕ) by ext k; simp,
      coeff_diskConjInvOp]
    by_cases hdi : d i = 0
    · have hnot : ¬ Finsupp.single i 1 ≤ d := by simp [Finsupp.single_le_iff, hdi]
      simp only [XPrimeOp_def, smul_smul, LinearMap.smul_apply, mul_apply_eq_comp, coeff_smul,
        coeff_xOp, hnot, ↓reduceIte, mul_zero]
    · have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hdi)
      set e : Fin m →₀ ℕ := d - Finsupp.single i 1
      have hde : d = e + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
      have hdi_eq : d i = e i + 1 := by rw [hde]; simp
      rw [coeff_qPow_smul_XPrimeOp Q q i _ hle, coeff_qPow_smul_XPrimeOp Q q i _ hle,
        coeff_diskConjOp]
      have herase : (∏ j ∈ Finset.univ.erase i,
          diskConjInvFactor (Q.mult j) (Q.signs j) q t (d j)) *
          (∏ j ∈ Finset.univ.erase i, diskConjFactor (Q.mult j) (Q.signs j) q t (e j)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hdj : d j = e j := by
          rw [hde, Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj),
            add_zero]
        rw [hdj, mul_comm, diskConjFactor_mul_diskConjInvFactor (Q.mult j) (Q.signs j) hqt (e j)]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ diskConjInvFactor _ _ q t (d j))
        (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ diskConjFactor _ _ q t (e j))
        (Finset.mem_univ i), hdi_eq]
      have hstep := denomClear_mul_diskConj_step (Q.mult i) (Q.signs i) hqt (e i)
      set cX : K := (-1 : K) ^ Q.diagWeight i *
        ((q ^ (Q.quadWeight i i + 2 * ∑ j : Fin m, Q.quadWeight i j * (e j : ℤ)) : Kˣ) : K)
      calc (∏ k ∈ Finset.Ico 1 (Q.mult i : ℕ),
              (1 - ((q⁻¹ ^ (2 * k) : Kˣ) : K) *
                ((q ^ (2 * (Q.mult i : ℤ) * ((e i + 1 : ℕ) : ℤ)) : Kˣ) : K))) *
            ((diskConjInvFactor (Q.mult i) (Q.signs i) q t (e i + 1) *
              ∏ j ∈ Finset.univ.erase i, diskConjInvFactor (Q.mult j) (Q.signs j) q t (d j)) *
              (cX * ((diskConjFactor (Q.mult i) (Q.signs i) q t (e i) *
                ∏ j ∈ Finset.univ.erase i, diskConjFactor (Q.mult j) (Q.signs j) q t (e j)) *
                coeff e f)))
          = ((∏ k ∈ Finset.Ico 1 (Q.mult i : ℕ),
              (1 - ((q⁻¹ ^ (2 * k) : Kˣ) : K) *
                ((q ^ (2 * (Q.mult i : ℤ) * ((e i + 1 : ℕ) : ℤ)) : Kˣ) : K))) *
              diskConjInvFactor (Q.mult i) (Q.signs i) q t (e i + 1) *
              diskConjFactor (Q.mult i) (Q.signs i) q t (e i)) *
              ((∏ j ∈ Finset.univ.erase i, diskConjInvFactor (Q.mult j) (Q.signs j) q t (d j)) *
                (∏ j ∈ Finset.univ.erase i, diskConjFactor (Q.mult j) (Q.signs j) q t (e j))) *
              (cX * coeff e f) := by ring
        _ = _ := by rw [hstep, herase, mul_one]
  rw [unrefinedCurveOp_def, mul_sub, sub_mul, mul_sub, hdiag_conj,
    denomClearOp_mul_one_sub_yOp_pow, hX_conj, refinedAPolyOp_def]

/-- Main theorem: for a symmetric generalized quiver `Q` and generic `(q, t)`, each quantum
`A`-polynomial operator `refinedAPolyOp Q q t i` annihilates `Q.refinedPartitionFunction q t`. -/
theorem refinedAPolyOp_apply_refinedPartitionFunction {Q : GeneralizedQuiver m}
    (hSym : Q.IsSymmetric) {q t : Kˣ} (hqt : IsQTGeneric q t) (i : Fin m) :
    refinedAPolyOp Q q t i (Q.refinedPartitionFunction q t) = 0 := by
  rw [← denomClearOp_mul_conj_unrefinedCurveOp_eq_refinedAPolyOp hqt i,
    mul_apply_eq_comp, mul_apply_eq_comp, diskConjOp_refinedPartitionFunction hqt,
    mul_apply_eq_comp, unrefinedCurveOp_apply_partitionFunction hSym hqt.isQGeneric i,
    map_zero, map_zero]

/-- At `t = -1`, `refinedAPolyOp` factors left-multiplicatively through `unrefinedCurveOp`. -/
theorem refinedAPolyOp_neg_one (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) :
    refinedAPolyOp Q q (-1) i =
      ((List.Ico 1 (Q.mult i : ℕ)).map fun k ↦
        (1 : PSEnd) - ((q⁻¹ ^ (2 * k) : Kˣ) : K) • (yOp q i ^ (Q.mult i : ℕ))).prod *
        unrefinedCurveOp Q q i := by
  have hσ : ((-1 : Kˣ) : K) ^ (Q.signs i : ℤ) = -1 := by
    rcases Int.units_eq_one_or (Q.signs i) with h | h <;> simp [h]
  have hIco : ((List.Ico 1 (Q.mult i : ℕ)).map fun k ↦ (1 : PSEnd) +
      ((q⁻¹ ^ (2 * k) * (-1 : Kˣ) ^ (Q.signs i : ℤ) : Kˣ) : K) • (yOp q i ^ (Q.mult i : ℕ))) =
      (List.Ico 1 (Q.mult i : ℕ)).map fun k ↦
        (1 : PSEnd) - ((q⁻¹ ^ (2 * k) : Kˣ) : K) • (yOp q i ^ (Q.mult i : ℕ)) :=
    List.map_congr_left fun k _ ↦ by
      ext g d
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, map_add, map_sub, coeff_smul, Units.val_mul,
        Units.val_zpow_eq_zpow_val, hσ]
      ring
  rw [refinedAPolyOp_def, hIco, ← denomClearOp_mul_one_sub_yOp_pow, denomClearOp_def,
    unrefinedCurveOp_def, ← mul_sub]

/-- Single twice-around unframed basic disk (`m = 1, μ = 2, C = 0, σ = 1`). -/
def twiceAroundQuiver : GeneralizedQuiver 1 where
  mult := fun _ ↦ 2
  arrows := Matrix.of fun _ _ ↦ 0
  signs := fun _ ↦ 1
@[simp] lemma twiceAroundQuiver_mult (i : Fin 1) : twiceAroundQuiver.mult i = 2 := by rfl
@[simp] lemma twiceAroundQuiver_arrows (i j : Fin 1) : twiceAroundQuiver.arrows i j = 0 := by rfl
@[simp] lemma twiceAroundQuiver_signs (i : Fin 1) : twiceAroundQuiver.signs i = 1 := by rfl
theorem twiceAroundQuiver_isSymmetric : twiceAroundQuiver.IsSymmetric := by
  rw [GeneralizedQuiver.isSymmetric_iff_arrows_isSymm]; ext i j; rfl

private lemma refinedFactor_two_one_eq {q t : Kˣ} (hqt : IsQTGeneric q t) (d : ℕ) :
    refinedFactor 2 1 q t d = qPochhammer (-((q : K) ^ 2) * (t : K)) ((q : K) ^ 4) d /
      qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (2 * d) := by
  rw [refinedFactor_eq_prod_div 2 1 q t d (qPochhammer_refined_ne_zero_of_isQTGeneric hqt 2 1 d),
    show Finset.Ico 1 ((2 : ℕ+) : ℕ) = {1} by decide, Finset.prod_singleton]
  congr 1; congr 1; simp; ring

/-- Explicit `q`-Pochhammer coefficient formula for the refined partition function of a single
twice-around basic disk. -/
theorem twiceAroundQuiver_coeff_refinedPartitionFunction {q t : Kˣ} (hqt : IsQTGeneric q t)
    (d : ℕ) :
    coeff (Finsupp.single 0 d) (twiceAroundQuiver.refinedPartitionFunction q t) =
      qPochhammer (-((q : K) ^ 2) * (t : K)) ((q : K) ^ 4) d /
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (2 * d) := by
  simp [GeneralizedQuiver.coeff_refinedPartitionFunction, GeneralizedQuiver.refinedCoeff_def,
    GeneralizedQuiver.diagExp_single, GeneralizedQuiver.diagWeight_def,
    GeneralizedQuiver.quadExp_single, refinedFactor_two_one_eq hqt d]

/-- The `x_0 ↦ x^2` single-variable power series of a twice-around basic disk. -/
noncomputable def twiceAroundSeries (q t : Kˣ) : MvPowerSeries (Fin 1) K :=
  fun e ↦ if e 0 % 2 = 0 then refinedFactor 2 1 q t (e 0 / 2) else 0
lemma twiceAroundSeries_def (q t : Kˣ) : twiceAroundSeries q t =
    fun e ↦ if e 0 % 2 = 0 then refinedFactor 2 1 q t (e 0 / 2) else 0 := by rfl
lemma coeff_twiceAroundSeries (q t : Kˣ) (e : Fin 1 →₀ ℕ) : coeff e (twiceAroundSeries q t) =
    if e 0 % 2 = 0 then refinedFactor 2 1 q t (e 0 / 2) else 0 := by rfl
/-- Even-degree coefficients of `twiceAroundSeries` match `(-q^2 t; q^4)_d / (q^2; q^2)_{2d}`. -/
theorem coeff_twiceAroundSeries_even {q t : Kˣ} (hqt : IsQTGeneric q t) (d : ℕ) :
    coeff (Finsupp.single 0 (2 * d)) (twiceAroundSeries q t) =
      qPochhammer (-((q : K) ^ 2) * (t : K)) ((q : K) ^ 4) d /
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (2 * d) := by
  rw [coeff_twiceAroundSeries]; simp only [Finsupp.single_eq_same, Nat.mul_mod_right, ↓reduceIte,
    Nat.mul_div_right d (by norm_num : 0 < 2)]; exact refinedFactor_two_one_eq hqt d

/-- Quantum `A`-polynomial relation for the twice-around basic disk in quiver variable `x_0`. -/
theorem twiceAroundQuiver_quantumAPoly {q t : Kˣ} (hqt : IsQTGeneric q t) :
    (((1 - ((q⁻¹ ^ 2 : Kˣ) : K) • (yOp q 0 ^ 2)) * (1 - yOp q 0 ^ 2) -
        (1 + ((q⁻¹ ^ 2 * t : Kˣ) : K) • (yOp q 0 ^ 2)) * xOp 0 :
        Module.End K (MvPowerSeries (Fin 1) K)))
      (twiceAroundQuiver.refinedPartitionFunction q t) = 0 := by
  suffices refinedAPolyOp twiceAroundQuiver q t 0 =
      (1 - ((q⁻¹ ^ 2 : Kˣ) : K) • (yOp q 0 ^ 2)) * (1 - yOp q 0 ^ 2) -
      (1 + ((q⁻¹ ^ 2 * t : Kˣ) : K) • (yOp q 0 ^ 2)) * xOp 0 from
    this ▸ refinedAPolyOp_apply_refinedPartitionFunction twiceAroundQuiver_isSymmetric hqt 0
  have hX : (((q ^ (twiceAroundQuiver.mult 0 : ℕ) : Kˣ) : K) •
      XPrimeOp twiceAroundQuiver q 0) = xOp 0 := by
    rw [XPrimeOp_def, smul_smul,
      show (List.finRange 1).map (fun j ↦ yZPowOp q j (twiceAroundQuiver.quadWeight 0 j)) = [1] by
        simp [List.finRange, GeneralizedQuiver.quadWeight_def], List.prod_singleton, mul_one,
      show ((q ^ (twiceAroundQuiver.mult 0 : ℕ) : Kˣ) : K) * ((-1 : K) ^
        twiceAroundQuiver.diagWeight 0 * ((q ^ (twiceAroundQuiver.quadWeight 0 0 -
          (twiceAroundQuiver.mult 0 : ℤ)) : Kˣ) : K)) = 1 by
        simp [GeneralizedQuiver.diagWeight_def, Units.val_pow_eq_pow_val, zpow_neg], one_smul]
  rw [refinedAPolyOp_def, hX, show List.range (twiceAroundQuiver.mult 0 : ℕ) = [0, 1] from rfl,
    show List.Ico 1 (twiceAroundQuiver.mult 0 : ℕ) = [1] from rfl]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    twiceAroundQuiver_mult, twiceAroundQuiver_signs, PNat.val_ofNat, mul_zero, pow_zero,
    Units.val_one, one_smul, zpow_one]
  congr 1; ext f d
  simp only [mul_apply_eq_comp, coeff_one_sub_smul_yOp_pow, coeff_one_sub_yOp_pow]; ring

/-- Quantum `A`-polynomial relation `((1 - q⁻² ŷ)(1 - ŷ) - (1 + q⁻² t ŷ) x²) P_Q(x; q) = 0` for
the `x_0 = x^2` twice-around basic disk series. -/
theorem twiceAroundSeries_quantumAPoly {q t : Kˣ} (hqt : IsQTGeneric q t) :
    (((1 - ((q⁻¹ ^ 2 : Kˣ) : K) • yOp q 0) * (1 - yOp q 0) -
        (1 + ((q⁻¹ ^ 2 * t : Kˣ) : K) • yOp q 0) * xOp 0 ^ 2 :
        Module.End K (MvPowerSeries (Fin 1) K)))
      (twiceAroundSeries q t) = 0 := by
  ext e
  rw [map_zero, LinearMap.sub_apply, map_sub, sub_eq_zero, mul_apply_eq_comp, mul_apply_eq_comp,
    ← pow_one (yOp q 0), coeff_one_sub_smul_yOp_pow, coeff_one_sub_yOp_pow,
    coeff_one_add_smul_yOp_pow, xOp_pow_apply, X_pow_eq, coeff_monomial_mul, one_mul,
    coeff_twiceAroundSeries]
  by_cases heven : e 0 % 2 = 0
  · obtain ⟨d, hd⟩ : ∃ d, e 0 = 2 * d :=
      ⟨e 0 / 2, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)).symm⟩
    cases d with
    | zero => simp [Finsupp.single_le_iff, hd]
    | succ n =>
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heven h,
        ite_eq_left_iff.mpr (by rw [Finsupp.single_le_iff, hd]; omega), coeff_twiceAroundSeries,
        Finsupp.tsub_apply, Finsupp.single_eq_same, hd,
        show 2 * (n + 1) - 2 = 2 * n by omega, ite_eq_left_iff.mpr (by omega),
        Nat.mul_div_right _ (by norm_num : 0 < 2), Nat.mul_div_right _ (by norm_num : 0 < 2),
        refinedFactor_two_one_eq hqt (n + 1), refinedFactor_two_one_eq hqt n,
        show 2 * (n + 1) = 2 * n + 1 + 1 by omega, qPochhammer_succ_right, qPochhammer_succ_right,
        qPochhammer_succ_right]
      have hden_ne : qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (2 * n + 1 + 1) ≠ 0 :=
        qPochhammer_sq_ne_zero_of_isQGeneric hqt.isQGeneric _
      rw [qPochhammer_succ_right, qPochhammer_succ_right] at hden_ne
      have hP0 : qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (2 * n) ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul hden_ne)
      have hf1 : 1 - (q : K) ^ 2 * ((q : K) ^ 2) ^ (2 * n) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul hden_ne)
      have hf2 : 1 - (q : K) ^ 2 * ((q : K) ^ 2) ^ (2 * n + 1) ≠ 0 :=
        right_ne_zero_of_mul hden_ne
      have hq1 : ((q⁻¹ ^ 2 : Kˣ) : K) *
          ((q ^ (2 * ((1 : ℕ) : ℤ) * ((2 * n + 1 + 1 : ℕ) : ℤ)) : Kˣ) : K) =
          (q : K) ^ 2 * ((q : K) ^ 2) ^ (2 * n) := by
        rw [val_inv_pow_mul_zpow, ← pow_mul, ← pow_add, ← zpow_natCast]
        congr 1; push_cast; ring
      have hq2 : ((q ^ (2 * ((1 : ℕ) : ℤ) * ((2 * n + 1 + 1 : ℕ) : ℤ)) : Kˣ) : K) =
          (q : K) ^ 2 * ((q : K) ^ 2) ^ (2 * n + 1) := by
        rw [Units.val_zpow_eq_zpow_val, ← pow_mul, ← pow_add, ← zpow_natCast]
        congr 1; push_cast; ring
      have hq3 : ((q⁻¹ ^ 2 * t : Kˣ) : K) *
          ((q ^ (2 * ((1 : ℕ) : ℤ) * ((2 * n + 1 + 1 : ℕ) : ℤ)) : Kˣ) : K) =
          (q : K) ^ 2 * (t : K) * ((q : K) ^ 4) ^ n := by
        rw [Units.val_mul, mul_right_comm ((q⁻¹ ^ 2 : Kˣ) : K), hq1, ← pow_mul]
        rw [show 2 * (2 * n) = 4 * n by ring, pow_mul]; ring
      rw [hq1, hq3, hq2]
      field_simp [hP0, hf1, hf2]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heven, mul_zero, mul_zero]
    split_ifs with h2
    · rw [coeff_twiceAroundSeries, Finsupp.tsub_apply, Finsupp.single_eq_same,
        ite_eq_right_iff.mpr (by have := Finsupp.single_le_iff.mp h2; omega), mul_zero]
    · simp

/-- On `twiceAroundQuiver` at degree `Finsupp.single 0 1`, normal ordering `refinedPsiTermPow`
(`diskConjInvOp * psiTermPow * diskConjOp`) yields `twiceAroundQuiver.refinedCoeff`, whereas the
swapped conjugation `diskConjOp * psiTermPow * diskConjInvOp` differs whenever
`(1 + q^2 t)^2 ≠ (1 - q^2)^2`. -/
theorem twiceAroundQuiver_swapped_diskConj_ne {q t : Kˣ} (hqt : IsQTGeneric q t)
    (hne_sq : (1 + (q : K) ^ 2 * (t : K)) ^ 2 ≠ (1 - (q : K) ^ 2) ^ 2) :
    let d : Fin 1 →₀ ℕ := Finsupp.single 0 1
    coeff d (normalOrder (refinedPsiTermPow twiceAroundQuiver q t
        (XOp twiceAroundQuiver q) d)) = twiceAroundQuiver.refinedCoeff q t d ∧
    coeff d (normalOrder (diskConjOp twiceAroundQuiver q t *
        psiTermPow twiceAroundQuiver q (XOp twiceAroundQuiver q) d *
        diskConjInvOp twiceAroundQuiver q t)) =
      (1 - (q : K) ^ 2) / ((1 + (q : K) ^ 2 * (t : K)) * (1 - (q : K) ^ 4)) ∧
    coeff d (normalOrder (diskConjOp twiceAroundQuiver q t *
        psiTermPow twiceAroundQuiver q (XOp twiceAroundQuiver q) d *
        diskConjInvOp twiceAroundQuiver q t)) ≠ twiceAroundQuiver.refinedCoeff q t d ∧
    coeff d (normalOrder (diskConjOp twiceAroundQuiver q t *
        psiTermPow twiceAroundQuiver q (XPrimeOp twiceAroundQuiver q) d *
        diskConjInvOp twiceAroundQuiver q t)) ≠ twiceAroundQuiver.refinedCoeff q t d := by
  intro d
  have href := (refined_normalOrder_eq_refinedPartitionFunction twiceAroundQuiver_isSymmetric
    hqt d).1.1
  have hswap : ∀ opFam, normalOrder (psiTermPow twiceAroundQuiver q opFam d) =
        monomial d (twiceAroundQuiver.unrefinedCoeff q d) →
      coeff d (normalOrder (diskConjOp twiceAroundQuiver q t *
        psiTermPow twiceAroundQuiver q opFam d * diskConjInvOp twiceAroundQuiver q t)) =
      (1 - (q : K) ^ 2) / ((1 + (q : K) ^ 2 * (t : K)) * (1 - (q : K) ^ 4)) := fun opFam hno ↦ by
    rw [normalOrder_apply, mul_apply_eq_comp, diskConjInvOp_one, mul_apply_eq_comp,
      ← normalOrder_apply, hno, coeff_diskConjOp, coeff_monomial_same, Fin.prod_univ_one,
      twiceAroundQuiver_mult, twiceAroundQuiver_signs,
      show d 0 = 1 by simp [d], diskConjFactor_def,
      show Finset.Ico 1 ((2 : ℕ+) : ℕ) = {1} by decide, Finset.prod_singleton,
      qPochhammer_one, qPochhammer_one, GeneralizedQuiver.unrefinedCoeff_def,
      GeneralizedQuiver.diagExp_single, GeneralizedQuiver.diagWeight_def,
      GeneralizedQuiver.quadExp_single, GeneralizedQuiver.quadWeight_diag, Fin.prod_univ_one]
    simp only [twiceAroundQuiver_arrows, twiceAroundQuiver_mult, d, Finsupp.single_eq_same,
      PNat.val_ofNat, mul_one, zero_mul, zpow_zero, one_mul, Units.val_one, zpow_one,
      qPochhammer_one]
    rw [show (2 : ℕ) * 2 = 4 by rfl, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    congr 2; ring
  have hX := hswap _ (normalOrder_psiTermPow_XOp twiceAroundQuiver_isSymmetric hqt.isQGeneric d)
  have hXP := hswap _
    (normalOrder_psiTermPow_XPrimeOp twiceAroundQuiver_isSymmetric hqt.isQGeneric d)
  have href_val : twiceAroundQuiver.refinedCoeff q t d =
      (1 + (q : K) ^ 2 * (t : K)) / ((1 - (q : K) ^ 2) * (1 - (q : K) ^ 4)) := by
    have hc := twiceAroundQuiver_coeff_refinedPartitionFunction hqt 1
    rw [GeneralizedQuiver.coeff_refinedPartitionFunction, qPochhammer_one,
      show 2 * 1 = 2 by rfl, qPochhammer_succ_right, qPochhammer_one] at hc
    rw [show d = Finsupp.single 0 1 from rfl, hc]
    congr 1 <;> ring
  have hdiff : (1 - (q : K) ^ 2) / ((1 + (q : K) ^ 2 * (t : K)) * (1 - (q : K) ^ 4)) ≠
      twiceAroundQuiver.refinedCoeff q t d := by
    rw [href_val]
    have hq2 : 1 - (q : K) ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (by simpa using (hqt.isQGeneric.pow_two_mul_ne_one le_rfl).symm)
    have hq4 : 1 - (q : K) ^ 4 ≠ 0 :=
      sub_ne_zero.mpr (by simpa using (hqt.isQGeneric.pow_two_mul_ne_one (by decide : 1 ≤ 2)).symm)
    have hqt1 : 1 + (q : K) ^ 2 * (t : K) ≠ 0 := fun hz ↦
      ((isQTGeneric_iff q t).mp hqt).2 1 1 le_rfl
        (by simpa using (by linear_combination -hz : -((q : K) ^ 2) * (t : K) = 1))
    intro heq
    rw [div_eq_div_iff (mul_ne_zero hqt1 hq4) (mul_ne_zero hq2 hq4)] at heq
    exact hne_sq (mul_right_cancel₀ hq4 (by linear_combination -heq))
  exact ⟨href, hX, hX ▸ hdiff, hXP ▸ hdiff⟩

/-- Rational evaluation at `q = 2, t = 3` verifying `IsQTGeneric q t` and confirming that
`refinedPsiTermPow` (`diskConjInvOp * psiTermPow * diskConjOp`) reproduces
`twiceAroundQuiver.refinedCoeff`, whereas the swapped product `diskConjOp * psiTermPow *
diskConjInvOp` does not. -/
theorem twiceAroundQuiver_swapped_diskConj_ne_rat :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    let t : ℚˣ := Units.mk0 3 (by norm_num)
    let d : Fin 1 →₀ ℕ := Finsupp.single 0 1
    IsQTGeneric q t ∧
    coeff d (normalOrder (refinedPsiTermPow twiceAroundQuiver q t
        (XOp twiceAroundQuiver q) d)) = twiceAroundQuiver.refinedCoeff q t d ∧
    coeff d (normalOrder (diskConjOp twiceAroundQuiver q t *
        psiTermPow twiceAroundQuiver q (XOp twiceAroundQuiver q) d *
        diskConjInvOp twiceAroundQuiver q t)) ≠ twiceAroundQuiver.refinedCoeff q t d ∧
    coeff d (normalOrder (diskConjOp twiceAroundQuiver q t *
        psiTermPow twiceAroundQuiver q (XPrimeOp twiceAroundQuiver q) d *
        diskConjInvOp twiceAroundQuiver q t)) ≠ twiceAroundQuiver.refinedCoeff q t d := by
  intro q t d
  have hqt : IsQTGeneric q t := by
    rw [isQTGeneric_iff]; refine ⟨(isQGeneric_iff _).mpr fun k hk ↦ ?_, fun k σ _ ↦ ?_⟩
    · simp only [q, Units.val_mk0]
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : 2 ≤ 2 * k),
        show (2 : ℚ) ^ 2 = 4 by norm_num]
    · simp only [q, t, Units.val_mk0]
      linarith [mul_pos (pow_pos (by norm_num : (0 : ℚ) < 2) (2 * k))
        (zpow_pos (by norm_num : (0 : ℚ) < 3) (σ : ℤ))]
  have h := twiceAroundQuiver_swapped_diskConj_ne hqt (by norm_num [q, t])
  exact ⟨hqt, h.1, h.2.2.1, h.2.2.2⟩

end QuantumAPolynomials

end Papers.arxiv_2108_12645
