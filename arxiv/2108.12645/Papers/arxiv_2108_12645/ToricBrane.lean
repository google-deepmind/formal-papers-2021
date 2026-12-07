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

public import Papers.arxiv_2108_12645.QuantumOperators
public import Papers.arxiv_2108_12645.QMultinomial

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Toric Brane Property and Universal Quantum Curve

Formalizes the toric brane operator basis, normal-ordered $q$-multinomial expansion, recursion
relations, and universal toric brane quantum curve for generalized quiver partition functions,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_12645.XStdPrimeOp`, `ZOp`: symmetrized standard quiver variables $X'_i$ and
  toric brane operators $Z_i = X'_i \prod_{j < i} \hat y_j$, with pairwise commutativity
  (`commute_XStdPrimeOp`), $q^2$-commutation (`ZOp_mul_ZOp_of_lt`, `isToricBraneFamily_ZOp`), and
  quantum affine space representation (`toricBraneLift`).
- `Papers.arxiv_2108_12645.ZTotal`, `tildePrSeries`: total toric brane operator
  $Z = \sum_i Z_i$, $q$-multinomial power expansion (`ZTotal_pow_eq_sum_qMultinomial`), recursion
  (`ZTotal_pow_recursion`), normal-ordered degree-$r$ series (`coeff_tildePrSeries`), and recovery
  of $P_Q(\boldsymbol{x}; q)$ (`normalOrder_toricBrane_eq_partitionFunction`).
- `Papers.arxiv_2108_12645.yTotalOp`, `toricBraneCurveOp`, `ZFiltered`: overall meridian
  holonomy $\hat y = \prod_i \hat y_i^{\mu_i}$, commutation $\hat y Z_i = q^{2 \mu_i} Z_i \hat y$
  (`yTotalOp_mul_ZOp`), the universal toric brane quantum curve
  $(1 - \hat y - Z) P_Q(\boldsymbol{x}; q) = 0$ (`toricBraneCurveOp_apply_partitionFunction`), and
  the multiplicity filtration $Z^{(n)}$ (`ZFiltered_zero_eq_one`, `ZFiltered_one_eq_ZTotal`).
- `Papers.arxiv_2108_12645.toricBrane_trefoil_witness`: concrete non-vacuity and
  noncommutativity witness on the $3$-node trefoil quiver over $\mathbb{Q}$.

## Source correspondence

Formalizes Section 4.3 (`eq:toric-brane-property`), including Section 4.3.1
(`eq:X-variables-symmetrized`, `eq:Z-commutator`, `eq:Pr-sum`, `eq:Pr-power`) and Section 4.3.2
(`eq:Z-recursion`, `eq:Z-toric-brane`, `eq:quantum-A-poly-simple`, and the multiplicity filtration
$Z^{(n)}$) of `arXiv:2108.12645v2`.

## Formalization Notes

None for the definitions and theorems in this module.
-/

public section

namespace Papers.arxiv_2108_12645

open QAnalogue
open MvPowerSeries (coeff monomial X_def X_pow_eq coeff_monomial coeff_monomial_mul
  coeff_monomial_same coeff_monomial_ne coeff_one coeff_smul monomial_mul_monomial)

variable {K : Type*} [Field K] {m : ℕ}

local notation "PS" => MvPowerSeries (Fin m) K
local notation "PSEnd" => Module.End K (MvPowerSeries (Fin m) K)

section Helpers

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

private lemma listProd_filter_yOp_eq (q : Kˣ) (l : List (Fin m)) (p : Fin m → Bool) :
    ((l.filter p).map fun j ↦ yOp q j).prod =
      (l.map fun j ↦ yZPowOp q j (if p j then 1 else 0)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.filter_cons, List.map_cons, List.prod_cons]
    cases p a
    · simp [ih]
    · simp only [↓reduceIte, List.map_cons, List.prod_cons]; rw [ih, yOp_def]

private lemma xOp_listProd_mul_xOp_listProd (q : Kˣ) (a b : Fin m) (w₁ w₂ : Fin m → ℤ) :
    (xOp a * ((List.finRange m).map fun k ↦ yZPowOp q k (w₁ k)).prod) *
      (xOp b * ((List.finRange m).map fun k ↦ yZPowOp q k (w₂ k)).prod) =
      ((q ^ (2 * w₁ b) : Kˣ) : K) •
        ((xOp a * xOp b) * ((List.finRange m).map fun k ↦ yZPowOp q k (w₁ k + w₂ k)).prod) := by
  have hcomm := listProd_yZPowOp_mul_xOp_ite q (List.finRange m) (List.nodup_finRange m) w₁ b
  simp only [List.mem_finRange, ↓reduceIte] at hcomm
  rw [mul_assoc (xOp a), ← mul_assoc ((List.finRange m).map _).prod, hcomm, smul_mul_assoc,
    mul_smul_comm, mul_assoc (xOp b), ← mul_assoc (xOp a) (xOp b), listProd_yZPowOp_mul]

private lemma listProd_finRange_yZPowOp_monomial (q : Kˣ) (w : Fin m → ℤ) (d : Fin m →₀ ℕ)
    (c : K) :
    ((List.finRange m).map fun j ↦ yZPowOp q j (w j)).prod (monomial d c) =
      monomial d (((q ^ (2 * ∑ j : Fin m, w j * (d j : ℤ)) : Kˣ) : K) * c) := by
  classical ext u
  rw [coeff_listProd_yZPowOp, ← List.sum_toFinset _ (List.nodup_finRange m),
    show (List.finRange m).toFinset = Finset.univ by ext j; simp, coeff_monomial, coeff_monomial]
  split_ifs with h <;> [exact h ▸ rfl; simp]

end Helpers

section ToricBraneOperators

/-- Symmetrized standard quiver operator `(-q)^{N_{ii}} x_i ∏_j ŷ_j^{N_{ij}}`. -/
noncomputable def XStdPrimeOp (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) : PSEnd :=
  ((-(q : K)) ^ Q.arrows i i) •
    (xOp i * ((List.finRange m).map fun j ↦ yZPowOp q j (Q.arrows i j)).prod)
lemma XStdPrimeOp_def (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) :
    XStdPrimeOp Q q i = ((-(q : K)) ^ Q.arrows i i) •
      (xOp i * ((List.finRange m).map fun j ↦ yZPowOp q j (Q.arrows i j)).prod) := by rfl

/-- Action of `XStdPrimeOp` on a basis monomial `monomial d c`. -/
@[simp] theorem XStdPrimeOp_monomial (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m)
    (d : Fin m →₀ ℕ) (c : K) :
    XStdPrimeOp Q q i (monomial d c) = monomial (d + Finsupp.single i 1)
      ((-(q : K)) ^ Q.arrows i i *
        ((q ^ (2 * ∑ j : Fin m, Q.arrows i j * (d j : ℤ)) : Kˣ) : K) * c) := by
  rw [XStdPrimeOp_def, LinearMap.smul_apply, mul_apply_eq_comp,
    listProd_finRange_yZPowOp_monomial, xOp_apply, X_def, monomial_mul_monomial, one_mul,
    add_comm (Finsupp.single i 1) d, ← map_smul, smul_eq_mul, mul_assoc]

/-- Coefficient formula for `XStdPrimeOp Q q i f`. -/
theorem coeff_XStdPrimeOp (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) (f : PS)
    (d : Fin m →₀ ℕ) :
    coeff d (XStdPrimeOp Q q i f) =
      if Finsupp.single i 1 ≤ d then (-(q : K)) ^ Q.arrows i i *
        ((q ^ (2 * ∑ j : Fin m, Q.arrows i j *
          (((d - Finsupp.single i 1 : Fin m →₀ ℕ) j : ℕ) : ℤ)) : Kˣ) : K) *
        coeff (d - Finsupp.single i 1) f else 0 := by
  classical rw [XStdPrimeOp_def, LinearMap.smul_apply, mul_apply_eq_comp, coeff_smul, coeff_xOp]
  split_ifs with h
  · rw [coeff_listProd_yZPowOp, ← List.sum_toFinset _ (List.nodup_finRange m),
      show (List.finRange m).toFinset = Finset.univ by ext j; simp, mul_assoc]
  · simp

/-- When `Q.IsStandard`, `XStdPrimeOp Q q i = q • XPrimeOp Q q i`. -/
theorem XStdPrimeOp_of_isStandard {Q : GeneralizedQuiver m} (hStd : Q.IsStandard) (q : Kˣ)
    (i : Fin m) : XStdPrimeOp Q q i = (q : K) • XPrimeOp Q q i := by
  rw [XStdPrimeOp_def, XPrimeOp_def, smul_smul]
  refine congrArg₂ (· • ·) ?_ (congrArg (xOp i * List.prod ·)
    (List.map_congr_left fun j _ ↦ by rw [Q.quadWeight_of_isStandard hStd i j]))
  rw [Q.diagWeight_def, Q.quadWeight_of_isStandard hStd i i, Q.isStandard_def.mp hStd i,
    PNat.val_ofNat, Nat.cast_one, Units.val_zpow_eq_zpow_val, mul_left_comm (q : K),
    ← zpow_one_add₀ q.ne_zero, show 1 + (Q.arrows i i - 1) = Q.arrows i i by ring, ← mul_zpow,
    neg_one_mul]

/-- For a symmetric generalized quiver, the operators `XStdPrimeOp Q q i` commute pairwise. -/
theorem commute_XStdPrimeOp {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric) (q : Kˣ)
    (i j : Fin m) : Commute (XStdPrimeOp Q q i) (XStdPrimeOp Q q j) := by
  have hA := ((GeneralizedQuiver.isSymmetric_iff_arrows_isSymm Q).mp hSym).apply i j
  rw [Commute, SemiconjBy, XStdPrimeOp_def, XStdPrimeOp_def, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, xOp_listProd_mul_xOp_listProd,
    xOp_listProd_mul_xOp_listProd, smul_smul, smul_smul]
  exact congrArg₂ (· • ·) (by rw [hA]; ring) (congrArg₂ (· * List.prod ·) (commute_xOp i j).eq
    (List.map_congr_left fun _ _ ↦ by rw [add_comm]))

/-- Toric brane operator `Z_i = X'_i ∏_{j < i} ŷ_j` associated to node `i`. -/
noncomputable def ZOp (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) : PSEnd :=
  XStdPrimeOp Q q i * (((List.finRange m).filter (· < i)).map fun j ↦ yOp q j).prod
lemma ZOp_def (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) :
    ZOp Q q i =
      XStdPrimeOp Q q i * (((List.finRange m).filter (· < i)).map fun j ↦ yOp q j).prod := by rfl

private def zWeight (Q : GeneralizedQuiver m) (i j : Fin m) : ℤ :=
  Q.arrows i j + if j < i then 1 else 0

private lemma ZOp_eq_zWeight (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) :
    ZOp Q q i = ((-(q : K)) ^ Q.arrows i i) •
      (xOp i * ((List.finRange m).map fun j ↦ yZPowOp q j (zWeight Q i j)).prod) := by
  rw [ZOp_def, XStdPrimeOp_def, smul_mul_assoc, mul_assoc, listProd_filter_yOp_eq,
    listProd_yZPowOp_mul q (List.finRange m) (fun j ↦ Q.arrows i j)]
  simp only [zWeight, decide_eq_true_eq]

/-- Action of `ZOp Q q i` on a basis monomial `monomial d c`. -/
@[simp] theorem ZOp_monomial (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) (d : Fin m →₀ ℕ)
    (c : K) :
    ZOp Q q i (monomial d c) = monomial (d + Finsupp.single i 1)
      ((-(q : K)) ^ Q.arrows i i *
        ((q ^ (2 * ∑ j : Fin m, (Q.arrows i j + if j < i then 1 else 0) * (d j : ℤ)) : Kˣ) : K) *
        c) := by
  rw [ZOp_eq_zWeight, LinearMap.smul_apply, mul_apply_eq_comp,
    listProd_finRange_yZPowOp_monomial, xOp_apply, X_def, monomial_mul_monomial, one_mul,
    add_comm (Finsupp.single i 1) d, ← map_smul, smul_eq_mul, mul_assoc]; rfl

/-- Coefficient formula for `ZOp Q q i f`. -/
theorem coeff_ZOp (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) (f : PS) (d : Fin m →₀ ℕ) :
    coeff d (ZOp Q q i f) =
      if Finsupp.single i 1 ≤ d then (-(q : K)) ^ Q.arrows i i *
        ((q ^ (2 * ∑ j : Fin m, (Q.arrows i j + if j < i then 1 else 0) *
          (((d - Finsupp.single i 1 : Fin m →₀ ℕ) j : ℕ) : ℤ)) : Kˣ) : K) *
        coeff (d - Finsupp.single i 1) f else 0 := by
  classical rw [ZOp_eq_zWeight, LinearMap.smul_apply, mul_apply_eq_comp, coeff_smul, coeff_xOp]
  split_ifs with h
  · rw [coeff_listProd_yZPowOp, ← List.sum_toFinset _ (List.nodup_finRange m),
      show (List.finRange m).toFinset = Finset.univ by ext j; simp, mul_assoc]; rfl
  · simp

/-- The prefix product `∏_{j < i} ŷ_j` commutes with `XStdPrimeOp Q q i`. -/
theorem ZOp_eq_prod_yOp_mul_XStdPrimeOp (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) :
    ZOp Q q i =
      (((List.finRange m).filter (· < i)).map fun j ↦ yOp q j).prod * XStdPrimeOp Q q i := by
  rw [ZOp_def, XStdPrimeOp_def, smul_mul_assoc, mul_smul_comm, listProd_filter_yOp_eq]; congr 1
  have hcomm := listProd_yZPowOp_mul_xOp_ite q (List.finRange m) (List.nodup_finRange m)
    (fun j ↦ if decide (j < i) then (1 : ℤ) else 0) i
  simp only [List.mem_finRange, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero,
    zpow_zero, Units.val_one, one_smul] at hcomm
  rw [← mul_assoc, hcomm, mul_assoc, mul_assoc (xOp i),
    listProd_yZPowOp_mul q (List.finRange m) (fun j ↦ Q.arrows i j),
    listProd_yZPowOp_mul q (List.finRange m) _ (fun j ↦ Q.arrows i j)]
  exact congrArg (xOp i * List.prod ·) (List.map_congr_left fun _ _ ↦ by rw [add_comm])

/-- Toric brane `q^2`-commutation relation `Z_j * Z_i = q^2 • (Z_i * Z_j)` for `i < j`. -/
theorem ZOp_mul_ZOp_of_lt {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric) (q : Kˣ)
    {i j : Fin m} (hij : i < j) :
    ZOp Q q j * ZOp Q q i = ((q : K) ^ 2) • (ZOp Q q i * ZOp Q q j) := by
  have hA := ((GeneralizedQuiver.isSymmetric_iff_arrows_isSymm Q).mp hSym).apply i j
  rw [ZOp_eq_zWeight, ZOp_eq_zWeight, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_smul, xOp_listProd_mul_xOp_listProd,
    xOp_listProd_mul_xOp_listProd, smul_smul, smul_smul, smul_smul,
    show zWeight Q j i = Q.arrows i j + 1 by simp [zWeight, hij, hA],
    show zWeight Q i j = Q.arrows i j by simp [zWeight, not_lt.mpr hij.le]]
  refine congrArg₂ (· • ·) ?_ (congrArg₂ (· * List.prod ·) (commute_xOp j i).eq
    (List.map_congr_left fun _ _ ↦ by rw [add_comm]))
  rw [show 2 * (Q.arrows i j + 1) = (2 : ℤ) + 2 * Q.arrows i j by ring, zpow_add, Units.val_mul,
    zpow_two, Units.val_mul, ← sq]; ring

/-- `ZOp Q q` forms a toric brane family with parameter `q` for any symmetric quiver `Q`. -/
theorem isToricBraneFamily_ZOp {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric) (q : Kˣ) :
    IsToricBraneFamily (q : K) (ZOp Q q) :=
  (isToricBraneFamily_iff _ _).mpr fun _ _ hij ↦ ZOp_mul_ZOp_of_lt hSym q hij

/-- Algebra homomorphism from `QuantumAffineSpace (toricBraneMatrix q m)` sending `gen i` to
`ZOp Q q i`. -/
noncomputable def toricBraneLift {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric) (q : Kˣ) :
    QuantumAffineSpace (toricBraneMatrix q m) →ₐ[K] PSEnd :=
  QuantumAffineSpace.lift (ZOp Q q) fun i j hij ↦ by
    rw [toricBraneMatrix_of_lt q hij]; exact ZOp_mul_ZOp_of_lt hSym q hij
lemma toricBraneLift_def {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric) (q : Kˣ) :
    toricBraneLift hSym q = QuantumAffineSpace.lift (ZOp Q q) (fun i j hij ↦ by
      rw [toricBraneMatrix_of_lt q hij]; exact ZOp_mul_ZOp_of_lt hSym q hij) := by rfl
@[simp] theorem toricBraneLift_gen {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric) (q : Kˣ)
    (i : Fin m) : toricBraneLift hSym q (QuantumAffineSpace.gen i) = ZOp Q q i :=
  QuantumAffineSpace.lift_gen _ _ i
@[simp] theorem toricBraneLift_basis {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric) (q : Kˣ)
    (d : Fin m → ℕ) :
    toricBraneLift hSym q (QuantumAffineSpace.basis d) = orderedMonomial (ZOp Q q) d := by
  rw [toricBraneLift_def, QuantumAffineSpace.lift_basis, orderedMonomial_def]

/-- Full skew-commutation law `Z_j * Z_i = q^{2 sgn(j - i)} • (Z_i * Z_j)` for all `i, j`. -/
theorem ZOp_mul_ZOp {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric) (q : Kˣ) (i j : Fin m) :
    ZOp Q q j * ZOp Q q i = toricBraneMatrix q m i j • (ZOp Q q i * ZOp Q q j) :=
  QuantumAffineSpace.lift_comm_of_isMultAntisymmetric (toricBraneMatrix_isMultAntisymmetric q m)
    (ZOp Q q)
    (fun _ _ hij ↦ by rw [toricBraneMatrix_of_lt q hij]; exact ZOp_mul_ZOp_of_lt hSym q hij) i j

end ToricBraneOperators

section ToricBraneNormalOrdering

/-- Total toric brane operator `Z = ∑_{i = 0}^{m - 1} Z_i`. -/
noncomputable def ZTotal (Q : GeneralizedQuiver m) (q : Kˣ) : PSEnd := ∑ i : Fin m, ZOp Q q i
lemma ZTotal_def (Q : GeneralizedQuiver m) (q : Kˣ) :
    ZTotal Q q = ∑ i : Fin m, ZOp Q q i := by rfl
@[simp] lemma ZTotal_apply (Q : GeneralizedQuiver m) (q : Kˣ) (f : PS) :
    ZTotal Q q f = ∑ i : Fin m, ZOp Q q i f := by rw [ZTotal_def, LinearMap.sum_apply]

/-- Noncommutative $q$-multinomial expansion of `ZTotal Q q ^ r` into ordered monomials. -/
theorem ZTotal_pow_eq_sum_qMultinomial {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric) (q : Kˣ)
    (r : ℕ) :
    ZTotal Q q ^ r =
      ∑ d ∈ degVectors m r, qMultinomial ((q : K) ^ 2) r d • orderedMonomial (ZOp Q q) d := by
  rw [ZTotal_def]; exact sum_pow_eq_sum_qMultinomial_mul_prod (isToricBraneFamily_ZOp hSym q) r

/-- Compatibility between `toricBraneLift` on `(∑ i, gen i)^r` and `ZTotal Q q ^ r`. -/
theorem toricBraneLift_sum_gen_pow {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric) (q : Kˣ)
    (r : ℕ) :
    toricBraneLift hSym q ((∑ i : Fin m,
        (QuantumAffineSpace.gen i : QuantumAffineSpace (toricBraneMatrix q m))) ^ r) =
      ZTotal Q q ^ r := by
  rw [map_pow, map_sum, ZTotal_def]
  exact congrArg (· ^ r) (Finset.sum_congr rfl fun i _ ↦ toricBraneLift_gen hSym q i)

/-- Normal ordering of `Z_0^{d_0} ⋯ Z_{m - 1}^{d_{m - 1}}` yields `(-q)^{d · N · d} x^d`. -/
theorem normalOrder_orderedMonomial_ZOp {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric) (q : Kˣ)
    (d : Fin m → ℕ) :
    normalOrder (orderedMonomial (ZOp Q q) d) = monomial (Finsupp.equivFunOnFinite.symm d)
      ((-(q : K)) ^ (∑ i : Fin m, ∑ j : Fin m, Q.arrows i j * (d i : ℤ) * (d j : ℤ))) := by
  classical
  have hA : Q.arrows.IsSymm := (GeneralizedQuiver.isSymmetric_iff_arrows_isSymm Q).mp hSym
  let W : Fin m → Fin m → ℤ := fun i j ↦ Q.arrows i j * (d i : ℤ) * (d j : ℤ)
  have hfs : ∀ (s : Finset (Fin m)) (j : Fin m),
      (∑ i ∈ s, Finsupp.single i (d i)) j = if j ∈ s then d j else 0 := fun s j ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finsupp.single_apply]
      split_ifs <;> simp_all
  have hstep : ∀ (l : List (Fin m)), l.Pairwise (· < ·) →
      (l.map fun i ↦ ZOp Q q i ^ d i).prod 1 = monomial (∑ i ∈ l.toFinset, Finsupp.single i (d i))
        ((-1 : K) ^ (∑ i ∈ l.toFinset, Q.arrows i i * (d i : ℤ)) *
          (q : K) ^ (∑ i ∈ l.toFinset, ∑ j ∈ l.toFinset, W i j)) := by
    intro l hl; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hl
      have hat : a ∉ t.toFinset := fun h ↦ lt_irrefl a (hl.1 a (List.mem_toFinset.mp h))
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hl.2, ZOp_eq_zWeight, smul_pow,
        xOp_mul_listProd_yZPowOp_pow q a (List.finRange m) (List.nodup_finRange m)
          (List.mem_finRange a),
        smul_smul, LinearMap.smul_apply, mul_apply_eq_comp, listProd_finRange_yZPowOp_monomial,
        xOp_pow_apply, X_pow_eq, monomial_mul_monomial, one_mul, ← map_smul, smul_eq_mul]
      have hsum_t : (∑ j : Fin m, zWeight Q a j * (d a : ℤ) *
          (((∑ i ∈ t.toFinset, Finsupp.single i (d i)) j : ℕ) : ℤ)) =
            ∑ j ∈ t.toFinset, W a j := by
        rw [← Finset.sum_subset (Finset.subset_univ t.toFinset) (fun j _ hj ↦ by simp [hfs, hj])]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have haj : a < j := hl.1 j (List.mem_toFinset.mp hj)
        simp [zWeight, not_lt.mpr haj.le, W, hfs, hj]
      have hQins : ∑ i ∈ insert a t.toFinset, ∑ j ∈ insert a t.toFinset, W i j =
          W a a + 2 * (∑ j ∈ t.toFinset, W a j) + ∑ i ∈ t.toFinset, ∑ j ∈ t.toFinset, W i j := by
        simp_rw [Finset.sum_insert hat, Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl fun j _ ↦ show W j a = W a j by
          simp only [W, hA.apply a j]; ring]; ring
      congr 1
      · rw [List.toFinset_cons, Finset.sum_insert hat]
      · rw [List.toFinset_cons, Finset.sum_insert hat, show zWeight Q a a = Q.arrows a a by
          simp [zWeight], hsum_t, hQins, zpow_add₀ (by norm_num : (-1 : K) ≠ 0),
          zpow_add₀ q.ne_zero, zpow_add₀ q.ne_zero, ← zpow_natCast ((-(q : K)) ^ Q.arrows a a),
          ← zpow_mul, show (-(q : K)) ^ (Q.arrows a a * (d a : ℤ)) =
            (-1 : K) ^ (Q.arrows a a * (d a : ℤ)) * (q : K) ^ (Q.arrows a a * (d a : ℤ)) by
            rw [← mul_zpow, neg_one_mul]]
        simp only [Units.val_zpow_eq_zpow_val]
        have hq_diag : (q : K) ^ (Q.arrows a a * (d a : ℤ)) *
            (q : K) ^ (Q.arrows a a * ((d a : ℤ) * ((d a : ℤ) - 1))) = (q : K) ^ W a a := by
          rw [← zpow_add₀ q.ne_zero]; congr 1; simp only [W]; ring
        rw [← hq_diag]; ring
  rw [normalOrder_apply, orderedMonomial_def, hstep _ (List.sortedLT_finRange m).pairwise,
    show (List.finRange m).toFinset = Finset.univ by ext i; simp,
    show (∑ i : Fin m, Finsupp.single i (d i)) = Finsupp.equivFunOnFinite.symm d by
      ext j; simp [hfs]]
  congr 1
  have hpar : (-1 : K) ^ (∑ i : Fin m, ∑ j : Fin m, Q.arrows i j * (d i : ℤ) * (d j : ℤ)) =
      (-1 : K) ^ (∑ i : Fin m, Q.arrows i i * (d i : ℤ)) :=
    neg_one_zpow_symm_quad (K := K) hA (Finsupp.equivFunOnFinite.symm d)
  rw [← hpar, ← mul_zpow, neg_one_mul]

/-- Normal-ordered degree-`r` toric brane series `: Z^r : = (ZTotal Q q ^ r) 1`. -/
noncomputable def tildePrSeries (Q : GeneralizedQuiver m) (q : Kˣ) (r : ℕ) : PS :=
  (ZTotal Q q ^ r) 1
lemma tildePrSeries_def (Q : GeneralizedQuiver m) (q : Kˣ) (r : ℕ) :
    tildePrSeries Q q r = (ZTotal Q q ^ r) 1 := by rfl
lemma tildePrSeries_eq_normalOrder (Q : GeneralizedQuiver m) (q : Kˣ) (r : ℕ) :
    tildePrSeries Q q r = normalOrder (ZTotal Q q ^ r) := by
  rw [tildePrSeries_def, normalOrder_apply]
@[simp] lemma tildePrSeries_zero (Q : GeneralizedQuiver m) (q : Kˣ) :
    tildePrSeries Q q 0 = 1 := by rw [tildePrSeries_def, pow_zero, one_apply_eq_self]

/-- Universal toric brane recursion `tildePrSeries Q q (r + 1) = Z (tildePrSeries Q q r)`. -/
theorem ZTotal_pow_recursion (Q : GeneralizedQuiver m) (q : Kˣ) (r : ℕ) :
    tildePrSeries Q q (r + 1) = ZTotal Q q (tildePrSeries Q q r) := by
  rw [tildePrSeries_def, tildePrSeries_def, pow_succ', mul_apply_eq_comp]

/-- Exact coefficient formula for `tildePrSeries Q q r`: `(q^2; q^2)_r * Q.unrefinedCoeff q d`
when `∑ i, d i = r` and `0` otherwise. -/
theorem coeff_tildePrSeries {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric)
    (hStd : Q.IsStandard) {q : Kˣ} (hq : IsQGeneric q) (r : ℕ) (d : Fin m →₀ ℕ) :
    coeff d (tildePrSeries Q q r) =
      if ∑ i : Fin m, d i = r then
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r * Q.unrefinedCoeff q d else 0 := by
  classical
  rw [tildePrSeries_def, ZTotal_pow_eq_sum_qMultinomial hSym q r, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, coeff_smul, ← normalOrder_apply,
    normalOrder_orderedMonomial_ZOp hSym q, coeff_monomial]
  by_cases hd : ∑ i : Fin m, d i = r
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h, Finset.sum_eq_single (fun i : Fin m ↦ d i)]
    · have heq : d = Finsupp.equivFunOnFinite.symm (fun i : Fin m ↦ d i) := by ext j; rfl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h,
        qMultinomial_sq_eq_qPochhammer_div_of_isQGeneric hq hd,
        Q.standardQuiver_unrefinedCoeff_eq_efimov hSym hStd hq d, div_eq_mul_inv,
        Finset.prod_inv_distrib]; ring
    · intro e _ hed
      have hne : d ≠ Finsupp.equivFunOnFinite.symm e := fun h ↦
        hed (funext fun j ↦ by simpa using (congrArg (fun u : Fin m →₀ ℕ ↦ u j) h).symm)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    · intro hnot; exact absurd (mem_degVectors.mpr hd) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    rw [mem_degVectors] at he
    have hne : d ≠ Finsupp.equivFunOnFinite.symm e := fun h ↦ hd <| by
      rw [← he]; exact Finset.sum_congr rfl fun j _ ↦ by
        simpa using congrArg (fun u : Fin m →₀ ℕ ↦ u j) h
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]

/-- Degree-`r` specialization of `coeff_tildePrSeries` when `∑ i, d i = r`. -/
theorem coeff_tildePrSeries_of_sum_eq {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric)
    (hStd : Q.IsStandard) {q : Kˣ} (hq : IsQGeneric q) {r : ℕ} {d : Fin m →₀ ℕ}
    (hd : ∑ i : Fin m, d i = r) :
    coeff d (tildePrSeries Q q r) =
      qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r * Q.unrefinedCoeff q d := by
  rw [coeff_tildePrSeries hSym hStd hq r d, ite_eq_left_iff.mpr fun h ↦ absurd hd h]

/-- Vanishing of `coeff_tildePrSeries` outside total degree `r`. -/
theorem coeff_tildePrSeries_of_sum_ne {Q : GeneralizedQuiver m} (hSym : Q.IsSymmetric)
    (hStd : Q.IsStandard) {q : Kˣ} (hq : IsQGeneric q) {r : ℕ} {d : Fin m →₀ ℕ}
    (hd : ∑ i : Fin m, d i ≠ r) : coeff d (tildePrSeries Q q r) = 0 := by
  rw [coeff_tildePrSeries hSym hStd hq r d, ite_eq_right_iff.mpr fun h ↦ absurd h hd]

/-- Normal ordering of `∑_{r ≥ 0} (q^2; q^2)_r⁻¹ Z^r` recovers every coefficient of `P_Q`. -/
theorem normalOrder_toricBrane_eq_partitionFunction {Q : GeneralizedQuiver m}
    (hSym : Q.IsSymmetric) (hStd : Q.IsStandard) {q : Kˣ} (hq : IsQGeneric q)
    (d : Fin m →₀ ℕ) :
    coeff d ((qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (∑ i : Fin m, d i))⁻¹ •
        tildePrSeries Q q (∑ i : Fin m, d i)) = Q.unrefinedCoeff q d := by
  rw [coeff_smul, coeff_tildePrSeries_of_sum_eq hSym hStd hq rfl,
    inv_mul_cancel_left₀ (qPochhammer_sq_ne_zero_of_isQGeneric hq (∑ i : Fin m, d i))]

end ToricBraneNormalOrdering

section ToricBraneQuantumCurve

/-- Overall quantum meridian operator `ŷ = ∏_{i = 0}^{m - 1} ŷ_i^{μ_i}`. -/
noncomputable def yTotalOp (Q : GeneralizedQuiver m) (q : Kˣ) : PSEnd :=
  ((List.finRange m).map fun i ↦ yZPowOp q i (Q.mult i : ℤ)).prod
lemma yTotalOp_def (Q : GeneralizedQuiver m) (q : Kˣ) :
    yTotalOp Q q = ((List.finRange m).map fun i ↦ yZPowOp q i (Q.mult i : ℤ)).prod := by rfl

/-- `yTotalOp Q q` scales the `d`-th coefficient by `q^{2 ∑_i μ_i d_i}`. -/
@[simp] theorem coeff_yTotalOp (Q : GeneralizedQuiver m) (q : Kˣ) (f : PS) (d : Fin m →₀ ℕ) :
    coeff d (yTotalOp Q q f) =
      ((q ^ (2 * ∑ i : Fin m, (Q.mult i : ℤ) * (d i : ℤ)) : Kˣ) : K) * coeff d f := by
  classical rw [yTotalOp_def, coeff_listProd_yZPowOp,
    ← List.sum_toFinset _ (List.nodup_finRange m),
    show (List.finRange m).toFinset = Finset.univ by ext i; simp]
@[simp] theorem yTotalOp_one (Q : GeneralizedQuiver m) (q : Kˣ) : yTotalOp Q q (1 : PS) = 1 := by
  classical ext d; simp only [coeff_yTotalOp, coeff_one]; split_ifs with h <;> simp [h]

/-- Commutation relation `ŷ * Z_i = q^{2 μ_i} • (Z_i * ŷ)` for arbitrary multiplicities. -/
theorem yTotalOp_mul_ZOp (Q : GeneralizedQuiver m) (q : Kˣ) (i : Fin m) :
    yTotalOp Q q * ZOp Q q i =
      ((q ^ (2 * (Q.mult i : ℕ)) : Kˣ) : K) • (ZOp Q q i * yTotalOp Q q) := by
  rw [yTotalOp_def, ZOp_eq_zWeight, mul_smul_comm, smul_mul_assoc, smul_smul]
  have hcomm := listProd_yZPowOp_mul_xOp_ite q (List.finRange m) (List.nodup_finRange m)
    (fun k ↦ (Q.mult k : ℤ)) i
  simp only [List.mem_finRange, ↓reduceIte] at hcomm
  rw [← mul_assoc, hcomm, smul_mul_assoc, smul_smul, mul_assoc (xOp i), mul_assoc (xOp i),
    listProd_yZPowOp_mul q (List.finRange m) (fun k ↦ (Q.mult k : ℤ)),
    listProd_yZPowOp_mul q (List.finRange m) _ (fun k ↦ (Q.mult k : ℤ))]
  refine congrArg₂ (· • ·) ?_ (congrArg (xOp i * List.prod ·)
    (List.map_congr_left fun _ _ ↦ by rw [add_comm]))
  rw [← zpow_natCast q (2 * (Q.mult i : ℕ)), Nat.cast_mul, Nat.cast_ofNat, mul_comm]

/-- For a standard quiver (`μ_i = 1`), `ŷ * Z_i = q^2 • (Z_i * ŷ)`. -/
theorem yTotalOp_mul_ZOp_of_isStandard {Q : GeneralizedQuiver m} (hStd : Q.IsStandard) (q : Kˣ)
    (i : Fin m) : yTotalOp Q q * ZOp Q q i = ((q : K) ^ 2) • (ZOp Q q i * yTotalOp Q q) := by
  rw [yTotalOp_mul_ZOp, Q.isStandard_def.mp hStd i, PNat.val_ofNat, mul_one,
    Units.val_pow_eq_pow_val]

/-- For a standard quiver (`μ_i = 1`), `ŷ * Z = q^2 • (Z * ŷ)`. -/
theorem yTotalOp_mul_ZTotal {Q : GeneralizedQuiver m} (hStd : Q.IsStandard) (q : Kˣ) :
    yTotalOp Q q * ZTotal Q q = ((q : K) ^ 2) • (ZTotal Q q * yTotalOp Q q) := by
  rw [ZTotal_def, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ yTotalOp_mul_ZOp_of_isStandard hStd q i

/-- Universal toric brane quantum curve operator `1 - ŷ - Z`. -/
noncomputable def toricBraneCurveOp (Q : GeneralizedQuiver m) (q : Kˣ) : PSEnd :=
  1 - yTotalOp Q q - ZTotal Q q
lemma toricBraneCurveOp_def (Q : GeneralizedQuiver m) (q : Kˣ) :
    toricBraneCurveOp Q q = 1 - yTotalOp Q q - ZTotal Q q := by rfl
@[simp] lemma toricBraneCurveOp_apply (Q : GeneralizedQuiver m) (q : Kˣ) (f : PS) :
    toricBraneCurveOp Q q f = f - yTotalOp Q q f - ZTotal Q q f := by
  rw [toricBraneCurveOp_def, LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self]

private lemma coeff_ZTotal_congr_of_sum_eq (Q : GeneralizedQuiver m) (q : Kˣ) (f g : PS)
    {r : ℕ} {d : Fin m →₀ ℕ} (hd : ∑ j : Fin m, d j = r + 1)
    (hfg : ∀ e : Fin m →₀ ℕ, ∑ j : Fin m, e j = r → coeff e f = coeff e g) :
    coeff d (ZTotal Q q f) = coeff d (ZTotal Q q g) := by
  rw [ZTotal_apply, ZTotal_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_ZOp, coeff_ZOp]; split_ifs with hle
  · have hadd : (∑ j : Fin m, (d - Finsupp.single i 1 : Fin m →₀ ℕ) j) +
        ∑ j : Fin m, (Finsupp.single i 1 : Fin m →₀ ℕ) j = ∑ j : Fin m, d j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        simpa using congrArg (fun u : Fin m →₀ ℕ ↦ u j) (tsub_add_cancel_of_le hle)
    have hsingle : ∑ j : Fin m, (Finsupp.single i 1 : Fin m →₀ ℕ) j = 1 := by simp
    exact congrArg (_ * ·) (hfg _ (by omega))
  · rfl

/-- Universal toric brane quantum curve equation: for any symmetric standard quiver `Q` and
generic `q`, `(1 - ŷ - Z) P_Q(x; q) = 0`. -/
theorem toricBraneCurveOp_apply_partitionFunction {Q : GeneralizedQuiver m}
    (hSym : Q.IsSymmetric) (hStd : Q.IsStandard) {q : Kˣ} (hq : IsQGeneric q) :
    toricBraneCurveOp Q q (Q.partitionFunction q) = 0 := by
  ext d
  rw [map_zero, toricBraneCurveOp_apply, map_sub, map_sub, coeff_yTotalOp,
    GeneralizedQuiver.coeff_partitionFunction,
    show ∑ i : Fin m, (Q.mult i : ℤ) * (d i : ℤ) = ((∑ i : Fin m, d i : ℕ) : ℤ) by
      push_cast; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Q.isStandard_def.mp hStd i, PNat.val_ofNat, Nat.cast_one, one_mul]]
  cases hr : ∑ i : Fin m, d i with
  | zero =>
    have hd0 : ∀ i : Fin m, d i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
      (hr ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have hZ0 : coeff d (ZTotal Q q (Q.partitionFunction q)) = 0 := by
      rw [ZTotal_apply, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [coeff_ZOp]; exact ite_eq_right_iff.mpr fun h ↦ by
        have := Finsupp.single_le_iff.mp h; have := hd0 i; omega
    rw [hZ0]; simp
  | succ r =>
    have hZ : coeff d (ZTotal Q q (Q.partitionFunction q)) =
        (1 - (q : K) ^ (2 * (r + 1))) * Q.unrefinedCoeff q d := by
      rw [coeff_ZTotal_congr_of_sum_eq Q q (Q.partitionFunction q)
          ((qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r)⁻¹ • tildePrSeries Q q r) hr fun e he ↦ by
            rw [GeneralizedQuiver.coeff_partitionFunction,
              ← normalOrder_toricBrane_eq_partitionFunction hSym hStd hq e, he],
        LinearMap.map_smul, coeff_smul, ← ZTotal_pow_recursion,
        coeff_tildePrSeries_of_sum_eq hSym hStd hq hr, qPochhammer_succ_right, ← mul_assoc,
        inv_mul_cancel_left₀ (qPochhammer_sq_ne_zero_of_isQGeneric hq r), ← pow_mul, ← pow_add,
        show 2 + 2 * r = 2 * (r + 1) by ring]
    rw [hZ, ← zpow_natCast (q : K) (2 * (r + 1)), ← Units.val_zpow_eq_zpow_val]; push_cast; ring

/-- Explicit operator-difference form `(1 - ŷ - Z) P_Q(x; q) = 0`. -/
theorem one_sub_yTotalOp_sub_ZTotal_apply_partitionFunction {Q : GeneralizedQuiver m}
    (hSym : Q.IsSymmetric) (hStd : Q.IsStandard) {q : Kˣ} (hq : IsQGeneric q) :
    (1 - yTotalOp Q q - ZTotal Q q) (Q.partitionFunction q) = 0 := by
  rw [← toricBraneCurveOp_def]; exact toricBraneCurveOp_apply_partitionFunction hSym hStd hq

/-- Generalized multiplicity filtration `Z^{(n)} = ∑_{μ_i ≥ n} Z_i`. -/
noncomputable def ZFiltered (Q : GeneralizedQuiver m) (q : Kˣ) (n : ℕ) : PSEnd :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ n ≤ (Q.mult i : ℕ)), ZOp Q q i
lemma ZFiltered_def (Q : GeneralizedQuiver m) (q : Kˣ) (n : ℕ) :
    ZFiltered Q q n = ∑ i ∈ Finset.univ.filter (fun i ↦ n ≤ (Q.mult i : ℕ)), ZOp Q q i := by rfl

/-- `Z^{(0)} = Z`, since every node satisfies `0 ≤ μ_i`. -/
@[simp] theorem ZFiltered_zero_eq_ZTotal (Q : GeneralizedQuiver m) (q : Kˣ) :
    ZFiltered Q q 0 = ZTotal Q q := by simp [ZFiltered_def, ZTotal_def]

/-- `Z^{(1)} = Z`, since every node has positive multiplicity `1 ≤ μ_i`. -/
@[simp] theorem ZFiltered_one_eq_ZTotal (Q : GeneralizedQuiver m) (q : Kˣ) :
    ZFiltered Q q 1 = ZTotal Q q := by
  rw [ZFiltered_def, ZTotal_def,
    show Finset.univ.filter (fun i : Fin m ↦ 1 ≤ (Q.mult i : ℕ)) = Finset.univ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.succ_le_of_lt (Q.mult i).pos]

/-- Equality `Z^{(0)} = Z^{(1)}` of the first two filtration pieces. -/
theorem ZFiltered_zero_eq_one (Q : GeneralizedQuiver m) (q : Kˣ) :
    ZFiltered Q q 0 = ZFiltered Q q 1 := by rw [ZFiltered_zero_eq_ZTotal, ZFiltered_one_eq_ZTotal]

/-- `Z^{(n)} = 0` whenever `n` exceeds every multiplicity `μ_i`. -/
theorem ZFiltered_eq_zero_of_forall_lt (Q : GeneralizedQuiver m) (q : Kˣ) {n : ℕ}
    (hn : ∀ i : Fin m, (Q.mult i : ℕ) < n) : ZFiltered Q q n = 0 := by
  rw [ZFiltered_def]
  exact Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_filter.mp hi).2 (not_le.mpr (hn i))

/-- For a standard quiver (`μ_i = 1`), `Z^{(n)} = 0` for all `n ≥ 2`. -/
theorem ZFiltered_of_isStandard_of_two_le {Q : GeneralizedQuiver m} (hStd : Q.IsStandard)
    (q : Kˣ) {n : ℕ} (hn : 2 ≤ n) : ZFiltered Q q n = 0 :=
  ZFiltered_eq_zero_of_forall_lt Q q fun i ↦ by
    rw [Q.isStandard_def.mp hStd i, PNat.val_ofNat]; omega

/-- Geometric telescoping identity expressing `∑_i q^{2 μ_i} • Z_i` in terms of `Z^{(0)}` and
`Z^{(k + 1)}` for any upper bound `N` on node multiplicities. -/
theorem ZFiltered_telescoping_sum (Q : GeneralizedQuiver m) (q : Kˣ) {N : ℕ}
    (hN : ∀ i : Fin m, (Q.mult i : ℕ) ≤ N) :
    ZFiltered Q q 0 +
        ∑ k ∈ Finset.range N, (((q : K) ^ 2 - 1) * (q : K) ^ (2 * k)) • ZFiltered Q q (k + 1) =
      ∑ i : Fin m, ((q : K) ^ (2 * (Q.mult i : ℕ))) • ZOp Q q i := by
  rw [ZFiltered_zero_eq_ZTotal, ZTotal_def]
  have hexpand : ∑ k ∈ Finset.range N,
      (((q : K) ^ 2 - 1) * (q : K) ^ (2 * k)) • ZFiltered Q q (k + 1) =
        ∑ i : Fin m, (∑ k ∈ (Finset.range N).filter (fun k ↦ k + 1 ≤ (Q.mult i : ℕ)),
          ((q : K) ^ 2 - 1) * (q : K) ^ (2 * k)) • ZOp Q q i := by
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [ZFiltered_def, Finset.smul_sum, Finset.sum_filter],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  rw [hexpand, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfil : (Finset.range N).filter (fun k ↦ k + 1 ≤ (Q.mult i : ℕ)) =
      Finset.range (Q.mult i : ℕ) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; have := hN i; omega
  have hcomb : ZOp Q q i + (∑ k ∈ Finset.range (Q.mult i : ℕ),
      ((q : K) ^ 2 - 1) * (q : K) ^ (2 * k)) • ZOp Q q i =
      (1 + ∑ k ∈ Finset.range (Q.mult i : ℕ), ((q : K) ^ 2 - 1) * (q : K) ^ (2 * k)) •
        ZOp Q q i := by rw [add_smul, one_smul]
  rw [hfil, hcomb]; congr 1
  have hgeom : ∑ k ∈ Finset.range (Q.mult i : ℕ), ((q : K) ^ 2 - 1) * (q : K) ^ (2 * k) =
      (q : K) ^ (2 * (Q.mult i : ℕ)) - 1 := by
    calc
      ∑ k ∈ Finset.range (Q.mult i : ℕ), ((q : K) ^ 2 - 1) * (q : K) ^ (2 * k)
          = (∑ k ∈ Finset.range (Q.mult i : ℕ), ((q : K) ^ 2) ^ k) * ((q : K) ^ 2 - 1) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul]; ring
      _ = ((q : K) ^ 2) ^ (Q.mult i : ℕ) - 1 := geom_sum_mul ((q : K) ^ 2) (Q.mult i : ℕ)
      _ = (q : K) ^ (2 * (Q.mult i : ℕ)) - 1 := by rw [← pow_mul]
  rw [hgeom]; ring

end ToricBraneQuantumCurve

section TrefoilWitness

/-- Non-vacuous instantiation on the `3`-node trefoil quiver `C = !![0,1,1; 1,2,2; 1,2,3]` over
`ℚ` at `q = 2`: verifies symmetry, `IsStandard`, `IsQGeneric`, non-vanishing of `P_Q`, strict
noncommutativity `Z_1 * Z_0 ≠ Z_0 * Z_1`, and `(1 - ŷ - Z) P_Q = 0`. -/
theorem toricBrane_trefoil_witness :
    let Q := GeneralizedQuiver.ofMatrix (Matrix.of ![![0, 1, 1], ![1, 2, 2], ![1, 2, 3]])
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    Q.IsSymmetric ∧ Q.IsStandard ∧ IsQGeneric q ∧ Q.partitionFunction q ≠ 0 ∧
      ZOp Q q 1 * ZOp Q q 0 ≠ ZOp Q q 0 * ZOp Q q 1 ∧
      (1 - yTotalOp Q q - ZTotal Q q) (Q.partitionFunction q) = 0 := by
  intro Q q
  have hSym : Q.IsSymmetric := by
    rw [GeneralizedQuiver.isSymmetric_iff_arrows_isSymm]
    simp only [Q, GeneralizedQuiver.ofMatrix_arrows]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hStd : Q.IsStandard := GeneralizedQuiver.isStandard_ofMatrix _
  have hq : IsQGeneric q := (isQGeneric_iff _).mpr fun k hk ↦ by
    simp only [q, Units.val_mk0]
    have hge : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ne_of_gt (by linarith [show (2 : ℚ) ^ 2 = 4 by norm_num])
  have hPne : Q.partitionFunction q ≠ 0 := fun h0 ↦ by
    have hc := congrArg MvPowerSeries.constantCoeff h0; simp at hc
  have hZne : ZOp Q q 1 * ZOp Q q 0 ≠ ZOp Q q 0 * ZOp Q q 1 := fun heq ↦ by
    have hcomm := ZOp_mul_ZOp_of_lt hSym q (by decide : (0 : Fin 3) < 1)
    rw [heq] at hcomm
    let d11 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have happ := congrArg (fun T : Module.End ℚ (MvPowerSeries (Fin 3) ℚ) ↦ coeff d11 (T 1)) hcomm
    have hord : (ZOp Q q 0 * ZOp Q q 1) 1 =
        normalOrder (orderedMonomial (ZOp Q q) ![1, 1, 0]) := by
      rw [normalOrder_apply, orderedMonomial_def, show List.finRange 3 = [0, 1, 2] by decide]
      simp
    have heq_d : Finsupp.equivFunOnFinite.symm (![1, 1, 0] : Fin 3 → ℕ) = d11 := by
      ext j; fin_cases j <;> simp [d11]
    rw [LinearMap.smul_apply, coeff_smul, hord, normalOrder_orderedMonomial_ZOp hSym q, heq_d,
      coeff_monomial_same] at happ
    have hpow : (-(q : ℚ)) ^
        (∑ i : Fin 3, ∑ j : Fin 3, Q.arrows i j * ((![1, 1, 0] : Fin 3 → ℕ) i : ℤ) *
          ((![1, 1, 0] : Fin 3 → ℕ) j : ℤ)) ≠ 0 := zpow_ne_zero _ (by simp [q])
    have hq2 : (q : ℚ) ^ 2 = 4 := by norm_num [q]
    rw [hq2] at happ; exact hpow (by linarith)
  exact ⟨hSym, hStd, hq, hPne, hZne,
    one_sub_yTotalOp_sub_ZTotal_apply_partitionFunction hSym hStd hq⟩

end TrefoilWitness

end Papers.arxiv_2108_12645
