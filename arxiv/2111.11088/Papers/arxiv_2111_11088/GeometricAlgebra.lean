module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaroslav Hrdina, Ales Navrat, Petr Vasik,
   Lenka Zalabova, "Note on geometric algebras and control problems with SO(3)-symmetries",
   arXiv:2111.11088, https://arxiv.org/abs/2111.11088. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic

/-!
# Euclidean Geometric Algebras, Duality, Reflections, and Unit-Vector Rotors

This module formalizes Section 3 (Subsections 3.1–3.3) of Hrdina, Návrat, Vašík, and Zalabová,
*A note on geometric algebras and control problems with SO(3)-symmetries* (`arXiv:2111.11088v2`):

- The real Euclidean geometric algebra $\mathbb{G}_m = \mathrm{Cl}(\mathbb{R}^m, Q_m)$ built on
  `TauCeti.realCliffordForm m 0`, with orthonormal basis generators $e_i$, geometric product
  $u v = u \cdot v + u \wedge v$, left contraction, reversion, and outer product null spaces
  $NO(A) = \{v \in \mathbb{R}^m : v \wedge A = 0\}$.
- Pseudoscalar duality $A^* = A I_m$, the OPNS/IPNS equivalence
  $x \wedge A = 0 \iff x \cdot A^* = 0$, and the $\mathbb{G}_3$ vector cross-product identity
  $u \times v = -(u \wedge v) I_3$.
- Orthogonal reflections $x \mapsto -n x n$ for unit vectors $n^2 = 1$ and the explicit minimal
  rotor $R_{xy} = \widehat{1 + yx} \in \mathrm{Spin}(Q_m)$ mapping a unit vector $x$ to a
  non-antipodal unit vector $y$ in the plane $x \wedge y$ while fixing $(x \wedge y)^*$.

## Main declarations
- `euclideanForm`, `GeometricAlgebra`, `stdVec`, `eVec`, `wedge2`:
  the Euclidean quadratic form $Q_m$, geometric algebra $\mathbb{G}_m$, standard basis, and
  bivector wedge product.
- `ι_mul_ι_eq_dot_add_wedge2`, `leftContract`, `leftContract_wedge2`:
  geometric product decomposition $uv = u \cdot v + u \wedge v$ and left contraction.
- `opns`, `pseudoscalar`, `pseudoscalarDual`, `mem_opns_iff_leftContract_dual_eq_zero`:
  outer product null space, pseudoscalar duality $A^* = A I_m$, and OPNS/IPNS equivalence.
- `crossProduct_eq_neg_dual_wedge2`:
  representation of the $\mathbb{R}^3$ cross product as $-(u \wedge v) I_3$ in $\mathbb{G}_3$.
- `rotorBetweenUnits`, `rotorBetweenUnits_mem_spinGroup`, `spinRotorBetweenUnits`,
  `spinVectorAction_spinRotorBetweenUnits_left`, `spinVectorAction_spinRotorBetweenUnits_of_ortho`:
  the minimal rotor $R_{xy} = \widehat{1 + yx} \in \mathrm{Spin}(Q_m)$ sending unit vector $x$ to
  $y$ and fixing vectors orthogonal to both $x$ and $y$ (Lemma `\label{rot2}`).

## Source correspondence
- `arxiv_version.tex`:
  - Section 3.1: `euclideanForm`, `GeometricAlgebra`, `ι_mul_ι_eq_dot_add_wedge2`,
    `leftContract`, `leftContract_wedge2`.
  - Section 3.2: `\label{NO}` (`opns`), `pseudoscalar`, `pseudoscalarDual`,
    `mem_opns_iff_leftContract_dual_eq_zero`, `\label{we-cr}` (`crossProduct_eq_neg_dual_wedge2`).
  - Section 3.3: `ι_reflectVec_of_unit`, `\label{rot2}` (`rotorBetweenUnits`,
    `rotorBetweenUnits_mem_spinGroup`, `spinVectorAction_spinRotorBetweenUnits_left`,
    `spinVectorAction_spinRotorBetweenUnits_of_ortho`).
-/

public section

namespace Papers.arxiv_2111_11088

open CliffordAlgebra
open scoped Matrix

/-! ### 1. Euclidean Quadratic Form and Geometric Algebra $\mathbb{G}_m$ -/

/-- The positive-definite Euclidean quadratic form $Q_m(v) = \sum_{i=0}^{m-1} v_i^2$ on
`Fin m → ℝ` (signature `(m, 0)`). -/
@[expose] def euclideanForm (m : ℕ) : QuadraticForm ℝ (Fin m → ℝ) :=
  TauCeti.realCliffordForm m 0

/-- The real Euclidean geometric algebra $\mathbb{G}_m = \mathrm{Cl}(\mathbb{R}^m, Q_m)$ with
positive-definite generators $e_i^2 = 1$. -/
abbrev GeometricAlgebra (m : ℕ) : Type :=
  CliffordAlgebra (euclideanForm m)

/-- Definitional unfolding of `euclideanForm`. -/
theorem euclideanForm_def (m : ℕ) :
    euclideanForm m = TauCeti.realCliffordForm m 0 := by rfl

/-- Evaluation of `euclideanForm m` as the standard sum of squares $\sum_{i=0}^{m-1} v_i^2$. -/
@[simp]
theorem euclideanForm_apply (m : ℕ) (v : Fin m → ℝ) :
    euclideanForm m v = ∑ i : Fin m, (v i) ^ 2 := by
  simp [euclideanForm, TauCeti.realCliffordForm_zero_eq_weightedSumSquares_one,
    QuadraticMap.weightedSumSquares_apply, sq]

/-- `euclideanForm m` vanishes if and only if the vector is zero. -/
theorem euclideanForm_eq_zero_iff {m : ℕ} {v : Fin m → ℝ} :
    euclideanForm m v = 0 ↔ v = 0 := by
  rw [euclideanForm_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (v i)]
  simp [funext_iff]

/-- `euclideanForm m` is always nonnegative. -/
theorem euclideanForm_nonneg (m : ℕ) (v : Fin m → ℝ) :
    0 ≤ euclideanForm m v := by
  rw [euclideanForm_apply]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)

/-- Self-dot product equals the Euclidean quadratic form. -/
theorem dotProduct_self_eq_euclideanForm {m : ℕ} (v : Fin m → ℝ) :
    v ⬝ᵥ v = euclideanForm m v := by
  rw [dotProduct, euclideanForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Polarization of `euclideanForm m` is `2 * (u ⬝ᵥ v)`. -/
@[simp]
theorem euclideanForm_polar (m : ℕ) (u v : Fin m → ℝ) :
    QuadraticMap.polar (euclideanForm m) u v = 2 * (u ⬝ᵥ v) := by
  simp only [QuadraticMap.polar, euclideanForm_apply, dotProduct, ← Finset.sum_sub_distrib,
    Pi.add_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Orthogonality for `euclideanForm m` is equivalent to vanishing Euclidean dot product. -/
theorem euclideanForm_isOrtho_iff {m : ℕ} {u v : Fin m → ℝ} :
    (euclideanForm m).IsOrtho u v ↔ u ⬝ᵥ v = 0 := by
  rw [QuadraticMap.isOrtho_def, euclideanForm_apply, euclideanForm_apply, euclideanForm_apply,
    dotProduct]
  simp only [Pi.add_apply]
  have hsum :
      ∑ i : Fin m, (u i + v i) ^ 2 - ∑ i : Fin m, (u i) ^ 2 - ∑ i : Fin m, (v i) ^ 2 =
        2 * ∑ i : Fin m, u i * v i := by
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- The `i`-th standard Euclidean basis vector $e_i \in \mathbb{R}^m$. -/
def stdVec (m : ℕ) (i : Fin m) : Fin m → ℝ :=
  Pi.single i 1

/-- Definitional unfolding of `stdVec`. -/
theorem stdVec_def (m : ℕ) (i : Fin m) : stdVec m i = Pi.single i 1 := by rfl

/-- Coordinate evaluation of `stdVec m i`. -/
@[simp]
theorem stdVec_apply (m : ℕ) (i j : Fin m) :
    stdVec m i j = if j = i then 1 else 0 := by
  rw [stdVec_def, Pi.single_apply]

/-- Inner product with `stdVec m i` on the right extracts the `i`-th coordinate. -/
@[simp]
theorem dotProduct_stdVec_right {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    v ⬝ᵥ stdVec m i = v i := by
  rw [stdVec_def]
  simp [dotProduct, Pi.single_apply]

/-- Inner product with `stdVec m i` on the left extracts the `i`-th coordinate. -/
@[simp]
theorem dotProduct_stdVec_left {m : ℕ} (i : Fin m) (v : Fin m → ℝ) :
    stdVec m i ⬝ᵥ v = v i := by
  rw [dotProduct_comm, dotProduct_stdVec_right]

/-- Any vector expands in the standard basis `stdVec m`. -/
theorem eq_sum_smul_stdVec {m : ℕ} (v : Fin m → ℝ) :
    v = ∑ i : Fin m, v i • stdVec m i := by
  ext j
  simp

/-- The `i`-th standard basis vector `stdVec m i` has unit norm under `euclideanForm m`. -/
theorem euclideanForm_stdVec (m : ℕ) (i : Fin m) :
    euclideanForm m (stdVec m i) = 1 := by
  rw [stdVec_def]
  simp [Pi.single_apply]

/-- Distinct standard basis vectors are orthogonal under `euclideanForm m`. -/
theorem isOrtho_stdVec {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (euclideanForm m).IsOrtho (stdVec m i) (stdVec m j) := by
  rw [euclideanForm_isOrtho_iff, dotProduct_stdVec_left, stdVec_apply, ite_eq_right_iff]
  exact fun h ↦ absurd h hij

/-- The `i`-th generating basis vector $\iota(e_i)$ inside $\mathbb{G}_m$. -/
noncomputable def eVec (m : ℕ) (i : Fin m) : GeometricAlgebra m :=
  ι (euclideanForm m) (stdVec m i)

/-- Definitional unfolding of `eVec`. -/
theorem eVec_def (m : ℕ) (i : Fin m) : eVec m i = ι (euclideanForm m) (stdVec m i) := by rfl

/-- Every standard generator in $\mathbb{G}_m$ squares to $1$: $e_i^2 = 1$. -/
@[simp]
theorem eVec_mul_self (m : ℕ) (i : Fin m) :
    eVec m i * eVec m i = 1 := by
  rw [eVec_def, ι_sq_scalar, euclideanForm_stdVec, map_one]

/-- Distinct standard generators anticommute in $\mathbb{G}_m$: $e_i e_j = -e_j e_i$. -/
theorem eVec_mul_eVec_of_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    eVec m i * eVec m j = -(eVec m j * eVec m i) := by
  rw [eVec_def, eVec_def]
  exact ι_mul_ι_comm_of_isOrtho (isOrtho_stdVec hij)

/-- The bivector outer product $u \wedge v = \frac{1}{2}(\iota u\,\iota v - \iota v\,\iota u)$
of two vectors in $\mathbb{G}_m$. -/
noncomputable def wedge2 {m : ℕ} (u v : Fin m → ℝ) : GeometricAlgebra m :=
  CliffordAlgebra.bivector (euclideanForm m) u v

/-- Definitional unfolding of `wedge2`. -/
theorem wedge2_def {m : ℕ} (u v : Fin m → ℝ) :
    wedge2 u v = CliffordAlgebra.bivector (euclideanForm m) u v := by rfl

/-- **Geometric product decomposition for vectors** (Section 3.1):
$\iota u \cdot \iota v = u \cdot v + u \wedge v$. -/
theorem ι_mul_ι_eq_dot_add_wedge2 {m : ℕ} (u v : Fin m → ℝ) :
    ι (euclideanForm m) u * ι (euclideanForm m) v =
      algebraMap ℝ (GeometricAlgebra m) (u ⬝ᵥ v) + wedge2 u v := by
  rw [CliffordAlgebra.ι_mul_ι_eq_bivector_add, euclideanForm_polar, wedge2, add_comm]
  congr 1
  rw [Algebra.smul_def, ← map_mul]
  congr 1
  have h2 : (⅟ (2 : ℝ)) * 2 = 1 := invOf_mul_self (2 : ℝ)
  linear_combination (u ⬝ᵥ v) * h2

/-- Skew-symmetry of the vector wedge product $u \wedge v = -(v \wedge u)$. -/
theorem wedge2_swap {m : ℕ} (u v : Fin m → ℝ) :
    wedge2 u v = -wedge2 v u := by
  simp only [wedge2, CliffordAlgebra.bivector_def, ← smul_neg, neg_sub]

/-- Self-wedge product of a vector vanishes: $u \wedge u = 0$. -/
@[simp]
theorem wedge2_self {m : ℕ} (u : Fin m → ℝ) :
    wedge2 u u = 0 := by
  simp [wedge2]

/-- For orthogonal vectors, $u \wedge v = \iota u \cdot \iota v$. -/
theorem wedge2_of_isOrtho {m : ℕ} {u v : Fin m → ℝ}
    (h : (euclideanForm m).IsOrtho u v) :
    wedge2 u v = ι (euclideanForm m) u * ι (euclideanForm m) v :=
  CliffordAlgebra.bivector_eq_ι_mul_ι_of_isOrtho (Q := euclideanForm m) h

/-- The Euclidean dual covector $v^\flat \in (\mathbb{R}^m)^*$ associated to
$v \in \mathbb{R}^m$. -/
def euclidCovector {m : ℕ} (v : Fin m → ℝ) : Module.Dual ℝ (Fin m → ℝ) where
  toFun u := v ⬝ᵥ u
  map_add' u w := by simp [dotProduct_add]
  map_smul' c u := by simp [dotProduct_smul]

/-- Evaluation of `euclidCovector v` on `u` is `v ⬝ᵥ u`. -/
@[simp]
theorem euclidCovector_apply {m : ℕ} (v u : Fin m → ℝ) :
    euclidCovector v u = v ⬝ᵥ u := by rfl

/-- Left contraction $v \cdot A$ of a vector $v \in \mathbb{R}^m$ on a multivector
$A \in \mathbb{G}_m$ (Section 3.1). -/
def leftContract {m : ℕ} (v : Fin m → ℝ) (A : GeometricAlgebra m) :
    GeometricAlgebra m :=
  CliffordAlgebra.contractLeft (euclidCovector v) A

/-- Definitional unfolding of `leftContract`. -/
theorem leftContract_def {m : ℕ} (v : Fin m → ℝ) (A : GeometricAlgebra m) :
    leftContract v A = CliffordAlgebra.contractLeft (euclidCovector v) A := by rfl

/-- Additivity of `leftContract` in the multivector argument. -/
@[simp]
theorem leftContract_add {m : ℕ} (v : Fin m → ℝ) (A B : GeometricAlgebra m) :
    leftContract v (A + B) = leftContract v A + leftContract v B :=
  map_add _ A B

/-- Scalar linearity of `leftContract` in the multivector argument. -/
@[simp]
theorem leftContract_smul {m : ℕ} (v : Fin m → ℝ) (c : ℝ) (A : GeometricAlgebra m) :
    leftContract v (c • A) = c • leftContract v A :=
  map_smul _ c A

/-- Left contraction on a vector equals the scalar product $v \cdot u$. -/
@[simp]
theorem leftContract_ι {m : ℕ} (v u : Fin m → ℝ) :
    leftContract v (ι (euclideanForm m) u) =
      algebraMap ℝ (GeometricAlgebra m) (v ⬝ᵥ u) := by
  rw [leftContract_def, CliffordAlgebra.contractLeft_ι, euclidCovector_apply]

/-- Left contraction on a bivector $u \wedge w$ satisfies
$v \cdot (u \wedge w) = (v \cdot u)\,\iota w - (v \cdot w)\,\iota u$. -/
theorem leftContract_wedge2 {m : ℕ} (v u w : Fin m → ℝ) :
    leftContract v (wedge2 u w) =
      (v ⬝ᵥ u) • ι (euclideanForm m) w - (v ⬝ᵥ w) • ι (euclideanForm m) u := by
  have hprod : leftContract v (ι (euclideanForm m) u * ι (euclideanForm m) w) =
      (v ⬝ᵥ u) • ι (euclideanForm m) w - (v ⬝ᵥ w) • ι (euclideanForm m) u := by
    rw [leftContract_def, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι,
      ← Algebra.commutes ((euclidCovector v) w) (ι (euclideanForm m) u), ← Algebra.smul_def,
      euclidCovector_apply, euclidCovector_apply]
  have hdecomp := congrArg (leftContract v) (ι_mul_ι_eq_dot_add_wedge2 u w)
  rw [hprod, leftContract_def, map_add, CliffordAlgebra.contractLeft_algebraMap,
    zero_add] at hdecomp
  exact hdecomp.symm

/-! ### 2. Outer Product Null Space, Pseudoscalar Duality, and $\mathbb{G}_3$ Cross Product -/

/-- The **outer product null space** $NO(A) = \{x \in \mathbb{R}^m : x \wedge A = 0\}$ of a
multivector $A \in \mathbb{G}_m$ (Section 3.2, eq. `\label{NO}`), evaluated via the exterior-algebra
identification `CliffordAlgebra.equivExterior`. -/
noncomputable def opns {m : ℕ} (A : GeometricAlgebra m) : Submodule ℝ (Fin m → ℝ) where
  carrier := {x | ExteriorAlgebra.ι ℝ x * equivExterior (euclideanForm m) A = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add, add_mul] at hx hy ⊢
    rw [hx, hy, add_zero]
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, map_smul, smul_mul_assoc] at hx ⊢
    rw [hx, smul_zero]

/-- Membership criterion for `opns`: $x \in NO(A) \iff \iota_\wedge(x) \wedge \Phi(A) = 0$. -/
@[simp, grind =]
theorem mem_opns_iff {m : ℕ} {A : GeometricAlgebra m} {x : Fin m → ℝ} :
    x ∈ opns A ↔ ExteriorAlgebra.ι ℝ x * equivExterior (euclideanForm m) A = 0 := by rfl

/-- The unit pseudoscalar $I_m = e_0 e_1 \cdots e_{m-1} \in \mathbb{G}_m$. -/
noncomputable def pseudoscalar (m : ℕ) : GeometricAlgebra m :=
  ((List.finRange m).map (eVec m)).prod

/-- Definitional unfolding of `pseudoscalar`. -/
theorem pseudoscalar_def (m : ℕ) :
    pseudoscalar m = ((List.finRange m).map (eVec m)).prod := by rfl

/-- The pseudoscalar $I_m$ satisfies $I_m^2 = (-1)^{\binom{m}{2}}$. -/
theorem pseudoscalar_mul_self (m : ℕ) :
    pseudoscalar m * pseudoscalar m =
      algebraMap ℝ (GeometricAlgebra m) ((-1 : ℝ) ^ m.choose 2) := by
  have hortho : ((List.finRange m).map (stdVec m)).Pairwise (euclideanForm m).IsOrtho := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange m).imp fun {i j} hij ↦ isOrtho_stdVec hij
  have hprod : (((List.finRange m).map (stdVec m)).map (euclideanForm m)).prod = 1 := by
    refine List.prod_eq_one fun r hr ↦ ?_
    simp only [List.mem_map] at hr
    obtain ⟨_, ⟨i, _, rfl⟩, rfl⟩ := hr
    exact euclideanForm_stdVec m i
  have hsq := CliffordAlgebra.prod_map_ι_sq_scalar (Q := euclideanForm m) hortho
  have hmap : ((List.finRange m).map (eVec m)).prod =
      (((List.finRange m).map (stdVec m)).map (ι (euclideanForm m))).prod := by
    rw [List.map_map]
    rfl
  rw [pseudoscalar_def, hmap, hsq, hprod, mul_one, List.length_map, List.length_finRange]

/-- The pseudoscalar $I_m$ is invertible in $\mathbb{G}_m$. -/
theorem isUnit_pseudoscalar (m : ℕ) : IsUnit (pseudoscalar m) := by
  have hprod : (((List.finRange m).map (stdVec m)).map (euclideanForm m)).prod = 1 := by
    refine List.prod_eq_one fun r hr ↦ ?_
    simp only [List.mem_map] at hr
    obtain ⟨_, ⟨i, _, rfl⟩, rfl⟩ := hr
    exact euclideanForm_stdVec m i
  have hunit : IsUnit (((List.finRange m).map (stdVec m)).map (euclideanForm m)).prod := by
    rw [hprod]
    exact isUnit_one
  have hmap : ((List.finRange m).map (eVec m)).prod =
      (((List.finRange m).map (stdVec m)).map (ι (euclideanForm m))).prod := by
    rw [List.map_map]
    rfl
  rw [pseudoscalar_def, hmap]
  exact CliffordAlgebra.isUnit_prod_map_ι (Q := euclideanForm m) hunit

/-- Right multiplication by $I_m$ is injective on $\mathbb{G}_m$. -/
theorem mul_pseudoscalar_injective (m : ℕ) :
    Function.Injective fun A : GeometricAlgebra m ↦ A * pseudoscalar m :=
  (isUnit_pseudoscalar m).mul_left_injective

/-- The pseudoscalar dual $A^* = A I_m$ in $\mathbb{G}_m$ (Section 3.2). -/
noncomputable def pseudoscalarDual {m : ℕ} (A : GeometricAlgebra m) : GeometricAlgebra m :=
  A * pseudoscalar m

/-- Definitional unfolding of `pseudoscalarDual`. -/
theorem pseudoscalarDual_def {m : ℕ} (A : GeometricAlgebra m) :
    pseudoscalarDual A = A * pseudoscalar m := by rfl

/-- Additivity of `pseudoscalarDual`. -/
@[simp]
theorem pseudoscalarDual_add {m : ℕ} (A B : GeometricAlgebra m) :
    pseudoscalarDual (A + B) = pseudoscalarDual A + pseudoscalarDual B :=
  add_mul A B (pseudoscalar m)

/-- Scalar homogeneity of `pseudoscalarDual`. -/
@[simp]
theorem pseudoscalarDual_smul {m : ℕ} (c : ℝ) (A : GeometricAlgebra m) :
    pseudoscalarDual (c • A) = c • pseudoscalarDual A :=
  smul_mul_assoc c A (pseudoscalar m)

/-- Double pseudoscalar dual satisfies $(A^*)^* = (-1)^{\binom{m}{2}} A$. -/
theorem pseudoscalarDual_pseudoscalarDual {m : ℕ} (A : GeometricAlgebra m) :
    pseudoscalarDual (pseudoscalarDual A) = ((-1 : ℝ) ^ m.choose 2) • A := by
  rw [pseudoscalarDual_def, pseudoscalarDual_def, mul_assoc, pseudoscalar_mul_self,
    ← Algebra.commutes, ← Algebra.smul_def]

/-- Commutation relation between a vector and a product of generators:
`ι x * P - (-1)^|l| • (P * ι x) = 2 • leftContract x P`. -/
private theorem ι_mul_prod_sub_sign_mul (m : ℕ) (x : Fin m → ℝ) (l : List (Fin m)) :
    ι (euclideanForm m) x * (l.map (eVec m)).prod -
        (-1 : ℝ) ^ l.length • ((l.map (eVec m)).prod * ι (euclideanForm m) x) =
      (2 : ℝ) • leftContract x (l.map (eVec m)).prod := by
  induction l with
  | nil =>
    simp [leftContract]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hcar : ι (euclideanForm m) x * eVec m a =
        (2 * (x ⬝ᵥ stdVec m a)) • (1 : GeometricAlgebra m) -
          eVec m a * ι (euclideanForm m) x := by
      have h := ι_mul_ι_add_swap (Q := euclideanForm m) x (stdVec m a)
      rw [euclideanForm_polar, Algebra.algebraMap_eq_smul_one] at h
      exact eq_sub_of_add_eq h
    have hlc_step : leftContract x (eVec m a * (t.map (eVec m)).prod) =
        (x ⬝ᵥ stdVec m a) • (t.map (eVec m)).prod -
          eVec m a * leftContract x (t.map (eVec m)).prod := by
      rw [leftContract, eVec, CliffordAlgebra.contractLeft_ι_mul]
      rfl
    have hstep := congrArg (fun z ↦ eVec m a * z) ih
    simp only [mul_sub, mul_smul_comm] at hstep
    have hstep' : eVec m a * (ι (euclideanForm m) x * (t.map (eVec m)).prod) =
        (2 : ℝ) • (eVec m a * leftContract x (t.map (eVec m)).prod) +
          (-1 : ℝ) ^ t.length • (eVec m a * ((t.map (eVec m)).prod * ι (euclideanForm m) x)) :=
      eq_add_of_sub_eq hstep
    have hp : (-1 : ℝ) ^ (t.length + 1) •
        (eVec m a * (t.map (eVec m)).prod * ι (euclideanForm m) x) =
        -((-1 : ℝ) ^ t.length •
          (eVec m a * ((t.map (eVec m)).prod * ι (euclideanForm m) x))) := by
      rw [pow_succ, mul_neg_one, neg_smul, mul_assoc]
    rw [← mul_assoc, hcar, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hlc_step, hstep', hp]
    module

/-- Left contraction of a vector `x` against the pseudoscalar `I_m` satisfies
`leftContract x (pseudoscalar m) = ι (euclideanForm m) x * pseudoscalar m`. -/
private theorem leftContract_pseudoscalar (m : ℕ) (x : Fin m → ℝ) :
    leftContract x (pseudoscalar m) = ι (euclideanForm m) x * pseudoscalar m := by
  rcases m with _ | m
  · rw [Subsingleton.elim x 0, map_zero, zero_mul]
    simp [pseudoscalar, leftContract]
  · have hortho :
        ((List.finRange (m + 1)).map (stdVec (m + 1))).Pairwise
          (euclideanForm (m + 1)).IsOrtho := by
      rw [List.pairwise_map]
      exact (List.nodup_finRange (m + 1)).imp fun {i j} hij ↦ isOrtho_stdVec hij
    have hxspan : x ∈ Submodule.span ℝ (Set.range (stdVec (m + 1))) := by
      rw [eq_sum_smul_stdVec x]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hrange : {w | w ∈ (List.finRange (m + 1)).map (stdVec (m + 1))} =
        Set.range (stdVec (m + 1)) := by
      ext w
      simp [Set.mem_range]
    have hcomm := CliffordAlgebra.prod_map_ι_mul_ι_of_mem_span (Q := euclideanForm (m + 1))
      hortho (hrange.symm ▸ hxspan)
    have hmap : ((List.finRange (m + 1)).map (eVec (m + 1))).prod =
        (((List.finRange (m + 1)).map (stdVec (m + 1))).map (ι (euclideanForm (m + 1)))).prod := by
      simp only [List.map_map, Function.comp_def]
      rfl
    simp only [List.length_map, List.length_finRange, Nat.succ_sub_one, ← hmap] at hcomm
    have hrel := ι_mul_prod_sub_sign_mul (m + 1) x (List.finRange (m + 1))
    simp only [pseudoscalar, List.length_finRange] at hrel ⊢
    rw [hcomm, smul_smul, ← pow_add, show m + 1 + m = 2 * m + 1 by omega,
      show (-1 : ℝ) ^ (2 * m + 1) = -1 from Odd.neg_one_pow ⟨m, rfl⟩,
      neg_one_smul, sub_neg_eq_add, ← two_smul ℝ] at hrel
    have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [← one_smul ℝ (leftContract x _), ← hhalf, ← smul_smul, ← hrel]
    module

/-- Exterior wedge product transported back to $\mathbb{G}_m$ satisfies
`equivExterior Q (involute A * ι Q x + leftContract x A) =`
`ExteriorAlgebra.ι ℝ x * equivExterior Q A`. -/
private theorem equivExterior_involute_mul_ι_add_leftContract {m : ℕ}
    (A : GeometricAlgebra m) (x : Fin m → ℝ) :
    equivExterior (euclideanForm m) (involute A * ι (euclideanForm m) x + leftContract x A) =
      ExteriorAlgebra.ι ℝ x * equivExterior (euclideanForm m) A := by
  induction A using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [involute.commutes, leftContract_def, CliffordAlgebra.contractLeft_algebraMap, add_zero,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, equivExterior_ι,
      map_smul, equivExterior, changeFormEquiv_apply, changeForm_one, mul_smul_comm, mul_one]
  | add a b ha hb =>
    calc equivExterior (euclideanForm m)
          (involute (a + b) * ι (euclideanForm m) x + leftContract x (a + b))
        = equivExterior (euclideanForm m) (involute a * ι (euclideanForm m) x + leftContract x a) +
            equivExterior (euclideanForm m)
              (involute b * ι (euclideanForm m) x + leftContract x b) := by
          simp only [map_add, add_mul, leftContract_add]
          abel
      _ = ExteriorAlgebra.ι ℝ x * equivExterior (euclideanForm m) (a + b) := by
          rw [ha, hb, map_add, mul_add]
  | ι_mul a v ha =>
    have hlc_step : leftContract x (ι (euclideanForm m) v * a) =
        (x ⬝ᵥ v) • a - ι (euclideanForm m) v * leftContract x a := by
      rw [leftContract, CliffordAlgebra.contractLeft_ι_mul]
      rfl
    have hdecomp : involute (ι (euclideanForm m) v * a) * ι (euclideanForm m) x +
        leftContract x (ι (euclideanForm m) v * a) =
        (x ⬝ᵥ v) • a - ι (euclideanForm m) v *
          (involute a * ι (euclideanForm m) x + leftContract x a) := by
      rw [map_mul, involute_ι, hlc_step, mul_add]
      noncomm_ring
    rw [hdecomp, map_sub, map_smul, CliffordAlgebra.equivExterior_ι_mul, ha,
      CliffordAlgebra.equivExterior_ι_mul, CliffordAlgebra.contractLeft_ι_mul]
    have hassoc : QuadraticMap.associated (-euclideanForm m) v x = -(x ⬝ᵥ v) := by
      rw [QuadraticMap.associated_apply]
      simp only [neg_apply, euclideanForm_apply, Pi.add_apply, dotProduct]
      have hsum : -(∑ i : Fin m, (v i + x i) ^ 2) - -(∑ i : Fin m, v i ^ 2) -
          -(∑ i : Fin m, x i ^ 2) = -(2 * ∑ i : Fin m, x i * v i) := by
        simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hsum, smul_neg]
      congr 1
      exact invOf_smul_eq_iff.mpr (by rw [two_smul]; ring)
    have hanti : ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ x =
        -(ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ι ℝ v) :=
      ι_mul_ι_comm_of_isOrtho (Q := (0 : QuadraticForm ℝ (Fin m → ℝ)))
        (by simp [QuadraticMap.isOrtho_def])
    change (x ⬝ᵥ v) • equivExterior (euclideanForm m) a -
        (ExteriorAlgebra.ι ℝ v * (ExteriorAlgebra.ι ℝ x * equivExterior (euclideanForm m) a) -
          (QuadraticMap.associated (-euclideanForm m) v x • equivExterior (euclideanForm m) a -
            ExteriorAlgebra.ι ℝ x *
              contractLeft (QuadraticMap.associated (-euclideanForm m) v)
                (equivExterior (euclideanForm m) a))) =
      ExteriorAlgebra.ι ℝ x *
        (ExteriorAlgebra.ι ℝ v * equivExterior (euclideanForm m) a -
          contractLeft (QuadraticMap.associated (-euclideanForm m) v)
            (equivExterior (euclideanForm m) a))
    rw [hassoc, ← mul_assoc, hanti, neg_mul, neg_smul, mul_sub]
    simp only [mul_assoc]
    abel

/-- **Exterior-wedge / pseudoscalar-dual identity** (Section 3.2):
for every multivector $A \in \mathbb{G}_m$ and vector $x \in \mathbb{R}^m$,
$\Phi^{-1}(\iota_\wedge(x) \wedge \Phi(A)) \cdot I_m = x \cdot (A I_m)$. -/
theorem equivExterior_symm_ι_mul_mul_pseudoscalar {m : ℕ} (A : GeometricAlgebra m)
    (x : Fin m → ℝ) :
    (equivExterior (euclideanForm m)).symm
        (ExteriorAlgebra.ι ℝ x * equivExterior (euclideanForm m) A) * pseudoscalar m =
      leftContract x (pseudoscalarDual A) := by
  have hpre : (equivExterior (euclideanForm m)).symm
      (ExteriorAlgebra.ι ℝ x * equivExterior (euclideanForm m) A) =
      involute A * ι (euclideanForm m) x + leftContract x A := by
    apply (equivExterior (euclideanForm m)).injective
    rw [LinearEquiv.apply_symm_apply, equivExterior_involute_mul_ι_add_leftContract]
  rw [hpre, add_mul, mul_assoc, ← leftContract_pseudoscalar, pseudoscalarDual, leftContract]
  exact (add_comm _ _).trans
    (CliffordAlgebra.contractLeft_mul (euclidCovector x) A (pseudoscalar m)).symm

/-- **OPNS / IPNS duality equivalence** (Section 3.2): a vector $x \in \mathbb{R}^m$ lies in the
outer product null space $NO(A)$ if and only if its left contraction with the dual $A^* = A I_m$
vanishes, $x \cdot A^* = 0$. -/
theorem mem_opns_iff_leftContract_dual_eq_zero {m : ℕ} (A : GeometricAlgebra m)
    (x : Fin m → ℝ) :
    x ∈ opns A ↔ leftContract x (pseudoscalarDual A) = 0 := by
  rw [mem_opns_iff, ← equivExterior_symm_ι_mul_mul_pseudoscalar A x]
  constructor
  · intro h
    rw [h, map_zero, zero_mul]
  · intro h
    have hinj := mul_pseudoscalar_injective m (h.trans (zero_mul (pseudoscalar m)).symm)
    exact (equivExterior (euclideanForm m)).symm.map_eq_zero_iff.mp hinj

/-- **Vector cross product in $\mathbb{G}_3$** (Section 3.2, eq. `\label{we-cr}`):
for $u, v \in \mathbb{R}^3$, $\iota(u \times v) = -(u \wedge v) I_3$. -/
theorem crossProduct_eq_neg_dual_wedge2 (u v : Fin 3 → ℝ) :
    ι (euclideanForm 3) (u ⨯₃ v) = -pseudoscalarDual (wedge2 u v) := by
  have he0 : eVec 3 0 * eVec 3 0 = 1 := eVec_mul_self 3 0
  have he1 : eVec 3 1 * eVec 3 1 = 1 := eVec_mul_self 3 1
  have he2 : eVec 3 2 * eVec 3 2 = 1 := eVec_mul_self 3 2
  have h01 : eVec 3 0 * eVec 3 1 = -(eVec 3 1 * eVec 3 0) :=
    eVec_mul_eVec_of_ne (by decide)
  have h02 : eVec 3 0 * eVec 3 2 = -(eVec 3 2 * eVec 3 0) :=
    eVec_mul_eVec_of_ne (by decide)
  have h12 : eVec 3 1 * eVec 3 2 = -(eVec 3 2 * eVec 3 1) :=
    eVec_mul_eVec_of_ne (by decide)
  have hI : pseudoscalar 3 = eVec 3 0 * eVec 3 1 * eVec 3 2 := by
    simp [pseudoscalar, List.finRange_succ, mul_assoc]
  have hu : ι (euclideanForm 3) u =
      u 0 • eVec 3 0 + u 1 • eVec 3 1 + u 2 • eVec 3 2 := by
    conv_lhs => rw [eq_sum_smul_stdVec u]
    simp [eVec, Fin.sum_univ_three, add_assoc]
  have hv : ι (euclideanForm 3) v =
      v 0 • eVec 3 0 + v 1 • eVec 3 1 + v 2 • eVec 3 2 := by
    conv_lhs => rw [eq_sum_smul_stdVec v]
    simp [eVec, Fin.sum_univ_three, add_assoc]
  have huv : ι (euclideanForm 3) (u ⨯₃ v) =
      (u 1 * v 2 - u 2 * v 1) • eVec 3 0 +
      (u 2 * v 0 - u 0 * v 2) • eVec 3 1 +
      (u 0 * v 1 - u 1 * v 0) • eVec 3 2 := by
    conv_lhs => rw [eq_sum_smul_stdVec (u ⨯₃ v)]
    simp [eVec, Fin.sum_univ_three, cross_apply, add_assoc]
  have hwedge : wedge2 u v =
      (u 0 * v 1 - u 1 * v 0) • (eVec 3 0 * eVec 3 1) +
      (u 0 * v 2 - u 2 * v 0) • (eVec 3 0 * eVec 3 2) +
      (u 1 * v 2 - u 2 * v 1) • (eVec 3 1 * eVec 3 2) := by
    rw [wedge2, CliffordAlgebra.bivector_def, hu, hv]
    have h2 : (⅟ (2 : ℝ)) * (2 : ℝ) = 1 := invOf_mul_self (2 : ℝ)
    calc (⅟ (2 : ℝ)) •
          ((u 0 • eVec 3 0 + u 1 • eVec 3 1 + u 2 • eVec 3 2) *
            (v 0 • eVec 3 0 + v 1 • eVec 3 1 + v 2 • eVec 3 2) -
           (v 0 • eVec 3 0 + v 1 • eVec 3 1 + v 2 • eVec 3 2) *
            (u 0 • eVec 3 0 + u 1 • eVec 3 1 + u 2 • eVec 3 2))
        = (⅟ (2 : ℝ)) •
            ((2 * (u 0 * v 1 - u 1 * v 0)) • (eVec 3 0 * eVec 3 1) +
             (2 * (u 0 * v 2 - u 2 * v 0)) • (eVec 3 0 * eVec 3 2) +
             (2 * (u 1 * v 2 - u 2 * v 1)) • (eVec 3 1 * eVec 3 2)) := by
            congr 1
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
              he0, he1, he2, h01, h02, h12]
            module
      _ = (u 0 * v 1 - u 1 * v 0) • (eVec 3 0 * eVec 3 1) +
          (u 0 * v 2 - u 2 * v 0) • (eVec 3 0 * eVec 3 2) +
          (u 1 * v 2 - u 2 * v 1) • (eVec 3 1 * eVec 3 2) := by
            simp only [smul_add, smul_smul, ← mul_assoc, h2, one_mul]
  have h10 : eVec 3 1 * eVec 3 0 = -(eVec 3 0 * eVec 3 1) := by rw [h01, neg_neg]
  have h20 : eVec 3 2 * eVec 3 0 = -(eVec 3 0 * eVec 3 2) := by rw [h02, neg_neg]
  have h21 : eVec 3 2 * eVec 3 1 = -(eVec 3 1 * eVec 3 2) := by rw [h12, neg_neg]
  have hb01 : (eVec 3 0 * eVec 3 1) * (eVec 3 0 * eVec 3 1 * eVec 3 2) = -eVec 3 2 := by
    calc (eVec 3 0 * eVec 3 1) * (eVec 3 0 * eVec 3 1 * eVec 3 2)
        = eVec 3 0 * (eVec 3 1 * eVec 3 0) * eVec 3 1 * eVec 3 2 := by noncomm_ring
      _ = eVec 3 0 * (-(eVec 3 0 * eVec 3 1)) * eVec 3 1 * eVec 3 2 := by rw [h10]
      _ = -(eVec 3 0 * eVec 3 0) * (eVec 3 1 * eVec 3 1) * eVec 3 2 := by noncomm_ring
      _ = -eVec 3 2 := by rw [he0, he1]; noncomm_ring
  have hb02 : (eVec 3 0 * eVec 3 2) * (eVec 3 0 * eVec 3 1 * eVec 3 2) = eVec 3 1 := by
    calc (eVec 3 0 * eVec 3 2) * (eVec 3 0 * eVec 3 1 * eVec 3 2)
        = eVec 3 0 * (eVec 3 2 * eVec 3 0) * eVec 3 1 * eVec 3 2 := by noncomm_ring
      _ = eVec 3 0 * (-(eVec 3 0 * eVec 3 2)) * eVec 3 1 * eVec 3 2 := by rw [h20]
      _ = -(eVec 3 0 * eVec 3 0) * (eVec 3 2 * eVec 3 1) * eVec 3 2 := by noncomm_ring
      _ = -(eVec 3 0 * eVec 3 0) * (-(eVec 3 1 * eVec 3 2)) * eVec 3 2 := by rw [h21]
      _ = (eVec 3 0 * eVec 3 0) * eVec 3 1 * (eVec 3 2 * eVec 3 2) := by noncomm_ring
      _ = eVec 3 1 := by rw [he0, he2]; noncomm_ring
  have hb12 : (eVec 3 1 * eVec 3 2) * (eVec 3 0 * eVec 3 1 * eVec 3 2) = -eVec 3 0 := by
    calc (eVec 3 1 * eVec 3 2) * (eVec 3 0 * eVec 3 1 * eVec 3 2)
        = eVec 3 1 * (eVec 3 2 * eVec 3 0) * eVec 3 1 * eVec 3 2 := by noncomm_ring
      _ = eVec 3 1 * (-(eVec 3 0 * eVec 3 2)) * eVec 3 1 * eVec 3 2 := by rw [h20]
      _ = -(eVec 3 1 * eVec 3 0) * (eVec 3 2 * eVec 3 1) * eVec 3 2 := by noncomm_ring
      _ = -(-(eVec 3 0 * eVec 3 1)) * (-(eVec 3 1 * eVec 3 2)) * eVec 3 2 := by rw [h10, h21]
      _ = -eVec 3 0 * (eVec 3 1 * eVec 3 1) * (eVec 3 2 * eVec 3 2) := by noncomm_ring
      _ = -eVec 3 0 := by rw [he1, he2]; noncomm_ring
  rw [pseudoscalarDual, hI, hwedge, huv]
  simp only [add_mul, smul_mul_assoc, hb01, hb02, hb12]
  module

/-! ### 3. Reflections and Minimal Rotor Between Unit Vectors (Lemma `\label{rot2}`) -/

/-- Orthogonal reflection of $x \in \mathbb{R}^m$ across the hyperplane orthogonal to $n$:
$x \mapsto x - 2(n \cdot x) n$. -/
def reflectVec {m : ℕ} (n x : Fin m → ℝ) : Fin m → ℝ :=
  x - (2 * (n ⬝ᵥ x)) • n

/-- Definitional unfolding of `reflectVec`. -/
theorem reflectVec_def {m : ℕ} (n x : Fin m → ℝ) :
    reflectVec n x = x - (2 * (n ⬝ᵥ x)) • n := by
  rfl

/-- **Geometric algebra reflection formula** (Section 3.3): for a unit vector $n$ ($n^2 = 1$),
$\iota(\mathrm{reflectVec}\;n\;x) = -(\iota n \cdot \iota x \cdot \iota n)$. -/
theorem ι_reflectVec_of_unit {m : ℕ} {n : Fin m → ℝ} (hn : euclideanForm m n = 1)
    (x : Fin m → ℝ) :
    ι (euclideanForm m) (reflectVec n x) =
      -(ι (euclideanForm m) n * ι (euclideanForm m) x * ι (euclideanForm m) n) := by
  have hnsq : ι (euclideanForm m) n * ι (euclideanForm m) n = 1 := by
    rw [ι_sq_scalar, hn, map_one]
  have hcar := ι_mul_ι_add_swap (Q := euclideanForm m) n x
  rw [euclideanForm_polar, Algebra.algebraMap_eq_smul_one] at hcar
  have hnxn : ι (euclideanForm m) n * ι (euclideanForm m) x * ι (euclideanForm m) n =
      (2 * (n ⬝ᵥ x)) • ι (euclideanForm m) n - ι (euclideanForm m) x := by
    have h1 : ι (euclideanForm m) n * ι (euclideanForm m) x =
        (2 * (n ⬝ᵥ x)) • (1 : GeometricAlgebra m) -
          ι (euclideanForm m) x * ι (euclideanForm m) n := eq_sub_of_add_eq hcar
    rw [h1, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hnsq, mul_one]
  rw [reflectVec, map_sub, map_smul, hnxn, neg_sub]

/-- **Minimal rotor**
$R_{xy} = \widehat{1 + yx} = (1 + \iota y \cdot \iota x) / \sqrt{2 + 2(x \cdot y)}$
between non-antipodal unit vectors $x, y \in \mathbb{R}^m$ (Section 3.3, eq. `\label{rot}`,
Lemma `\label{rot2}`). -/
noncomputable def rotorBetweenUnits {m : ℕ} (x y : Fin m → ℝ) : GeometricAlgebra m :=
  (Real.sqrt (2 + 2 * (x ⬝ᵥ y)))⁻¹ •
    (1 + ι (euclideanForm m) y * ι (euclideanForm m) x)

/-- Definitional unfolding of `rotorBetweenUnits`. -/
theorem rotorBetweenUnits_def {m : ℕ} (x y : Fin m → ℝ) :
    rotorBetweenUnits x y =
      (Real.sqrt (2 + 2 * (x ⬝ᵥ y)))⁻¹ •
        (1 + ι (euclideanForm m) y * ι (euclideanForm m) x) := by
  rfl

/-- Positivity of $2 + 2(x \cdot y)$ for non-antipodal unit vectors $x, y$ ($x + y \neq 0$). -/
theorem two_add_two_dotProduct_pos {m : ℕ} {x y : Fin m → ℝ}
    (hx : euclideanForm m x = 1) (hy : euclideanForm m y = 1) (hxy : x + y ≠ 0) :
    0 < 2 + 2 * (x ⬝ᵥ y) := by
  have hnorm : euclideanForm m (x + y) = 2 + 2 * (x ⬝ᵥ y) := by
    have hpol := euclideanForm_polar m x y
    rw [QuadraticMap.polar, hx, hy] at hpol
    linarith
  rw [← hnorm]
  exact lt_of_le_of_ne (euclideanForm_nonneg m (x + y))
    (Ne.symm (mt (euclideanForm_eq_zero_iff).mp hxy))

/-- For non-antipodal unit vectors $x, y$, `rotorBetweenUnits x y` belongs to
`spinGroup (euclideanForm m)`. -/
theorem rotorBetweenUnits_mem_spinGroup {m : ℕ} {x y : Fin m → ℝ}
    (hx : euclideanForm m x = 1) (hy : euclideanForm m y = 1) (hxy : x + y ≠ 0) :
    rotorBetweenUnits x y ∈ spinGroup (euclideanForm m) := by
  have h2pos := two_add_two_dotProduct_pos hx hy hxy
  let c : ℝ := Real.sqrt (2 + 2 * (x ⬝ᵥ y))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr h2pos
  have hc_sq : c ^ 2 = 2 + 2 * (x ⬝ᵥ y) := Real.sq_sqrt h2pos.le
  let w : Fin m → ℝ := c⁻¹ • (x + y)
  have hw_norm : euclideanForm m w = 1 := by
    rw [QuadraticMap.map_smul, smul_eq_mul]
    have hsum_norm : euclideanForm m (x + y) = 2 + 2 * (x ⬝ᵥ y) := by
      have hpol := euclideanForm_polar m x y
      rw [QuadraticMap.polar, hx, hy] at hpol
      linarith
    rw [hsum_norm, ← hc_sq]
    field_simp [hc_pos.ne']
  have hxsq : ι (euclideanForm m) x * ι (euclideanForm m) x = 1 := by
    rw [ι_sq_scalar, hx, map_one]
  have heq : rotorBetweenUnits x y = ι (euclideanForm m) w * ι (euclideanForm m) x := by
    simp only [rotorBetweenUnits, w, map_smul, map_add, smul_mul_assoc, add_mul, hxsq, c]
  rw [heq]
  refine CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one w x ?_
  rw [hw_norm, hx, mul_one]

/-- Packaged `spinGroup` element for `rotorBetweenUnits x y` (Lemma `\label{rot2}`). -/
noncomputable def spinRotorBetweenUnits {m : ℕ} {x y : Fin m → ℝ}
    (hx : euclideanForm m x = 1) (hy : euclideanForm m y = 1) (hxy : x + y ≠ 0) :
    spinGroup (euclideanForm m) :=
  ⟨rotorBetweenUnits x y, rotorBetweenUnits_mem_spinGroup hx hy hxy⟩

/-- Underlying Clifford element of `spinRotorBetweenUnits`. -/
@[simp]
theorem coe_spinRotorBetweenUnits {m : ℕ} {x y : Fin m → ℝ}
    (hx : euclideanForm m x = 1) (hy : euclideanForm m y = 1) (hxy : x + y ≠ 0) :
    (spinRotorBetweenUnits hx hy hxy : GeometricAlgebra m) = rotorBetweenUnits x y := by
  rfl

/-- Clifford conjugate (`star`) of `rotorBetweenUnits x y`. -/
private theorem star_rotorBetweenUnits {m : ℕ} (x y : Fin m → ℝ) :
    star (rotorBetweenUnits x y) =
      (Real.sqrt (2 + 2 * (x ⬝ᵥ y)))⁻¹ •
        (1 + ι (euclideanForm m) x * ι (euclideanForm m) y) := by
  rw [rotorBetweenUnits, CliffordAlgebra.star_smul, star_add, star_one, star_mul,
    star_ι, star_ι, neg_mul_neg]

/-- Shared normalization helper for conjugation by `spinRotorBetweenUnits`: if
`(1 + ι y * ι x) * ι v * (1 + ι x * ι y) = (2 + 2 * (x ⬝ᵥ y)) • ι w`, then
`spinVectorAction (euclideanForm m) (spinRotorBetweenUnits hx hy hxy) v = w`. -/
private theorem spinVectorAction_spinRotorBetweenUnits_of_conj_eq {m : ℕ} {x y v w : Fin m → ℝ}
    (hx : euclideanForm m x = 1) (hy : euclideanForm m y = 1) (hxy : x + y ≠ 0)
    (hconj :
      (1 + ι (euclideanForm m) y * ι (euclideanForm m) x) * ι (euclideanForm m) v *
          (1 + ι (euclideanForm m) x * ι (euclideanForm m) y) =
        (2 + 2 * (x ⬝ᵥ y)) • ι (euclideanForm m) w) :
    spinVectorAction (euclideanForm m) (spinRotorBetweenUnits hx hy hxy) v = w := by
  apply ι_injective (euclideanForm m)
  rw [ι_spinVectorAction_apply, coe_spinRotorBetweenUnits]
  have h2pos := two_add_two_dotProduct_pos hx hy hxy
  let c : ℝ := Real.sqrt (2 + 2 * (x ⬝ᵥ y))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr h2pos
  have hc_sq : c ^ 2 = 2 + 2 * (x ⬝ᵥ y) := Real.sq_sqrt h2pos.le
  calc rotorBetweenUnits x y * ι (euclideanForm m) v * star (rotorBetweenUnits x y)
      = (c⁻¹ * c⁻¹) •
          ((1 + ι (euclideanForm m) y * ι (euclideanForm m) x) * ι (euclideanForm m) v *
            (1 + ι (euclideanForm m) x * ι (euclideanForm m) y)) := by
          rw [star_rotorBetweenUnits]
          simp only [rotorBetweenUnits, smul_mul_assoc, mul_smul_comm, smul_smul, c]
    _ = ((c⁻¹ * c⁻¹) * (2 + 2 * (x ⬝ᵥ y))) • ι (euclideanForm m) w := by
          rw [hconj, smul_smul]
    _ = ι (euclideanForm m) w := by
          rw [← hc_sq]
          have h1 : c⁻¹ * c⁻¹ * c ^ 2 = 1 := by field_simp [hc_pos.ne']
          rw [h1, one_smul]

private theorem ι_sq_one_of_euclideanForm_eq_one {m : ℕ} {x : Fin m → ℝ}
    (hx : euclideanForm m x = 1) :
    ι (euclideanForm m) x * ι (euclideanForm m) x = 1 := by
  rw [ι_sq_scalar, hx, map_one]

private theorem ι_mul_ι_add_swap_euclideanForm {m : ℕ} (x y : Fin m → ℝ) :
    ι (euclideanForm m) x * ι (euclideanForm m) y +
      ι (euclideanForm m) y * ι (euclideanForm m) x =
      (2 * (x ⬝ᵥ y)) • (1 : GeometricAlgebra m) := by
  have h := ι_mul_ι_add_swap (Q := euclideanForm m) x y
  rwa [euclideanForm_polar, Algebra.algebraMap_eq_smul_one] at h

/-- **Lemma `\label{rot2}` (part 1 — action on $x$)**:
$R_{xy} (\iota x) \tilde{R}_{xy} = \iota y$, i.e. `spinVectorAction` sends $x$ to $y$. -/
theorem spinVectorAction_spinRotorBetweenUnits_left {m : ℕ} {x y : Fin m → ℝ}
    (hx : euclideanForm m x = 1) (hy : euclideanForm m y = 1) (hxy : x + y ≠ 0) :
    spinVectorAction (euclideanForm m) (spinRotorBetweenUnits hx hy hxy) x = y := by
  refine spinVectorAction_spinRotorBetweenUnits_of_conj_eq hx hy hxy ?_
  have hxsq := ι_sq_one_of_euclideanForm_eq_one hx
  have hysq := ι_sq_one_of_euclideanForm_eq_one hy
  have hcar := ι_mul_ι_add_swap_euclideanForm x y
  calc (1 + ι (euclideanForm m) y * ι (euclideanForm m) x) * ι (euclideanForm m) x *
        (1 + ι (euclideanForm m) x * ι (euclideanForm m) y)
      = (ι (euclideanForm m) x +
          ι (euclideanForm m) y * (ι (euclideanForm m) x * ι (euclideanForm m) x)) *
          (1 + ι (euclideanForm m) x * ι (euclideanForm m) y) := by noncomm_ring
    _ = (ι (euclideanForm m) x + ι (euclideanForm m) y) *
          (1 + ι (euclideanForm m) x * ι (euclideanForm m) y) := by rw [hxsq, mul_one]
    _ = ι (euclideanForm m) x + (ι (euclideanForm m) x * ι (euclideanForm m) x) *
          ι (euclideanForm m) y + ι (euclideanForm m) y +
          ι (euclideanForm m) y * ι (euclideanForm m) x * ι (euclideanForm m) y := by noncomm_ring
    _ = ι (euclideanForm m) x + (2 : ℝ) • ι (euclideanForm m) y +
          ι (euclideanForm m) y * ι (euclideanForm m) x * ι (euclideanForm m) y := by
          rw [hxsq, one_mul, two_smul]
          abel
    _ = ι (euclideanForm m) x + (2 : ℝ) • ι (euclideanForm m) y +
          (ι (euclideanForm m) x * ι (euclideanForm m) y +
            ι (euclideanForm m) y * ι (euclideanForm m) x) * ι (euclideanForm m) y -
          ι (euclideanForm m) x * (ι (euclideanForm m) y * ι (euclideanForm m) y) := by
          noncomm_ring
    _ = (2 + 2 * (x ⬝ᵥ y)) • ι (euclideanForm m) y := by
          rw [hcar, hysq, mul_one, smul_mul_assoc, one_mul, add_smul]
          abel

/-- **Lemma `\label{rot2}` (part 2 — trivial action on $(x \wedge y)^*$)**:
$R_{xy}$ fixes every vector $v$ orthogonal to both $x$ and $y$. -/
theorem spinVectorAction_spinRotorBetweenUnits_of_ortho {m : ℕ} {x y v : Fin m → ℝ}
    (hx : euclideanForm m x = 1) (hy : euclideanForm m y = 1) (hxy : x + y ≠ 0)
    (hvx : v ⬝ᵥ x = 0) (hvy : v ⬝ᵥ y = 0) :
    spinVectorAction (euclideanForm m) (spinRotorBetweenUnits hx hy hxy) v = v := by
  refine spinVectorAction_spinRotorBetweenUnits_of_conj_eq hx hy hxy ?_
  have hxsq := ι_sq_one_of_euclideanForm_eq_one hx
  have hysq := ι_sq_one_of_euclideanForm_eq_one hy
  have hcar := ι_mul_ι_add_swap_euclideanForm x y
  have hcomm_x : ι (euclideanForm m) x * ι (euclideanForm m) v =
      -(ι (euclideanForm m) v * ι (euclideanForm m) x) :=
    ι_mul_ι_comm_of_isOrtho (euclideanForm_isOrtho_iff.mpr (by rwa [dotProduct_comm]))
  have hcomm_y : ι (euclideanForm m) y * ι (euclideanForm m) v =
      -(ι (euclideanForm m) v * ι (euclideanForm m) y) :=
    ι_mul_ι_comm_of_isOrtho (euclideanForm_isOrtho_iff.mpr (by rwa [dotProduct_comm]))
  have hcomm_yx : (1 + ι (euclideanForm m) y * ι (euclideanForm m) x) * ι (euclideanForm m) v =
      ι (euclideanForm m) v * (1 + ι (euclideanForm m) y * ι (euclideanForm m) x) := by
    calc (1 + ι (euclideanForm m) y * ι (euclideanForm m) x) * ι (euclideanForm m) v
        = ι (euclideanForm m) v +
            ι (euclideanForm m) y * (ι (euclideanForm m) x * ι (euclideanForm m) v) := by
            noncomm_ring
      _ = ι (euclideanForm m) v +
            ι (euclideanForm m) y * (-(ι (euclideanForm m) v * ι (euclideanForm m) x)) := by
            rw [hcomm_x]
      _ = ι (euclideanForm m) v -
            (ι (euclideanForm m) y * ι (euclideanForm m) v) * ι (euclideanForm m) x := by
            noncomm_ring
      _ = ι (euclideanForm m) v -
            (-(ι (euclideanForm m) v * ι (euclideanForm m) y)) * ι (euclideanForm m) x := by
            rw [hcomm_y]
      _ = ι (euclideanForm m) v * (1 + ι (euclideanForm m) y * ι (euclideanForm m) x) := by
            noncomm_ring
  have hprod : (1 + ι (euclideanForm m) y * ι (euclideanForm m) x) *
      (1 + ι (euclideanForm m) x * ι (euclideanForm m) y) =
      (2 + 2 * (x ⬝ᵥ y)) • (1 : GeometricAlgebra m) := by
    calc (1 + ι (euclideanForm m) y * ι (euclideanForm m) x) *
          (1 + ι (euclideanForm m) x * ι (euclideanForm m) y)
        = 1 + (ι (euclideanForm m) x * ι (euclideanForm m) y +
            ι (euclideanForm m) y * ι (euclideanForm m) x) +
            ι (euclideanForm m) y * (ι (euclideanForm m) x * ι (euclideanForm m) x) *
              ι (euclideanForm m) y := by noncomm_ring
      _ = 1 + (2 * (x ⬝ᵥ y)) • (1 : GeometricAlgebra m) + 1 := by
            rw [hcar, hxsq, mul_one, hysq]
      _ = (2 + 2 * (x ⬝ᵥ y)) • (1 : GeometricAlgebra m) := by
            rw [add_smul, two_smul]
            abel
  rw [hcomm_yx, mul_assoc, hprod, mul_smul_comm, mul_one]

/-- **Lemma `\label{rot2}` (part 3 — action on $y$ and plane invariance)**:
$R_{xy}$ sends $y$ to $2(x \cdot y) y - x \in \mathrm{span}\{x, y\}$. -/
theorem spinVectorAction_spinRotorBetweenUnits_right {m : ℕ} {x y : Fin m → ℝ}
    (hx : euclideanForm m x = 1) (hy : euclideanForm m y = 1) (hxy : x + y ≠ 0) :
    spinVectorAction (euclideanForm m) (spinRotorBetweenUnits hx hy hxy) y =
      (2 * (x ⬝ᵥ y)) • y - x := by
  refine spinVectorAction_spinRotorBetweenUnits_of_conj_eq hx hy hxy ?_
  have hxsq := ι_sq_one_of_euclideanForm_eq_one hx
  have hysq := ι_sq_one_of_euclideanForm_eq_one hy
  have hcar := ι_mul_ι_add_swap_euclideanForm x y
  have hyxy : ι (euclideanForm m) y * ι (euclideanForm m) x * ι (euclideanForm m) y =
      (2 * (x ⬝ᵥ y)) • ι (euclideanForm m) y - ι (euclideanForm m) x := by
    calc ι (euclideanForm m) y * ι (euclideanForm m) x * ι (euclideanForm m) y
        = (ι (euclideanForm m) x * ι (euclideanForm m) y +
            ι (euclideanForm m) y * ι (euclideanForm m) x) * ι (euclideanForm m) y -
          ι (euclideanForm m) x * (ι (euclideanForm m) y * ι (euclideanForm m) y) := by
          noncomm_ring
      _ = (2 * (x ⬝ᵥ y)) • ι (euclideanForm m) y - ι (euclideanForm m) x := by
          rw [hcar, hysq, mul_one, smul_mul_assoc, one_mul]
  calc (1 + ι (euclideanForm m) y * ι (euclideanForm m) x) * ι (euclideanForm m) y *
        (1 + ι (euclideanForm m) x * ι (euclideanForm m) y)
      = (ι (euclideanForm m) y +
          ι (euclideanForm m) y * ι (euclideanForm m) x * ι (euclideanForm m) y) *
          (1 + ι (euclideanForm m) x * ι (euclideanForm m) y) := by noncomm_ring
    _ = ((1 + 2 * (x ⬝ᵥ y)) • ι (euclideanForm m) y - ι (euclideanForm m) x) *
          (1 + ι (euclideanForm m) x * ι (euclideanForm m) y) := by
        rw [hyxy, add_smul, one_smul]
        congr 1
        abel
    _ = (1 + 2 * (x ⬝ᵥ y)) • ι (euclideanForm m) y +
          (1 + 2 * (x ⬝ᵥ y)) •
            (ι (euclideanForm m) y * ι (euclideanForm m) x * ι (euclideanForm m) y) -
          ι (euclideanForm m) x -
          (ι (euclideanForm m) x * ι (euclideanForm m) x) * ι (euclideanForm m) y := by
        noncomm_ring
    _ = (1 + 2 * (x ⬝ᵥ y)) • ι (euclideanForm m) y +
          (1 + 2 * (x ⬝ᵥ y)) •
            ((2 * (x ⬝ᵥ y)) • ι (euclideanForm m) y - ι (euclideanForm m) x) -
          ι (euclideanForm m) x - ι (euclideanForm m) y := by
        rw [hyxy, hxsq, one_mul]
    _ = (2 + 2 * (x ⬝ᵥ y)) • ι (euclideanForm m) ((2 * (x ⬝ᵥ y)) • y - x) := by
        rw [map_sub, map_smul]
        simp only [smul_sub, smul_smul, add_smul]
        module

/-- `spinRotorBetweenUnits` maps `Submodule.span ℝ {x, y}` into itself (rotation in the plane
$x \wedge y$). -/
theorem spinVectorAction_spinRotorBetweenUnits_mem_span {m : ℕ} {x y v : Fin m → ℝ}
    (hx : euclideanForm m x = 1) (hy : euclideanForm m y = 1) (hxy : x + y ≠ 0)
    (hv : v ∈ Submodule.span ℝ ({x, y} : Set (Fin m → ℝ))) :
    spinVectorAction (euclideanForm m) (spinRotorBetweenUnits hx hy hxy) v ∈
      Submodule.span ℝ ({x, y} : Set (Fin m → ℝ)) := by
  rw [Submodule.mem_span_pair] at hv
  obtain ⟨a, b, rfl⟩ := hv
  rw [map_add, map_smul, map_smul,
    spinVectorAction_spinRotorBetweenUnits_left hx hy hxy,
    spinVectorAction_spinRotorBetweenUnits_right hx hy hxy]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) ?_
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp)

end Papers.arxiv_2111_11088
