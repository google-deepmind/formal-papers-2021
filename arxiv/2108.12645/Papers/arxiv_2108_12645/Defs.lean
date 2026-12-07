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

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Quivers and Partition Functions

Core definitions and basic algebraic properties of generalized quivers, their rational adjacency
matrices, and their unrefined and refined partition functions.

## Main declarations

- `Papers.arxiv_2108_12645.GeneralizedQuiver`: finite vertex set `Fin m` with positive integral
  multiplicities `μ_i`, signed arrow matrix `N_{ij} ∈ ℤ`, and refinement signs `σ_i ∈ {±1}`.
- `Papers.arxiv_2108_12645.GeneralizedQuiver.adjMatrix`: the rational adjacency matrix `C_{ij}`
  with `C_{ij} = N_{ij} / μ_i` when `μ_i = μ_j` and `C_{ij} = N_{ij}` otherwise.
- `Papers.arxiv_2108_12645.GeneralizedQuiver.partitionFunction`: the unrefined generalized
  quiver partition function `P_Q(x; q)` as a multivariate formal power series.
- `Papers.arxiv_2108_12645.GeneralizedQuiver.refinedPartitionFunction`: the refined generalized
  quiver partition function `P_{Q,t}(x; q)` as a multivariate formal power series.
- `Papers.arxiv_2108_12645.GeneralizedQuiver.refinedPartitionFunction_neg_one`: specialization
  `P_{Q, t = -1}(x; q) = P_Q(x; q)`.
- `Papers.arxiv_2108_12645.GeneralizedQuiver.frameShift`: framing change `C_{ij} ↦ C_{ij} + f`.
- `Papers.arxiv_2108_12645.GeneralizedKnotQuiverConjecture`: formal statement of the
  generalized knots-quivers conjecture for symmetric colored HOMFLY-PT generating series.

## Source correspondence

Formalizes Section 2.2 (`eq:Efimov`) and Section 3.5 (Definition 3.5 / `def:genpartfunction`,
`eq:generalized-quiver-P`, `eq:generalized-quiver-P-refined`, Remarks 3.7–3.9 /
`rmk:correction`, Remark 3.11, and Conjecture 3.6) of `arXiv:2108.12645v2`.

## Formalization Notes

None for the definitions and theorems in this module.
-/

public section

namespace Papers.arxiv_2108_12645

open QAnalogue

/-- A generalized quiver on `m` nodes, consisting of positive integer multiplicities `μ_i`,
a matrix of signed integer arrow counts `N_{ij}`, and refinement signs `σ_i ∈ {±1}`. -/
@[ext]
structure GeneralizedQuiver (m : ℕ) where
  /-- Positive integer multiplicity `μ_i` associated to each node `i`. -/
  mult : Fin m → ℕ+
  /-- Integer matrix `N_{ij}` of signed arrows from node `i` to node `j`. -/
  arrows : Matrix (Fin m) (Fin m) ℤ
  /-- Refinement sign `σ_i ∈ {±1}` for each node `i`. -/
  signs : Fin m → ℤˣ

namespace GeneralizedQuiver

variable {m : ℕ}

/-- The rational adjacency matrix `C_{ij}` of a generalized quiver `Q`:
`C_{ij} = N_{ij} / μ` if `μ_i = μ_j = μ`, and `C_{ij} = N_{ij}` if `μ_i ≠ μ_j`. -/
def adjMatrix (Q : GeneralizedQuiver m) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun i j ↦
    if Q.mult i = Q.mult j then (Q.arrows i j : ℚ) / (Q.mult i : ℚ) else (Q.arrows i j : ℚ)

/-- Explicit definition of `GeneralizedQuiver.adjMatrix`. -/
lemma adjMatrix_def (Q : GeneralizedQuiver m) :
    Q.adjMatrix = Matrix.of fun i j ↦
      if Q.mult i = Q.mult j then (Q.arrows i j : ℚ) / (Q.mult i : ℚ)
      else (Q.arrows i j : ℚ) := by rfl

/-- Explicit entry formula for `GeneralizedQuiver.adjMatrix`. -/
lemma adjMatrix_apply (Q : GeneralizedQuiver m) (i j : Fin m) :
    Q.adjMatrix i j =
      if Q.mult i = Q.mult j then (Q.arrows i j : ℚ) / (Q.mult i : ℚ)
      else (Q.arrows i j : ℚ) := by rfl

/-- Off-diagonal or equal-multiplicity specialization of `adjMatrix`. -/
lemma adjMatrix_of_eq {Q : GeneralizedQuiver m} {i j : Fin m} (h : Q.mult i = Q.mult j) :
    Q.adjMatrix i j = (Q.arrows i j : ℚ) / (Q.mult i : ℚ) := by
  simp [adjMatrix_apply, h]

/-- Unequal-multiplicity specialization of `adjMatrix`. -/
lemma adjMatrix_of_ne {Q : GeneralizedQuiver m} {i j : Fin m} (h : Q.mult i ≠ Q.mult j) :
    Q.adjMatrix i j = (Q.arrows i j : ℚ) := by
  simp [adjMatrix_apply, h]

/-- Diagonal entries of `adjMatrix` satisfy `C_{ii} = N_{ii} / μ_i`. -/
@[simp]
lemma adjMatrix_diag (Q : GeneralizedQuiver m) (i : Fin m) :
    Q.adjMatrix i i = (Q.arrows i i : ℚ) / (Q.mult i : ℚ) := by
  simp [adjMatrix_apply]

/-- A generalized quiver is symmetric when its rational adjacency matrix is symmetric. -/
def IsSymmetric (Q : GeneralizedQuiver m) : Prop :=
  Q.adjMatrix.IsSymm

/-- Explicit unfolding of `GeneralizedQuiver.IsSymmetric`. -/
lemma isSymmetric_def (Q : GeneralizedQuiver m) : Q.IsSymmetric ↔ Q.adjMatrix.IsSymm := Iff.rfl

/-- Symmetry of the rational adjacency matrix is equivalent to symmetry of the integer arrow
matrix `N_{ij}`. -/
@[simp]
theorem isSymmetric_iff_arrows_isSymm (Q : GeneralizedQuiver m) :
    Q.IsSymmetric ↔ Q.arrows.IsSymm := by
  rw [isSymmetric_def, Matrix.IsSymm.ext_iff, Matrix.IsSymm.ext_iff]
  constructor
  · intro h i j
    have hij := h i j
    by_cases hμ : Q.mult j = Q.mult i
    · rw [adjMatrix_of_eq hμ, adjMatrix_of_eq hμ.symm, hμ] at hij
      have hne : ((Q.mult i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Q.mult i).ne_zero
      exact Int.cast_injective (div_left_inj₀ hne |>.mp hij)
    · rw [adjMatrix_of_ne hμ, adjMatrix_of_ne (Ne.symm hμ)] at hij
      exact Int.cast_injective hij
  · intro h i j
    have hij := h i j
    by_cases hμ : Q.mult j = Q.mult i
    · rw [adjMatrix_of_eq hμ, adjMatrix_of_eq hμ.symm, hμ, hij]
    · rw [adjMatrix_of_ne hμ, adjMatrix_of_ne (Ne.symm hμ), hij]

/-- A generalized quiver is a standard (once-around) quiver when every node has multiplicity `1`. -/
def IsStandard (Q : GeneralizedQuiver m) : Prop :=
  ∀ i : Fin m, Q.mult i = 1

/-- Explicit unfolding of `GeneralizedQuiver.IsStandard`. -/
lemma isStandard_def (Q : GeneralizedQuiver m) : Q.IsStandard ↔ ∀ i : Fin m, Q.mult i = 1 := Iff.rfl

/-- For a standard quiver (`μ_i = 1`), the adjacency matrix entries equal the integer arrow
counts. -/
lemma adjMatrix_of_isStandard {Q : GeneralizedQuiver m} (hQ : Q.IsStandard) (i j : Fin m) :
    Q.adjMatrix i j = (Q.arrows i j : ℚ) := by
  simp [adjMatrix_apply, hQ i, hQ j]

/-- Construct a standard (`μ_i = 1`) generalized quiver from an integer adjacency matrix. -/
def ofMatrix (C : Matrix (Fin m) (Fin m) ℤ) : GeneralizedQuiver m where
  mult := fun _ ↦ 1
  arrows := C
  signs := fun _ ↦ 1

@[simp]
lemma ofMatrix_mult (C : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) : (ofMatrix C).mult i = 1 := by
  rfl

@[simp]
lemma ofMatrix_arrows (C : Matrix (Fin m) (Fin m) ℤ) : (ofMatrix C).arrows = C := by rfl

@[simp]
lemma ofMatrix_signs (C : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) : (ofMatrix C).signs i = 1 := by
  rfl

lemma isStandard_ofMatrix (C : Matrix (Fin m) (Fin m) ℤ) : (ofMatrix C).IsStandard := fun _ ↦ rfl

/-- The integer diagonal weight `C_{ii} μ_i = N_{ii}` appearing in the sign and `t`-exponent. -/
def diagWeight (Q : GeneralizedQuiver m) (i : Fin m) : ℤ :=
  Q.arrows i i

/-- Explicit unfolding of `diagWeight`. -/
lemma diagWeight_def (Q : GeneralizedQuiver m) (i : Fin m) :
    Q.diagWeight i = Q.arrows i i := by rfl

/-- The rational product `C_{ii} μ_i` is the exact integer `diagWeight Q i`. -/
theorem adjMatrix_diag_mul_mult (Q : GeneralizedQuiver m) (i : Fin m) :
    Q.adjMatrix i i * (Q.mult i : ℚ) = (Q.diagWeight i : ℚ) := by
  have hne : ((Q.mult i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Q.mult i).ne_zero
  rw [adjMatrix_diag, diagWeight_def, div_mul_cancel₀ _ hne]

/-- For `ofMatrix`, `diagWeight` is `C i i`. -/
@[simp]
lemma diagWeight_ofMatrix (C : Matrix (Fin m) (Fin m) ℤ) (i : Fin m) :
    (ofMatrix C).diagWeight i = C i i := by rfl

/-- The integer quadratic weight `C_{ij} μ_i μ_j` appearing in the `q`-exponent of the generalized
quiver partition function. -/
def quadWeight (Q : GeneralizedQuiver m) (i j : Fin m) : ℤ :=
  if Q.mult i = Q.mult j then Q.arrows i j * (Q.mult i : ℤ)
  else Q.arrows i j * (Q.mult i : ℤ) * (Q.mult j : ℤ)

/-- Explicit unfolding of `quadWeight`. -/
lemma quadWeight_def (Q : GeneralizedQuiver m) (i j : Fin m) :
    Q.quadWeight i j =
      if Q.mult i = Q.mult j then Q.arrows i j * (Q.mult i : ℤ)
      else Q.arrows i j * (Q.mult i : ℤ) * (Q.mult j : ℤ) := by rfl

/-- Equal-multiplicity formula for `quadWeight`. -/
lemma quadWeight_of_eq {Q : GeneralizedQuiver m} {i j : Fin m} (h : Q.mult i = Q.mult j) :
    Q.quadWeight i j = Q.arrows i j * (Q.mult i : ℤ) := by
  simp [quadWeight_def, h]

/-- Unequal-multiplicity formula for `quadWeight`. -/
lemma quadWeight_of_ne {Q : GeneralizedQuiver m} {i j : Fin m} (h : Q.mult i ≠ Q.mult j) :
    Q.quadWeight i j = Q.arrows i j * (Q.mult i : ℤ) * (Q.mult j : ℤ) := by
  simp [quadWeight_def, h]

/-- On the diagonal, `quadWeight Q i i = N_{ii} μ_i`. -/
@[simp]
lemma quadWeight_diag (Q : GeneralizedQuiver m) (i : Fin m) :
    Q.quadWeight i i = Q.arrows i i * (Q.mult i : ℤ) := by
  simp [quadWeight_def]

/-- For a standard quiver (`μ_i = 1`), `quadWeight Q i j = N_{ij}`. -/
lemma quadWeight_of_isStandard {Q : GeneralizedQuiver m} (hQ : Q.IsStandard) (i j : Fin m) :
    Q.quadWeight i j = Q.arrows i j := by
  simp [quadWeight_def, hQ i, hQ j]

/-- Symmetry of `quadWeight` when `Q` is symmetric. -/
lemma quadWeight_symm {Q : GeneralizedQuiver m} (hQ : Q.IsSymmetric) (i j : Fin m) :
    Q.quadWeight j i = Q.quadWeight i j := by
  have hA : Q.arrows j i = Q.arrows i j := by
    have hs := (isSymmetric_iff_arrows_isSymm Q).mp hQ
    exact hs.apply i j
  by_cases hμ : Q.mult j = Q.mult i
  · rw [quadWeight_of_eq hμ, quadWeight_of_eq hμ.symm, hμ, hA]
  · rw [quadWeight_of_ne hμ, quadWeight_of_ne (Ne.symm hμ), hA]
    ring

/-- The rational product `C_{ij} μ_i μ_j` is the exact integer `quadWeight Q i j`. -/
theorem adjMatrix_mul_mult_mul_mult (Q : GeneralizedQuiver m) (i j : Fin m) :
    Q.adjMatrix i j * (Q.mult i : ℚ) * (Q.mult j : ℚ) = (Q.quadWeight i j : ℚ) := by
  by_cases hμ : Q.mult i = Q.mult j
  · rw [adjMatrix_of_eq hμ, quadWeight_of_eq hμ, hμ]
    have hne : ((Q.mult j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Q.mult j).ne_zero
    rw [div_mul_cancel₀ _ hne]
    push_cast
    ring
  · rw [adjMatrix_of_ne hμ, quadWeight_of_ne hμ]
    push_cast
    ring

/-- Total integer diagonal exponent `∑_i C_{ii} μ_i d_i` for a dimension vector `d`. -/
def diagExp (Q : GeneralizedQuiver m) (d : Fin m →₀ ℕ) : ℤ :=
  ∑ i : Fin m, Q.diagWeight i * (d i : ℤ)

/-- Explicit unfolding of `diagExp`. -/
lemma diagExp_def (Q : GeneralizedQuiver m) (d : Fin m →₀ ℕ) :
    Q.diagExp d = ∑ i : Fin m, Q.diagWeight i * (d i : ℤ) := by rfl

@[simp]
lemma diagExp_zero (Q : GeneralizedQuiver m) : Q.diagExp 0 = 0 := by
  simp [diagExp_def]

lemma diagExp_add (Q : GeneralizedQuiver m) (d₁ d₂ : Fin m →₀ ℕ) :
    Q.diagExp (d₁ + d₂) = Q.diagExp d₁ + Q.diagExp d₂ := by
  simp only [diagExp_def, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, mul_add,
    Finset.sum_add_distrib]

@[simp]
lemma diagExp_single (Q : GeneralizedQuiver m) (i : Fin m) (n : ℕ) :
    Q.diagExp (Finsupp.single i n) = Q.diagWeight i * (n : ℤ) := by
  classical
  simp [diagExp_def, Finsupp.single_apply]

/-- Integrality of the linear sign/homological exponent: the rational sum
`∑_i C_{ii} (μ_i d_i)` equals `(Q.diagExp d : ℚ)`. -/
theorem diagExp_cast_eq (Q : GeneralizedQuiver m) (d : Fin m →₀ ℕ) :
    (Q.diagExp d : ℚ) = ∑ i : Fin m, Q.adjMatrix i i * ((Q.mult i : ℚ) * (d i : ℚ)) := by
  rw [diagExp_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Int.cast_mul, Int.cast_natCast, ← mul_assoc, adjMatrix_diag_mul_mult]

/-- Total integer quadratic `q`-exponent `∑_{i, j} C_{ij} (μ_i d_i) (μ_j d_j)`. -/
def quadExp (Q : GeneralizedQuiver m) (d : Fin m →₀ ℕ) : ℤ :=
  ∑ i : Fin m, ∑ j : Fin m, Q.quadWeight i j * (d i : ℤ) * (d j : ℤ)

/-- Explicit unfolding of `quadExp`. -/
lemma quadExp_def (Q : GeneralizedQuiver m) (d : Fin m →₀ ℕ) :
    Q.quadExp d = ∑ i : Fin m, ∑ j : Fin m, Q.quadWeight i j * (d i : ℤ) * (d j : ℤ) := by rfl

@[simp]
lemma quadExp_zero (Q : GeneralizedQuiver m) : Q.quadExp 0 = 0 := by
  simp [quadExp_def]

@[simp]
lemma quadExp_single (Q : GeneralizedQuiver m) (i : Fin m) (n : ℕ) :
    Q.quadExp (Finsupp.single i n) = Q.quadWeight i i * (n : ℤ) ^ 2 := by
  classical
  simp [quadExp_def, Finsupp.single_apply, sq, mul_assoc]

/-- Integrality of the quadratic `q`-exponent: the rational quadratic form
`∑_{i,j} C_{ij} (μ_i d_i) (μ_j d_j)` equals `(Q.quadExp d : ℚ)`. -/
theorem quadExp_cast_eq (Q : GeneralizedQuiver m) (d : Fin m →₀ ℕ) :
    (Q.quadExp d : ℚ) =
      ∑ i : Fin m, ∑ j : Fin m,
        Q.adjMatrix i j * ((Q.mult i : ℚ) * (d i : ℚ)) * ((Q.mult j : ℚ) * (d j : ℚ)) := by
  rw [quadExp_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := adjMatrix_mul_mult_mul_mult Q i j
  calc
    ((Q.quadWeight i j * (d i : ℤ) * (d j : ℤ) : ℤ) : ℚ)
        = (Q.quadWeight i j : ℚ) * (d i : ℚ) * (d j : ℚ) := by push_cast; ring
    _ = Q.adjMatrix i j * (Q.mult i : ℚ) * (Q.mult j : ℚ) * (d i : ℚ) * (d j : ℚ) := by
        rw [← h]
    _ = Q.adjMatrix i j * ((Q.mult i : ℚ) * (d i : ℚ)) * ((Q.mult j : ℚ) * (d j : ℚ)) := by ring

/-- Increment of `quadExp` upon adding `1` to coordinate `i` of `d`, for a symmetric quiver `Q`. -/
theorem quadExp_add_single {Q : GeneralizedQuiver m} (hQ : Q.IsSymmetric)
    (d : Fin m →₀ ℕ) (i : Fin m) :
    Q.quadExp (d + Finsupp.single i 1) =
      Q.quadExp d + Q.quadWeight i i + 2 * ∑ j : Fin m, Q.quadWeight i j * (d j : ℤ) := by
  classical
  let e := Finsupp.single i 1
  have h1 : ∀ a b : Fin m,
      Q.quadWeight a b * ((d + e) a : ℤ) * ((d + e) b : ℤ) =
        Q.quadWeight a b * (d a : ℤ) * (d b : ℤ)
        + Q.quadWeight a b * (d a : ℤ) * (e b : ℤ)
        + Q.quadWeight a b * (e a : ℤ) * (d b : ℤ)
        + Q.quadWeight a b * (e a : ℤ) * (e b : ℤ) := by
    intro a b
    simp only [Finsupp.add_apply, Nat.cast_add]
    ring
  have hsplit : Q.quadExp (d + e) =
      (∑ a : Fin m, ∑ b : Fin m, Q.quadWeight a b * (d a : ℤ) * (d b : ℤ))
      + (∑ a : Fin m, ∑ b : Fin m, Q.quadWeight a b * (d a : ℤ) * (e b : ℤ))
      + (∑ a : Fin m, ∑ b : Fin m, Q.quadWeight a b * (e a : ℤ) * (d b : ℤ))
      + (∑ a : Fin m, ∑ b : Fin m, Q.quadWeight a b * (e a : ℤ) * (e b : ℤ)) := by
    rw [quadExp_def]
    simp only [h1, Finset.sum_add_distrib]
  have hR : ∑ a : Fin m, ∑ b : Fin m, Q.quadWeight a b * (d a : ℤ) * (e b : ℤ) =
      ∑ j : Fin m, Q.quadWeight i j * (d j : ℤ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [e, Finsupp.single_apply, quadWeight_symm hQ]
  have hL : ∑ a : Fin m, ∑ b : Fin m, Q.quadWeight a b * (e a : ℤ) * (d b : ℤ) =
      ∑ j : Fin m, Q.quadWeight i j * (d j : ℤ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [e, Finsupp.single_apply]
  have hC : ∑ a : Fin m, ∑ b : Fin m, Q.quadWeight a b * (e a : ℤ) * (e b : ℤ) =
      Q.quadWeight i i := by
    simp [e, Finsupp.single_apply]
  rw [hsplit, ← quadExp_def, hR, hL, hC]
  ring

/-- The framing shift `C_{ij} ↦ C_{ij} + f` (`f ∈ ℤ`) on a generalized quiver. -/
def frameShift (Q : GeneralizedQuiver m) (f : ℤ) : GeneralizedQuiver m where
  mult := Q.mult
  arrows := Matrix.of fun i j ↦
    if Q.mult i = Q.mult j then Q.arrows i j + f * (Q.mult i : ℤ)
    else Q.arrows i j + f
  signs := Q.signs

@[simp]
lemma frameShift_mult (Q : GeneralizedQuiver m) (f : ℤ) :
    (Q.frameShift f).mult = Q.mult := by rfl

@[simp]
lemma frameShift_signs (Q : GeneralizedQuiver m) (f : ℤ) :
    (Q.frameShift f).signs = Q.signs := by rfl

lemma frameShift_arrows (Q : GeneralizedQuiver m) (f : ℤ) :
    (Q.frameShift f).arrows = Matrix.of fun i j ↦
      if Q.mult i = Q.mult j then Q.arrows i j + f * (Q.mult i : ℤ)
      else Q.arrows i j + f := by rfl

lemma frameShift_arrows_apply (Q : GeneralizedQuiver m) (f : ℤ) (i j : Fin m) :
    (Q.frameShift f).arrows i j =
      if Q.mult i = Q.mult j then Q.arrows i j + f * (Q.mult i : ℤ)
      else Q.arrows i j + f := by rfl

@[simp]
lemma frameShift_diagWeight (Q : GeneralizedQuiver m) (f : ℤ) (i : Fin m) :
    (Q.frameShift f).diagWeight i = Q.diagWeight i + f * (Q.mult i : ℤ) := by
  simp [diagWeight_def, frameShift_arrows_apply]

lemma frameShift_diagExp (Q : GeneralizedQuiver m) (f : ℤ) (d : Fin m →₀ ℕ) :
    (Q.frameShift f).diagExp d = Q.diagExp d + f * ∑ i : Fin m, (Q.mult i : ℤ) * (d i : ℤ) := by
  simp only [diagExp_def, frameShift_diagWeight, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

lemma frameShift_quadWeight (Q : GeneralizedQuiver m) (f : ℤ) (i j : Fin m) :
    (Q.frameShift f).quadWeight i j =
      Q.quadWeight i j + f * (Q.mult i : ℤ) * (Q.mult j : ℤ) := by
  by_cases hμ : Q.mult i = Q.mult j
  · simp only [quadWeight_def, frameShift_mult, frameShift_arrows_apply, hμ, ↓reduceIte]
    ring
  · simp only [quadWeight_def, frameShift_mult, frameShift_arrows_apply, hμ, ↓reduceIte]
    ring

/-- Explicit entry formula for the shifted adjacency matrix: `C_{ij} ↦ C_{ij} + f`. -/
theorem frameShift_adjMatrix (Q : GeneralizedQuiver m) (f : ℤ) (i j : Fin m) :
    (Q.frameShift f).adjMatrix i j = Q.adjMatrix i j + (f : ℚ) := by
  by_cases hμ : Q.mult i = Q.mult j
  · have hne : ((Q.mult j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Q.mult j).ne_zero
    simp only [adjMatrix_apply, frameShift_mult, frameShift_arrows_apply, hμ, ↓reduceIte]
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hne]
  · simp only [adjMatrix_apply, frameShift_mult, frameShift_arrows_apply, hμ, ↓reduceIte]
    push_cast
    rfl

/-- Framing shift preserves symmetry of a generalized quiver. -/
theorem frameShift_isSymmetric {Q : GeneralizedQuiver m} (hQ : Q.IsSymmetric) (f : ℤ) :
    (Q.frameShift f).IsSymmetric := by
  rw [isSymmetric_def, Matrix.IsSymm.ext_iff]
  intro i j
  simp only [frameShift_adjMatrix]
  rw [hQ.apply i j]

/-- Framing shift adds `f * (∑_i μ_i d_i)^2` to `quadExp`. -/
theorem frameShift_quadExp (Q : GeneralizedQuiver m) (f : ℤ) (d : Fin m →₀ ℕ) :
    (Q.frameShift f).quadExp d =
      Q.quadExp d + f * (∑ i : Fin m, (Q.mult i : ℤ) * (d i : ℤ)) ^ 2 := by
  simp only [quadExp_def, frameShift_quadWeight]
  have h1 : ∀ i j : Fin m,
      (Q.quadWeight i j + f * (Q.mult i : ℤ) * (Q.mult j : ℤ)) * (d i : ℤ) * (d j : ℤ) =
        Q.quadWeight i j * (d i : ℤ) * (d j : ℤ)
        + f * (((Q.mult i : ℤ) * (d i : ℤ)) * ((Q.mult j : ℤ) * (d j : ℤ))) := by
    intro i j; ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]

end GeneralizedQuiver

section QPochhammerSplitting

variable {A : Type*} [CommRing A]

/-- Multi-step splitting identity for finite `q`-Pochhammer symbols:
`(a; q)_{μ * d} = ∏_{k < μ} (a * q^k; q^μ)_d`. -/
theorem qPochhammer_mul_eq_prod (a q : A) (μ d : ℕ) :
    qPochhammer a q (μ * d) =
      ∏ k ∈ Finset.range μ, qPochhammer (a * q ^ k) (q ^ μ) d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ, qPochhammer_add, ih]
    have hsplit : ∏ k ∈ Finset.range μ, qPochhammer (a * q ^ k) (q ^ μ) (d + 1) =
        (∏ k ∈ Finset.range μ, qPochhammer (a * q ^ k) (q ^ μ) d) *
          ∏ k ∈ Finset.range μ, (1 - a * q ^ k * (q ^ μ) ^ d) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [qPochhammer_succ_right]
    rw [hsplit]
    congr 1
    rw [qPochhammer_def]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← pow_mul]
    ring

/-- Specialization of `qPochhammer_mul_eq_prod` to base `q^2`:
`(a; q^2)_{μ * d} = ∏_{k < μ} (a * q^{2k}; q^{2μ})_d`. -/
theorem qPochhammer_sq_mul_eq_prod (a q : A) (μ d : ℕ) :
    qPochhammer a (q ^ 2) (μ * d) =
      ∏ k ∈ Finset.range μ, qPochhammer (a * q ^ (2 * k)) (q ^ (2 * μ)) d := by
  rw [qPochhammer_mul_eq_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, ← pow_mul]

/-- Factoring out the top residue class `k = μ - 1` (for `μ ≥ 1`) splits
`(a q^2; q^2)_{μ d}` into `(a q^{2μ}; q^{2μ})_d * ∏_{k = 1}^{μ - 1} (a q^{2k}; q^{2μ})_d`. -/
theorem qPochhammer_sq_mul_split_top (a q : A) (μ : ℕ+) (d : ℕ) :
    qPochhammer (a * q ^ 2) (q ^ 2) ((μ : ℕ) * d) =
      qPochhammer (a * q ^ (2 * (μ : ℕ))) (q ^ (2 * (μ : ℕ))) d *
        ∏ k ∈ Finset.Ico 1 (μ : ℕ), qPochhammer (a * q ^ (2 * k)) (q ^ (2 * (μ : ℕ))) d := by
  rw [qPochhammer_sq_mul_eq_prod]
  have hμ : 0 < (μ : ℕ) := μ.pos
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hμ.ne'
  rw [hr, Finset.prod_range_succ, mul_comm]
  congr 1
  · congr 1
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  · rw [Finset.prod_Ico_eq_prod_range]
    have hsub : r + 1 - 1 = r := by omega
    rw [hsub]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 1
    rw [mul_assoc, ← pow_add]
    congr 2
    omega

end QPochhammerSplitting

section PartitionFunctions

variable {K : Type*} [Field K] {m : ℕ}

/-- Nonvanishing condition on `q`-Pochhammer denominators: `q^(2k) ≠ 1` for all `k ≥ 1`. -/
def IsQGeneric (q : Kˣ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (q : K) ^ (2 * k) ≠ 1

/-- Explicit unfolding of `IsQGeneric`. -/
lemma isQGeneric_iff (q : Kˣ) :
    IsQGeneric q ↔ ∀ k : ℕ, 1 ≤ k → (q : K) ^ (2 * k) ≠ 1 := Iff.rfl

/-- Application lemma for `IsQGeneric`. -/
lemma IsQGeneric.pow_two_mul_ne_one {q : Kˣ} (hq : IsQGeneric q) {k : ℕ} (hk : 1 ≤ k) :
    (q : K) ^ (2 * k) ≠ 1 :=
  hq k hk

/-- Joint nonvanishing condition ensuring both `(q^2; q^2)_n ≠ 0` and
`(-q^{2k} t^σ; q^{2μ})_n ≠ 0` for all `k ≥ 1, σ ∈ {±1}`. -/
def IsQTGeneric (q t : Kˣ) : Prop :=
  IsQGeneric q ∧ ∀ (k : ℕ) (σ : ℤˣ), 1 ≤ k → -((q : K) ^ (2 * k)) * (t : K) ^ (σ : ℤ) ≠ 1

/-- Explicit unfolding of `IsQTGeneric`. -/
lemma isQTGeneric_iff (q t : Kˣ) :
    IsQTGeneric q t ↔
      IsQGeneric q ∧ ∀ (k : ℕ) (σ : ℤˣ), 1 ≤ k → -((q : K) ^ (2 * k)) * (t : K) ^ (σ : ℤ) ≠ 1 :=
  Iff.rfl

/-- Projection to `IsQGeneric`. -/
lemma IsQTGeneric.isQGeneric {q t : Kˣ} (hqt : IsQTGeneric q t) : IsQGeneric q := hqt.1

/-- At the unrefined specialization `t = -1`, `IsQGeneric q` suffices for `IsQTGeneric q (-1)`. -/
theorem IsQGeneric.isQTGeneric_neg_one {q : Kˣ} (hq : IsQGeneric q) : IsQTGeneric q (-1) := by
  refine ⟨hq, fun k σ hk ↦ ?_⟩
  have hσ : ((-1 : Kˣ) : K) ^ (σ : ℤ) = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rw [hσ, mul_neg_one, neg_neg]
  exact hq k hk

/-- Under `IsQGeneric q`, every self `q`-Pochhammer symbol `(q^(2μ); q^(2μ))_d` is nonzero. -/
theorem qPochhammer_self_ne_zero_of_isQGeneric {q : Kˣ} (hq : IsQGeneric q) (μ : ℕ+) (d : ℕ) :
    qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) d ≠ 0 := by
  rw [qPochhammer_def]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  rw [sub_ne_zero, ← pow_succ', ← pow_mul]
  have hpos : 1 ≤ (μ : ℕ) * (k + 1) := Nat.mul_pos μ.pos (Nat.succ_pos k)
  have hne := hq ((μ : ℕ) * (k + 1)) hpos
  rw [← mul_assoc] at hne
  exact hne.symm

/-- Under `IsQGeneric q`, `(q^2; q^2)_n ≠ 0` for all `n`. -/
theorem qPochhammer_sq_ne_zero_of_isQGeneric {q : Kˣ} (hq : IsQGeneric q) (n : ℕ) :
    qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) n ≠ 0 := by
  simpa using qPochhammer_self_ne_zero_of_isQGeneric hq 1 n

/-- Under `IsQTGeneric q t`, every numerator/denominator factor `(-q^{2μ} t^σ; q^{2μ})_d` is
nonzero. -/
theorem qPochhammer_refined_ne_zero_of_isQTGeneric {q t : Kˣ} (hqt : IsQTGeneric q t)
    (μ : ℕ+) (σ : ℤˣ) (d : ℕ) :
    qPochhammer (-((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ))
      ((q : K) ^ (2 * (μ : ℕ))) d ≠ 0 := by
  rw [qPochhammer_def]
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
  rw [sub_ne_zero]
  have hpos : 1 ≤ (μ : ℕ) * (k + 1) := Nat.mul_pos μ.pos (Nat.succ_pos k)
  have hne := hqt.2 ((μ : ℕ) * (k + 1)) σ hpos
  have hexp :
      -((q : K) ^ (2 * ((μ : ℕ) * (k + 1)))) * (t : K) ^ (σ : ℤ) =
        (-((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ)) *
          ((q : K) ^ (2 * (μ : ℕ))) ^ k := by
    rw [show 2 * ((μ : ℕ) * (k + 1)) = 2 * (μ : ℕ) + 2 * (μ : ℕ) * k by ring, pow_add, pow_mul]
    ring
  rw [← hexp]
  exact hne.symm

/-- The single-node refined factor
`(-q^2 t^σ; q^2)_{μ d} / ((q^2; q^2)_{μ d} * (-q^{2μ} t^σ; q^{2μ})_d)`
for a basic disk of multiplicity `μ` and sign `σ`. -/
noncomputable def refinedFactor (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) (d : ℕ) : K :=
  qPochhammer (-((q : K) ^ 2) * (t : K) ^ (σ : ℤ)) ((q : K) ^ 2) ((μ : ℕ) * d) /
    (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) ((μ : ℕ) * d) *
      qPochhammer (-((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ))
        ((q : K) ^ (2 * (μ : ℕ))) d)

/-- Explicit unfolding of `refinedFactor`. -/
lemma refinedFactor_def (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) (d : ℕ) :
    refinedFactor μ σ q t d =
      qPochhammer (-((q : K) ^ 2) * (t : K) ^ (σ : ℤ)) ((q : K) ^ 2) ((μ : ℕ) * d) /
        (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) ((μ : ℕ) * d) *
          qPochhammer (-((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ))
            ((q : K) ^ (2 * (μ : ℕ))) d) := by rfl

@[simp]
lemma refinedFactor_zero (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) :
    refinedFactor μ σ q t 0 = 1 := by
  simp [refinedFactor_def]

/-- For a once-around node (`μ = 1`), the numerator and second denominator of `refinedFactor`
cancel whenever `(-q^2 t^σ; q^2)_d ≠ 0`, leaving `(q^2; q^2)_d⁻¹`. -/
theorem refinedFactor_one (σ : ℤˣ) (q t : Kˣ) (d : ℕ)
    (ht : qPochhammer (-((q : K) ^ 2) * (t : K) ^ (σ : ℤ)) ((q : K) ^ 2) d ≠ 0) :
    refinedFactor 1 σ q t d = (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) d)⁻¹ := by
  simp only [refinedFactor_def, PNat.val_ofNat, one_mul, mul_one]
  rw [mul_comm (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) d),
    div_mul_eq_div_div, div_self ht, one_div]

/-- At `t = -1`, `refinedFactor` reduces to the unrefined denominator `(q^{2μ}; q^{2μ})_d⁻¹`
whenever `(q^2; q^2)_{μ d} ≠ 0`. -/
theorem refinedFactor_neg_one (μ : ℕ+) (σ : ℤˣ) (q : Kˣ) (d : ℕ)
    (hq : qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) ((μ : ℕ) * d) ≠ 0) :
    refinedFactor μ σ q (-1) d =
      (qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) d)⁻¹ := by
  have hσ : ((-1 : Kˣ) : K) ^ (σ : ℤ) = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  simp only [refinedFactor_def, hσ, mul_neg_one, neg_neg]
  rw [div_mul_eq_div_div, div_self hq, one_div]

/-- Product cancellation identity for `refinedFactor`: cancelling the top residue class
`(-q^{2μ} t^σ; q^{2μ})_d` expresses `refinedFactor` directly as a product over intermediate
residue classes `1 ≤ k < μ`. -/
theorem refinedFactor_eq_prod_div (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) (d : ℕ)
    (ht : qPochhammer (-((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ))
      ((q : K) ^ (2 * (μ : ℕ))) d ≠ 0) :
    refinedFactor μ σ q t d =
      (∏ k ∈ Finset.Ico 1 (μ : ℕ),
        qPochhammer (-((t : K) ^ (σ : ℤ)) * (q : K) ^ (2 * k))
          ((q : K) ^ (2 * (μ : ℕ))) d) /
        qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) ((μ : ℕ) * d) := by
  have hnum :
      qPochhammer (-((q : K) ^ 2) * (t : K) ^ (σ : ℤ)) ((q : K) ^ 2) ((μ : ℕ) * d) =
        qPochhammer (-((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ))
          ((q : K) ^ (2 * (μ : ℕ))) d *
          ∏ k ∈ Finset.Ico 1 (μ : ℕ),
            qPochhammer (-((t : K) ^ (σ : ℤ)) * (q : K) ^ (2 * k))
              ((q : K) ^ (2 * (μ : ℕ))) d := by
    have h := qPochhammer_sq_mul_split_top (-((t : K) ^ (σ : ℤ))) (q : K) μ d
    have h1 : -((t : K) ^ (σ : ℤ)) * (q : K) ^ 2 = -((q : K) ^ 2) * (t : K) ^ (σ : ℤ) := by ring
    have h2 : -((t : K) ^ (σ : ℤ)) * (q : K) ^ (2 * (μ : ℕ)) =
        -((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ) := by ring
    rwa [h1, h2] at h
  rw [refinedFactor_def, hnum, mul_comm (qPochhammer ((q : K) ^ 2) _ _),
    mul_div_mul_left _ _ ht]

/-- Separation of the unrefined denominator `(q^{2μ}; q^{2μ})_d⁻¹` from the refinement ratio
`∏_{k = 1}^{μ - 1} (-q^{2k} t^σ; q^{2μ})_d / (q^{2k}; q^{2μ})_d`. -/
theorem refinedFactor_eq_unrefined_mul_ratio (μ : ℕ+) (σ : ℤˣ) (q t : Kˣ) (d : ℕ)
    (ht : qPochhammer (-((q : K) ^ (2 * (μ : ℕ))) * (t : K) ^ (σ : ℤ))
      ((q : K) ^ (2 * (μ : ℕ))) d ≠ 0) :
    refinedFactor μ σ q t d =
      (qPochhammer ((q : K) ^ (2 * (μ : ℕ))) ((q : K) ^ (2 * (μ : ℕ))) d)⁻¹ *
        ∏ k ∈ Finset.Ico 1 (μ : ℕ),
          (qPochhammer (-((t : K) ^ (σ : ℤ)) * (q : K) ^ (2 * k))
            ((q : K) ^ (2 * (μ : ℕ))) d /
          qPochhammer ((q : K) ^ (2 * k)) ((q : K) ^ (2 * (μ : ℕ))) d) := by
  rw [refinedFactor_eq_prod_div μ σ q t d ht]
  have hden := qPochhammer_sq_mul_split_top (1 : K) (q : K) μ d
  simp only [one_mul] at hden
  rw [hden, Finset.prod_div_distrib, inv_mul_eq_div, div_mul_eq_div_div, div_right_comm]

/-- Explicit evaluation of `refinedFactor` for a single twice-wrapped disk (`μ = 2`, `d = 1`),
yielding `(1 + q^2 t^σ) / ((1 - q^2)(1 - q^4))`. -/
theorem refinedFactor_two_one (σ : ℤˣ) (q t : Kˣ)
    (ht : 1 + (q : K) ^ 4 * (t : K) ^ (σ : ℤ) ≠ 0) :
    refinedFactor 2 σ q t 1 =
      (1 + (q : K) ^ 2 * (t : K) ^ (σ : ℤ)) / ((1 - (q : K) ^ 2) * (1 - (q : K) ^ 4)) := by
  have ht' :
      qPochhammer (-((q : K) ^ (2 * ((2 : ℕ+) : ℕ))) * (t : K) ^ (σ : ℤ))
        ((q : K) ^ (2 * ((2 : ℕ+) : ℕ))) 1 ≠ 0 := by
    rw [qPochhammer_one]
    have : 1 - -((q : K) ^ (2 * ((2 : ℕ+) : ℕ))) * (t : K) ^ (σ : ℤ) =
        1 + (q : K) ^ 4 * (t : K) ^ (σ : ℤ) := by norm_num
    rw [this]
    exact ht
  rw [refinedFactor_eq_prod_div 2 σ q t 1 ht']
  have hIco : Finset.Ico 1 ((2 : ℕ+) : ℕ) = {1} := by decide
  rw [hIco, Finset.prod_singleton, qPochhammer_one]
  have hden : qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (((2 : ℕ+) : ℕ) * 1) =
      (1 - (q : K) ^ 2) * (1 - (q : K) ^ 4) := by
    change qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) 2 = _
    rw [qPochhammer_succ_right, qPochhammer_one]
    ring
  rw [hden]
  congr 1
  ring

/-- The coefficient of `x^d` in the unrefined generalized quiver partition function `P_Q(x; q)`. -/
noncomputable def GeneralizedQuiver.unrefinedCoeff (Q : GeneralizedQuiver m) (q : Kˣ)
    (d : Fin m →₀ ℕ) : K :=
  (-1 : K) ^ (Q.diagExp d) * (q : K) ^ (Q.quadExp d) *
    ∏ i : Fin m, (qPochhammer ((q : K) ^ (2 * (Q.mult i : ℕ)))
      ((q : K) ^ (2 * (Q.mult i : ℕ))) (d i))⁻¹

/-- Explicit unfolding of `GeneralizedQuiver.unrefinedCoeff`. -/
lemma GeneralizedQuiver.unrefinedCoeff_def (Q : GeneralizedQuiver m) (q : Kˣ)
    (d : Fin m →₀ ℕ) :
    Q.unrefinedCoeff q d =
      (-1 : K) ^ (Q.diagExp d) * (q : K) ^ (Q.quadExp d) *
        ∏ i : Fin m, (qPochhammer ((q : K) ^ (2 * (Q.mult i : ℕ)))
          ((q : K) ^ (2 * (Q.mult i : ℕ))) (d i))⁻¹ := by rfl

@[simp]
lemma GeneralizedQuiver.unrefinedCoeff_zero (Q : GeneralizedQuiver m) (q : Kˣ) :
    Q.unrefinedCoeff q 0 = 1 := by
  simp [unrefinedCoeff_def]

/-- The unrefined generalized quiver partition function `P_Q(x; q)` as a formal multivariate
power series. -/
noncomputable def GeneralizedQuiver.partitionFunction (Q : GeneralizedQuiver m) (q : Kˣ) :
    MvPowerSeries (Fin m) K :=
  fun d ↦ Q.unrefinedCoeff q d

/-- Coefficient formula for `GeneralizedQuiver.partitionFunction`. -/
@[simp]
lemma GeneralizedQuiver.coeff_partitionFunction (Q : GeneralizedQuiver m) (q : Kˣ)
    (d : Fin m →₀ ℕ) :
    MvPowerSeries.coeff d (Q.partitionFunction q) = Q.unrefinedCoeff q d := by rfl

/-- Constant term of `P_Q(x; q)` is `1`. -/
@[simp]
lemma GeneralizedQuiver.constantCoeff_partitionFunction (Q : GeneralizedQuiver m) (q : Kˣ) :
    MvPowerSeries.constantCoeff (Q.partitionFunction q) = 1 := by
  change Q.unrefinedCoeff q 0 = 1
  exact unrefinedCoeff_zero Q q

/-- The coefficient of `x^d` in the refined generalized quiver partition function
`P_{Q,t}(x; q)`. -/
noncomputable def GeneralizedQuiver.refinedCoeff (Q : GeneralizedQuiver m) (q t : Kˣ)
    (d : Fin m →₀ ℕ) : K :=
  (-1 : K) ^ (Q.diagExp d) * (q : K) ^ (Q.quadExp d) *
    ∏ i : Fin m, refinedFactor (Q.mult i) (Q.signs i) q t (d i)

/-- Explicit unfolding of `GeneralizedQuiver.refinedCoeff`. -/
lemma GeneralizedQuiver.refinedCoeff_def (Q : GeneralizedQuiver m) (q t : Kˣ)
    (d : Fin m →₀ ℕ) :
    Q.refinedCoeff q t d =
      (-1 : K) ^ (Q.diagExp d) * (q : K) ^ (Q.quadExp d) *
        ∏ i : Fin m, refinedFactor (Q.mult i) (Q.signs i) q t (d i) := by rfl

@[simp]
lemma GeneralizedQuiver.refinedCoeff_zero (Q : GeneralizedQuiver m) (q t : Kˣ) :
    Q.refinedCoeff q t 0 = 1 := by
  simp [refinedCoeff_def]

/-- The refined generalized quiver partition function `P_{Q,t}(x; q)` as a formal multivariate
power series. -/
noncomputable def GeneralizedQuiver.refinedPartitionFunction (Q : GeneralizedQuiver m)
    (q t : Kˣ) : MvPowerSeries (Fin m) K :=
  fun d ↦ Q.refinedCoeff q t d

/-- Coefficient formula for `GeneralizedQuiver.refinedPartitionFunction`. -/
@[simp]
lemma GeneralizedQuiver.coeff_refinedPartitionFunction (Q : GeneralizedQuiver m) (q t : Kˣ)
    (d : Fin m →₀ ℕ) :
    MvPowerSeries.coeff d (Q.refinedPartitionFunction q t) = Q.refinedCoeff q t d := by rfl

/-- Constant term of `P_{Q,t}(x; q)` is `1`. -/
@[simp]
lemma GeneralizedQuiver.constantCoeff_refinedPartitionFunction (Q : GeneralizedQuiver m)
    (q t : Kˣ) :
    MvPowerSeries.constantCoeff (Q.refinedPartitionFunction q t) = 1 := by
  change Q.refinedCoeff q t 0 = 1
  exact refinedCoeff_zero Q q t

/-- Setting `t = -1` in the refined generalized quiver partition function recovers the unrefined
partition function `P_{Q, t = -1}(x; q) = P_Q(x; q)` for generic `q`. -/
theorem GeneralizedQuiver.refinedPartitionFunction_neg_one (Q : GeneralizedQuiver m)
    {q : Kˣ} (hq : IsQGeneric q) :
    Q.refinedPartitionFunction q (-1) = Q.partitionFunction q := by
  ext d
  simp only [coeff_refinedPartitionFunction, coeff_partitionFunction,
    refinedCoeff_def, unrefinedCoeff_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact refinedFactor_neg_one (Q.mult i) (Q.signs i) q (d i)
    (qPochhammer_sq_ne_zero_of_isQGeneric hq ((Q.mult i : ℕ) * d i))

/-- Parity identity for symmetric integer quadratic forms:
`∑_{i, j} C_{ij} d_i d_j ≡ ∑_i C_{ii} d_i (mod 2)`. -/
theorem sum_symm_quad_parity {C : Matrix (Fin m) (Fin m) ℤ} (hC : C.IsSymm)
    (d : Fin m →₀ ℕ) :
    Even (∑ i : Fin m, ∑ j : Fin m, C i j * (d i : ℤ) * (d j : ℤ) -
      ∑ i : Fin m, C i i * (d i : ℤ)) := by
  have hdiagEq :
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 = p.2),
          C p.1 p.2 * (d p.1 : ℤ) * (d p.2 : ℤ) =
        ∑ i : Fin m, C i i * (d i : ℤ) * (d i : ℤ) := by
    refine (Finset.sum_bij (fun i _ ↦ (i, i)) ?_ ?_ ?_ ?_).symm
    · intro i _; simp
    · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩
    · intro i _; rfl
  have hsplit :
      ∑ i : Fin m, ∑ j : Fin m, C i j * (d i : ℤ) * (d j : ℤ) =
        ∑ i : Fin m, C i i * (d i : ℤ) * (d i : ℤ) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2),
            C p.1 p.2 * (d p.1 : ℤ) * (d p.2 : ℤ) := by
    rw [← Fintype.sum_prod_type']
    have hpart :=
      (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m × Fin m)))
        (p := fun p : Fin m × Fin m ↦ p.1 = p.2)
        (f := fun p ↦ C p.1 p.2 * (d p.1 : ℤ) * (d p.2 : ℤ))).symm
    rw [hpart, hdiagEq]
  rw [hsplit]
  have hdiag : Even (∑ i : Fin m, C i i * (d i : ℤ) * (d i : ℤ) -
      ∑ i : Fin m, C i i * (d i : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun i _ ↦ ?_
    have hfactor : C i i * (d i : ℤ) * (d i : ℤ) - C i i * (d i : ℤ) =
        C i i * ((d i : ℤ) * ((d i : ℤ) - 1)) := by ring
    rw [hfactor]
    have hprod : Even ((d i : ℤ) * ((d i : ℤ) - 1)) := by
      rcases Int.even_or_odd (d i : ℤ) with he | ho
      · exact he.mul_right _
      · exact (ho.sub_odd odd_one).mul_left _
    exact hprod.mul_left _
  have hoff : Even (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2),
      C p.1 p.2 * (d p.1 : ℤ) * (d p.2 : ℤ)) := by
    have hltgt :
        Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2) =
          Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2) ∪
            Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ne_iff_lt_or_gt]
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2))
        (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact lt_asymm h1 h2
    rw [hltgt, Finset.sum_union hdisj]
    have hswap :
        ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1),
            C p.1 p.2 * (d p.1 : ℤ) * (d p.2 : ℤ) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
            C p.1 p.2 * (d p.1 : ℤ) * (d p.2 : ℤ) := by
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨(p.2, p.1), by simp [hp], rfl⟩
      · intro p _
        have hsym : C p.2 p.1 = C p.1 p.2 := hC.apply p.1 p.2
        rw [hsym]
        ring
    rw [hswap, ← two_mul]
    exact even_two_mul _
  have hrearr :
      ∑ i : Fin m, C i i * (d i : ℤ) * (d i : ℤ) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2),
            C p.1 p.2 * (d p.1 : ℤ) * (d p.2 : ℤ) -
          ∑ i : Fin m, C i i * (d i : ℤ) =
        (∑ i : Fin m, C i i * (d i : ℤ) * (d i : ℤ) - ∑ i : Fin m, C i i * (d i : ℤ)) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2),
            C p.1 p.2 * (d p.1 : ℤ) * (d p.2 : ℤ) := by ring
  rw [hrearr]
  exact hdiag.add hoff

/-- Sign equality `(-1)^(d · C · d) = (-1)^(∑ C_{ii} d_i)` for a symmetric integer matrix `C`. -/
theorem neg_one_zpow_symm_quad {C : Matrix (Fin m) (Fin m) ℤ} (hC : C.IsSymm)
    (d : Fin m →₀ ℕ) :
    (-1 : K) ^ (∑ i : Fin m, ∑ j : Fin m, C i j * (d i : ℤ) * (d j : ℤ)) =
      (-1 : K) ^ (∑ i : Fin m, C i i * (d i : ℤ)) := by
  obtain ⟨k, hk⟩ := sum_symm_quad_parity hC d
  have heq : ∑ i : Fin m, ∑ j : Fin m, C i j * (d i : ℤ) * (d j : ℤ) =
      (∑ i : Fin m, C i i * (d i : ℤ)) + 2 * k := by linarith
  rw [heq, zpow_add₀ (by norm_num : (-1 : K) ≠ 0), zpow_mul]
  norm_num

/-- For a symmetric standard quiver (`μ_i = 1`) and generic `q`, `unrefinedCoeff` coincides with
the motivic generating series coefficient `(-q)^{d · C · d} * ∏_i (q^2; q^2)_{d_i}⁻¹`. -/
theorem GeneralizedQuiver.standardQuiver_unrefinedCoeff_eq_efimov {Q : GeneralizedQuiver m}
    (hSym : Q.IsSymmetric) (hStd : Q.IsStandard) {q : Kˣ} (hq : IsQGeneric q)
    (d : Fin m →₀ ℕ) :
    Q.unrefinedCoeff q d =
      (-(q : K)) ^ (∑ i : Fin m, ∑ j : Fin m, Q.arrows i j * (d i : ℤ) * (d j : ℤ)) *
        ∏ i : Fin m, (qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (d i))⁻¹ := by
  have hA : Q.arrows.IsSymm := (isSymmetric_iff_arrows_isSymm Q).mp hSym
  have hdiag : Q.diagExp d = ∑ i : Fin m, Q.arrows i i * (d i : ℤ) := rfl
  have hquad : Q.quadExp d =
      ∑ i : Fin m, ∑ j : Fin m, Q.arrows i j * (d i : ℤ) * (d j : ℤ) := by
    simp [quadExp_def, quadWeight_of_isStandard hStd]
  rw [unrefinedCoeff_def, hdiag, hquad, ← neg_one_zpow_symm_quad hA d, ← mul_zpow, neg_one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ eq_inv_of_mul_eq_one_left ?_
  simp only [hStd i, PNat.val_ofNat, mul_one]
  exact inv_mul_cancel₀ (qPochhammer_sq_ne_zero_of_isQGeneric hq (d i))

/-- For a standard quiver (`μ_i = 1`), the refined partition function coincides with the
unrefined partition function whenever `(-q^2 t^{σ_i}; q^2)_n ≠ 0` for all `i, n`. -/
theorem GeneralizedQuiver.standardQuiver_refinedPartitionFunction_eq {Q : GeneralizedQuiver m}
    (hStd : Q.IsStandard) (q t : Kˣ)
    (ht : ∀ (i : Fin m) (n : ℕ),
      qPochhammer (-((q : K) ^ 2) * (t : K) ^ ((Q.signs i : ℤ))) ((q : K) ^ 2) n ≠ 0) :
    Q.refinedPartitionFunction q t = Q.partitionFunction q := by
  ext d
  simp only [coeff_refinedPartitionFunction, coeff_partitionFunction,
    refinedCoeff_def, unrefinedCoeff_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hμ := hStd i
  rw [hμ]
  simpa using refinedFactor_one (Q.signs i) q t (d i) (ht i (d i))

/-- Change-of-variables data `(a_i, q_i)` associating each node of a generalized quiver to
knot homology `(a, q, t)` degrees. -/
@[ext]
structure KnotChangeOfVars (m : ℕ) where
  /-- Homology `a`-degree `a_i` of basic disk `i`. -/
  aDeg : Fin m → ℤ
  /-- Invariant self-linking / 4-chain intersection `q_i` of basic disk `i`. -/
  qDeg : Fin m → ℤ

/-- The single-variable specialization of the refined generalized quiver partition function
under `x_i = x^{μ_i} q^{q_i - C_{ii} μ_i} a^{a_i} (-t)^{C_{ii} μ_i}`: coefficient of `x^r` for
a given symmetric coloring `r : ℕ`. -/
noncomputable def GeneralizedQuiver.specializedCoeff (Q : GeneralizedQuiver m)
    (cv : KnotChangeOfVars m) (a q t : Kˣ) (r : ℕ) : K :=
  ∑ d ∈ (Finset.univ.pi fun _ : Fin m ↦ Finset.range (r + 1)).filter
      (fun d ↦ ∑ i : Fin m, (Q.mult i : ℕ) * d i (Finset.mem_univ i) = r),
    Q.refinedCoeff q t (Finsupp.equivFunOnFinite.symm fun i ↦ d i (Finset.mem_univ i)) *
      ∏ i : Fin m,
        (((q : K) ^ (cv.qDeg i - Q.diagWeight i) * (a : K) ^ (cv.aDeg i) *
          (-(t : K)) ^ (Q.diagWeight i)) ^ (d i (Finset.mem_univ i)))

/-- Explicit unfolding of `GeneralizedQuiver.specializedCoeff`. -/
lemma GeneralizedQuiver.specializedCoeff_def (Q : GeneralizedQuiver m)
    (cv : KnotChangeOfVars m) (a q t : Kˣ) (r : ℕ) :
    Q.specializedCoeff cv a q t r =
      ∑ d ∈ (Finset.univ.pi fun _ : Fin m ↦ Finset.range (r + 1)).filter
          (fun d ↦ ∑ i : Fin m, (Q.mult i : ℕ) * d i (Finset.mem_univ i) = r),
        Q.refinedCoeff q t (Finsupp.equivFunOnFinite.symm fun i ↦ d i (Finset.mem_univ i)) *
          ∏ i : Fin m,
            (((q : K) ^ (cv.qDeg i - Q.diagWeight i) * (a : K) ^ (cv.aDeg i) *
              (-(t : K)) ^ (Q.diagWeight i)) ^ (d i (Finset.mem_univ i))) := by rfl

/-- Constant term (`r = 0`) of `specializedCoeff` is always `1`. -/
@[simp]
theorem GeneralizedQuiver.specializedCoeff_zero (Q : GeneralizedQuiver m)
    (cv : KnotChangeOfVars m) (a q t : Kˣ) :
    Q.specializedCoeff cv a q t 0 = 1 := by
  classical
  rw [specializedCoeff_def]
  let d0 : ∀ i : Fin m, i ∈ Finset.univ → ℕ := fun _ _ ↦ 0
  have hd0_mem :
      d0 ∈ (Finset.univ.pi fun _ : Fin m ↦ Finset.range (0 + 1)).filter
        (fun d ↦ ∑ i : Fin m, (Q.mult i : ℕ) * d i (Finset.mem_univ i) = 0) := by
    simp [d0]
  rw [Finset.sum_eq_single d0]
  · have hzero : (Finsupp.equivFunOnFinite.symm fun i ↦ d0 i (Finset.mem_univ i)) = 0 := by
      ext i; rfl
    simp [d0, hzero]
  · intro d hd hne
    exfalso
    apply hne
    simp only [Finset.mem_filter, Finset.mem_pi, Finset.mem_range] at hd
    funext i hi
    exact Nat.lt_one_iff.mp (hd.1 i hi)
  · intro hnot
    exact absurd hd0_mem hnot

/-- Every characteristic-zero field admits generic `(q, t)` parameters (`q = 2`, `t = 1`),
witnessing non-vacuity of `IsQTGeneric` in characteristic zero. -/
theorem exists_isQTGeneric_of_charZero [CharZero K] : ∃ q t : Kˣ, IsQTGeneric q t := by
  have h2 : (2 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0)
  refine ⟨Units.mk0 (2 : K) h2, 1, (isQTGeneric_iff _ _).mpr ⟨(isQGeneric_iff _).mpr fun k hk ↦ ?_,
    fun k σ hk ↦ ?_⟩⟩
  · simp only [Units.val_mk0]
    intro heq
    have hnat : (2 : ℕ) ^ (2 * k) = 1 := Nat.cast_injective (R := K) (by simpa using heq)
    have hge : 4 ≤ 2 ^ (2 * k) :=
      calc 4 = 2 ^ (2 * 1) := by decide
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · simp only [Units.val_one, one_zpow, mul_one, Units.val_mk0]
    intro heq
    have h0 : (((2 ^ (2 * k) + 1 : ℕ) : K)) = 0 := by
      push_cast
      calc (2 : K) ^ (2 * k) + 1 = (2 : K) ^ (2 * k) + (-(2 : K) ^ (2 * k)) := by rw [heq]
        _ = 0 := by ring
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) h0

/-- Generalized knots-quivers correspondence over a characteristic-zero field `K` for a family of
symmetrically colored HOMFLY-PT superpolynomials `P_r(a, q, t)`: `K` has characteristic zero and
there exists a symmetric generalized quiver `Q` and change-of-variables data `cv` whose
specialized refined partition function reproduces `P_r(a, q, t) / (q^2; q^2)_r` at every symmetric
coloring `r` for generic `(q, t)`. -/
def GeneralizedKnotQuiverConjecture (P : ℕ → Kˣ → Kˣ → Kˣ → K) : Prop :=
  CharZero K ∧
    ∃ (m : ℕ) (Q : GeneralizedQuiver m) (cv : KnotChangeOfVars m),
      Q.IsSymmetric ∧
        ∀ (a q t : Kˣ) (r : ℕ), IsQTGeneric q t →
          Q.specializedCoeff cv a q t r =
            P r a q t / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r

/-- Explicit unfolding of `GeneralizedKnotQuiverConjecture`. -/
lemma generalizedKnotQuiverConjecture_iff (P : ℕ → Kˣ → Kˣ → Kˣ → K) :
    GeneralizedKnotQuiverConjecture P ↔
      CharZero K ∧
        ∃ (m : ℕ) (Q : GeneralizedQuiver m) (cv : KnotChangeOfVars m),
          Q.IsSymmetric ∧
            ∀ (a q t : Kˣ) (r : ℕ), IsQTGeneric q t →
              Q.specializedCoeff cv a q t r =
                P r a q t / qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r := Iff.rfl

section Witnesses

/-- Concrete symmetric generalized quiver with a genuine multiply-wrapped (`μ = 2`) node
alongside a once-around (`μ = 1`) node, verifying joint satisfiability of the core definitions. -/
def exampleMixedQuiver : GeneralizedQuiver 2 where
  mult := ![1, 2]
  arrows := Matrix.of ![![0, 1], ![1, 3]]
  signs := ![1, -1]

@[simp]
lemma exampleMixedQuiver_mult : exampleMixedQuiver.mult = ![1, 2] := by rfl

@[simp]
lemma exampleMixedQuiver_arrows :
    exampleMixedQuiver.arrows = Matrix.of ![![0, 1], ![1, 3]] := by rfl

@[simp]
lemma exampleMixedQuiver_signs : exampleMixedQuiver.signs = ![1, -1] := by rfl

theorem exampleMixedQuiver_isSymmetric : exampleMixedQuiver.IsSymmetric := by
  rw [GeneralizedQuiver.isSymmetric_iff_arrows_isSymm]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem exampleMixedQuiver_adjMatrix_entries :
    exampleMixedQuiver.adjMatrix 0 0 = 0 ∧
    exampleMixedQuiver.adjMatrix 0 1 = 1 ∧
    exampleMixedQuiver.adjMatrix 1 1 = 3 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp [GeneralizedQuiver.adjMatrix_apply]
  · simp

/-- Non-vacuous evaluation check of `refinedPartitionFunction_neg_one` on `exampleMixedQuiver`
over `ℚ` at `q = 2`. -/
theorem exampleMixedQuiver_neg_one_check :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    exampleMixedQuiver.refinedPartitionFunction q (-1) =
      exampleMixedQuiver.partitionFunction q := by
  intro q
  refine exampleMixedQuiver.refinedPartitionFunction_neg_one ?_
  intro k hk
  have hge : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * k) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (1 : ℚ) < (2 : ℚ) ^ (2 * k) := by linarith [show (2 : ℚ) ^ 2 = 4 by norm_num]
  exact ne_of_gt h1

/-- Non-vacuous unknot witness for `GeneralizedKnotQuiverConjecture`: over any characteristic-zero
field `K`, the single-node standard quiver with zero arrow matrix and zero change-of-variables
degrees reproduces the unknot superpolynomial `P_r = 1` for all `r` and generic `(q, t)`. -/
theorem generalizedKnotQuiverConjecture_unknot [hchar : CharZero K] :
    GeneralizedKnotQuiverConjecture (fun (_ : ℕ) (_ _ _ : Kˣ) ↦ (1 : K)) := by
  refine ⟨hchar, 1, GeneralizedQuiver.ofMatrix (Matrix.of fun _ _ ↦ 0), ⟨fun _ ↦ 0, fun _ ↦ 0⟩,
    ?_, ?_⟩
  · rw [GeneralizedQuiver.isSymmetric_iff_arrows_isSymm]
    ext i j; rfl
  · intro a q t r hqt
    rw [GeneralizedQuiver.specializedCoeff_def]
    let d_r : ∀ i : Fin 1, i ∈ Finset.univ → ℕ := fun _ _ ↦ r
    have hdr_mem :
        d_r ∈ (Finset.univ.pi fun _ : Fin 1 ↦ Finset.range (r + 1)).filter
          (fun d ↦ ∑ i : Fin 1, ((GeneralizedQuiver.ofMatrix
            (Matrix.of fun _ _ ↦ 0)).mult i : ℕ) * d i (Finset.mem_univ i) = r) := by
      simp [d_r]
    rw [Finset.sum_eq_single d_r]
    · have hf : (Finsupp.equivFunOnFinite.symm fun i ↦ d_r i (Finset.mem_univ i)) =
          Finsupp.single 0 r := by
        refine Finsupp.ext fun j ↦ ?_
        fin_cases j
        simp [d_r]
      rw [hf, GeneralizedQuiver.refinedCoeff_def]
      have hd0 : (GeneralizedQuiver.ofMatrix (Matrix.of fun (_ _ : Fin 1) ↦ (0 : ℤ))).diagExp
          (Finsupp.single (0 : Fin 1) r) = 0 := by
        simp [GeneralizedQuiver.diagExp_single]
      have hq0 : (GeneralizedQuiver.ofMatrix (Matrix.of fun (_ _ : Fin 1) ↦ (0 : ℤ))).quadExp
          (Finsupp.single (0 : Fin 1) r) = 0 := by
        simp [GeneralizedQuiver.quadExp_single]
      rw [hd0, hq0, zpow_zero, zpow_zero, mul_one, one_mul]
      simp [d_r, one_div,
        refinedFactor_one 1 q t r (qPochhammer_refined_ne_zero_of_isQTGeneric hqt 1 1 r)]
    · intro d hd hne
      exfalso
      apply hne
      simp only [Finset.mem_filter, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        GeneralizedQuiver.ofMatrix_mult, PNat.val_ofNat, one_mul] at hd
      funext i hi
      fin_cases i
      exact hd.2
    · intro hnot
      exact absurd hdr_mem hnot

end Witnesses

end PartitionFunctions

end Papers.arxiv_2108_12645
