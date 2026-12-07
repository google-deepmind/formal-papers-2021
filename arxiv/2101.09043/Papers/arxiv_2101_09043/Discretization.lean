module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuping Zhang, Haimei Huo, "Homotopy Methods
   for Eigenvector-Dependent Nonlinear Eigenvalue Problems", arXiv:2101.09043v1,
   https://arxiv.org/abs/2101.09043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Difference Discretizations and Irreducible Stieltjes Property (1D and 2D)

This module formalizes Section 2.1 and Remark 2.1 of Xuping Zhang and Haimei Huo,
*Homotopy Methods for Eigenvector-Dependent Nonlinear Eigenvalue Problems* (`arXiv:2101.09043v1`).

## Main declarations

* `Papers.«arxiv-2101.09043».stepSize1D`, `Papers.«arxiv-2101.09043».gridPoint1D`,
  `Papers.«arxiv-2101.09043».gridPoint2D`: uniform finite-difference grids and interior nodes.
* `Papers.«arxiv-2101.09043».stiffness1D`, `Papers.«arxiv-2101.09043».stiffness2D`: one- and
  two-dimensional discrete Gross–Pitaevskii operators `D = (1/2) D₁ + V` built on
  `Matrix.dirichletLaplacian1D` and `NumericalAnalysis.dirichletLaplacian2DMatrix`.
* `Papers.«arxiv-2101.09043».IsNonlinearEigenpair1D`,
  `Papers.«arxiv-2101.09043».IsNonlinearEigenpair2D`: discrete eigenvector-dependent nonlinear
  eigenvalue equations with `L²`-quadrature normalization.
* `Papers.«arxiv-2101.09043».IsIrreducibleStieltjes`: symmetric positive-definite Z-matrix with
  irreducible off-diagonal sign structure.
* `Papers.«arxiv-2101.09043».isIrreducibleStieltjes_stiffness1D`,
  `Papers.«arxiv-2101.09043».isIrreducibleStieltjes_stiffness2D`: Remark 2.1 establishing symmetry,
  nonpositive off-diagonal entries, positive definiteness, and irreducibility of `stiffness1D` and
  `stiffness2D`.

## Source correspondence

* `nonlinear_eigenvalue_problem.tex`:
  * Section 2.1, Eq. (8): `stepSize1D`, `gridPoint1D`, `stiffness1D`, `IsNonlinearEigenpair1D`
  * Section 2.1, Eq. (15): `gridPoint2D`, `stiffness2D`, `IsNonlinearEigenpair2D`
  * Section 2.1, Remark 2.1: `IsIrreducibleStieltjes`, `posDef_stiffness1D`,
    `isIrreducibleStieltjes_stiffness1D`, `posDef_stiffness2D`, `isIrreducibleStieltjes_stiffness2D`

## Formalization notes

None.
-/

public section

open Matrix Quiver
open scoped BigOperators

namespace Papers.arxiv_2101_09043

/-! ### 1. Finite-Difference Grids and Discrete GPE Operators -/

/-- Mesh size `h = (b - a) / (n + 1)` for `n` interior grid points on `[a, b]`. -/
@[expose] noncomputable def stepSize1D (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / ((n : ℝ) + 1)

theorem stepSize1D_def (a b : ℝ) (n : ℕ) :
    stepSize1D a b n = (b - a) / ((n : ℝ) + 1) :=
  rfl

/-- Positivity of the 1D mesh size when `a < b`. -/
theorem stepSize1D_pos {a b : ℝ} (hab : a < b) (n : ℕ) :
    0 < stepSize1D a b n := by
  rw [stepSize1D_def]
  have hnum : 0 < b - a := sub_pos.mpr hab
  positivity

/-- The `j`-th interior grid point `x_j = a + (j + 1) h` on `[a, b]` for `j : Fin n`. -/
@[expose] noncomputable def gridPoint1D (a b : ℝ) (n : ℕ) (j : Fin n) : ℝ :=
  a + ((j.1 : ℝ) + 1) * stepSize1D a b n

theorem gridPoint1D_def (a b : ℝ) (n : ℕ) (j : Fin n) :
    gridPoint1D a b n j = a + ((j.1 : ℝ) + 1) * stepSize1D a b n :=
  rfl

/-- The `(i, j)`-th interior grid point `(x_i, y_j)` on `[a, b] × [c, d]`. -/
@[expose] noncomputable def gridPoint2D (a b c d : ℝ) (m n : ℕ) (p : Fin m × Fin n) : ℝ × ℝ :=
  (gridPoint1D a b m p.1, gridPoint1D c d n p.2)

theorem gridPoint2D_def (a b c d : ℝ) (m n : ℕ) (p : Fin m × Fin n) :
    gridPoint2D a b c d m n p = (gridPoint1D a b m p.1, gridPoint1D c d n p.2) :=
  rfl

/-- One-dimensional discrete Gross–Pitaevskii operator `D = (1/2) D₁ + V` on `Fin n`, where
`D₁ = Matrix.dirichletLaplacian1D n h` and `V = Matrix.diagonal v`. -/
@[expose] noncomputable def stiffness1D {n : ℕ} (h : ℝ) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • Matrix.dirichletLaplacian1D n h + Matrix.diagonal v

theorem stiffness1D_def {n : ℕ} (h : ℝ) (v : Fin n → ℝ) :
    stiffness1D h v = (1 / 2 : ℝ) • Matrix.dirichletLaplacian1D n h + Matrix.diagonal v :=
  rfl

@[simp, grind =]
theorem stiffness1D_apply {n : ℕ} (h : ℝ) (v : Fin n → ℝ) (i j : Fin n) :
    stiffness1D h v i j =
      (1 / 2 : ℝ) * Matrix.dirichletLaplacian1D n h i j + if i = j then v i else 0 := by
  simp [stiffness1D_def, Matrix.diagonal_apply]

/-- Two-dimensional discrete Gross–Pitaevskii operator `D = (1/2) D₂ + V` on `Fin m × Fin n`,
where `D₂ = NumericalAnalysis.dirichletLaplacian2DMatrix m n h₁ h₂` and `V = Matrix.diagonal v`. -/
@[expose] noncomputable def stiffness2D {m n : ℕ} (h₁ h₂ : ℝ) (v : Fin m × Fin n → ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  (1 / 2 : ℝ) • NumericalAnalysis.dirichletLaplacian2DMatrix m n h₁ h₂ + Matrix.diagonal v

theorem stiffness2D_def {m n : ℕ} (h₁ h₂ : ℝ) (v : Fin m × Fin n → ℝ) :
    stiffness2D h₁ h₂ v =
      (1 / 2 : ℝ) • NumericalAnalysis.dirichletLaplacian2DMatrix m n h₁ h₂ + Matrix.diagonal v :=
  rfl

@[simp, grind =]
theorem stiffness2D_apply {m n : ℕ} (h₁ h₂ : ℝ) (v : Fin m × Fin n → ℝ)
    (p q : Fin m × Fin n) :
    stiffness2D h₁ h₂ v p q =
      (1 / 2 : ℝ) * NumericalAnalysis.dirichletLaplacian2DMatrix m n h₁ h₂ p q +
        if p = q then v p else 0 := by
  simp [stiffness2D_def, Matrix.diagonal_apply]

/-- Componentwise cubic nonlinearity `φ ↦ (φ_i ^ 3)_i`. -/
@[expose] def vecCube {ι : Type*} (φ : ι → ℝ) : ι → ℝ :=
  fun i ↦ φ i ^ 3

theorem vecCube_def {ι : Type*} (φ : ι → ℝ) :
    vecCube φ = fun i ↦ φ i ^ 3 :=
  rfl

@[simp, grind =]
theorem vecCube_apply {ι : Type*} (φ : ι → ℝ) (i : ι) :
    vecCube φ i = φ i ^ 3 :=
  rfl

/-- Solution predicate for the 1D discretized nonlinear eigenvalue problem:
`D *ᵥ φ + β • φ³ - λ • φ = 0` and `(1/2) (1/h - φ ⬝ᵥ φ) = 0`. -/
@[expose] def IsNonlinearEigenpair1D {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (φ : Fin n → ℝ) (lam : ℝ) : Prop :=
  D *ᵥ φ + β • vecCube φ - lam • φ = 0 ∧ (1 / 2 : ℝ) * (1 / h - dotProduct φ φ) = 0

theorem isNonlinearEigenpair1D_iff {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β h : ℝ)
    (φ : Fin n → ℝ) (lam : ℝ) :
    IsNonlinearEigenpair1D D β h φ lam ↔
      D *ᵥ φ + β • vecCube φ - lam • φ = 0 ∧ (1 / 2 : ℝ) * (1 / h - dotProduct φ φ) = 0 :=
  Iff.rfl

/-- Solution predicate for the 2D discretized nonlinear eigenvalue problem:
`D *ᵥ φ + β • φ³ - λ • φ = 0` and `(1/2) (1/(h₁ h₂) - φ ⬝ᵥ φ) = 0`. -/
@[expose] def IsNonlinearEigenpair2D {m n : ℕ} (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (φ : Fin m × Fin n → ℝ) (lam : ℝ) : Prop :=
  D *ᵥ φ + β • vecCube φ - lam • φ = 0 ∧
    (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct φ φ) = 0

theorem isNonlinearEigenpair2D_iff {m n : ℕ} (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (φ : Fin m × Fin n → ℝ) (lam : ℝ) :
    IsNonlinearEigenpair2D D β h₁ h₂ φ lam ↔
      D *ᵥ φ + β • vecCube φ - lam • φ = 0 ∧
        (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct φ φ) = 0 :=
  Iff.rfl

/-! ### 2. Irreducible Stieltjes Matrices and Remark 2.1 -/

/-- A real square matrix `A` is an *irreducible Stieltjes matrix* if it is symmetric,
positive definite, has nonpositive off-diagonal entries, and admits a diagonal shift
`c • 1 - A` (with `A i i < c`) that is entrywise nonnegative and irreducible. -/
structure IsIrreducibleStieltjes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Prop where
  isSymm : A.IsSymm
  posDef : A.PosDef
  offDiag_nonpos : ∀ i j, i ≠ j → A i j ≤ 0
  exists_shift_isIrreducible :
    ∃ c : ℝ, (∀ i, A i i < c) ∧ (c • (1 : Matrix ι ι ℝ) - A).IsIrreducible

/-- `Matrix.diagonal v` is positive semidefinite when `0 ≤ v i` for all `i`. -/
theorem posSemidef_diagonal_of_nonneg {ι : Type*} [Finite ι] [DecidableEq ι]
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) : (Matrix.diagonal v).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · exact isHermitian_iff_isSymm.mpr (isSymm_diagonal v)
  · simp only [star_trivial, dotProduct, mulVec_diagonal]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hsq : 0 ≤ x i * x i := mul_self_nonneg (x i)
    calc 0 ≤ v i * (x i * x i) := mul_nonneg (hv i) hsq
      _ = x i * (v i * x i) := by ring

/-- `stiffness1D h v` is symmetric. -/
theorem isSymm_stiffness1D {n : ℕ} (h : ℝ) (v : Fin n → ℝ) :
    (stiffness1D h v).IsSymm := by
  rw [stiffness1D_def]
  exact ((Matrix.isSymm_dirichletLaplacian1D n h).smul (1 / 2 : ℝ)).add (isSymm_diagonal v)

/-- `stiffness1D h v` is positive definite for `h ≠ 0` and nonnegative potential `v`. -/
theorem posDef_stiffness1D {n : ℕ} {h : ℝ} (hh : h ≠ 0) {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (stiffness1D h v).PosDef := by
  rw [stiffness1D_def]
  have h1 : ((1 / 2 : ℝ) • Matrix.dirichletLaplacian1D n h).PosDef :=
    (Matrix.posDef_dirichletLaplacian1D n hh).smul (by norm_num : (0 : ℝ) < 1 / 2)
  exact h1.add_posSemidef (posSemidef_diagonal_of_nonneg hv)

/-- Off-diagonal entries of `stiffness1D h v` are nonpositive. -/
theorem stiffness1D_offDiag_nonpos {n : ℕ} (h : ℝ) (v : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    stiffness1D h v i j ≤ 0 := by
  rw [stiffness1D_apply, ite_eq_right_iff.mpr (fun h1 ↦ (hij h1).elim), add_zero]
  have hle : Matrix.dirichletLaplacian1D n h i j ≤ 0 := by
    simp only [Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
    have hne : i.1 ≠ j.1 := fun h1 ↦ hij (Fin.ext h1)
    rw [ite_eq_right_iff.mpr (fun h1 ↦ (hne h1).elim)]
    have hsq : 0 ≤ 1 / h ^ 2 := one_div_nonneg.mpr (sq_nonneg h)
    split_ifs <;> linarith
  nlinarith

/-- Adjacent off-diagonal entries of `stiffness1D h v` are strictly negative when `h ≠ 0`. -/
theorem stiffness1D_adj_neg {n : ℕ} {h : ℝ} (hh : h ≠ 0) (v : Fin n → ℝ)
    (i j : Fin n) (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    stiffness1D h v i j < 0 := by
  have hij : i ≠ j := by rintro rfl; omega
  rw [stiffness1D_apply, ite_eq_right_iff.mpr (fun h1 ↦ (hij h1).elim), add_zero]
  have hlt : Matrix.dirichletLaplacian1D n h i j < 0 := by
    simp only [Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
    have hne : i.1 ≠ j.1 := fun h1 ↦ hij (Fin.ext h1)
    rw [ite_eq_right_iff.mpr (fun h1 ↦ (hne h1).elim),
      ite_eq_left_iff.mpr (fun h1 ↦ (h1 hadj).elim)]
    have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
    have hdiv : 0 < 1 / h ^ 2 := one_div_pos.mpr hh2
    linarith
  linarith

private def pathFinOfLe {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hstep : ∀ k : ℕ, (hk : k + 1 < n) → 0 < B ⟨k, by omega⟩ ⟨k + 1, hk⟩) :
    ∀ (b : ℕ) (hb : b < n) (a : ℕ) (hab : a ≤ b),
      @Quiver.Path (Fin n) B.toQuiver ⟨a, by omega⟩ ⟨b, hb⟩
  | 0, hb, a, hab => by
    have ha : a = 0 := by omega
    subst ha
    exact @Quiver.Path.nil (Fin n) B.toQuiver _
  | b + 1, hb, a, hab =>
    if heq : a = b + 1 then by
      subst heq
      exact @Quiver.Path.nil (Fin n) B.toQuiver _
    else
      @Quiver.Path.cons (Fin n) B.toQuiver _ ⟨b, by omega⟩ ⟨b + 1, hb⟩
        (pathFinOfLe hstep b (by omega) a (by omega)) ⟨hstep b hb⟩

private noncomputable def pathFinOfGe {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hstep : ∀ k : ℕ, (hk : k + 1 < n) → 0 < B ⟨k + 1, hk⟩ ⟨k, by omega⟩)
    (a b : ℕ) (ha : a < n) (hab : b ≤ a) :
    @Quiver.Path (Fin n) B.toQuiver ⟨a, ha⟩ ⟨b, by omega⟩ :=
  Matrix.transposePath (A := Bᵀ)
    (pathFinOfLe (B := Bᵀ) (fun k hk ↦ by simpa [Matrix.transpose_apply] using hstep k hk)
      a ha b hab)

private noncomputable def mapQuiverPath {α β : Type*} {B₁ : Matrix α α ℝ} {B₂ : Matrix β β ℝ}
    (f : α → β) (hf : ∀ x y, 0 < B₁ x y → 0 < B₂ (f x) (f y)) {x y : α}
    (p : @Quiver.Path α B₁.toQuiver x y) :
    @Quiver.Path β B₂.toQuiver (f x) (f y) := by
  induction p with
  | nil => exact @Quiver.Path.nil β B₂.toQuiver _
  | @cons u v q e ih =>
    exact @Quiver.Path.cons β B₂.toQuiver _ (f u) (f v) ih ⟨hf u v e.down⟩

/-- **Remark 2.1 (1D case)**: for `h ≠ 0` and nonnegative potential `v`, `stiffness1D h v`
is an irreducible Stieltjes matrix. -/
theorem isIrreducibleStieltjes_stiffness1D {n : ℕ} {h : ℝ} (hh : h ≠ 0)
    {v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    IsIrreducibleStieltjes (stiffness1D h v) where
  isSymm := isSymm_stiffness1D h v
  posDef := posDef_stiffness1D hh hv
  offDiag_nonpos := stiffness1D_offDiag_nonpos h v
  exists_shift_isIrreducible := by
    let D := stiffness1D h v
    let c : ℝ := (∑ i : Fin n, |D i i|) + 1
    have hc : ∀ i : Fin n, D i i < c := fun i ↦ by
      have hle : |D i i| ≤ ∑ j : Fin n, |D j j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (D j j)) (Finset.mem_univ i)
      linarith [le_abs_self (D i i)]
    refine ⟨c, hc, ?_⟩
    let B := c • (1 : Matrix (Fin n) (Fin n) ℝ) - D
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
        linarith [hc i]
      · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
          mul_zero, zero_sub, neg_nonneg]
        exact stiffness1D_offDiag_nonpos h v i j hij
    · have hloop : ∀ k : Fin n, 0 < B k k := fun k ↦ by
        dsimp only [B]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
        linarith [hc k]
      have hup : ∀ k : ℕ, (hk : k + 1 < n) → 0 < B ⟨k, by omega⟩ ⟨k + 1, hk⟩ := fun k hk ↦ by
        have hne : (⟨k, by omega⟩ : Fin n) ≠ ⟨k + 1, hk⟩ := by simp [Fin.ext_iff]
        dsimp only [B]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_eq_mul,
          mul_zero, zero_sub, neg_pos]
        exact stiffness1D_adj_neg hh v _ _ (Or.inl rfl)
      have hdn : ∀ k : ℕ, (hk : k + 1 < n) → 0 < B ⟨k + 1, hk⟩ ⟨k, by omega⟩ := fun k hk ↦ by
        have hne : (⟨k + 1, hk⟩ : Fin n) ≠ ⟨k, by omega⟩ := by simp [Fin.ext_iff]
        dsimp only [B]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_eq_mul,
          mul_zero, zero_sub, neg_pos]
        exact stiffness1D_adj_neg hh v _ _ (Or.inr rfl)
      rcases le_total i.1 j.1 with hle | hge
      · let p := pathFinOfLe hup j.1 j.2 i.1 hle
        exact ⟨@Quiver.Path.cons (Fin n) B.toQuiver _ j j p ⟨hloop j⟩, by simp⟩
      · let p := pathFinOfGe hdn i.1 j.1 i.2 hge
        exact ⟨@Quiver.Path.cons (Fin n) B.toQuiver _ j j p ⟨hloop j⟩, by simp⟩

/-- `stiffness2D h₁ h₂ v` is symmetric. -/
theorem isSymm_stiffness2D {m n : ℕ} (h₁ h₂ : ℝ) (v : Fin m × Fin n → ℝ) :
    (stiffness2D h₁ h₂ v).IsSymm := by
  rw [stiffness2D_def]
  exact ((NumericalAnalysis.isSymm_dirichletLaplacian2DMatrix m n h₁ h₂).smul (1 / 2 : ℝ)).add
    (isSymm_diagonal v)

/-- `stiffness2D h₁ h₂ v` is positive definite for `m, n ≥ 1`, `(h₁ ≠ 0 ∨ h₂ ≠ 0)`, and
nonnegative potential `v`. -/
theorem posDef_stiffness2D {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {h₁ h₂ : ℝ} (hh : h₁ ≠ 0 ∨ h₂ ≠ 0)
    {v : Fin m × Fin n → ℝ} (hv : ∀ p, 0 ≤ v p) :
    (stiffness2D h₁ h₂ v).PosDef := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  rw [stiffness2D_def]
  have h1 : ((1 / 2 : ℝ) • NumericalAnalysis.dirichletLaplacian2DMatrix m n h₁ h₂).PosDef :=
    ((NumericalAnalysis.posDef_dirichletLaplacian2DMatrix_iff m n h₁ h₂).2
      (by simp [hh])).smul (by norm_num : (0 : ℝ) < 1 / 2)
  exact h1.add_posSemidef (posSemidef_diagonal_of_nonneg hv)

/-- Off-diagonal entries of `stiffness2D h₁ h₂ v` are nonpositive. -/
theorem stiffness2D_offDiag_nonpos {m n : ℕ} (h₁ h₂ : ℝ) (v : Fin m × Fin n → ℝ)
    (p q : Fin m × Fin n) (hpq : p ≠ q) :
    stiffness2D h₁ h₂ v p q ≤ 0 := by
  rw [stiffness2D_apply, ite_eq_right_iff.mpr (fun h1 ↦ (hpq h1).elim), add_zero]
  have hle : NumericalAnalysis.dirichletLaplacian2DMatrix m n h₁ h₂ p q ≤ 0 := by
    rw [NumericalAnalysis.dirichletLaplacian2DMatrix_apply]
    have h1 : (if p.2 = q.2 then Matrix.dirichletLaplacian1D m h₁ p.1 q.1 else 0) ≤ 0 := by
      split_ifs with h2
      · have hne1 : p.1 ≠ q.1 := fun h1 ↦ hpq (Prod.ext h1 h2)
        simp only [Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
        have hne1' : p.1.1 ≠ q.1.1 := fun h1 ↦ hne1 (Fin.ext h1)
        rw [ite_eq_right_iff.mpr (fun h1 ↦ (hne1' h1).elim)]
        have hsq : 0 ≤ 1 / h₁ ^ 2 := one_div_nonneg.mpr (sq_nonneg h₁)
        split_ifs <;> linarith
      · exact le_rfl
    have h2 : (if p.1 = q.1 then Matrix.dirichletLaplacian1D n h₂ p.2 q.2 else 0) ≤ 0 := by
      split_ifs with h1
      · have hne2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
        simp only [Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
        have hne2' : p.2.1 ≠ q.2.1 := fun h1 ↦ hne2 (Fin.ext h1)
        rw [ite_eq_right_iff.mpr (fun h1 ↦ (hne2' h1).elim)]
        have hsq : 0 ≤ 1 / h₂ ^ 2 := one_div_nonneg.mpr (sq_nonneg h₂)
        split_ifs <;> linarith
      · exact le_rfl
    linarith
  nlinarith

/-- Horizontal-neighbor off-diagonal entries of `stiffness2D h₁ h₂ v` are strictly negative when
`h₁ ≠ 0`. -/
theorem stiffness2D_adj_fst_neg {m n : ℕ} {h₁ : ℝ} (hh₁ : h₁ ≠ 0) (h₂ : ℝ)
    (v : Fin m × Fin n → ℝ) (i₁ i₂ : Fin m) (j : Fin n)
    (hadj : i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) :
    stiffness2D h₁ h₂ v (i₁, j) (i₂, j) < 0 := by
  have hi : i₁ ≠ i₂ := by rintro rfl; omega
  have hpq : (i₁, j) ≠ (i₂, j) := fun h ↦ hi (congrArg Prod.fst h)
  rw [stiffness2D_apply, ite_eq_right_iff.mpr (fun h1 ↦ (hpq h1).elim), add_zero,
    NumericalAnalysis.dirichletLaplacian2DMatrix_apply,
    ite_eq_left_iff.mpr (fun h1 ↦ (h1 rfl).elim),
    ite_eq_right_iff.mpr (fun h1 ↦ (hi h1).elim), add_zero]
  simp only [Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  have hne : i₁.1 ≠ i₂.1 := fun h ↦ hi (Fin.ext h)
  rw [ite_eq_right_iff.mpr (fun h1 ↦ (hne h1).elim),
    ite_eq_left_iff.mpr (fun h1 ↦ (h1 hadj).elim)]
  have hh1_sq : 0 < h₁ ^ 2 := sq_pos_of_ne_zero hh₁
  have hdiv : 0 < 1 / h₁ ^ 2 := one_div_pos.mpr hh1_sq
  linarith

/-- Vertical-neighbor off-diagonal entries of `stiffness2D h₁ h₂ v` are strictly negative when
`h₂ ≠ 0`. -/
theorem stiffness2D_adj_snd_neg {m n : ℕ} (h₁ : ℝ) {h₂ : ℝ} (hh₂ : h₂ ≠ 0)
    (v : Fin m × Fin n → ℝ) (i : Fin m) (j₁ j₂ : Fin n)
    (hadj : j₁.1 + 1 = j₂.1 ∨ j₂.1 + 1 = j₁.1) :
    stiffness2D h₁ h₂ v (i, j₁) (i, j₂) < 0 := by
  have hj : j₁ ≠ j₂ := by rintro rfl; omega
  have hpq : (i, j₁) ≠ (i, j₂) := fun h ↦ hj (congrArg Prod.snd h)
  rw [stiffness2D_apply, ite_eq_right_iff.mpr (fun h1 ↦ (hpq h1).elim), add_zero,
    NumericalAnalysis.dirichletLaplacian2DMatrix_apply,
    ite_eq_right_iff.mpr (fun h1 ↦ (hj h1).elim),
    ite_eq_left_iff.mpr (fun h1 ↦ (h1 rfl).elim), zero_add]
  simp only [Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  have hne : j₁.1 ≠ j₂.1 := fun h ↦ hj (Fin.ext h)
  rw [ite_eq_right_iff.mpr (fun h1 ↦ (hne h1).elim),
    ite_eq_left_iff.mpr (fun h1 ↦ (h1 hadj).elim)]
  have hh2_sq : 0 < h₂ ^ 2 := sq_pos_of_ne_zero hh₂
  have hdiv : 0 < 1 / h₂ ^ 2 := one_div_pos.mpr hh2_sq
  linarith

/-- **Remark 2.1 (2D case)**: for `m, n ≥ 1`, `h₁ ≠ 0`, `h₂ ≠ 0`, and nonnegative potential `v`,
`stiffness2D h₁ h₂ v` is an irreducible Stieltjes matrix. -/
theorem isIrreducibleStieltjes_stiffness2D {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    {v : Fin m × Fin n → ℝ} (hv : ∀ p, 0 ≤ v p) :
    IsIrreducibleStieltjes (stiffness2D h₁ h₂ v) where
  isSymm := isSymm_stiffness2D h₁ h₂ v
  posDef := posDef_stiffness2D hm hn (Or.inl hh₁) hv
  offDiag_nonpos := stiffness2D_offDiag_nonpos h₁ h₂ v
  exists_shift_isIrreducible := by
    let D := stiffness2D h₁ h₂ v
    let c : ℝ := (∑ p : Fin m × Fin n, |D p p|) + 1
    have hc : ∀ p : Fin m × Fin n, D p p < c := fun p ↦ by
      have hle : |D p p| ≤ ∑ q : Fin m × Fin n, |D q q| :=
        Finset.single_le_sum (fun q _ ↦ abs_nonneg (D q q)) (Finset.mem_univ p)
      linarith [le_abs_self (D p p)]
    refine ⟨c, hc, ?_⟩
    let B := c • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) - D
    refine ⟨fun p q ↦ ?_, fun p q ↦ ?_⟩
    · by_cases hpq : p = q
      · subst hpq
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
        linarith [hc p]
      · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hpq, smul_eq_mul,
          mul_zero, zero_sub, neg_nonneg]
        exact stiffness2D_offDiag_nonpos h₁ h₂ v p q hpq
    · have hloop : ∀ r : Fin m × Fin n, 0 < B r r := fun r ↦ by
        dsimp only [B]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
        linarith [hc r]
      have hstep1_up : ∀ (j : Fin n) (k : ℕ) (hk : k + 1 < m),
          0 < B (⟨k, by omega⟩, j) (⟨k + 1, hk⟩, j) := fun j k hk ↦ by
        have hne : ((⟨k, by omega⟩, j) : Fin m × Fin n) ≠ (⟨k + 1, hk⟩, j) := by
          simp [Prod.ext_iff, Fin.ext_iff]
        dsimp only [B]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_eq_mul,
          mul_zero, zero_sub, neg_pos]
        exact stiffness2D_adj_fst_neg hh₁ h₂ v _ _ j (Or.inl rfl)
      have hstep1_dn : ∀ (j : Fin n) (k : ℕ) (hk : k + 1 < m),
          0 < B (⟨k + 1, hk⟩, j) (⟨k, by omega⟩, j) := fun j k hk ↦ by
        have hne : ((⟨k + 1, hk⟩, j) : Fin m × Fin n) ≠ (⟨k, by omega⟩, j) := by
          simp [Prod.ext_iff, Fin.ext_iff]
        dsimp only [B]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_eq_mul,
          mul_zero, zero_sub, neg_pos]
        exact stiffness2D_adj_fst_neg hh₁ h₂ v _ _ j (Or.inr rfl)
      have hstep2_up : ∀ (i : Fin m) (k : ℕ) (hk : k + 1 < n),
          0 < B (i, ⟨k, by omega⟩) (i, ⟨k + 1, hk⟩) := fun i k hk ↦ by
        have hne : ((i, ⟨k, by omega⟩) : Fin m × Fin n) ≠ (i, ⟨k + 1, hk⟩) := by
          simp [Prod.ext_iff, Fin.ext_iff]
        dsimp only [B]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_eq_mul,
          mul_zero, zero_sub, neg_pos]
        exact stiffness2D_adj_snd_neg h₁ hh₂ v i _ _ (Or.inl rfl)
      have hstep2_dn : ∀ (i : Fin m) (k : ℕ) (hk : k + 1 < n),
          0 < B (i, ⟨k + 1, hk⟩) (i, ⟨k, by omega⟩) := fun i k hk ↦ by
        have hne : ((i, ⟨k + 1, hk⟩) : Fin m × Fin n) ≠ (i, ⟨k, by omega⟩) := by
          simp [Prod.ext_iff, Fin.ext_iff]
        dsimp only [B]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_eq_mul,
          mul_zero, zero_sub, neg_pos]
        exact stiffness2D_adj_snd_neg h₁ hh₂ v i _ _ (Or.inr rfl)
      let px : @Quiver.Path (Fin m × Fin n) B.toQuiver (p.1, p.2) (q.1, p.2) :=
        if hle : p.1.1 ≤ q.1.1 then
          mapQuiverPath (B₁ := Matrix.of fun x y : Fin m ↦ B (x, p.2) (y, p.2))
            (fun x ↦ (x, p.2)) (fun _ _ hxy ↦ hxy)
            (pathFinOfLe (hstep1_up p.2) q.1.1 q.1.2 p.1.1 hle)
        else
          mapQuiverPath (B₁ := Matrix.of fun x y : Fin m ↦ B (x, p.2) (y, p.2))
            (fun x ↦ (x, p.2)) (fun _ _ hxy ↦ hxy)
            (pathFinOfGe (hstep1_dn p.2) p.1.1 q.1.1 p.1.2 (by omega))
      let py : @Quiver.Path (Fin m × Fin n) B.toQuiver (q.1, p.2) (q.1, q.2) :=
        if hle : p.2.1 ≤ q.2.1 then
          mapQuiverPath (B₁ := Matrix.of fun x y : Fin n ↦ B (q.1, x) (q.1, y))
            (fun y ↦ (q.1, y)) (fun _ _ hxy ↦ hxy)
            (pathFinOfLe (hstep2_up q.1) q.2.1 q.2.2 p.2.1 hle)
        else
          mapQuiverPath (B₁ := Matrix.of fun x y : Fin n ↦ B (q.1, x) (q.1, y))
            (fun y ↦ (q.1, y)) (fun _ _ hxy ↦ hxy)
            (pathFinOfGe (hstep2_dn q.1) p.2.1 q.2.1 p.2.2 (by omega))
      exact ⟨@Quiver.Path.cons (Fin m × Fin n) B.toQuiver _ q q
        (@Quiver.Path.comp (Fin m × Fin n) B.toQuiver p (q.1, p.2) q px py) ⟨hloop q⟩, by simp⟩

end Papers.arxiv_2101_09043
