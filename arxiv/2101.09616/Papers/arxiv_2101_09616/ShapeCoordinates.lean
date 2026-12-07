module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay B. Harish, Vijay Nandurdikar, Shubham
   Deshpande, Stephanie Andress, "Mathematics of stable tensegrity structures",
   arXiv:2101.09616, https://arxiv.org/abs/2101.09616, DOI: https://doi.org/10.46298/jtcam.7337.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.RigidMotion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Shape Coordinates, Rigid-Body Motions, and Euler Operator for Tensegrities

This module formalizes Section 1, the Section 2 opening, and Subsection 2.1 of Ajay B. Harish,
Shubham Deshpande, and Stephanie R. Andress (with Vijay Nandurdikar), *Mathematics of stable
tensegrity structures* (`arXiv:2101.09616v4`), under standard Lean axioms: member force density
$q = f / \ell$ and the $5(n - 1)$ string-deficiency benchmarks; tensegrity topology,
squared-distance constraints, and the four-point kite benchmark vs. three-vertex collinear
impossibility; and translation invariance, infinitesimal motions and skew-symmetry, rigid-body
motion generators $\mathbf{r}_0, \dots, \mathbf{r}_5$, their span and non-collinearity
independence, the nonlinear 3D Euler rigid-body operator $R_{(r_0,\dots,r_5)}$ with derivatives at
$0$, and unique $3N$-tuple shape-and-rigid-body expansions for full-rank shape Jacobians.

## Main declarations

* `Papers.arxiv_2101_09616.configLinearEquivFlat`, `Papers.arxiv_2101_09616.forceDensity`,
  `Papers.arxiv_2101_09616.requiredStringsForStability`,
  `Papers.arxiv_2101_09616.IsStringDeficient`,
  `Papers.arxiv_2101_09616.tableOne_stringDeficiency_benchmarks`.
* `Papers.arxiv_2101_09616.TensegrityTopology`, `Papers.arxiv_2101_09616.sqDist`,
  `Papers.arxiv_2101_09616.sqDistSym2`, `Papers.arxiv_2101_09616.IsRodConstrained`,
  `Papers.arxiv_2101_09616.IsCableConstrained`, `Papers.arxiv_2101_09616.IsAnchoredAt`,
  `Papers.arxiv_2101_09616.allowedPositions`, `Papers.arxiv_2101_09616.kiteConfig`,
  `Papers.arxiv_2101_09616.IsKiteForceEquilibrium`,
  `Papers.arxiv_2101_09616.isKiteForceEquilibrium_kiteConfig`,
  `Papers.arxiv_2101_09616.kiteConfig_unique_shape_of_allowed`,
  `Papers.arxiv_2101_09616.not_isKiteForceEquilibrium_of_three_collinear`.
* `Papers.arxiv_2101_09616.translateConfig`, `Papers.arxiv_2101_09616.infinitesimalMotionOp`,
  `Papers.arxiv_2101_09616.sqDist_infinitesimalMotionOp_eq_iff_isSkewSymmetric`,
  `Papers.arxiv_2101_09616.rigidTranslationVec`, `Papers.arxiv_2101_09616.rigidRotationVec`,
  `Papers.arxiv_2101_09616.rigidBodyVec`, `Papers.arxiv_2101_09616.rigidBodyCombo`,
  `Papers.arxiv_2101_09616.span_rigidBodyVec_eq_trivialFlexSubmodule`,
  `Papers.arxiv_2101_09616.linearIndependent_rigidBodyVec_iff_not_collinear`,
  `Papers.arxiv_2101_09616.rotX`, `Papers.arxiv_2101_09616.rotY`,
  `Papers.arxiv_2101_09616.rotZ`, `Papers.arxiv_2101_09616.eulerRotMatrix`,
  `Papers.arxiv_2101_09616.eulerRigidPoint`, `Papers.arxiv_2101_09616.eulerRigidOp`,
  `Papers.arxiv_2101_09616.eulerRigidParamOp`, `Papers.arxiv_2101_09616.shapePositionMap`,
  `Papers.arxiv_2101_09616.hasDerivAt_eulerRigidParamOp_single`,
  `Papers.arxiv_2101_09616.shapeBasisVec`, `Papers.arxiv_2101_09616.shapeJacobianMatrix`,
  `Papers.arxiv_2101_09616.linearIndependent_shapeBasisVec_tfae`,
  `Papers.arxiv_2101_09616.existsUnique_displacement_shapeCoords_of_rank_eq`,
  `Papers.arxiv_2101_09616.existsUnique_position_shapeCoords_of_rank_eq`.

## Source correspondence

* `Section1/section1.tex` (L31–64): Eq. (1) (`forceDensity`, `forceDensity_mul_length`,
  `forceDensity_pos_iff`, `forceDensity_neg_iff`) and Table 1 (`requiredStringsForStability`,
  `IsStringDeficient`, `tableOne_stringDeficiency_benchmarks`, `not_isStringDeficient_three_ten`).
* `Section2/section2.tex` (L3–25): attachment topology (`configLinearEquivFlat`,
  `TensegrityTopology`, `standardRodPair`, `TensegrityTopology.standard`), Eqs. (2)–(4) (`sqDist`,
  `sqDistSym2`, `IsRodConstrained`, `IsCableConstrained`, `IsAnchoredAt`, `allowedPositions`), and
  the four-point kite vs. collinear benchmark (`kiteTopology`, `kiteConfig`,
  `IsKiteForceEquilibrium`, `isKiteForceEquilibrium_kiteConfig`,
  `kiteConfig_unique_shape_of_allowed`, `not_isKiteForceEquilibrium_of_three_collinear`).
* `Section2/section2.tex`, Subsection 2.1 (L27–101): translation invariance & Eq. (5)
  (`translateConfig`, `isRodConstrained_translateConfig_iff`,
  `isCableConstrained_translateConfig_iff`, `infinitesimalMotionOp`,
  `sqDist_infinitesimalMotionOp`, `sqDist_infinitesimalMotionOp_eq_iff_isSkewSymmetric`),
  Eqs. (6)–(7) (`rigidTranslationVec`, `rigidRotationVec`, `rigidBodyVec`,
  `span_rigidBodyVec_eq_trivialFlexSubmodule`, `linearIndependent_rigidBodyVec_iff_not_collinear`,
  `not_linearIndependent_rigidBodyVec_of_collinear`), and Eqs. (8)–(12) (`rotX`, `rotY`, `rotZ`,
  `eulerRotMatrix`, `eulerRigidPoint`, `eulerRigidOp`, `eulerRigidParamOp`, `shapePositionMap`,
  `sqDist_eulerRigidOp`, `isRodConstrained_eulerRigidOp_iff`,
  `isCableConstrained_eulerRigidOp_iff`, `hasDerivAt_eulerRigidParamOp_single`, `shapeBasisVec`,
  `shapeJacobianMatrix`, `linearIndependent_shapeBasisVec_tfae`,
  `existsUnique_displacement_shapeCoords_of_rank_eq`,
  `existsUnique_position_shapeCoords_of_rank_eq`).

## Formalization Notes

* `Section2/section2.tex`, Eqs. (2)–(3) (``, ``, L13,
  L18, `arXiv:2101.09616v4`): displayed sums repeat $(x_i - x_j)^2$ three times instead of
  $(x_i - x_j)^2 + (y_i - y_j)^2 + (z_i - z_j)^2$ and write $= d_{ij}$ where L21/L32 use $d_{ij}$
  as distance ($d_{ij}^2 = (p_i - p_j) \cdot (p_i - p_j)$); formalized via `sqDist`.
* `Section2/section2.tex`, Eq. (7) (L47–49, `arXiv:2101.09616v4`): $\mathbf{r}_3, \mathbf{r}_4,
  \mathbf{r}_5$ start at index $1$ instead of $0$, and the second block of $\mathbf{r}_4$ prints
  $z_1, 0, -x_2$ for $z_2, 0, -x_2$; formalized uniformly for all $i \in \{0, \dots, N - 1\}$.
* `Section2/section2.tex`, L62 and L98 (`arXiv:2101.09616v4`): upper index $N - 1$ on L62 and
  subscript $N - 1$ on $v$ on L98 appear for $3N - 1$ in the shape-vector range $6, \dots, 3N - 1$.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace Papers.arxiv_2101_09616

/-! ### Flattened $3N$-tuple coordinates for 3D joint configurations -/

/-- Flat index $3 i + a \in \{0, \dots, 3N - 1\}$ of coordinate $a \in \{0, 1, 2\}$ at joint
$i \in \{0, \dots, N - 1\}$. -/
def flatCoordIndex {N : ℕ} (i : Fin N) (a : Fin 3) : Fin (3 * N) :=
  ⟨3 * i.1 + a.1, by omega⟩

/-- Definitional unfolding of `flatCoordIndex`. -/
theorem flatCoordIndex_def {N : ℕ} (i : Fin N) (a : Fin 3) :
    flatCoordIndex i a = ⟨3 * i.1 + a.1, by omega⟩ := rfl

/-- Underlying natural number value of `flatCoordIndex i a`. -/
@[simp, grind =]
theorem val_flatCoordIndex {N : ℕ} (i : Fin N) (a : Fin 3) :
    (flatCoordIndex i a).1 = 3 * i.1 + a.1 := rfl

/-- Explicit $\mathbb{R}$-linear isomorphism identifying 3D $N$-joint configurations
`Fin N → EuclideanSpace ℝ (Fin 3)` with flattened $3N$-tuples
$(x_0, y_0, z_0, \dots, x_{N-1}, y_{N-1}, z_{N-1})$ in `Fin (3 * N) → ℝ`. -/
def configLinearEquivFlat (N : ℕ) :
    (Fin N → EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] (Fin (3 * N) → ℝ) where
  toFun P k := P ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩
  map_add' P Q := by ext k; rfl
  map_smul' c P := by ext k; rfl
  invFun u i := WithLp.toLp 2 fun a : Fin 3 ↦ u (flatCoordIndex i a)
  left_inv P := by
    ext i a
    have ha : a.1 < 3 := a.2
    have hdiv : (⟨(3 * i.1 + a.1) / 3, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    have hmod : (⟨(3 * i.1 + a.1) % 3, by omega⟩ : Fin 3) = a := Fin.ext (by dsimp; omega)
    change P ⟨(3 * i.1 + a.1) / 3, _⟩ ⟨(3 * i.1 + a.1) % 3, _⟩ = P i a
    rw [hdiv, hmod]
  right_inv u := by
    ext k; change u ⟨3 * (k.1 / 3) + k.1 % 3, _⟩ = u k
    congr 1; exact Fin.ext (Nat.div_add_mod k.1 3)

/-- Definitional evaluation of `configLinearEquivFlat` at a flat index `k`. -/
theorem configLinearEquivFlat_def (N : ℕ) (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (k : Fin (3 * N)) :
    configLinearEquivFlat N P k = P ⟨k.1 / 3, by omega⟩ ⟨k.1 % 3, by omega⟩ := rfl

/-- Evaluation of `configLinearEquivFlat N P` at `flatCoordIndex i a` recovers `P i a`. -/
@[simp, grind =]
theorem configLinearEquivFlat_apply_flatCoordIndex {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) (a : Fin 3) :
    configLinearEquivFlat N P (flatCoordIndex i a) = P i a :=
  congrArg (fun f ↦ f i a) ((configLinearEquivFlat N).left_inv P)

/-- Evaluation of `(configLinearEquivFlat N).symm` at joint `i` and coordinate `a`. -/
@[simp, grind =]
theorem configLinearEquivFlat_symm_apply {N : ℕ} (u : Fin (3 * N) → ℝ) (i : Fin N) (a : Fin 3) :
    (configLinearEquivFlat N).symm u i a = u (flatCoordIndex i a) := rfl

/-! ### Section 1: Force density and string-deficiency benchmarks -/

/-- Member force density $q = f / \ell$ of a tensegrity member carrying scalar force $f$ at length
$\ell$. -/
noncomputable def forceDensity (f ℓ : ℝ) : ℝ := f / ℓ

/-- Definitional unfolding of `forceDensity`. -/
theorem forceDensity_def (f ℓ : ℝ) : forceDensity f ℓ = f / ℓ := rfl

/-- Simplification unfolding of `forceDensity`. -/
@[simp, grind =]
theorem forceDensity_apply (f ℓ : ℝ) : forceDensity f ℓ = f / ℓ := rfl

/-- Multiplying force density by a nonzero member length $\ell$ recovers the member force $f$. -/
theorem forceDensity_mul_length (f : ℝ) {ℓ : ℝ} (hℓ : ℓ ≠ 0) : forceDensity f ℓ * ℓ = f :=
  div_mul_cancel₀ f hℓ

/-- For a member of strictly positive length $\ell > 0$, the force density is strictly positive if
and only if the member force is strictly positive (tension). -/
theorem forceDensity_pos_iff {f ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < forceDensity f ℓ ↔ 0 < f :=
  div_pos_iff_of_pos_right hℓ

/-- For a member of strictly positive length $\ell > 0$, the force density is strictly negative if
and only if the member force is strictly negative (compression). -/
theorem forceDensity_neg_iff {f ℓ : ℝ} (hℓ : 0 < ℓ) : forceDensity f ℓ < 0 ↔ f < 0 := by
  rw [forceDensity_def, div_lt_iff₀ hℓ, zero_mul]

/-- Minimum number $5(n - 1)$ of strings required for linearization stability of an unanchored
3D pure-rod tensegrity with $n$ rods. -/
def requiredStringsForStability (n : ℕ) : ℕ := 5 * (n - 1)

/-- Definitional unfolding of `requiredStringsForStability`. -/
theorem requiredStringsForStability_def (n : ℕ) :
    requiredStringsForStability n = 5 * (n - 1) := rfl

/-- Simplification unfolding of `requiredStringsForStability`. -/
@[simp, grind =]
theorem requiredStringsForStability_apply (n : ℕ) :
    requiredStringsForStability n = 5 * (n - 1) := rfl

/-- An $n$-rod, $m$-string tensegrity design is string-deficient if $m < 5(n - 1)$. -/
def IsStringDeficient (n m : ℕ) : Prop := m < requiredStringsForStability n

/-- Definitional unfolding of `IsStringDeficient`. -/
theorem isStringDeficient_def (n m : ℕ) :
    IsStringDeficient n m = (m < requiredStringsForStability n) := rfl

/-- Equivalence unfolding of `IsStringDeficient`. -/
@[simp, grind =]
theorem isStringDeficient_iff {n m : ℕ} :
    IsStringDeficient n m ↔ m < 5 * (n - 1) := Iff.rfl

/-- Exact verification of the literature form-finding string-deficiency benchmark pairs `(n, m)`
surveyed in the introduction: `(3, 9)`, `(4, 12)`, `(4, 11)`, `(6, 24)`, `(6, 9)`, `(6, 15)`,
`(12, 32)`, `(20, 60)`, and `(30, 90)` are string-deficient, whereas `(3, 12)` is not. -/
theorem tableOne_stringDeficiency_benchmarks :
    requiredStringsForStability 3 = 10 ∧ requiredStringsForStability 4 = 15 ∧
    requiredStringsForStability 6 = 25 ∧ requiredStringsForStability 12 = 55 ∧
    requiredStringsForStability 20 = 95 ∧ requiredStringsForStability 30 = 145 ∧
    IsStringDeficient 3 9 ∧ IsStringDeficient 4 12 ∧ IsStringDeficient 4 11 ∧
    IsStringDeficient 6 24 ∧ IsStringDeficient 6 9 ∧ IsStringDeficient 6 15 ∧
    IsStringDeficient 12 32 ∧ IsStringDeficient 20 60 ∧ IsStringDeficient 30 90 ∧
    ¬ IsStringDeficient 3 12 := by simp

/-- The $3$-rod, $10$-string tensegrity meets the threshold $5(3 - 1) = 10$ with equality and is
not string-deficient. -/
theorem not_isStringDeficient_three_ten : ¬ IsStringDeficient 3 10 := by simp

/-! ### Section 2: Tensegrity topology, squared-distance constraints, and kite benchmark -/

/-- Combinatorial attachment topology of a tensegrity with `rods` two-endpoint rods, `beads`
single-point beads, and `cables` cables on $N = 2n + b$ attachment joints. -/
@[ext]
structure TensegrityTopology where
  /-- Number $n$ of rods. -/
  rods : ℕ
  /-- Number $b$ of beads. -/
  beads : ℕ
  /-- Number $m$ of cables. -/
  cables : ℕ
  /-- Unordered attachment endpoint pairs $\{i, j\}$ joined by rods. -/
  rodPairs : Fin rods → Sym2 (Fin (2 * rods + beads))
  /-- Unordered attachment endpoint pairs $\{i, j\}$ joined by cables. -/
  cablePairs : Fin cables → Sym2 (Fin (2 * rods + beads))

/-- Total number $N = 2n + b$ of attachment joints of a tensegrity topology. -/
def TensegrityTopology.numPoints (T : TensegrityTopology) : ℕ := 2 * T.rods + T.beads

/-- Definitional unfolding of `TensegrityTopology.numPoints`. -/
theorem TensegrityTopology.numPoints_def (T : TensegrityTopology) :
    T.numPoints = 2 * T.rods + T.beads := rfl

/-- Simplification unfolding of `TensegrityTopology.numPoints`. -/
@[simp, grind =]
theorem TensegrityTopology.numPoints_apply (T : TensegrityTopology) :
    T.numPoints = 2 * T.rods + T.beads := rfl

/-- Canonical unordered rod endpoint pair $\{2k, 2k + 1\}$ in `Fin (2 * n + b)` for the $k$-th
rod. -/
def standardRodPair {n b : ℕ} (k : Fin n) : Sym2 (Fin (2 * n + b)) :=
  s(⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩)

/-- Definitional unfolding of `standardRodPair`. -/
theorem standardRodPair_def {n b : ℕ} (k : Fin n) :
    standardRodPair (b := b) k = s(⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩) := rfl

/-- Each canonical rod pair $\{2k, 2k + 1\}$ joins two distinct joints (is not a self-loop). -/
theorem not_isDiag_standardRodPair {n b : ℕ} (k : Fin n) :
    ¬ (standardRodPair (b := b) k).IsDiag := by
  rw [standardRodPair_def, Sym2.mk_isDiag_iff]
  intro h; have hval : 2 * k.1 = 2 * k.1 + 1 := congrArg Fin.val h; omega

/-- Distinct canonical rods $\{2k_1, 2k_1 + 1\}$ and $\{2k_2, 2k_2 + 1\}$ share no attachment
joint. -/
theorem disjoint_standardRodPair {n b : ℕ} {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂)
    (v : Fin (2 * n + b)) :
    ¬ (v ∈ standardRodPair (b := b) k₁ ∧ v ∈ standardRodPair (b := b) k₂) := by
  rintro ⟨h₁, h₂⟩
  rw [standardRodPair_def, Sym2.mem_iff] at h₁ h₂
  have hne' : k₁.1 ≠ k₂.1 := fun h ↦ hne (Fin.ext h)
  rcases h₁ with rfl | rfl <;> rcases h₂ with h | h <;>
    (have hv := congrArg Fin.val h; simp at hv; omega)

/-- Tensegrity topology with the canonical disjoint rod pairing $k \mapsto \{2k, 2k + 1\}$ and a
prescribed list of cable pairs. -/
def TensegrityTopology.standard (n b m : ℕ) (cables : Fin m → Sym2 (Fin (2 * n + b))) :
    TensegrityTopology where
  rods := n; beads := b; cables := m; rodPairs := standardRodPair; cablePairs := cables

/-- Definitional unfolding of `TensegrityTopology.standard`. -/
theorem TensegrityTopology.standard_def (n b m : ℕ)
    (cables : Fin m → Sym2 (Fin (2 * n + b))) :
    TensegrityTopology.standard n b m cables = ⟨n, b, m, standardRodPair, cables⟩ := rfl

/-- Pairwise squared Euclidean distance $\|P_i - P_j\|^2 = (x_i - x_j)^2 + (y_i - y_j)^2 +
(z_i - z_j)^2$ between joints $i$ and $j$ of a 3D configuration $P$. -/
noncomputable def sqDist {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) : ℝ :=
  ‖P i - P j‖ ^ 2

/-- Definitional unfolding of `sqDist`. -/
theorem sqDist_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    sqDist P i j = ‖P i - P j‖ ^ 2 := rfl

/-- Simplification unfolding of `sqDist`. -/
@[simp, grind =]
theorem sqDist_apply {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    sqDist P i j = ‖P i - P j‖ ^ 2 := rfl

/-- Symmetry of pairwise squared Euclidean distance. -/
theorem sqDist_comm {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    sqDist P i j = sqDist P j i := by rw [sqDist_def, sqDist_def, norm_sub_rev]

/-- Coordinate expansion $(x_i - x_j)^2 + (y_i - y_j)^2 + (z_i - z_j)^2$ of `sqDist P i j`. -/
theorem sqDist_eq_coord_sum {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    sqDist P i j =
      (P i 0 - P j 0) ^ 2 + (P i 1 - P j 1) ^ 2 + (P i 2 - P j 2) ^ 2 := by
  rw [sqDist_def, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-- Pairwise squared Euclidean distance lifted to unordered vertex pairs `Sym2 (Fin N)`. -/
noncomputable def sqDistSym2 {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Sym2 (Fin N) → ℝ := Sym2.lift ⟨sqDist P, sqDist_comm P⟩

/-- Definitional unfolding of `sqDistSym2`. -/
theorem sqDistSym2_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    sqDistSym2 P = Sym2.lift ⟨sqDist P, sqDist_comm P⟩ := rfl

/-- Evaluation of `sqDistSym2 P` on an unordered pair `s(i, j)`. -/
@[simp, grind =]
theorem sqDistSym2_mk {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    sqDistSym2 P s(i, j) = ‖P i - P j‖ ^ 2 := rfl

/-- Rod equality constraints: $\|P_i - P_j\|^2 = r_e^2$ for every rod $e$ with endpoints
$\{i, j\} = R_e$. -/
def IsRodConstrained (T : TensegrityTopology)
    (r : Fin T.rods → ℝ) (P : Fin (2 * T.rods + T.beads) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ e : Fin T.rods, sqDistSym2 P (T.rodPairs e) = r e ^ 2

/-- Definitional unfolding of `IsRodConstrained`. -/
theorem isRodConstrained_def (T : TensegrityTopology)
    (r : Fin T.rods → ℝ) (P : Fin (2 * T.rods + T.beads) → EuclideanSpace ℝ (Fin 3)) :
    IsRodConstrained T r P = ∀ e : Fin T.rods, sqDistSym2 P (T.rodPairs e) = r e ^ 2 := rfl

/-- Equivalence unfolding of `IsRodConstrained`. -/
@[simp, grind =]
theorem isRodConstrained_iff {T : TensegrityTopology}
    {r : Fin T.rods → ℝ} {P : Fin (2 * T.rods + T.beads) → EuclideanSpace ℝ (Fin 3)} :
    IsRodConstrained T r P ↔ ∀ e : Fin T.rods, sqDistSym2 P (T.rodPairs e) = r e ^ 2 := Iff.rfl

/-- Cable inequality constraints: $\|P_i - P_j\|^2 \le c_e^2$ for every cable $e$ with endpoints
$\{i, j\} = C_e$ and undeformed length $c_e$. -/
def IsCableConstrained (T : TensegrityTopology)
    (c : Fin T.cables → ℝ) (P : Fin (2 * T.rods + T.beads) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ e : Fin T.cables, sqDistSym2 P (T.cablePairs e) ≤ c e ^ 2

/-- Definitional unfolding of `IsCableConstrained`. -/
theorem isCableConstrained_def (T : TensegrityTopology)
    (c : Fin T.cables → ℝ) (P : Fin (2 * T.rods + T.beads) → EuclideanSpace ℝ (Fin 3)) :
    IsCableConstrained T c P = ∀ e : Fin T.cables, sqDistSym2 P (T.cablePairs e) ≤ c e ^ 2 := rfl

/-- Equivalence unfolding of `IsCableConstrained`. -/
@[simp, grind =]
theorem isCableConstrained_iff {T : TensegrityTopology}
    {c : Fin T.cables → ℝ} {P : Fin (2 * T.rods + T.beads) → EuclideanSpace ℝ (Fin 3)} :
    IsCableConstrained T c P ↔ ∀ e : Fin T.cables, sqDistSym2 P (T.cablePairs e) ≤ c e ^ 2 :=
  Iff.rfl

/-- Anchorage boundary constraints fixing joints $i \in A$ to prescribed positions $\bar{P}_i$. -/
def IsAnchoredAt {N : ℕ} (A : Set (Fin N))
    (Pbar P : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i ∈ A, P i = Pbar i

/-- Definitional unfolding of `IsAnchoredAt`. -/
theorem isAnchoredAt_def {N : ℕ} (A : Set (Fin N))
    (Pbar P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    IsAnchoredAt A Pbar P = ∀ i ∈ A, P i = Pbar i := rfl

/-- Equivalence unfolding of `IsAnchoredAt`. -/
@[simp, grind =]
theorem isAnchoredAt_iff {N : ℕ} {A : Set (Fin N)}
    {Pbar P : Fin N → EuclideanSpace ℝ (Fin 3)} :
    IsAnchoredAt A Pbar P ↔ ∀ i ∈ A, P i = Pbar i := Iff.rfl

/-- Space $\Pi$ of allowed tensegrity configurations satisfying all rod, cable, and anchorage
constraints. -/
def allowedPositions (T : TensegrityTopology) (r : Fin T.rods → ℝ) (c : Fin T.cables → ℝ)
    (A : Set (Fin (2 * T.rods + T.beads)))
    (Pbar : Fin (2 * T.rods + T.beads) → EuclideanSpace ℝ (Fin 3)) :
    Set (Fin (2 * T.rods + T.beads) → EuclideanSpace ℝ (Fin 3)) :=
  {P | IsRodConstrained T r P ∧ IsCableConstrained T c P ∧ IsAnchoredAt A Pbar P}

/-- Definitional unfolding of `allowedPositions`. -/
theorem allowedPositions_def (T : TensegrityTopology) (r : Fin T.rods → ℝ)
    (c : Fin T.cables → ℝ) (A : Set (Fin (2 * T.rods + T.beads)))
    (Pbar : Fin (2 * T.rods + T.beads) → EuclideanSpace ℝ (Fin 3)) :
    allowedPositions T r c A Pbar =
      {P | IsRodConstrained T r P ∧ IsCableConstrained T c P ∧ IsAnchoredAt A Pbar P} := rfl

/-- Membership characterization of `allowedPositions`. -/
@[simp, grind =]
theorem mem_allowedPositions_iff {T : TensegrityTopology} {r : Fin T.rods → ℝ}
    {c : Fin T.cables → ℝ} {A : Set (Fin (2 * T.rods + T.beads))}
    {Pbar P : Fin (2 * T.rods + T.beads) → EuclideanSpace ℝ (Fin 3)} :
    P ∈ allowedPositions T r c A Pbar ↔
      IsRodConstrained T r P ∧ IsCableConstrained T c P ∧ IsAnchoredAt A Pbar P := Iff.rfl

/-! #### Planar four-point kite vs. collinear four-point benchmark -/

/-- Topology of the four-point kite tensegrity with two diagonal rods $\{0, 2\}, \{1, 3\}$ and four
perimeter cables $\{0, 1\}, \{1, 2\}, \{2, 3\}, \{3, 0\}$. -/
def kiteTopology : TensegrityTopology where
  rods := 2; beads := 0; cables := 4
  rodPairs := ![s(0, 2), s(1, 3)]
  cablePairs := ![s(0, 1), s(1, 2), s(2, 3), s(3, 0)]

/-- Definitional unfolding of `kiteTopology`. -/
theorem kiteTopology_def :
    kiteTopology = ⟨2, 0, 4, ![s(0, 2), s(1, 3)], ![s(0, 1), s(1, 2), s(2, 3), s(3, 0)]⟩ := rfl

/-- Canonical planar convex kite (diamond) configuration $((1, 0, 0), (0, 1, 0), (-1, 0, 0),
(0, -1, 0))$ in the plane $z = 0$ of $\mathbb{R}^3$. -/
noncomputable def kiteConfig : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[-1, 0, 0], !₂[0, -1, 0]]

/-- Definitional unfolding of `kiteConfig`. -/
theorem kiteConfig_def :
    kiteConfig = ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[-1, 0, 0], !₂[0, -1, 0]] := rfl

/-- Static force-density equilibrium for a four-point kite framework with diagonal rods
$\{0, 2\}, \{1, 3\}$ carrying compressions $\omega_0, \omega_1$ and perimeter cables
$\{0, 1\}, \{1, 2\}, \{2, 3\}, \{3, 0\}$ carrying tensions $q_0, q_1, q_2, q_3$: at each vertex
$i$, the inward pull of the two incident perimeter cables balances the outward push of the incident
diagonal rod. -/
def IsKiteForceEquilibrium (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (q : Fin 4 → ℝ) (ω : Fin 2 → ℝ) : Prop :=
  q 0 • (P 1 - P 0) + q 3 • (P 3 - P 0) + ω 0 • (P 0 - P 2) = 0 ∧
  q 0 • (P 0 - P 1) + q 1 • (P 2 - P 1) + ω 1 • (P 1 - P 3) = 0 ∧
  q 1 • (P 1 - P 2) + q 2 • (P 3 - P 2) + ω 0 • (P 2 - P 0) = 0 ∧
  q 2 • (P 2 - P 3) + q 3 • (P 0 - P 3) + ω 1 • (P 3 - P 1) = 0

/-- Definitional unfolding of `IsKiteForceEquilibrium`. -/
theorem isKiteForceEquilibrium_def (P : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (q : Fin 4 → ℝ) (ω : Fin 2 → ℝ) :
    IsKiteForceEquilibrium P q ω =
      (q 0 • (P 1 - P 0) + q 3 • (P 3 - P 0) + ω 0 • (P 0 - P 2) = 0 ∧
       q 0 • (P 0 - P 1) + q 1 • (P 2 - P 1) + ω 1 • (P 1 - P 3) = 0 ∧
       q 1 • (P 1 - P 2) + q 2 • (P 3 - P 2) + ω 0 • (P 2 - P 0) = 0 ∧
       q 2 • (P 2 - P 3) + q 3 • (P 0 - P 3) + ω 1 • (P 3 - P 1) = 0) := rfl

private lemma norm_sq_eq_coord_sum (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-- The planar convex kite `kiteConfig` is non-collinear, satisfies rod lengths $2$ and cable
lengths $\sqrt{2}$, and admits strictly positive cable tension densities $q_e = 1$ in static
equilibrium with strictly positive rod compression densities $\omega_r = 1$. -/
theorem isKiteForceEquilibrium_kiteConfig :
    ¬ Collinear ℝ (Set.range kiteConfig) ∧
    kiteConfig ∈ allowedPositions kiteTopology (fun _ ↦ 2) (fun _ ↦ Real.sqrt 2) ∅ kiteConfig ∧
    IsKiteForceEquilibrium kiteConfig (fun _ ↦ 1) (fun _ ↦ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hcol
    have hsub : ({kiteConfig 0, kiteConfig 1, kiteConfig 2} : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        Set.range kiteConfig := by
      rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert (kiteConfig 0) _)).mp
      (hcol.subset hsub)
    obtain ⟨t₁, ht₁⟩ := hv (kiteConfig 1) (by simp)
    obtain ⟨t₂, ht₂⟩ := hv (kiteConfig 2) (by simp)
    have h10 : (0 : ℝ) = t₁ * v 0 + 1 := by
      simpa [kiteConfig, vadd_eq_add] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ht₁
    have h11 : (1 : ℝ) = t₁ * v 1 := by
      simpa [kiteConfig, vadd_eq_add] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) ht₁
    have h20 : (-1 : ℝ) = t₂ * v 0 + 1 := by
      simpa [kiteConfig, vadd_eq_add] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ht₂
    have h21 : (0 : ℝ) = t₂ * v 1 := by
      simpa [kiteConfig, vadd_eq_add] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) ht₂
    have hmul : (t₁ * v 0) * (t₂ * v 1) - (t₂ * v 0) * (t₁ * v 1) = 0 := by ring
    have ht10 : t₁ * v 0 = -1 := by linarith
    have ht11 : t₁ * v 1 = 1 := by linarith
    have ht20 : t₂ * v 0 = -2 := by linarith
    have ht21 : t₂ * v 1 = 0 := by linarith
    rw [ht10, ht11, ht20, ht21] at hmul; norm_num at hmul
  · refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun _ h ↦ h.elim⟩
    · fin_cases e <;> simp [kiteTopology, kiteConfig, norm_sq_eq_coord_sum] <;> norm_num
    · fin_cases e <;>
        simp [kiteTopology, kiteConfig, norm_sq_eq_coord_sum,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (ext a; fin_cases a <;> simp [kiteConfig])

/-- Global shape uniqueness of the four-point kite in $\mathbb{R}^3$: every configuration $Q$
satisfying the diagonal rod constraints $\|Q_0 - Q_2\|^2 = \|Q_1 - Q_3\|^2 = 4$ and perimeter cable
bounds $\|Q_i - Q_{i+1}\|^2 \le 2$ has identical pairwise distances to `kiteConfig` (perpendicular
bisecting rods of length $2$ and taut cables of squared length $2$). -/
theorem kiteConfig_unique_shape_of_allowed
    (Q : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (hrod : IsRodConstrained kiteTopology (fun _ ↦ 2) Q)
    (hcab : IsCableConstrained kiteTopology (fun _ ↦ Real.sqrt 2) Q) :
    (∀ i j : Fin 4, sqDist Q i j = sqDist kiteConfig i j) ∧
      Q 0 + Q 2 = Q 1 + Q 3 ∧ ⟪Q 0 - Q 2, Q 1 - Q 3⟫_ℝ = 0 := by
  have hrod' : ∀ e : Fin 2, sqDistSym2 Q (kiteTopology.rodPairs e) = (2 : ℝ) ^ 2 := hrod
  have hcab' : ∀ e : Fin 4, sqDistSym2 Q (kiteTopology.cablePairs e) ≤ Real.sqrt 2 ^ 2 := hcab
  have hr0' : ‖Q 0 - Q 2‖ = 2 := by simpa [kiteTopology] using hrod' 0
  have hr1' : ‖Q 1 - Q 3‖ = 2 := by simpa [kiteTopology] using hrod' 1
  have hr0 : ‖Q 0 - Q 2‖ ^ 2 = 4 := by rw [hr0']; norm_num
  have hr1 : ‖Q 1 - Q 3‖ ^ 2 = 4 := by rw [hr1']; norm_num
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc0 : ‖Q 0 - Q 1‖ ^ 2 ≤ 2 := by simpa [kiteTopology, hs2] using hcab' 0
  have hc1 : ‖Q 1 - Q 2‖ ^ 2 ≤ 2 := by simpa [kiteTopology, hs2] using hcab' 1
  have hc2 : ‖Q 2 - Q 3‖ ^ 2 ≤ 2 := by simpa [kiteTopology, hs2] using hcab' 2
  have hc3 : ‖Q 3 - Q 0‖ ^ 2 ≤ 2 := by simpa [kiteTopology, hs2] using hcab' 3
  have hident : ‖Q 0 - Q 1‖ ^ 2 + ‖Q 1 - Q 2‖ ^ 2 + ‖Q 2 - Q 3‖ ^ 2 + ‖Q 3 - Q 0‖ ^ 2 =
      ‖Q 0 - Q 2‖ ^ 2 + ‖Q 1 - Q 3‖ ^ 2 + ‖(Q 0 + Q 2) - (Q 1 + Q 3)‖ ^ 2 := by
    simp only [norm_sq_eq_coord_sum, PiLp.sub_apply, PiLp.add_apply]; ring
  have hmid_sq : ‖(Q 0 + Q 2) - (Q 1 + Q 3)‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ‖(Q 0 + Q 2) - (Q 1 + Q 3)‖ ^ 2 := sq_nonneg _; linarith
  have hmid : Q 0 + Q 2 = Q 1 + Q 3 :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hmid_sq))
  have heq0 : ‖Q 0 - Q 1‖ ^ 2 = 2 := by linarith
  have heq1 : ‖Q 1 - Q 2‖ ^ 2 = 2 := by linarith
  have heq2 : ‖Q 2 - Q 3‖ ^ 2 = 2 := by linarith
  have heq3 : ‖Q 3 - Q 0‖ ^ 2 = 2 := by linarith
  have horth : ⟪Q 0 - Q 2, Q 1 - Q 3⟫_ℝ = 0 := by
    have hdiff : ‖Q 0 - Q 1‖ ^ 2 - ‖Q 1 - Q 2‖ ^ 2 + ‖Q 2 - Q 3‖ ^ 2 - ‖Q 3 - Q 0‖ ^ 2 =
        -2 * ⟪Q 0 - Q 2, Q 1 - Q 3⟫_ℝ := by
      simp only [norm_sq_eq_coord_sum, PiLp.inner_apply, Fin.sum_univ_three,
        PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
    linarith
  have hlt : ∀ a b : Fin 4, a < b → sqDist Q a b = sqDist kiteConfig a b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    · change ‖Q 0 - Q 1‖ ^ 2 = sqDist kiteConfig 0 1
      rw [heq0, sqDist_eq_coord_sum]; simp [kiteConfig]; norm_num
    · change ‖Q 0 - Q 2‖ ^ 2 = sqDist kiteConfig 0 2
      rw [hr0, sqDist_eq_coord_sum]; simp [kiteConfig]; norm_num
    · change ‖Q 0 - Q 3‖ ^ 2 = sqDist kiteConfig 0 3
      rw [norm_sub_rev, heq3, sqDist_eq_coord_sum]; simp [kiteConfig]; norm_num
    · change ‖Q 1 - Q 2‖ ^ 2 = sqDist kiteConfig 1 2
      rw [heq1, sqDist_eq_coord_sum]; simp [kiteConfig]; norm_num
    · change ‖Q 1 - Q 3‖ ^ 2 = sqDist kiteConfig 1 3
      rw [hr1, sqDist_eq_coord_sum]; simp [kiteConfig]; norm_num
    · change ‖Q 2 - Q 3‖ ^ 2 = sqDist kiteConfig 2 3
      rw [heq2, sqDist_eq_coord_sum]; simp [kiteConfig]; norm_num
  refine ⟨fun i j ↦ ?_, hmid, horth⟩
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hlt i j hij
  · simp
  · rw [sqDist_comm Q i j, sqDist_comm kiteConfig i j]; exact hlt j i hij

private lemma mem_affineSpan_compl_of_smul_sub_eq
    {P : Fin 4 → EuclideanSpace ℝ (Fin 3)} {s c₁ c₂ : ℝ} {i j₁ j₂ j₃ : Fin 4}
    (hs : s ≠ 0) (hj₁ : j₁ ≠ i) (hj₂ : j₂ ≠ i) (hj₃ : j₃ ≠ i)
    (heq : s • (P i - P j₁) = c₁ • (P j₂ - P j₁) + c₂ • (P j₃ - P j₁)) :
    P i ∈ affineSpan ℝ (P '' {j : Fin 4 | j ≠ i}) := by
  have hsub : P i - P j₁ = (c₁ / s) • (P j₂ - P j₁) + (c₂ / s) • (P j₃ - P j₁) := by
    calc P i - P j₁ = s⁻¹ • (s • (P i - P j₁)) := by rw [inv_smul_smul₀ hs]
      _ = s⁻¹ • (c₁ • (P j₂ - P j₁) + c₂ • (P j₃ - P j₁)) := by rw [heq]
      _ = _ := by rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have hm₁ : P j₁ ∈ P '' {j : Fin 4 | j ≠ i} := ⟨j₁, hj₁, rfl⟩
  have hm₂ : P j₂ ∈ P '' {j : Fin 4 | j ≠ i} := ⟨j₂, hj₂, rfl⟩
  have hm₃ : P j₃ ∈ P '' {j : Fin 4 | j ≠ i} := ⟨j₃, hj₃, rfl⟩
  have hdir : P i -ᵥ P j₁ ∈ (affineSpan ℝ (P '' {j : Fin 4 | j ≠ i})).direction := by
    rw [direction_affineSpan]
    change P i - P j₁ ∈ _
    rw [hsub]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hm₂ hm₁))
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ hm₃ hm₁))
  simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir (mem_affineSpan ℝ hm₁)

/-- If three of the four vertices of a kite framework are collinear and the four vertices do not
all collapse onto a single line, no static equilibrium with strictly positive perimeter cable
tensions $q_e > 0$ exists: summing the opposite-rod vertex equations forces every vertex into the
affine span of the remaining three vertices, so collinearity of three vertices forces all four
vertices to be collinear. -/
theorem not_isKiteForceEquilibrium_of_three_collinear
    {P : Fin 4 → EuclideanSpace ℝ (Fin 3)} {i : Fin 4}
    (hcol : Collinear ℝ (P '' {j : Fin 4 | j ≠ i}))
    (hncol : ¬ Collinear ℝ (Set.range P))
    {q : Fin 4 → ℝ} (hq : ∀ e : Fin 4, 0 < q e) (ω : Fin 2 → ℝ) :
    ¬ IsKiteForceEquilibrium P q ω := by
  rintro ⟨_, h1, _, h3⟩
  apply hncol
  have hrel02 : (q 0 + q 3) • P 0 + (q 1 + q 2) • P 2 =
      (q 0 + q 1) • P 1 + (q 2 + q 3) • P 3 := by
    ext m
    have hm1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v m) h1
    have hm3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v m) h3
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul] at hm1 hm3 ⊢
    linarith
  have hrelm : ∀ m : Fin 3, (q 0 + q 3) * P 0 m + (q 1 + q 2) * P 2 m =
      (q 0 + q 1) * P 1 m + (q 2 + q 3) * P 3 m := fun m ↦ by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v m) hrel02
  have hpi : P i ∈ affineSpan ℝ (P '' {j : Fin 4 | j ≠ i}) := by
    fin_cases i
    · change P 0 ∈ affineSpan ℝ (P '' {j : Fin 4 | j ≠ 0})
      exact mem_affineSpan_compl_of_smul_sub_eq (s := q 0 + q 3)
        (c₁ := -(q 1 + q 2)) (c₂ := q 2 + q 3) (j₁ := 1) (j₂ := 2) (j₃ := 3)
        (by linarith [hq 0, hq 3]) (by decide) (by decide) (by decide) (by
          ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [hrelm m])
    · change P 1 ∈ affineSpan ℝ (P '' {j : Fin 4 | j ≠ 1})
      exact mem_affineSpan_compl_of_smul_sub_eq (s := q 0 + q 1)
        (c₁ := q 1 + q 2) (c₂ := -(q 2 + q 3)) (j₁ := 0) (j₂ := 2) (j₃ := 3)
        (by linarith [hq 0, hq 1]) (by decide) (by decide) (by decide) (by
          ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [hrelm m])
    · change P 2 ∈ affineSpan ℝ (P '' {j : Fin 4 | j ≠ 2})
      exact mem_affineSpan_compl_of_smul_sub_eq (s := q 1 + q 2)
        (c₁ := -(q 0 + q 3)) (c₂ := q 2 + q 3) (j₁ := 1) (j₂ := 0) (j₃ := 3)
        (by linarith [hq 1, hq 2]) (by decide) (by decide) (by decide) (by
          ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [hrelm m])
    · change P 3 ∈ affineSpan ℝ (P '' {j : Fin 4 | j ≠ 3})
      exact mem_affineSpan_compl_of_smul_sub_eq (s := q 2 + q 3)
        (c₁ := -(q 0 + q 1)) (c₂ := q 1 + q 2) (j₁ := 0) (j₂ := 1) (j₃ := 2)
        (by linarith [hq 2, hq 3]) (by decide) (by decide) (by decide) (by
          ext m; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [hrelm m])
  have hsub : Set.range P ⊆ (affineSpan ℝ (P '' {j : Fin 4 | j ≠ i}) : Set _) := by
    rintro _ ⟨k, rfl⟩
    by_cases hki : k = i
    · exact hki ▸ hpi
    · exact mem_affineSpan ℝ ⟨k, hki, rfl⟩
  have hspan_le : vectorSpan ℝ (Set.range P) ≤ vectorSpan ℝ (P '' {j : Fin 4 | j ≠ i}) := by
    rw [← direction_affineSpan, ← direction_affineSpan]
    exact AffineSubspace.direction_le (affineSpan_le.mpr hsub)
  rw [collinear_iff_rank_le_one] at hcol ⊢
  exact (Submodule.rank_mono hspan_le).trans hcol

/-! ### Subsection 2.1: Translations, infinitesimal motions, rigid-body vectors, and Euler map -/

/-- Rigid translation of an $N$-joint configuration $P$ by
$T = (t_x, t_y, t_z) \in \mathbb{R}^3$. -/
def translateConfig {N : ℕ} (T : EuclideanSpace ℝ (Fin 3))
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) : Fin N → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ P i + T

/-- Definitional unfolding of `translateConfig`. -/
theorem translateConfig_def {N : ℕ} (T : EuclideanSpace ℝ (Fin 3))
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) : translateConfig T P = fun i ↦ P i + T := rfl

/-- Evaluation of `translateConfig T P` at joint `i`. -/
@[simp, grind =]
theorem translateConfig_apply {N : ℕ} (T : EuclideanSpace ℝ (Fin 3))
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) : translateConfig T P i = P i + T := rfl

/-- Pairwise squared distances are invariant under uniform translation `translateConfig T`. -/
theorem sqDist_translateConfig {N : ℕ} (T : EuclideanSpace ℝ (Fin 3))
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    sqDist (translateConfig T P) i j = sqDist P i j := by simp [add_sub_add_right_eq_sub]

/-- Unordered pairwise squared distances are invariant under uniform translation. -/
@[simp, grind =]
theorem sqDistSym2_translateConfig {N : ℕ} (T : EuclideanSpace ℝ (Fin 3))
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (e : Sym2 (Fin N)) :
    sqDistSym2 (translateConfig T P) e = sqDistSym2 P e := by
  induction e using Sym2.ind with | _ i j => simp [add_sub_add_right_eq_sub]

/-- Rod equality constraints are invariant under uniform translation `translateConfig T`. -/
theorem isRodConstrained_translateConfig_iff (Top : TensegrityTopology) (r : Fin Top.rods → ℝ)
    (T : EuclideanSpace ℝ (Fin 3)) (P : Fin (2 * Top.rods + Top.beads) → EuclideanSpace ℝ (Fin 3)) :
    IsRodConstrained Top r (translateConfig T P) ↔ IsRodConstrained Top r P := by
  simp [IsRodConstrained]

/-- Cable inequality constraints are invariant under uniform translation `translateConfig T`. -/
theorem isCableConstrained_translateConfig_iff (Top : TensegrityTopology) (c : Fin Top.cables → ℝ)
    (T : EuclideanSpace ℝ (Fin 3)) (P : Fin (2 * Top.rods + Top.beads) → EuclideanSpace ℝ (Fin 3)) :
    IsCableConstrained Top c (translateConfig T P) ↔ IsCableConstrained Top c P := by
  simp [IsCableConstrained]

/-- First-order linear perturbation operator $\mathbf{A}(\varepsilon) = \mathbf{I} +
\varepsilon \mathbf{B}$ on $\mathbb{R}^3$. -/
def infinitesimalMotionOp (ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.id + ε • B

/-- Definitional unfolding of `infinitesimalMotionOp`. -/
theorem infinitesimalMotionOp_def (ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    infinitesimalMotionOp ε B = LinearMap.id + ε • B := rfl

/-- Evaluation of `infinitesimalMotionOp ε B` on a point $p \in \mathbb{R}^3$. -/
@[simp, grind =]
theorem infinitesimalMotionOp_apply (ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) : infinitesimalMotionOp ε B p = p + ε • B p := rfl

/-- Exact second-order expansion of pairwise squared distance under
$\mathbf{A}(\varepsilon) = \mathbf{I} + \varepsilon \mathbf{B}$: with $v_{ij} = P_i - P_j$,
$\|\mathbf{A}(\varepsilon) P_i - \mathbf{A}(\varepsilon) P_j\|^2 = \|v_{ij}\|^2 +
2 \varepsilon \langle v_{ij}, \mathbf{B} v_{ij} \rangle + \varepsilon^2 \|\mathbf{B} v_{ij}\|^2$. -/
theorem sqDist_infinitesimalMotionOp {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i j : Fin N) :
    sqDist (fun k ↦ infinitesimalMotionOp ε B (P k)) i j =
      sqDist P i j + 2 * ε * ⟪P i - P j, B (P i - P j)⟫_ℝ + ε ^ 2 * ‖B (P i - P j)‖ ^ 2 := by
  have hsub : (P i + ε • B (P i)) - (P j + ε • B (P j)) =
      (P i - P j) + ε • B (P i - P j) := by rw [map_sub, smul_sub]; abel
  rw [sqDist_def, sqDist_def]; simp only [infinitesimalMotionOp_apply]
  rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]; ring

/-- The perturbed squared distance $\|\mathbf{A}(\varepsilon) p - \mathbf{A}(\varepsilon) q\|^2$
equals $\|p - q\|^2 + \varepsilon^2 \|\mathbf{B}(p - q)\|^2$ (zero first-order rate of change of
squared length) for all $p, q \in \mathbb{R}^3$ and $\varepsilon \in \mathbb{R}$ if and only if
$\mathbf{B}$ is skew-symmetric (`EuclideanGeometry.IsSkewSymmetricLinearMap B`). -/
theorem sqDist_infinitesimalMotionOp_eq_iff_isSkewSymmetric
    (B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (∀ (ε : ℝ) (p q : EuclideanSpace ℝ (Fin 3)),
      ‖infinitesimalMotionOp ε B p - infinitesimalMotionOp ε B q‖ ^ 2 =
        ‖p - q‖ ^ 2 + ε ^ 2 * ‖B (p - q)‖ ^ 2) ↔
      EuclideanGeometry.IsSkewSymmetricLinearMap B := by
  constructor
  · intro h x y
    have hself : ∀ v : EuclideanSpace ℝ (Fin 3), ⟪v, B v⟫_ℝ = 0 := fun v ↦ by
      have hv := sqDist_infinitesimalMotionOp ![v, 0] B 1 0 1; have h1 := h 1 v 0
      simp only [sqDist_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_zero] at hv h1
      linarith
    have hxy := hself (x + y); have hx := hself x; have hy := hself y
    rw [map_add, inner_add_left, inner_add_right, inner_add_right] at hxy
    have hcomm : ⟪y, B x⟫_ℝ = ⟪B x, y⟫_ℝ := real_inner_comm (B x) y
    linarith
  · intro hB ε p q
    have hv := sqDist_infinitesimalMotionOp ![p, q] B ε 0 1
    simp only [sqDist_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hv
    have hzero : ⟪p - q, B (p - q)⟫_ℝ = 0 := by rw [real_inner_comm]; exact hB.inner_self_eq_zero _
    rw [hv, hzero]; ring

/-- The three rigid-body translation generators $\mathbf{r}_0, \mathbf{r}_1, \mathbf{r}_2$ in
`Fin N → EuclideanSpace ℝ (Fin 3)`: for $a \in \{0, 1, 2\}$, `rigidTranslationVec N a` assigns the
standard unit vector $e_a$ to every joint $i \in \{0, \dots, N - 1\}$. -/
noncomputable def rigidTranslationVec (N : ℕ) (a : Fin 3) : Fin N → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ EuclideanSpace.single a 1

/-- Definitional unfolding of `rigidTranslationVec`. -/
theorem rigidTranslationVec_def (N : ℕ) (a : Fin 3) :
    rigidTranslationVec N a = fun _ ↦ EuclideanSpace.single a 1 := rfl

/-- Coordinate evaluation of `rigidTranslationVec N a` at joint `i` and axis `b`. -/
@[simp, grind =]
theorem rigidTranslationVec_apply {N : ℕ} (a : Fin 3) (i : Fin N) (b : Fin 3) :
    rigidTranslationVec N a i b = if b = a then 1 else 0 := by
  simp [rigidTranslationVec, PiLp.single_apply]

/-- Infinitesimal rotation linear operators $L_0, L_1, L_2$ on $\mathbb{R}^3$ corresponding to
$\mathbf{r}_3, \mathbf{r}_4, \mathbf{r}_5$:
$L_0(x, y, z) = (0, z, -y)$, $L_1(x, y, z) = (z, 0, -x)$, and $L_2(x, y, z) = (y, -x, 0)$. -/
noncomputable def rigidRotLinMap :
    Fin 3 → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  | 0 => { toFun := fun p ↦ !₂[0, p 2, -p 1]
           map_add' := fun p q ↦ by ext b; fin_cases b <;> simp; ring
           map_smul' := fun c p ↦ by ext b; fin_cases b <;> simp }
  | 1 => { toFun := fun p ↦ !₂[p 2, 0, -p 0]
           map_add' := fun p q ↦ by ext b; fin_cases b <;> simp; ring
           map_smul' := fun c p ↦ by ext b; fin_cases b <;> simp }
  | 2 => { toFun := fun p ↦ !₂[p 1, -p 0, 0]
           map_add' := fun p q ↦ by ext b; fin_cases b <;> simp; ring
           map_smul' := fun c p ↦ by ext b; fin_cases b <;> simp }

/-- Each infinitesimal rotation generator `rigidRotLinMap a` is skew-symmetric on $\mathbb{R}^3$. -/
theorem isSkewSymmetricLinearMap_rigidRotLinMap (a : Fin 3) :
    EuclideanGeometry.IsSkewSymmetricLinearMap (rigidRotLinMap a) := by
  intro x y; fin_cases a <;> simp [rigidRotLinMap, PiLp.inner_apply, Fin.sum_univ_three]

private lemma eq_linComb_rigidRotLinMap
    {A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : EuclideanGeometry.IsSkewSymmetricLinearMap A) :
    A = A (EuclideanSpace.single 2 1) 1 • rigidRotLinMap 0 +
      A (EuclideanSpace.single 2 1) 0 • rigidRotLinMap 1 +
      A (EuclideanSpace.single 1 1) 0 • rigidRotLinMap 2 := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  have hentry : ∀ i j : Fin 3, A (e j) i + A (e i) j = 0 := fun i j ↦ by
    have h := hA (e j) (e i)
    have h1 : ⟪A (e j), e i⟫_ℝ = A (e j) i := by simp [e, PiLp.inner_apply, PiLp.single_apply]
    have h2 : ⟪e j, A (e i)⟫_ℝ = A (e i) j := by simp [e, PiLp.inner_apply, PiLp.single_apply]
    linarith
  have h00 : A (e 0) 0 = 0 := by linarith [hentry 0 0]
  have h11 : A (e 1) 1 = 0 := by linarith [hentry 1 1]
  have h22 : A (e 2) 2 = 0 := by linarith [hentry 2 2]
  have h10 : A (e 0) 1 = -A (e 1) 0 := by linarith [hentry 1 0]
  have h20 : A (e 0) 2 = -A (e 2) 0 := by linarith [hentry 2 0]
  have h21 : A (e 1) 2 = -A (e 2) 1 := by linarith [hentry 2 1]
  ext p b
  have hp : p = p 0 • e 0 + p 1 • e 1 + p 2 • e 2 := by ext c; fin_cases c <;> simp [e]
  conv_lhs => rw [hp]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  fin_cases b
  · change p 0 * A (e 0) 0 + p 1 * A (e 1) 0 + p 2 * A (e 2) 0 =
      (A (e 2) 1 • rigidRotLinMap 0 p + A (e 2) 0 • rigidRotLinMap 1 p +
        A (e 1) 0 • rigidRotLinMap 2 p) 0
    simp [rigidRotLinMap, h00]; ring
  · change p 0 * A (e 0) 1 + p 1 * A (e 1) 1 + p 2 * A (e 2) 1 =
      (A (e 2) 1 • rigidRotLinMap 0 p + A (e 2) 0 • rigidRotLinMap 1 p +
        A (e 1) 0 • rigidRotLinMap 2 p) 1
    simp [rigidRotLinMap, h11, h10]; ring
  · change p 0 * A (e 0) 2 + p 1 * A (e 1) 2 + p 2 * A (e 2) 2 =
      (A (e 2) 1 • rigidRotLinMap 0 p + A (e 2) 0 • rigidRotLinMap 1 p +
        A (e 1) 0 • rigidRotLinMap 2 p) 2
    simp [rigidRotLinMap, h22, h20, h21]; ring

/-- The three rigid-body rotation generators $\mathbf{r}_3, \mathbf{r}_4, \mathbf{r}_5$ evaluated
at configuration $P$: at joint $i$ with coordinates $(x_i, y_i, z_i)$, `rigidRotationVec P 0`
gives $(0, z_i, -y_i)$, `rigidRotationVec P 1` gives $(z_i, 0, -x_i)$, and
`rigidRotationVec P 2` gives $(y_i, -x_i, 0)$. -/
noncomputable def rigidRotationVec {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    Fin N → EuclideanSpace ℝ (Fin 3) := fun i ↦ rigidRotLinMap a (P i)

/-- Definitional unfolding of `rigidRotationVec`. -/
theorem rigidRotationVec_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    rigidRotationVec P a = fun i ↦ rigidRotLinMap a (P i) := rfl

/-- Evaluation of $\mathbf{r}_3$ (`rigidRotationVec P 0`) at joint `i` is $(0, z_i, -y_i)$. -/
@[simp, grind =]
theorem rigidRotationVec_zero_apply {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    rigidRotationVec P 0 i = !₂[0, P i 2, -P i 1] := rfl

/-- Evaluation of $\mathbf{r}_4$ (`rigidRotationVec P 1`) at joint `i` is $(z_i, 0, -x_i)$. -/
@[simp, grind =]
theorem rigidRotationVec_one_apply {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    rigidRotationVec P 1 i = !₂[P i 2, 0, -P i 0] := rfl

/-- Evaluation of $\mathbf{r}_5$ (`rigidRotationVec P 2`) at joint `i` is $(y_i, -x_i, 0)$. -/
@[simp, grind =]
theorem rigidRotationVec_two_apply {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    rigidRotationVec P 2 i = !₂[P i 1, -P i 0, 0] := rfl

/-- Combined family $\mathbf{r}_0, \dots, \mathbf{r}_5$ of six rigid-body motion generators at
configuration $P$: indices $0, 1, 2$ are the translation generators and indices $3, 4, 5$ are the
rotation generators. -/
noncomputable def rigidBodyVec {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Fin 6 → (Fin N → EuclideanSpace ℝ (Fin 3))
  | 0 => rigidTranslationVec N 0 | 1 => rigidTranslationVec N 1 | 2 => rigidTranslationVec N 2
  | 3 => rigidRotationVec P 0    | 4 => rigidRotationVec P 1    | 5 => rigidRotationVec P 2

/-- Linear combination $\sum_{m=0}^5 c_m \mathbf{r}_m(P)$ of the six rigid-body motion
generators. -/
noncomputable def rigidBodyCombo {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (c : Fin 6 → ℝ) :
    Fin N → EuclideanSpace ℝ (Fin 3) := ∑ m : Fin 6, c m • rigidBodyVec P m

/-- Definitional unfolding of `rigidBodyCombo`. -/
theorem rigidBodyCombo_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) (c : Fin 6 → ℝ) :
    rigidBodyCombo P c = ∑ m : Fin 6, c m • rigidBodyVec P m := rfl

private lemma rigidBodyCombo_apply_point {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : Fin 6 → ℝ) (i : Fin N) :
    rigidBodyCombo P c i =
      (c 3 • rigidRotLinMap 0 + c 4 • rigidRotLinMap 1 + c 5 • rigidRotLinMap 2) (P i) +
        !₂[c 0, c 1, c 2] := by
  ext b
  simp only [rigidBodyCombo_def, Fin.sum_univ_six, Finset.sum_apply, Pi.smul_apply,
    rigidBodyVec, rigidTranslationVec_apply, rigidRotationVec_def, LinearMap.add_apply,
    LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  fin_cases b <;> simp [rigidRotLinMap] <;> ring

/-- Bridge theorem to `PaperLib.Geometry.Euclidean.RigidMotion`: the $\mathbb{R}$-span of the
six rigid-body vectors $\mathbf{r}_0, \dots, \mathbf{r}_5$ equals the trivial infinitesimal flex
submodule `EuclideanGeometry.trivialFlexSubmodule P`. -/
theorem span_rigidBodyVec_eq_trivialFlexSubmodule {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Submodule.span ℝ (Set.range (rigidBodyVec P)) =
      EuclideanGeometry.trivialFlexSubmodule P := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, EuclideanGeometry.mem_trivialFlexSubmodule_iff]
    have h0skew : EuclideanGeometry.IsSkewSymmetricLinearMap
        (0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := fun x y ↦ by simp
    fin_cases m
    · refine ⟨fun x ↦ (0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) x +
          EuclideanSpace.single 0 1,
        EuclideanGeometry.isInfinitesimalRigidMotion_of_skewSymmetric_add_const h0skew _, by
          ext i b; simp [rigidBodyVec, rigidTranslationVec]⟩
    · refine ⟨fun x ↦ (0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) x +
          EuclideanSpace.single 1 1,
        EuclideanGeometry.isInfinitesimalRigidMotion_of_skewSymmetric_add_const h0skew _, by
          ext i b; simp [rigidBodyVec, rigidTranslationVec]⟩
    · refine ⟨fun x ↦ (0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) x +
          EuclideanSpace.single 2 1,
        EuclideanGeometry.isInfinitesimalRigidMotion_of_skewSymmetric_add_const h0skew _, by
          ext i b; simp [rigidBodyVec, rigidTranslationVec]⟩
    · refine ⟨fun x ↦ rigidRotLinMap 0 x + 0,
        EuclideanGeometry.isInfinitesimalRigidMotion_of_skewSymmetric_add_const
          (isSkewSymmetricLinearMap_rigidRotLinMap 0) 0, by
          ext i b; simp [rigidBodyVec, rigidRotLinMap]⟩
    · refine ⟨fun x ↦ rigidRotLinMap 1 x + 0,
        EuclideanGeometry.isInfinitesimalRigidMotion_of_skewSymmetric_add_const
          (isSkewSymmetricLinearMap_rigidRotLinMap 1) 0, by
          ext i b; simp [rigidBodyVec, rigidRotLinMap]⟩
    · refine ⟨fun x ↦ rigidRotLinMap 2 x + 0,
        EuclideanGeometry.isInfinitesimalRigidMotion_of_skewSymmetric_add_const
          (isSkewSymmetricLinearMap_rigidRotLinMap 2) 0, by
          ext i b; simp [rigidBodyVec, rigidRotLinMap]⟩
  · intro u hu
    rw [EuclideanGeometry.mem_trivialFlexSubmodule_iff] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    obtain ⟨A, hA, b, hAb⟩ :=
      EuclideanGeometry.isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hv
    let c : Fin 6 → ℝ
      | 0 => b 0 | 1 => b 1 | 2 => b 2
      | 3 => A (EuclideanSpace.single 2 1) 1
      | 4 => A (EuclideanSpace.single 2 1) 0
      | 5 => A (EuclideanSpace.single 1 1) 0
    have hcomb : rigidBodyCombo P c = v ∘ P := by
      ext i axis
      have hAeq := eq_linComb_rigidRotLinMap hA
      have hpt := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w axis)
        (rigidBodyCombo_apply_point P c i)
      have hAbpt := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w axis) (hAb (P i))
      have hbvec : !₂[c 0, c 1, c 2] = b := by ext k; fin_cases k <;> simp [c]
      have hlin : (c 3 • rigidRotLinMap 0 + c 4 • rigidRotLinMap 1 + c 5 • rigidRotLinMap 2) =
          A := by simpa [c] using hAeq.symm
      change rigidBodyCombo P c i axis = v (P i) axis
      rw [hpt, hAbpt, hlin, hbvec]
    rw [← hcomb, rigidBodyCombo_def]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

private lemma rigidRotLinMap_combo_ker_collinear {c3 c4 c5 : ℝ}
    (hne : c3 ≠ 0 ∨ c4 ≠ 0 ∨ c5 ≠ 0) (b : EuclideanSpace ℝ (Fin 3)) :
    Collinear ℝ ({p : EuclideanSpace ℝ (Fin 3) |
      (c3 • rigidRotLinMap 0 + c4 • rigidRotLinMap 1 + c5 • rigidRotLinMap 2) p + b = 0}) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hzero : ∀ p : EuclideanSpace ℝ (Fin 3),
      (c3 • rigidRotLinMap 0 + c4 • rigidRotLinMap 1 + c5 • rigidRotLinMap 2) p + b ≠ 0
  · refine ⟨0, 0, fun p hp ↦ (hzero p hp).elim⟩
  · push Not at hzero
    obtain ⟨p₀, hp₀⟩ := hzero
    refine ⟨p₀, !₂[c3, -c4, c5], fun p hp ↦ ?_⟩
    have hdiff : (c3 • rigidRotLinMap 0 + c4 • rigidRotLinMap 1 + c5 • rigidRotLinMap 2)
        (p - p₀) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (eq_neg_of_add_eq_zero_left hp).trans (eq_neg_of_add_eq_zero_left hp₀).symm
    have h0 : c4 * (p 2 - p₀ 2) + c5 * (p 1 - p₀ 1) = 0 := by
      have hm := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hdiff
      simp [rigidRotLinMap] at hm; linarith
    have h1 : c3 * (p 2 - p₀ 2) - c5 * (p 0 - p₀ 0) = 0 := by
      have hm := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hdiff
      simp [rigidRotLinMap] at hm; linarith
    have h2 : -c3 * (p 1 - p₀ 1) - c4 * (p 0 - p₀ 0) = 0 := by
      have hm := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hdiff
      simp [rigidRotLinMap] at hm; linarith
    rcases hne with hc3 | hc4 | hc5
    · refine ⟨(p 0 - p₀ 0) / c3, ?_⟩; ext k; fin_cases k
      · simp [vadd_eq_add]; field_simp; ring
      · apply mul_left_cancel₀ hc3
        simpa [vadd_eq_add] using (show c3 * p 1 = c3 * ((p 0 - p₀ 0) / c3 * (-c4) + p₀ 1) from
          by field_simp; linear_combination -h2)
      · apply mul_left_cancel₀ hc3
        simpa [vadd_eq_add] using (show c3 * p 2 = c3 * ((p 0 - p₀ 0) / c3 * c5 + p₀ 2) from
          by field_simp; linear_combination h1)
    · refine ⟨-(p 1 - p₀ 1) / c4, ?_⟩; ext k; fin_cases k
      · apply mul_left_cancel₀ hc4
        simpa [vadd_eq_add] using (show c4 * p 0 = c4 * (-(p 1 - p₀ 1) / c4 * c3 + p₀ 0) from
          by field_simp; linear_combination -h2)
      · simp [vadd_eq_add]; field_simp; ring
      · apply mul_left_cancel₀ hc4
        simpa [vadd_eq_add] using (show c4 * p 2 = c4 * (-(p 1 - p₀ 1) / c4 * c5 + p₀ 2) from
          by field_simp; linear_combination h0)
    · refine ⟨(p 2 - p₀ 2) / c5, ?_⟩; ext k; fin_cases k
      · apply mul_left_cancel₀ hc5
        simpa [vadd_eq_add] using (show c5 * p 0 = c5 * ((p 2 - p₀ 2) / c5 * c3 + p₀ 0) from
          by field_simp; linear_combination -h1)
      · apply mul_left_cancel₀ hc5
        simpa [vadd_eq_add] using (show c5 * p 1 = c5 * ((p 2 - p₀ 2) / c5 * (-c4) + p₀ 1) from
          by field_simp; linear_combination h0)
      · simp [vadd_eq_add]; field_simp; ring

/-- The six rigid-body motion vectors $\mathbf{r}_0, \dots, \mathbf{r}_5$ are linearly independent
if and only if the configuration $\{P_i \mid i \in \mathrm{Fin}\, N\}$ is not collinear
(equivalently, $1 < \mathrm{finrank}_{\mathbb{R}} (\mathrm{vectorSpan}_{\mathbb{R}}
(\mathrm{range}\, P))$). -/
theorem linearIndependent_rigidBodyVec_iff_not_collinear {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    LinearIndependent ℝ (rigidBodyVec P) ↔
      1 < Module.finrank ℝ (vectorSpan ℝ (Set.range P)) := by
  have hcol_iff : ¬ Collinear ℝ (Set.range P) ↔
      1 < Module.finrank ℝ (vectorSpan ℝ (Set.range P)) := by
    rw [collinear_iff_finrank_le_one, not_le]
  rw [← hcol_iff, Fintype.linearIndependent_iff]
  constructor
  · intro hli hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, v, hp⟩ := hcol
    let v' : EuclideanSpace ℝ (Fin 3) := if v = 0 then EuclideanSpace.single 0 1 else v
    have hv'_ne : v' ≠ 0 := by
      dsimp only [v']; split_ifs with hv0
      · intro h0; have h00 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h0; simp at h00
      · exact hv0
    have hp' : ∀ p ∈ Set.range P, ∃ r : ℝ, p = r • v' +ᵥ p₀ := fun p hmem ↦ by
      obtain ⟨r, hr⟩ := hp p hmem; dsimp only [v']; split_ifs with hv0
      · exact ⟨0, by simp [hv0] at hr; simp [hr]⟩
      · exact ⟨r, hr⟩
    let c : Fin 6 → ℝ
      | 0 => v' 1 * p₀ 2 - v' 2 * p₀ 1 | 1 => v' 2 * p₀ 0 - v' 0 * p₀ 2
      | 2 => v' 0 * p₀ 1 - v' 1 * p₀ 0 | 3 => v' 0 | 4 => -v' 1 | 5 => v' 2
    have hc_sum : ∑ m : Fin 6, c m • rigidBodyVec P m = 0 := by
      rw [← rigidBodyCombo_def]
      ext i axis
      obtain ⟨r, hr⟩ := hp' (P i) ⟨i, rfl⟩
      have h0 : P i 0 = r * v' 0 + p₀ 0 := by
        simpa [vadd_eq_add] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hr
      have h1 : P i 1 = r * v' 1 + p₀ 1 := by
        simpa [vadd_eq_add] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hr
      have h2 : P i 2 = r * v' 2 + p₀ 2 := by
        simpa [vadd_eq_add] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hr
      have hpt := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w axis)
        (rigidBodyCombo_apply_point P c i)
      change rigidBodyCombo P c i axis = 0; rw [hpt]
      fin_cases axis
      · change c 3 * 0 + c 4 * P i 2 + c 5 * P i 1 + c 0 = 0; dsimp only [c]; rw [h1, h2]; ring
      · change c 3 * P i 2 + c 4 * 0 + c 5 * (-P i 0) + c 1 = 0; dsimp only [c]; rw [h0, h2]; ring
      · change c 3 * (-P i 1) + c 4 * (-P i 0) + c 5 * 0 + c 2 = 0
        dsimp only [c]; rw [h0, h1]; ring
    have hcz := hli c hc_sum
    apply hv'_ne; ext k; fin_cases k
    · exact hcz 3
    · have h4 := hcz 4; dsimp only [c] at h4; exact neg_eq_zero.mp h4
    · exact hcz 5
  · intro hncol c hc m
    have hsum : rigidBodyCombo P c = 0 := by rw [rigidBodyCombo_def]; exact hc
    by_cases hrot : c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0
    · rcases hrot with ⟨hc3, hc4, hc5⟩
      have hne : Nonempty (Fin N) := by
        by_contra hemp; rw [not_nonempty_iff] at hemp
        exact hncol ((Set.range_eq_empty_iff.mpr hemp) ▸ collinear_empty ℝ _)
      obtain ⟨i₀⟩ := hne
      have hpt := congrFun hsum i₀
      rw [rigidBodyCombo_apply_point, hc3, hc4, hc5] at hpt
      simp only [zero_smul, add_zero, LinearMap.zero_apply, zero_add, Pi.zero_apply] at hpt
      have hc0 : c 0 = 0 := by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hpt
      have hc1 : c 1 = 0 := by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hpt
      have hc2 : c 2 = 0 := by simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hpt
      fin_cases m <;> assumption
    · push Not at hrot; exfalso; apply hncol
      have hker := rigidRotLinMap_combo_ker_collinear (by
        by_cases h3 : c 3 = 0
        · by_cases h4 : c 4 = 0
          · exact Or.inr (Or.inr (hrot h3 h4))
          · exact Or.inr (Or.inl h4)
        · exact Or.inl h3) !₂[c 0, c 1, c 2]
      refine hker.subset ?_
      rintro _ ⟨i, rfl⟩
      have hpt := congrFun hsum i; rw [rigidBodyCombo_apply_point] at hpt; exact hpt

/-- Collinearity sharpness: whenever the points $\{P_i \mid i \in \mathrm{Fin}\, N\}$ are collinear,
the six rigid-body vectors $\mathbf{r}_0, \dots, \mathbf{r}_5$ are linearly dependent (infinitesimal
rotation around the line axis vanishes identically on $P$). -/
theorem not_linearIndependent_rigidBodyVec_of_collinear {N : ℕ}
    {P : Fin N → EuclideanSpace ℝ (Fin 3)} (hcol : Collinear ℝ (Set.range P)) :
    ¬ LinearIndependent ℝ (rigidBodyVec P) := by
  rw [linearIndependent_rigidBodyVec_iff_not_collinear, not_lt, ← collinear_iff_finrank_le_one]
  exact hcol

/-! #### Explicit 3D Euler rigid-body operator and shape-coordinate basis -/

/-- Clockwise/coordinate-frame $x$-axis rotation matrix:
`[[1, 0, 0], [0, cos θ, sin θ], [0, -sin θ, cos θ]]`. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, Real.sin θ; 0, -Real.sin θ, Real.cos θ]

/-- Definitional unfolding of `rotX`. -/
theorem rotX_def (θ : ℝ) :
    rotX θ = !![1, 0, 0; 0, Real.cos θ, Real.sin θ; 0, -Real.sin θ, Real.cos θ] := rfl

/-- $y$-axis rotation matrix:
`[[cos θ, 0, sin θ], [0, 1, 0], [-sin θ, 0, cos θ]]`. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, 0, Real.sin θ; 0, 1, 0; -Real.sin θ, 0, Real.cos θ]

/-- Definitional unfolding of `rotY`. -/
theorem rotY_def (θ : ℝ) :
    rotY θ = !![Real.cos θ, 0, Real.sin θ; 0, 1, 0; -Real.sin θ, 0, Real.cos θ] := rfl

/-- $z$-axis rotation matrix:
`[[cos θ, sin θ, 0], [-sin θ, cos θ, 0], [0, 0, 1]]`. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, Real.sin θ, 0; -Real.sin θ, Real.cos θ, 0; 0, 0, 1]

/-- Definitional unfolding of `rotZ`. -/
theorem rotZ_def (θ : ℝ) :
    rotZ θ = !![Real.cos θ, Real.sin θ, 0; -Real.sin θ, Real.cos θ, 0; 0, 0, 1] := rfl

/-- `rotX θ` lies in the special orthogonal group `SO(3)` (`det = 1` and
`(rotX θ) * (rotX θ)ᵀ = 1`). -/
theorem rotX_mem_specialOrthogonalGroup (θ : ℝ) :
    rotX θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_,
    by rw [Matrix.det_fin_three]; simp [rotX]; linear_combination Real.cos_sq_add_sin_sq θ⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotX, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ

/-- `rotY θ` lies in the special orthogonal group `SO(3)`. -/
theorem rotY_mem_specialOrthogonalGroup (θ : ℝ) :
    rotY θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_,
    by rw [Matrix.det_fin_three]; simp [rotY]; linear_combination Real.cos_sq_add_sin_sq θ⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotY, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ

/-- `rotZ θ` lies in the special orthogonal group `SO(3)`. -/
theorem rotZ_mem_specialOrthogonalGroup (θ : ℝ) :
    rotZ θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_,
    by rw [Matrix.det_fin_three]; simp [rotZ]; linear_combination Real.cos_sq_add_sin_sq θ⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ

/-- Combined rotation matrix $R_{\mathrm{rot}}(r_3, r_4, r_5) = R_x(r_3) R_y(r_4) R_z(r_5) \in
SO(3)$. -/
noncomputable def eulerRotMatrix (r3 r4 r5 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotX r3 * (rotY r4 * rotZ r5)

/-- `eulerRotMatrix r3 r4 r5` lies in `SO(3)`. -/
theorem eulerRotMatrix_mem_specialOrthogonalGroup (r3 r4 r5 : ℝ) :
    eulerRotMatrix r3 r4 r5 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ (rotX_mem_specialOrthogonalGroup r3)
    (Submonoid.mul_mem _ (rotY_mem_specialOrthogonalGroup r4)
      (rotZ_mem_specialOrthogonalGroup r5))

private lemma mulVec_orthogonal_norm_sq {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
  have hMtM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM
  rw [norm_sq_eq_coord_sum, norm_sq_eq_coord_sum]
  have hdot : (M *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp := by
    calc (M *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ v.ofLp)
        = ((M *ᵥ v.ofLp) ᵥ* M) ⬝ᵥ v.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = (Mᵀ *ᵥ (M *ᵥ v.ofLp)) ⬝ᵥ v.ofLp := by rw [← Matrix.mulVec_transpose]
      _ = ((Mᵀ * M) *ᵥ v.ofLp) ⬝ᵥ v.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = v.ofLp ⬝ᵥ v.ofLp := by rw [hMtM, Matrix.one_mulVec]
  simpa [dotProduct, Fin.sum_univ_three, sq, add_assoc] using hdot

/-- Single-point 3D Euler rigid-body rotation-and-translation operator
$p \mapsto R_x(r_3)(R_y(r_4)(R_z(r_5) p)) + (r_0, r_1, r_2)$. -/
noncomputable def eulerRigidPoint (r0 r1 r2 r3 r4 r5 : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (rotX r3 *ᵥ (rotY r4 *ᵥ (rotZ r5 *ᵥ p.ofLp))) + !₂[r0, r1, r2]

/-- Definitional unfolding of `eulerRigidPoint`. -/
theorem eulerRigidPoint_def (r0 r1 r2 r3 r4 r5 : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    eulerRigidPoint r0 r1 r2 r3 r4 r5 p =
      WithLp.toLp 2 (rotX r3 *ᵥ (rotY r4 *ᵥ (rotZ r5 *ᵥ p.ofLp))) + !₂[r0, r1, r2] := rfl

/-- Evaluation of `eulerRigidPoint` at `(0, 0, 0, 0, 0, 0)` is the identity on $\mathbb{R}^3$. -/
@[simp, grind =]
theorem eulerRigidPoint_zero (p : EuclideanSpace ℝ (Fin 3)) :
    eulerRigidPoint 0 0 0 0 0 0 p = p := by
  ext a; fin_cases a <;> simp [eulerRigidPoint, rotX, rotY, rotZ, dotProduct, Fin.sum_univ_three]

/-- Full-configuration 3D Euler rigid-body operator `eulerRigidOp` applying `eulerRigidPoint`
jointwise to $P : \mathrm{Fin}\, N \to \mathbb{R}^3$. -/
noncomputable def eulerRigidOp (r0 r1 r2 r3 r4 r5 : ℝ) {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) : Fin N → EuclideanSpace ℝ (Fin 3) :=
  fun i ↦ eulerRigidPoint r0 r1 r2 r3 r4 r5 (P i)

/-- Definitional unfolding of `eulerRigidOp`. -/
theorem eulerRigidOp_def (r0 r1 r2 r3 r4 r5 : ℝ) {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    eulerRigidOp r0 r1 r2 r3 r4 r5 P = fun i ↦ eulerRigidPoint r0 r1 r2 r3 r4 r5 (P i) := rfl

/-- Evaluation of `eulerRigidOp` at joint `i`. -/
@[simp, grind =]
theorem eulerRigidOp_apply (r0 r1 r2 r3 r4 r5 : ℝ) {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    eulerRigidOp r0 r1 r2 r3 r4 r5 P i = eulerRigidPoint r0 r1 r2 r3 r4 r5 (P i) := rfl

/-- Evaluation of `eulerRigidOp` at zero parameters is the identity configuration. -/
@[simp, grind =]
theorem eulerRigidOp_zero {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3)) :
    eulerRigidOp 0 0 0 0 0 0 P = P := by ext i a; simp

/-- `eulerRigidOp` preserves every pairwise squared Euclidean distance `sqDist`, and therefore
preserves all rod equality constraints and cable inequality constraints. -/
theorem sqDist_eulerRigidOp (r0 r1 r2 r3 r4 r5 : ℝ) {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (i j : Fin N) :
    sqDist (eulerRigidOp r0 r1 r2 r3 r4 r5 P) i j = sqDist P i j := by
  rw [sqDist_def, sqDist_def, eulerRigidOp_apply, eulerRigidOp_apply]
  have hsub : eulerRigidPoint r0 r1 r2 r3 r4 r5 (P i) -
      eulerRigidPoint r0 r1 r2 r3 r4 r5 (P j) =
      WithLp.toLp 2 (eulerRotMatrix r3 r4 r5 *ᵥ (P i - P j).ofLp) := by
    simp only [eulerRigidPoint_def, eulerRotMatrix, add_sub_add_right_eq_sub,
      ← Matrix.mulVec_mulVec]
    ext a; simp [Matrix.mulVec_sub]
  rw [hsub]
  exact mulVec_orthogonal_norm_sq (eulerRotMatrix_mem_specialOrthogonalGroup r3 r4 r5).1 (P i - P j)

/-- Unordered pairwise squared distances are invariant under `eulerRigidOp`. -/
@[simp, grind =]
theorem sqDistSym2_eulerRigidOp (r0 r1 r2 r3 r4 r5 : ℝ) {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (e : Sym2 (Fin N)) :
    sqDistSym2 (eulerRigidOp r0 r1 r2 r3 r4 r5 P) e = sqDistSym2 P e := by
  induction e using Sym2.ind with | _ i j => exact sqDist_eulerRigidOp r0 r1 r2 r3 r4 r5 P i j

/-- Rod equality constraints are invariant under `eulerRigidOp`. -/
theorem isRodConstrained_eulerRigidOp_iff (Top : TensegrityTopology) (r : Fin Top.rods → ℝ)
    (r0 r1 r2 r3 r4 r5 : ℝ) (P : Fin (2 * Top.rods + Top.beads) → EuclideanSpace ℝ (Fin 3)) :
    IsRodConstrained Top r (eulerRigidOp r0 r1 r2 r3 r4 r5 P) ↔ IsRodConstrained Top r P := by
  simp [IsRodConstrained]

/-- Cable inequality constraints are invariant under `eulerRigidOp`. -/
theorem isCableConstrained_eulerRigidOp_iff (Top : TensegrityTopology) (c : Fin Top.cables → ℝ)
    (r0 r1 r2 r3 r4 r5 : ℝ) (P : Fin (2 * Top.rods + Top.beads) → EuclideanSpace ℝ (Fin 3)) :
    IsCableConstrained Top c (eulerRigidOp r0 r1 r2 r3 r4 r5 P) ↔ IsCableConstrained Top c P := by
  simp [IsCableConstrained]

/-- Tuple-parameterized 3D Euler operator $R_r(P)$ for $r : \mathrm{Fin}\, 6 \to \mathbb{R}$. -/
noncomputable def eulerRigidParamOp (r : Fin 6 → ℝ) {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) : Fin N → EuclideanSpace ℝ (Fin 3) :=
  eulerRigidOp (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) P

/-- Combined position-and-shape parameterization $P(r_0, \dots, r_5, v_6, \dots, v_{3N-1}) =
R_{(r_0, \dots, r_5)}(P + \sum_{k=6}^{3N-1} v_k \mathbf{v}_k)$. -/
noncomputable def shapePositionMap {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3)))
    (r : Fin 6 → ℝ) (s : Fin (3 * N - 6) → ℝ) : Fin N → EuclideanSpace ℝ (Fin 3) :=
  eulerRigidParamOp r (P + ∑ k : Fin (3 * N - 6), s k • v k)

/-- Definitional unfolding of `shapePositionMap`. -/
theorem shapePositionMap_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3)))
    (r : Fin 6 → ℝ) (s : Fin (3 * N - 6) → ℝ) :
    shapePositionMap P v r s = eulerRigidParamOp r (P + ∑ k : Fin (3 * N - 6), s k • v k) := rfl

private lemma hasDerivAt_toLp_fun {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {x : ℝ}
    (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (f' i) x) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 (f t) : ℝ → EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 f') x :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_pi.mpr hf)

/-- Differentiating the 3D Euler rigid-body operator $R_{t e_m}(P)$ at $t = 0$ with respect to each
single parameter $r_m$ ($m = 0, \dots, 5$) recovers the corresponding rigid-body motion generator
$\mathbf{r}_m(P) = \mathrm{rigidBodyVec}\ P\ m$. -/
theorem hasDerivAt_eulerRigidParamOp_single {N : ℕ}
    (P : Fin N → EuclideanSpace ℝ (Fin 3)) (m : Fin 6) :
    HasDerivAt (fun t : ℝ ↦ eulerRigidParamOp (Pi.single m t) P) (rigidBodyVec P m) 0 := by
  rw [hasDerivAt_pi]
  intro i
  have h0 : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
  have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hcos : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  fin_cases m
  · change HasDerivAt (fun t : ℝ ↦ eulerRigidPoint t 0 0 0 0 0 (P i))
      (rigidTranslationVec N 0 i) 0
    rw [show (fun t : ℝ ↦ eulerRigidPoint t 0 0 0 0 0 (P i)) =
        fun t ↦ WithLp.toLp 2 ![P i 0 + t, P i 1, P i 2] from by
          ext t a; fin_cases a <;>
            simp [eulerRigidPoint, rotX, rotY, rotZ, dotProduct, Fin.sum_univ_three],
      show rigidTranslationVec N 0 i = WithLp.toLp 2 ![1, 0, 0] from by ext a; fin_cases a <;> simp]
    refine hasDerivAt_toLp_fun fun a ↦ ?_
    fin_cases a <;> first
      | simpa using (hasDerivAt_const (0 : ℝ) (P i 0)).fun_add h0
      | simpa using hasDerivAt_const (0 : ℝ) _
  · change HasDerivAt (fun t : ℝ ↦ eulerRigidPoint 0 t 0 0 0 0 (P i))
      (rigidTranslationVec N 1 i) 0
    rw [show (fun t : ℝ ↦ eulerRigidPoint 0 t 0 0 0 0 (P i)) =
        fun t ↦ WithLp.toLp 2 ![P i 0, P i 1 + t, P i 2] from by
          ext t a; fin_cases a <;>
            simp [eulerRigidPoint, rotX, rotY, rotZ, dotProduct, Fin.sum_univ_three],
      show rigidTranslationVec N 1 i = WithLp.toLp 2 ![0, 1, 0] from by ext a; fin_cases a <;> simp]
    refine hasDerivAt_toLp_fun fun a ↦ ?_
    fin_cases a <;> first
      | simpa using (hasDerivAt_const (0 : ℝ) (P i 1)).fun_add h0
      | simpa using hasDerivAt_const (0 : ℝ) _
  · change HasDerivAt (fun t : ℝ ↦ eulerRigidPoint 0 0 t 0 0 0 (P i))
      (rigidTranslationVec N 2 i) 0
    rw [show (fun t : ℝ ↦ eulerRigidPoint 0 0 t 0 0 0 (P i)) =
        fun t ↦ WithLp.toLp 2 ![P i 0, P i 1, P i 2 + t] from by
          ext t a; fin_cases a <;>
            simp [eulerRigidPoint, rotX, rotY, rotZ, dotProduct, Fin.sum_univ_three],
      show rigidTranslationVec N 2 i = WithLp.toLp 2 ![0, 0, 1] from by ext a; fin_cases a <;> simp]
    refine hasDerivAt_toLp_fun fun a ↦ ?_
    fin_cases a <;> first
      | simpa using (hasDerivAt_const (0 : ℝ) (P i 2)).fun_add h0
      | simpa using hasDerivAt_const (0 : ℝ) _
  · change HasDerivAt (fun t : ℝ ↦ eulerRigidPoint 0 0 0 t 0 0 (P i))
      (rigidRotationVec P 0 i) 0
    rw [show (fun t : ℝ ↦ eulerRigidPoint 0 0 0 t 0 0 (P i)) =
        fun t ↦ WithLp.toLp 2 ![P i 0, Real.cos t * P i 1 + Real.sin t * P i 2,
          -Real.sin t * P i 1 + Real.cos t * P i 2] from by
          ext t a; fin_cases a <;>
            simp [eulerRigidPoint, rotX, rotY, rotZ, dotProduct, Fin.sum_univ_three],
      show rigidRotationVec P 0 i = WithLp.toLp 2 ![0, P i 2, -P i 1] from by
        ext a; fin_cases a <;> simp]
    refine hasDerivAt_toLp_fun fun a ↦ ?_
    fin_cases a
    · simpa using hasDerivAt_const (0 : ℝ) (P i 0)
    · simpa using (hcos.mul_const (P i 1)).fun_add (hsin.mul_const (P i 2))
    · simpa using (hsin.neg.mul_const (P i 1)).fun_add (hcos.mul_const (P i 2))
  · change HasDerivAt (fun t : ℝ ↦ eulerRigidPoint 0 0 0 0 t 0 (P i))
      (rigidRotationVec P 1 i) 0
    rw [show (fun t : ℝ ↦ eulerRigidPoint 0 0 0 0 t 0 (P i)) =
        fun t ↦ WithLp.toLp 2 ![Real.cos t * P i 0 + Real.sin t * P i 2, P i 1,
          -Real.sin t * P i 0 + Real.cos t * P i 2] from by
          ext t a; fin_cases a
          · simp [eulerRigidPoint, rotX, rotY, rotZ, dotProduct, Fin.sum_univ_three]; ring
          · simp [eulerRigidPoint, rotX, rotY, rotZ, dotProduct, Fin.sum_univ_three]
          · simp [eulerRigidPoint, rotX, rotY, rotZ, dotProduct, Fin.sum_univ_three]; ring,
      show rigidRotationVec P 1 i = WithLp.toLp 2 ![P i 2, 0, -P i 0] from by
        ext a; fin_cases a <;> simp]
    refine hasDerivAt_toLp_fun fun a ↦ ?_
    fin_cases a
    · simpa using (hcos.mul_const (P i 0)).fun_add (hsin.mul_const (P i 2))
    · simpa using hasDerivAt_const (0 : ℝ) (P i 1)
    · simpa using (hsin.neg.mul_const (P i 0)).fun_add (hcos.mul_const (P i 2))
  · change HasDerivAt (fun t : ℝ ↦ eulerRigidPoint 0 0 0 0 0 t (P i))
      (rigidRotationVec P 2 i) 0
    rw [show (fun t : ℝ ↦ eulerRigidPoint 0 0 0 0 0 t (P i)) =
        fun t ↦ WithLp.toLp 2 ![Real.cos t * P i 0 + Real.sin t * P i 1,
          -Real.sin t * P i 0 + Real.cos t * P i 1, P i 2] from by
          ext t a; fin_cases a <;>
            simp [eulerRigidPoint, rotX, rotY, rotZ, dotProduct, Fin.sum_univ_three],
      show rigidRotationVec P 2 i = WithLp.toLp 2 ![P i 1, -P i 0, 0] from by
        ext a; fin_cases a <;> simp]
    refine hasDerivAt_toLp_fun fun a ↦ ?_
    fin_cases a
    · simpa using (hcos.mul_const (P i 0)).fun_add (hsin.mul_const (P i 1))
    · simpa using (hsin.neg.mul_const (P i 0)).fun_add (hcos.mul_const (P i 1))
    · simpa using hasDerivAt_const (0 : ℝ) (P i 2)

/-- Combined $3N$-vector basis family `r₀, ..., r₅, v₆, ..., v_{3N-1}` indexed by `Fin (3 * N)`
when `2 ≤ N`. -/
noncomputable def shapeBasisVec {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3)))
    (k : Fin (3 * N)) : Fin N → EuclideanSpace ℝ (Fin 3) :=
  if hk : k.1 < 6 then rigidBodyVec P ⟨k.1, hk⟩
  else v ⟨k.1 - 6, by omega⟩

/-- Flattened $3N \times 3N$ shape Jacobian matrix `[\mathbf{r}_0, \dots, \mathbf{r}_5,
\mathbf{v}_6, \dots, \mathbf{v}_{3N-1}]` whose $k$-th column is the flattened coordinate vector
of `shapeBasisVec P v k`. -/
noncomputable def shapeJacobianMatrix {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3))) :
    Matrix (Fin (3 * N)) (Fin (3 * N)) ℝ :=
  Matrix.of fun row col ↦ configLinearEquivFlat N (shapeBasisVec P v col) row

/-- Definitional unfolding of `shapeJacobianMatrix`. -/
theorem shapeJacobianMatrix_def {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3))) :
    shapeJacobianMatrix P v =
      Matrix.of fun row col ↦ configLinearEquivFlat N (shapeBasisVec P v col) row := rfl

/-- Full-rank Jacobian equivalence: `shapeBasisVec P v` is linearly independent (hence forms a
basis of the $3N$-dimensional configuration space) iff `(shapeJacobianMatrix P v).det ≠ 0` iff
`(shapeJacobianMatrix P v).rank = 3 * N`. -/
theorem linearIndependent_shapeBasisVec_tfae {N : ℕ} (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3))) :
    List.TFAE
      [LinearIndependent ℝ (shapeBasisVec P v), (shapeJacobianMatrix P v).det ≠ 0,
       (shapeJacobianMatrix P v).rank = 3 * N] := by
  have hcol : LinearIndependent ℝ (shapeBasisVec P v) ↔
      LinearIndependent ℝ (shapeJacobianMatrix P v).col := by
    have hcomp : (shapeJacobianMatrix P v).col = fun col ↦ configLinearEquivFlat N
        (shapeBasisVec P v col) := by ext col row; rfl
    rw [hcomp]
    exact ((configLinearEquivFlat N).toLinearMap.linearIndependent_iff
      (configLinearEquivFlat N).ker).symm
  tfae_have 1 ↔ 2 := by
    rw [hcol, Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero]
  tfae_have 2 ↔ 3 := ⟨fun hdet ↦ by rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin],
    fun hrank hdet ↦ by
      have hnsurj : ¬ (shapeJacobianMatrix P v).mulVec.Surjective := by
        rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        exact not_not.mpr hdet
      rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin] at hnsurj
      exact hnsurj hrank⟩
  tfae_finish

/-- Unique $3N$-tuple shape-and-rigid-body expansion of any displacement $Q - P$ whenever `2 ≤ N`
and the shape Jacobian `shapeJacobianMatrix P v` has full rank $3N$. -/
theorem existsUnique_displacement_shapeCoords_of_rank_eq {N : ℕ} (hN : 2 ≤ N)
    (P Q : Fin N → EuclideanSpace ℝ (Fin 3))
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3)))
    (hrank : (shapeJacobianMatrix P v).rank = 3 * N) :
    ∃! cs : (Fin 6 → ℝ) × (Fin (3 * N - 6) → ℝ),
      Q - P = (∑ m : Fin 6, cs.1 m • rigidBodyVec P m) +
        ∑ k : Fin (3 * N - 6), cs.2 k • v k := by
  have hli : LinearIndependent ℝ (shapeBasisVec P v) :=
    ((linearIndependent_shapeBasisVec_tfae P v).out 1 3).mpr hrank
  have hspan : Submodule.span ℝ (Set.range (shapeBasisVec P v)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, (configLinearEquivFlat N).finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  let b := Module.Basis.mk hli hspan.ge
  let e : Fin 6 ⊕ Fin (3 * N - 6) ≃ Fin (3 * N) :=
    { toFun := Sum.elim (fun m ↦ ⟨m.1, by omega⟩) (fun k ↦ ⟨6 + k.1, by omega⟩)
      invFun := fun idx ↦
        if hidx : idx.1 < 6 then Sum.inl ⟨idx.1, hidx⟩ else Sum.inr ⟨idx.1 - 6, by omega⟩
      left_inv := by
        rintro (m | k)
        · simp
        · simp [show ¬ (6 + k.1 < 6) by omega]
      right_inv := fun idx ↦ by
        dsimp only; split_ifs with hidx
        · ext; simp
        · ext; simp; omega }
  have h2 : ∀ k : Fin (3 * N - 6), shapeBasisVec P v (e (Sum.inr k)) = v k := fun k ↦ by
    have hk : ¬ (e (Sum.inr k)).1 < 6 := by simp [e]
    simp only [shapeBasisVec, hk, ↓reduceDIte]
    congr 1; exact Fin.ext (by simp [e])
  have hsum : ∀ cs : (Fin 6 → ℝ) × (Fin (3 * N - 6) → ℝ),
      (∑ m : Fin 6, cs.1 m • rigidBodyVec P m) + ∑ k : Fin (3 * N - 6), cs.2 k • v k =
        ∑ idx : Fin (3 * N), Sum.elim cs.1 cs.2 (e.symm idx) • b idx := by
    intro cs
    rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, b, Module.Basis.coe_mk]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h2]
  let c₀ : Fin 6 → ℝ := fun m ↦ b.repr (Q - P) (e (Sum.inl m))
  let s₀ : Fin (3 * N - 6) → ℝ := fun k ↦ b.repr (Q - P) (e (Sum.inr k))
  refine ⟨(c₀, s₀), ?_, ?_⟩
  · dsimp only; rw [hsum (c₀, s₀)]
    refine (b.sum_repr (Q - P)).symm.trans (Finset.sum_congr rfl fun idx _ ↦ ?_)
    obtain ⟨x, rfl⟩ := e.surjective idx
    cases x <;> simp [c₀, s₀]
  · rintro ⟨c, s⟩ hcs
    have heq : ∑ idx : Fin (3 * N),
        (Sum.elim c s (e.symm idx) - b.repr (Q - P) idx) • b idx = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
      rw [← hsum (c, s), ← hcs, b.sum_repr]
    have hcoeff : ∀ idx : Fin (3 * N),
        Sum.elim c s (e.symm idx) = b.repr (Q - P) idx := fun idx ↦
      sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent _ heq idx)
    refine Prod.ext (funext fun m ↦ ?_) (funext fun k ↦ ?_)
    · simpa [c₀] using hcoeff (e (Sum.inl m))
    · simpa [s₀] using hcoeff (e (Sum.inr k))

/-- Unique $3N$-tuple shape-and-rigid-body expansion of $P$ itself whenever `2 ≤ N` and the
shape Jacobian `shapeJacobianMatrix P v` has full rank $3N$. -/
theorem existsUnique_position_shapeCoords_of_rank_eq {N : ℕ} (hN : 2 ≤ N)
    (P : Fin N → EuclideanSpace ℝ (Fin 3))
    (v : Fin (3 * N - 6) → (Fin N → EuclideanSpace ℝ (Fin 3)))
    (hrank : (shapeJacobianMatrix P v).rank = 3 * N) :
    ∃! cs : (Fin 6 → ℝ) × (Fin (3 * N - 6) → ℝ),
      P = (∑ m : Fin 6, cs.1 m • rigidBodyVec P m) +
        ∑ k : Fin (3 * N - 6), cs.2 k • v k := by
  have hdisp := existsUnique_displacement_shapeCoords_of_rank_eq hN P ((2 : ℝ) • P) v hrank
  have h2P : (2 : ℝ) • P - P = P := by ext i a; simp; ring
  rwa [h2P] at hdisp

end Papers.arxiv_2101_09616
