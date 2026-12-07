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

public import Papers.arxiv_2111_11088.CarnotSymmetries
public import Papers.arxiv_2111_11088.GeometricAlgebra
public import Papers.arxiv_2111_11088.RotorConstruction

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# $(4,7)$ Geodesics in $\mathbb{G}_4$, $N/SO(3)$ Invariants, and Geodesic Steering

Formalizes Sections 4.2 and 5.2 of Hrdina, Návrat, Vašík, and Zalabová,
*A note on geometric algebras and control problems with SO(3)-symmetries* (`arXiv:2111.11088v2`)
under standard Lean axioms:

- **$\mathbb{G}_4$ embedding of $N$**: injective embedding of
  $N \cong \mathbb{R} \times \mathbb{R}^3 \times \mathbb{R}^3$ into
  $\bigwedge^1 \mathbb{R}^4 \oplus \bigwedge^2 \mathbb{R}^4 \subset \mathbb{G}_4$, the repaired
  geometric-algebra horizontal ODE, and equivariance under $SO(3) \hookrightarrow SO(4)$ lifted
  to $\mathrm{Spin}(4)$.
- **Canonical $(4,7)$ geodesics (Proposition `\label{geo}`, `\eqref{newgeo}`)**: closed-form
  canonical geodesics in coordinates and $\mathbb{G}_4$, lift to unit-speed normal extremals of
  `frame47`, and classification of every unit-speed normal extremal with nonzero vertical momentum
  up to $SO(3)$.
- **$N/SO(3)$ invariants and Proposition `\label{prop5}`**: the four $SO(3)$-invariants
  $(x, \ell \cdot \ell, (\ell \cdot y) e_1, y \cdot y)$, their $\mathbb{G}_4$ characterizations,
  orbit-separating completeness on $N/SO(3)$, and repaired formulas along canonical geodesics.
- **5-step geodesic steering and Example 5.2**: general and constructive `algorRotor` steering in
  $\mathbb{G}_4$ via the complete flag built from $\ell$, $e_1$, $y$, and $\ell \times y$, plus
  exact $\mathbb{G}_4$ embedding, invariants $(1, 14, -6, -9)$, and non-collinearity for the
  Example 5.2 target point.

## Main declarations
- `embed47X`, `embed47L`, `embed47Bivec`, `embed47`, `embed47_injective`,
  `embed47_horizontal_ode`, `so3ToSO4`, `spinConj_embed47_of_spinToMatrixSO`.
- `canonicalGeodesic47`, `canonicalGeodesic47GA`, `embed47_canonicalGeodesic47`,
  `canonicalGeodesic47_isNormalExtremal`, `exists_so3_canonicalGeodesic47_of_normalExtremal`.
- `invariants47`, `invariants47_so3Action47`, `ι_embed47L_mul_self`,
  `leftContract_embed47L_embed47Bivec_mul_eVec_zero`, `embed47Bivec_mul_self`,
  `exists_so3Action47_eq_iff`, `invariants47_canonicalGeodesic47`.
- `flagBasis47`, `steeringRotor47`, `geodesic_steering47_exists`,
  `geodesic_steering47_algorRotor`, `example52Target`, `embed47_example52Target`,
  `invariants47_example52Target`, `example52Target_cross_ne_zero`.

## Source correspondence
- `arxiv_version.tex`:
  - Section 4.2: `\eqref{xlGA}`, Proposition `\label{geo}` (`\eqref{newgeo}`), $N/SO(3)$
    invariants, Proposition `\label{prop5}` (`\eqref{inv2}`).
  - Section 5.2: 5-step steering scheme and Example 5.2 target point, invariants, and flag.
-/

public section

namespace Papers.arxiv_2111_11088

open CliffordAlgebra Matrix TauCeti.Matrix.SpecialOrthogonalGroup
open scoped Matrix

/-! ### 1. $\mathbb{G}_4$ Embedding of $N$, Horizontal ODE, and $SO(3) \hookrightarrow SO(4)$ -/

/-- Embed the scalar coordinate $x \in \mathbb{R}$ as $x e_1 \in \mathbb{R}^4$. -/
def embed47X (x : ℝ) : Fin 4 → ℝ := x • stdVec 4 0
theorem embed47X_def (x : ℝ) : embed47X x = x • stdVec 4 0 := by rfl
@[simp] theorem embed47X_zero (x : ℝ) : embed47X x 0 = x := by simp [embed47X_def, stdVec_apply]
@[simp] theorem embed47X_succ (x : ℝ) (j : Fin 3) : embed47X x j.succ = 0 := by
  simp [embed47X_def, stdVec_apply]

/-- Embed $\ell \in \mathbb{R}^3$ into $\mathrm{span}\{e_2, e_3, e_4\} \subset \mathbb{R}^4$. -/
def embed47L (l : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cons 0 l
theorem embed47L_def (l : Fin 3 → ℝ) : embed47L l = Fin.cons 0 l := by rfl
@[simp] theorem embed47L_zero (l : Fin 3 → ℝ) : embed47L l 0 = 0 := by rfl
@[simp] theorem embed47L_succ (l : Fin 3 → ℝ) (j : Fin 3) : embed47L l j.succ = l j := by rfl
@[simp] theorem embed47L_zero_vec : embed47L 0 = 0 := by
  ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
@[simp] theorem embed47L_add (u v : Fin 3 → ℝ) : embed47L (u + v) = embed47L u + embed47L v := by
  ext i; exact Fin.cases (by simp) (fun _ ↦ rfl) i
@[simp] theorem embed47L_sub (u v : Fin 3 → ℝ) : embed47L (u - v) = embed47L u - embed47L v := by
  ext i; exact Fin.cases (by simp) (fun _ ↦ rfl) i
@[simp] theorem embed47L_smul (c : ℝ) (v : Fin 3 → ℝ) : embed47L (c • v) = c • embed47L v := by
  ext i; exact Fin.cases (by simp) (fun _ ↦ rfl) i

/-- `embed47L` is injective. -/
theorem embed47L_injective : Function.Injective embed47L := fun _ _ h ↦
  funext fun j ↦ by simpa using congrFun h j.succ

/-- `embed47L` preserves Euclidean dot products. -/
@[simp] theorem embed47L_dotProduct_embed47L (u v : Fin 3 → ℝ) :
    embed47L u ⬝ᵥ embed47L v = u ⬝ᵥ v := by simp [embed47L_def, dotProduct, Fin.sum_univ_succ]

/-- `stdVec 4 0` is orthogonal to every embedded 3-vector `embed47L v`. -/
theorem stdVec_zero_dotProduct_embed47L (v : Fin 3 → ℝ) :
    stdVec 4 0 ⬝ᵥ embed47L v = 0 := by simp

/-- Every embedded 3-vector `embed47L v` is orthogonal to `stdVec 4 0`. -/
theorem embed47L_dotProduct_stdVec_zero (v : Fin 3 → ℝ) :
    embed47L v ⬝ᵥ stdVec 4 0 = 0 := by simp

/-- Basis expansion of `embed47L v` in `stdVec 4 j.succ`. -/
theorem embed47L_eq_sum (v : Fin 3 → ℝ) : embed47L v = ∑ j : Fin 3, v j • stdVec 4 j.succ := by
  ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp [embed47L_zero, stdVec_apply, (Fin.succ_ne_zero _).symm]
  · simp [embed47L_succ, stdVec_apply]

/-- Coordinate vector `Fin.cons x l` decomposes as `embed47X x + embed47L l`. -/
theorem cons_eq_embed47X_add_embed47L (x : ℝ) (l : Fin 3 → ℝ) :
    (Fin.cons x l : Fin 4 → ℝ) = embed47X x + embed47L l := by
  ext i; exact Fin.cases (by simp) (fun j ↦ by simp) i

/-- Embed $y \in \mathbb{R}^3$ as $\sum_{j=0}^{2} y_j (e_1 \wedge e_{j+2}) \in \mathbb{G}_4$. -/
noncomputable def embed47Bivec (y : Fin 3 → ℝ) : GeometricAlgebra 4 :=
  ∑ j : Fin 3, y j • wedge2 (stdVec 4 0) (stdVec 4 j.succ)
theorem embed47Bivec_def (y : Fin 3 → ℝ) :
    embed47Bivec y = ∑ j : Fin 3, y j • wedge2 (stdVec 4 0) (stdVec 4 j.succ) := by rfl

/-- `embed47Bivec y` equals the Clifford product `eVec 4 0 * ι (euclideanForm 4) (embed47L y)`. -/
theorem embed47Bivec_eq_eVec_mul (y : Fin 3 → ℝ) :
    embed47Bivec y = eVec 4 0 * ι (euclideanForm 4) (embed47L y) := by
  rw [embed47Bivec_def, embed47L_eq_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, mul_smul_comm, wedge2_of_isOrtho (isOrtho_stdVec (Fin.succ_ne_zero j).symm),
    eVec_def]

/-- `embed47Bivec y` equals the bivector `wedge2 (stdVec 4 0) (embed47L y)`. -/
theorem embed47Bivec_eq_wedge2 (y : Fin 3 → ℝ) :
    embed47Bivec y = wedge2 (stdVec 4 0) (embed47L y) := by
  have hortho : (euclideanForm 4).IsOrtho (stdVec 4 0) (embed47L y) := by
    rw [euclideanForm_isOrtho_iff, stdVec_zero_dotProduct_embed47L]
  rw [embed47Bivec_eq_eVec_mul, wedge2_of_isOrtho hortho, eVec_def]

@[simp] theorem embed47Bivec_zero : embed47Bivec 0 = 0 := by simp [embed47Bivec_eq_eVec_mul]
@[simp] theorem embed47Bivec_add (u v : Fin 3 → ℝ) :
    embed47Bivec (u + v) = embed47Bivec u + embed47Bivec v := by
  simp [embed47Bivec_eq_eVec_mul, mul_add]
@[simp] theorem embed47Bivec_sub (u v : Fin 3 → ℝ) :
    embed47Bivec (u - v) = embed47Bivec u - embed47Bivec v := by
  simp [embed47Bivec_eq_eVec_mul, mul_sub]
@[simp] theorem embed47Bivec_smul (c : ℝ) (v : Fin 3 → ℝ) :
    embed47Bivec (c • v) = c • embed47Bivec v := by simp [embed47Bivec_eq_eVec_mul]

/-- Canonical embedding of $\mathbb{R} \times \mathbb{R}^3 \times \mathbb{R}^3$ into
$\bigwedge^1 \mathbb{R}^4 \oplus \bigwedge^2 \mathbb{R}^4 \subset \mathbb{G}_4$. -/
noncomputable def embed47 (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : GeometricAlgebra 4 :=
  ι (euclideanForm 4) (Fin.cons q.1 q.2.1) + embed47Bivec q.2.2
theorem embed47_def (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    embed47 q = ι (euclideanForm 4) (Fin.cons q.1 q.2.1) + embed47Bivec q.2.2 := by rfl

@[simp] theorem embed47_zero : embed47 0 = 0 := by
  have h0 : (Fin.cons (0 : ℝ) (0 : Fin 3 → ℝ) : Fin 4 → ℝ) = 0 := by
    ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  simp [embed47_def, h0]

/-- `embed47` preserves subtraction. -/
theorem embed47_sub (q₁ q₂ : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    embed47 (q₁ - q₂) = embed47 q₁ - embed47 q₂ := by
  have hcons : (Fin.cons (q₁.1 - q₂.1) (q₁.2.1 - q₂.2.1) : Fin 4 → ℝ) =
      (Fin.cons q₁.1 q₁.2.1 : Fin 4 → ℝ) - (Fin.cons q₂.1 q₂.2.1 : Fin 4 → ℝ) := by
    ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  simp only [embed47_def, Prod.fst_sub, Prod.snd_sub, hcons, map_sub, embed47Bivec_sub]; abel

/-- `embed47 : ℝ × ℝ³ × ℝ³ → 𝔾₄` is injective. -/
theorem embed47_injective : Function.Injective embed47 := by
  intro q₁ q₂ h
  have h0 : embed47 (q₁ - q₂) = 0 := by rw [embed47_sub, h, sub_self]
  set q := q₁ - q₂
  have hsum : ι (euclideanForm 4) (Fin.cons q.1 q.2.1 : Fin 4 → ℝ) + embed47Bivec q.2.2 = 0 := h0
  have hinv := congrArg (CliffordAlgebra.involute (Q := euclideanForm 4)) hsum
  rw [map_add, map_zero, involute_ι, embed47Bivec_eq_eVec_mul, map_mul, eVec_def, involute_ι,
    involute_ι, neg_mul_neg, ← eVec_def, ← embed47Bivec_eq_eVec_mul] at hinv
  have hbivec : embed47Bivec q.2.2 = 0 := by
    have h2 : (2 : ℝ) • embed47Bivec q.2.2 = 0 := by
      rw [two_smul]
      calc embed47Bivec q.2.2 + embed47Bivec q.2.2
          = (ι (euclideanForm 4) (Fin.cons q.1 q.2.1 : Fin 4 → ℝ) + embed47Bivec q.2.2) +
            (-ι (euclideanForm 4) (Fin.cons q.1 q.2.1 : Fin 4 → ℝ) + embed47Bivec q.2.2) := by
              abel
        _ = 0 := by rw [hsum, hinv, add_zero]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hvec : ι (euclideanForm 4) (Fin.cons q.1 q.2.1 : Fin 4 → ℝ) = 0 := by
    rwa [hbivec, add_zero] at hsum
  have hcons0 : (Fin.cons q.1 q.2.1 : Fin 4 → ℝ) = 0 :=
    ι_injective (euclideanForm 4) (by rw [hvec, map_zero])
  have hy0 : q.2.2 = 0 := by
    rw [embed47Bivec_eq_eVec_mul] at hbivec
    have hmul := congrArg (eVec 4 0 * ·) hbivec
    rw [← mul_assoc, eVec_mul_self, one_mul, mul_zero] at hmul
    exact embed47L_injective (ι_injective (euclideanForm 4) (by
      rw [hmul, embed47L_zero_vec, map_zero]))
  exact sub_eq_zero.mp (Prod.ext (congrFun hcons0 0)
    (Prod.ext (funext fun j ↦ congrFun hcons0 j.succ) hy0))

private theorem wedge2_smul_left {m : ℕ} (c : ℝ) (u v : Fin m → ℝ) :
    wedge2 (c • u) v = c • wedge2 u v := by
  simp only [wedge2_def, CliffordAlgebra.bivector_def, map_smul, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, smul_comm c]

/-- Geometric-algebra horizontal bivector ODE: the velocity $\frac{1}{2}(x\bar h - h_0 \ell)$
in $\mathbb{R}^3$ embeds into $\mathbb{G}_4$ as
$\frac{1}{2}(x \wedge \bar h + \ell \wedge h_0)$. -/
theorem embed47_horizontal_ode (x h0 : ℝ) (l hbar : Fin 3 → ℝ) :
    embed47Bivec ((1 / 2 : ℝ) • (x • hbar - h0 • l)) =
      (1 / 2 : ℝ) • (wedge2 (embed47X x) (embed47L hbar) +
        wedge2 (embed47L l) (embed47X h0)) := by
  have hw1 : wedge2 (embed47X x) (embed47L hbar) = x • embed47Bivec hbar := by
    rw [embed47X_def, wedge2_smul_left, embed47Bivec_eq_wedge2]
  have hw2 : wedge2 (embed47L l) (embed47X h0) = -(h0 • embed47Bivec l) := by
    rw [wedge2_swap, embed47X_def, wedge2_smul_left, embed47Bivec_eq_wedge2]
  rw [hw1, hw2, embed47Bivec_smul, embed47Bivec_sub, embed47Bivec_smul, embed47Bivec_smul,
    sub_eq_add_neg]

private def blockDiag1 (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ 0) j)
    (fun i' ↦ Fin.cases (0 : ℝ) (fun j' ↦ A i' j') j) i

private theorem blockDiag1_mulVec_cons (A : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ) (v : Fin 3 → ℝ) :
    blockDiag1 A *ᵥ Fin.cons x v = Fin.cons x (A *ᵥ v) := by
  ext i; refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
    simp [blockDiag1, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem blockDiag1_transpose (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (blockDiag1 A)ᵀ = blockDiag1 Aᵀ := by
  ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiag1]

private theorem blockDiag1_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    blockDiag1 A * blockDiag1 B = blockDiag1 (A * B) := by
  ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiag1, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem blockDiag1_one : blockDiag1 (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [blockDiag1, Matrix.one_apply, (Fin.succ_ne_zero _).symm]

private theorem det_blockDiag1 (A : Matrix (Fin 3) (Fin 3) ℝ) : (blockDiag1 A).det = A.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hsub : (blockDiag1 A).submatrix Fin.succ (Fin.succAbove 0) = A := by
    ext i j; simp [blockDiag1]
  have hrest : ∑ j : Fin 3, (-1 : ℝ) ^ (j.succ : ℕ) * blockDiag1 A 0 j.succ *
      ((blockDiag1 A).submatrix Fin.succ j.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [blockDiag1]
  rw [hrest, add_zero, hsub]; simp [blockDiag1]

/-- Block-diagonal group embedding `R ↦ diag(1, R)` of `SO(3)` into `SO(4)`. -/
def so3ToSO4 :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ →* Matrix.specialOrthogonalGroup (Fin 4) ℝ where
  toFun R := ⟨blockDiag1 R.1, by
    have h1 : R.1ᵀ * R.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using R.2.1.1
    have h2 : R.1 * R.1ᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using R.2.1.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change star (blockDiag1 R.1) * blockDiag1 R.1 = 1
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        blockDiag1_transpose, blockDiag1_mul, h1, blockDiag1_one]
    · change blockDiag1 R.1 * star (blockDiag1 R.1) = 1
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        blockDiag1_transpose, blockDiag1_mul, h2, blockDiag1_one]
    · change (blockDiag1 R.1).det = 1; rw [det_blockDiag1]; exact R.2.2⟩
  map_one' := Subtype.ext blockDiag1_one
  map_mul' R S := Subtype.ext (blockDiag1_mul R.1 S.1).symm

theorem so3ToSO4_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : Fin 4) :
    (so3ToSO4 R : Matrix (Fin 4) (Fin 4) ℝ) i j =
      Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases (0 : ℝ) (fun j' ↦ R.1 i' j') j) i := by rfl

@[simp] theorem so3ToSO4_mulVec_cons (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : ℝ) (v : Fin 3 → ℝ) :
    (so3ToSO4 R : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ Fin.cons x v = Fin.cons x (R.1 *ᵥ v) :=
  blockDiag1_mulVec_cons R.1 x v

@[simp] theorem so3ToSO4_mulVec_stdVec_zero (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (so3ToSO4 R : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ stdVec 4 0 = stdVec 4 0 := by
  have h0 : stdVec 4 0 = (Fin.cons (1 : ℝ) (0 : Fin 3 → ℝ) : Fin 4 → ℝ) := by
    ext i; exact Fin.cases (by simp [stdVec_apply]) (fun j ↦ by simp [stdVec_apply]) i
  rw [h0, so3ToSO4_mulVec_cons, mulVec_zero]

@[simp] theorem so3ToSO4_mulVec_embed47L (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (v : Fin 3 → ℝ) :
    (so3ToSO4 R : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ embed47L v = embed47L (R.1 *ᵥ v) :=
  so3ToSO4_mulVec_cons R 0 v

/-- Rotor equivariance in $\mathbb{G}_4$: whenever `s ∈ Spin(4)` lifts `so3ToSO4 R`, spin
conjugation on `embed47 q` agrees with `so3Action47 R q`. -/
theorem spinConj_embed47_of_spinToMatrixSO (s : spinGroup (euclideanForm 4))
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hs : spinToMatrixSO 4 s = so3ToSO4 R)
    (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    spinConj s (embed47 q) = embed47 (so3Action47 R q) := by
  have hact (v : Fin 4 → ℝ) : spinVectorAction (euclideanForm 4) s v =
      (so3ToSO4 R : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ v := by
    rw [← spinToMatrixSO_mulVec 4 s v, hs]
  rw [embed47_def, embed47_def, embed47Bivec_eq_eVec_mul, embed47Bivec_eq_eVec_mul, eVec_def,
    spinConj_add, spinConj_ι, spinConj_mul_alg, spinConj_ι, spinConj_ι, hact, hact, hact,
    so3ToSO4_mulVec_cons, so3ToSO4_mulVec_stdVec_zero, so3ToSO4_mulVec_embed47L,
    so3Action47_fst, so3Action47_snd_fst, so3Action47_snd_snd]

/-- Any `s ∈ Spin(4)` fixing `e₁ = stdVec 4 0` descends to an element of `SO(3)` embedded via
`so3ToSO4`. -/
theorem exists_so3_of_spinVectorAction_stdVec_zero {s : spinGroup (euclideanForm 4)}
    (hs : spinVectorAction (euclideanForm 4) s (stdVec 4 0) = stdVec 4 0) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, spinToMatrixSO 4 s = so3ToSO4 R := by
  set M : Matrix (Fin 4) (Fin 4) ℝ := (spinToMatrixSO 4 s : Matrix (Fin 4) (Fin 4) ℝ)
  have hMcol0 : M *ᵥ stdVec 4 0 = stdVec 4 0 := by rw [spinToMatrixSO_mulVec, hs]
  have hM00 : M 0 0 = 1 := by
    simpa [Matrix.mulVec, dotProduct, stdVec_apply] using congrFun hMcol0 0
  have hMi0 (i : Fin 3) : M i.succ 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, stdVec_apply] using congrFun hMcol0 i.succ
  have hM0j (j : Fin 3) : M 0 j.succ = 0 := by
    have horth := spinVectorAction_dotProduct s (stdVec 4 0) (stdVec 4 j.succ)
    rw [hs, ← spinToMatrixSO_mulVec 4 s (stdVec 4 j.succ), dotProduct_stdVec_left,
      dotProduct_stdVec_left] at horth
    simpa [M, Matrix.mulVec, dotProduct, stdVec_apply, (Fin.succ_ne_zero j).symm] using horth
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ M i.succ j.succ
  have hM_eq : M = blockDiag1 A := by
    ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [blockDiag1, A, hM00, hM0j, hMi0]
  have hMM1 : Mᵀ * M = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (spinToMatrixSO 4 s).2.1.1
  have hMM2 : M * Mᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (spinToMatrixSO 4 s).2.1.2
  have hA1 : Aᵀ * A = 1 := by
    rw [hM_eq, blockDiag1_transpose, blockDiag1_mul, ← blockDiag1_one] at hMM1
    ext i j; simpa [blockDiag1] using congrFun (congrFun hMM1 i.succ) j.succ
  have hA2 : A * Aᵀ = 1 := by
    rw [hM_eq, blockDiag1_transpose, blockDiag1_mul, ← blockDiag1_one] at hMM2
    ext i j; simpa [blockDiag1] using congrFun (congrFun hMM2 i.succ) j.succ
  have hA_det : A.det = 1 := by
    rw [← det_blockDiag1 A, ← hM_eq]; exact (spinToMatrixSO 4 s).2.2
  refine ⟨⟨A, ⟨by simpa [Matrix.star_eq_conjTranspose] using hA1,
    by simpa [Matrix.star_eq_conjTranspose] using hA2⟩, hA_det⟩, Subtype.ext hM_eq⟩

/-! ### 2. Canonical $(4,7)$ Geodesics and Classification up to $SO(3)$ -/

/-- Canonical $(4,7)$ geodesic curve in coordinates `(x, ℓ, y)` starting at the origin. -/
noncomputable def canonicalGeodesic47 (K C₁ C₂ C t : ℝ) : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (C₁ * Real.cos (K * t) + C₂ * Real.sin (K * t) - C₁,
    ![C₁ * Real.sin (K * t) - C₂ * Real.cos (K * t) + C₂, C * t, 0],
    ![(1 / 2 : ℝ) * (C₁ ^ 2 + C₂ ^ 2) * (t * K - Real.sin (K * t)),
      (C / (2 * K)) * ((2 * C₁ - C₂ * K * t) * Real.sin (K * t) -
        (C₁ * K * t + 2 * C₂) * Real.cos (K * t) + 2 * C₂ - t * C₁ * K), 0])
theorem canonicalGeodesic47_def (K C₁ C₂ C t : ℝ) :
    canonicalGeodesic47 K C₁ C₂ C t =
      (C₁ * Real.cos (K * t) + C₂ * Real.sin (K * t) - C₁,
        ![C₁ * Real.sin (K * t) - C₂ * Real.cos (K * t) + C₂, C * t, 0],
        ![(1 / 2 : ℝ) * (C₁ ^ 2 + C₂ ^ 2) * (t * K - Real.sin (K * t)),
          (C / (2 * K)) * ((2 * C₁ - C₂ * K * t) * Real.sin (K * t) -
            (C₁ * K * t + 2 * C₂) * Real.cos (K * t) + 2 * C₂ - t * C₁ * K), 0]) := by rfl

@[simp] theorem canonicalGeodesic47_zero (K C₁ C₂ C : ℝ) :
    canonicalGeodesic47 K C₁ C₂ C 0 = 0 := by
  refine Prod.ext (by simp [canonicalGeodesic47_def]) (Prod.ext ?_ ?_) <;>
    (ext j; fin_cases j <;> simp [canonicalGeodesic47_def])

/-- Five-term $\mathbb{G}_4$ formula for the canonical $(4,7)$ geodesic. -/
noncomputable def canonicalGeodesic47GA (K C₁ C₂ C t : ℝ) : GeometricAlgebra 4 :=
  (C₁ * Real.cos (K * t) + C₂ * Real.sin (K * t) - C₁) • eVec 4 0 +
  (C₁ * Real.sin (K * t) - C₂ * Real.cos (K * t) + C₂) • eVec 4 1 +
  (C * t) • eVec 4 2 +
  ((1 / 2 : ℝ) * (C₁ ^ 2 + C₂ ^ 2) * (t * K - Real.sin (K * t))) •
    wedge2 (stdVec 4 0) (stdVec 4 1) +
  ((C / (2 * K)) * ((2 * C₁ - C₂ * K * t) * Real.sin (K * t) -
    (C₁ * K * t + 2 * C₂) * Real.cos (K * t) + 2 * C₂ - t * C₁ * K)) •
    wedge2 (stdVec 4 0) (stdVec 4 2)
theorem canonicalGeodesic47GA_def (K C₁ C₂ C t : ℝ) :
    canonicalGeodesic47GA K C₁ C₂ C t =
      (C₁ * Real.cos (K * t) + C₂ * Real.sin (K * t) - C₁) • eVec 4 0 +
      (C₁ * Real.sin (K * t) - C₂ * Real.cos (K * t) + C₂) • eVec 4 1 +
      (C * t) • eVec 4 2 +
      ((1 / 2 : ℝ) * (C₁ ^ 2 + C₂ ^ 2) * (t * K - Real.sin (K * t))) •
        wedge2 (stdVec 4 0) (stdVec 4 1) +
      ((C / (2 * K)) * ((2 * C₁ - C₂ * K * t) * Real.sin (K * t) -
        (C₁ * K * t + 2 * C₂) * Real.cos (K * t) + 2 * C₂ - t * C₁ * K)) •
        wedge2 (stdVec 4 0) (stdVec 4 2) := by rfl

/-- Basis expansion of `embed47 (x, l, y)` into vectors and bivectors of $\mathbb{G}_4$. -/
theorem embed47_expand (x : ℝ) (l y : Fin 3 → ℝ) :
    embed47 (x, l, y) =
      x • eVec 4 0 + l 0 • eVec 4 1 + l 1 • eVec 4 2 + l 2 • eVec 4 3 +
      y 0 • wedge2 (stdVec 4 0) (stdVec 4 1) +
      y 1 • wedge2 (stdVec 4 0) (stdVec 4 2) +
      y 2 • wedge2 (stdVec 4 0) (stdVec 4 3) := by
  have hv : (Fin.cons x l : Fin 4 → ℝ) = x • stdVec 4 0 + l 0 • stdVec 4 1 + l 1 • stdVec 4 2 +
      l 2 • stdVec 4 3 := by
    rw [cons_eq_embed47X_add_embed47L, embed47X_def, embed47L_eq_sum, Fin.sum_univ_three]; abel
  rw [embed47_def, hv, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    embed47Bivec_def, Fin.sum_univ_three]
  simp only [eVec_def]; abel

/-- `embed47` maps `canonicalGeodesic47` to `canonicalGeodesic47GA`. -/
theorem embed47_canonicalGeodesic47 (K C₁ C₂ C t : ℝ) :
    embed47 (canonicalGeodesic47 K C₁ C₂ C t) = canonicalGeodesic47GA K C₁ C₂ C t := by
  rw [canonicalGeodesic47_def, embed47_expand, canonicalGeodesic47GA_def]; simp [add_assoc]

private theorem hasDerivAt_canonicalGeodesic47_fst (K C₁ C₂ C t : ℝ) :
    HasDerivAt (fun τ ↦ (canonicalGeodesic47 K C₁ C₂ C τ).1)
      (K * (C₂ * Real.cos (K * t) - C₁ * Real.sin (K * t))) t := by
  have hkt : HasDerivAt (fun τ ↦ K * τ) K t := by simpa using (hasDerivAt_id t).const_mul K
  exact (((hkt.cos.const_mul C₁).fun_add (hkt.sin.const_mul C₂)).fun_sub
    (hasDerivAt_const t C₁)).congr_deriv (by ring)

private theorem hasDerivAt_canonicalGeodesic47_snd_fst (K C₁ C₂ C t : ℝ) :
    HasDerivAt (fun τ ↦ (canonicalGeodesic47 K C₁ C₂ C τ).2.1)
      (![K * (C₂ * Real.sin (K * t) + C₁ * Real.cos (K * t)), C, 0]) t := by
  have hkt : HasDerivAt (fun τ ↦ K * τ) K t := by simpa using (hasDerivAt_id t).const_mul K
  rw [hasDerivAt_pi]; intro j; fin_cases j <;> dsimp [canonicalGeodesic47]
  · exact (((hkt.sin.const_mul C₁).fun_sub (hkt.cos.const_mul C₂)).fun_add
      (hasDerivAt_const t C₂)).congr_deriv (by ring)
  · simpa using (hasDerivAt_id t).const_mul C
  · exact hasDerivAt_const t (0 : ℝ)

private theorem hasDerivAt_canonicalGeodesic47_snd_snd {K : ℝ} (hK : K ≠ 0) (C₁ C₂ C t : ℝ) :
    HasDerivAt (fun τ ↦ (canonicalGeodesic47 K C₁ C₂ C τ).2.2)
      ((1 / 2 : ℝ) • ((canonicalGeodesic47 K C₁ C₂ C t).1 •
        ![K * (C₂ * Real.sin (K * t) + C₁ * Real.cos (K * t)), C, 0] -
        (K * (C₂ * Real.cos (K * t) - C₁ * Real.sin (K * t))) •
          (canonicalGeodesic47 K C₁ C₂ C t).2.1)) t := by
  have hkt : HasDerivAt (fun τ ↦ K * τ) K t := by simpa using (hasDerivAt_id t).const_mul K
  have htk : HasDerivAt (fun τ ↦ τ * K) K t := by simpa using (hasDerivAt_id t).mul_const K
  rw [hasDerivAt_pi]; intro j; fin_cases j <;> dsimp [canonicalGeodesic47]
  · refine ((htk.fun_sub hkt.sin).const_mul ((1 / 2 : ℝ) * (C₁ ^ 2 + C₂ ^ 2))).congr_deriv ?_
    linear_combination -(1 / 2 : ℝ) * K * (C₁ ^ 2 + C₂ ^ 2) * Real.sin_sq_add_cos_sq (K * t)
  · have ha : HasDerivAt (fun τ ↦ 2 * C₁ - C₂ * K * τ) (-(C₂ * K)) t := by
      simpa using (hasDerivAt_const t (2 * C₁)).fun_sub ((hasDerivAt_id t).const_mul (C₂ * K))
    have hb : HasDerivAt (fun τ ↦ C₁ * K * τ + 2 * C₂) (C₁ * K) t := by
      simpa using ((hasDerivAt_id t).const_mul (C₁ * K)).fun_add (hasDerivAt_const t (2 * C₂))
    have hc : HasDerivAt (fun τ ↦ τ * C₁ * K) (C₁ * K) t := by
      simpa [mul_assoc] using ((hasDerivAt_id t).mul_const C₁).mul_const K
    have h1 := ((((ha.fun_mul hkt.sin).fun_sub (hb.fun_mul hkt.cos)).fun_add
      (hasDerivAt_const t (2 * C₂))).fun_sub hc).const_mul (C / (2 * K))
    refine h1.congr_deriv ?_; field_simp [hK]; ring
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)

private noncomputable def coordX47 : (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ))
private noncomputable def coordL47 (j : Fin 3) : (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ))))
private noncomputable def coordY47 (j : Fin 3) : (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ))))

private noncomputable def liftCovector47 (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (h : Fin 4 → ℝ) (w : Fin 3 → ℝ) : (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (h 0 + (1 / 2 : ℝ) * (w ⬝ᵥ q.2.1)) • coordX47 +
  ∑ j : Fin 3, (h j.succ - q.1 / 2 * w j) • coordL47 j + ∑ j : Fin 3, w j • coordY47 j

private theorem liftCovector47_frame47 (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (h : Fin 4 → ℝ) (w : Fin 3 → ℝ) (a : Fin 4) :
    liftCovector47 q h w (frame47 a q) = h a := by
  refine Fin.cases ?_ (fun k ↦ ?_) a
  · simp [liftCovector47, coordX47, coordL47, coordY47, frame47_zero, dotProduct,
      Fin.sum_univ_three]; ring
  · rw [frame47_succ]; fin_cases k <;>
      (simp [liftCovector47, coordX47, coordL47, coordY47, Fin.sum_univ_three]; ring)

private theorem liftCovector47_verticalFrame47 (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (h : Fin 4 → ℝ) (w : Fin 3 → ℝ) (k : Fin 3) :
    liftCovector47 q h w (verticalFrame47 k q) = w k := by
  simp [liftCovector47, coordX47, coordL47, coordY47, verticalFrame47_apply, Pi.single_apply]

/-- For `0 < K` and `K^2 (C₁^2 + C₂^2) + C^2 = 1`, `canonicalGeodesic47 K C₁ C₂ C` lifts to a
unit-speed normal sub-Riemannian extremal of `frame47` on `Set.univ` with horizontal momentum
`fiberSol47 K C₁ C₂ C ![1, 0, 0] ![0, 1, 0]` and constant vertical momentum `![K, 0, 0]`. -/
theorem canonicalGeodesic47_isNormalExtremal {K C₁ C₂ C : ℝ} (hK : 0 < K)
    (hlevel : K ^ 2 * (C₁ ^ 2 + C₂ ^ 2) + C ^ 2 = 1) :
    ∃ p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ,
      TauCeti.IsNormalSubRiemannianExtremalOn frame47 (canonicalGeodesic47 K C₁ C₂ C) p Set.univ ∧
      (∀ t, horCoord47 (canonicalGeodesic47 K C₁ C₂ C) p t =
        fiberSol47 K C₁ C₂ C ![1, 0, 0] ![0, 1, 0] t) ∧
      (∀ t, vertCoord47 (canonicalGeodesic47 K C₁ C₂ C) p t = ![K, 0, 0]) ∧
      (∀ t, TauCeti.subRiemannianHamiltonian frame47 (canonicalGeodesic47 K C₁ C₂ C t) (p t) =
        1 / 2) := by
  let q := canonicalGeodesic47 K C₁ C₂ C
  let h := fiberSol47 K C₁ C₂ C ![1, 0, 0] ![0, 1, 0]
  let w : Fin 3 → ℝ := ![K, 0, 0]
  let p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ := fun t ↦ liftCovector47 (q t) (h t) w
  have hhor : ∀ t, horCoord47 q p t = h t := fun t ↦ funext fun a ↦ by
    rw [horCoord47_apply]; exact liftCovector47_frame47 (q t) (h t) w a
  have hvert : ∀ t, vertCoord47 q p t = w := fun t ↦ funext fun j ↦ by
    rw [vertCoord47_apply]; exact liftCovector47_verticalFrame47 (q t) (h t) w j
  have h0_eq (t : ℝ) : h t 0 = K * (C₂ * Real.cos (K * t) - C₁ * Real.sin (K * t)) := by
    simp [h, fiberSol47_def]
  have hbar_eq (t : ℝ) : (fun j : Fin 3 ↦ h t j.succ) =
      ![K * (C₂ * Real.sin (K * t) + C₁ * Real.cos (K * t)), C, 0] := by
    ext j; fin_cases j <;> simp [h, fiberSol47_def]
  have hd_h (t : ℝ) : HasDerivAt h (-(omega47 w *ᵥ h t)) t :=
    hasDerivAt_fiberSol47 K C₁ C₂ C t (by ext j; fin_cases j <;> simp [w])
      (by simp [dotProduct, Fin.sum_univ_three]) (by simp [dotProduct, Fin.sum_univ_three])
  refine ⟨p, (normalExtremal_frame47_iff q p Set.univ).mpr fun t _ ↦ ?_, hhor, hvert, fun t ↦ ?_⟩
  · have hq1 := hasDerivAt_canonicalGeodesic47_fst K C₁ C₂ C t
    have hq2 := hasDerivAt_canonicalGeodesic47_snd_fst K C₁ C₂ C t
    have hq3 := hasDerivAt_canonicalGeodesic47_snd_snd hK.ne' C₁ C₂ C t
    have hda_h : ∀ a, DifferentiableAt ℝ (fun τ ↦ h τ a) t :=
      fun a ↦ ((hasDerivAt_pi.mp (hd_h t)) a).differentiableAt
    have hda_dot : DifferentiableAt ℝ (fun τ ↦ w ⬝ᵥ (q τ).2.1) t := by
      simp only [dotProduct]
      exact DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_const (w j)).mul (((hasDerivAt_pi.mp hq2) j).differentiableAt)
    have hp : DifferentiableAt ℝ p t :=
      (((hda_h 0).add ((differentiableAt_const _).mul hda_dot)).smul_const coordX47).add
        (DifferentiableAt.fun_sum fun j _ ↦ ((hda_h j.succ).sub
          ((hq1.differentiableAt.div_const 2).mul (differentiableAt_const (w j)))).smul_const
            (coordL47 j)) |>.add
        (DifferentiableAt.fun_sum fun j _ ↦
          (differentiableAt_const (w j)).smul_const (coordY47 j))
    exact ⟨hq1.differentiableAt.prodMk (hq2.differentiableAt.prodMk hq3.differentiableAt), hp,
      by rw [hq1.deriv, hhor t, h0_eq t], by rw [hq2.deriv, hhor t, hbar_eq t],
      by rw [hq3.deriv, hhor t, h0_eq t, hbar_eq t],
      by rw [show horCoord47 q p = h from funext hhor, hvert t, (hd_h t).deriv],
      by rw [show vertCoord47 q p = fun _ ↦ w from funext hvert, deriv_const]⟩
  · simp only [TauCeti.subRiemannianHamiltonian_apply]
    have hsum : ∑ a : Fin 4, (p t (frame47 a (q t))) ^ 2 = h t ⬝ᵥ h t := by
      simp only [dotProduct, ← horCoord47_apply, hhor t, sq]
    rw [hsum, fiberSol47_dot_self (by simp [dotProduct, Fin.sum_univ_three])
      (by simp [dotProduct, Fin.sum_univ_three]) (by simp [dotProduct, Fin.sum_univ_three]),
      hlevel, mul_one]

private theorem eq_on_convex_of_deriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : Convex ℝ s) {f g : ℝ → E} {t₀ : ℝ} (ht₀ : t₀ ∈ s) (h0 : f t₀ = g t₀)
    (hd : ∀ t ∈ s, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧ deriv f t = deriv g t) :
    ∀ t ∈ s, f t = g t := by
  have hwithin : ∀ τ ∈ s, HasDerivWithinAt (fun x ↦ f x - g x) 0 s τ := fun τ hτ ↦ by
    obtain ⟨hf, hg, heq⟩ := hd τ hτ
    have hsub := hf.hasDerivAt.sub hg.hasDerivAt
    rw [heq, sub_self] at hsub; exact hsub.hasDerivWithinAt
  intro t ht
  have hdiff : f t - g t = f t₀ - g t₀ := sub_eq_zero.mp (by
    simpa using hs.norm_image_sub_le_of_norm_hasDerivWithin_le hwithin (C := 0)
      (fun _ _ ↦ by simp) ht₀ ht)
  rw [h0, sub_self] at hdiff; exact sub_eq_zero.mp hdiff

/-- Every unit-speed normal sub-Riemannian extremal of `frame47` on a convex domain `s`
(`0 ∈ s`) starting at `q 0 = 0` with nonzero vertical momentum `vertCoord47 q p 0 ≠ 0` equals
`so3Action47 R (canonicalGeodesic47 K C₁ C₂ C)` on `s` for `K = normK (vertCoord47 q p 0) > 0`,
some `R ∈ SO(3)`, and constants `C₁, C₂, C` satisfying `K^2 (C₁^2 + C₂^2) + C^2 = 1`. -/
theorem exists_so3_canonicalGeodesic47_of_normalExtremal
    {q : ℝ → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    {p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ} {s : Set ℝ}
    (hext : TauCeti.IsNormalSubRiemannianExtremalOn frame47 q p s)
    (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s) (hq0 : q 0 = 0)
    (hunit : TauCeti.subRiemannianHamiltonian frame47 (q 0) (p 0) = 1 / 2)
    (hK0 : vertCoord47 q p 0 ≠ 0) :
    let K := normK (vertCoord47 q p 0)
    0 < K ∧
    ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (C₁ C₂ C : ℝ),
      K ^ 2 * (C₁ ^ 2 + C₂ ^ 2) + C ^ 2 = 1 ∧
      ∀ t ∈ s, q t = so3Action47 R (canonicalGeodesic47 K C₁ C₂ C t) := by
  intro K
  have hKpos : 0 < K := normK_pos_iff.mpr hK0
  refine ⟨hKpos, ?_⟩
  obtain ⟨r₁, r₂, C₁, C₂, C, _, hr1_1, hr2_1, hr12, _, _, _, _, hexp⟩ :=
    exists_fiberSol47_eq_exp hK0 (horCoord47 q p 0)
  have hhor_eq : ∀ t ∈ s, horCoord47 q p t = fiberSol47 K C₁ C₂ C r₁ r₂ t := fun t ht ↦ by
    rw [horCoord47_eq_exp_neg_smul_mulVec hext hs h0 t ht, hexp t]
  have hlevel : K ^ 2 * (C₁ ^ 2 + C₂ ^ 2) + C ^ 2 = 1 := by
    have hsum : ∑ a : Fin 4, (horCoord47 q p 0 a) ^ 2 =
        fiberSol47 K C₁ C₂ C r₁ r₂ 0 ⬝ᵥ fiberSol47 K C₁ C₂ C r₁ r₂ 0 := by
      rw [← hhor_eq 0 h0, dotProduct]; exact Finset.sum_congr rfl fun a _ ↦ sq _
    simp only [TauCeti.subRiemannianHamiltonian_apply, ← horCoord47_apply] at hunit
    rw [hsum, fiberSol47_dot_self hr1_1 hr2_1 hr12] at hunit; linarith
  let R : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨ofFrame r₁ r₂, ofFrame_mem_iff.mpr ⟨hr1_1, hr2_1, hr12⟩⟩
  have hR_vec (a b : ℝ) : R.1 *ᵥ ![a, b, 0] = a • r₁ + b • r₂ := by
    ext i; simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ofFrame_apply]; ring
  refine ⟨R, C₁, C₂, C, hlevel, ?_⟩
  let qc := canonicalGeodesic47 K C₁ C₂ C
  let qr := fun t ↦ so3Action47 R (qc t)
  have hiff := (normalExtremal_frame47_iff q p s).mp hext
  have hf0 (u₁ u₂ : Fin 3 → ℝ) (t : ℝ) :
      fiberSol47 K C₁ C₂ C u₁ u₂ t 0 = K * (C₂ * Real.cos (K * t) - C₁ * Real.sin (K * t)) := by
    simp [fiberSol47_def]
  have hqr_sys : ∀ t : ℝ, DifferentiableAt ℝ qr t ∧
      deriv (fun τ ↦ (qr τ).1) t = fiberSol47 K C₁ C₂ C r₁ r₂ t 0 ∧
      deriv (fun τ ↦ (qr τ).2.1) t = (fun j ↦ fiberSol47 K C₁ C₂ C r₁ r₂ t j.succ) ∧
      deriv (fun τ ↦ (qr τ).2.2) t =
        (1 / 2 : ℝ) • ((qr t).1 • (fun j ↦ fiberSol47 K C₁ C₂ C r₁ r₂ t j.succ) -
          fiberSol47 K C₁ C₂ C r₁ r₂ t 0 • (qr t).2.1) := by
    have hbase := baseSystem47_so3Action47 R (s := Set.univ) (q := qc)
      (h := fiberSol47 K C₁ C₂ C ![1, 0, 0] ![0, 1, 0]) (fun t _ ↦ by
        have h1 := hasDerivAt_canonicalGeodesic47_fst K C₁ C₂ C t
        have h2 := hasDerivAt_canonicalGeodesic47_snd_fst K C₁ C₂ C t
        have h3 := hasDerivAt_canonicalGeodesic47_snd_snd hKpos.ne' C₁ C₂ C t
        have hbar : (fun j : Fin 3 ↦ fiberSol47 K C₁ C₂ C ![1, 0, 0] ![0, 1, 0] t j.succ) =
            ![K * (C₂ * Real.sin (K * t) + C₁ * Real.cos (K * t)), C, 0] := by
          ext j; fin_cases j <;> simp [fiberSol47_def]
        exact ⟨h1.differentiableAt.prodMk (h2.differentiableAt.prodMk h3.differentiableAt),
          by rw [h1.deriv, hf0], by rw [h2.deriv, hbar], by rw [h3.deriv, hbar, hf0]⟩)
    intro t; obtain ⟨hd, h1, h2, h3⟩ := hbase t trivial
    have hbarR : R.1 *ᵥ (fun j : Fin 3 ↦ fiberSol47 K C₁ C₂ C ![1, 0, 0] ![0, 1, 0] t j.succ) =
        (fun j ↦ fiberSol47 K C₁ C₂ C r₁ r₂ t j.succ) := by
      have hbar0 : (fun j : Fin 3 ↦ fiberSol47 K C₁ C₂ C ![1, 0, 0] ![0, 1, 0] t j.succ) =
          ![K * (C₂ * Real.sin (K * t) + C₁ * Real.cos (K * t)), C, 0] := by
        ext j; fin_cases j <;> simp [fiberSol47_def]
      rw [hbar0, hR_vec]; ext j; simp [fiberSol47_def]
    exact ⟨hd, by rw [h1, hf0, hf0], h2.trans hbarR, by rw [h3, hbarR, hf0, hf0]⟩
  have hfst : ∀ t ∈ s, (q t).1 = (qr t).1 :=
    eq_on_convex_of_deriv_eq hs h0 (by simp [hq0, qr, qc]) fun t ht ↦ by
      obtain ⟨hq, _, hq1, _, _, _, _⟩ := hiff t ht; obtain ⟨hqr, hqr1, _, _⟩ := hqr_sys t
      exact ⟨hq.fst, hqr.fst, by rw [hq1, hhor_eq t ht, hqr1]⟩
  have hsnd1 : ∀ t ∈ s, (q t).2.1 = (qr t).2.1 :=
    eq_on_convex_of_deriv_eq hs h0 (by simp [hq0, qr, qc]) fun t ht ↦ by
      obtain ⟨hq, _, _, hq2, _, _, _⟩ := hiff t ht; obtain ⟨hqr, _, hqr2, _⟩ := hqr_sys t
      exact ⟨hq.snd.fst, hqr.snd.fst, by rw [hq2, hhor_eq t ht, hqr2]⟩
  have hsnd2 : ∀ t ∈ s, (q t).2.2 = (qr t).2.2 :=
    eq_on_convex_of_deriv_eq hs h0 (by simp [hq0, qr, qc]) fun t ht ↦ by
      obtain ⟨hq, _, _, _, hq3, _, _⟩ := hiff t ht; obtain ⟨hqr, _, _, hqr3⟩ := hqr_sys t
      exact ⟨hq.snd.snd, hqr.snd.snd, by rw [hq3, hhor_eq t ht, hfst t ht, hsnd1 t ht, hqr3]⟩
  exact fun t ht ↦ Prod.ext (hfst t ht) (Prod.ext (hsnd1 t ht) (hsnd2 t ht))

/-! ### 3. $N/SO(3)$ Invariants, Orbit-Separating Completeness, and Geodesic Evaluation -/

/-- The four $SO(3)$-invariants $(x, \ell \cdot \ell, (\ell \cdot y) e_1, y \cdot y)$
coordinatizing the moduli space $N/SO(3)$. -/
def invariants47 (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ × ℝ × ℝ × ℝ :=
  (q.1, q.2.1 ⬝ᵥ q.2.1, -(q.2.1 ⬝ᵥ q.2.2), -(q.2.2 ⬝ᵥ q.2.2))
theorem invariants47_def (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    invariants47 q = (q.1, q.2.1 ⬝ᵥ q.2.1, -(q.2.1 ⬝ᵥ q.2.2), -(q.2.2 ⬝ᵥ q.2.2)) := by rfl

private theorem so3_mulVec_dotProduct (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : Fin 3 → ℝ) : (R.1 *ᵥ u) ⬝ᵥ (R.1 *ᵥ v) = u ⬝ᵥ v := by
  have h1 : R.1ᵀ * R.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using R.2.1.1
  rw [← vecMul_transpose R.1 u, ← dotProduct_mulVec, mulVec_mulVec, h1, one_mulVec]

/-- `invariants47` is invariant under the $SO(3)$ action `so3Action47`. -/
@[simp] theorem invariants47_so3Action47 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : invariants47 (so3Action47 R q) = invariants47 q := by
  rw [invariants47_def, invariants47_def, so3Action47_fst, so3Action47_snd_fst,
    so3Action47_snd_snd, so3_mulVec_dotProduct, so3_mulVec_dotProduct, so3_mulVec_dotProduct]

/-- $\mathbb{G}_4$ characterization of the vector norm-squared invariant $\ell \cdot \ell$. -/
theorem ι_embed47L_mul_self (l : Fin 3 → ℝ) :
    ι (euclideanForm 4) (embed47L l) * ι (euclideanForm 4) (embed47L l) =
      algebraMap ℝ (GeometricAlgebra 4) (l ⬝ᵥ l) := by
  rw [ι_sq_scalar, ← dotProduct_self_eq_euclideanForm, embed47L_dotProduct_embed47L]

/-- $\mathbb{G}_4$ characterization of the mixed invariant $(\ell \cdot y) e_1$. -/
theorem leftContract_embed47L_embed47Bivec_mul_eVec_zero (l y : Fin 3 → ℝ) :
    leftContract (embed47L l) (embed47Bivec y) * eVec 4 0 =
      algebraMap ℝ (GeometricAlgebra 4) (-(l ⬝ᵥ y)) := by
  rw [embed47Bivec_eq_wedge2, leftContract_wedge2, embed47L_dotProduct_stdVec_zero,
    embed47L_dotProduct_embed47L, zero_smul, zero_sub, ← eVec_def, neg_mul, smul_mul_assoc,
    eVec_mul_self, ← neg_smul, Algebra.algebraMap_eq_smul_one]

/-- $\mathbb{G}_4$ characterization of the bivector norm-squared invariant $y \cdot y$. -/
theorem embed47Bivec_mul_self (y : Fin 3 → ℝ) :
    embed47Bivec y * embed47Bivec y = algebraMap ℝ (GeometricAlgebra 4) (-(y ⬝ᵥ y)) := by
  have hortho : (euclideanForm 4).IsOrtho (stdVec 4 0) (embed47L y) := by
    rw [euclideanForm_isOrtho_iff, stdVec_zero_dotProduct_embed47L]
  have hcomm : ι (euclideanForm 4) (embed47L y) * eVec 4 0 =
      -(eVec 4 0 * ι (euclideanForm 4) (embed47L y)) := by
    rw [eVec_def]; exact ι_mul_ι_comm_of_isOrtho hortho.symm
  calc embed47Bivec y * embed47Bivec y
      = eVec 4 0 * (ι (euclideanForm 4) (embed47L y) * eVec 4 0) *
        ι (euclideanForm 4) (embed47L y) := by rw [embed47Bivec_eq_eVec_mul]; noncomm_ring
    _ = -((eVec 4 0 * eVec 4 0) *
        (ι (euclideanForm 4) (embed47L y) * ι (euclideanForm 4) (embed47L y))) := by
          rw [hcomm]; noncomm_ring
    _ = algebraMap ℝ (GeometricAlgebra 4) (-(y ⬝ᵥ y)) := by
          rw [eVec_mul_self, one_mul, ι_embed47L_mul_self, map_neg]

private theorem exists_unit_orth_vec3' (v : Fin 3 → ℝ) :
    ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ u = 0 := by
  by_cases h01 : v 0 ^ 2 + v 1 ^ 2 ≠ 0
  · let w : Fin 3 → ℝ := ![-v 1, v 0, 0]
    have hnw : normK w ≠ 0 := normK_ne_zero_iff.mpr fun h0 ↦ h01 (by
      have a := congrFun h0 0; have b := congrFun h0 1; simp [w] at a b; simp [a, b])
    refine ⟨(normK w)⁻¹ • w, ?_, ?_⟩
    · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← normK_sq]
      field_simp [hnw]
    · simp only [w, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; dsimp; ring
  · push Not at h01
    have h0 : v 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    have h1 : v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    exact ⟨![1, 0, 0], by simp, by simp [dotProduct, Fin.sum_univ_three, h0, h1]⟩

private theorem so3_pair_of_orthonormal {a₁ b₁ a₂ b₂ : Fin 3 → ℝ}
    (ha₁ : a₁ ⬝ᵥ a₁ = 1) (hb₁ : b₁ ⬝ᵥ b₁ = 1) (hab₁ : a₁ ⬝ᵥ b₁ = 0)
    (ha₂ : a₂ ⬝ᵥ a₂ = 1) (hb₂ : b₂ ⬝ᵥ b₂ = 1) (hab₂ : a₂ ⬝ᵥ b₂ = 0) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, R.1 *ᵥ a₁ = a₂ ∧ R.1 *ᵥ b₁ = b₂ := by
  let R₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨ofFrame a₁ b₁, ofFrame_mem_iff.mpr ⟨ha₁, hb₁, hab₁⟩⟩
  let R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨ofFrame a₂ b₂, ofFrame_mem_iff.mpr ⟨ha₂, hb₂, hab₂⟩⟩
  have hcol (e v₁ v₂ : Fin 3 → ℝ) (h1 : R₁.1 *ᵥ e = v₁) (h2 : R₂.1 *ᵥ e = v₂) :
      (R₂ * R₁⁻¹).1 *ᵥ v₁ = v₂ := by
    have hinv : (R₁⁻¹).1 *ᵥ v₁ = e := by
      rw [← h1, mulVec_mulVec]; change (R₁⁻¹ * R₁).1 *ᵥ e = e; simp
    change (R₂.1 * (R₁⁻¹).1) *ᵥ v₁ = v₂; rw [← mulVec_mulVec, hinv, h2]
  exact ⟨R₂ * R₁⁻¹,
    hcol ![1, 0, 0] a₁ a₂ (by ext i; simp [R₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ofFrame_apply]) (by ext i; simp [R₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ofFrame_apply]),
    hcol ![0, 1, 0] b₁ b₂ (by ext i; simp [R₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ofFrame_apply]) (by ext i; simp [R₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ofFrame_apply])⟩

private theorem vec3_eq_zero_of_dot_self {v : Fin 3 → ℝ} (h : v ⬝ᵥ v = 0) : v = 0 := by
  have hsq : normK v ^ 2 = 0 := by rw [normK_sq, h]
  exact Classical.not_not.mp (mt normK_ne_zero_iff.mpr (by simp [sq_eq_zero_iff.mp hsq]))

private theorem normK_eq_of_dot_eq {u v : Fin 3 → ℝ} (h : u ⬝ᵥ u = v ⬝ᵥ v) :
    normK u = normK v := by
  have h1 : normK u ^ 2 = normK v ^ 2 := by rw [normK_sq, normK_sq, h]
  have hu : 0 ≤ normK u := by rw [normK_def]; exact Real.sqrt_nonneg _
  have hv : 0 ≤ normK v := by rw [normK_def]; exact Real.sqrt_nonneg _
  nlinarith

private theorem unit_normK_dot {v : Fin 3 → ℝ} (hv : normK v ≠ 0) :
    ((normK v)⁻¹ • v) ⬝ᵥ ((normK v)⁻¹ • v) = 1 := by
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← normK_sq]; field_simp [hv]

private theorem normK_smul_inv_smul {v : Fin 3 → ℝ} (hv : normK v ≠ 0) :
    normK v • ((normK v)⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ hv, one_smul]

/-- Orbit-separating completeness on $N/SO(3)$: two points of $N$ lie in the same $SO(3)$-orbit
if and only if they have the same four invariants `invariants47`. -/
theorem exists_so3Action47_eq_iff (q₁ q₂ : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ, so3Action47 R q₁ = q₂) ↔
      invariants47 q₁ = invariants47 q₂ := by
  constructor
  · rintro ⟨R, rfl⟩; exact (invariants47_so3Action47 R q₁).symm
  · intro hinv
    rw [invariants47_def, invariants47_def, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hinv
    obtain ⟨hx, hl, hly', hy'⟩ := hinv
    have hly : q₁.2.1 ⬝ᵥ q₁.2.2 = q₂.2.1 ⬝ᵥ q₂.2.2 := neg_inj.mp hly'
    have hy : q₁.2.2 ⬝ᵥ q₁.2.2 = q₂.2.2 ⬝ᵥ q₂.2.2 := neg_inj.mp hy'
    suffices hpair : ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        R.1 *ᵥ q₁.2.1 = q₂.2.1 ∧ R.1 *ᵥ q₁.2.2 = q₂.2.2 by
      obtain ⟨R, hR1, hR2⟩ := hpair
      exact ⟨R, Prod.ext (by rw [so3Action47_fst, hx])
        (Prod.ext (by rw [so3Action47_snd_fst, hR1]) (by rw [so3Action47_snd_snd, hR2]))⟩
    set u₁ := q₁.2.1; set v₁ := q₁.2.2; set u₂ := q₂.2.1; set v₂ := q₂.2.2
    by_cases hu₁ : u₁ = 0
    · have hu₂ : u₂ = 0 := vec3_eq_zero_of_dot_self (by rw [← hl, hu₁]; simp)
      by_cases hv₁ : v₁ = 0
      · exact ⟨1, by simp [hu₁, hu₂],
          by simp [hv₁, vec3_eq_zero_of_dot_self (by rw [← hy, hv₁]; simp)]⟩
      · have hnv₁ : normK v₁ ≠ 0 := normK_ne_zero_iff.mpr hv₁
        have hnv_eq : normK v₁ = normK v₂ := normK_eq_of_dot_eq hy
        have hnv₂ : normK v₂ ≠ 0 := hnv_eq ▸ hnv₁
        obtain ⟨b₁, hb₁, hab₁⟩ := exists_unit_orth_vec3' ((normK v₁)⁻¹ • v₁)
        obtain ⟨b₂, hb₂, hab₂⟩ := exists_unit_orth_vec3' ((normK v₂)⁻¹ • v₂)
        obtain ⟨R, hRa, _⟩ := so3_pair_of_orthonormal (unit_normK_dot hnv₁) hb₁ hab₁
          (unit_normK_dot hnv₂) hb₂ hab₂
        exact ⟨R, by simp [hu₁, hu₂], by
          rw [← normK_smul_inv_smul hnv₁, mulVec_smul, hRa, hnv_eq, normK_smul_inv_smul hnv₂]⟩
    · have hnu₁ : normK u₁ ≠ 0 := normK_ne_zero_iff.mpr hu₁
      have hnu_eq : normK u₁ = normK u₂ := normK_eq_of_dot_eq hl
      have hnu₂ : normK u₂ ≠ 0 := hnu_eq ▸ hnu₁
      let a₁ := (normK u₁)⁻¹ • u₁; let a₂ := (normK u₂)⁻¹ • u₂
      have ha₁ : a₁ ⬝ᵥ a₁ = 1 := unit_normK_dot hnu₁
      have ha₂ : a₂ ⬝ᵥ a₂ = 1 := unit_normK_dot hnu₂
      let β := a₁ ⬝ᵥ v₁
      have hβ₂ : a₂ ⬝ᵥ v₂ = β := by simp [β, a₁, a₂, hnu_eq, smul_dotProduct, hly]
      let w₁ := v₁ - β • a₁; let w₂ := v₂ - β • a₂
      have haw₁ : a₁ ⬝ᵥ w₁ = 0 := by simp [w₁, β, dotProduct_sub, dotProduct_smul, ha₁]
      have haw₂ : a₂ ⬝ᵥ w₂ = 0 := by simp [w₂, hβ₂, dotProduct_sub, dotProduct_smul, ha₂]
      have hw_dot : w₁ ⬝ᵥ w₁ = w₂ ⬝ᵥ w₂ := by
        have expand (a v : Fin 3 → ℝ) (ha : a ⬝ᵥ a = 1) (hβ : a ⬝ᵥ v = β) :
            (v - β • a) ⬝ᵥ (v - β • a) = v ⬝ᵥ v - β ^ 2 := by
          simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, ha, hβ, dotProduct_comm v a]; ring
        rw [expand a₁ v₁ ha₁ rfl, expand a₂ v₂ ha₂ hβ₂, hy]
      have hRu (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hRa : R.1 *ᵥ a₁ = a₂) :
          R.1 *ᵥ u₁ = u₂ := by
        rw [← normK_smul_inv_smul hnu₁, mulVec_smul, show (normK u₁)⁻¹ • u₁ = a₁ from rfl, hRa,
          hnu_eq, normK_smul_inv_smul hnu₂]
      by_cases hw₁ : w₁ = 0
      · have hw₂ : w₂ = 0 := vec3_eq_zero_of_dot_self (by rw [← hw_dot, hw₁]; simp)
        obtain ⟨b₁, hb₁, hab₁⟩ := exists_unit_orth_vec3' a₁
        obtain ⟨b₂, hb₂, hab₂⟩ := exists_unit_orth_vec3' a₂
        obtain ⟨R, hRa, _⟩ := so3_pair_of_orthonormal ha₁ hb₁ hab₁ ha₂ hb₂ hab₂
        exact ⟨R, hRu R hRa, by rw [sub_eq_zero.mp hw₁, mulVec_smul, hRa, ← sub_eq_zero.mp hw₂]⟩
      · have hnw₁ : normK w₁ ≠ 0 := normK_ne_zero_iff.mpr hw₁
        have hnw_eq : normK w₁ = normK w₂ := normK_eq_of_dot_eq hw_dot
        have hnw₂ : normK w₂ ≠ 0 := hnw_eq ▸ hnw₁
        let b₁ := (normK w₁)⁻¹ • w₁; let b₂ := (normK w₂)⁻¹ • w₂
        obtain ⟨R, hRa, hRb⟩ := so3_pair_of_orthonormal ha₁ (unit_normK_dot hnw₁)
          (by simp [dotProduct_smul, haw₁]) ha₂ (unit_normK_dot hnw₂)
          (by simp [dotProduct_smul, haw₂])
        have hv₁_eq : v₁ = β • a₁ + normK w₁ • b₁ := by
          rw [normK_smul_inv_smul hnw₁]; simp [w₁]
        have hv₂_eq : v₂ = β • a₂ + normK w₂ • b₂ := by
          rw [normK_smul_inv_smul hnw₂]; simp [w₂]
        exact ⟨R, hRu R hRa, by
          rw [hv₁_eq, mulVec_add, mulVec_smul R.1 β a₁, mulVec_smul R.1 (normK w₁) b₁, hRa,
            show R.1 *ᵥ b₁ = b₂ from hRb, hnw_eq, hv₂_eq]⟩

/-- Explicit values of the four $N/SO(3)$ invariants along `canonicalGeodesic47 K C₁ C₂ C t`
for `K ≠ 0`. -/
theorem invariants47_canonicalGeodesic47 {K : ℝ} (hK : K ≠ 0) (C₁ C₂ C t : ℝ) :
    invariants47 (canonicalGeodesic47 K C₁ C₂ C t) =
      (C₁ * (Real.cos (K * t) - 1) + C₂ * Real.sin (K * t),
        (C₁ * Real.sin (K * t) + C₂ * (1 - Real.cos (K * t))) ^ 2 + (C * t) ^ 2,
        -(1 / 2 : ℝ) *
          ((C₁ ^ 2 + C₂ ^ 2) * (C₁ * Real.sin (K * t) + C₂ * (1 - Real.cos (K * t))) *
              (K * t - Real.sin (K * t)) +
            (C ^ 2 / K) * t *
              (C₁ * (2 * Real.sin (K * t) - K * t * Real.cos (K * t) - K * t) +
                C₂ * (2 - 2 * Real.cos (K * t) - K * t * Real.sin (K * t)))),
        -(1 / 4 : ℝ) *
          ((C₁ ^ 2 + C₂ ^ 2) ^ 2 * (K * t - Real.sin (K * t)) ^ 2 +
            (C ^ 2 / K ^ 2) *
              (C₁ * (2 * Real.sin (K * t) - K * t * Real.cos (K * t) - K * t) +
                C₂ * (2 - 2 * Real.cos (K * t) - K * t * Real.sin (K * t))) ^ 2)) := by
  simp only [invariants47_def, canonicalGeodesic47_def, dotProduct, Fin.sum_univ_three]; dsimp
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext ?_ ?_)) <;> (field_simp [hK]; ring)

/-! ### 4. Five-Step Geodesic Steering in $\mathbb{G}_4$ and Target Example -/

/-- Complete 4-frame `[embed47L ℓ, e₁, embed47L y, embed47L (ℓ × y)]` in $\mathbb{R}^4$
corresponding to the flag `NO(ℓ) ⊂ NO(ℓ ∧ e₁) ⊂ NO(ℓ ∧ y) ⊂ ℝ⁴`. -/
def flagBasis47 (l y : Fin 3 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![embed47L l, stdVec 4 0, embed47L y, embed47L (l ⨯₃ y)]
theorem flagBasis47_def (l y : Fin 3 → ℝ) :
    flagBasis47 l y = ![embed47L l, stdVec 4 0, embed47L y, embed47L (l ⨯₃ y)] := by rfl

/-- The third prefix blade of `flagBasis47 l y` is the exterior product `ℓ ∧ y` in
$\mathbb{G}_4$. -/
theorem flagBasis47_wedgePrefix_three (l y : Fin 3 → ℝ) :
    wedgePrefix (flagBasis47 l y) 3 (by decide) =
      extMul (ι (euclideanForm 4) (embed47L l)) (embed47Bivec y) := by
  rw [embed47Bivec_eq_wedge2, ← wedgeVecs_fin_one, ← wedgeVecs_fin_two, extMul_wedgeVecs,
    wedgePrefix_def]
  congr 1; ext i; fin_cases i <;> rfl

private theorem cross_dot_self_eq (l y : Fin 3 → ℝ) :
    (l ⨯₃ y) ⬝ᵥ (l ⨯₃ y) = (l ⬝ᵥ l) * (y ⬝ᵥ y) - (l ⬝ᵥ y) ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three, cross_apply]; dsimp; ring

private theorem det_flagBasis47 (l y : Fin 3 → ℝ) :
    (Matrix.of (flagBasis47 l y)).det = -((l ⨯₃ y) ⬝ᵥ (l ⨯₃ y)) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  have h0 : flagBasis47 l y 0 0 = 0 := rfl
  have h1 : flagBasis47 l y 1 0 = 1 := by simp [flagBasis47_def, stdVec_apply]
  have h2 : flagBasis47 l y 2 0 = 0 := rfl
  have h3 : flagBasis47 l y 3 0 = 0 := rfl
  simp only [Matrix.of_apply, h0, h1, h2, h3, zero_mul, mul_zero, zero_add, add_zero, mul_one,
    Fin.val_one, pow_one, neg_mul, one_mul]
  congr 1; rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, flagBasis47_def, dotProduct,
    Fin.sum_univ_three, cross_apply]
  dsimp [Fin.succAbove]
  have h1s (v : Fin 3 → ℝ) : embed47L v 1 = v 0 := rfl
  have h2s (v : Fin 3 → ℝ) : embed47L v 2 = v 1 := rfl
  have h3s (v : Fin 3 → ℝ) : embed47L v 3 = v 2 := rfl
  simp only [h1s, h2s, h3s]; dsimp; ring

/-- `flagBasis47 l y` is linearly independent whenever `l ⨯₃ y ≠ 0`. -/
theorem flagBasis47_linearIndependent {l y : Fin 3 → ℝ} (hly : l ⨯₃ y ≠ 0) :
    LinearIndependent ℝ (flagBasis47 l y) := by
  have hdet : (Matrix.of (flagBasis47 l y))ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, det_flagBasis47]
    intro h0; exact hly (vec3_eq_zero_of_dot_self (neg_eq_zero.mp h0))
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hmul : (Matrix.of (flagBasis47 l y))ᵀ *ᵥ g = 0 := by
    ext j; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hg j
  have hinv := congrArg ((Matrix.of (flagBasis47 l y))ᵀ⁻¹ *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact fun i ↦ congrFun hinv i

/-- Pairs with equal `l·l`, `l·y`, `y·y` induce identical Gram matrices on `flagBasis47`. -/
theorem flagBasis47_dotProduct_eq {l₁ y₁ l₂ y₂ : Fin 3 → ℝ}
    (hl : l₁ ⬝ᵥ l₁ = l₂ ⬝ᵥ l₂) (hly : l₁ ⬝ᵥ y₁ = l₂ ⬝ᵥ y₂) (hy : y₁ ⬝ᵥ y₁ = y₂ ⬝ᵥ y₂)
    (i j : Fin 4) :
    flagBasis47 l₁ y₁ i ⬝ᵥ flagBasis47 l₁ y₁ j = flagBasis47 l₂ y₂ i ⬝ᵥ flagBasis47 l₂ y₂ j := by
  have hcross_l (l y : Fin 3 → ℝ) : l ⬝ᵥ (l ⨯₃ y) = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply]; dsimp; ring
  have hcross_y (l y : Fin 3 → ℝ) : y ⬝ᵥ (l ⨯₃ y) = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply]; dsimp; ring
  have hcross_sq : (l₁ ⨯₃ y₁) ⬝ᵥ (l₁ ⨯₃ y₁) = (l₂ ⨯₃ y₂) ⬝ᵥ (l₂ ⨯₃ y₂) := by
    rw [cross_dot_self_eq, cross_dot_self_eq, hl, hy, hly]
  fin_cases i <;> fin_cases j <;> dsimp [flagBasis47] <;>
    simp only [embed47L_dotProduct_embed47L, stdVec_zero_dotProduct_embed47L,
      embed47L_dotProduct_stdVec_zero, hcross_l, hcross_y, hcross_sq, hl, hy, hly]
  · rw [dotProduct_comm y₁ l₁, dotProduct_comm y₂ l₂, hly]
  · rw [dotProduct_comm _ l₁, dotProduct_comm _ l₂, hcross_l, hcross_l]
  · rw [dotProduct_comm _ y₁, dotProduct_comm _ y₂, hcross_y, hcross_y]

/-- Top-grade wedge product equality for `flagBasis47` whenever the invariants match. -/
theorem flagBasis47_wedgeVecs_eq {l₁ y₁ l₂ y₂ : Fin 3 → ℝ}
    (hl : l₁ ⬝ᵥ l₁ = l₂ ⬝ᵥ l₂) (hly : l₁ ⬝ᵥ y₁ = l₂ ⬝ᵥ y₂) (hy : y₁ ⬝ᵥ y₁ = y₂ ⬝ᵥ y₂) :
    wedgeVecs (flagBasis47 l₁ y₁) = wedgeVecs (flagBasis47 l₂ y₂) := by
  apply (equivExterior (euclideanForm 4)).injective
  rw [equivExterior_wedgeVecs, equivExterior_wedgeVecs]
  let b := Pi.basisFun ℝ (Fin 4)
  have hmulti (v : Fin 4 → Fin 4 → ℝ) :
      ExteriorAlgebra.ιMulti ℝ 4 v = (Matrix.of v).det • (ExteriorAlgebra.ιMulti ℝ 4 b) := by
    have h := congrArg (fun x : ⋀[ℝ]^4 (Fin 4 → ℝ) ↦ (x : ExteriorAlgebra ℝ (Fin 4 → ℝ)))
      (b.exteriorPower_ιMulti_eq_det_smul v)
    simp only [Submodule.coe_smul, exteriorPower.ιMulti_apply_coe] at h
    rw [h]; congr 1; rw [Module.Basis.det_apply]
    have hmat : b.toMatrix v = (Matrix.of v)ᵀ := by ext i j; rfl
    rw [hmat, Matrix.det_transpose]
  rw [hmulti (flagBasis47 l₁ y₁), hmulti (flagBasis47 l₂ y₂), det_flagBasis47, det_flagBasis47,
    cross_dot_self_eq, cross_dot_self_eq, hl, hy, hly]

/-- Explicit $\mathbb{G}_4$ steering rotor constructed by `algorRotor` on the complete flags
`flagBasis47` of `q_o` and `q_t`. -/
noncomputable def steeringRotor47 (q_o q_t : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    spinGroup (euclideanForm 4) :=
  algorRotor (flagBasis47 q_o.2.1 q_o.2.2) (flagBasis47 q_t.2.1 q_t.2.2)
theorem steeringRotor47_def (q_o q_t : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    steeringRotor47 q_o q_t =
      algorRotor (flagBasis47 q_o.2.1 q_o.2.2) (flagBasis47 q_t.2.1 q_t.2.2) := by rfl

/-- When `invariants47 q_o = invariants47 q_t` and `q_t.2.1 ⨯₃ q_t.2.2 ≠ 0`, `steeringRotor47`
fixes `e₁ = stdVec 4 0` and maps `embed47 q_o` to `embed47 q_t` by spin conjugation. -/
theorem spinConj_steeringRotor47_embed47 {q_o q_t : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hinv : invariants47 q_o = invariants47 q_t) (hnc : q_t.2.1 ⨯₃ q_t.2.2 ≠ 0) :
    spinConj (steeringRotor47 q_o q_t) (embed47 q_o) = embed47 q_t ∧
      spinVectorAction (euclideanForm 4) (steeringRotor47 q_o q_t) (stdVec 4 0) = stdVec 4 0 := by
  rw [invariants47_def, invariants47_def, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hinv
  obtain ⟨hx, hl, hly', hy'⟩ := hinv
  have hly : q_o.2.1 ⬝ᵥ q_o.2.2 = q_t.2.1 ⬝ᵥ q_t.2.2 := neg_inj.mp hly'
  have hy : q_o.2.2 ⬝ᵥ q_o.2.2 = q_t.2.2 ⬝ᵥ q_t.2.2 := neg_inj.mp hy'
  have hnc_o : q_o.2.1 ⨯₃ q_o.2.2 ≠ 0 := fun h0 ↦ hnc (vec3_eq_zero_of_dot_self (by
    rw [cross_dot_self_eq, ← hl, ← hy, ← hly, ← cross_dot_self_eq, h0]; simp))
  have hact (i : Fin 4) : spinVectorAction (euclideanForm 4) (steeringRotor47 q_o q_t)
      (flagBasis47 q_o.2.1 q_o.2.2 i) = flagBasis47 q_t.2.1 q_t.2.2 i :=
    spinVectorAction_algorRotor_eq (flagBasis47_linearIndependent hnc_o)
      (flagBasis47_linearIndependent hnc) (flagBasis47_dotProduct_eq hl hly hy)
      (flagBasis47_wedgeVecs_eq hl hly hy) i
  have h0 : spinVectorAction (euclideanForm 4) (steeringRotor47 q_o q_t)
      (embed47L q_o.2.1) = embed47L q_t.2.1 := hact 0
  have h1 : spinVectorAction (euclideanForm 4) (steeringRotor47 q_o q_t)
      (stdVec 4 0) = stdVec 4 0 := hact 1
  have h2 : spinVectorAction (euclideanForm 4) (steeringRotor47 q_o q_t)
      (embed47L q_o.2.2) = embed47L q_t.2.2 := hact 2
  refine ⟨?_, h1⟩
  rw [embed47_def, embed47_def, cons_eq_embed47X_add_embed47L, cons_eq_embed47X_add_embed47L,
    embed47X_def, embed47X_def, embed47Bivec_eq_eVec_mul, embed47Bivec_eq_eVec_mul, eVec_def,
    spinConj_add, spinConj_ι, spinConj_mul_alg, spinConj_ι, spinConj_ι, map_add, map_smul,
    h0, h1, h2, hx]

/-- Five-step geodesic steering theorem for $(4,7)$ (general existence form): given unit-speed
parameters matching `invariants47 q_t` at time `T`, there exists `R ∈ SO(3)` whose rotated
canonical geodesic is a unit-speed normal extremal of `frame47` steering `0` to `q_t` at `T`. -/
theorem geodesic_steering47_exists {K C₁ C₂ C T : ℝ} {q_t : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hK : 0 < K) (hlevel : K ^ 2 * (C₁ ^ 2 + C₂ ^ 2) + C ^ 2 = 1)
    (hinv : invariants47 (canonicalGeodesic47 K C₁ C₂ C T) = invariants47 q_t) :
    ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ),
      let q := fun t ↦ so3Action47 R (canonicalGeodesic47 K C₁ C₂ C t)
      TauCeti.IsNormalSubRiemannianExtremalOn frame47 q p Set.univ ∧
      (∀ t, TauCeti.subRiemannianHamiltonian frame47 (q t) (p t) = 1 / 2) ∧
      q 0 = 0 ∧ q T = q_t := by
  obtain ⟨R, hRq⟩ := (exists_so3Action47_eq_iff _ _).mpr hinv
  obtain ⟨p₀, hext₀, _, _, hham₀⟩ := canonicalGeodesic47_isNormalExtremal hK hlevel
  obtain ⟨hext, hham, hzero⟩ := isNormalExtremal_so3Action47 R hext₀
  exact ⟨R, fun t ↦ (p₀ t).comp (so3CLM47 R⁻¹), hext, fun t ↦ by rw [hham t, hham₀ t],
    hzero (canonicalGeodesic47_zero K C₁ C₂ C), hRq⟩

/-- Five-step geodesic steering theorem for $(4,7)$ (constructive $\mathbb{G}_4$ `algorRotor`
form): when `q_t.2.1 ⨯₃ q_t.2.2 ≠ 0`, `s = steeringRotor47 (canonicalGeodesic47 K C₁ C₂ C T) q_t`
fixes `e₁`, descends to `R ∈ SO(3)` (`spinToMatrixSO 4 s = so3ToSO4 R`), conjugates the embedded
canonical geodesic to `embed47 (so3Action47 R (canonicalGeodesic47 K C₁ C₂ C t))`, and steers
`0` at `t = 0` to `q_t` at `t = T` along a unit-speed normal extremal of `frame47`. -/
theorem geodesic_steering47_algorRotor {K C₁ C₂ C T : ℝ} {q_t : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hK : 0 < K) (hlevel : K ^ 2 * (C₁ ^ 2 + C₂ ^ 2) + C ^ 2 = 1)
    (hinv : invariants47 (canonicalGeodesic47 K C₁ C₂ C T) = invariants47 q_t)
    (hnc : q_t.2.1 ⨯₃ q_t.2.2 ≠ 0) :
    let q_o := canonicalGeodesic47 K C₁ C₂ C T
    let s := steeringRotor47 q_o q_t
    ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
      (p : ℝ → (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ),
      let q := fun t ↦ so3Action47 R (canonicalGeodesic47 K C₁ C₂ C t)
      spinToMatrixSO 4 s = so3ToSO4 R ∧
      (∀ t, spinConj s (embed47 (canonicalGeodesic47 K C₁ C₂ C t)) = embed47 (q t)) ∧
      TauCeti.IsNormalSubRiemannianExtremalOn frame47 q p Set.univ ∧
      (∀ t, TauCeti.subRiemannianHamiltonian frame47 (q t) (p t) = 1 / 2) ∧
      q 0 = 0 ∧ q T = q_t := by
  intro q_o s
  obtain ⟨hconj, hfix⟩ := spinConj_steeringRotor47_embed47 hinv hnc
  obtain ⟨R, hR⟩ := exists_so3_of_spinVectorAction_stdVec_zero hfix
  have htraj (t : ℝ) :
      spinConj s (embed47 (canonicalGeodesic47 K C₁ C₂ C t)) =
        embed47 (so3Action47 R (canonicalGeodesic47 K C₁ C₂ C t)) :=
    spinConj_embed47_of_spinToMatrixSO s R hR (canonicalGeodesic47 K C₁ C₂ C t)
  have hqT : so3Action47 R (canonicalGeodesic47 K C₁ C₂ C T) = q_t :=
    embed47_injective ((htraj T).symm.trans hconj)
  obtain ⟨p₀, hext₀, _, _, hham₀⟩ := canonicalGeodesic47_isNormalExtremal hK hlevel
  obtain ⟨hext, hham, hzero⟩ := isNormalExtremal_so3Action47 R hext₀
  exact ⟨R, fun t ↦ (p₀ t).comp (so3CLM47 R⁻¹), hR, htraj, hext, fun t ↦ by rw [hham t, hham₀ t],
    hzero (canonicalGeodesic47_zero K C₁ C₂ C), hqT⟩

/-- Target point $q_t = e_1 + 2 e_2 + e_3 + 3 e_4 - e_1 \wedge e_2 + 2 e_1 \wedge e_3 +
2 e_1 \wedge e_4$ for the $(4,7)$ steering example. -/
def example52Target : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) := (1, ![2, 1, 3], ![-1, 2, 2])
theorem example52Target_def : example52Target = (1, ![2, 1, 3], ![-1, 2, 2]) := by rfl

/-- Exact $\mathbb{G}_4$ multivector expression of `example52Target`. -/
theorem embed47_example52Target :
    embed47 example52Target =
      eVec 4 0 + (2 : ℝ) • eVec 4 1 + eVec 4 2 + (3 : ℝ) • eVec 4 3 -
      wedge2 (stdVec 4 0) (stdVec 4 1) +
      (2 : ℝ) • wedge2 (stdVec 4 0) (stdVec 4 2) +
      (2 : ℝ) • wedge2 (stdVec 4 0) (stdVec 4 3) := by
  rw [example52Target_def, embed47_expand]; dsimp; simp only [one_smul, neg_smul, sub_eq_add_neg]

/-- Exact $N/SO(3)$ invariants $(1, 14, -6, -9)$ of `example52Target`. -/
theorem invariants47_example52Target : invariants47 example52Target = (1, 14, -6, -9) := by
  simp only [invariants47_def, example52Target_def, dotProduct, Fin.sum_univ_three]; dsimp
  norm_num

/-- Cross product $\ell_t \times y_t = (-4, -7, 5)$ for `example52Target`. -/
theorem example52Target_cross : example52Target.2.1 ⨯₃ example52Target.2.2 = ![-4, -7, 5] := by
  ext i; fin_cases i <;> (dsimp [example52Target]; simp [cross_apply]; norm_num)

/-- Non-collinearity $\ell_t \times y_t \ne 0$ for `example52Target`, certifying that the
explicit $\mathbb{G}_4$ flag and `algorRotor` steering theorem apply. -/
theorem example52Target_cross_ne_zero : example52Target.2.1 ⨯₃ example52Target.2.2 ≠ 0 := by
  intro h; have h0 := congrFun (example52Target_cross.symm.trans h) 0; norm_num at h0

/-- Joint non-vacuity witness for `geodesic_steering47_algorRotor`: for every `R ∈ SO(3)`,
the rotated endpoint `q_t = so3Action47 R (canonicalGeodesic47 1 (3 / 5) 0 (4 / 5) π)` satisfies
all hypotheses of `geodesic_steering47_algorRotor` with `q_t.2.1 ⨯₃ q_t.2.2 ≠ 0`. -/
theorem steering47_algorRotor_nonvacuous (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    let K : ℝ := 1; let C₁ : ℝ := 3 / 5; let C₂ : ℝ := 0; let C : ℝ := 4 / 5
    let T : ℝ := Real.pi; let q_t := so3Action47 R (canonicalGeodesic47 K C₁ C₂ C T)
    0 < K ∧ K ^ 2 * (C₁ ^ 2 + C₂ ^ 2) + C ^ 2 = 1 ∧
      invariants47 (canonicalGeodesic47 K C₁ C₂ C T) = invariants47 q_t ∧
      q_t.2.1 ⨯₃ q_t.2.2 ≠ 0 := by
  refine ⟨by norm_num, by norm_num, (invariants47_so3Action47 R _).symm, ?_⟩
  intro h; rw [so3Action47_snd_fst, so3Action47_snd_snd] at h
  have hcross : (canonicalGeodesic47 1 (3 / 5) 0 (4 / 5) Real.pi).2.1 ⨯₃
      (canonicalGeodesic47 1 (3 / 5) 0 (4 / 5) Real.pi).2.2 = 0 := by
    have hR : R.1 *ᵥ ((canonicalGeodesic47 1 (3 / 5) 0 (4 / 5) Real.pi).2.1 ⨯₃
        (canonicalGeodesic47 1 (3 / 5) 0 (4 / 5) Real.pi).2.2) = 0 := by
      rw [← mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2]; exact h
    have hinv := congrArg ((R⁻¹).1 *ᵥ ·) hR; rw [mulVec_mulVec] at hinv
    have h1 : (R⁻¹).1 * R.1 = 1 := congrArg Subtype.val (inv_mul_cancel R)
    simpa [h1] using hinv
  have h2 := congrFun hcross 2
  dsimp [canonicalGeodesic47] at h2
  simp only [cross_apply, one_mul, Real.sin_pi, Real.cos_pi] at h2; dsimp at h2
  nlinarith [Real.pi_pos]

end Papers.arxiv_2111_11088
