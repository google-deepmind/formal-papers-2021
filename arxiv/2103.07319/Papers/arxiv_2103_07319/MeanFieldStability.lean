module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond John Higham, Henry-Louis de
   Kergorlay, "Epidemics on Hypergraphs: Spectral Thresholds for Extinction", arXiv:2103.07319
   (v1), https://arxiv.org/abs/2103.07319, DOI: https://doi.org/10.1098/rspa.2021.0232. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07319.HypergraphModel
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.ODE.Gronwall
import PaperLib.Analysis.ODE.AutonomousFlow

/-!
# Stability Analysis of the Deterministic Mean Field Hypergraph SIS System

Formalization of the deterministic mean field ODE system and its local and global asymptotic
stability theorems from Higham and de Kergorlay (`arXiv:2103.07319v1`, Sections 4 and 6),
using only standard Lean axioms.

## Source correspondence

- Equations (6)–(7) (`main.tex`, lines 532–539): `meanFieldVectorField`, `IsMeanFieldSolution`.
- Theorem 6.1 (lines 831–862): `local_asymptotic_stability`.
- Equation (9) & Theorem 6.2 (lines 870–911): `partitionedMeanFieldVectorField`,
  `generalized_local_asymptotic_stability`.
- Definition 3 & Lemma 6.3 (lines 924–947): `symmetricPart`, `spectrum_inequality_symmetricPart`,
  `spectrum_inequality_isHermitian`.
- Theorem 6.4 (lines 949–995): `concave_le_deriv_zero_mul`, `concave_deriv_le_deriv_zero`,
  `concave_deriv_nonneg`, `meanFieldJacobian_symm_largestEigenvalue_lt_zero`,
  `meanField_hypercube_invariant`, `global_asymptotic_stability`.
- Theorem 6.5 (lines 1002–1014): `partitionedMeanField_hypercube_invariant`,
  `generalized_global_asymptotic_stability`.

## Formalization Notes

Lemma 6.3 (`main.tex`, line 935) asserts both `λ(A) ≤ λ(B)` and `λ(A^{(S)}) ≤ λ(B^{(S)})` for
`A = B - Λ` (`Λ ≥ 0` diagonal). While `λ(A^{(S)}) ≤ λ(B^{(S)})` (and `λ(A) ≤ λ(B)` for symmetric
`A, B`) holds unconditionally and suffices for Theorem 6.4, `λ(A) ≤ λ(B)` fails for non-symmetric
matrices (see `README.md` `## Formalization Notes` and `WitnessesAndNotes.lean`).
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2103_07319

/-- File-local `Fintype` instance for the finite hyperedge set of a hypergraph on a finite
vertex type. -/
noncomputable local instance instFintypeHypergraphEdgeSetMF {V : Type*} [Finite V]
    (H : Hypergraph V) : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet

section SymmetricPartAndSpectrum

/-- Symmetric part `A^{(S)} = (1 / 2) • (A + Aᵀ)` of a real square matrix `A`. -/
noncomputable def symmetricPart {V : Type*} (A : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

lemma symmetricPart_apply {V : Type*} (A : Matrix V V ℝ) (i j : V) :
    symmetricPart A i j = (A i j + A j i) / 2 := by simp [symmetricPart, div_eq_inv_mul]

lemma symmetricPart_transpose {V : Type*} (A : Matrix V V ℝ) :
    (symmetricPart A)ᵀ = symmetricPart A := by ext i j; simp [symmetricPart_apply, add_comm]

lemma symmetricPart_isHermitian {V : Type*} (A : Matrix V V ℝ) :
    (symmetricPart A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact symmetricPart_transpose A

lemma symmetricPart_of_isHermitian {V : Type*} {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    symmetricPart A = A := by
  have hAT : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  ext i j; rw [symmetricPart_apply, show A j i = A i j by simpa using congrFun (congrFun hAT i) j]
  ring

lemma dotProduct_symmetricPart_mulVec {V : Type*} [Fintype V] (A : Matrix V V ℝ) (x : V → ℝ) :
    x ⬝ᵥ (symmetricPart A *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  have hT : x ⬝ᵥ (Aᵀ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  simp only [symmetricPart, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, hT, smul_eq_mul]; ring

/-- Eigenvalue monotonicity for symmetric parts when `A = B - diag(Λ)` with `Λ_i ≥ 0`. -/
theorem spectrum_inequality_symmetricPart {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A B : Matrix V V ℝ} {Λ : V → ℝ} (hΛ : ∀ i, 0 ≤ Λ i) (hAB : A = B - Matrix.diagonal Λ) :
    largestEigenvalue (symmetricPart_isHermitian A) ≤
      largestEigenvalue (symmetricPart_isHermitian B) := by
  obtain ⟨x, hx1, heig⟩ := exists_unit_eigenvector_largestEigenvalue (symmetricPart_isHermitian A)
  have h1 : largestEigenvalue (symmetricPart_isHermitian A) = x ⬝ᵥ (symmetricPart A *ᵥ x) := by
    rw [heig, dotProduct_smul, hx1, smul_eq_mul, mul_one]
  have h2 : x ⬝ᵥ (symmetricPart A *ᵥ x) =
      x ⬝ᵥ (symmetricPart B *ᵥ x) - ∑ i : V, Λ i * x i ^ 2 := by
    rw [dotProduct_symmetricPart_mulVec, dotProduct_symmetricPart_mulVec, hAB,
      Matrix.sub_mulVec, dotProduct_sub]
    congr 1; simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  have h3 : 0 ≤ ∑ i : V, Λ i * x i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hΛ i) (sq_nonneg _)
  have h4 := dotProduct_mulVec_le_largestEigenvalue (symmetricPart_isHermitian B) x
  rw [hx1, mul_one] at h4; linarith

/-- Symmetric specialization: if `A, B` are symmetric and `A = B - diag(Λ)` (`Λ_i ≥ 0`), then
`λ(A) ≤ λ(B)`. -/
theorem spectrum_inequality_isHermitian {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A B : Matrix V V ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) {Λ : V → ℝ}
    (hΛ : ∀ i, 0 ≤ Λ i) (hAB : A = B - Matrix.diagonal Λ) :
    largestEigenvalue hA ≤ largestEigenvalue hB := by
  have h := spectrum_inequality_symmetricPart hΛ hAB
  rw [largestEigenvalue_congr (symmetricPart_of_isHermitian hA) (symmetricPart_isHermitian A) hA,
    largestEigenvalue_congr (symmetricPart_of_isHermitian hB) (symmetricPart_isHermitian B) hB] at h
  exact h

end SymmetricPartAndSpectrum

section MeanFieldDefinitions

private lemma categoryIncidenceMatrix_unit {V : Type*} (H : Hypergraph V) (i : V) (h : H.edgeSet) :
    categoryIncidenceMatrix H (fun _ : H.edgeSet ↦ ()) () i h = incidenceMatrix H i h := by
  classical simp [categoryIncidenceMatrix_apply, incidenceMatrix_apply]

variable {V : Type*} [Fintype V]

/-- Mean field ODE vector field `g(p)` for the hypergraph SIS model. -/
noncomputable def meanFieldVectorField (H : Hypergraph V) (β δ : ℝ) (f : ℝ → ℝ)
    (p : V → ℝ) (i : V) : ℝ :=
  β * (∑ h : H.edgeSet, incidenceMatrix H i h * f (∑ j : V, p j * incidenceMatrix H j h)) *
    (1 - p i) - δ * p i

lemma meanFieldVectorField_apply (H : Hypergraph V) (β δ : ℝ) (f : ℝ → ℝ)
    (p : V → ℝ) (i : V) :
    meanFieldVectorField H β δ f p i =
      β * (∑ h : H.edgeSet, incidenceMatrix H i h * f (∑ j : V, p j * incidenceMatrix H j h)) *
        (1 - p i) - δ * p i := by rfl

/-- Mean field ODE vector field `g^{part}(p)` for the partitioned hypergraph SIS model. -/
noncomputable def partitionedMeanFieldVectorField {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (β δ : ℝ) (f : κ → ℝ → ℝ)
    (p : V → ℝ) (i : V) : ℝ :=
  β * (∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
    f k (∑ j : V, p j * categoryIncidenceMatrix H cat k j h)) * (1 - p i) - δ * p i

lemma partitionedMeanFieldVectorField_apply {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (β δ : ℝ) (f : κ → ℝ → ℝ)
    (p : V → ℝ) (i : V) :
    partitionedMeanFieldVectorField H cat β δ f p i =
      β * (∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
        f k (∑ j : V, p j * categoryIncidenceMatrix H cat k j h)) * (1 - p i) - δ * p i := by rfl

/-- Predicate stating that `P : ℝ → (V → ℝ)` solves `dP/dt = g(P(t))` on `[0, ∞)`. -/
def IsMeanFieldSolution (g : (V → ℝ) → (V → ℝ)) (P : ℝ → (V → ℝ)) : Prop :=
  ∀ t ≥ 0, HasDerivAt P (g (P t)) t

omit [Fintype V] in
theorem IsMeanFieldSolution_def (g : (V → ℝ) → (V → ℝ)) (P : ℝ → (V → ℝ)) :
    IsMeanFieldSolution g P ↔ ∀ t ≥ 0, HasDerivAt P (g (P t)) t := by rfl

lemma meanFieldVectorField_zero (H : Hypergraph V) (β δ : ℝ) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    meanFieldVectorField H β δ f 0 = 0 := by ext i; simp [meanFieldVectorField, hf0]

lemma partitionedMeanFieldVectorField_zero {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (β δ : ℝ) {f : κ → ℝ → ℝ}
    (hf0 : ∀ k, f k 0 = 0) : partitionedMeanFieldVectorField H cat β δ f 0 = 0 := by
  ext i; simp [partitionedMeanFieldVectorField, hf0]

/-- Explicit Jacobian matrix `∇g(p)` of `meanFieldVectorField`. -/
noncomputable def meanFieldJacobian [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) (f : ℝ → ℝ)
    (p : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    β * (∑ h : H.edgeSet, incidenceMatrix H i h * incidenceMatrix H j h *
      deriv f (∑ l : V, p l * incidenceMatrix H l h)) * (1 - p i) -
    if i = j then
      β * (∑ h : H.edgeSet, incidenceMatrix H i h * f (∑ l : V, p l * incidenceMatrix H l h)) + δ
    else 0

lemma meanFieldJacobian_apply [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) (f : ℝ → ℝ)
    (p : V → ℝ) (i j : V) :
    meanFieldJacobian H β δ f p i j =
      β * (∑ h : H.edgeSet, incidenceMatrix H i h * incidenceMatrix H j h *
        deriv f (∑ l : V, p l * incidenceMatrix H l h)) * (1 - p i) -
      if i = j then
        β * (∑ h : H.edgeSet, incidenceMatrix H i h * f (∑ l : V, p l * incidenceMatrix H l h)) + δ
      else 0 := by rfl

/-- Explicit Jacobian matrix `∇g^{part}(p)` of `partitionedMeanFieldVectorField`. -/
noncomputable def partitionedMeanFieldJacobian [DecidableEq V] {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (β δ : ℝ) (f : κ → ℝ → ℝ)
    (p : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    β * (∑ k : κ, ∑ h : H.edgeSet,
      categoryIncidenceMatrix H cat k i h * categoryIncidenceMatrix H cat k j h *
        deriv (f k) (∑ l : V, p l * categoryIncidenceMatrix H cat k l h)) * (1 - p i) -
    if i = j then
      β * (∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
        f k (∑ l : V, p l * categoryIncidenceMatrix H cat k l h)) + δ
    else 0

lemma partitionedMeanFieldJacobian_apply [DecidableEq V] {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (β δ : ℝ) (f : κ → ℝ → ℝ)
    (p : V → ℝ) (i j : V) :
    partitionedMeanFieldJacobian H cat β δ f p i j =
      β * (∑ k : κ, ∑ h : H.edgeSet,
        categoryIncidenceMatrix H cat k i h * categoryIncidenceMatrix H cat k j h *
          deriv (f k) (∑ l : V, p l * categoryIncidenceMatrix H cat k l h)) * (1 - p i) -
      if i = j then
        β * (∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
          f k (∑ l : V, p l * categoryIncidenceMatrix H cat k l h)) + δ
      else 0 := by rfl

/-- Weighted co-occurrence matrix `∑_k f_k'(0) W^{(k)}` for a partitioned hypergraph. -/
noncomputable def weightedCategoryMatrix {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (f : κ → ℝ → ℝ) : Matrix V V ℝ :=
  ∑ k : κ, deriv (f k) 0 • categoryCooccurrenceMatrix H cat k

lemma weightedCategoryMatrix_def {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (f : κ → ℝ → ℝ) :
    weightedCategoryMatrix H cat f =
      ∑ k : κ, deriv (f k) 0 • categoryCooccurrenceMatrix H cat k := by rfl

lemma weightedCategoryMatrix_isHermitian {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (f : κ → ℝ → ℝ) :
    (weightedCategoryMatrix H cat f).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, weightedCategoryMatrix,
    Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Matrix.transpose_smul, categoryCooccurrenceMatrix_transpose]

private lemma meanFieldVectorField_eq_partitioned (H : Hypergraph V) (β δ : ℝ) (f : ℝ → ℝ) :
    meanFieldVectorField H β δ f =
      partitionedMeanFieldVectorField H (fun _ : H.edgeSet ↦ ()) β δ (fun _ : Unit ↦ f) := by
  ext p i
  simp [meanFieldVectorField, partitionedMeanFieldVectorField, categoryIncidenceMatrix_unit]

private lemma meanFieldJacobian_eq_partitioned [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    (f : ℝ → ℝ) (p : V → ℝ) :
    meanFieldJacobian H β δ f p =
      partitionedMeanFieldJacobian H (fun _ : H.edgeSet ↦ ()) β δ (fun _ : Unit ↦ f) p := by
  ext i j; simp [meanFieldJacobian, partitionedMeanFieldJacobian, categoryIncidenceMatrix_unit]

private lemma weightedCategoryMatrix_unit (H : Hypergraph V) (f : ℝ → ℝ) :
    weightedCategoryMatrix H (fun _ : H.edgeSet ↦ ()) (fun _ : Unit ↦ f) =
      deriv f 0 • cooccurrenceMatrix H := by
  ext i j
  simp [weightedCategoryMatrix, categoryCooccurrenceMatrix_apply, cooccurrenceMatrix_apply,
    categoryIncidenceMatrix_unit]

lemma partitionedMeanFieldJacobian_zero [DecidableEq V] {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (β δ : ℝ) {f : κ → ℝ → ℝ}
    (hf0 : ∀ k, f k 0 = 0) :
    partitionedMeanFieldJacobian H cat β δ f 0 =
      β • weightedCategoryMatrix H cat f - Matrix.diagonal (fun _ ↦ δ) := by
  ext i j
  simp only [partitionedMeanFieldJacobian, Matrix.of_apply, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, sub_zero, mul_one, hf0, mul_zero, zero_add, Matrix.sub_apply,
    Matrix.smul_apply, weightedCategoryMatrix, Matrix.sum_apply, categoryCooccurrenceMatrix_apply,
    smul_eq_mul, Matrix.diagonal_apply]
  congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by ring

lemma meanFieldJacobian_zero [DecidableEq V] (H : Hypergraph V) (β δ : ℝ) {f : ℝ → ℝ}
    (hf0 : f 0 = 0) :
    meanFieldJacobian H β δ f 0 =
      (β * deriv f 0) • cooccurrenceMatrix H - Matrix.diagonal (fun _ ↦ δ) := by
  rw [meanFieldJacobian_eq_partitioned, partitionedMeanFieldJacobian_zero H _ β δ (fun _ ↦ hf0),
    weightedCategoryMatrix_unit, smul_smul]

end MeanFieldDefinitions

section CalculusAndStability

variable {V : Type*} [Fintype V]

/-- Fréchet differentiability of `partitionedMeanFieldVectorField` at `p`. -/
theorem hasFDerivAt_partitionedMeanFieldVectorField [DecidableEq V] {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) (β δ : ℝ) {f : κ → ℝ → ℝ} {p : V → ℝ}
    (hf : ∀ k : κ, ∀ h : H.edgeSet,
      DifferentiableAt ℝ (f k) (∑ l : V, p l * categoryIncidenceMatrix H cat k l h)) :
    HasFDerivAt (partitionedMeanFieldVectorField H cat β δ f)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (partitionedMeanFieldJacobian H cat β δ f p))) p := by
  let pr (l : V) : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) l
  have hL : LinearMap.toContinuousLinearMap
      (Matrix.toLin' (partitionedMeanFieldJacobian H cat β δ f p)) =
      ContinuousLinearMap.pi fun i ↦ (pr i).comp (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (partitionedMeanFieldJacobian H cat β δ f p))) := by ext v i; rfl
  rw [hL, hasFDerivAt_pi]; intro i
  let load (k : κ) (h : H.edgeSet) (q : V → ℝ) : ℝ :=
    ∑ l : V, q l * categoryIncidenceMatrix H cat k l h
  have hload : ∀ k h, HasFDerivAt (load k h)
      (∑ l : V, categoryIncidenceMatrix H cat k l h • pr l) p := fun k h ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
      ((pr l).hasFDerivAt (x := p)).mul_const (categoryIncidenceMatrix H cat k l h)
  have hrate : HasFDerivAt
      (fun q : V → ℝ ↦ β * ∑ k : κ, ∑ h : H.edgeSet,
        categoryIncidenceMatrix H cat k i h * f k (load k h q))
      (β • ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h •
        (deriv (f k) (load k h p) • ∑ l : V, categoryIncidenceMatrix H cat k l h • pr l)) p :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun h _ ↦
        ((hf k h).hasDerivAt.comp_hasFDerivAt p (hload k h)).const_mul _).const_mul β
  have hone : HasFDerivAt (fun q : V → ℝ ↦ 1 - q i) (-pr i) p :=
    ((hasFDerivAt_const (1 : ℝ) p).fun_sub ((pr i).hasFDerivAt (x := p))).congr_fderiv
      (zero_sub (pr i))
  refine ((hrate.fun_mul hone).fun_sub
    (((pr i).hasFDerivAt (x := p)).const_mul δ)).congr_fderiv ?_
  ext v
  simp only [pr, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, partitionedMeanFieldJacobian, Matrix.of_apply,
    ContinuousLinearMap.proj_apply, sub_apply, add_apply, smul_apply, neg_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, load]
  have hswap :
      ∑ j : V, (β * (∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
        categoryIncidenceMatrix H cat k j h *
          deriv (f k) (∑ l : V, p l * categoryIncidenceMatrix H cat k l h)) * (1 - p i)) * v j =
      (β * ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
        (deriv (f k) (∑ l : V, p l * categoryIncidenceMatrix H cat k l h) *
          ∑ j : V, categoryIncidenceMatrix H cat k j h * v j)) * (1 - p i) := by
    simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiag :
      ∑ j : V, (if i = j then β * (∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
        f k (∑ l : V, p l * categoryIncidenceMatrix H cat k l h)) + δ else 0) * v j =
      (β * (∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
        f k (∑ l : V, p l * categoryIncidenceMatrix H cat k l h)) + δ) * v i := by simp
  simp only [sub_mul, Finset.sum_sub_distrib, hswap, hdiag]; ring

/-- Fréchet differentiability of `meanFieldVectorField` at `p`. -/
theorem hasFDerivAt_meanFieldVectorField [DecidableEq V] (H : Hypergraph V) (β δ : ℝ)
    {f : ℝ → ℝ} {p : V → ℝ}
    (hf : ∀ h : H.edgeSet, DifferentiableAt ℝ f (∑ l : V, p l * incidenceMatrix H l h)) :
    HasFDerivAt (meanFieldVectorField H β δ f)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (meanFieldJacobian H β δ f p))) p := by
  rw [meanFieldVectorField_eq_partitioned, meanFieldJacobian_eq_partitioned]
  exact hasFDerivAt_partitionedMeanFieldVectorField H _ β δ fun () h ↦ by
    simpa [categoryIncidenceMatrix_unit] using hf h

private lemma euclidNorm_sq (x : V → ℝ) : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma norm_le_euclidNorm (x : V → ℝ) : ‖x‖ ≤ ‖WithLp.toLp 2 x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
  have hsq : ‖x i‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (x i), norm_nonneg (WithLp.toLp 2 x)]

private lemma euclidNorm_le_sqrt_card_mul_norm (x : V → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ Real.sqrt (Fintype.card V) * ‖x‖ := by
  have hsq : ‖WithLp.toLp 2 x‖ ^ 2 ≤ (Real.sqrt (Fintype.card V) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i : V, ‖x i‖ ^ 2 ≤ ∑ _i : V, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have := norm_le_pi_norm x i; nlinarith [norm_nonneg (x i)]
      _ = (Fintype.card V : ℝ) * ‖x‖ ^ 2 := by simp
  nlinarith [norm_nonneg (WithLp.toLp 2 x),
    mul_nonneg (Real.sqrt_nonneg (Fintype.card V)) (norm_nonneg x)]

private lemma euclidNorm_le_exp_of_dot_le {x y : V → ℝ} {c : ℝ}
    (h : x ⬝ᵥ x ≤ Real.exp (2 * c) * (y ⬝ᵥ y)) :
    ‖WithLp.toLp 2 x‖ ≤ Real.exp c * ‖WithLp.toLp 2 y‖ := by
  rw [← euclidNorm_sq, ← euclidNorm_sq,
    show Real.exp (2 * c) = Real.exp c ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
    ← mul_pow] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 x),
    mul_nonneg (Real.exp_nonneg c) (norm_nonneg (WithLp.toLp 2 y))]

private lemma sq_sum_le_card_mul_sum_sq {m : V → ℝ} (hm : ∀ i, 0 ≤ m i) :
    (∑ i : V, m i) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ i : V, m i ^ 2 := by
  have hcs := real_inner_le_norm (WithLp.toLp 2 m) (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)))
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hcs
  have hsum : ∑ i : V, m i ≤ ‖WithLp.toLp 2 m‖ * ‖WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))‖ := by
    simpa [dotProduct] using hcs
  have hsm : 0 ≤ ∑ i : V, m i := Finset.sum_nonneg fun i _ ↦ hm i
  have hsq : (∑ i : V, m i) ^ 2 ≤
      ‖WithLp.toLp 2 m‖ ^ 2 * ‖WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))‖ ^ 2 := by
    nlinarith [mul_nonneg (norm_nonneg (WithLp.toLp 2 m))
      (norm_nonneg (WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))))]
  rw [euclidNorm_sq, euclidNorm_sq] at hsq; simpa [dotProduct, sq, mul_comm] using hsq

private lemma tendsto_zero_of_exp_bound {u : ℝ → ℝ} {c M : ℝ} (hc : c < 0)
    (hnn : ∀ t ≥ 0, 0 ≤ u t) (hle : ∀ t ≥ 0, u t ≤ Real.exp (c * t) * M) :
    Filter.Tendsto u Filter.atTop (nhds 0) :=
  squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, hnn⟩) (Filter.eventually_atTop.mpr ⟨0, hle⟩)
    (by simpa using (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg hc Filter.tendsto_id)).mul_const M)

private lemma ode_exp_bound {u u' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn u (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t ∧ u' t ≤ c * u t) :
    u b ≤ Real.exp (c * (b - a)) * u a := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-c * t) * u t
  have hw : ∀ t ∈ Set.Ioo a b, HasDerivAt w (Real.exp (-c * t) * (u' t - c * u t)) t :=
    fun t ht ↦ by
      have hexp : HasDerivAt (fun s ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-c)).exp
      convert hexp.mul (hderiv t ht).1 using 1; ring
  have hanti : AntitoneOn w (Set.Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont)
    (by rw [interior_Icc]; exact fun t ht ↦ (hw t ht).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro t ht; rw [(hw t ht).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [(hderiv t ht).2]))
  have hmul := mul_le_mul_of_nonneg_left
    (hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab) (Real.exp_nonneg (c * b))
  have hlhs : Real.exp (c * b) * w b = u b := by
    dsimp only [w]; rw [← mul_assoc, ← Real.exp_add]; simp
  have hrhs : Real.exp (c * b) * w a = Real.exp (c * (b - a)) * u a := by
    dsimp only [w]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  linarith

private lemma ode_trap_exp_bound {W W' : ℝ → ℝ} {α R : ℝ} (hα : 0 ≤ α)
    (hW_deriv : ∀ t ≥ 0, HasDerivAt W (W' t) t) (hW_nn : ∀ t ≥ 0, 0 ≤ W t)
    (hW0 : W 0 < R) (hstep : ∀ t ≥ 0, W t < R → W' t ≤ -α * W t) :
    ∀ t ≥ 0, W t < R ∧ W t ≤ Real.exp (-α * t) * W 0 := by
  have hcont : ContinuousOn W (Set.Ici 0) :=
    fun t ht ↦ (hW_deriv t ht).continuousAt.continuousWithinAt
  have hlt : ∀ t ≥ 0, W t < R := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ R ≤ W t}
    have hSne : S.Nonempty := hnot; have hSbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
    let t₀ : ℝ := sInf S
    have ht₀_nn : 0 ≤ t₀ := le_csInf hSne fun _ ht ↦ ht.1
    have hWt₀ : R ≤ W t₀ := by
      by_contra hlt0; push Not at hlt0
      obtain ⟨δ, _, hball⟩ := Metric.continuousAt_iff.mp
        (hW_deriv t₀ ht₀_nn).continuousAt (R - W t₀) (by linarith)
      obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hSne (by linarith : t₀ < t₀ + δ)
      have hWdist := hball (x := s)
        (by rw [Real.dist_eq, abs_of_nonneg (by linarith [csInf_le hSbdd hsS])]; linarith)
      rw [Real.dist_eq, abs_lt] at hWdist; linarith [hsS.2]
    have hbound : W t₀ ≤ Real.exp (-α * (t₀ - 0)) * W 0 :=
      ode_exp_bound ht₀_nn (hcont.mono fun s hs ↦ hs.1) fun s hs ↦
        ⟨hW_deriv s (le_of_lt hs.1), hstep s (le_of_lt hs.1) (by
          by_contra hge
          exact not_lt_of_ge (csInf_le hSbdd ⟨le_of_lt hs.1, not_lt.mp hge⟩) hs.2)⟩
    have hexp_le : Real.exp (-α * (t₀ - 0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [hW_nn 0 le_rfl]
  exact fun t ht ↦ ⟨hlt t ht, by
    simpa using ode_exp_bound ht (hcont.mono fun s hs ↦ hs.1) fun s hs ↦
      ⟨hW_deriv s (le_of_lt hs.1), hstep s (le_of_lt hs.1) (hlt s (le_of_lt hs.1))⟩⟩

private lemma hasDerivAt_dotProduct_self {g : (V → ℝ) → (V → ℝ)} {P : ℝ → (V → ℝ)}
    (hsol : IsMeanFieldSolution g P) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ P s ⬝ᵥ P s) (2 * (P t ⬝ᵥ g (P t))) t := by
  have hc : ∀ i : V, HasDerivAt (fun s ↦ P s i) (g (P t) i) t := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hsol t ht)
  simp only [dotProduct]
  convert HasDerivAt.fun_sum fun i _ ↦ (hc i).mul (hc i) using 1
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem local_stability_of_symm_jacobian [DecidableEq V] [Nonempty V]
    {g : (V → ℝ) → (V → ℝ)} {J₀ : Matrix V V ℝ} (hJ₀ : J₀.IsHermitian)
    {α : ℝ} (hα : 0 < α) (heig : largestEigenvalue hJ₀ ≤ -α)
    (hg0 : g 0 = 0) (hlin : HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' J₀)) 0) :
    (∀ ε > 0, ∃ η > 0, ∀ P : ℝ → (V → ℝ), IsMeanFieldSolution g P →
      ‖WithLp.toLp 2 (P 0)‖ < η → ∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ < ε) ∧
    (∃ γ > 0, ∀ P : ℝ → (V → ℝ), IsMeanFieldSolution g P → ‖WithLp.toLp 2 (P 0)‖ < γ →
      (∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ ≤ Real.exp (-(α / 2) * t) * ‖WithLp.toLp 2 (P 0)‖) ∧
      Filter.Tendsto (fun t ↦ ‖WithLp.toLp 2 (P t)‖) Filter.atTop (nhds 0)) := by
  have hsqrt : 0 < Real.sqrt (Fintype.card V) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  let c : ℝ := α / (2 * Real.sqrt (Fintype.card V))
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hlin.isLittleO.def (show 0 < c by positivity))
  have hquad : ∀ x : V → ℝ, ‖WithLp.toLp 2 x‖ < δ₀ → x ⬝ᵥ g x ≤ -(α / 2) * (x ⬝ᵥ x) := by
    intro x hx
    have hrem : ‖g x - J₀ *ᵥ x‖ ≤ c * ‖x‖ := by
      simpa [hg0, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using
        hball (by rw [Metric.mem_ball, dist_zero_right]; exact (norm_le_euclidNorm x).trans_lt hx)
    have hrem_e : ‖WithLp.toLp 2 (g x - J₀ *ᵥ x)‖ ≤ (α / 2) * ‖WithLp.toLp 2 x‖ := calc
      ‖WithLp.toLp 2 (g x - J₀ *ᵥ x)‖
          ≤ Real.sqrt (Fintype.card V) * ‖g x - J₀ *ᵥ x‖ := euclidNorm_le_sqrt_card_mul_norm _
      _ ≤ Real.sqrt (Fintype.card V) * (c * ‖x‖) :=
          mul_le_mul_of_nonneg_left hrem (le_of_lt hsqrt)
      _ = (α / 2) * ‖x‖ := by dsimp only [c]; field_simp [ne_of_gt hsqrt]
      _ ≤ (α / 2) * ‖WithLp.toLp 2 x‖ :=
          mul_le_mul_of_nonneg_left (norm_le_euclidNorm x) (by positivity)
    have h1 : x ⬝ᵥ (J₀ *ᵥ x) ≤ -α * (x ⬝ᵥ x) := by
      nlinarith [dotProduct_mulVec_le_largestEigenvalue hJ₀ x,
        show 0 ≤ x ⬝ᵥ x by rw [← euclidNorm_sq]; positivity]
    have hcs : x ⬝ᵥ (g x - J₀ *ᵥ x) ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 (g x - J₀ *ᵥ x)‖ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 (g x - J₀ *ᵥ x))
    have h2 : x ⬝ᵥ (g x - J₀ *ᵥ x) ≤ (α / 2) * (x ⬝ᵥ x) := by
      rw [← euclidNorm_sq]; nlinarith [norm_nonneg (WithLp.toLp 2 x)]
    linarith [show x ⬝ᵥ g x = x ⬝ᵥ (J₀ *ᵥ x) + x ⬝ᵥ (g x - J₀ *ᵥ x) by rw [dotProduct_sub]; ring]
  have htrap : ∀ r > 0, r ≤ δ₀ → ∀ P : ℝ → (V → ℝ), IsMeanFieldSolution g P →
      ‖WithLp.toLp 2 (P 0)‖ < r → ∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ < r ∧
        ‖WithLp.toLp 2 (P t)‖ ≤ Real.exp (-(α / 2) * t) * ‖WithLp.toLp 2 (P 0)‖ := by
    intro r hr_pos hr_le P hsol hP0
    have hmain := ode_trap_exp_bound (W := fun s ↦ P s ⬝ᵥ P s)
      (W' := fun s ↦ 2 * (P s ⬝ᵥ g (P s))) (R := r ^ 2) (le_of_lt hα)
      (fun t ht ↦ hasDerivAt_dotProduct_self hsol ht)
      (fun t _ ↦ by rw [← euclidNorm_sq]; positivity)
      (by rw [← euclidNorm_sq]; nlinarith [norm_nonneg (WithLp.toLp 2 (P 0))])
      fun t _ hVt ↦ by
        rw [← euclidNorm_sq] at hVt
        have hlt_r : ‖WithLp.toLp 2 (P t)‖ < r := by nlinarith [norm_nonneg (WithLp.toLp 2 (P t))]
        linarith [hquad (P t) (hlt_r.trans_le hr_le)]
    intro t ht; obtain ⟨h1, h2⟩ := hmain t ht; rw [← euclidNorm_sq] at h1
    refine ⟨by nlinarith [norm_nonneg (WithLp.toLp 2 (P t))], euclidNorm_le_exp_of_dot_le ?_⟩
    rw [show 2 * (-(α / 2) * t) = -α * t by ring]; exact h2
  refine ⟨fun ε hε ↦ ⟨min δ₀ ε, lt_min hδ₀ hε, fun P hsol hP0 t ht ↦
      ((htrap _ (lt_min hδ₀ hε) (min_le_left _ _) P hsol hP0 t ht).1).trans_le
        (min_le_right _ _)⟩,
    ⟨δ₀, hδ₀, fun P hsol hP0 ↦ ?_⟩⟩
  have hdec := fun t ht ↦ (htrap δ₀ hδ₀ le_rfl P hsol hP0 t ht).2
  exact ⟨hdec, tendsto_zero_of_exp_bound (by linarith) (fun t _ ↦ norm_nonneg _) hdec⟩

private lemma deriv_nonneg_of_nonneg_of_zero {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_diff : DifferentiableAt ℝ f 0) : 0 ≤ deriv f 0 :=
  ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt).mono_left
      (nhdsWithin_mono (s := Set.Ioi 0) 0 fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)))
    (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
      rw [slope_def_field, hf0, sub_zero, sub_zero]
      exact div_nonneg (hf_nn x (le_of_lt hx)) (le_of_lt hx))

private lemma spectral_threshold_lt {lam β δ : ℝ} (hδ : 0 < δ) (h : lam * (β / δ) < 1) :
    β * lam - δ < 0 := by
  have := mul_lt_mul_of_pos_right h hδ
  have h1 : lam * (β / δ) * δ = β * lam := by field_simp [ne_of_gt hδ]
  linarith

private lemma weightedCategoryMatrix_unit_eig [DecidableEq V] [Nonempty V] (H : Hypergraph V)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_diff : DifferentiableAt ℝ f 0) :
    largestEigenvalue
      (weightedCategoryMatrix_isHermitian H (fun _ : H.edgeSet ↦ ()) (fun _ : Unit ↦ f)) =
      deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) := by
  rw [largestEigenvalue_congr (weightedCategoryMatrix_unit H f) _
    ((cooccurrenceMatrix_isHermitian H).smul (IsSelfAdjoint.all (deriv f 0))),
    largestEigenvalue_smul_nonneg (cooccurrenceMatrix_isHermitian H)
      (deriv_nonneg_of_nonneg_of_zero hf0 hf_nn hf_diff)]

private lemma unit_spectral_threshold [DecidableEq V] [Nonempty V] (H : Hypergraph V) {β δ : ℝ}
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_diff : DifferentiableAt ℝ f 0)
    (hspec : largestEigenvalue (cooccurrenceMatrix_isHermitian H) * (deriv f 0 * β / δ) < 1) :
    largestEigenvalue
      (weightedCategoryMatrix_isHermitian H (fun _ : H.edgeSet ↦ ()) (fun _ : Unit ↦ f)) *
      (β / δ) < 1 := by
  rw [weightedCategoryMatrix_unit_eig H hf0 hf_nn hf_diff]
  linarith [show deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) * (β / δ) =
    largestEigenvalue (cooccurrenceMatrix_isHermitian H) * (deriv f 0 * β / δ) by ring]

/-- Local asymptotic stability of the disease-free equilibrium for the partitioned mean field
hypergraph SIS system. -/
theorem generalized_local_asymptotic_stability [DecidableEq V] [Nonempty V] {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    {f : κ → ℝ → ℝ} (hf0 : ∀ k, f k 0 = 0) (hf_diff : ∀ k, DifferentiableAt ℝ (f k) 0)
    (hspec : largestEigenvalue (weightedCategoryMatrix_isHermitian H cat f) * (β / δ) < 1) :
    (∀ ε > 0, ∃ η > 0, ∀ P : ℝ → (V → ℝ),
      IsMeanFieldSolution (partitionedMeanFieldVectorField H cat β δ f) P →
      ‖WithLp.toLp 2 (P 0)‖ < η → ∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ < ε) ∧
    (∃ γ > 0, ∀ P : ℝ → (V → ℝ),
      IsMeanFieldSolution (partitionedMeanFieldVectorField H cat β δ f) P →
      ‖WithLp.toLp 2 (P 0)‖ < γ →
      (∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ ≤
        Real.exp (((β * largestEigenvalue (weightedCategoryMatrix_isHermitian H cat f) - δ) / 2) *
          t) * ‖WithLp.toLp 2 (P 0)‖) ∧
      Filter.Tendsto (fun t ↦ ‖WithLp.toLp 2 (P t)‖) Filter.atTop (nhds 0)) := by
  let J₀ := partitionedMeanFieldJacobian H cat β δ f 0
  have hJ₀_eq : J₀ = β • weightedCategoryMatrix H cat f - Matrix.diagonal (fun _ ↦ δ) :=
    partitionedMeanFieldJacobian_zero H cat β δ hf0
  have hβW := (weightedCategoryMatrix_isHermitian H cat f).smul (IsSelfAdjoint.all β)
  have hJ₀_herm : J₀.IsHermitian := hJ₀_eq ▸ isHermitian_sub_diagonal hβW _
  let α : ℝ := δ - β * largestEigenvalue (weightedCategoryMatrix_isHermitian H cat f)
  have heig : largestEigenvalue hJ₀_herm ≤ -α := by
    rw [largestEigenvalue_congr hJ₀_eq hJ₀_herm (isHermitian_sub_diagonal hβW _),
      largestEigenvalue_sub_scalar hβW δ,
      largestEigenvalue_smul_nonneg (weightedCategoryMatrix_isHermitian H cat f) (le_of_lt hβ)]
    dsimp only [α]; linarith
  have hres := local_stability_of_symm_jacobian hJ₀_herm
    (by dsimp only [α]; linarith [spectral_threshold_lt hδ hspec]) heig
    (partitionedMeanFieldVectorField_zero H cat β δ hf0)
    (hasFDerivAt_partitionedMeanFieldVectorField H cat β δ fun k _ ↦ by simpa using hf_diff k)
  simpa only [show -(α / 2) =
    (β * largestEigenvalue (weightedCategoryMatrix_isHermitian H cat f) - δ) / 2 by
      dsimp only [α]; ring] using hres

/-- Local asymptotic stability of the disease-free equilibrium for the mean field hypergraph SIS
system. -/
theorem local_asymptotic_stability [DecidableEq V] [Nonempty V] (H : Hypergraph V) {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_diff : DifferentiableAt ℝ f 0)
    (hspec : largestEigenvalue (cooccurrenceMatrix_isHermitian H) * (deriv f 0 * β / δ) < 1) :
    (∀ ε > 0, ∃ η > 0, ∀ P : ℝ → (V → ℝ),
      IsMeanFieldSolution (meanFieldVectorField H β δ f) P →
      ‖WithLp.toLp 2 (P 0)‖ < η → ∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ < ε) ∧
    (∃ γ > 0, ∀ P : ℝ → (V → ℝ),
      IsMeanFieldSolution (meanFieldVectorField H β δ f) P →
      ‖WithLp.toLp 2 (P 0)‖ < γ →
      (∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ ≤
        Real.exp (((β * deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) - δ) /
          2) * t) * ‖WithLp.toLp 2 (P 0)‖) ∧
      Filter.Tendsto (fun t ↦ ‖WithLp.toLp 2 (P t)‖) Filter.atTop (nhds 0)) := by
  have hres := generalized_local_asymptotic_stability H (fun _ : H.edgeSet ↦ ()) hβ hδ
    (fun _ ↦ hf0) (fun _ ↦ hf_diff) (unit_spectral_threshold H hf0 hf_nn hf_diff hspec)
  rw [← meanFieldVectorField_eq_partitioned,
    weightedCategoryMatrix_unit_eig H hf0 hf_nn hf_diff] at hres
  simpa only [show β * (deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H)) =
    β * deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) by ring] using hres

private lemma concave_tangent_right {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hfx : DifferentiableAt ℝ f x) :
    f y ≤ f x + deriv f x * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have htend : Filter.Tendsto (fun t : ℝ ↦ slope f x (x + t * (y - x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv f x)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hfx.hasDerivAt).mono_left
      (nhdsWithin_mono (s := Set.Ioi x) x fun _ hz ↦ ne_of_gt (Set.mem_Ioi.mp hz))).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((by fun_prop : Continuous fun t : ℝ ↦ x + t * (y - x)).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
          change x < x + t * (y - x); nlinarith))
  have hbound : (f y - f x) / (y - x) ≤ deriv f x := by
    refine ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr ?_)
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht1 ht0
    have ht1' : t < 1 := Set.mem_Iio.mp ht1; have ht0' : 0 < t := Set.mem_Ioi.mp ht0
    have hcv := hconc.2 hx (hx.trans (le_of_lt hlt))
      (show 0 ≤ 1 - t by linarith) (le_of_lt ht0') (by ring)
    rw [show (1 - t) • x + t • y = x + t * (y - x) by simp [smul_eq_mul]; ring,
      smul_eq_mul, smul_eq_mul] at hcv
    rw [slope_def_field, add_sub_cancel_left, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  linarith [(div_le_iff₀ (sub_pos.mpr hlt)).mp hbound]

/-- Tangent upper bound `f x ≤ f'(0) * x` for a concave function on `[0, ∞)` with `f 0 = 0`. -/
theorem concave_le_deriv_zero_mul {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) (hf_diff : DifferentiableAt ℝ f 0) {x : ℝ} (hx : 0 ≤ x) :
    f x ≤ deriv f 0 * x := by simpa [hf0] using concave_tangent_right hconc le_rfl hx hf_diff

/-- Derivative monotonicity `f'(x) ≤ f'(0)` for a concave function on `[0, ∞)`. -/
theorem concave_deriv_le_deriv_zero {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0_diff : DifferentiableAt ℝ f 0) {x : ℝ} (hx : 0 ≤ x) (hfx_diff : DifferentiableAt ℝ f x) :
    deriv f x ≤ deriv f 0 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact le_rfl
  have hfx_le : f x - f 0 ≤ deriv f 0 * x := by
    linarith [concave_tangent_right hconc le_rfl (le_of_lt hx_pos) hf0_diff]
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hfx_diff.hasDerivAt).mono_left
      (nhdsWithin_mono (s := Set.Ioi x) x fun _ hz ↦ ne_of_gt (Set.mem_Ioi.mp hz)))
    (eventually_nhdsWithin_of_forall fun z (hz_gt : x < z) ↦ ?_)
  have hz_pos : 0 < z := hx_pos.trans hz_gt
  have hcv := hconc.2 le_rfl (le_of_lt hz_pos)
    (div_nonneg (sub_nonneg.mpr (le_of_lt hz_gt)) (le_of_lt hz_pos))
    (div_nonneg (le_of_lt hx_pos) (le_of_lt hz_pos)) (by field_simp [ne_of_gt hz_pos]; ring)
  rw [show ((z - x) / z) • (0 : ℝ) + (x / z) • z = x by
    simp [smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hz_pos)], smul_eq_mul, smul_eq_mul] at hcv
  have hmul := mul_le_mul_of_nonneg_right hcv (le_of_lt hz_pos)
  rw [show ((z - x) / z * f 0 + x / z * f z) * z = (z - x) * f 0 + x * f z by
    field_simp [ne_of_gt hz_pos]] at hmul
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hz_gt)]; nlinarith

/-- Non-negativity of the derivative `0 ≤ f'(x)` for a non-negative concave function on `[0, ∞)`. -/
theorem concave_deriv_nonneg {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) {x : ℝ} (hx : 0 ≤ x) (hfx_diff : DifferentiableAt ℝ f x) :
    0 ≤ deriv f x := by
  by_contra hlt; push Not at hlt
  let y : ℝ := x + (f x + 1) / (-deriv f x)
  have hxy : x ≤ y := by
    have : 0 ≤ (f x + 1) / (-deriv f x) := div_nonneg (by linarith [hf_nn x hx]) (by linarith)
    dsimp only [y]; linarith
  have htan := concave_tangent_right hconc hx hxy hfx_diff
  have heval : f x + deriv f x * (y - x) = -1 := by
    dsimp only [y]; field_simp [ne_of_lt hlt]; ring
  linarith [hf_nn y (hx.trans hxy)]

/-- Hartman symmetric-part Jacobian eigenvalue bound on `[0, 1]^V` for concave `f`. -/
theorem meanFieldJacobian_symm_largestEigenvalue_lt_zero [DecidableEq V] [Nonempty V]
    (H : Hypergraph V) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_diff : ∀ x ≥ 0, DifferentiableAt ℝ f x) {p : V → ℝ} (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (hspec : largestEigenvalue (cooccurrenceMatrix_isHermitian H) * (deriv f 0 * β / δ) < 1) :
    largestEigenvalue (symmetricPart_isHermitian (meanFieldJacobian H β δ f p)) ≤
      β * deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) - δ ∧
    largestEigenvalue (symmetricPart_isHermitian (meanFieldJacobian H β δ f p)) < 0 := by
  let S (a b : V) : ℝ := ∑ h : H.edgeSet, incidenceMatrix H a h * incidenceMatrix H b h *
    deriv f (∑ l : V, p l * incidenceMatrix H l h)
  let B : Matrix V V ℝ := Matrix.of fun i j ↦ β * S i j * (1 - p i) - if i = j then δ else 0
  let Λ : V → ℝ := fun i ↦
    β * ∑ h : H.edgeSet, incidenceMatrix H i h * f (∑ l : V, p l * incidenceMatrix H l h)
  have hload_nn : ∀ h : H.edgeSet, 0 ≤ ∑ l : V, p l * incidenceMatrix H l h := fun h ↦
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (hp l).1 (incidenceMatrix_nonneg H l h)
  have hstep1 := spectrum_inequality_symmetricPart (A := meanFieldJacobian H β δ f p) (B := B)
    (Λ := Λ) (fun i ↦ mul_nonneg (le_of_lt hβ) (Finset.sum_nonneg fun h _ ↦
      mul_nonneg (incidenceMatrix_nonneg H i h) (hf_nn _ (hload_nn h))))
    (by ext i j; simp only [meanFieldJacobian, B, Λ, S, Matrix.of_apply, Matrix.sub_apply,
      Matrix.diagonal_apply]; split_ifs <;> ring)
  let B₀ : Matrix V V ℝ := symmetricPart B + Matrix.diagonal (fun _ ↦ δ)
  have hB₀_herm : B₀.IsHermitian :=
    (symmetricPart_isHermitian B).add (Matrix.isHermitian_diagonal _)
  have hB₀_entry : ∀ i j, B₀ i j = (β * S i j * (1 - p i) + β * S j i * (1 - p j)) / 2 :=
    fun i j ↦ by
      simp only [B₀, B, Matrix.add_apply, symmetricPart_apply, Matrix.of_apply,
        Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
  have hS_nn : ∀ a b : V, 0 ≤ S a b := fun a b ↦ Finset.sum_nonneg fun h _ ↦ mul_nonneg
    (mul_nonneg (incidenceMatrix_nonneg H a h) (incidenceMatrix_nonneg H b h))
    (concave_deriv_nonneg hconc hf_nn (hload_nn h) (hf_diff _ (hload_nn h)))
  let W₀ : Matrix V V ℝ := (β * deriv f 0) • cooccurrenceMatrix H
  have hW₀_herm : W₀.IsHermitian := (cooccurrenceMatrix_isHermitian H).smul (IsSelfAdjoint.all _)
  have hmono := largestEigenvalue_mono_of_nonneg hB₀_herm hW₀_herm
    (fun i j ↦ by
      rw [hB₀_entry]
      linarith [mul_nonneg (mul_nonneg (le_of_lt hβ) (hS_nn i j)) (sub_nonneg.mpr (hp i).2),
        mul_nonneg (mul_nonneg (le_of_lt hβ) (hS_nn j i)) (sub_nonneg.mpr (hp j).2)])
    (fun i j ↦ by
      rw [hB₀_entry]
      have hterm : ∀ a b : V, β * S a b * (1 - p a) ≤ (β * deriv f 0) * cooccurrenceMatrix H a b :=
        fun a b ↦ by
          have hle1 : S a b ≤ deriv f 0 * cooccurrenceMatrix H a b := by
            rw [cooccurrenceMatrix_apply, Finset.mul_sum]
            exact Finset.sum_le_sum fun h _ ↦ by
              nlinarith [concave_deriv_le_deriv_zero hconc (hf_diff 0 le_rfl) (hload_nn h)
                  (hf_diff _ (hload_nn h)),
                mul_nonneg (incidenceMatrix_nonneg H a h) (incidenceMatrix_nonneg H b h)]
          nlinarith [show 1 - p a ≤ 1 by linarith [(hp a).1], mul_nonneg (le_of_lt hβ) (hS_nn a b)]
      have h2 := hterm j i
      rw [show cooccurrenceMatrix H j i = cooccurrenceMatrix H i j by
        simpa using congrFun (congrFun (cooccurrenceMatrix_transpose H) i) j] at h2
      simp only [W₀, Matrix.smul_apply, smul_eq_mul]; linarith [hterm i j])
  have hB_eig :
      largestEigenvalue (symmetricPart_isHermitian B) = largestEigenvalue hB₀_herm - δ := by
    rw [largestEigenvalue_congr (by simp [B₀] : symmetricPart B = B₀ - Matrix.diagonal (fun _ ↦ δ))
      (symmetricPart_isHermitian B) (isHermitian_sub_diagonal hB₀_herm _),
      largestEigenvalue_sub_scalar]
  have hW₀_eig : largestEigenvalue hW₀_herm =
      β * deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) :=
    largestEigenvalue_smul_nonneg (cooccurrenceMatrix_isHermitian H)
      (mul_nonneg (le_of_lt hβ) (deriv_nonneg_of_nonneg_of_zero hf0 hf_nn (hf_diff 0 le_rfl)))
  refine ⟨by linarith, ?_⟩
  have hlt := spectral_threshold_lt hδ (show (deriv f 0 *
    largestEigenvalue (cooccurrenceMatrix_isHermitian H)) * (β / δ) < 1 by
      linarith [show deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) * (β / δ) =
        largestEigenvalue (cooccurrenceMatrix_isHermitian H) * (deriv f 0 * β / δ) by ring])
  linarith

private lemma hasDerivAt_min_zero_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (min y 0) ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      convert (hasDerivAt_id' x).mul (hasDerivAt_id' x) using 1
      · ext y; exact sq y
      · ring
    rw [min_eq_left (le_of_lt hx)]
    refine hsq.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy; rw [min_eq_left (le_of_lt hy)]
  · simp only [min_self, mul_zero]; rw [hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Filter.Tendsto (fun t : ℝ ↦ |t|) (nhds 0) (nhds 0) := by
      simpa using continuous_abs.tendsto (0 : ℝ)
    refine squeeze_zero_norm (fun t ↦ ?_) (habs0.mono_left nhdsWithin_le_nhds)
    by_cases ht : t = 0
    · simp [ht]
    · simp only [zero_add, min_self, sq, zero_mul, sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_inv]
      have hle : |min t 0| ≤ |t| := by
        rcases le_total t 0 with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, abs_zero]; exact abs_nonneg t
      calc |t|⁻¹ * (|min t 0| * |min t 0|) ≤ |t|⁻¹ * (|t| * |t|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hle hle (abs_nonneg _) (abs_nonneg _))
              (inv_nonneg.mpr (abs_nonneg _))
        _ = |t| := by field_simp [abs_ne_zero.mpr ht]
  · rw [min_eq_right (le_of_lt hx), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy; rw [min_eq_right (le_of_lt hy)]; ring

private lemma hasDerivAt_max_zero_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max y 0) ^ 2) (2 * max x 0) x := by
  have heq : (fun y : ℝ ↦ (max y 0) ^ 2) = (fun y : ℝ ↦ (min (-y) 0) ^ 2) := by
    ext y; rcases le_total y 0 with hy | hy
    · rw [max_eq_right hy, min_eq_right (neg_nonneg.mpr hy)]
    · rw [max_eq_left hy, min_eq_left (neg_nonpos.mpr hy), neg_sq]
  have hcomp : HasDerivAt (fun y : ℝ ↦ (min (-y) 0) ^ 2) (2 * min (-x) 0 * (-1)) x :=
    HasDerivAt.comp x (hasDerivAt_min_zero_sq (-x)) (hasDerivAt_neg x)
  rw [heq]; convert hcomp using 1
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, min_eq_right (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_left hx, min_eq_left (neg_nonpos.mpr hx)]; ring

/-- Forward invariance of the unit hypercube `[0, 1]^V` for the partitioned mean field ODE. -/
theorem partitionedMeanField_hypercube_invariant {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    {f : κ → ℝ → ℝ} (hf0 : ∀ k, f k 0 = 0) (hf_nn : ∀ k, ∀ x ≥ 0, 0 ≤ f k x)
    (hf_diff : ∀ k, DifferentiableAt ℝ (f k) 0) {P : ℝ → (V → ℝ)}
    (hsol : IsMeanFieldSolution (partitionedMeanFieldVectorField H cat β δ f) P)
    (hP0 : ∀ i, P 0 i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t ≥ 0, ∀ i, P t i ∈ Set.Icc (0 : ℝ) 1 := by
  have hcoord : ∀ t ≥ 0, ∀ i : V, HasDerivAt (fun s ↦ P s i)
      (partitionedMeanFieldVectorField H cat β δ f (P t) i) t := fun t ht i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hsol t ht)
  let L : ℝ := ∑ k : κ, (|deriv (f k) 0| + 1)
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun k _ ↦ by positivity
  obtain ⟨r, hr_pos, hlow⟩ : ∃ r > 0, ∀ k : κ, ∀ x : ℝ, -r < x → -L * max (-x) 0 ≤ f k x := by
    have hlow_k : ∀ k : κ, ∃ r > 0, ∀ x : ℝ, -r < x →
        -(|deriv (f k) 0| + 1) * max (-x) 0 ≤ f k x := fun k ↦ by
      obtain ⟨r, hr_pos, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp
        ((hf_diff k).hasDerivAt.isLittleO.def zero_lt_one)
      refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
      rcases le_total 0 x with hx0 | hx0
      · rw [max_eq_right (neg_nonpos.mpr hx0), mul_zero]; exact hf_nn k x hx0
      · have h : ‖f k x - f k 0 - (x - 0) • deriv (f k) 0‖ ≤ 1 * ‖x - 0‖ :=
          hball (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
            abs_of_nonpos hx0]; linarith)
        simp only [hf0 k, sub_zero, smul_eq_mul, one_mul, Real.norm_eq_abs] at h
        rw [abs_of_nonpos hx0, abs_le] at h; rw [max_eq_left (neg_nonneg.mpr hx0)]
        nlinarith [h.1, neg_abs_le (deriv (f k) 0), le_abs_self (deriv (f k) 0)]
    by_cases hκ : Nonempty κ
    · choose rfn hrfn_pos hrfn_le using hlow_k
      have hne : (Finset.univ : Finset κ).Nonempty := Finset.univ_nonempty
      refine ⟨Finset.univ.inf' hne rfn, (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hrfn_pos k,
        fun k x hx ↦ ?_⟩
      have hrk := Finset.inf'_le rfn (Finset.mem_univ k)
      have hLk : |deriv (f k) 0| + 1 ≤ L := Finset.single_le_sum
        (f := fun j : κ ↦ |deriv (f j) 0| + 1) (fun j _ ↦ by positivity) (Finset.mem_univ k)
      nlinarith [hrfn_le k x (by linarith), le_max_right (-x) 0]
    · exact ⟨1, zero_lt_one, fun k ↦ (hκ ⟨k⟩).elim⟩
  have hnonneg : ∀ t ≥ 0, ∀ i, 0 ≤ P t i := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ i, P t i < 0}
    have hSne : S.Nonempty := hnot; have hSbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
    let t₀ : ℝ := sInf S
    have ht₀_nn : 0 ≤ t₀ := le_csInf hSne fun _ ht ↦ ht.1
    have hPt₀_nn : ∀ i, 0 ≤ P t₀ i := fun i ↦ by
      by_contra hlt; push Not at hlt
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_nn fun h ↦ by
        have h0 : P 0 i < 0 := h ▸ hlt; linarith [(hP0 i).1]
      obtain ⟨δ₁, _, hball⟩ := Metric.continuousAt_iff.mp
        (hcoord t₀ ht₀_nn i).continuousAt (-P t₀ i) (by linarith)
      have hs_lt : max 0 (t₀ - δ₁ / 2) < t₀ := max_lt ht₀_pos (by linarith)
      have hPdist := hball (x := max 0 (t₀ - δ₁ / 2)) (by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        linarith [le_max_right (0 : ℝ) (t₀ - δ₁ / 2)])
      rw [Real.dist_eq, abs_lt] at hPdist
      exact not_lt_of_ge (csInf_le hSbdd ⟨le_max_left _ _, i, by linarith⟩) hs_lt
    let ε : ℝ := min 1 (r / ((Fintype.card V : ℝ) + 1))
    obtain ⟨η, _, hη_ball⟩ := Metric.continuousAt_iff.mp
      (hsol t₀ ht₀_nn).continuousAt ε (lt_min zero_lt_one (div_pos hr_pos (by positivity)))
    let u : ℝ → ℝ := fun t ↦ ∑ i : V, (min (P t i) 0) ^ 2
    let K : ℝ := (Fintype.card κ : ℝ) * (Fintype.card H.edgeSet : ℝ)
    let C : ℝ := 4 * β * K * L * (Fintype.card V : ℝ)
    have hu_deriv : ∀ t ≥ 0, HasDerivAt u (∑ i : V, 2 * min (P t i) 0 *
        partitionedMeanFieldVectorField H cat β δ f (P t) i) t := fun t ht ↦
      HasDerivAt.fun_sum fun i _ ↦
        HasDerivAt.comp (h₂ := fun y : ℝ ↦ (min y 0) ^ 2) t
          (hasDerivAt_min_zero_sq (P t i)) (hcoord t ht i)
    have hu_step : ∀ t ∈ Set.Icc t₀ (t₀ + η / 2),
        (∑ i : V, 2 * min (P t i) 0 *
          partitionedMeanFieldVectorField H cat β δ f (P t) i) ≤ C * u t := by
      intro t ht
      have hPdist : ‖P t - P t₀‖ < ε := by
        simpa [dist_eq_norm] using hη_ball (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
      let m : V → ℝ := fun i ↦ -min (P t i) 0
      have hm_nn : ∀ i, 0 ≤ m i := fun i ↦ neg_nonneg.mpr (min_le_right _ _)
      have hcat_le1 : ∀ k i h, categoryIncidenceMatrix H cat k i h ≤ 1 := fun k i h ↦ by
        classical simp only [categoryIncidenceMatrix_apply]; split_ifs <;> norm_num
      have hload_gt : ∀ k h, -r < ∑ j : V, P t j * categoryIncidenceMatrix H cat k j h := by
        intro k h
        have hdiff : -(Fintype.card V : ℝ) * ε ≤
            ∑ j : V, (P t j - P t₀ j) * categoryIncidenceMatrix H cat k j h := calc
          -(Fintype.card V : ℝ) * ε = ∑ _j : V, (-ε) := by simp
          _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
              have hj : |P t j - P t₀ j| ≤ ε :=
                (norm_le_pi_norm (P t - P t₀) j).trans (le_of_lt hPdist)
              rw [abs_le] at hj
              nlinarith [categoryIncidenceMatrix_nonneg H cat k j h, hcat_le1 k j h]
        have h0nn : 0 ≤ ∑ j : V, P t₀ j * categoryIncidenceMatrix H cat k j h :=
          Finset.sum_nonneg fun j _ ↦
            mul_nonneg (hPt₀_nn j) (categoryIncidenceMatrix_nonneg H cat k j h)
        have hpos : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by positivity
        have hε_lt : (Fintype.card V : ℝ) * ε < r := calc
          (Fintype.card V : ℝ) * ε ≤ (Fintype.card V : ℝ) * (r / ((Fintype.card V : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
          _ < ((Fintype.card V : ℝ) + 1) * (r / ((Fintype.card V : ℝ) + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hr_pos hpos)
          _ = r := mul_div_cancel₀ r (ne_of_gt hpos)
        simp only [sub_mul, Finset.sum_sub_distrib] at hdiff; linarith
      have hterm_le : ∀ i : V, 2 * min (P t i) 0 *
          partitionedMeanFieldVectorField H cat β δ f (P t) i ≤
          4 * β * K * L * m i * (∑ j : V, m j) := fun i ↦ by
        rcases le_or_gt 0 (P t i) with hi_nn | hi_neg
        · simp [m, min_eq_right hi_nn]
        · have hj : |P t i - P t₀ i| ≤ 1 :=
            (norm_le_pi_norm (P t - P t₀) i).trans ((le_of_lt hPdist).trans (min_le_left _ _))
          have h1pi_le2 : 1 - P t i ≤ 2 := by rw [abs_le] at hj; linarith [hPt₀_nn i]
          have hsum_nn : 0 ≤ ∑ j : V, m j := Finset.sum_nonneg fun j _ ↦ hm_nn j
          have hrate_ge : -K * L * (∑ j : V, m j) ≤
              ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
                f k (∑ j : V, P t j * categoryIncidenceMatrix H cat k j h) := calc
            -K * L * (∑ j : V, m j) = ∑ _k : κ, ∑ _h : H.edgeSet, (-L * ∑ j : V, m j) := by
              simp [K]; ring
            _ ≤ _ := Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun h _ ↦ by
              have hneg_le : -(∑ j : V, P t j * categoryIncidenceMatrix H cat k j h) ≤
                  ∑ j : V, m j := by
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
                have : -m j ≤ P t j := by dsimp only [m]; linarith [min_le_left (P t j) 0]
                nlinarith [categoryIncidenceMatrix_nonneg H cat k j h, hcat_le1 k j h, hm_nn j]
              have hfk_ge : -L * ∑ j : V, m j ≤
                  f k (∑ j : V, P t j * categoryIncidenceMatrix H cat k j h) := by
                nlinarith [hlow k _ (hload_gt k h), max_le hneg_le hsum_nn]
              nlinarith [categoryIncidenceMatrix_nonneg H cat k i h, hcat_le1 k i h,
                mul_nonneg hL_nn hsum_nn]
          have hg_ge : -2 * β * K * L * (∑ j : V, m j) ≤
              partitionedMeanFieldVectorField H cat β δ f (P t) i := by
            dsimp only [partitionedMeanFieldVectorField]
            have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrate_ge (le_of_lt hβ)) (show 0 ≤ 1 - P t i by linarith)
            nlinarith [mul_nonneg (mul_nonneg (le_of_lt hβ) hK_nn) (mul_nonneg hL_nn hsum_nn)]
          rw [show min (P t i) 0 = -m i by simp [m]]; nlinarith [hm_nn i]
      calc ∑ i : V, 2 * min (P t i) 0 * partitionedMeanFieldVectorField H cat β δ f (P t) i
          ≤ ∑ i : V, 4 * β * K * L * m i * (∑ j : V, m j) := Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = 4 * β * K * L * (∑ i : V, m i) ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
        _ ≤ 4 * β * K * L * ((Fintype.card V : ℝ) * ∑ i : V, m i ^ 2) := by
            have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
            exact mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq hm_nn) (by positivity)
        _ = C * u t := by
            dsimp only [C, u, m]; rw [Finset.sum_congr rfl fun i _ ↦ neg_sq (min (P t i) 0)]; ring
    have hu0 : u t₀ = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [min_eq_right (hPt₀_nn i)]
    obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hSne (by linarith : t₀ < t₀ + η / 2)
    have hu_le : u s ≤ 0 := by
      have h := ode_exp_bound (u := u) (c := C) (csInf_le hSbdd hsS)
        (fun t ht ↦ (hu_deriv t (ht₀_nn.trans ht.1)).continuousAt.continuousWithinAt)
        fun t ht ↦ ⟨hu_deriv t (ht₀_nn.trans (le_of_lt ht.1)),
          hu_step t ⟨le_of_lt ht.1, (le_of_lt ht.2).trans (le_of_lt hs_lt)⟩⟩
      rw [hu0, mul_zero] at h; exact h
    obtain ⟨i, hi_neg⟩ := hsS.2
    have hpos : 0 < u s := lt_of_lt_of_le
      (by rw [min_eq_left (le_of_lt hi_neg)]; exact sq_pos_of_neg hi_neg)
      (Finset.single_le_sum (f := fun j : V ↦ (min (P s j) 0) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i))
    linarith
  have hle_one : ∀ t ≥ 0, ∀ i, P t i ≤ 1 := by
    let v : ℝ → ℝ := fun t ↦ ∑ i : V, (max (P t i - 1) 0) ^ 2
    have hv_deriv : ∀ t ≥ 0, HasDerivAt v (∑ i : V, 2 * max (P t i - 1) 0 *
        partitionedMeanFieldVectorField H cat β δ f (P t) i) t := fun t ht ↦
      HasDerivAt.fun_sum fun i _ ↦
        HasDerivAt.comp (h₂ := fun y : ℝ ↦ (max y 0) ^ 2) t
          (hasDerivAt_max_zero_sq (P t i - 1)) ((hcoord t ht i).sub_const 1)
    have hv_nonpos : ∀ t ≥ 0, ∑ i : V, 2 * max (P t i - 1) 0 *
        partitionedMeanFieldVectorField H cat β δ f (P t) i ≤ 0 * v t := fun t ht ↦ by
      rw [zero_mul]; refine Finset.sum_nonpos fun i _ ↦ ?_
      rcases le_or_gt (P t i) 1 with hi | hi
      · rw [max_eq_right (by linarith)]; simp
      · have hrate_nn : 0 ≤ ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
            f k (∑ j : V, P t j * categoryIncidenceMatrix H cat k j h) :=
          Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun h _ ↦
            mul_nonneg (categoryIncidenceMatrix_nonneg H cat k i h)
              (hf_nn k _ (Finset.sum_nonneg fun j _ ↦
                mul_nonneg (hnonneg t ht j) (categoryIncidenceMatrix_nonneg H cat k j h)))
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two (le_max_right _ _)) (by
          dsimp only [partitionedMeanFieldVectorField]
          nlinarith [mul_nonneg (le_of_lt hβ) hrate_nn])
    have hv0 : v 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [max_eq_right (by linarith [(hP0 i).2])]; norm_num
    intro t ht i
    have hv_le : v t ≤ 0 := by
      have h := ode_exp_bound (u := v) (c := 0) ht
        (fun s hs ↦ (hv_deriv s hs.1).continuousAt.continuousWithinAt)
        fun s hs ↦ ⟨hv_deriv s (le_of_lt hs.1), hv_nonpos s (le_of_lt hs.1)⟩
      rw [hv0, mul_zero] at h; exact h
    have hsq_le : (max (P t i - 1) 0) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun j : V ↦ (max (P t j - 1) 0) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hv_le
    have hmax0 : max (P t i - 1) 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    linarith [le_max_left (P t i - 1) 0]
  exact fun t ht i ↦ ⟨hnonneg t ht i, hle_one t ht i⟩

/-- Forward invariance of the unit hypercube `[0, 1]^V` for the mean field ODE. -/
theorem meanField_hypercube_invariant (H : Hypergraph V) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ x ≥ 0, 0 ≤ f x)
    (hf_diff : DifferentiableAt ℝ f 0) {P : ℝ → (V → ℝ)}
    (hsol : IsMeanFieldSolution (meanFieldVectorField H β δ f) P)
    (hP0 : ∀ i, P 0 i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t ≥ 0, ∀ i, P t i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [meanFieldVectorField_eq_partitioned] at hsol
  exact partitionedMeanField_hypercube_invariant H (fun _ : H.edgeSet ↦ ()) hβ hδ
    (fun _ ↦ hf0) (fun _ ↦ hf_nn) (fun _ ↦ hf_diff) hsol hP0

/-- Global asymptotic stability of the disease-free equilibrium on `[0, 1]^V` for the partitioned
mean field hypergraph SIS system with concave infection functions. -/
theorem generalized_global_asymptotic_stability [DecidableEq V] [Nonempty V] {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    {f : κ → ℝ → ℝ} (hf0 : ∀ k, f k 0 = 0) (hf_nn : ∀ k, ∀ x ≥ 0, 0 ≤ f k x)
    (hconc : ∀ k, ConcaveOn ℝ (Set.Ici 0) (f k)) (hf_diff : ∀ k, DifferentiableAt ℝ (f k) 0)
    (hspec : largestEigenvalue (weightedCategoryMatrix_isHermitian H cat f) * (β / δ) < 1) :
    (∀ ε > 0, ∃ η > 0, ∀ P : ℝ → (V → ℝ),
      IsMeanFieldSolution (partitionedMeanFieldVectorField H cat β δ f) P →
      ‖WithLp.toLp 2 (P 0)‖ < η → ∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ < ε) ∧
    (∀ P : ℝ → (V → ℝ),
      IsMeanFieldSolution (partitionedMeanFieldVectorField H cat β δ f) P →
      (∀ i, P 0 i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ t ≥ 0, ∀ i, P t i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ ≤
        Real.exp ((β * largestEigenvalue (weightedCategoryMatrix_isHermitian H cat f) - δ) * t) *
          ‖WithLp.toLp 2 (P 0)‖) ∧
      Filter.Tendsto (fun t ↦ ‖WithLp.toLp 2 (P t)‖) Filter.atTop (nhds 0)) := by
  refine ⟨(generalized_local_asymptotic_stability H cat hβ hδ hf0 hf_diff hspec).1,
    fun P hsol hP0 ↦ ?_⟩
  have hinv := partitionedMeanField_hypercube_invariant H cat hβ hδ hf0 hf_nn hf_diff hsol hP0
  let M : Matrix V V ℝ := β • weightedCategoryMatrix H cat f - Matrix.diagonal (fun _ ↦ δ)
  have hβW := (weightedCategoryMatrix_isHermitian H cat f).smul (IsSelfAdjoint.all β)
  have hM_herm : M.IsHermitian := isHermitian_sub_diagonal hβW _
  let μ : ℝ := β * largestEigenvalue (weightedCategoryMatrix_isHermitian H cat f) - δ
  have hM_eig : largestEigenvalue hM_herm = μ := by
    dsimp only [M, μ]; rw [largestEigenvalue_sub_scalar hβW δ,
      largestEigenvalue_smul_nonneg (weightedCategoryMatrix_isHermitian H cat f) (le_of_lt hβ)]
  have hdec : ∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ ≤ Real.exp (μ * t) * ‖WithLp.toLp 2 (P 0)‖ := by
    intro t ht; refine euclidNorm_le_exp_of_dot_le ?_
    have hbound : P t ⬝ᵥ P t ≤ Real.exp ((2 * μ) * (t - 0)) * (P 0 ⬝ᵥ P 0) :=
      ode_exp_bound ht
        (fun s hs ↦ (hasDerivAt_dotProduct_self hsol hs.1).continuousAt.continuousWithinAt)
        fun s hs ↦ ⟨hasDerivAt_dotProduct_self hsol (le_of_lt hs.1), by
          have hPs := hinv s (le_of_lt hs.1)
          have hdot_le : P s ⬝ᵥ partitionedMeanFieldVectorField H cat β δ f (P s) ≤
              P s ⬝ᵥ (M *ᵥ P s) := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hPs i).1
            dsimp only [partitionedMeanFieldVectorField]
            have hrate_nn : 0 ≤ ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
                f k (∑ j : V, P s j * categoryIncidenceMatrix H cat k j h) :=
              Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun h _ ↦
                mul_nonneg (categoryIncidenceMatrix_nonneg H cat k i h)
                  (hf_nn k _ (Finset.sum_nonneg fun j _ ↦
                    mul_nonneg (hPs j).1 (categoryIncidenceMatrix_nonneg H cat k j h)))
            have hrate_le : ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
                f k (∑ j : V, P s j * categoryIncidenceMatrix H cat k j h) ≤
                (weightedCategoryMatrix H cat f *ᵥ P s) i := calc
              _ ≤ ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
                    (deriv (f k) 0 * ∑ j : V, P s j * categoryIncidenceMatrix H cat k j h) :=
                  Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun h _ ↦
                    mul_le_mul_of_nonneg_left (concave_le_deriv_zero_mul (hconc k) (hf0 k)
                      (hf_diff k) (Finset.sum_nonneg fun j _ ↦
                        mul_nonneg (hPs j).1 (categoryIncidenceMatrix_nonneg H cat k j h)))
                      (categoryIncidenceMatrix_nonneg H cat k i h)
              _ = (weightedCategoryMatrix H cat f *ᵥ P s) i := by
                  simp only [Matrix.mulVec, dotProduct, weightedCategoryMatrix, Matrix.sum_apply,
                    Matrix.smul_apply, categoryCooccurrenceMatrix_apply, smul_eq_mul,
                    Finset.mul_sum, Finset.sum_mul]
                  rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm, Finset.sum_comm]
                  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
                    Finset.sum_congr rfl fun h _ ↦ by ring
            rw [show (M *ᵥ P s) i = β * (weightedCategoryMatrix H cat f *ᵥ P s) i - δ * P s i by
              simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec]]
            nlinarith [show 1 - P s i ≤ 1 by linarith [(hPs i).1],
              mul_nonneg (le_of_lt hβ) hrate_nn]
          have hquad := dotProduct_mulVec_le_largestEigenvalue hM_herm (P s)
          rw [hM_eig] at hquad; linarith⟩
    rw [show 2 * (μ * t) = 2 * μ * (t - 0) by ring]; exact hbound
  exact ⟨hinv, hdec,
    tendsto_zero_of_exp_bound (spectral_threshold_lt hδ hspec) (fun t _ ↦ norm_nonneg _) hdec⟩

/-- Global asymptotic stability of the disease-free equilibrium on `[0, 1]^V` for the mean field
hypergraph SIS system with a concave infection function. -/
theorem global_asymptotic_stability [DecidableEq V] [Nonempty V] (H : Hypergraph V) {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_diff : DifferentiableAt ℝ f 0)
    (hspec : largestEigenvalue (cooccurrenceMatrix_isHermitian H) * (deriv f 0 * β / δ) < 1) :
    (∀ ε > 0, ∃ η > 0, ∀ P : ℝ → (V → ℝ),
      IsMeanFieldSolution (meanFieldVectorField H β δ f) P →
      ‖WithLp.toLp 2 (P 0)‖ < η → ∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ < ε) ∧
    (∀ P : ℝ → (V → ℝ),
      IsMeanFieldSolution (meanFieldVectorField H β δ f) P →
      (∀ i, P 0 i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ t ≥ 0, ∀ i, P t i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t ≥ 0, ‖WithLp.toLp 2 (P t)‖ ≤
        Real.exp ((β * deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) - δ) * t) *
          ‖WithLp.toLp 2 (P 0)‖) ∧
      Filter.Tendsto (fun t ↦ ‖WithLp.toLp 2 (P t)‖) Filter.atTop (nhds 0)) := by
  have hres := generalized_global_asymptotic_stability H (fun _ : H.edgeSet ↦ ()) hβ hδ
    (fun _ ↦ hf0) (fun _ ↦ hf_nn) (fun _ ↦ hconc) (fun _ ↦ hf_diff)
    (unit_spectral_threshold H hf0 hf_nn hf_diff hspec)
  rw [← meanFieldVectorField_eq_partitioned,
    weightedCategoryMatrix_unit_eig H hf0 hf_nn hf_diff] at hres
  simpa only [show β * (deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H)) =
    β * deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) by ring] using hres

end CalculusAndStability

end Papers.arxiv_2103_07319
