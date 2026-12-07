module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Engineering
   geometrically flat Chern bands with Fubini-Study K\"ahler structure", arXiv:2107.09039 (v2),
   https://arxiv.org/abs/2107.09039, DOI: https://doi.org/10.1103/PhysRevB.104.115160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.ProjectiveSpace
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Band Geometry, Quantum Geometric Tensor, and Roy's Inequality

Formalization of Sections 2 and 3 (through Roy's inequality) of Mera and Ozawa (*Engineering
geometrically flat Chern bands with Fubini–Study Kähler structure*) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Modular complex structure & unimodular metric**: complex coordinate `z = k₀ + τ k₁` for
   `τ ∈ ℍ`, flat complex structure `j_τ`, unimodular metric `η(τ)` and inverse `η⁻¹(τ)`.
2. **Smooth band projectors & quantum geometric tensor**: `Q_{ij} = Tr(P ∂_i P ∂_j P)`, metric
   `g_{ij} = Re Q_{ij}`, Berry curvature `F_{12} = 2i Im Q_{12}`, symplectic form
   `ω_{12} = Im Q_{12}`, and Fubini–Study pullback via `TauCeti.fsMetric` and
   `TauCeti.fubiniStudyKahlerForm`.
3. **Roy's inequality**: positive semidefiniteness of `g` and `|F_{12}| / 2 ≤ √(det g)` with
   equality characterization.
-/

public section
noncomputable section

open ComplexConjugate Finset Matrix Projectivization
open scoped ContDiff Matrix.Norms.Elementwise UpperHalfPlane

namespace Papers.arxiv_2107_09039

/-! ### Section 1: Modular Complex Structure and Unimodular Metric -/

/-- Complex momentum coordinate `z = k 0 + τ * k 1` associated with `τ : ℍ`. -/
def complexCoord (τ : ℍ) (k : Fin 2 → ℝ) : ℂ := (k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ)

theorem complexCoord_def (τ : ℍ) (k : Fin 2 → ℝ) :
    complexCoord τ k = (k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ) := by rw [complexCoord]

@[simp] theorem complexCoord_apply (τ : ℍ) (k : Fin 2 → ℝ) :
    complexCoord τ k = (k 0 : ℂ) + (τ : ℂ) * (k 1 : ℂ) := by rw [complexCoord]

/-- `2 × 2` real matrix representing the flat complex structure `j_τ` in `(∂/∂k₁, ∂/∂k₂)`. -/
def complexStructMat (τ : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / τ.im) • !![-τ.re, -(Complex.normSq τ); 1, τ.re]

theorem complexStructMat_def (τ : ℍ) :
    complexStructMat τ = (1 / τ.im) • !![-τ.re, -(Complex.normSq τ); 1, τ.re] := by
  rw [complexStructMat]

@[simp] theorem complexStructMat_apply (τ : ℍ) (i j : Fin 2) :
    complexStructMat τ i j = (1 / τ.im) * !![-τ.re, -(Complex.normSq τ); 1, τ.re] i j := by
  rw [complexStructMat]; rfl

/-- The complex structure matrix `j_τ` satisfies `j_τ ^ 2 = -1`. -/
theorem complexStructMat_sq (τ : ℍ) : complexStructMat τ * complexStructMat τ = -1 := by
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [complexStructMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply] <;>
    field_simp [him] <;> ring

/-- The complex structure matrix `j_τ` has determinant `1`. -/
theorem det_complexStructMat (τ : ℍ) : (complexStructMat τ).det = 1 := by
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  simp [complexStructMat, Matrix.det_fin_two, Complex.normSq_apply]; field_simp [him]; ring

/-- Action of `j_τ` on `k` corresponds to multiplication by `i` on `z = k₀ + τ k₁`. -/
theorem complexCoord_complexStructMat (τ : ℍ) (k : Fin 2 → ℝ) :
    complexCoord τ (complexStructMat τ *ᵥ k) = Complex.I * complexCoord τ k := by
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  apply Complex.ext <;>
    simp [complexCoord, complexStructMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.normSq_apply] <;> field_simp [him]; ring

/-- Unimodular Galilean metric `η_{ij}` associated with `τ : ℍ`. -/
def unimodularMetric (τ : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / τ.im) • !![Complex.normSq τ, -τ.re; -τ.re, 1]

theorem unimodularMetric_def (τ : ℍ) :
    unimodularMetric τ = (1 / τ.im) • !![Complex.normSq τ, -τ.re; -τ.re, 1] := by
  rw [unimodularMetric]

@[simp] theorem unimodularMetric_apply (τ : ℍ) (i j : Fin 2) :
    unimodularMetric τ i j = (1 / τ.im) * !![Complex.normSq τ, -τ.re; -τ.re, 1] i j := by
  rw [unimodularMetric]; rfl

theorem unimodularMetric_isSymm (τ : ℍ) : (unimodularMetric τ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Inverse unimodular metric `η^{ij}` associated with `τ : ℍ`. -/
def invUnimodularMetric (τ : ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / τ.im) • !![1, τ.re; τ.re, Complex.normSq τ]

theorem invUnimodularMetric_def (τ : ℍ) :
    invUnimodularMetric τ = (1 / τ.im) • !![1, τ.re; τ.re, Complex.normSq τ] := by
  rw [invUnimodularMetric]

@[simp] theorem invUnimodularMetric_apply (τ : ℍ) (i j : Fin 2) :
    invUnimodularMetric τ i j = (1 / τ.im) * !![1, τ.re; τ.re, Complex.normSq τ] i j := by
  rw [invUnimodularMetric]; rfl

theorem invUnimodularMetric_isSymm (τ : ℍ) : (invUnimodularMetric τ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `unimodularMetric τ` and `invUnimodularMetric τ` are matrix inverses. -/
theorem unimodularMetric_mul_inv (τ : ℍ) : unimodularMetric τ * invUnimodularMetric τ = 1 := by
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [unimodularMetric, invUnimodularMetric, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.normSq_apply]
  · field_simp [him]; ring
  · ring
  · ring
  · field_simp [him]; ring

/-- Unimodularity `det(η(τ)) = 1` and `det(η^{-1}(τ)) = 1`. -/
theorem det_unimodularMetric (τ : ℍ) : (unimodularMetric τ).det = 1 := by
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  simp [unimodularMetric, Matrix.det_fin_two, Complex.normSq_apply]; field_simp [him]; ring

theorem det_invUnimodularMetric (τ : ℍ) : (invUnimodularMetric τ).det = 1 := by
  have him : τ.im ≠ 0 := τ.im_pos.ne'
  simp [invUnimodularMetric, Matrix.det_fin_two, Complex.normSq_apply]; field_simp [him]; ring

/-- Quadratic form identity `∑_{i,j} η^{ij} v_i v_j = η^{00} |v₀ + τ v₁|²`. -/
theorem invUnimodularMetric_quadForm (τ : ℍ) (v : Fin 2 → ℝ) :
    ∑ i : Fin 2, ∑ j : Fin 2, invUnimodularMetric τ i j * v i * v j =
      (1 / τ.im) * Complex.normSq ((v 0 : ℂ) + (τ : ℂ) * (v 1 : ℂ)) := by
  simp [invUnimodularMetric, Fin.sum_univ_two, Complex.normSq_apply]; ring

/-! ### Section 2: Smooth Band Projectors, Quantum Geometric Tensor, and Fubini–Study Pullback -/

/-- Smooth `2π`-periodic family of rank-one orthogonal Bloch projectors `P : ℝ² → Mat_n(ℂ)`. -/
def IsSmoothBandProjector (n : ℕ) (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ContDiff ℝ ⊤ P ∧ (∀ (k : Fin 2 → ℝ) (m₁ m₂ : ℤ),
    P (fun i ↦ k i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = P k) ∧
  (∀ k, P k ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ)

theorem isSmoothBandProjector_def (n : ℕ) (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) :
    IsSmoothBandProjector n P ↔ ContDiff ℝ ⊤ P ∧ (∀ (k : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      P (fun i ↦ k i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = P k) ∧
      (∀ k, P k ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) := by rw [IsSmoothBandProjector]

@[simp] theorem isSmoothBandProjector_iff (n : ℕ) (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) :
    IsSmoothBandProjector n P ↔ ContDiff ℝ ⊤ P ∧ (∀ (k : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      P (fun i ↦ k i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = P k) ∧
      (∀ k, P k ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) := by rw [IsSmoothBandProjector]

/-- Partial derivative `∂_i P(k)` of a matrix-valued map on `ℝ²`. -/
def projDeriv {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (i : Fin 2)
    (k : Fin 2 → ℝ) : Matrix (Fin n) (Fin n) ℂ := fderiv ℝ P k (Pi.single i 1)

theorem projDeriv_def {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (i : Fin 2)
    (k : Fin 2 → ℝ) : projDeriv P i k = fderiv ℝ P k (Pi.single i 1) := by rw [projDeriv]

@[simp] theorem projDeriv_apply {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (i : Fin 2)
    (k : Fin 2 → ℝ) : projDeriv P i k = fderiv ℝ P k (Pi.single i 1) := by rw [projDeriv]

/-- Directional partial derivative `∂_i f(k)` of a map into a normed `ℝ`-vector space. -/
def vecDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 2 → ℝ) → E) (i : Fin 2) (k : Fin 2 → ℝ) : E := fderiv ℝ f k (Pi.single i 1)

theorem vecDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 2 → ℝ) → E) (i : Fin 2) (k : Fin 2 → ℝ) :
    vecDeriv f i k = fderiv ℝ f k (Pi.single i 1) := by rw [vecDeriv]

@[simp] theorem vecDeriv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 2 → ℝ) → E) (i : Fin 2) (k : Fin 2 → ℝ) :
    vecDeriv f i k = fderiv ℝ f k (Pi.single i 1) := by rw [vecDeriv]

/-- Quantum geometric tensor `Q_{ij}(k) = Tr(P(k) ∂_i P(k) ∂_j P(k))`. -/
def quantumGeomTensor {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin 2) (k : Fin 2 → ℝ) : ℂ := (P k * projDeriv P i k * projDeriv P j k).trace

theorem quantumGeomTensor_def {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin 2) (k : Fin 2 → ℝ) :
    quantumGeomTensor P i j k = (P k * projDeriv P i k * projDeriv P j k).trace := by
  rw [quantumGeomTensor]

@[simp] theorem quantumGeomTensor_apply {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin 2) (k : Fin 2 → ℝ) :
    quantumGeomTensor P i j k = (P k * projDeriv P i k * projDeriv P j k).trace := by
  rw [quantumGeomTensor]

/-- Quantum metric `g_{ij}(k) = (1/2) Re Tr(∂_i P(k) ∂_j P(k))`. -/
def quantumMetric {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * (projDeriv P i k * projDeriv P j k).trace.re

theorem quantumMetric_def {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin 2 → ℝ) : quantumMetric P k =
      Matrix.of fun i j ↦ (1 / 2 : ℝ) * (projDeriv P i k * projDeriv P j k).trace.re := by
  rw [quantumMetric]

@[simp] theorem quantumMetric_apply {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin 2 → ℝ) (i j : Fin 2) :
    quantumMetric P k i j = (1 / 2 : ℝ) * (projDeriv P i k * projDeriv P j k).trace.re := by
  rw [quantumMetric]; rfl

/-- Berry curvature `F_{12}(k) = Tr(P(k) [∂_1 P(k), ∂_2 P(k)])`. -/
def berryCurvature {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin 2 → ℝ) : ℂ :=
  (P k * (projDeriv P 0 k * projDeriv P 1 k - projDeriv P 1 k * projDeriv P 0 k)).trace

theorem berryCurvature_def {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin 2 → ℝ) : berryCurvature P k =
      (P k * (projDeriv P 0 k * projDeriv P 1 k - projDeriv P 1 k * projDeriv P 0 k)).trace := by
  rw [berryCurvature]

@[simp] theorem berryCurvature_apply {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin 2 → ℝ) : berryCurvature P k =
      (P k * (projDeriv P 0 k * projDeriv P 1 k - projDeriv P 1 k * projDeriv P 0 k)).trace := by
  rw [berryCurvature]

/-- Pullback symplectic component `ω_{12}(k) = Re(-(i/2) F_{12}(k))`. -/
def berrySymplectic12 {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin 2 → ℝ) : ℝ := (-(Complex.I / 2) * berryCurvature P k).re

theorem berrySymplectic12_def {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin 2 → ℝ) :
    berrySymplectic12 P k = (-(Complex.I / 2) * berryCurvature P k).re := by rw [berrySymplectic12]

@[simp] theorem berrySymplectic12_apply {n : ℕ} (P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (k : Fin 2 → ℝ) :
    berrySymplectic12 P k = (-(Complex.I / 2) * berryCurvature P k).re := by rw [berrySymplectic12]

private lemma fderiv_pi_eval {ι E : Type*} {F' : ι → Type*}
    [(i : ι) → NormedAddCommGroup (F' i)] [(i : ι) → NormedSpace ℝ (F' i)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : E → (i : ι) → F' i} {k v : E}
    (hΦ : DifferentiableAt ℝ Φ k) (i : ι) :
    fderiv ℝ (fun x ↦ Φ x i) k v = fderiv ℝ Φ k v i := by
  have := DFunLike.congr_fun (fderiv_apply hΦ i) v
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using this

private lemma differentiableAt_matrix_iff {n : ℕ}
    {A : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ} :
    DifferentiableAt ℝ A k ↔ ∀ a b, DifferentiableAt ℝ (fun x ↦ A x a b) k :=
  ⟨fun h a b ↦ (differentiableAt_pi.mp ((differentiableAt_pi.mp h) a)) b,
   fun h ↦ differentiableAt_pi.2 fun a ↦ differentiableAt_pi.2 fun b ↦ h a b⟩

private lemma fderiv_matrix_entry {n : ℕ} {A : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k v : Fin 2 → ℝ} (hA : DifferentiableAt ℝ A k) (a b : Fin n) :
    fderiv ℝ A k v a b = fderiv ℝ (fun x ↦ A x a b) k v := by
  have h1 : fderiv ℝ (fun x ↦ A x a) k v = fderiv ℝ A k v a := fderiv_pi_eval hA a
  have h2 : fderiv ℝ (fun x ↦ A x a b) k v = fderiv ℝ (fun x ↦ A x a) k v b :=
    fderiv_pi_eval ((differentiableAt_pi.mp hA) a) b
  rw [h2, h1]

private lemma fderiv_matrix_mul {n : ℕ}
    {A B : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k v : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ A k) (hB : DifferentiableAt ℝ B k) :
    fderiv ℝ (fun x ↦ A x * B x) k v = fderiv ℝ A k v * B k + A k * fderiv ℝ B k v := by
  have hAe := differentiableAt_matrix_iff.mp hA
  have hBe := differentiableAt_matrix_iff.mp hB
  have hm : DifferentiableAt ℝ (fun x ↦ A x * B x) k := differentiableAt_matrix_iff.mpr fun a b ↦ by
    simpa [Matrix.mul_apply] using DifferentiableAt.fun_sum fun c _ ↦ (hAe a c).mul (hBe c b)
  ext a b
  have h1 := DFunLike.congr_fun (HasFDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦
    (hAe a c).hasFDerivAt.mul (hBe c b).hasFDerivAt).fderiv v
  have heq : (fun x ↦ (A x * B x) a b) = fun x ↦ ∑ c : Fin n, A x a c * B x c b := by
    funext x; simp [Matrix.mul_apply]
  rw [fderiv_matrix_entry hm a b, heq]
  have h1' : fderiv ℝ (fun x ↦ ∑ c : Fin n, A x a c * B x c b) k v =
      ∑ c : Fin n, (A k a c * fderiv ℝ (fun x ↦ B x c b) k v +
        B k c b * fderiv ℝ (fun x ↦ A x a c) k v) := by simpa using h1
  rw [h1']; simp [Matrix.add_apply, Matrix.mul_apply, fderiv_matrix_entry hA,
    fderiv_matrix_entry hB, Finset.sum_add_distrib, mul_comm, add_comm]

private lemma fderiv_matrix_mulVec {n : ℕ}
    {A : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {w : (Fin 2 → ℝ) → Fin n → ℂ}
    {k v : Fin 2 → ℝ} (hA : DifferentiableAt ℝ A k) (hw : DifferentiableAt ℝ w k) :
    fderiv ℝ (fun x ↦ A x *ᵥ w x) k v = fderiv ℝ A k v *ᵥ w k + A k *ᵥ fderiv ℝ w k v := by
  have hAe := differentiableAt_matrix_iff.mp hA
  have hwe := differentiableAt_pi.mp hw
  have hmv : DifferentiableAt ℝ (fun x ↦ A x *ᵥ w x) k := differentiableAt_pi.2 fun a ↦ by
    simpa [Matrix.mulVec, dotProduct] using DifferentiableAt.fun_sum fun c _ ↦ (hAe a c).mul (hwe c)
  ext a
  have h1 := DFunLike.congr_fun (HasFDerivAt.fun_sum fun c (_ : c ∈ Finset.univ) ↦
    (hAe a c).hasFDerivAt.mul (hwe c).hasFDerivAt).fderiv v
  have heq : (fun x ↦ (A x *ᵥ w x) a) = fun x ↦ ∑ c : Fin n, A x a c * w x c := by
    funext x; simp [Matrix.mulVec, dotProduct]
  rw [← fderiv_pi_eval hmv a, heq]
  have h1' : fderiv ℝ (fun x ↦ ∑ c : Fin n, A x a c * w x c) k v =
      ∑ c : Fin n, (A k a c * fderiv ℝ (fun x ↦ w x c) k v +
        w k c * fderiv ℝ (fun x ↦ A x a c) k v) := by simpa using h1
  rw [h1']; simp [Matrix.mulVec, dotProduct, fderiv_matrix_entry hA, fderiv_pi_eval hw,
    Finset.sum_add_distrib, mul_comm, add_comm]

private lemma projDeriv_star {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, IsStarProjection (P x)) (i : Fin 2) :
    star (projDeriv P i k) = projDeriv P i k := by
  let st : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := star, map_add' := star_add, map_smul' := fun r M ↦ by ext a b; simp,
      cont := continuous_pi fun a ↦ continuous_pi fun b ↦
        Complex.conjCLE.continuous.comp ((continuous_apply a).comp (continuous_apply b)) }
  have hst := DFunLike.congr_fun (st.hasFDerivAt.comp k hdiff.hasFDerivAt).fderiv (Pi.single i 1)
  have heq : (st ∘ P) = P := funext fun x ↦ (hP x).isSelfAdjoint.star_eq
  rw [heq] at hst; exact hst.symm

private lemma projDeriv_idem {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, IsStarProjection (P x)) (i : Fin 2) :
    projDeriv P i k * P k + P k * projDeriv P i k = projDeriv P i k := by
  have heq : (fun x ↦ P x * P x) = P := funext fun x ↦ (hP x).isIdempotentElem
  have h := DFunLike.congr_fun (congrArg (fun f ↦ fderiv ℝ f k) heq) (Pi.single i 1)
  rwa [fderiv_matrix_mul hdiff hdiff] at h

private lemma proj_mul_projDeriv_mul_proj {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k) (hP : ∀ x, IsStarProjection (P x)) (i : Fin 2) :
    P k * projDeriv P i k * P k = 0 := by
  have h2 := congrArg (fun M ↦ P k * M * P k) (projDeriv_idem hdiff hP i)
  rw [mul_add, add_mul, Matrix.mul_assoc, Matrix.mul_assoc, (hP k).isIdempotentElem,
    ← Matrix.mul_assoc (P k) (P k), (hP k).isIdempotentElem, ← Matrix.mul_assoc] at h2
  exact add_eq_left.mp h2

private lemma one_sub_proj_mul_projDeriv {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k) (hP : ∀ x, IsStarProjection (P x)) (i : Fin 2) :
    (1 - P k) * projDeriv P i k = projDeriv P i k * P k := by
  rw [sub_mul, one_mul]
  calc projDeriv P i k - P k * projDeriv P i k
      = (projDeriv P i k * P k + P k * projDeriv P i k) - P k * projDeriv P i k := by
        rw [projDeriv_idem hdiff hP i]
    _ = projDeriv P i k * P k := add_sub_cancel_right _ _

/-- Hermitian symmetry `star (Q_{ij}(k)) = Q_{ji}(k)` of the quantum geometric tensor. -/
theorem conj_quantumGeomTensor {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) (i j : Fin 2) :
    star (quantumGeomTensor P i j k) = quantumGeomTensor P j i k := by
  have hs (x) : IsStarProjection (P x) := (TauCeti.mem_hermitianProjectorLocus.mp (hP x)).1
  rw [quantumGeomTensor_apply, quantumGeomTensor_apply, ← Matrix.trace_conjTranspose,
    ← star_eq_conjTranspose, star_mul, star_mul, projDeriv_star hdiff hs j,
    projDeriv_star hdiff hs i, (hs k).isSelfAdjoint.star_eq,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm (projDeriv P j k * projDeriv P i k),
    ← Matrix.mul_assoc]

/-- Real part of the quantum geometric tensor equals the quantum metric:
`Re Q_{ij}(k) = g_{ij}(k)`. -/
theorem quantumGeomTensor_re_eq_quantumMetric {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) (i j : Fin 2) :
    (quantumGeomTensor P i j k).re = quantumMetric P k i j := by
  have hs (x) : IsStarProjection (P x) := (TauCeti.mem_hermitianProjectorLocus.mp (hP x)).1
  have htr : (projDeriv P i k * projDeriv P j k).trace =
      quantumGeomTensor P j i k + quantumGeomTensor P i j k := by
    calc (projDeriv P i k * projDeriv P j k).trace
        = ((projDeriv P i k * P k + P k * projDeriv P i k) * projDeriv P j k).trace := by
          rw [projDeriv_idem hdiff hs i]
      _ = (projDeriv P i k * (P k * projDeriv P j k)).trace +
            (P k * projDeriv P i k * projDeriv P j k).trace := by
          rw [add_mul, Matrix.trace_add, Matrix.mul_assoc (projDeriv P i k)]
      _ = quantumGeomTensor P j i k + quantumGeomTensor P i j k := by
          rw [Matrix.trace_mul_comm (projDeriv P i k),
            quantumGeomTensor_apply, quantumGeomTensor_apply]
  have hre : (projDeriv P i k * projDeriv P j k).trace.re = 2 * (quantumGeomTensor P i j k).re := by
    rw [htr, Complex.add_re, ← conj_quantumGeomTensor hdiff hP i j, Complex.star_def,
      Complex.conj_re]; ring
  rw [quantumMetric_apply, hre]; ring

/-- Symmetry of the quantum metric `g(k)`. -/
theorem quantumMetric_isSymm {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) :
    (quantumMetric P k).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, ← quantumGeomTensor_re_eq_quantumMetric hdiff hP j i,
    ← quantumGeomTensor_re_eq_quantumMetric hdiff hP i j, ← conj_quantumGeomTensor hdiff hP i j,
    Complex.star_def, Complex.conj_re]

/-- Berry curvature is purely imaginary: `F_{12}(k) = 2i Im Q_{12}(k)`. -/
theorem berryCurvature_eq_two_mul_I_mul_im {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) :
    berryCurvature P k = 2 * Complex.I * ((quantumGeomTensor P 0 1 k).im : ℂ) := by
  have hF : berryCurvature P k = quantumGeomTensor P 0 1 k - quantumGeomTensor P 1 0 k := by
    simp [berryCurvature_apply, mul_sub, Matrix.mul_assoc]
  rw [hF, ← conj_quantumGeomTensor hdiff hP 0 1, Complex.star_def, Complex.sub_conj]
  push_cast; ring

/-- The pullback symplectic component equals `Im Q_{12}(k)`. -/
theorem berrySymplectic12_eq_quantumGeomTensor_im {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) :
    berrySymplectic12 P k = (quantumGeomTensor P 0 1 k).im := by
  rw [berrySymplectic12_apply, berryCurvature_eq_two_mul_I_mul_im hdiff hP]
  simp [Complex.mul_re]

private lemma fsHinner_eq_dotProduct_star {n : ℕ} (u v : Fin n → ℂ) :
    TauCeti.fsHinner u v = star v ⬝ᵥ u := by
  rw [TauCeti.fsHinner_def, dotProduct]; exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]

private lemma fsHinner_self_ne_zero {n : ℕ} {v : Fin n → ℂ} (hv : v ≠ 0) :
    TauCeti.fsHinner v v ≠ 0 := by
  rw [TauCeti.fsHinner_self_eq_sum_norm_sq, Complex.ofReal_ne_zero]
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
  exact (Finset.sum_pos' (fun j _ ↦ sq_nonneg ‖v j‖)
    ⟨a, Finset.mem_univ a, sq_pos_of_pos (norm_pos_iff.mpr ha)⟩).ne'

private lemma differentiableAt_rankOneHermitianProjector {n : ℕ}
    {v : (Fin 2 → ℝ) → Fin n → ℂ} {k : Fin 2 → ℝ}
    (hv_diff : DifferentiableAt ℝ v k) (hv_ne : v k ≠ 0) :
    DifferentiableAt ℝ (fun k' ↦ TauCeti.rankOneHermitianProjector (v k')) k := by
  have hv_comp (a : Fin n) : DifferentiableAt ℝ (fun k' ↦ v k' a) k :=
    (differentiableAt_pi.mp hv_diff) a
  have hden : DifferentiableAt ℝ (fun k' ↦ TauCeti.fsHinner (v k') (v k')) k := by
    have heq : (fun k' ↦ TauCeti.fsHinner (v k') (v k')) =
        fun k' ↦ ∑ a : Fin n, v k' a * star (v k' a) := funext fun k' ↦ TauCeti.fsHinner_def _ _
    rw [heq]; exact DifferentiableAt.fun_sum fun a _ ↦
      (hv_comp a).mul (Complex.conjCLE.differentiableAt.comp k (hv_comp a))
  have hinv : DifferentiableAt ℝ (fun k' ↦ (TauCeti.fsHinner (v k') (v k'))⁻¹) k :=
    ((hasDerivAt_inv (fsHinner_self_ne_zero hv_ne)).comp_hasFDerivAt k
      hden.hasFDerivAt).differentiableAt
  rw [differentiableAt_matrix_iff]; intro a b
  have heq : (fun k' ↦ TauCeti.rankOneHermitianProjector (v k') a b) =
      fun k' ↦ (v k' a * star (v k' b)) * (TauCeti.fsHinner (v k') (v k'))⁻¹ := by
    funext k'
    rw [TauCeti.rankOneHermitianProjector_apply, fsHinner_eq_dotProduct_star, div_eq_mul_inv]
  rw [heq]; exact ((hv_comp a).mul (Complex.conjCLE.differentiableAt.comp k (hv_comp b))).mul hinv

/-- A smooth nowhere-vanishing Bloch lift periodic up to nonzero phase induces a smooth
band projector `P(k) = rankOneHermitianProjector (v(k))`. -/
theorem rankOneHermitianProjector_isSmoothBandProjector {n : ℕ}
    {v : (Fin 2 → ℝ) → Fin n → ℂ} (hv_smooth : ContDiff ℝ ⊤ v) (hv_ne : ∀ k, v k ≠ 0)
    (hv_per : ∀ (k : Fin 2 → ℝ) (m₁ m₂ : ℤ),
      ∃ c : ℂ, c ≠ 0 ∧
        v (fun i ↦ k i + 2 * Real.pi * if i = 0 then (m₁ : ℝ) else (m₂ : ℝ)) = c • v k) :
    IsSmoothBandProjector n (fun k ↦ TauCeti.rankOneHermitianProjector (v k)) := by
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ ⊤ (fun k a b ↦ TauCeti.rankOneHermitianProjector (v k) a b)
    rw [contDiff_pi]; intro a; rw [contDiff_pi]; intro b
    have hcomp (j : Fin n) : ContDiff ℝ ⊤ (fun k ↦ v k j) :=
      (contDiff_apply ℝ (fun _ ↦ ℂ) j).comp hv_smooth
    have hden : ContDiff ℝ ⊤ (fun k ↦ TauCeti.fsHinner (v k) (v k)) := by
      have heq : (fun k ↦ TauCeti.fsHinner (v k) (v k)) =
          fun k ↦ ∑ j : Fin n, v k j * star (v k j) := funext fun k ↦ TauCeti.fsHinner_def _ _
      rw [heq]; exact ContDiff.sum fun j _ ↦ (hcomp j).mul (Complex.conjCLE.contDiff.comp (hcomp j))
    have heq : (fun k ↦ TauCeti.rankOneHermitianProjector (v k) a b) =
        fun k ↦ (v k a * star (v k b)) * (TauCeti.fsHinner (v k) (v k))⁻¹ := by
      funext k'
      rw [TauCeti.rankOneHermitianProjector_apply, fsHinner_eq_dotProduct_star, div_eq_mul_inv]
    rw [heq]; exact ((hcomp a).mul (Complex.conjCLE.contDiff.comp (hcomp b))).mul
      (hden.inv fun k ↦ fsHinner_self_ne_zero (hv_ne k))
  · intro k m₁ m₂; obtain ⟨c, hc, hvc⟩ := hv_per k m₁ m₂
    dsimp only; rw [hvc, TauCeti.rankOneHermitianProjector_smul hc]
  · intro k; refine TauCeti.rankOneHermitianProjector_mem_hermitianProjectorLocus ?_
    rw [← fsHinner_eq_dotProduct_star]; exact fsHinner_self_ne_zero (hv_ne k)

/-- Quantum geometric tensor of a rank-one Bloch lift `v(k)` via `TauCeti.fsHinner`. -/
theorem quantumGeomTensor_rankOne {n : ℕ} {v : (Fin 2 → ℝ) → Fin n → ℂ} {k : Fin 2 → ℝ}
    (hv_diff : DifferentiableAt ℝ v k) (hv_ne : v k ≠ 0) (i j : Fin 2) :
    quantumGeomTensor (fun k' ↦ TauCeti.rankOneHermitianProjector (v k')) i j k =
      TauCeti.fsHinner (vecDeriv v j k) (vecDeriv v i k) / TauCeti.fsHinner (v k) (v k) -
        (TauCeti.fsHinner (vecDeriv v j k) (v k) *
          TauCeti.fsHinner (v k) (vecDeriv v i k)) /
          (TauCeti.fsHinner (v k) (v k)) ^ 2 := by
  let P := fun k' ↦ TauCeti.rankOneHermitianProjector (v k')
  let r : ℂ := TauCeti.fsHinner (v k) (v k)
  have hr0 : r ≠ 0 := fsHinner_self_ne_zero hv_ne
  have hP_diff : DifferentiableAt ℝ P k := differentiableAt_rankOneHermitianProjector hv_diff hv_ne
  have hs (x) : IsStarProjection (P x) := TauCeti.isStarProjection_rankOneHermitianProjector (v x)
  have hr_eq : star (v k) ⬝ᵥ v k = r := (fsHinner_eq_dotProduct_star (v k) (v k)).symm
  have hmulVec_self (m : Fin 2) :
      projDeriv P m k *ᵥ v k + P k *ᵥ vecDeriv v m k = vecDeriv v m k := by
    have heq : (fun x ↦ P x *ᵥ v x) = v := funext fun x ↦ by
      by_cases hx : v x = 0
      · simp [P, hx]
      · exact TauCeti.rankOneHermitianProjector_mulVec_self
          (by rw [← fsHinner_eq_dotProduct_star]; exact fsHinner_self_ne_zero hx)
    have h := DFunLike.congr_fun (congrArg (fun f ↦ fderiv ℝ f k) heq) (Pi.single m 1)
    rwa [fderiv_matrix_mulVec hP_diff hv_diff] at h
  let w (m : Fin 2) : Fin n → ℂ := vecDeriv v m k - P k *ᵥ vecDeriv v m k
  have hdp (m : Fin 2) : projDeriv P m k *ᵥ v k = w m := eq_sub_of_add_eq (hmulVec_self m)
  have hdPP (m : Fin 2) : projDeriv P m k * P k = r⁻¹ • vecMulVec (w m) (star (v k)) := by
    have hPm : P k = r⁻¹ • vecMulVec (v k) (star (v k)) := by
      change TauCeti.rankOneHermitianProjector (v k) = _
      rw [TauCeti.rankOneHermitianProjector_def, hr_eq]
    rw [hPm, Matrix.mul_smul, ← hdp m]; ext a b
    simp [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, mul_assoc, Finset.sum_mul]
  have hPdP (m : Fin 2) : P k * projDeriv P m k = r⁻¹ • vecMulVec (v k) (star (w m)) := by
    have hr_star : star r⁻¹ = r⁻¹ := by
      have hsr : star r = r := by rw [← hr_eq]; simp [dotProduct, mul_comm]
      rw [star_inv₀, hsr]
    calc P k * projDeriv P m k = star (projDeriv P m k * P k) := by
          rw [star_mul, (hs k).isSelfAdjoint.star_eq, projDeriv_star hP_diff hs m]
      _ = r⁻¹ • vecMulVec (v k) (star (w m)) := by
          rw [hdPP m]; ext a b; simp [hr_star, vecMulVec_apply, mul_comm]
  have hidem : (P k * projDeriv P i k) * projDeriv P j k =
      (P k * projDeriv P i k) * (projDeriv P j k * P k) := by
    calc (P k * projDeriv P i k) * projDeriv P j k
        = (P k * projDeriv P i k * (1 - P k)) * projDeriv P j k := by
          rw [mul_sub, mul_one, proj_mul_projDeriv_mul_proj hP_diff hs i, sub_zero]
      _ = (P k * projDeriv P i k) * (projDeriv P j k * P k) := by
          rw [Matrix.mul_assoc (P k * projDeriv P i k), one_sub_proj_mul_projDeriv hP_diff hs j]
  have htr : quantumGeomTensor P i j k = r⁻¹ * (star (w i) ⬝ᵥ w j) := by
    rw [quantumGeomTensor_apply, hidem, hPdP i, hdPP j, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have htr_vv : (vecMulVec (v k) (star (w i)) * vecMulVec (w j) (star (v k))).trace =
        r * (star (w i) ⬝ᵥ w j) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct]
      calc ∑ a : Fin n, ∑ c : Fin n, v k a * star (w i c) * (w j c * star (v k a))
          = (∑ a : Fin n, star (v k a) * v k a) * (∑ c : Fin n, star (w i c) * w j c) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
        _ = r * ∑ c : Fin n, star (w i c) * w j c := by rw [← hr_eq]; rfl
    rw [htr_vv]; field_simp [hr0]
  have hww : star (w i) ⬝ᵥ w j =
      TauCeti.fsHinner (vecDeriv v j k) (vecDeriv v i k) -
        TauCeti.fsHinner (vecDeriv v j k) (v k) * TauCeti.fsHinner (v k) (vecDeriv v i k) / r := by
    have hw_sub (m : Fin 2) : w m =
        vecDeriv v m k - (TauCeti.fsHinner (vecDeriv v m k) (v k) / r) • v k := by
      simp only [w, P, TauCeti.rankOneHermitianProjector_mulVec, hr_eq, fsHinner_eq_dotProduct_star]
    rw [hw_sub i, hw_sub j]
    have hdot (x y : Fin n → ℂ) : star x ⬝ᵥ y = TauCeti.fsHinner y x :=
      (fsHinner_eq_dotProduct_star y x).symm
    simp only [dotProduct_sub, sub_dotProduct, star_sub, star_smul, smul_dotProduct,
      dotProduct_smul, hdot, smul_eq_mul]
    have hconj : star (TauCeti.fsHinner (vecDeriv v i k) (v k) / r) =
        TauCeti.fsHinner (v k) (vecDeriv v i k) / r := by
      have hsr : star r = r := by rw [← hr_eq]; simp [dotProduct, mul_comm]
      rw [star_div₀, hsr, Complex.star_def, TauCeti.conj_fsHinner]
    rw [hconj]; field_simp [hr0]; ring
  change quantumGeomTensor P i j k = _
  rw [htr, hww]
  change r⁻¹ * _ = _ / r - _ / r ^ 2
  rw [div_sub_div _ _ hr0 (pow_ne_zero 2 hr0), div_eq_mul_inv]
  field_simp [hr0]

private lemma affineChart_zero_helper {d : ℕ} {z : (Fin 2 → ℝ) → Fin d → ℂ} {k : Fin 2 → ℝ}
    (hz : DifferentiableAt ℝ z k) :
    let v : (Fin 2 → ℝ) → Fin (d + 1) → ℂ := fun k' ↦ Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (z k')
    DifferentiableAt ℝ v k ∧
    (∀ m : Fin 2, vecDeriv v m k 0 = 0) ∧
    (∀ (m : Fin 2) (r : Fin d), vecDeriv v m k r.succ = vecDeriv z m k r) := by
  intro v
  have hv_diff : DifferentiableAt ℝ v k := differentiableAt_pi.2 fun a ↦ by
    induction a using Fin.cases with
    | zero => simp [v]
    | succ r => simpa [v] using (differentiableAt_pi.mp hz) r
  refine ⟨hv_diff, fun m ↦ ?_, fun m r ↦ ?_⟩
  · have h0 : (fun k' ↦ v k' 0) = fun _ ↦ (1 : ℂ) := by funext k'; simp [v]
    rw [vecDeriv_apply, ← fderiv_pi_eval hv_diff 0, h0, fderiv_const_apply]; rfl
  · have hs : (fun k' ↦ v k' r.succ) = fun k' ↦ z k' r := by funext k'; simp [v]
    rw [vecDeriv_apply, vecDeriv_apply, ← fderiv_pi_eval hv_diff r.succ, ← fderiv_pi_eval hz r, hs]

private lemma quantumGeomTensor_affineChart_zero {d : ℕ} {z : (Fin 2 → ℝ) → Fin d → ℂ}
    {k : Fin 2 → ℝ} (hz : DifferentiableAt ℝ z k) (i j : Fin 2) :
    quantumGeomTensor
      (fun k' ↦ Projectivization.hermitianProjector
        ((affineChart (K := ℂ) (0 : Fin (d + 1))).symm (z k'))) i j k =
      (1 / 2 : ℂ) * star (TauCeti.fsHerm (z k) (vecDeriv z i k) (vecDeriv z j k)) := by
  let v := fun k' ↦ Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (z k')
  have hP_eq :
      (fun k' ↦ Projectivization.hermitianProjector
        ((affineChart (K := ℂ) (0 : Fin (d + 1))).symm (z k'))) =
        fun k' ↦ TauCeti.rankOneHermitianProjector (v k') := by
    funext k'; rw [affineChart_symm_apply, Projectivization.hermitianProjector_mk]
  obtain ⟨hv_diff, hdv_zero, hdv_succ⟩ := affineChart_zero_helper hz
  have hvv : TauCeti.fsHinner (v k) (v k) = (TauCeti.fsR2 (z k) : ℂ) := by
    rw [TauCeti.fsHinner_self_eq_sum_norm_sq, Fin.sum_univ_succ, TauCeti.fsR2_def]; simp [v]
  have hdvdv : TauCeti.fsHinner (vecDeriv v j k) (vecDeriv v i k) =
      TauCeti.fsHinner (vecDeriv z j k) (vecDeriv z i k) := by
    rw [TauCeti.fsHinner_def, Fin.sum_univ_succ, TauCeti.fsHinner_def]
    have h0a : vecDeriv v j k 0 = 0 := hdv_zero j
    have h0b : vecDeriv v i k 0 = 0 := hdv_zero i
    have hsa (r : Fin d) : vecDeriv v j k r.succ = vecDeriv z j k r := hdv_succ j r
    have hsb (r : Fin d) : vecDeriv v i k r.succ = vecDeriv z i k r := hdv_succ i r
    simp only [h0a, h0b, zero_mul, zero_add, hsa, hsb]
  have hdvv : TauCeti.fsHinner (vecDeriv v j k) (v k) =
      TauCeti.fsHinner (vecDeriv z j k) (z k) := by
    rw [TauCeti.fsHinner_def, Fin.sum_univ_succ, TauCeti.fsHinner_def]
    have h0 : vecDeriv v j k 0 = 0 := hdv_zero j
    have hs (r : Fin d) : vecDeriv v j k r.succ = vecDeriv z j k r := hdv_succ j r
    have hvs (r : Fin d) : v k r.succ = z k r := by simp [v]
    simp only [h0, zero_mul, zero_add, hs, hvs]
  have hvdv : TauCeti.fsHinner (v k) (vecDeriv v i k) =
      TauCeti.fsHinner (z k) (vecDeriv z i k) := by
    rw [TauCeti.fsHinner_def, Fin.sum_univ_succ, TauCeti.fsHinner_def]
    have h0 : vecDeriv v i k 0 = 0 := hdv_zero i
    have hs (r : Fin d) : vecDeriv v i k r.succ = vecDeriv z i k r := hdv_succ i r
    have hvs (r : Fin d) : v k r.succ = z k r := by simp [v]
    simp only [h0, map_zero, mul_zero, zero_add, hs, hvs]
  rw [hP_eq, quantumGeomTensor_rankOne hv_diff (Fin.insertNth_one_ne_zero 0 (z k)) i j, hvv, hdvdv,
    hdvv, hvdv, Complex.star_def, TauCeti.conj_fsHerm, TauCeti.fsHerm_def]; ring

private lemma differentiableAt_hermitianProjector_affineChart_zero {d : ℕ}
    {z : (Fin 2 → ℝ) → Fin d → ℂ} {k : Fin 2 → ℝ} (hz : DifferentiableAt ℝ z k) :
    DifferentiableAt ℝ
      (fun k' ↦ Projectivization.hermitianProjector
        ((affineChart (K := ℂ) (0 : Fin (d + 1))).symm (z k'))) k := by
  have hP_eq :
      (fun k' ↦ Projectivization.hermitianProjector
        ((affineChart (K := ℂ) (0 : Fin (d + 1))).symm (z k'))) =
        fun k' ↦ TauCeti.rankOneHermitianProjector (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (z k')) := by
    funext k'; rw [affineChart_symm_apply, Projectivization.hermitianProjector_mk]
  rw [hP_eq]
  exact differentiableAt_rankOneHermitianProjector (affineChart_zero_helper hz).1
    (Fin.insertNth_one_ne_zero 0 (z k))

/-- In the `0`-th affine chart of `ℙ ℂ (Fin (d + 1) → ℂ)`, the quantum metric is
`(1 / 2)` times the Fubini–Study metric `TauCeti.fsMetric`. -/
theorem quantumMetric_affineChart_zero_eq_fsMetric {d : ℕ} {z : (Fin 2 → ℝ) → Fin d → ℂ}
    {k : Fin 2 → ℝ} (hz : DifferentiableAt ℝ z k) (i j : Fin 2) :
    quantumMetric
      (fun k' ↦ Projectivization.hermitianProjector
        ((affineChart (K := ℂ) (0 : Fin (d + 1))).symm (z k'))) k i j =
      (1 / 2 : ℝ) * TauCeti.fsMetric (z k) (vecDeriv z i k) (vecDeriv z j k) := by
  have hdiff := differentiableAt_hermitianProjector_affineChart_zero hz
  have hP (k') := Projectivization.hermitianProjector_mem_hermitianProjectorLocus
    ((affineChart (K := ℂ) (0 : Fin (d + 1))).symm (z k'))
  rw [← quantumGeomTensor_re_eq_quantumMetric hdiff hP i j,
    quantumGeomTensor_affineChart_zero hz i j, TauCeti.fsMetric_def]; simp

/-- In the `0`-th affine chart of `ℙ ℂ (Fin (d + 1) → ℂ)`, the Berry symplectic form is
`(1 / 2)` times the pullback of `TauCeti.fubiniStudyKahlerForm`. -/
theorem berrySymplectic12_affineChart_zero_eq_fubiniStudyKahlerForm {d : ℕ}
    {z : (Fin 2 → ℝ) → Fin d → ℂ} {k : Fin 2 → ℝ} (hz : DifferentiableAt ℝ z k) :
    berrySymplectic12
      (fun k' ↦ Projectivization.hermitianProjector
        ((affineChart (K := ℂ) (0 : Fin (d + 1))).symm (z k'))) k =
      (1 / 2 : ℝ) * (TauCeti.SmoothForm.mpullback (affineChart (K := ℂ) (0 : Fin (d + 1))).symm
        (TauCeti.contMDiff_affineChart_symm_real 0 ∞)
        (TauCeti.fubiniStudyKahlerForm d)).eval₂ (z k)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (z k)).symm (vecDeriv z 0 k))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (z k)).symm (vecDeriv z 1 k)) := by
  have hdiff := differentiableAt_hermitianProjector_affineChart_zero hz
  have hP (k') := Projectivization.hermitianProjector_mem_hermitianProjectorLocus
    ((affineChart (K := ℂ) (0 : Fin (d + 1))).symm (z k'))
  rw [berrySymplectic12_eq_quantumGeomTensor_im hdiff hP,
    quantumGeomTensor_affineChart_zero hz 0 1,
    TauCeti.mpullback_affineChart_symm_zero_fubiniStudyKahlerForm_eval₂,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp

/-! ### Section 3: Roy's Inequality -/

private lemma quantumGeomTensor_eq_sum_entry_mul_star {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) (i j : Fin 2) :
    quantumGeomTensor P i j k =
      ∑ p : Fin n × Fin n,
        (P k * projDeriv P i k) p.1 p.2 * star ((P k * projDeriv P j k) p.1 p.2) := by
  have hs (x) : IsStarProjection (P x) := (TauCeti.mem_hermitianProjectorLocus.mp (hP x)).1
  have hid : P k * projDeriv P i k * projDeriv P j k =
      (P k * projDeriv P i k) * star (P k * projDeriv P j k) := by
    calc P k * projDeriv P i k * projDeriv P j k
        = (P k * projDeriv P i k * (1 - P k)) * projDeriv P j k := by
          rw [mul_sub, mul_one, proj_mul_projDeriv_mul_proj hdiff hs i, sub_zero]
      _ = (P k * projDeriv P i k) * (projDeriv P j k * P k) := by
          rw [Matrix.mul_assoc (P k * projDeriv P i k), one_sub_proj_mul_projDeriv hdiff hs j]
      _ = (P k * projDeriv P i k) * star (P k * projDeriv P j k) := by
          rw [star_mul, (hs k).isSelfAdjoint.star_eq, projDeriv_star hdiff hs j]
  rw [quantumGeomTensor_apply, hid, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply, Fintype.sum_prod_type]

private lemma quantumMetric_entry_sums {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) :
    let u := fun p : Fin n × Fin n ↦ (P k * projDeriv P 0 k) p.1 p.2
    let w := fun p : Fin n × Fin n ↦ (P k * projDeriv P 1 k) p.1 p.2
    quantumMetric P k 0 0 = ∑ p, Complex.normSq (u p) ∧
    quantumMetric P k 1 1 = ∑ p, Complex.normSq (w p) ∧
    quantumMetric P k 0 1 = ∑ p, (u p * star (w p)).re ∧
    quantumMetric P k 1 0 = quantumMetric P k 0 1 := by
  intro u w
  have hdiag (m : Fin 2) : quantumMetric P k m m =
      ∑ p : Fin n × Fin n, Complex.normSq ((P k * projDeriv P m k) p.1 p.2) := by
    rw [← quantumGeomTensor_re_eq_quantumMetric hdiff hP m m,
      quantumGeomTensor_eq_sum_entry_mul_star hdiff hP m m, Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  refine ⟨hdiag 0, hdiag 1, ?_, ?_⟩
  · rw [← quantumGeomTensor_re_eq_quantumMetric hdiff hP 0 1,
      quantumGeomTensor_eq_sum_entry_mul_star hdiff hP 0 1, Complex.re_sum]
  · simpa [Matrix.transpose_apply] using congrFun (congrFun (quantumMetric_isSymm hdiff hP) 0) 1

private lemma lagrange_normSq_identity {ι : Type*} [Fintype ι] (u w : ι → ℂ) :
    ∑ p : ι, ∑ q : ι, Complex.normSq (u p * w q - u q * w p) =
      2 * ((∑ p : ι, Complex.normSq (u p)) * (∑ q : ι, Complex.normSq (w q)) -
        Complex.normSq (∑ p : ι, u p * star (w p))) := by
  have h1 (p q : ι) : Complex.normSq (u p * w q - u q * w p) =
      Complex.normSq (u p) * Complex.normSq (w q) + Complex.normSq (u q) * Complex.normSq (w p) -
        2 * ((u p * star (w p)) * star (u q * star (w q))).re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hre : ∑ p : ι, ∑ q : ι, ((u p * star (w p)) * star (u q * star (w q))).re =
      Complex.normSq (∑ p : ι, u p * star (w p)) := by
    rw [Complex.normSq_apply]
    simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_neg_distrib]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hswap : ∑ x : ι, (∑ i : ι, Complex.normSq (u i)) * Complex.normSq (w x) =
      (∑ i : ι, Complex.normSq (u i)) * ∑ x : ι, Complex.normSq (w x) := by rw [Finset.mul_sum]
  rw [hre, hswap]; ring

/-- Positive semidefiniteness of the quantum metric `g(k)`. -/
theorem quantumMetric_posSemidef {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) (v : Fin 2 → ℝ) :
    0 ≤ v ⬝ᵥ (quantumMetric P k *ᵥ v) := by
  obtain ⟨hQ00, hQ11, hQ01, h10⟩ := quantumMetric_entry_sums hdiff hP
  have hid : v ⬝ᵥ (quantumMetric P k *ᵥ v) =
      ∑ p : Fin n × Fin n, Complex.normSq
        ((v 0 : ℂ) * (P k * projDeriv P 0 k) p.1 p.2 +
         (v 1 : ℂ) * (P k * projDeriv P 1 k) p.1 p.2) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]
    rw [hQ00, hQ11, hQ01]
    simp only [mul_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun (p : Fin n × Fin n) _ ↦ ?_
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  rw [hid]; exact Finset.sum_nonneg fun p _ ↦ Complex.normSq_nonneg _

private lemma det_quantumMetric_sub_sq_berrySymplectic12 {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) :
    (quantumMetric P k).det - berrySymplectic12 P k ^ 2 =
      (1 / 2 : ℝ) * ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        Complex.normSq ((P k * projDeriv P 0 k) p.1 p.2 * (P k * projDeriv P 1 k) q.1 q.2 -
          (P k * projDeriv P 0 k) q.1 q.2 * (P k * projDeriv P 1 k) p.1 p.2) := by
  obtain ⟨hQ00, hQ11, _, h10⟩ := quantumMetric_entry_sums hdiff hP
  have hQ01 := quantumGeomTensor_eq_sum_entry_mul_star hdiff hP 0 1
  have hg01 : quantumMetric P k 0 1 = (quantumGeomTensor P 0 1 k).re :=
    (quantumGeomTensor_re_eq_quantumMetric hdiff hP 0 1).symm
  have hw12 : berrySymplectic12 P k = (quantumGeomTensor P 0 1 k).im :=
    berrySymplectic12_eq_quantumGeomTensor_im hdiff hP
  rw [Matrix.det_fin_two, h10, hg01, hw12, hQ00, hQ11, lagrange_normSq_identity, ← hQ01,
    Complex.normSq_apply]; ring

private lemma norm_berryCurvature_half_eq_abs {n : ℕ}
    {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {k : Fin 2 → ℝ}
    (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) :
    ‖berryCurvature P k‖ / 2 = |berrySymplectic12 P k| := by
  rw [berrySymplectic12_eq_quantumGeomTensor_im hdiff hP,
    berryCurvature_eq_two_mul_I_mul_im hdiff hP, norm_mul, norm_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]; ring

theorem quantumMetric_det_nonneg {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) :
    0 ≤ (quantumMetric P k).det := by
  have h := det_quantumMetric_sub_sq_berrySymplectic12 hdiff hP
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      Complex.normSq ((P k * projDeriv P 0 k) p.1 p.2 * (P k * projDeriv P 1 k) q.1 q.2 -
        (P k * projDeriv P 0 k) q.1 q.2 * (P k * projDeriv P 1 k) p.1 p.2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
  linarith [sq_nonneg (berrySymplectic12 P k)]

/-- **Roy's inequality** on the Berry symplectic form: `|ω_{12}(k)| ≤ √(det g(k))`. -/
theorem roys_inequality_symplectic {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) :
    |berrySymplectic12 P k| ≤ Real.sqrt (quantumMetric P k).det := by
  have h := det_quantumMetric_sub_sq_berrySymplectic12 hdiff hP
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      Complex.normSq ((P k * projDeriv P 0 k) p.1 p.2 * (P k * projDeriv P 1 k) q.1 q.2 -
        (P k * projDeriv P 0 k) q.1 q.2 * (P k * projDeriv P 1 k) p.1 p.2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)

/-- **Roy's inequality** (`roy:14`): `|F_{12}(k)| / 2 ≤ √(det g(k))`. -/
theorem roys_inequality {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) :
    ‖berryCurvature P k‖ / 2 ≤ Real.sqrt (quantumMetric P k).det := by
  rw [norm_berryCurvature_half_eq_abs hdiff hP]; exact roys_inequality_symplectic hdiff hP

/-- Equality in Roy's inequality holds iff `P ∂_0 P` and `P ∂_1 P` are `ℂ`-linearly
dependent. -/
theorem roys_inequality_eq_iff {n : ℕ} {P : (Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {k : Fin 2 → ℝ} (hdiff : DifferentiableAt ℝ P k)
    (hP : ∀ x, P x ∈ TauCeti.hermitianProjectorLocus (Fin n) ℂ) :
    ‖berryCurvature P k‖ / 2 = Real.sqrt (quantumMetric P k).det ↔
      ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
        a • (P k * projDeriv P 0 k) + b • (P k * projDeriv P 1 k) = 0 := by
  rw [norm_berryCurvature_half_eq_abs hdiff hP]
  let u := fun p : Fin n × Fin n ↦ (P k * projDeriv P 0 k) p.1 p.2
  let w := fun p : Fin n × Fin n ↦ (P k * projDeriv P 1 k) p.1 p.2
  have hsq_eq : |berrySymplectic12 P k| = Real.sqrt (quantumMetric P k).det ↔
      (quantumMetric P k).det - berrySymplectic12 P k ^ 2 = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hs := congrArg (· ^ 2) h
      rw [sq_abs, Real.sq_sqrt (quantumMetric_det_nonneg hdiff hP)] at hs; linarith
    · rw [show (quantumMetric P k).det = berrySymplectic12 P k ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rw [hsq_eq, det_quantumMetric_sub_sq_berrySymplectic12 hdiff hP]
  have hsum_zero :
      ((1 / 2 : ℝ) * ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
          Complex.normSq (u p * w q - u q * w p) = 0) ↔ ∀ p q, u p * w q = u q * w p := by
    rw [mul_eq_zero, or_iff_right (by norm_num), Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦
      Finset.sum_nonneg fun q _ ↦ Complex.normSq_nonneg _]
    simp only [Finset.mem_univ, forall_true_left,
      Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ Complex.normSq_nonneg _,
      Complex.normSq_eq_zero, sub_eq_zero]
  change (1 / 2 : ℝ) * ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
      Complex.normSq (u p * w q - u q * w p) = 0 ↔ _
  rw [hsum_zero]
  refine ⟨fun h ↦ ?_, fun ⟨a, b, hab, hlin⟩ p q ↦ ?_⟩
  · by_cases hu : ∀ p, u p = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩; ext a b; simp [u] at hu; simp [hu a b]
    · push Not at hu; obtain ⟨p₀, hp₀⟩ := hu
      refine ⟨w p₀, -u p₀, Or.inr (neg_ne_zero.mpr hp₀), ?_⟩
      ext a b; have h1 := h p₀ (a, b); simp only [u, w] at h1
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination -h1
  · have hp : a * u p + b * w p = 0 := by simpa [u, w] using congrFun (congrFun hlin p.1) p.2
    have hq : a * u q + b * w q = 0 := by simpa [u, w] using congrFun (congrFun hlin q.1) q.2
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha; linear_combination (w q) * hp - (w p) * hq
    · apply mul_left_cancel₀ hb; linear_combination (u p) * hq - (u q) * hp

end Papers.arxiv_2107_09039
