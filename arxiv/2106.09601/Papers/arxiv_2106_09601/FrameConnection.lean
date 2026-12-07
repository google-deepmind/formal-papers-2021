module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Boffo, P. Schupp, "A gravitational
   action with stringy $Q$ and $R$ fluxes via deformed differential graded Poisson algebras",
   arXiv:2106.09601 (v1), https://arxiv.org/abs/2106.09601, DOI:
   https://doi.org/10.1007/JHEP12(2021)143. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09601.CoordinateFluxes
public import Papers.arxiv_2106_09601.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Infinitesimal Moser Equation, Frame Metrics, and Flat Connection

This module formalizes the global infinitesimal Moser identity, generalized vielbein metrics,
frame connection, curvature flatness, and reusable Euclidean coordinate-calculus helpers from
Section 2.2 of `arXiv:2106.09601v1` (E. Boffo and P. Schupp), proved under standard Lean axioms:

1. **Global infinitesimal Moser equation**: `moser_infinitesimal_identity` deriving
   `L_{X_t} ω_t + d A_dot = 0` on `SmoothForm I M ℝ 2` via Cartan's magic formula.
2. **Frame metrics, connection, and flatness**: `frameMetricInv`, `frameMetric`,
   `frameMetric_mul_frameMetricInv`, `frameConnMatrix`, `frameCurvature`, and exact flatness
   `frameCurvature_frameConnMatrix_eq_zero` for any `C²` invertible generalized vielbein `ℰ`.
3. **Coordinate-calculus and matrix-differentiation helpers**: `diff_sum`, `coordDeriv_sum`,
   `contDiffAt_coordDeriv`, `coordDeriv_comm`, `contDiffAt_matrix_det`, `contDiffAt_matrix_inv`,
   and `coordDeriv_matrix_inv`.

## Main declarations

- `Papers.arxiv_2106_09601.moser_infinitesimal_identity`.
- `Papers.arxiv_2106_09601.frameMetricInv`, `Papers.arxiv_2106_09601.frameMetric`,
  `Papers.arxiv_2106_09601.frameMetric_mul_frameMetricInv`,
  `Papers.arxiv_2106_09601.frameConnMatrix`, `Papers.arxiv_2106_09601.frameCurvature`,
  `Papers.arxiv_2106_09601.frameCurvature_frameConnMatrix_eq_zero`.
- `Papers.arxiv_2106_09601.diff_sum`, `Papers.arxiv_2106_09601.coordDeriv_sum`,
  `Papers.arxiv_2106_09601.contDiffAt_coordDeriv`, `Papers.arxiv_2106_09601.coordDeriv_comm`,
  `Papers.arxiv_2106_09601.contDiffAt_matrix_det`,
  `Papers.arxiv_2106_09601.contDiffAt_matrix_inv`,
  `Papers.arxiv_2106_09601.coordDeriv_matrix_inv`.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 2.2 (lines 151–201).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Manifold Matrix TauCeti
open scoped ContDiff Manifold Matrix Topology

/-- Global infinitesimal Moser equation: for a closed smooth 2-form `ω_t`, a 1-form velocity
`A_dot`, and a vector field `X_t` satisfying `ι_{X_t} ω_t = -A_dot`, Cartan's magic formula gives
`L_{X_t} ω_t + d A_dot = 0`. -/
theorem moser_infinitesimal_identity {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {ω_t : SmoothForm I M ℝ 2} (hω : ω_t.IsClosed)
    (A_dot : SmoothForm I M ℝ 1) (X_t : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : ω_t.interior X_t = -A_dot) :
    SmoothForm.lieDeriv X_t ω_t + mextDerivₗ I 1 A_dot = 0 := by
  rw [SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed X_t hω, hX, map_neg, neg_add_cancel]

/-- Deformed inverse fiber metric `𝒢⁻¹ = ℰ⁻¹ η (ℰ⁻¹)ᵀ` induced by a generalized vielbein `ℰ`. -/
def frameMetricInv {d : ℕ} (ℰ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  ℰ⁻¹ * splitPairingMatrix d * (ℰ⁻¹)ᵀ

/-- Definitional unfolding of `frameMetricInv`. -/
theorem frameMetricInv_def {d : ℕ} (ℰ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    frameMetricInv ℰ = ℰ⁻¹ * splitPairingMatrix d * (ℰ⁻¹)ᵀ := by rfl

/-- Deformed covariant fiber metric `𝒢 = ℰᵀ η ℰ` induced by a generalized vielbein `ℰ`. -/
def frameMetric {d : ℕ} (ℰ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  ℰᵀ * splitPairingMatrix d * ℰ

/-- Definitional unfolding of `frameMetric`. -/
theorem frameMetric_def {d : ℕ} (ℰ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) :
    frameMetric ℰ = ℰᵀ * splitPairingMatrix d * ℰ := by rfl

/-- Inverse relation `frameMetric ℰ * frameMetricInv ℰ = 1` for invertible `ℰ`. -/
theorem frameMetric_mul_frameMetricInv {d : ℕ} {ℰ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hℰ : IsUnit ℰ.det) : frameMetric ℰ * frameMetricInv ℰ = 1 := by
  have htr : ℰᵀ * (ℰ⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul ℰ hℰ, transpose_one]
  calc frameMetric ℰ * frameMetricInv ℰ
      = ℰᵀ * splitPairingMatrix d * (ℰ * ℰ⁻¹) * splitPairingMatrix d * (ℰ⁻¹)ᵀ := by
        simp only [frameMetric, frameMetricInv, mul_assoc]
    _ = ℰᵀ * (splitPairingMatrix d * splitPairingMatrix d) * (ℰ⁻¹)ᵀ := by
        rw [mul_nonsing_inv ℰ hℰ, mul_one]; noncomm_ring
    _ = 1 := by rw [splitPairingMatrix_mul_self, mul_one, htr]

/-- Frame connection matrix `(frameConnMatrix ℰ x i) α β = Γ_{iβ}^α = ((ℰ x)⁻¹ ∂_i ℰ)_α^β`. -/
def frameConnMatrix {d : ℕ}
    (ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  (ℰ x)⁻¹ * Matrix.of fun α β ↦ coordDeriv i (fun y ↦ ℰ y α β) x

/-- Definitional unfolding of `frameConnMatrix`. -/
theorem frameConnMatrix_def {d : ℕ}
    (ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    frameConnMatrix ℰ x i =
      (ℰ x)⁻¹ * Matrix.of fun α β ↦ coordDeriv i (fun y ↦ ℰ y α β) x := by rfl

/-- Curvature tensor `R^α_{β i j} = ∂_i Γ_{jβ}^α - ∂_j Γ_{iβ}^α + [Γ_i, Γ_j]_β^α` of a fiber
connection `Γ`. -/
def frameCurvature {d : ℕ}
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.of
    (fun α β ↦ coordDeriv i (fun y ↦ Γ y j α β) x - coordDeriv j (fun y ↦ Γ y i α β) x) +
    (Γ x i * Γ x j - Γ x j * Γ x i)

/-- Definitional unfolding of `frameCurvature`. -/
theorem frameCurvature_def {d : ℕ}
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    frameCurvature Γ x i j =
      Matrix.of
        (fun α β ↦ coordDeriv i (fun y ↦ Γ y j α β) x - coordDeriv j (fun y ↦ Γ y i α β) x) +
        (Γ x i * Γ x j - Γ x j * Γ x i) := by rfl

/-- Entrywise evaluation of `frameCurvature`. -/
@[simp]
theorem frameCurvature_apply {d : ℕ}
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) (α β : Fin d ⊕ Fin d) :
    frameCurvature Γ x i j α β =
      coordDeriv i (fun y ↦ Γ y j α β) x - coordDeriv j (fun y ↦ Γ y i α β) x +
        (Γ x i * Γ x j - Γ x j * Γ x i) α β := by rfl

/-- Differentiability at `x` of a finite sum of `ℝ`-valued functions on
`EuclideanSpace ℝ (Fin d)`. -/
theorem diff_sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    DifferentiableAt ℝ (fun y ↦ ∑ k ∈ s, f k y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Linearity of `coordDeriv m` over finite sums of differentiable functions. -/
theorem coordDeriv_sum {d : ℕ} {ι : Type*} (s : Finset ι) (m : Fin d)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    coordDeriv m (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, coordDeriv m (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hda := hf a (Finset.mem_insert_self a s)
    have hds := diff_sum s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    rw [coordDeriv_add m hda hds, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- A `C^{n+1}` function at `x` has `C^n` directional coordinate derivative `coordDeriv j f`
at `x`. -/
theorem contDiffAt_coordDeriv {d : ℕ} {n : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) (j : Fin d) :
    ContDiffAt ℝ n (coordDeriv j f) x := by
  obtain ⟨f', ⟨u, hu, huf'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
  let Lj : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
  have hev : coordDeriv j f =ᶠ[𝓝 x] fun y ↦ Lj (f' y) := by
    filter_upwards [hu] with y hy
    simp only [coordDeriv_def, (huf' y hy).fderiv]; rfl
  exact (Lj.contDiff.contDiffAt.comp x hf').congr_of_eventuallyEq hev

/-- Symmetry of mixed partial derivatives `∂_i ∂_j f(x) = ∂_j ∂_i f(x)` for `C²` functions on
`EuclideanSpace ℝ (Fin d)`. -/
theorem coordDeriv_comm {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    coordDeriv i (coordDeriv j f) x = coordDeriv j (coordDeriv i f) x := by
  have hf2 : ContDiffAt ℝ ((1 : ℕ) + 1 : ℕ) f x := hf
  obtain ⟨f', ⟨u, hu, huf'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf2
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf'.congr_of_eventuallyEq
      (by filter_upwards [hu] with y hy; exact (huf' y hy).fderiv)).differentiableAt one_ne_zero
  have hcalc : ∀ a b : Fin d, coordDeriv a (coordDeriv b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    let Lb : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)
    have hcomp := (Lb.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
    have heq : coordDeriv b f = fun y ↦ Lb (fderiv ℝ f y) := funext fun y ↦ coordDeriv_def b f y
    rw [coordDeriv_def, heq]
    exact congrArg (· (EuclideanSpace.single a 1)) hcomp
  rw [hcalc i j, hcalc j i]
  exact (hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq _ _

/-- `C^n` regularity at `x` of the matrix determinant `y ↦ (M y).det`. -/
theorem contDiffAt_matrix_det {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ∞ω}
    {M : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hM : ∀ α β, ContDiffAt ℝ n (fun y ↦ M y α β) x) :
    ContDiffAt ℝ n (fun y ↦ (M y).det) x := by
  have hunit : ∀ (u : ℤˣ) (r : ℝ), u • r = ((u : ℤ) : ℝ) * r := fun u r ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hrew : (fun y ↦ (M y).det) =
      fun y ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ α : ι, M y (σ α) α := by
    ext y; simp [Matrix.det_apply, hunit]
  rw [hrew]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_prod fun α _ ↦ hM (σ α) α)

/-- `C^n` regularity at `x` of the entries of the matrix inverse `y ↦ (ℰ y)⁻¹ α β` whenever
`ℰ x` has unit determinant. -/
theorem contDiffAt_matrix_inv {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ∞ω}
    {ℰ : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hℰ : ∀ α β, ContDiffAt ℝ n (fun y ↦ ℰ y α β) x) (hdet : IsUnit (ℰ x).det) (α β : ι) :
    ContDiffAt ℝ n (fun y ↦ (ℰ y)⁻¹ α β) x := by
  have hdet_cd := contDiffAt_matrix_det hℰ
  have hadj_cd : ContDiffAt ℝ n (fun y ↦ (ℰ y).adjugate α β) x := by
    have hrew : (fun y ↦ (ℰ y).adjugate α β) =
        fun y ↦ ((ℰ y).updateRow β (Pi.single α 1)).det := by
      ext y; exact Matrix.adjugate_apply (ℰ y) α β
    rw [hrew]
    refine contDiffAt_matrix_det fun μ ν ↦ ?_
    by_cases hμ : μ = β
    · subst hμ; simp [Matrix.updateRow_self, contDiffAt_const]
    · simp [Matrix.updateRow_ne hμ, hℰ μ ν]
  have hinv_eq : (fun y ↦ (ℰ y)⁻¹ α β) = fun y ↦ ((ℰ y).det)⁻¹ * (ℰ y).adjugate α β := by
    ext y; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hdet_cd.inv hdet.ne_zero).mul hadj_cd

/-- Directional derivative formula `∂_i (ℰ⁻¹) = -(ℰ⁻¹ (∂_i ℰ) ℰ⁻¹)` for a `C¹` invertible
matrix field `ℰ`. -/
theorem coordDeriv_matrix_inv {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℰ : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hℰ : ∀ α β, ContDiffAt ℝ 1 (fun y ↦ ℰ y α β) x) (hdet : IsUnit (ℰ x).det) (i : Fin d) :
    Matrix.of (fun α β ↦ coordDeriv i (fun y ↦ (ℰ y)⁻¹ α β) x) =
      -((ℰ x)⁻¹ * Matrix.of (fun α β ↦ coordDeriv i (fun y ↦ ℰ y α β) x) * (ℰ x)⁻¹) := by
  have hev_unit : ∀ᶠ y in 𝓝 x, IsUnit (ℰ y).det := by
    filter_upwards [(contDiffAt_matrix_det hℰ).continuousAt.eventually_ne hdet.ne_zero] with y hy
    exact Ne.isUnit hy
  have hd_inv : ∀ α β, DifferentiableAt ℝ (fun y ↦ (ℰ y)⁻¹ α β) x :=
    fun α β ↦ (contDiffAt_matrix_inv hℰ hdet α β).differentiableAt one_ne_zero
  have hd_ℰ : ∀ α β, DifferentiableAt ℝ (fun y ↦ ℰ y α β) x :=
    fun α β ↦ (hℰ α β).differentiableAt one_ne_zero
  let Dinv : Matrix ι ι ℝ := Matrix.of fun α β ↦ coordDeriv i (fun y ↦ (ℰ y)⁻¹ α β) x
  let Dℰ : Matrix ι ι ℝ := Matrix.of fun α β ↦ coordDeriv i (fun y ↦ ℰ y α β) x
  have hprod : Dinv * ℰ x + (ℰ x)⁻¹ * Dℰ = 0 := by
    ext α γ
    have hev : (fun y ↦ ∑ μ : ι, (ℰ y)⁻¹ α μ * ℰ y μ γ) =ᶠ[𝓝 x]
        fun _ ↦ (1 : Matrix ι ι ℝ) α γ := by
      filter_upwards [hev_unit] with y hy
      simpa [Matrix.mul_apply] using congr_fun (congr_fun (nonsing_inv_mul (ℰ y) hy) α) γ
    have h0 : coordDeriv i (fun y ↦ ∑ μ : ι, (ℰ y)⁻¹ α μ * ℰ y μ γ) x = 0 := by
      rw [coordDeriv_def, hev.fderiv_eq]; simp
    have hfd : ∀ μ ∈ Finset.univ, DifferentiableAt ℝ (fun y ↦ (ℰ y)⁻¹ α μ * ℰ y μ γ) x :=
      fun μ _ ↦ (hd_inv α μ).mul (hd_ℰ μ γ)
    have hsum : coordDeriv i (fun y ↦ ∑ μ : ι, (ℰ y)⁻¹ α μ * ℰ y μ γ) x =
        (Dinv * ℰ x + (ℰ x)⁻¹ * Dℰ) α γ := by
      rw [coordDeriv_sum Finset.univ i hfd]
      simp only [Dinv, Dℰ, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ ↦ coordDeriv_mul i (hd_inv α μ) (hd_ℰ μ γ)
    rw [← hsum, h0]; rfl
  calc Dinv = Dinv * (ℰ x * (ℰ x)⁻¹) := by rw [mul_nonsing_inv (ℰ x) hdet, mul_one]
    _ = (Dinv * ℰ x) * (ℰ x)⁻¹ := by rw [mul_assoc]
    _ = -((ℰ x)⁻¹ * Dℰ) * (ℰ x)⁻¹ := by rw [eq_neg_of_add_eq_zero_left hprod]
    _ = -((ℰ x)⁻¹ * Dℰ * (ℰ x)⁻¹) := by rw [neg_mul]

/-- Exact flatness `R^α_{β i j} = 0` of `frameConnMatrix ℰ` for any `C²` invertible frame `ℰ`. -/
theorem frameCurvature_frameConnMatrix_eq_zero {d : ℕ}
    {ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hℰ : ∀ α β, ContDiffAt ℝ 2 (fun y ↦ ℰ y α β) x) (hdet : IsUnit (ℰ x).det)
    (i j : Fin d) :
    frameCurvature (frameConnMatrix ℰ) x i j = 0 := by
  have hℰ1 : ∀ α β, ContDiffAt ℝ 1 (fun y ↦ ℰ y α β) x :=
    fun α β ↦ (hℰ α β).of_le (by norm_num)
  have hd_inv : ∀ α β, DifferentiableAt ℝ (fun y ↦ (ℰ y)⁻¹ α β) x :=
    fun α β ↦ (contDiffAt_matrix_inv hℰ1 hdet α β).differentiableAt one_ne_zero
  have hd_dℰ : ∀ k α β, DifferentiableAt ℝ (fun y ↦ coordDeriv k (fun z ↦ ℰ z α β) y) x :=
    fun k α β ↦ (contDiffAt_coordDeriv (n := 1) (hℰ α β) k).differentiableAt one_ne_zero
  have hdΓ : ∀ a b α β, coordDeriv a (fun y ↦ frameConnMatrix ℰ y b α β) x =
      (-(frameConnMatrix ℰ x a * frameConnMatrix ℰ x b)) α β +
        ∑ μ : Fin d ⊕ Fin d,
          (ℰ x)⁻¹ α μ * coordDeriv a (coordDeriv b fun z ↦ ℰ z μ β) x := by
    intro a b α β
    have hrew : (fun y ↦ frameConnMatrix ℰ y b α β) =
        fun y ↦ ∑ μ : Fin d ⊕ Fin d, (ℰ y)⁻¹ α μ * coordDeriv b (fun z ↦ ℰ z μ β) y := by
      ext y; simp [frameConnMatrix, Matrix.mul_apply]
    have hfd : ∀ μ ∈ Finset.univ,
        DifferentiableAt ℝ (fun y ↦ (ℰ y)⁻¹ α μ * coordDeriv b (fun z ↦ ℰ z μ β) y) x :=
      fun μ _ ↦ (hd_inv α μ).mul (hd_dℰ b μ β)
    rw [hrew, coordDeriv_sum Finset.univ a hfd]
    simp_rw [fun μ ↦ coordDeriv_mul a (hd_inv α μ) (hd_dℰ b μ β), Finset.sum_add_distrib]
    congr 1
    calc (∑ μ : Fin d ⊕ Fin d, coordDeriv a (fun y ↦ (ℰ y)⁻¹ α μ) x *
          coordDeriv b (fun z ↦ ℰ z μ β) x)
        = (Matrix.of (fun α' μ ↦ coordDeriv a (fun y ↦ (ℰ y)⁻¹ α' μ) x) *
            Matrix.of (fun μ β' ↦ coordDeriv b (fun z ↦ ℰ z μ β') x)) α β := by
          simp [Matrix.mul_apply]
      _ = (-((ℰ x)⁻¹ * Matrix.of (fun α' β' ↦ coordDeriv a (fun y ↦ ℰ y α' β') x) *
              (ℰ x)⁻¹) *
            Matrix.of (fun μ β' ↦ coordDeriv b (fun z ↦ ℰ z μ β') x)) α β := by
          rw [coordDeriv_matrix_inv hℰ1 hdet a]
      _ = (-(frameConnMatrix ℰ x a * frameConnMatrix ℰ x b)) α β := by
          simp [frameConnMatrix, neg_mul, mul_assoc]
  ext α β
  rw [frameCurvature_apply, hdΓ i j α β, hdΓ j i α β]
  have hsymm : (∑ μ : Fin d ⊕ Fin d, (ℰ x)⁻¹ α μ *
      coordDeriv i (coordDeriv j fun z ↦ ℰ z μ β) x) =
      ∑ μ : Fin d ⊕ Fin d, (ℰ x)⁻¹ α μ * coordDeriv j (coordDeriv i fun z ↦ ℰ z μ β) x :=
    Finset.sum_congr rfl fun μ _ ↦ by rw [coordDeriv_comm (hℰ μ β) i j]
  rw [hsymm]
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.zero_apply]
  ring

/-- Matrix-differential identities underlying the pulled-back 2-form expansion Eq. (2.10)
(`gradedPA_non-geom-fluxes2.tex:169–170`): for invertible `C¹` vielbein `ℰ`, the fiber-fiber,
cross, and base-base coefficients of `d(ξ ℰ⁻¹) η ∧ d(ξ ℰ⁻¹)` are `𝒢⁻¹`, `-Γ_i 𝒢⁻¹`, and
`Γ_k 𝒢⁻¹ Γ_lᵀ`. -/
theorem pulledBackSymplectic_coeff_identity {d : ℕ}
    {ℰ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hℰ : ∀ α β, ContDiffAt ℝ 1 (fun y ↦ ℰ y α β) x)
    (hdet : IsUnit (ℰ x).det) (k l : Fin d) :
    let dℰinv (i : Fin d) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
      Matrix.of fun α β ↦ coordDeriv i (fun y ↦ (ℰ y)⁻¹ α β) x
    (ℰ x)⁻¹ * splitPairingMatrix d * ((ℰ x)⁻¹)ᵀ = frameMetricInv (ℰ x) ∧
      dℰinv k * splitPairingMatrix d * ((ℰ x)⁻¹)ᵀ =
        -(frameConnMatrix ℰ x k * frameMetricInv (ℰ x)) ∧
      dℰinv k * splitPairingMatrix d * (dℰinv l)ᵀ =
        frameConnMatrix ℰ x k * frameMetricInv (ℰ x) * (frameConnMatrix ℰ x l)ᵀ := by
  intro dℰinv
  have hd (i : Fin d) : dℰinv i = -frameConnMatrix ℰ x i * (ℰ x)⁻¹ := by
    simp only [dℰinv, coordDeriv_matrix_inv hℰ hdet i, frameConnMatrix_def, neg_mul]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hd k, frameMetricInv_def]
    noncomm_ring
  · rw [hd k, hd l, frameMetricInv_def, transpose_mul, transpose_neg]
    noncomm_ring

end Papers.arxiv_2106_09601
