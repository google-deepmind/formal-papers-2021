module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Descombes, Boris Pioline, "On the
   existence of scaling multi-centered black holes", arXiv:2110.06652 (v3),
   https://arxiv.org/abs/2110.06652, DOI: https://doi.org/10.1007/s00023-022-01185-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2110_06652.HiggsSelfStability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Spectral, Exponential, and Abel-Summation Helpers for Non-Abelian Kempf–Ness

This internal helper module develops the Hermitian spectral, matrix-exponential, Frobenius-norm,
gauge-action, and Abel-summation infrastructure used in `NonAbelianKempfNess.lean` to prove
King's Proposition 6.5 (forward direction) for complex quiver representations.

## Main declarations

* `Papers.arxiv_2110_06652.HermTuple`, `Papers.arxiv_2110_06652.expHalfGauge`,
  `Papers.arxiv_2110_06652.kempfNessFunc`, `Papers.arxiv_2110_06652.dTermMatrix`: Hermitian
  matrix tuples, exponential gauge transformations, the Kempf–Ness functional, and the matrix
  form of the D-term operator.
* `Papers.arxiv_2110_06652.king_stable_abel_sum_pos`,
  `Papers.arxiv_2110_06652.sum_trace_mul_dTermMatrix_spectral`: eigenvalue Abel summation
  under King stability and the spectral trace formula for the first variation.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_06652

open Quiver Topology Filter Matrix
open scoped BigOperators Topology ComplexOrder Matrix.Norms.Frobenius

universe u v

section NonAbelianKempfNessAux

/-! ### 1. Matrix Frobenius Norm, Unitary Conjugation, and Hermitian Exponential -/

/-- Matrix representation of `arrowAdjoint f`. -/
theorem toMatrix'_arrowAdjoint {m n : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    LinearMap.toMatrix' (arrowAdjoint f) = (LinearMap.toMatrix' f)ᴴ :=
  LinearMap.toMatrix'_toLin' _

/-- Squared Frobenius norm $\sum_{i,j} \|M_{ij}\|^2$ of a complex matrix. -/
noncomputable def matNormSq {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, ‖M i j‖ ^ 2

theorem matNormSq_nonneg {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) : 0 ≤ matNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem matNormSq_eq_zero_iff {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    matNormSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    have hi : (∑ j' : Fin m, ‖M i j'‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)
    have hij : ‖M i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl; simp [matNormSq]

theorem matNormSq_eq_re_trace_conjTranspose_mul {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) ℂ) :
    matNormSq M = ((Mᴴ * M).trace).re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul']
  simp [sq]

theorem matNormSq_eq_norm_sq {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    matNormSq M = ‖M‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  norm_cast

theorem matNormSq_eq_arrowNormSq {m n : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    matNormSq (LinearMap.toMatrix' f) = arrowNormSq f := by
  have htr := congrArg Complex.re (trace_arrowAdjoint_comp f)
  rw [Complex.ofReal_re] at htr
  rw [matNormSq_eq_re_trace_conjTranspose_mul, ← toMatrix'_arrowAdjoint,
    ← LinearMap.toMatrix'_comp, ← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']
  exact htr

theorem matNormSq_unitary_conj {m n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (V : Matrix.unitaryGroup (Fin m) ℂ)
    (M : Matrix (Fin n) (Fin m) ℂ) :
    matNormSq ((U : Matrix (Fin n) (Fin n) ℂ) * M * (V : Matrix (Fin m) (Fin m) ℂ)ᴴ) =
      matNormSq M := by
  let Um : Matrix (Fin n) (Fin n) ℂ := U
  let Vm : Matrix (Fin m) (Fin m) ℂ := V
  have hU : Umᴴ * Um = 1 := Unitary.coe_star_mul_self U
  have hV : Vmᴴ * Vm = 1 := Unitary.coe_star_mul_self V
  rw [matNormSq_eq_re_trace_conjTranspose_mul, matNormSq_eq_re_trace_conjTranspose_mul]
  have hconj : (Um * M * Vmᴴ)ᴴ = Vm * Mᴴ * Umᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change (((Um * M * Vmᴴ)ᴴ * (Um * M * Vmᴴ)).trace).re = ((Mᴴ * M).trace).re
  rw [hconj]
  have hprod : (Vm * Mᴴ * Umᴴ) * (Um * M * Vmᴴ) = Vm * (Mᴴ * M) * Vmᴴ := by
    calc
      (Vm * Mᴴ * Umᴴ) * (Um * M * Vmᴴ)
        = Vm * Mᴴ * (Umᴴ * Um) * M * Vmᴴ := by simp only [Matrix.mul_assoc]
      _ = Vm * (Mᴴ * M) * Vmᴴ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- Unit-group element induced by a unitary matrix. -/
noncomputable def unitaryToUnits {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (Matrix (Fin m) (Fin m) ℂ)ˣ where
  val := U
  inv := (U : Matrix (Fin m) (Fin m) ℂ)ᴴ
  val_inv := Unitary.coe_mul_star_self U
  inv_val := Unitary.coe_star_mul_self U

theorem unitaryToUnits_val {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (unitaryToUnits U).1 = (U : Matrix (Fin m) (Fin m) ℂ) := by
  rfl

theorem unitaryToUnits_inv_val {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ) :
    (unitaryToUnits U)⁻¹.1 = (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
  rfl

theorem isHermitian_smul_real {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (r : ℝ) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, Complex.star_def,
    Complex.conj_ofReal]

theorem herm_smul_spectral {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian)
    (t : ℝ) :
    (t : ℂ) • A =
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun k ↦ ((t * hA.eigenvalues k : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  conv_lhs => rw [hs]
  let U : Matrix (Fin m) (Fin m) ℂ := hA.eigenvectorUnitary
  change (t : ℂ) • (U * Matrix.diagonal (fun k ↦ (hA.eigenvalues k : ℂ)) * Uᴴ) = _
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 1; congr 1; ext i j
  simp [Matrix.diagonal_apply, Complex.ofReal_mul]

theorem herm_exp_spectral {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian)
    (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • A) =
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun k ↦ (Real.exp (t * hA.eigenvalues k) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
  have heq : (t : ℂ) • A =
      ((unitaryToUnits hA.eigenvectorUnitary : (Matrix (Fin m) (Fin m) ℂ)ˣ) :
          Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun k ↦ ((t * hA.eigenvalues k : ℝ) : ℂ)) *
        (((unitaryToUnits hA.eigenvectorUnitary)⁻¹ : (Matrix (Fin m) (Fin m) ℂ)ˣ) :
          Matrix (Fin m) (Fin m) ℂ) := by
    rw [herm_smul_spectral hA t, unitaryToUnits_val, unitaryToUnits_inv_val]
  rw [heq, Matrix.exp_units_conj, Matrix.exp_diagonal]
  congr 2; congr 1; ext k
  change (Pi.evalRingHom (fun _ : Fin m ↦ ℂ) k)
    (NormedSpace.exp (fun k' ↦ ((t * hA.eigenvalues k' : ℝ) : ℂ))) = _
  rw [NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin m ↦ ℂ) k) (continuous_apply k)]
  change NormedSpace.exp ((t * hA.eigenvalues k : ℝ) : ℂ) = _
  rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

theorem herm_trace_re {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) :
    A.trace = ((A.trace.re : ℝ) : ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, Matrix.trace, Matrix.diag, Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : star (A k k) = A k k := by
      have := congr_fun (congr_fun hA.eq k) k
      simpa [Matrix.conjTranspose_apply] using this
    exact Complex.conj_eq_iff_im.mp hk

theorem herm_trace_eq_sum_eigenvalues {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) :
    (A.trace).re = ∑ k : Fin m, hA.eigenvalues k := by
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  have htr : A.trace = ∑ k : Fin m, (hA.eigenvalues k : ℂ) := by
    conv_lhs => rw [hs]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal]
    simp
  rw [htr, Complex.re_sum]
  simp

theorem herm_frobenius_norm_sq_eq_sum_sq_eigenvalues {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) :
    matNormSq A = ∑ k : Fin m, hA.eigenvalues k ^ 2 := by
  have h1 : matNormSq A = ((A * A).trace).re := by
    rw [matNormSq_eq_re_trace_conjTranspose_mul, hA.eq]
  rw [h1]
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  let U : Matrix (Fin m) (Fin m) ℂ := hA.eigenvectorUnitary
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun k ↦ (hA.eigenvalues k : ℂ))
  have hA_eq : A = U * D * Uᴴ := hs
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAA : A * A = U * (D * D) * Uᴴ := by
    calc
      A * A = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hA_eq]
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hAA, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]

theorem herm_det_exp {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).det = Complex.exp A.trace := by
  let U : Matrix (Fin m) (Fin m) ℂ := hA.eigenvectorUnitary
  have hexp : NormedSpace.exp A =
      U * Matrix.diagonal (fun k ↦ (Real.exp (hA.eigenvalues k) : ℂ)) * Uᴴ := by
    simpa using herm_exp_spectral hA 1
  rw [hexp, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hdetU : U.det * Uᴴ.det = 1 := by
    rw [← Matrix.det_mul, show U * Uᴴ = 1 from Unitary.coe_mul_star_self hA.eigenvectorUnitary,
      Matrix.det_one]
  calc
    U.det * (∏ k : Fin m, (Real.exp (hA.eigenvalues k) : ℂ)) * Uᴴ.det
      = (U.det * Uᴴ.det) * ∏ k : Fin m, (Real.exp (hA.eigenvalues k) : ℂ) := by ring
    _ = ∏ k : Fin m, Complex.exp (hA.eigenvalues k : ℂ) := by
          rw [hdetU, one_mul]; refine Finset.prod_congr rfl fun k _ ↦ Complex.ofReal_exp _
    _ = Complex.exp (∑ k : Fin m, (hA.eigenvalues k : ℂ)) := (Complex.exp_sum _ _).symm
    _ = Complex.exp A.trace := by
          rw [herm_trace_re hA, herm_trace_eq_sum_eigenvalues hA, Complex.ofReal_sum]

theorem exists_herm_exp_eq_of_posDef {m : ℕ} {P : Matrix (Fin m) (Fin m) ℂ}
    (hP : P.PosDef) :
    ∃ B : Matrix (Fin m) (Fin m) ℂ, B.IsHermitian ∧ NormedSpace.exp B = P := by
  let U := hP.1.eigenvectorUnitary
  let Um : Matrix (Fin m) (Fin m) ℂ := U
  let B : Matrix (Fin m) (Fin m) ℂ :=
    Um * Matrix.diagonal (fun k ↦ (Real.log (hP.1.eigenvalues k) : ℂ)) * Umᴴ
  have hB : B.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp only [B]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 1; congr 1
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    split_ifs with h1 h2 <;> simp_all
  refine ⟨B, hB, ?_⟩
  have hB_conj : B =
      ((unitaryToUnits U : (Matrix (Fin m) (Fin m) ℂ)ˣ) : Matrix (Fin m) (Fin m) ℂ) *
        Matrix.diagonal (fun k ↦ (Real.log (hP.1.eigenvalues k) : ℂ)) *
        (((unitaryToUnits U)⁻¹ : (Matrix (Fin m) (Fin m) ℂ)ˣ) : Matrix (Fin m) (Fin m) ℂ) := by
    dsimp only [B, Um]
    rw [unitaryToUnits_val, unitaryToUnits_inv_val]
  rw [hB_conj, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hs := hP.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  conv_rhs => rw [hs]
  congr 2; congr 1; ext k
  change (Pi.evalRingHom (fun _ : Fin m ↦ ℂ) k)
    (NormedSpace.exp (fun k' ↦ (Real.log (hP.1.eigenvalues k') : ℂ))) = _
  rw [NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin m ↦ ℂ) k) (continuous_apply k)]
  change NormedSpace.exp (Real.log (hP.1.eigenvalues k) : ℂ) =
    RCLike.ofReal (hP.1.eigenvalues k)
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Real.exp_log (hP.eigenvalues_pos k)]
  rfl

theorem matNormSq_herm_t_spectral {m n : ℕ}
    {Xj : Matrix (Fin n) (Fin n) ℂ} (hXj : Xj.IsHermitian)
    {Xi : Matrix (Fin m) (Fin m) ℂ} (hXi : Xi.IsHermitian)
    (M : Matrix (Fin n) (Fin m) ℂ) (t : ℝ) :
    matNormSq
        (NormedSpace.exp (((t / 2 : ℝ) : ℂ) • Xj) * M *
          NormedSpace.exp (-((t / 2 : ℝ) : ℂ) • Xi)) =
      ∑ l : Fin n, ∑ k : Fin m,
        ‖((hXj.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ * M *
          (hXi.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)) l k‖ ^ 2 *
          Real.exp (t * (hXj.eigenvalues l - hXi.eigenvalues k)) := by
  have h1 : NormedSpace.exp (((t / 2 : ℝ) : ℂ) • Xj) =
      (hXj.eigenvectorUnitary : Matrix _ _ _) *
        Matrix.diagonal (fun l ↦ (Real.exp ((t / 2 : ℝ) * hXj.eigenvalues l) : ℂ)) *
        (hXj.eigenvectorUnitary : Matrix _ _ _)ᴴ := herm_exp_spectral hXj (t / 2)
  have h2 : NormedSpace.exp (-((t / 2 : ℝ) : ℂ) • Xi) =
      (hXi.eigenvectorUnitary : Matrix _ _ _) *
        Matrix.diagonal (fun k ↦ (Real.exp (-(t / 2 : ℝ) * hXi.eigenvalues k) : ℂ)) *
        (hXi.eigenvectorUnitary : Matrix _ _ _)ᴴ := by
    simpa [neg_smul] using herm_exp_spectral hXi (-(t / 2))
  let M' : Matrix (Fin n) (Fin m) ℂ :=
    (hXj.eigenvectorUnitary : Matrix _ _ _)ᴴ * M * (hXi.eigenvectorUnitary : Matrix _ _ _)
  let Dl : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun l ↦ (Real.exp ((t / 2 : ℝ) * hXj.eigenvalues l) : ℂ))
  let Dr : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.diagonal (fun k ↦ (Real.exp (-(t / 2 : ℝ) * hXi.eigenvalues k) : ℂ))
  have hprod :
      NormedSpace.exp (((t / 2 : ℝ) : ℂ) • Xj) * M *
          NormedSpace.exp (-((t / 2 : ℝ) : ℂ) • Xi) =
      (hXj.eigenvectorUnitary : Matrix _ _ _) * (Dl * M' * Dr) *
        (hXi.eigenvectorUnitary : Matrix _ _ _)ᴴ := by
    rw [h1, h2]; simp only [M', Dl, Dr, Matrix.mul_assoc]
  rw [hprod, matNormSq_unitary_conj]
  dsimp only [matNormSq]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Dl, Dr, Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp :
      (Real.exp ((t / 2 : ℝ) * hXj.eigenvalues l) *
        Real.exp (-(t / 2 : ℝ) * hXi.eigenvalues k)) ^ 2 =
      Real.exp (t * (hXj.eigenvalues l - hXi.eigenvalues k)) := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hsq :
      (Real.exp ((t / 2 : ℝ) * hXj.eigenvalues l) * ‖M' l k‖ *
        Real.exp (-(t / 2 : ℝ) * hXi.eigenvalues k)) ^ 2 =
      ‖M' l k‖ ^ 2 *
        (Real.exp ((t / 2 : ℝ) * hXj.eigenvalues l) *
          Real.exp (-(t / 2 : ℝ) * hXi.eigenvalues k)) ^ 2 := by
    ring
  rw [hsq, hexp]

/-! ### 2. Gauge Group Action via Invertible Matrices and Kempf–Ness Functional -/

/-- Vertex gauge transformation induced by a family of invertible complex matrices. -/
noncomputable def gaugeOfUnits {V : Type u} {d : V → ℕ}
    (G : ∀ i : V, (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ) :
    TauCeti.GaugeGroup ℂ (fun i : V ↦ Fin (d i) → ℂ) := fun i ↦
  { toLinearMap := Matrix.toLin' (G i).1
    invFun := Matrix.toLin' (G i)⁻¹.1
    left_inv v := by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, ← Matrix.toLin'_mul_apply,
        Units.inv_mul, Matrix.toLin'_one, LinearMap.id_apply]
    right_inv v := by
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, ← Matrix.toLin'_mul_apply,
        Units.mul_inv, Matrix.toLin'_one, LinearMap.id_apply] }

theorem toMatrix'_gaugeOfUnits_smul {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (G : ∀ i : V, (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ)
    (φ : TauCeti.dimensionRepSpace ℂ V d) (a : Total V) :
    LinearMap.toMatrix' ((gaugeOfUnits G • φ) a.left a.right a.hom) =
      (G a.right).1 * LinearMap.toMatrix' (φ a.left a.right a.hom) * (G a.left)⁻¹.1 := by
  rw [TauCeti.RepSpace.gaugeSmul_apply]
  change LinearMap.toMatrix'
    ((Matrix.toLin' (G a.right).1).comp
      ((φ a.left a.right a.hom).comp (Matrix.toLin' (G a.left)⁻¹.1))) = _
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_toLin', Matrix.mul_assoc]

theorem toMatrix'_gaugeOfUnits_inv_smul {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (G : ∀ i : V, (Matrix (Fin (d i)) (Fin (d i)) ℂ)ˣ)
    (φ : TauCeti.dimensionRepSpace ℂ V d) (a : Total V) :
    LinearMap.toMatrix' (((gaugeOfUnits G)⁻¹ • φ) a.left a.right a.hom) =
      (G a.right)⁻¹.1 * LinearMap.toMatrix' (φ a.left a.right a.hom) * (G a.left).1 := by
  rw [TauCeti.RepSpace.gaugeSmul_apply]
  change LinearMap.toMatrix'
    ((Matrix.toLin' (G a.right)⁻¹.1).comp
      ((φ a.left a.right a.hom).comp (Matrix.toLin' (G a.left).1))) = _
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_toLin', Matrix.mul_assoc]

/-- Matrix exponential as an invertible matrix unit. -/
noncomputable def expMatrixUnit {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    (Matrix (Fin m) (Fin m) ℂ)ˣ where
  val := NormedSpace.exp M
  inv := NormedSpace.exp (-M)
  val_inv := by
    rw [← Matrix.exp_add_of_commute M (-M) ((Commute.refl M).neg_right), add_neg_cancel,
      NormedSpace.exp_zero]
  inv_val := by
    rw [← Matrix.exp_add_of_commute (-M) M ((Commute.refl M).neg_left), neg_add_cancel,
      NormedSpace.exp_zero]

theorem expMatrixUnit_val {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    (expMatrixUnit M).1 = NormedSpace.exp M := by
  rfl

theorem expMatrixUnit_inv_val {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    (expMatrixUnit M)⁻¹.1 = NormedSpace.exp (-M) := by
  rfl

/-- Tuple of complex `d i × d i` matrices indexed by vertices `i : V`. -/
abbrev HermTuple (V : Type u) (d : V → ℕ) : Type u :=
  ∀ i : V, Matrix (Fin (d i)) (Fin (d i)) ℂ

/-- Gauge transformation `exp(1/2 • A i)` attached to `A : HermTuple V d`. -/
noncomputable def expHalfGauge {V : Type u} {d : V → ℕ} (A : HermTuple V d) :
    TauCeti.GaugeGroup ℂ (fun i : V ↦ Fin (d i) → ℂ) :=
  gaugeOfUnits fun i ↦ expMatrixUnit ((1 / 2 : ℂ) • A i)

theorem expHalfGauge_zero {V : Type u} {d : V → ℕ} :
    expHalfGauge (0 : HermTuple V d) = 1 :=
  TauCeti.GaugeGroup.ext fun i v ↦ by
    simp [expHalfGauge, gaugeOfUnits, expMatrixUnit, NormedSpace.exp_zero]

theorem toMatrix'_expHalfGauge_smul {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (A : HermTuple V d) (φ : TauCeti.dimensionRepSpace ℂ V d) (a : Total V) :
    LinearMap.toMatrix' ((expHalfGauge A • φ) a.left a.right a.hom) =
      NormedSpace.exp ((1 / 2 : ℂ) • A a.right) *
        LinearMap.toMatrix' (φ a.left a.right a.hom) *
        NormedSpace.exp (-((1 / 2 : ℂ) • A a.left)) :=
  toMatrix'_gaugeOfUnits_smul _ φ a

theorem expHalfGauge_smul_smul_eq {V : Type u} [Quiver.{v} V] {d : V → ℕ}
    (X A : HermTuple V d) (t : ℝ) (φ : TauCeti.dimensionRepSpace ℂ V d) :
    expHalfGauge (t • X) • (expHalfGauge A • φ) =
      gaugeOfUnits (fun i ↦ expMatrixUnit (((t / 2 : ℝ) : ℂ) • X i) *
        expMatrixUnit ((1 / 2 : ℂ) • A i)) • φ := by
  rw [smul_smul]
  refine congrArg (· • φ) (TauCeti.GaugeGroup.ext fun i v ↦ ?_)
  simp only [TauCeti.GaugeGroup.mul_apply, mul_apply_eq_comp, expHalfGauge, gaugeOfUnits]
  change Matrix.toLin' (expMatrixUnit ((1 / 2 : ℂ) • (t • X) i)).1
      (Matrix.toLin' (expMatrixUnit ((1 / 2 : ℂ) • A i)).1 v) =
    Matrix.toLin' ((expMatrixUnit (((t / 2 : ℝ) : ℂ) • X i)).1 *
      (expMatrixUnit ((1 / 2 : ℂ) • A i)).1) v
  rw [Matrix.toLin'_mul_apply]
  congr 2
  have hhalf : (1 / 2 : ℂ) • (t • X) i = (((t / 2 : ℝ) : ℂ) • X i) := by
    rw [Pi.smul_apply, ← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
  rw [hhalf]

/-- Kempf–Ness functional on Hermitian matrix tuples:
$\Phi(A) = \|e^{A/2} \cdot \phi\|_{\mathrm{HS}}^2 + \sum_i \zeta_i \mathrm{Re}\,\mathrm{Tr}(A_i)$.
-/
noncomputable def kempfNessFunc {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    (ζ : V → ℝ) (φ : TauCeti.dimensionRepSpace ℂ V d) (A : HermTuple V d) : ℝ :=
  (∑ a : Total V, arrowNormSq ((expHalfGauge A • φ) a.left a.right a.hom)) +
    ∑ i : V, ζ i * ((A i).trace).re

theorem kempfNessFunc_def {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    (ζ : V → ℝ) (φ : TauCeti.dimensionRepSpace ℂ V d) (A : HermTuple V d) :
    kempfNessFunc ζ φ A =
      (∑ a : Total V, arrowNormSq ((expHalfGauge A • φ) a.left a.right a.hom)) +
        ∑ i : V, ζ i * ((A i).trace).re := by
  rfl

theorem continuous_conjTranspose_matrix {m n : ℕ} :
    Continuous (fun M : Matrix (Fin m) (Fin n) ℂ ↦ Mᴴ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_conj.comp (continuous_apply_apply j i)

private theorem continuous_sum_finset {X α : Type*} [TopologicalSpace X] {s : Finset α}
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s hni ih =>
    have hadd : Continuous fun x ↦ f a x + ∑ b ∈ s, f b x :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert hni] using hadd

private theorem continuous_sum_finset_complex {X α : Type*} [TopologicalSpace X] {s : Finset α}
    {f : α → X → ℂ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s hni ih =>
    have hadd : Continuous fun x ↦ f a x + ∑ b ∈ s, f b x :=
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert hni] using hadd

theorem isCompact_unitaryGroup_fin (m : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) := by
  have hclosed :
      IsClosed (Matrix.unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) := by
    have hset : (Matrix.unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) =
        {U | Uᴴ * U = 1 ∧ U * Uᴴ = 1} := by
      ext U
      rw [SetLike.mem_coe, Unitary.mem_iff, Matrix.star_eq_conjTranspose]
      exact Iff.rfl
    rw [hset]
    exact (isClosed_eq (continuous_conjTranspose_matrix.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_conjTranspose_matrix) continuous_const)
  have hsub : (Matrix.unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) ⊆
      Metric.closedBall 0 (Real.sqrt m) := by
    intro U hU
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.frobenius_norm_def]
    have hsum : (∑ i : Fin m, ∑ j : Fin m, ‖U i j‖ ^ (2 : ℝ)) = (m : ℝ) := by
      have hsq : (∑ i : Fin m, ∑ j : Fin m, ‖U i j‖ ^ (2 : ℝ)) = matNormSq U := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        norm_cast
      rw [hsq, matNormSq_eq_re_trace_conjTranspose_mul]
      have hUU : Uᴴ * U = 1 := by
        have := (Unitary.mem_iff.mp hU).1
        rwa [Matrix.star_eq_conjTranspose] at this
      rw [hUU, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
    rw [hsum, Real.sqrt_eq_rpow]
  exact (isCompact_closedBall (0 : Matrix (Fin m) (Fin m) ℂ) (Real.sqrt m)).of_isClosed_subset
    hclosed hsub

theorem continuous_kempfNessFunc {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] {d : V → ℕ}
    (ζ : V → ℝ) (φ : TauCeti.dimensionRepSpace ℂ V d) :
    Continuous (kempfNessFunc ζ φ) := by
  refine (continuous_sum_finset fun a _ ↦ ?_).add (continuous_sum_finset fun i _ ↦ ?_)
  · have hrew : (fun A : HermTuple V d ↦ arrowNormSq ((expHalfGauge A • φ) a.left a.right a.hom)) =
        fun A : HermTuple V d ↦ matNormSq
          (NormedSpace.exp ((1 / 2 : ℂ) • A a.right) *
            LinearMap.toMatrix' (φ a.left a.right a.hom) *
            NormedSpace.exp (-((1 / 2 : ℂ) • A a.left))) := funext fun A ↦ by
      rw [← matNormSq_eq_arrowNormSq, toMatrix'_expHalfGauge_smul]
    rw [hrew]
    refine continuous_sum_finset fun i _ ↦ continuous_sum_finset fun j _ ↦ ?_
    have hexpR : Continuous fun A : HermTuple V d ↦
        NormedSpace.exp ((1 / 2 : ℂ) • A a.right) :=
      NormedSpace.exp_continuous.comp
        ((continuous_const (y := (1 / 2 : ℂ))).smul (continuous_apply a.right))
    have hexpL : Continuous fun A : HermTuple V d ↦
        NormedSpace.exp (-((1 / 2 : ℂ) • A a.left)) :=
      NormedSpace.exp_continuous.comp
        (((continuous_const (y := (1 / 2 : ℂ))).smul (continuous_apply a.left)).neg)
    have hcontM : Continuous fun A : HermTuple V d ↦
        NormedSpace.exp ((1 / 2 : ℂ) • A a.right) *
          LinearMap.toMatrix' (φ a.left a.right a.hom) :=
      continuous_pi fun i' ↦ continuous_pi fun j' ↦ by
        simp only [Matrix.mul_apply]
        exact continuous_sum_finset_complex (s := Finset.univ) fun k _ ↦
          ((continuous_apply_apply i' k).comp hexpR).mul
            (continuous_const : Continuous fun _ : HermTuple V d ↦
              LinearMap.toMatrix' (φ a.left a.right a.hom) k j')
    have hmat : Continuous fun A : HermTuple V d ↦
        (NormedSpace.exp ((1 / 2 : ℂ) • A a.right) *
          LinearMap.toMatrix' (φ a.left a.right a.hom) *
          NormedSpace.exp (-((1 / 2 : ℂ) • A a.left))) i j := by
      simp only [Matrix.mul_apply]
      exact continuous_sum_finset_complex (s := Finset.univ) fun k _ ↦
        ((continuous_apply_apply i k).comp hcontM).mul ((continuous_apply_apply k j).comp hexpL)
    exact (continuous_norm.comp hmat).pow 2
  · have htr : Continuous fun M : Matrix (Fin (d i)) (Fin (d i)) ℂ ↦ M.trace := by
      simp only [Matrix.trace, Matrix.diag]
      exact continuous_sum_finset_complex (s := Finset.univ) fun k _ ↦ continuous_apply_apply k k
    exact continuous_const.mul (Complex.continuous_re.comp (htr.comp (continuous_apply i)))

theorem abs_re_trace_le_card_mul_norm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    |(M.trace).re| ≤ (m : ℝ) * ‖M‖ := by
  calc
    |(M.trace).re| ≤ ‖M.trace‖ := Complex.abs_re_le_norm _
    _ = ‖∑ k : Fin m, M k k‖ := by simp [Matrix.trace]
    _ ≤ ∑ k : Fin m, ‖M k k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, ‖M‖ := Finset.sum_le_sum fun k _ ↦ Matrix.norm_apply_le_frobenius_norm M k k
    _ = (m : ℝ) * ‖M‖ := by simp

/-! ### 3. Abel Summation on Eigenvalue Subrepresentations and D-Term Matrix -/

private theorem list_pairwise_lt_sub_sum_aux {L : List ℝ} (_hL : L.Pairwise (· < ·))
    (idx : Fin L.length) :
    ∀ (k : ℕ) (hk : k < L.length), idx.1 ≤ k →
      (∑ r : Fin k,
        if idx.1 ≤ r.1 then L[r.1 + 1]'(by omega) - L[r.1]'(by omega) else 0) =
      L[k] - L[idx.1] := by
  intro k hk hle
  induction k with
  | zero =>
    have h0 : idx.1 = 0 := by omega
    simp [h0]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rcases Nat.eq_or_lt_of_le hle with h | h
    · have h0 : ∑ r : Fin k,
          (if idx.1 ≤ r.1 then L[r.1 + 1]'(by omega) - L[r.1]'(by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          have hnot : ¬ (idx.1 ≤ r.1) := by omega
          simp [hnot]
      rw [h0]
      simp [h]
    · have hle' : idx.1 ≤ k := Nat.lt_succ_iff.mp h
      have ih' := ih (Nat.lt_of_succ_lt hk) hle'
      simp only [hle', ↓reduceIte]
      rw [ih']
      ring

private theorem list_pairwise_lt_sub_sum {L : List ℝ} (hL : L.Pairwise (· < ·))
    (hm : 1 ≤ L.length) (idx : Fin L.length) :
    L[idx.1] = L[L.length - 1] -
      ∑ r : Fin (L.length - 1),
        if L[idx.1] ≤ L[r.1]'(by omega) then
          L[r.1 + 1]'(by omega) - L[r.1]'(by omega) else 0 := by
  have hsplit : ∀ r : Fin (L.length - 1),
      (if L[idx.1] ≤ L[r.1]'(by omega) then
        L[r.1 + 1]'(by omega) - L[r.1]'(by omega) else 0) =
      if idx.1 ≤ r.1 then L[r.1 + 1]'(by omega) - L[r.1]'(by omega) else 0 := by
    intro r
    by_cases hir : idx.1 ≤ r.1
    · have hle : L[idx.1] ≤ L[r.1]'(by omega) := by
        rcases Nat.eq_or_lt_of_le hir with h | h
        · simp [h]
        · exact (List.pairwise_iff_getElem.mp hL idx.1 r.1 idx.2 (by omega) h).le
      simp [hir, hle]
    · have hlt : r.1 < idx.1 := Nat.lt_of_not_le hir
      have hltL : L[r.1]'(by omega) < L[idx.1] :=
        List.pairwise_iff_getElem.mp hL r.1 idx.1 (by omega) idx.2 hlt
      simp [hir, hltL.not_ge]
  simp_rw [hsplit]
  have hsum := list_pairwise_lt_sub_sum_aux hL idx (L.length - 1) (by omega) (by omega)
  linarith

/-- Under King `ζ`-stability, any nontrivial zero-sum eigenvalue configuration compatible with
the arrows of `ψ` has strictly positive `ζ`-weighted sum. -/
theorem king_stable_abel_sum_pos {V : Type u} [Quiver.{v} V] [Fintype V]
    {d : V → ℕ} {ζ : V → ℝ} {ψ : TauCeti.dimensionRepSpace ℂ V d}
    (hstab : TauCeti.IsKingStable ζ ψ.toQuiverRep)
    (lam : ∀ i : V, Fin (d i) → ℝ)
    (hsum0 : ∑ i : V, ∑ k : Fin (d i), lam i k = 0)
    (hsum_sq : 1 ≤ ∑ i : V, ∑ k : Fin (d i), lam i k ^ 2)
    (hmono : ∀ (a : Total V) (l : Fin (d a.right)) (k : Fin (d a.left)),
      LinearMap.toMatrix' (ψ a.left a.right a.hom) l k ≠ 0 → lam a.right l ≤ lam a.left k) :
    0 < ∑ i : V, ∑ k : Fin (d i), ζ i * lam i k := by
  classical
  have htop0 : ∑ i : V, ζ i * (d i : ℝ) = 0 := by
    have h0 := (TauCeti.isKingStable_iff.mp hstab).2.1
    rw [TauCeti.kingPairing_top] at h0
    refine h0.symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dimVector_toQuiverRep]
  have hdim_pos : 0 < ∑ i : V, d i := by
    have hp := (TauCeti.isKingStable_iff.mp hstab).1
    rw [TauCeti.QuiverSubrep.totalDim_top] at hp
    simpa only [dimVector_toQuiverRep] using hp
  have hex_pos : ∃ i₀ : V, 0 < d i₀ := by
    by_contra hnot
    push Not at hnot
    have h0 : ∑ i : V, d i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hnot i)
    omega
  obtain ⟨i₀, hi₀⟩ := hex_pos
  let vals : Finset ℝ :=
    Finset.univ.image fun p : (Σ i : V, Fin (d i)) ↦ lam p.1 p.2
  have hvals_ne : vals.Nonempty :=
    ⟨lam i₀ ⟨0, hi₀⟩, Finset.mem_image.mpr ⟨⟨i₀, ⟨0, hi₀⟩⟩, Finset.mem_univ _, rfl⟩⟩
  have hvals_card : 2 ≤ vals.card := by
    by_contra hlt
    have hcard1 : vals.card = 1 := by
      have := hvals_ne.card_pos; omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
    have hlam_c : ∀ i k, lam i k = c := fun i k ↦ by
      have hm : lam i k ∈ vals := Finset.mem_image.mpr ⟨⟨i, k⟩, Finset.mem_univ _, rfl⟩
      rw [hc, Finset.mem_singleton] at hm
      exact hm
    have hsum_c : (∑ i : V, (d i : ℝ)) * c = 0 := by
      rw [Finset.sum_mul]
      simpa [hlam_c, Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum0
    have hdimR_pos : (0 : ℝ) < ∑ i : V, (d i : ℝ) := by exact_mod_cast hdim_pos
    have hc0 : c = 0 := (mul_eq_zero.mp hsum_c).resolve_left hdimR_pos.ne'
    have hsq0 : (∑ i : V, ∑ k : Fin (d i), lam i k ^ 2) = 0 := by
      simp [hlam_c, hc0]
    linarith
  let L : List ℝ := vals.sort (· ≤ ·)
  have hL_len : L.length = vals.card := Finset.length_sort _
  have hL_pw : L.Pairwise (· < ·) := (Finset.sortedLT_sort vals).pairwise
  have hL_mem : ∀ i k, lam i k ∈ L := fun i k ↦
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨⟨i, k⟩, Finset.mem_univ _, rfl⟩)
  let m : ℕ := L.length - 1
  have hm1 : 1 ≤ m := by omega
  have submod_mem_iff (t : ℝ) (i : V) :
      let S := Finset.univ.filter fun k : Fin (d i) ↦ lam i k ≤ t
      let W : Submodule ℂ (Fin (d i) → ℂ) :=
        Submodule.span ℂ (S.image (fun k ↦ Pi.single k (1 : ℂ)) : Set (Fin (d i) → ℂ))
      ∀ x : Fin (d i) → ℂ, x ∈ W ↔ ∀ k : Fin (d i), ¬ (lam i k ≤ t) → x k = 0 := by
    intro S W x
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun y _ ↦ ∀ k, ¬ (lam i k ≤ t) → y k = 0)
        (fun y hy k hk ↦ ?_) (fun k _ ↦ rfl)
        (fun y z _ _ hy hz k hk ↦ by simp [hy k hk, hz k hk])
        (fun c y _ hy k hk ↦ by simp [hy k hk]) hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨k₀, hk₀S, rfl⟩
      have hk₀ : lam i k₀ ≤ t := (Finset.mem_filter.mp hk₀S).2
      have hne : k₀ ≠ k := fun h ↦ hk (h ▸ hk₀)
      simp [hne.symm]
    · intro hx
      have hx_eq : x = ∑ k ∈ S, x k • Pi.single k (1 : ℂ) := by
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hk : lam i k ≤ t
        · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
          rw [Finset.sum_eq_single k (fun k' _ hne ↦ by simp [hne.symm])
            (fun hk' ↦ (hk' hkS).elim)]
          simp
        · rw [hx k hk, Finset.sum_eq_zero fun k' hk' ↦ ?_]
          have hk't : lam i k' ≤ t := (Finset.mem_filter.mp hk').2
          have hne : k' ≠ k := fun h ↦ hk (h ▸ hk't)
          simp [hne.symm]
      rw [hx_eq]
      exact Submodule.sum_mem W fun k hkS ↦
        Submodule.smul_mem W _ (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ hkS)))
  have finrank_submod (t : ℝ) (i : V) :
      Module.finrank ℂ (Submodule.span ℂ
        ((Finset.univ.filter fun k : Fin (d i) ↦ lam i k ≤ t).image
          (fun k ↦ Pi.single k (1 : ℂ)) : Set (Fin (d i) → ℂ))) =
      (Finset.univ.filter fun k : Fin (d i) ↦ lam i k ≤ t).card := by
    let S := Finset.univ.filter fun k : Fin (d i) ↦ lam i k ≤ t
    have hli : LinearIndependent ℂ (fun k : S ↦ (Pi.single k.1 (1 : ℂ) : Fin (d i) → ℂ)) := by
      have hsub :=
        (Pi.basisFun ℂ (Fin (d i))).linearIndependent.comp (fun k : S ↦ k.1)
          Subtype.coe_injective
      simpa only [Function.comp_def, Pi.basisFun_apply] using hsub
    have hrange : Set.range (fun k : S ↦ (Pi.single k.1 (1 : ℂ) : Fin (d i) → ℂ)) =
        (S.image (fun k ↦ Pi.single k (1 : ℂ)) : Set (Fin (d i) → ℂ)) := by
      ext y; simp
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]
  have heval_mem (t : ℝ) {i j : V} (p : Quiver.Path i j) {z : Fin (d i) → ℂ}
      (hz : (∀ k : Fin (d i), ¬ (lam i k ≤ t) → z k = 0)) :
      ∀ l : Fin (d j), ¬ (lam j l ≤ t) → ψ.evalPath p z l = 0 := by
    induction p with
    | nil => exact hz
    | @cons u w q e ih =>
      intro l hl
      rw [TauCeti.RepSpace.evalPath_cons, LinearMap.comp_apply]
      have hmat : ψ u w e (ψ.evalPath q z) =
          (LinearMap.toMatrix' (ψ u w e)) *ᵥ (ψ.evalPath q z) := by
        rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rw [hmat, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : lam u k ≤ t
      · have hzero : LinearMap.toMatrix' (ψ u w e) l k = 0 := by
          by_contra hne
          exact hl ((hmono ⟨u, w, e⟩ l k hne).trans hk)
        rw [hzero, zero_mul]
      · rw [ih k hk, mul_zero]
  let subrepOf (t : ℝ) : TauCeti.QuiverSubrep ψ.toQuiverRep :=
    { toSubmodule i := Submodule.span ℂ
        ((Finset.univ.filter fun k : Fin (d i) ↦ lam i k ≤ t).image
          (fun k ↦ Pi.single k (1 : ℂ)) : Set (Fin (d i) → ℂ))
      map_mem {i j} p {x} hx := by
        have hmap : ψ.toQuiverRep.map p x = ψ.evalPath p x :=
          (TauCeti.QuiverRep.mapₗ_apply ℂ V ψ.toQuiverRep p x).symm.trans
            (congrArg (fun f ↦ f x) (TauCeti.RepSpace.mapₗ_toQuiverRep ψ p))
        rw [hmap]
        have hx' : ∀ k : Fin (d i), ¬ (lam i k ≤ t) → (x : Fin (d i) → ℂ) k = 0 :=
          (submod_mem_iff t i x).mp hx
        exact (submod_mem_iff t j (ψ.evalPath p x)).mpr (heval_mem t p hx') }
  have hkp_neg (r : Fin m) :
      TauCeti.kingPairing ζ (subrepOf (L[r.1]'(by omega))) < 0 := by
    let t := L[r.1]'(by omega)
    have hbot : ⊥ < subrepOf t := by
      have h0mem : L[0]'(by omega) ∈ vals := Finset.mem_sort (· ≤ ·) |>.mp (List.getElem_mem _)
      obtain ⟨⟨i₁, k₁⟩, _, hk₁⟩ := Finset.mem_image.mp h0mem
      have hk₁_le : lam i₁ k₁ ≤ t := by
        rw [hk₁]
        rcases Nat.eq_or_lt_of_le (Nat.zero_le r.1) with h0 | h0
        · simp [t, h0]
        · exact (List.pairwise_iff_getElem.mp hL_pw 0 r.1 (by omega) (by omega) h0).le
      have hne_bot : (subrepOf t).toSubmodule ((CategoryTheory.Paths.of V).obj i₁) ≠ ⊥ := by
        intro heq
        have hmem : Pi.single k₁ (1 : ℂ) ∈
            (subrepOf t).toSubmodule ((CategoryTheory.Paths.of V).obj i₁) :=
          (submod_mem_iff t i₁ _).mpr fun k hk ↦ by
            have hne : k₁ ≠ k := fun h ↦ hk (h ▸ hk₁_le)
            simp [hne.symm]
        rw [heq] at hmem
        have hzero : (Pi.single k₁ (1 : ℂ) : Fin (d i₁) → ℂ) = 0 := (Submodule.mem_bot ℂ).mp hmem
        have h0 := congr_fun hzero k₁
        simp only [Pi.single_eq_same, Pi.zero_apply] at h0
        exact one_ne_zero h0
      exact lt_of_le_of_ne bot_le fun h ↦ hne_bot (by rw [← h]; rfl)
    have htop : subrepOf t < ⊤ := by
      have hmmem : L[m]'(by omega) ∈ vals := Finset.mem_sort (· ≤ ·) |>.mp (List.getElem_mem _)
      obtain ⟨⟨i₂, k₂⟩, _, hk₂⟩ := Finset.mem_image.mp hmmem
      have hlt_m : t < lam i₂ k₂ := by
        rw [hk₂]
        exact List.pairwise_iff_getElem.mp hL_pw r.1 m (by omega) (by omega) r.2
      have hne_top : (subrepOf t).toSubmodule ((CategoryTheory.Paths.of V).obj i₂) ≠ ⊤ := by
        intro heq
        have hmem : Pi.single k₂ (1 : ℂ) ∈
            (subrepOf t).toSubmodule ((CategoryTheory.Paths.of V).obj i₂) := by
          rw [heq]; trivial
        have h0 := (submod_mem_iff t i₂ _).mp hmem k₂ hlt_m.not_ge
        simp [Pi.single_eq_same] at h0
      exact lt_of_le_of_ne le_top fun h ↦ hne_top (by rw [h]; rfl)
    exact (TauCeti.isKingStable_iff.mp hstab).2.2 (subrepOf t) hbot htop
  have hsum_eq :
      (∑ i : V, ∑ k : Fin (d i), ζ i * lam i k) =
      - ∑ r : Fin m, (L[r.1 + 1]'(by omega) - L[r.1]'(by omega)) *
          TauCeti.kingPairing ζ (subrepOf (L[r.1]'(by omega))) := by
    have hlam_tele (i : V) (k : Fin (d i)) :
        lam i k = L[m]'(by omega) - ∑ r : Fin m,
          if lam i k ≤ L[r.1]'(by omega) then
            L[r.1 + 1]'(by omega) - L[r.1]'(by omega) else 0 := by
      obtain ⟨idx, hidx_lt, hidx⟩ := List.getElem_of_mem (hL_mem i k)
      have htele := list_pairwise_lt_sub_sum hL_pw (by omega) ⟨idx, hidx_lt⟩
      rwa [hidx] at htele
    calc
      (∑ i : V, ∑ k : Fin (d i), ζ i * lam i k)
        = ∑ i : V, ∑ k : Fin (d i), (ζ i * (L[m]'(by omega)) -
            ∑ r : Fin m, ζ i * if lam i k ≤ L[r.1]'(by omega) then
              L[r.1 + 1]'(by omega) - L[r.1]'(by omega) else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          conv_lhs => rw [hlam_tele i k, mul_sub, Finset.mul_sum]
      _ = (∑ i : V, ∑ _k : Fin (d i), ζ i * (L[m]'(by omega))) -
            ∑ r : Fin m, (L[r.1 + 1]'(by omega) - L[r.1]'(by omega)) *
              ∑ i : V, ζ i * ((Finset.univ.filter fun k : Fin (d i) ↦
                lam i k ≤ L[r.1]'(by omega)).card : ℝ) := by
          simp only [Finset.sum_sub_distrib]
          congr 1
          conv_lhs =>
            arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring
      _ = L[m]'(by omega) * (∑ i : V, ζ i * (d i : ℝ)) -
            ∑ r : Fin m, (L[r.1 + 1]'(by omega) - L[r.1]'(by omega)) *
              TauCeti.kingPairing ζ (subrepOf (L[r.1]'(by omega))) := by
          congr 1
          · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            congr 1
            rw [TauCeti.kingPairing_def]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            exact_mod_cast (finrank_submod (L[r.1]'(by omega)) i).symm
      _ = - ∑ r : Fin m, (L[r.1 + 1]'(by omega) - L[r.1]'(by omega)) *
            TauCeti.kingPairing ζ (subrepOf (L[r.1]'(by omega))) := by
          rw [htop0, mul_zero, zero_sub]
  rw [hsum_eq, neg_pos]
  refine Finset.sum_neg ?_ ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
  intro r _
  have hdiff : 0 < L[r.1 + 1]'(by omega) - L[r.1]'(by omega) :=
    sub_pos.mpr (List.pairwise_iff_getElem.mp hL_pw r.1 (r.1 + 1) (by omega) (by omega) (by omega))
  exact mul_neg_of_pos_of_neg hdiff (hkp_neg r)

/-- Matrix form of the D-term equation residual at vertex `i`. -/
noncomputable def dTermMatrix {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] [DecidableEq V] {d : V → ℕ}
    (ζ : V → ℝ) (ψ : TauCeti.dimensionRepSpace ℂ V d) (i : V) :
    Matrix (Fin (d i)) (Fin (d i)) ℂ :=
  LinearMap.toMatrix'
    ((∑ a : Total V, if h : a.left = i then
       h ▸ (arrowAdjoint (ψ a.left a.right a.hom)).comp (ψ a.left a.right a.hom) else 0) -
     (∑ a : Total V, if h : a.right = i then
       h ▸ (ψ a.left a.right a.hom).comp (arrowAdjoint (ψ a.left a.right a.hom)) else 0) -
     (ζ i : ℂ) • LinearMap.id)

theorem toLin'_dTermMatrix {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] [DecidableEq V] {d : V → ℕ}
    (ζ : V → ℝ) (ψ : TauCeti.dimensionRepSpace ℂ V d) (i : V) :
    Matrix.toLin' (dTermMatrix ζ ψ i) =
      (∑ a : Total V, if h : a.left = i then
        h ▸ (arrowAdjoint (ψ a.left a.right a.hom)).comp (ψ a.left a.right a.hom) else 0) -
      (∑ a : Total V, if h : a.right = i then
        h ▸ (ψ a.left a.right a.hom).comp (arrowAdjoint (ψ a.left a.right a.hom)) else 0) -
      (ζ i : ℂ) • LinearMap.id :=
  Matrix.toLin'_toMatrix' _

private theorem isHermitian_finset_sum {m : ℕ} {α : Type*} (s : Finset α)
    (f : α → Matrix (Fin m) (Fin m) ℂ) (hf : ∀ a ∈ s, (f a).IsHermitian) :
    (∑ a ∈ s, f a).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hni ih =>
    rw [Finset.sum_insert hni]
    exact (hf _ (Finset.mem_insert_self _ _)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

theorem isHermitian_dTermMatrix {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] [DecidableEq V] {d : V → ℕ}
    (ζ : V → ℝ) (ψ : TauCeti.dimensionRepSpace ℂ V d) (i : V) :
    (dTermMatrix ζ ψ i).IsHermitian := by
  dsimp only [dTermMatrix]
  simp only [map_sub, map_sum, map_smul, LinearMap.toMatrix'_id]
  refine ((isHermitian_finset_sum Finset.univ _ fun a _ ↦ ?_).sub
    (isHermitian_finset_sum Finset.univ _ fun a _ ↦ ?_)).sub ?_
  · split_ifs with h
    · subst h
      rw [LinearMap.toMatrix'_comp, toMatrix'_arrowAdjoint]
      exact Matrix.isHermitian_conjTranspose_mul_self _
    · simp
  · split_ifs with h
    · subst h
      rw [LinearMap.toMatrix'_comp, toMatrix'_arrowAdjoint]
      exact Matrix.isHermitian_mul_conjTranspose_self _
    · simp
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]

theorem sum_trace_mul_dTermMatrix_spectral {V : Type u} [Quiver.{v} V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] [DecidableEq V] {d : V → ℕ}
    (ζ : V → ℝ) (ψ : TauCeti.dimensionRepSpace ℂ V d)
    (X : HermTuple V d) (hX : ∀ i : V, (X i).IsHermitian) :
    (∑ i : V, ((X i * dTermMatrix ζ ψ i).trace).re) =
      -(∑ a : Total V, ∑ l : Fin (d a.right), ∑ k : Fin (d a.left),
          ‖(((hX a.right).eigenvectorUnitary : Matrix (Fin (d a.right)) (Fin (d a.right)) ℂ)ᴴ *
            LinearMap.toMatrix' (ψ a.left a.right a.hom) *
            ((hX a.left).eigenvectorUnitary :
              Matrix (Fin (d a.left)) (Fin (d a.left)) ℂ)) l k‖ ^ 2 *
          ((hX a.right).eigenvalues l - (hX a.left).eigenvalues k)) -
      ∑ i : V, ζ i * ((X i).trace).re := by
  have hX_dterm (i : V) :
      ((X i * dTermMatrix ζ ψ i).trace).re =
      (∑ a : Total V, if h : a.left = i then
        ((X i * LinearMap.toMatrix'
          (h ▸ (arrowAdjoint (ψ a.left a.right a.hom)).comp
            (ψ a.left a.right a.hom))).trace).re else 0) -
      (∑ a : Total V, if h : a.right = i then
        ((X i * LinearMap.toMatrix'
          (h ▸ (ψ a.left a.right a.hom).comp
            (arrowAdjoint (ψ a.left a.right a.hom)))).trace).re else 0) -
      ζ i * ((X i).trace).re := by
    dsimp only [dTermMatrix]
    simp only [map_sub, map_sum, map_smul, LinearMap.toMatrix'_id, Matrix.mul_sub,
      Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul]
    congr 1; congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ by
      split_ifs <;> simp
  simp_rw [hX_dterm, Finset.sum_sub_distrib]
  have hsumL :
      (∑ i : V, ∑ a : Total V, if h : a.left = i then
        ((X i * LinearMap.toMatrix'
          (h ▸ (arrowAdjoint (ψ a.left a.right a.hom)).comp
            (ψ a.left a.right a.hom))).trace).re else 0) =
      ∑ a : Total V,
        ((LinearMap.toMatrix' (ψ a.left a.right a.hom) * X a.left *
          (LinearMap.toMatrix' (ψ a.left a.right a.hom))ᴴ).trace).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a.left (fun i _ hne ↦ by simp [hne.symm])
      (fun hi ↦ (hi (Finset.mem_univ _)).elim), dite_eq_left rfl]
    congr 1
    rw [LinearMap.toMatrix'_comp, toMatrix'_arrowAdjoint, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hsumR :
      (∑ i : V, ∑ a : Total V, if h : a.right = i then
        ((X i * LinearMap.toMatrix'
          (h ▸ (ψ a.left a.right a.hom).comp
            (arrowAdjoint (ψ a.left a.right a.hom)))).trace).re else 0) =
      ∑ a : Total V,
        ((X a.right * LinearMap.toMatrix' (ψ a.left a.right a.hom) *
          (LinearMap.toMatrix' (ψ a.left a.right a.hom))ᴴ).trace).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a.right (fun i _ hne ↦ by simp [hne.symm])
      (fun hi ↦ (hi (Finset.mem_univ _)).elim), dite_eq_left rfl]
    congr 1
    rw [LinearMap.toMatrix'_comp, toMatrix'_arrowAdjoint, Matrix.mul_assoc]
  rw [hsumL, hsumR]
  have hspec_a (a : Total V) :
      ((X a.right * LinearMap.toMatrix' (ψ a.left a.right a.hom) *
          (LinearMap.toMatrix' (ψ a.left a.right a.hom))ᴴ).trace).re -
        ((LinearMap.toMatrix' (ψ a.left a.right a.hom) * X a.left *
          (LinearMap.toMatrix' (ψ a.left a.right a.hom))ᴴ).trace).re =
      ∑ l : Fin (d a.right), ∑ k : Fin (d a.left),
        ‖(((hX a.right).eigenvectorUnitary : Matrix (Fin (d a.right)) (Fin (d a.right)) ℂ)ᴴ *
          LinearMap.toMatrix' (ψ a.left a.right a.hom) *
          ((hX a.left).eigenvectorUnitary :
            Matrix (Fin (d a.left)) (Fin (d a.left)) ℂ)) l k‖ ^ 2 *
        ((hX a.right).eigenvalues l - (hX a.left).eigenvalues k) := by
    let Uj : Matrix (Fin (d a.right)) (Fin (d a.right)) ℂ := (hX a.right).eigenvectorUnitary
    let Ui : Matrix (Fin (d a.left)) (Fin (d a.left)) ℂ := (hX a.left).eigenvectorUnitary
    let M : Matrix (Fin (d a.right)) (Fin (d a.left)) ℂ :=
      LinearMap.toMatrix' (ψ a.left a.right a.hom)
    let M' : Matrix (Fin (d a.right)) (Fin (d a.left)) ℂ := Ujᴴ * M * Ui
    change ((X a.right * M * Mᴴ).trace).re - ((M * X a.left * Mᴴ).trace).re =
      ∑ l : Fin (d a.right), ∑ k : Fin (d a.left),
        ‖M' l k‖ ^ 2 * ((hX a.right).eigenvalues l - (hX a.left).eigenvalues k)
    have hUj1 : Uj * Ujᴴ = 1 := Unitary.coe_mul_star_self (hX a.right).eigenvectorUnitary
    have hUj2 : Ujᴴ * Uj = 1 := Unitary.coe_star_mul_self (hX a.right).eigenvectorUnitary
    have hUi1 : Ui * Uiᴴ = 1 := Unitary.coe_mul_star_self (hX a.left).eigenvectorUnitary
    have hUi2 : Uiᴴ * Ui = 1 := Unitary.coe_star_mul_self (hX a.left).eigenvectorUnitary
    have hM : M = Uj * M' * Uiᴴ := by
      calc
        M = (Uj * Ujᴴ) * M * (Ui * Uiᴴ) := by rw [hUj1, hUi1, Matrix.one_mul, Matrix.mul_one]
        _ = Uj * (Ujᴴ * M * Ui) * Uiᴴ := by simp only [Matrix.mul_assoc]
    have hXj_eq : X a.right =
        Uj * Matrix.diagonal (fun l ↦ ((hX a.right).eigenvalues l : ℂ)) * Ujᴴ := by
      simpa [Uj] using herm_smul_spectral (hX a.right) 1
    have hXi_eq : X a.left =
        Ui * Matrix.diagonal (fun k ↦ ((hX a.left).eigenvalues k : ℂ)) * Uiᴴ := by
      simpa [Ui] using herm_smul_spectral (hX a.left) 1
    have htr1 :
        ((X a.right * M * Mᴴ).trace).re =
        ∑ l : Fin (d a.right), ∑ k : Fin (d a.left),
          ‖M' l k‖ ^ 2 * (hX a.right).eigenvalues l := by
      have hmul :
          X a.right * M * Mᴴ =
          Uj * (Matrix.diagonal (fun l ↦ ((hX a.right).eigenvalues l : ℂ)) * (M' * M'ᴴ)) * Ujᴴ := by
        conv_lhs => rw [hXj_eq, hM]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uiᴴ Ui, hUi2, Matrix.one_mul,
          ← Matrix.mul_assoc Ujᴴ Uj, hUj2, Matrix.one_mul]
      rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUj2, Matrix.one_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
      simp only [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    have htr2 :
        ((M * X a.left * Mᴴ).trace).re =
        ∑ l : Fin (d a.right), ∑ k : Fin (d a.left),
          ‖M' l k‖ ^ 2 * (hX a.left).eigenvalues k := by
      have hmul :
          M * X a.left * Mᴴ =
          Uj * (M' * Matrix.diagonal (fun k ↦ ((hX a.left).eigenvalues k : ℂ)) * M'ᴴ) * Ujᴴ := by
        conv_lhs => rw [hXi_eq, hM]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uiᴴ Ui, hUi2, Matrix.one_mul]
        conv_lhs =>
          arg 2; arg 2
          rw [← Matrix.mul_assoc Uiᴴ Ui, hUi2, Matrix.one_mul]
      rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUj2, Matrix.one_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, mul_right_comm, Complex.mul_conj', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [htr1, htr2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
  have hsub_sum :
      (∑ a : Total V, ((LinearMap.toMatrix' (ψ a.left a.right a.hom) * X a.left *
          (LinearMap.toMatrix' (ψ a.left a.right a.hom))ᴴ).trace).re) -
        (∑ a : Total V, ((X a.right * LinearMap.toMatrix' (ψ a.left a.right a.hom) *
          (LinearMap.toMatrix' (ψ a.left a.right a.hom))ᴴ).trace).re) =
      -(∑ a : Total V, ∑ l : Fin (d a.right), ∑ k : Fin (d a.left),
          ‖(((hX a.right).eigenvectorUnitary : Matrix (Fin (d a.right)) (Fin (d a.right)) ℂ)ᴴ *
            LinearMap.toMatrix' (ψ a.left a.right a.hom) *
            ((hX a.left).eigenvectorUnitary :
              Matrix (Fin (d a.left)) (Fin (d a.left)) ℂ)) l k‖ ^ 2 *
          ((hX a.right).eigenvalues l - (hX a.left).eigenvalues k)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    linarith [hspec_a a]
  linarith

end NonAbelianKempfNessAux

end Papers.arxiv_2110_06652
