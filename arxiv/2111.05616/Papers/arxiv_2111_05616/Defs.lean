module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Candan Güdücü, Jörg Liesen, Volker
   Mehrmann, Daniel B. Szyld, "On Non-Hermitian Positive (Semi)Definite Linear Algebraic Systems
   Arising from Dissipative Hamiltonian DAEs", arXiv:2111.05616,
   https://arxiv.org/abs/2111.05616, DOI: https://doi.org/10.1137/21m1458594. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Hermitian/Skew-Hermitian Splittings, Bendixson's Theorem, and Linear dHDAE Systems

Foundational carriers and Section 1, Section 2, and Section 4.0 definitions and theorems for
Candan Güdücü, Jörg Liesen, Volker Mehrmann, and Daniel B. Szyld, *On Non-Hermitian Positive
(Semi)Definite Linear Algebraic Systems Arising from Dissipative Hamiltonian DAEs*
(`arXiv:2111.05616v3`):

1. **Hermitian and skew-Hermitian matrix splitting and Bendixson's rectangle theorem**:
   `hermPart`, `skewPart`, unique decomposition $A = H + S$, bridges to
   `Matrix.IsAccretive` and `Matrix.IsStrictlyAccretive`, closure of matrices with positive
   definite Hermitian part under inversion, Bendixson's eigenvalue rectangle, and positive-real
   spectrum.
2. **Linear constant-coefficient dHDAE systems and implicit midpoint discretization**:
   Hamiltonian energy $\mathcal{H}(x) = \frac{1}{2} \mathrm{Re}\langle x, Q^* E x \rangle \ge
   0$, `DHDAESystem`, energy-dissipation balance,
   matrix pencil $\lambda E - (J - R)$ and regularity, implicit midpoint algebraic system
   (4.1)--(4.2), and $\tau \to 0$ convergence $H \to E$, $S \to 0$.

## Main declarations

- **Section 1**: `hermPart`, `skewPart`, `hermPart_add_skewPart`, `eq_hermPart_and_skewPart_iff`,
  `re_inner_toEuclideanLin_eq_hermPart`, `posSemidef_hermPart_iff_isAccretive`,
  `posDef_hermPart_iff_isStrictlyAccretive`, `isUnit_of_posDef_hermPart`, `posDef_hermPart_inv`,
  `isHermitian_neg_I_smul_of_skew`, `spectrum_eq_range_I_mul_of_skew`,
  `bendixson_eigenvalue_rectangle`, `re_pos_of_mem_spectrum_of_posDef`,
  `re_nonneg_of_mem_spectrum_of_posSemidef`.
- **Section 2 & 4.0**: `dhdaeHamiltonian`, `dhdaeHamiltonian_nonneg`, `DHDAESystem`,
  `DHDAESystem.energy`, `DHDAESystem.hasDerivAt_energy`, `DHDAESystem.pencil`,
  `DHDAESystem.IsRegular`, `DHDAESystem.midpointMatrix`, `DHDAESystem.midpointHermPart`,
  `DHDAESystem.midpointSkewPart`, `DHDAESystem.midpointRhs`,
  `DHDAESystem.implicit_midpoint_step_iff`, `DHDAESystem.hermPart_midpointMatrix`,
  `DHDAESystem.skewPart_midpointMatrix`, `DHDAESystem.posSemidef_midpointHermPart`,
  `DHDAESystem.posDef_midpointHermPart_of_posDef_E`,
  `DHDAESystem.posDef_midpointHermPart_of_posDef_R`,
  `DHDAESystem.tendsto_midpointHermPart_nhds_zero`,
  `DHDAESystem.tendsto_midpointSkewPart_nhds_zero`.

## Source correspondence

- `glms.tex`:
  - Section 1, lines 139--146 (equation (1.1), Bendixson--Householder--Wielandt rectangle).
  - Section 2, lines 172--198 (equations (2.1)--(2.4)) and line 240 (regularity of
    $\lambda E - (J - R)$).
  - Section 4, lines 501--515 (equations (4.1)--(4.2), $H \to E$ and $S \to 0$ as
    $\tau \to 0$) and line 580 (inversion of matrices with positive definite Hermitian part).

## Formalization Notes

None.
-/

public section

open Filter Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_05616

/-! ### 1. Hermitian / skew-Hermitian splitting and Bendixson's eigenvalue rectangle theorem -/

section SplittingAndBendixson
variable {I 𝕜 : Type*} [RCLike 𝕜]

/-- The Hermitian part $H = \frac{1}{2}(A + A^*)$ of a square matrix `A`. -/
noncomputable def hermPart (A : Matrix I I 𝕜) : Matrix I I 𝕜 := (2 : 𝕜)⁻¹ • (A + Aᴴ)

/-- Definitional expansion of `hermPart`. -/
theorem hermPart_def (A : Matrix I I 𝕜) : hermPart A = (2 : 𝕜)⁻¹ • (A + Aᴴ) := by rfl

/-- Entrywise evaluation of `hermPart`. -/
@[simp, grind =] theorem hermPart_apply (A : Matrix I I 𝕜) (i j : I) :
    hermPart A i j = (2 : 𝕜)⁻¹ * (A i j + star (A j i)) := by simp [hermPart_def]

/-- The Hermitian part of `0` is `0`. -/
@[simp, grind =] theorem hermPart_zero : hermPart (0 : Matrix I I 𝕜) = 0 := by simp [hermPart_def]

/-- The Hermitian part of `1` is `1` when `[DecidableEq I]`. -/
@[simp, grind =] theorem hermPart_one [DecidableEq I] : hermPart (1 : Matrix I I 𝕜) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [hermPart_apply, ← two_mul]
  · simp [hermPart_apply, h, Ne.symm h]

/-- Additivity of `hermPart`. -/
theorem hermPart_add (A B : Matrix I I 𝕜) : hermPart (A + B) = hermPart A + hermPart B := by
  ext i j; simp [hermPart_apply]; ring

/-- Real scalar homogeneity of `hermPart`. -/
theorem hermPart_real_smul (c : ℝ) (A : Matrix I I 𝕜) :
    hermPart ((c : 𝕜) • A) = (c : 𝕜) • hermPart A := by
  ext i j
  simp [hermPart_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, RCLike.star_def]
  ring

/-- For every square matrix `A`, `hermPart A` is Hermitian. -/
theorem isHermitian_hermPart (A : Matrix I I 𝕜) : (hermPart A).IsHermitian := by
  rw [Matrix.IsHermitian, hermPart_def, conjTranspose_smul, conjTranspose_add,
    conjTranspose_conjTranspose, star_inv₀, star_ofNat, add_comm]

/-- The skew-Hermitian part $S = \frac{1}{2}(A - A^*)$ of a square matrix `A`. -/
noncomputable def skewPart (A : Matrix I I 𝕜) : Matrix I I 𝕜 := (2 : 𝕜)⁻¹ • (A - Aᴴ)

/-- Definitional expansion of `skewPart`. -/
theorem skewPart_def (A : Matrix I I 𝕜) : skewPart A = (2 : 𝕜)⁻¹ • (A - Aᴴ) := by rfl

/-- Entrywise evaluation of `skewPart`. -/
@[simp, grind =] theorem skewPart_apply (A : Matrix I I 𝕜) (i j : I) :
    skewPart A i j = (2 : 𝕜)⁻¹ * (A i j - star (A j i)) := by simp [skewPart_def]

/-- The skew-Hermitian part of `0` is `0`. -/
@[simp, grind =] theorem skewPart_zero : skewPart (0 : Matrix I I 𝕜) = 0 := by simp [skewPart_def]

/-- The skew-Hermitian part of `1` is `0` when `[DecidableEq I]`. -/
@[simp, grind =] theorem skewPart_one [DecidableEq I] : skewPart (1 : Matrix I I 𝕜) = 0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [skewPart_apply]
  · simp [skewPart_apply, h, Ne.symm h]

/-- Additivity of `skewPart`. -/
theorem skewPart_add (A B : Matrix I I 𝕜) : skewPart (A + B) = skewPart A + skewPart B := by
  ext i j; simp [skewPart_apply]; ring

/-- Real scalar homogeneity of `skewPart`. -/
theorem skewPart_real_smul (c : ℝ) (A : Matrix I I 𝕜) :
    skewPart ((c : 𝕜) • A) = (c : 𝕜) • skewPart A := by
  ext i j
  simp [skewPart_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, RCLike.star_def]
  ring

/-- Conjugate transposition negates `skewPart A`. -/
theorem conjTranspose_skewPart (A : Matrix I I 𝕜) : (skewPart A)ᴴ = -skewPart A := by
  ext i j; simp [skewPart_apply]; ring

/-- Skew-Hermiticity `skewPart A = -(skewPart A)ᴴ`. -/
theorem skewPart_eq_neg_conjTranspose (A : Matrix I I 𝕜) : skewPart A = -(skewPart A)ᴴ := by
  rw [conjTranspose_skewPart, neg_neg]

/-- Fundamental splitting $A = H + S$. -/
theorem hermPart_add_skewPart (A : Matrix I I 𝕜) : hermPart A + skewPart A = A := by
  ext i j
  simp only [Matrix.add_apply, hermPart_apply, skewPart_apply]
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  field_simp [h2]; ring

/-- Uniqueness of the Hermitian / skew-Hermitian decomposition $A = H + S$. -/
theorem eq_hermPart_and_skewPart_iff {A H S : Matrix I I 𝕜} :
    (H.IsHermitian ∧ S = -Sᴴ ∧ A = H + S) ↔ (H = hermPart A ∧ S = skewPart A) := by
  refine ⟨fun ⟨hH, hS, hA⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hSh : Sᴴ = -S := by
      conv_lhs => rw [hS]; rw [conjTranspose_neg, conjTranspose_conjTranspose]
    have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
    refine ⟨?_, ?_⟩
    · rw [hA, hermPart_def, conjTranspose_add, hH.eq, hSh]
      ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
      field_simp [h2]; ring
    · rw [hA, skewPart_def, conjTranspose_add, hH.eq, hSh]
      ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
        smul_eq_mul]
      field_simp [h2]; ring
  · subst h1 h2
    exact ⟨isHermitian_hermPart A, skewPart_eq_neg_conjTranspose A, (hermPart_add_skewPart A).symm⟩

/-- Recovering `H` as `hermPart (H + S)` when `H` is Hermitian and `S = -Sᴴ`. -/
theorem hermPart_add_of_isHermitian_of_skew {H S : Matrix I I 𝕜}
    (hH : H.IsHermitian) (hS : S = -Sᴴ) : hermPart (H + S) = H :=
  ((eq_hermPart_and_skewPart_iff.mp ⟨hH, hS, rfl⟩).1).symm

/-- Recovering `S` as `skewPart (H + S)` when `H` is Hermitian and `S = -Sᴴ`. -/
theorem skewPart_add_of_isHermitian_of_skew {H S : Matrix I I 𝕜}
    (hH : H.IsHermitian) (hS : S = -Sᴴ) : skewPart (H + S) = S :=
  ((eq_hermPart_and_skewPart_iff.mp ⟨hH, hS, rfl⟩).2).symm

private lemma hermPart_two_smul_eq (A : Matrix I I 𝕜) :
    (2 : ℝ) • hermPart A = A + Aᴴ := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), hermPart_def, smul_smul]
  have h2 : ((2 : ℝ) : 𝕜) * (2 : 𝕜)⁻¹ = 1 := by push_cast; exact mul_inv_cancel₀ two_ne_zero
  rw [h2, one_smul]

section FintypeAccretive
variable [Fintype I] [DecidableEq I]

/-- Real part of the Euclidean quadratic form depends only on `hermPart A`. -/
theorem re_inner_toEuclideanLin_eq_hermPart (A : Matrix I I 𝕜) (x : EuclideanSpace 𝕜 I) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = RCLike.re ⟪x, (hermPart A).toEuclideanLin x⟫_𝕜 := by
  have hadj : RCLike.re ⟪x, Aᴴ.toEuclideanLin x⟫_𝕜 = RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      ← RCLike.conj_re, inner_conj_symm]
  have htwo : (2 : 𝕜)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : 𝕜) := by push_cast; rfl
  rw [hermPart_def, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    inner_smul_right, inner_add_right, htwo, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re,
    map_add, hadj]
  ring

/-- `hermPart A` is positive semidefinite iff `A` is accretive. -/
theorem posSemidef_hermPart_iff_isAccretive (A : Matrix I I 𝕜) :
    (hermPart A).PosSemidef ↔ A.IsAccretive := by
  rw [Matrix.isAccretive_iff_posSemidef_add_conjTranspose, ← hermPart_two_smul_eq A]
  refine ⟨fun h ↦ h.smul (by positivity), fun h ↦ ?_⟩
  simpa [smul_smul] using h.smul (show (0 : ℝ) ≤ 2⁻¹ by positivity)

/-- `hermPart A` is positive definite iff `A` is strictly accretive. -/
theorem posDef_hermPart_iff_isStrictlyAccretive (A : Matrix I I 𝕜) :
    (hermPart A).PosDef ↔ A.IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose, ← hermPart_two_smul_eq A]
  refine ⟨fun h ↦ h.smul zero_lt_two, fun h ↦ ?_⟩
  simpa [smul_smul] using h.smul (show (0 : ℝ) < 2⁻¹ by positivity)

/-- Every matrix with positive definite Hermitian part is nonsingular. -/
theorem isUnit_of_posDef_hermPart {A : Matrix I I 𝕜} (hA : (hermPart A).PosDef) : IsUnit A :=
  ((posDef_hermPart_iff_isStrictlyAccretive A).mp hA).isUnit

/-- **Johnson's inversion theorem** (`[Joh72, p. 10]`): if `hermPart A` is positive definite, then
`hermPart A⁻¹` is also positive definite. -/
theorem posDef_hermPart_inv {A : Matrix I I 𝕜} (hA : (hermPart A).PosDef) :
    (hermPart A⁻¹).PosDef :=
  (posDef_hermPart_iff_isStrictlyAccretive A⁻¹).mpr
    (((posDef_hermPart_iff_isStrictlyAccretive A).mp hA).inv)
end FintypeAccretive

section ComplexBendixson

/-- For a complex skew-Hermitian matrix `S = -Sᴴ`, `-i • S` is Hermitian. -/
theorem isHermitian_neg_I_smul_of_skew {J : Type*} {S : Matrix J J ℂ} (hS : S = -Sᴴ) :
    ((-Complex.I) • S).IsHermitian := by
  have hSh : Sᴴ = -S := by conv_lhs => rw [hS]; rw [conjTranspose_neg, conjTranspose_conjTranspose]
  rw [Matrix.IsHermitian, conjTranspose_smul, hSh]
  ext i j; simp

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The spectrum of a skew-Hermitian complex matrix `S = -Sᴴ` equals `{i * ω_k}` where `ω_k` are
the real eigenvalues of `-i • S`. -/
theorem spectrum_eq_range_I_mul_of_skew {S : Matrix J J ℂ} (hS : S = -Sᴴ) :
    spectrum ℂ S =
      Set.range (fun k : J ↦ Complex.I * ((isHermitian_neg_I_smul_of_skew hS).eigenvalues k : ℂ)) :=
  by
  let hB := isHermitian_neg_I_smul_of_skew hS
  let U := hB.eigenvectorUnitary
  have hSB : S = Complex.I • ((-Complex.I) • S) := by
    rw [smul_smul, show Complex.I * -Complex.I = (1 : ℂ) by simp, one_smul]
  have hspecB : ((-Complex.I) • S) = (U : Matrix J J ℂ) *
      diagonal (fun k ↦ (hB.eigenvalues k : ℂ)) * ((star U : unitaryGroup J ℂ) : Matrix J J ℂ) :=
    hB.spectral_theorem
  have hS_diag : S = (U : Matrix J J ℂ) *
      diagonal (fun k ↦ Complex.I * (hB.eigenvalues k : ℂ)) *
        ((star U : unitaryGroup J ℂ) : Matrix J J ℂ) := by
    conv_lhs => rw [hSB, hspecB]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; rfl
  ext μ; rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
  have hsub : algebraMap ℂ (Matrix J J ℂ) μ - S =
      (U : Matrix J J ℂ) * diagonal (fun k ↦ μ - Complex.I * (hB.eigenvalues k : ℂ)) *
        ((star U : unitaryGroup J ℂ) : Matrix J J ℂ) := by
    conv_lhs => rw [hS_diag]
    have h1 : algebraMap ℂ (Matrix J J ℂ) μ =
        (U : Matrix J J ℂ) * diagonal (fun _ ↦ μ) *
          ((star U : unitaryGroup J ℂ) : Matrix J J ℂ) := by
      rw [show diagonal (fun _ : J ↦ μ) = algebraMap ℂ (Matrix J J ℂ) μ by
        ext r s; by_cases hrs : r = s <;> simp [Algebra.algebraMap_eq_smul_one, hrs]]
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Unitary.coe_mul_star_self U]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← diagonal_sub]
  rw [hsub, det_mul, det_mul, mul_right_comm, ← det_mul, Unitary.coe_mul_star_self U, det_one,
    one_mul, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  push Not
  constructor
  · rintro ⟨k, -, hk⟩; exact ⟨k, (sub_eq_zero.mp hk).symm⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, Finset.mem_univ k, sub_self _⟩

private lemma herm_quad_mem_Icc {M : Matrix J J ℂ} (hM : M.IsHermitian)
    {v : EuclideanSpace ℂ J} (hv : ‖v‖ = 1) :
    (⟪v, M.toEuclideanLin v⟫_ℂ).im = 0 ∧
      sInf (Set.range hM.eigenvalues) ≤ (⟪v, M.toEuclideanLin v⟫_ℂ).re ∧
      (⟪v, M.toEuclideanLin v⟫_ℂ).re ≤ sSup (Set.range hM.eigenvalues) := by
  let U := hM.eigenvectorUnitary
  let Us : Matrix J J ℂ := ((star U : unitaryGroup J ℂ) : Matrix J J ℂ)
  let w : EuclideanSpace ℂ J := Us.toEuclideanLin v
  have hw_norm : ∑ k : J, ‖w.ofLp k‖ ^ 2 = 1 := by
    have hww : ⟪w, w⟫_ℂ = 1 := by
      dsimp only [w]
      rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
      have hUsU : Usᴴ * Us = 1 := by
        dsimp only [Us]
        simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hUsU, toLpLin_one,
        LinearMap.id_apply, inner_self_eq_norm_sq_to_K, hv]
      norm_num
    have hre := congr_arg Complex.re hww
    rw [inner_self_eq_norm_sq_to_K] at hre
    have hsq : (((‖w‖ : ℝ) : ℂ) ^ 2).re = ‖w‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    change (((‖w‖ : ℝ) : ℂ) ^ 2).re = 1 at hre
    rw [hsq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)] at hre
    exact hre
  have hquad : ⟪v, M.toEuclideanLin v⟫_ℂ =
      ∑ k : J, ((hM.eigenvalues k * ‖w.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
    have hspec : M = (U : Matrix J J ℂ) * diagonal (fun k ↦ (hM.eigenvalues k : ℂ)) * Us :=
      hM.spectral_theorem
    conv_lhs => rw [hspec]
    have hUadj : ((U : Matrix J J ℂ)).toEuclideanLin.adjoint = Us.toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]; rfl
    have hmul : ((U : Matrix J J ℂ) * diagonal (fun k ↦ (hM.eigenvalues k : ℂ)) *
        Us).toEuclideanLin v = ((U : Matrix J J ℂ)).toEuclideanLin
          ((diagonal fun k ↦ (hM.eigenvalues k : ℂ)).toEuclideanLin w) := by
      dsimp only [w]; simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, ← LinearMap.adjoint_inner_left, hUadj]
    change ⟪w, (diagonal fun k ↦ (hM.eigenvalues k : ℂ)).toEuclideanLin w⟫_ℂ = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, RCLike.inner_apply]
    rw [show (hM.eigenvalues k : ℂ) * w.ofLp k * (starRingEnd ℂ) (w.ofLp k) =
      (hM.eigenvalues k : ℂ) * (w.ofLp k * (starRingEnd ℂ) (w.ofLp k)) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hre_eq : (⟪v, M.toEuclideanLin v⟫_ℂ).re = ∑ k : J, hM.eigenvalues k * ‖w.ofLp k‖ ^ 2 := by
    rw [hquad, Complex.re_sum]; simp only [Complex.ofReal_re]
  have him_eq : (⟪v, M.toEuclideanLin v⟫_ℂ).im = 0 := by
    rw [hquad, Complex.im_sum]; simp only [Complex.ofReal_im, Finset.sum_const_zero]
  have hfin := Set.finite_range hM.eigenvalues
  refine ⟨him_eq, ?_, ?_⟩
  · rw [hre_eq]
    calc sInf (Set.range hM.eigenvalues)
        = sInf (Set.range hM.eigenvalues) * ∑ k : J, ‖w.ofLp k‖ ^ 2 := by rw [hw_norm, mul_one]
      _ = ∑ k : J, sInf (Set.range hM.eigenvalues) * ‖w.ofLp k‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ k : J, hM.eigenvalues k * ‖w.ofLp k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (csInf_le hfin.bddBelow ⟨k, rfl⟩) (sq_nonneg _)
  · rw [hre_eq]
    calc ∑ k : J, hM.eigenvalues k * ‖w.ofLp k‖ ^ 2
        ≤ ∑ k : J, sSup (Set.range hM.eigenvalues) * ‖w.ofLp k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
            (le_csSup hfin.bddAbove ⟨k, rfl⟩) (sq_nonneg _)
      _ = sSup (Set.range hM.eigenvalues) * ∑ k : J, ‖w.ofLp k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = sSup (Set.range hM.eigenvalues) := by rw [hw_norm, mul_one]

/-- **Bendixson's eigenvalue rectangle theorem** (`[Ben1902]`, `[Hou64, p. 69]`): for
$A = H + S \in \mathbb{C}^{J,J}$ with $H = H^*$ and $S = -S^*$, every eigenvalue $\mu$ of $A$ lies
in the closed rectangle $[\lambda_{\min}(H), \lambda_{\max}(H)] +
i [\lambda_{\min}(-i S), \lambda_{\max}(-i S)]$. -/
theorem bendixson_eigenvalue_rectangle {H S : Matrix J J ℂ} (hH : H.IsHermitian)
    (hS : S = -Sᴴ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (H + S)) :
    sInf (Set.range hH.eigenvalues) ≤ μ.re ∧
      μ.re ≤ sSup (Set.range hH.eigenvalues) ∧
      sInf (Set.range (isHermitian_neg_I_smul_of_skew hS).eigenvalues) ≤ μ.im ∧
      μ.im ≤ sSup (Set.range (isHermitian_neg_I_smul_of_skew hS).eigenvalues) := by
  have hdet0 : ((algebraMap ℂ (Matrix J J ℂ) μ - (H + S)).det) = 0 := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
    exact hμ
  obtain ⟨v0, hv0_ne, hv0_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let u0 : EuclideanSpace ℂ J := WithLp.toLp 2 v0
  have hu0_ne : u0 ≠ 0 := fun h ↦ hv0_ne (congr_arg WithLp.ofLp h)
  have hnorm_pos : 0 < ‖u0‖ := norm_pos_iff.mpr hu0_ne
  let v : EuclideanSpace ℂ J := ((‖u0‖ : ℂ)⁻¹) • u0
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos,
      inv_mul_cancel₀ hnorm_pos.ne']
  have heig : (H + S).toEuclideanLin v = μ • v := by
    have hu0 : (H + S).toEuclideanLin u0 = μ • u0 := by
      apply WithLp.ofLp_injective 2; ext k
      have hk := congr_fun hv0_ker k
      simp only [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
        Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hk
      exact hk.symm
    dsimp only [v]; rw [map_smul, hu0, smul_comm]
  have hray : ⟪v, (H + S).toEuclideanLin v⟫_ℂ = μ := by
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]; simp
  have hsplit : μ = ⟪v, H.toEuclideanLin v⟫_ℂ +
      Complex.I * ⟪v, ((-Complex.I) • S).toEuclideanLin v⟫_ℂ := by
    rw [← hray, map_add, LinearMap.add_apply, inner_add_right]
    congr 1
    rw [LinearEquiv.map_smul, LinearMap.smul_apply, inner_smul_right, ← mul_assoc,
      show Complex.I * -Complex.I = (1 : ℂ) by simp, one_mul]
  obtain ⟨hHim, hHlo, hHhi⟩ := herm_quad_mem_Icc hH hv_norm
  obtain ⟨hSim, hSlo, hShi⟩ := herm_quad_mem_Icc (isHermitian_neg_I_smul_of_skew hS) hv_norm
  have hre : μ.re = (⟪v, H.toEuclideanLin v⟫_ℂ).re := by
    have h1 := congr_arg Complex.re hsplit
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      hSim, sub_zero, add_zero] at h1
    exact h1
  have him : μ.im = (⟪v, ((-Complex.I) • S).toEuclideanLin v⟫_ℂ).re := by
    have h1 := congr_arg Complex.im hsplit
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      hHim, zero_add] at h1
    exact h1
  exact ⟨hre ▸ hHlo, hre ▸ hHhi, him ▸ hSlo, him ▸ hShi⟩

/-- When $H > 0$ and $S = -S^*$, every eigenvalue of $H + S$ has strictly positive real part. -/
theorem re_pos_of_mem_spectrum_of_posDef {H S : Matrix J J ℂ} (hH : H.PosDef) (hS : S = -Sᴴ)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (H + S)) : 0 < μ.re := by
  rcases isEmpty_or_nonempty J with hEmpty | hNonempty
  · exfalso; rw [spectrum.mem_iff] at hμ
    have heq : algebraMap ℂ (Matrix J J ℂ) μ - (H + S) = (1 : Matrix J J ℂ) :=
      Subsingleton.elim _ _
    exact hμ (heq ▸ isUnit_one)
  · obtain ⟨i, hi⟩ := (Set.finite_range hH.isHermitian.eigenvalues).isCompact.sInf_mem
      (Set.range_nonempty _)
    exact lt_of_lt_of_le (hi ▸ hH.eigenvalues_pos i)
      (bendixson_eigenvalue_rectangle hH.isHermitian hS hμ).1

/-- When $H \ge 0$ and $S = -S^*$, every eigenvalue of $H + S$ has nonnegative real part. -/
theorem re_nonneg_of_mem_spectrum_of_posSemidef {H S : Matrix J J ℂ} (hH : H.PosSemidef)
    (hS : S = -Sᴴ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (H + S)) : 0 ≤ μ.re := by
  rcases isEmpty_or_nonempty J with hEmpty | hNonempty
  · exfalso; rw [spectrum.mem_iff] at hμ
    have heq : algebraMap ℂ (Matrix J J ℂ) μ - (H + S) = (1 : Matrix J J ℂ) :=
      Subsingleton.elim _ _
    exact hμ (heq ▸ isUnit_one)
  · obtain ⟨i, hi⟩ := (Set.finite_range hH.isHermitian.eigenvalues).isCompact.sInf_mem
      (Set.range_nonempty _)
    exact le_trans (hi ▸ hH.eigenvalues_nonneg i)
      (bendixson_eigenvalue_rectangle hH.isHermitian hS hμ).1
end ComplexBendixson
end SplittingAndBendixson

/-! ### 2. Linear constant-coefficient dHDAE systems and implicit midpoint discretization -/

section DHDAEHamiltonian
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Hamiltonian energy $\mathcal{H}(x) = \frac{1}{2} \mathrm{Re}\langle x, Q^* E x \rangle$
associated with $E \dot{x} = (J - R) Q x + f$. -/
noncomputable def dhdaeHamiltonian (E Q : Matrix I I 𝕜) (x : EuclideanSpace 𝕜 I) : ℝ :=
  (1 / 2 : ℝ) * RCLike.re ⟪x, (Qᴴ * E).toEuclideanLin x⟫_𝕜

/-- Definitional formula for `dhdaeHamiltonian`. -/
theorem dhdaeHamiltonian_def (E Q : Matrix I I 𝕜) (x : EuclideanSpace 𝕜 I) :
    dhdaeHamiltonian E Q x = (1 / 2 : ℝ) * RCLike.re ⟪x, (Qᴴ * E).toEuclideanLin x⟫_𝕜 := by rfl

/-- At `x = 0`, `dhdaeHamiltonian E Q 0 = 0`. -/
@[simp, grind =] theorem dhdaeHamiltonian_zero (E Q : Matrix I I 𝕜) :
    dhdaeHamiltonian E Q 0 = 0 := by simp [dhdaeHamiltonian_def]

/-- Under $Q^* E \ge 0$, $\mathcal{H}(x) = \frac{1}{2} \|x\|_{Q^* E}^2$. -/
theorem dhdaeHamiltonian_eq_half_energyNorm_sq {E Q : Matrix I I 𝕜} (hQE : (Qᴴ * E).PosSemidef)
    (x : EuclideanSpace 𝕜 I) :
    dhdaeHamiltonian E Q x = (1 / 2 : ℝ) * (Qᴴ * E).energyNorm x ^ 2 := by
  have hnn : 0 ≤ RCLike.re ⟪x, (Qᴴ * E).toEuclideanLin x⟫_𝕜 := by
    have hdot : ⟪x, (Qᴴ * E).toEuclideanLin x⟫_𝕜 = star x.ofLp ⬝ᵥ (Qᴴ * E) *ᵥ x.ofLp := by
      simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, RCLike.inner_apply,
        ← RCLike.star_def, dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hdot]
    exact hQE.re_dotProduct_nonneg x.ofLp
  rw [dhdaeHamiltonian_def, Matrix.energyNorm_def, Real.sq_sqrt hnn]

/-- Under $Q^* E \ge 0$, $\mathcal{H}(x) \ge 0$ for all states $x$. -/
theorem dhdaeHamiltonian_nonneg {E Q : Matrix I I 𝕜} (hQE : (Qᴴ * E).PosSemidef)
    (x : EuclideanSpace 𝕜 I) : 0 ≤ dhdaeHamiltonian E Q x := by
  rw [dhdaeHamiltonian_eq_half_energyNorm_sq hQE]; positivity
end DHDAEHamiltonian

/-- A constant-coefficient linear dissipative Hamiltonian DAE system
$E \dot{x} = (J - R) x + f$ with $E = E^* \ge 0$, $J = -J^*$, and $R = R^* \ge 0$. -/
@[ext]
structure DHDAESystem (I 𝕜 : Type*) [Fintype I] [DecidableEq I] [RCLike 𝕜] where
  /-- Flow matrix $E = E^* \ge 0$. -/
  E : Matrix I I 𝕜
  /-- Skew-Hermitian structure matrix $J = -J^*$. -/
  J : Matrix I I 𝕜
  /-- Hermitian positive semidefinite dissipation matrix $R = R^* \ge 0$. -/
  R : Matrix I I 𝕜
  /-- Positive semidefiniteness of the flow matrix $E$. -/
  posSemidef_E : E.PosSemidef
  /-- Skew-Hermiticity of the structure matrix $J^* = -J$ (equivalently $J = -J^*$). -/
  conjTranspose_J : Jᴴ = -J
  /-- Positive semidefiniteness of the dissipation matrix $R$. -/
  posSemidef_R : R.PosSemidef

namespace DHDAESystem
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜] (sys : DHDAESystem I 𝕜)

/-- Hermiticity of the flow matrix `sys.E`. -/
theorem isHermitian_E : sys.E.IsHermitian := sys.posSemidef_E.isHermitian

/-- Hermiticity of the dissipation matrix `sys.R`. -/
theorem isHermitian_R : sys.R.IsHermitian := sys.posSemidef_R.isHermitian

/-- Skew-Hermiticity `sys.J = -sys.Jᴴ`. -/
theorem skew_J : sys.J = -sys.Jᴴ := by
  rw [sys.conjTranspose_J, neg_neg]

/-- Hamiltonian energy $\mathcal{H}(x) = \frac{1}{2} \mathrm{Re}\langle x, E x \rangle$
(`Q = I`). -/
noncomputable def energy (x : EuclideanSpace 𝕜 I) : ℝ := dhdaeHamiltonian sys.E 1 x

/-- Definitional expansion of `DHDAESystem.energy`. -/
theorem energy_def (x : EuclideanSpace 𝕜 I) :
    sys.energy x = (1 / 2 : ℝ) * RCLike.re ⟪x, sys.E.toEuclideanLin x⟫_𝕜 := by
  simp [energy, dhdaeHamiltonian_def]

/-- Nonnegativity $\mathcal{H}(x) \ge 0$ for all states `x`. -/
theorem energy_nonneg (x : EuclideanSpace 𝕜 I) : 0 ≤ sys.energy x :=
  dhdaeHamiltonian_nonneg (by simpa using sys.posSemidef_E) x

/-- Power-balance / dissipation identity along any differentiable solution of
$E \dot{x}(t) = (J - R) x(t) + f$:
$\frac{d}{dt}\mathcal{H}(x(t)) = -\mathrm{Re}\langle x(t), R x(t) \rangle +
\mathrm{Re}\langle x(t), f \rangle$. -/
theorem hasDerivAt_energy {x : ℝ → EuclideanSpace 𝕜 I} {x' f : EuclideanSpace 𝕜 I} {t : ℝ}
    (hx : HasDerivAt x x' t)
    (heq : sys.E.toEuclideanLin x' = (sys.J - sys.R).toEuclideanLin (x t) + f) :
    HasDerivAt (fun s ↦ sys.energy (x s))
      (-RCLike.re ⟪x t, sys.R.toEuclideanLin (x t)⟫_𝕜 + RCLike.re ⟪x t, f⟫_𝕜) t := by
  let L : EuclideanSpace 𝕜 I →L[ℝ] EuclideanSpace 𝕜 I :=
    (1 / 2 : ℝ) • LinearMap.toContinuousLinearMap (sys.E.toEuclideanLin.restrictScalars ℝ)
  have hLx : HasDerivAt (fun s ↦ L (x s)) (L x') t :=
    ContinuousLinearMap.hasFDerivAt L |>.comp_hasDerivAt t hx
  have hinner : HasDerivAt (fun s ↦ ⟪x s, L (x s)⟫_ℝ) (⟪x t, L x'⟫_ℝ + ⟪x', L (x t)⟫_ℝ) t :=
    HasDerivAt.inner ℝ hx hLx
  have hsymm : RCLike.re ⟪x', sys.E.toEuclideanLin (x t)⟫_𝕜 =
      RCLike.re ⟪x t, sys.E.toEuclideanLin x'⟫_𝕜 := by
    rw [← RCLike.conj_re, inner_conj_symm, ← LinearMap.adjoint_inner_right,
      ← toEuclideanLin_conjTranspose_eq_adjoint, sys.isHermitian_E.eq]
  have hJ0 : RCLike.re ⟪x t, sys.J.toEuclideanLin (x t)⟫_𝕜 = 0 := by
    have h1 : RCLike.re ⟪x t, sys.J.toEuclideanLin (x t)⟫_𝕜 =
        -RCLike.re ⟪x t, sys.J.toEuclideanLin (x t)⟫_𝕜 := by
      conv_lhs => rw [sys.skew_J]
      rw [map_neg, LinearMap.neg_apply, inner_neg_right, map_neg,
        toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
        ← RCLike.conj_re, inner_conj_symm]
    linarith
  have hval : (1 / 2 : ℝ) * RCLike.re ⟪x t, sys.E.toEuclideanLin x'⟫_𝕜 +
      (1 / 2 : ℝ) * RCLike.re ⟪x', sys.E.toEuclideanLin (x t)⟫_𝕜 =
      -RCLike.re ⟪x t, sys.R.toEuclideanLin (x t)⟫_𝕜 + RCLike.re ⟪x t, f⟫_𝕜 := by
    rw [hsymm, heq, map_sub, LinearMap.sub_apply, inner_add_right, inner_sub_right,
      map_add, map_sub, hJ0]
    ring
  have hre_inner : ∀ u v : EuclideanSpace 𝕜 I, ⟪u, v⟫_ℝ = RCLike.re ⟪u, v⟫_𝕜 := fun u v ↦ by
    simp [PiLp.inner_apply, real_inner_eq_re_inner]
  have hfun : (fun s ↦ ⟪x s, L (x s)⟫_ℝ) = (fun s ↦ sys.energy (x s)) := by
    ext s; rw [energy_def]
    change ⟪x s, (1 / 2 : ℝ) • sys.E.toEuclideanLin (x s)⟫_ℝ = _
    rw [real_inner_smul_right, hre_inner]
  have hderiv_eq : ⟪x t, L x'⟫_ℝ + ⟪x', L (x t)⟫_ℝ =
      -RCLike.re ⟪x t, sys.R.toEuclideanLin (x t)⟫_𝕜 + RCLike.re ⟪x t, f⟫_𝕜 := by
    change ⟪x t, (1 / 2 : ℝ) • sys.E.toEuclideanLin x'⟫_ℝ +
        ⟪x', (1 / 2 : ℝ) • sys.E.toEuclideanLin (x t)⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_smul_right, hre_inner, hre_inner, hval]
  rwa [hfun, hderiv_eq] at hinner

/-- Associated matrix pencil $P(\lambda) = \lambda E - (J - R)$ of `sys`. -/
def pencil (lam : 𝕜) : Matrix I I 𝕜 := lam • sys.E - (sys.J - sys.R)

/-- Definitional expansion of `DHDAESystem.pencil`. -/
theorem pencil_def (lam : 𝕜) : sys.pencil lam = lam • sys.E - (sys.J - sys.R) := by rfl

/-- Entrywise formula for `DHDAESystem.pencil`. -/
@[simp, grind =] theorem pencil_apply (lam : 𝕜) (i j : I) :
    sys.pencil lam i j = lam * sys.E i j - (sys.J i j - sys.R i j) := by simp [pencil_def]

/-- The pencil $\lambda E - (J - R)$ is regular if `IsUnit (sys.pencil lam)` for some `lam`. -/
def IsRegular : Prop := ∃ lam : 𝕜, IsUnit (sys.pencil lam)

/-- Definitional formula for `DHDAESystem.IsRegular`. -/
theorem isRegular_def : sys.IsRegular ↔ ∃ lam : 𝕜, IsUnit (sys.pencil lam) := by rfl

/-- Simplification characterization of `DHDAESystem.IsRegular`. -/
@[simp, grind =] theorem isRegular_iff :
    sys.IsRegular ↔ ∃ lam : 𝕜, IsUnit (sys.pencil lam) := by rfl

/-- Implicit midpoint system matrix $A_\tau = E + \frac{\tau}{2}(R - J)$. -/
noncomputable def midpointMatrix (τ : ℝ) : Matrix I I 𝕜 :=
  sys.E + ((τ / 2 : ℝ) : 𝕜) • (sys.R - sys.J)

/-- Definitional formula for `DHDAESystem.midpointMatrix`. -/
theorem midpointMatrix_def (τ : ℝ) :
    sys.midpointMatrix τ = sys.E + ((τ / 2 : ℝ) : 𝕜) • (sys.R - sys.J) := by rfl

/-- Hermitian part $H_\tau = E + \frac{\tau}{2} R$ of `sys.midpointMatrix τ`. -/
noncomputable def midpointHermPart (τ : ℝ) : Matrix I I 𝕜 :=
  sys.E + ((τ / 2 : ℝ) : 𝕜) • sys.R

/-- Definitional formula for `DHDAESystem.midpointHermPart`. -/
theorem midpointHermPart_def (τ : ℝ) :
    sys.midpointHermPart τ = sys.E + ((τ / 2 : ℝ) : 𝕜) • sys.R := by rfl

/-- Skew-Hermitian part $S_\tau = -\frac{\tau}{2} J$ of `sys.midpointMatrix τ`. -/
noncomputable def midpointSkewPart (τ : ℝ) : Matrix I I 𝕜 :=
  -(((τ / 2 : ℝ) : 𝕜) • sys.J)

/-- Definitional formula for `DHDAESystem.midpointSkewPart`. -/
theorem midpointSkewPart_def (τ : ℝ) :
    sys.midpointSkewPart τ = -(((τ / 2 : ℝ) : 𝕜) • sys.J) := by rfl

/-- Right-hand side $b(x_k, \tau) = (E + \frac{\tau}{2}(J - R)) x_k + \tau f_{k+1/2}$ of the
implicit midpoint step. -/
noncomputable def midpointRhs (τ : ℝ) (x_k f_mid : EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I :=
  (sys.E + ((τ / 2 : ℝ) : 𝕜) • (sys.J - sys.R)).toEuclideanLin x_k + (τ : 𝕜) • f_mid

/-- Definitional formula for `DHDAESystem.midpointRhs`. -/
theorem midpointRhs_def (τ : ℝ) (x_k f_mid : EuclideanSpace 𝕜 I) :
    sys.midpointRhs τ x_k f_mid =
      (sys.E + ((τ / 2 : ℝ) : 𝕜) • (sys.J - sys.R)).toEuclideanLin x_k + (τ : 𝕜) • f_mid := by
  rfl

/-- Exact algebraic equivalence between the implicit midpoint rule
$E \frac{x_{k+1} - x_k}{\tau} = (J - R) \frac{x_{k+1} + x_k}{2} + f_{k+1/2}$ and the linear
system $(E + \frac{\tau}{2}(R - J)) x_{k+1} = b(x_k, \tau)$. -/
theorem implicit_midpoint_step_iff {τ : ℝ} (hτ : τ ≠ 0)
    (x_next x_k f_mid : EuclideanSpace 𝕜 I) :
    sys.E.toEuclideanLin (((τ : 𝕜)⁻¹) • (x_next - x_k)) =
      (sys.J - sys.R).toEuclideanLin (((2 : 𝕜)⁻¹) • (x_next + x_k)) + f_mid ↔
      (sys.midpointMatrix τ).toEuclideanLin x_next = sys.midpointRhs τ x_k f_mid := by
  have hτ_k : (τ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hτ
  have hhalf : ((τ / 2 : ℝ) : 𝕜) = (τ : 𝕜) * (2 : 𝕜)⁻¹ := by push_cast; ring
  have hinv2 : (τ : 𝕜)⁻¹ * ((τ / 2 : ℝ) : 𝕜) = (2 : 𝕜)⁻¹ := by
    rw [hhalf, ← mul_assoc, inv_mul_cancel₀ hτ_k, one_mul]
  constructor
  · intro h
    have hmul := congr_arg ((τ : 𝕜) • ·) h
    rw [midpointMatrix_def, midpointRhs_def]
    simp only [map_add, LinearMap.map_smul, LinearEquiv.map_smul, map_sub, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, smul_add, smul_sub, smul_smul,
      mul_inv_cancel₀ hτ_k, one_smul, ← hhalf] at hmul ⊢
    calc sys.E.toEuclideanLin x_next +
          (((τ / 2 : ℝ) : 𝕜) • sys.R.toEuclideanLin x_next -
            ((τ / 2 : ℝ) : 𝕜) • sys.J.toEuclideanLin x_next)
        = (sys.E.toEuclideanLin x_next - sys.E.toEuclideanLin x_k) + sys.E.toEuclideanLin x_k +
            (((τ / 2 : ℝ) : 𝕜) • sys.R.toEuclideanLin x_next -
              ((τ / 2 : ℝ) : 𝕜) • sys.J.toEuclideanLin x_next) := by abel
      _ = ((((τ / 2 : ℝ) : 𝕜) • sys.J.toEuclideanLin x_next -
            ((τ / 2 : ℝ) : 𝕜) • sys.R.toEuclideanLin x_next +
            (((τ / 2 : ℝ) : 𝕜) • sys.J.toEuclideanLin x_k -
              ((τ / 2 : ℝ) : 𝕜) • sys.R.toEuclideanLin x_k)) + (τ : 𝕜) • f_mid) +
            sys.E.toEuclideanLin x_k +
            (((τ / 2 : ℝ) : 𝕜) • sys.R.toEuclideanLin x_next -
              ((τ / 2 : ℝ) : 𝕜) • sys.J.toEuclideanLin x_next) := by rw [hmul]
      _ = sys.E.toEuclideanLin x_k +
          (((τ / 2 : ℝ) : 𝕜) • sys.J.toEuclideanLin x_k -
            ((τ / 2 : ℝ) : 𝕜) • sys.R.toEuclideanLin x_k) + (τ : 𝕜) • f_mid := by abel
  · intro h
    have hmul := congr_arg (((τ : 𝕜)⁻¹) • ·) h
    rw [midpointMatrix_def, midpointRhs_def] at hmul
    simp only [map_add, LinearMap.map_smul, LinearEquiv.map_smul, map_sub, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, smul_add, smul_sub, smul_smul,
      inv_mul_cancel₀ hτ_k, one_smul, hinv2] at hmul ⊢
    calc (τ : 𝕜)⁻¹ • sys.E.toEuclideanLin x_next - (τ : 𝕜)⁻¹ • sys.E.toEuclideanLin x_k
        = ((τ : 𝕜)⁻¹ • sys.E.toEuclideanLin x_next +
            ((2 : 𝕜)⁻¹ • sys.R.toEuclideanLin x_next - (2 : 𝕜)⁻¹ • sys.J.toEuclideanLin x_next)) -
          (τ : 𝕜)⁻¹ • sys.E.toEuclideanLin x_k -
          ((2 : 𝕜)⁻¹ • sys.R.toEuclideanLin x_next - (2 : 𝕜)⁻¹ • sys.J.toEuclideanLin x_next) := by
          abel
      _ = ((τ : 𝕜)⁻¹ • sys.E.toEuclideanLin x_k +
            ((2 : 𝕜)⁻¹ • sys.J.toEuclideanLin x_k - (2 : 𝕜)⁻¹ • sys.R.toEuclideanLin x_k) +
            f_mid) -
          (τ : 𝕜)⁻¹ • sys.E.toEuclideanLin x_k -
          ((2 : 𝕜)⁻¹ • sys.R.toEuclideanLin x_next - (2 : 𝕜)⁻¹ • sys.J.toEuclideanLin x_next) := by
          rw [hmul]
      _ = (2 : 𝕜)⁻¹ • sys.J.toEuclideanLin x_next - (2 : 𝕜)⁻¹ • sys.R.toEuclideanLin x_next +
            ((2 : 𝕜)⁻¹ • sys.J.toEuclideanLin x_k - (2 : 𝕜)⁻¹ • sys.R.toEuclideanLin x_k) +
          f_mid := by abel

/-- Natural splitting $A_\tau = H_\tau + S_\tau$. -/
theorem midpointMatrix_eq_add (τ : ℝ) :
    sys.midpointMatrix τ = sys.midpointHermPart τ + sys.midpointSkewPart τ := by
  rw [midpointMatrix_def, midpointHermPart_def, midpointSkewPart_def, smul_sub, sub_eq_add_neg,
    add_assoc]

/-- `midpointHermPart τ` is Hermitian. -/
theorem isHermitian_midpointHermPart (τ : ℝ) : (sys.midpointHermPart τ).IsHermitian := by
  rw [Matrix.IsHermitian, midpointHermPart_def, conjTranspose_add, conjTranspose_smul,
    RCLike.star_def, RCLike.conj_ofReal, sys.isHermitian_E.eq, sys.isHermitian_R.eq]

/-- `midpointSkewPart τ` is skew-Hermitian. -/
theorem skew_midpointSkewPart (τ : ℝ) :
    sys.midpointSkewPart τ = -(sys.midpointSkewPart τ)ᴴ := by
  rw [midpointSkewPart_def, conjTranspose_neg, conjTranspose_smul, RCLike.star_def,
    RCLike.conj_ofReal, sys.conjTranspose_J, smul_neg, neg_neg]

/-- `hermPart (sys.midpointMatrix τ)` equals `sys.midpointHermPart τ`. -/
@[simp, grind =] theorem hermPart_midpointMatrix (τ : ℝ) :
    hermPart (sys.midpointMatrix τ) = sys.midpointHermPart τ := by
  rw [midpointMatrix_eq_add]
  exact hermPart_add_of_isHermitian_of_skew (sys.isHermitian_midpointHermPart τ)
    (sys.skew_midpointSkewPart τ)

/-- `skewPart (sys.midpointMatrix τ)` equals `sys.midpointSkewPart τ`. -/
@[simp, grind =] theorem skewPart_midpointMatrix (τ : ℝ) :
    skewPart (sys.midpointMatrix τ) = sys.midpointSkewPart τ := by
  rw [midpointMatrix_eq_add]
  exact skewPart_add_of_isHermitian_of_skew (sys.isHermitian_midpointHermPart τ)
    (sys.skew_midpointSkewPart τ)

/-- For $\tau \ge 0$, `sys.midpointHermPart τ` is positive semidefinite. -/
theorem posSemidef_midpointHermPart {τ : ℝ} (hτ : 0 ≤ τ) :
    (sys.midpointHermPart τ).PosSemidef := by
  rw [midpointHermPart_def, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact sys.posSemidef_E.add (sys.posSemidef_R.smul (by positivity))

/-- When $E > 0$ and $\tau \ge 0$, `sys.midpointHermPart τ` is positive definite. -/
theorem posDef_midpointHermPart_of_posDef_E (hE : sys.E.PosDef) {τ : ℝ} (hτ : 0 ≤ τ) :
    (sys.midpointHermPart τ).PosDef := by
  rw [midpointHermPart_def, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact hE.add_posSemidef (sys.posSemidef_R.smul (by positivity))

/-- When $R > 0$ and $\tau > 0$, `sys.midpointHermPart τ` is positive definite. -/
theorem posDef_midpointHermPart_of_posDef_R (hR : sys.R.PosDef) {τ : ℝ} (hτ : 0 < τ) :
    (sys.midpointHermPart τ).PosDef := by
  rw [midpointHermPart_def, add_comm, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact (hR.smul (by positivity)).add_posSemidef sys.posSemidef_E

/-- Pencil scaling identity $A_\tau = \frac{\tau}{2} P(2 / \tau)$ for $\tau \ne 0$. -/
theorem midpointMatrix_eq_smul_pencil {τ : ℝ} (hτ : τ ≠ 0) :
    sys.midpointMatrix τ = ((τ / 2 : ℝ) : 𝕜) • sys.pencil (((2 / τ : ℝ) : 𝕜)) := by
  have hmul : ((τ / 2 : ℝ) : 𝕜) * ((2 / τ : ℝ) : 𝕜) = 1 := by push_cast; field_simp [hτ]
  ext i j
  simp only [midpointMatrix_def, pencil_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  calc sys.E i j + ((τ / 2 : ℝ) : 𝕜) * (sys.R i j - sys.J i j)
      = (((τ / 2 : ℝ) : 𝕜) * ((2 / τ : ℝ) : 𝕜)) * sys.E i j +
          ((τ / 2 : ℝ) : 𝕜) * (sys.R i j - sys.J i j) := by rw [hmul, one_mul]
    _ = ((τ / 2 : ℝ) : 𝕜) * (((2 / τ : ℝ) : 𝕜) * sys.E i j - (sys.J i j - sys.R i j)) := by ring

/-- Operator-norm convergence $H_\tau \to E$ as $\tau \to 0$. -/
theorem tendsto_midpointHermPart_nhds_zero :
    Tendsto (fun τ : ℝ ↦ sys.midpointHermPart τ) (nhds 0) (nhds sys.E) := by
  have hsc : Continuous (fun τ : ℝ ↦ ((τ / 2 : ℝ) : 𝕜)) :=
    RCLike.continuous_ofReal.comp (continuous_id.div_const 2)
  have hcont : Continuous (fun τ : ℝ ↦ sys.E + ((τ / 2 : ℝ) : 𝕜) • sys.R) :=
    continuous_const.add (hsc.smul continuous_const)
  simpa [midpointHermPart_def] using hcont.tendsto 0

/-- Operator-norm convergence $S_\tau \to 0$ as $\tau \to 0$. -/
theorem tendsto_midpointSkewPart_nhds_zero :
    Tendsto (fun τ : ℝ ↦ sys.midpointSkewPart τ) (nhds 0) (nhds 0) := by
  have hsc : Continuous (fun τ : ℝ ↦ ((τ / 2 : ℝ) : 𝕜)) :=
    RCLike.continuous_ofReal.comp (continuous_id.div_const 2)
  have hcont : Continuous (fun τ : ℝ ↦ -(((τ / 2 : ℝ) : 𝕜) • sys.J)) :=
    (hsc.smul continuous_const).neg
  simpa [midpointSkewPart_def] using hcont.tendsto 0

end DHDAESystem

end Papers.arxiv_2111_05616
