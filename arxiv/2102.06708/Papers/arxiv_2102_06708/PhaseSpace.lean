module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. R. Parthasarathy,
"A pedagogical note on the computation of relative entropy of two n-mode gaussian states",
arXiv:2102.06708 (v2), https://arxiv.org/abs/2102.06708. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Papers.arxiv_2102_06708.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Phase Space, Uncertainty Matrix, and Gaussian Characteristic Functions

This module formalizes the phase-space, symplectic-form, uncertainty-matrix, and quantum
characteristic-function results of Section 2 (*Preliminary concepts on gaussian states*) of
K. R. Parthasarathy, *"A pedagogical note on the computation of relative entropy of two $n$-mode
gaussian states"*, `arXiv:2102.06708v2`.

## Main declarations

* `Papers.«arxiv-2102.06708».diracInner_sub_diracInner_eq`,
  `Papers.«arxiv-2102.06708».symplecticForm_eq_sum`,
  `Papers.«arxiv-2102.06708».transpose_mul_symplecticJ_mul_eq_iff_mem_symplecticGroup`:
  properties of the Dirac inner product, symplectic form, and symplectic group condition
  $L^T J L = J$.
* `Papers.«arxiv-2102.06708».isHermitian_uncertaintyMatrix`,
  `Papers.«arxiv-2102.06708».charFun_smul`,
  `Papers.«arxiv-2102.06708».charFun_eq_im_form`,
  `Papers.«arxiv-2102.06708».charExponent_injective`,
  `Papers.«arxiv-2102.06708».charFun_injective`,
  `Papers.«arxiv-2102.06708».cov_fromBlocks_toBlocks`,
  `Papers.«arxiv-2102.06708».charFun_weylShift`,
  `Papers.«arxiv-2102.06708».vacuumGaussianState`,
  `Papers.«arxiv-2102.06708».coherentGaussianState`,
  `Papers.«arxiv-2102.06708».exists_charFun_eq_2_18_printed_ne`:
  quantum characteristic functions of Gaussian states (Eq. 2.11–2.21) and the Section 2 sign
  discrepancy witness.

## Source correspondence

* Section 2, Eq. (2.11)–(2.21): all declarations above.

## Formalization notes

* Section 2, lines 152 and 164–165 vs. lines 92, 102, 106, 160, and 182 of `main.tex`: sign
  reversal in $\langle p(\mathbf{u}) \rangle$ and Eq. (2.18), witnessed by
  `exists_charFun_eq_2_18_printed_ne`. See `README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

open Matrix Complex
open scoped BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

/-! ### 1. Dirac inner product, symplectic form, and symplectic group characterization -/

@[simp]
theorem diracInner_zero_left (v : Fin n → ℂ) : diracInner (0 : Fin n → ℂ) v = 0 := by
  simp [diracInner_def]

@[simp]
theorem diracInner_zero_right (u : Fin n → ℂ) : diracInner u (0 : Fin n → ℂ) = 0 := by
  simp [diracInner_def]

theorem diracInner_conj_symm (u v : Fin n → ℂ) :
    star (diracInner u v) = diracInner v u := by
  simp [diracInner_def, mul_comm]

theorem diracInner_add_right (u v w : Fin n → ℂ) :
    diracInner u (v + w) = diracInner u v + diracInner u w := by
  simp only [diracInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem diracInner_smul_right (u v : Fin n → ℂ) (c : ℂ) :
    diracInner u (c • v) = c * diracInner u v := by
  simp only [diracInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem symplecticForm_eq_sum (u v : Fin n → ℂ) :
    symplecticForm u v = ∑ k : Fin n, ((u k).re * (v k).im - (u k).im * (v k).re) := by
  have hmul_inl (k : Fin n) :
      (Matrix.symplecticJ n).mulVec (toRealPhase v) (Sum.inl k) = (v k).im := by
    simp [Matrix.symplecticJ_def, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hmul_inr (k : Fin n) :
      (Matrix.symplecticJ n).mulVec (toRealPhase v) (Sum.inr k) = -(v k).re := by
    simp [Matrix.symplecticJ_def, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  simp only [symplecticForm_def, dotProduct, Fintype.sum_sum_type, toRealPhase_inl,
    toRealPhase_inr, hmul_inl, hmul_inr, mul_neg, ← Finset.sum_add_distrib, sub_eq_add_neg]

@[simp]
theorem symplecticForm_self (u : Fin n → ℂ) : symplecticForm u u = 0 := by
  rw [symplecticForm_eq_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  ring

theorem symplecticForm_comm (u v : Fin n → ℂ) :
    symplecticForm u v = -symplecticForm v u := by
  simp only [symplecticForm_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem symplecticForm_add_left (u₁ u₂ v : Fin n → ℂ) :
    symplecticForm (u₁ + u₂) v = symplecticForm u₁ v + symplecticForm u₂ v := by
  simp only [symplecticForm_eq_sum, Pi.add_apply, Complex.add_re, Complex.add_im,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem symplecticForm_add_right (u v₁ v₂ : Fin n → ℂ) :
    symplecticForm u (v₁ + v₂) = symplecticForm u v₁ + symplecticForm u v₂ := by
  rw [symplecticForm_comm, symplecticForm_add_left, symplecticForm_comm v₁ u,
    symplecticForm_comm v₂ u]
  ring

@[simp]
theorem symplecticForm_smul_left (t : ℝ) (u v : Fin n → ℂ) :
    symplecticForm (t • u) v = t * symplecticForm u v := by
  simp only [symplecticForm_eq_sum, Finset.mul_sum, Pi.smul_apply, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im,
    add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

@[simp]
theorem symplecticForm_smul_right (t : ℝ) (u v : Fin n → ℂ) :
    symplecticForm u (t • v) = t * symplecticForm u v := by
  rw [symplecticForm_comm, symplecticForm_smul_left, symplecticForm_comm]
  ring

@[simp]
theorem symplecticForm_canonicalBasis_left (k : Fin n) (m : Fin n → ℂ) :
    symplecticForm (canonicalBasis n k) m = (m k).im := by
  rw [symplecticForm_eq_sum, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [canonicalBasis_def, Pi.single_eq_of_ne hjk]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

@[simp]
theorem symplecticForm_I_smul_canonicalBasis_left (k : Fin n) (m : Fin n → ℂ) :
    symplecticForm (Complex.I • canonicalBasis n k) m = -(m k).re := by
  rw [symplecticForm_eq_sum, Finset.sum_eq_single k]
  · simp [canonicalBasis_def]
  · intro j _ hjk
    simp [canonicalBasis_def, Pi.single_eq_of_ne hjk]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Skew-Hermitian phase identity $\langle \mathbf{u} \vert \mathbf{m} \rangle -
\langle \mathbf{m} \vert \mathbf{u} \rangle = 2 i\,\omega(\mathbf{u}, \mathbf{m})$
(Section 2, Eq. 2.17–2.18). -/
theorem diracInner_sub_diracInner_eq (u m : Fin n → ℂ) :
    diracInner u m - diracInner m u = 2 * Complex.I * (symplecticForm u m : ℂ) := by
  simp only [diracInner_def, symplecticForm_eq_sum, ← Finset.sum_sub_distrib, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  apply Complex.ext <;> simp <;> ring

theorem diracInner_im_eq_symplecticForm (u m : Fin n → ℂ) :
    (diracInner u m).im = symplecticForm u m := by
  simp only [diracInner_def, symplecticForm_eq_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp
  ring

/-- A $2n \times 2n$ real matrix $L$ satisfies $L^T J L = J$ (line 141) if
and only if $L \in \mathrm{Sp}(2n, \mathbb{R})$. -/
theorem transpose_mul_symplecticJ_mul_eq_iff_mem_symplecticGroup
    (L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Lᵀ * Matrix.symplecticJ n * L = Matrix.symplecticJ n ↔
      L ∈ Matrix.symplecticGroup (Fin n) ℝ :=
  Matrix.mem_symplecticGroup_iff_transpose_mul_symplecticJ_mul.symm

/-! ### 2. Gaussian uncertainty matrix, characteristic functions, and Weyl shifts -/

theorem isHermitian_uncertaintyMatrix {C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hC : C.IsSymm) : (uncertaintyMatrix C).IsHermitian := by
  rw [Matrix.IsHermitian, uncertaintyMatrix_def, conjTranspose_add, conjTranspose_smul,
    Complex.star_def, map_div₀, Complex.conj_I, map_ofNat]
  have hC' : (C.map Complex.ofReal)ᴴ = C.map Complex.ofReal := by
    ext p q
    have hqp : C q p = C p q := congrFun (congrFun hC p) q
    simp [hqp]
  have hJ' : ((Matrix.symplecticJ n).map Complex.ofReal)ᴴ =
      -((Matrix.symplecticJ n).map Complex.ofReal) := by
    ext p q
    have ht : Matrix.symplecticJ n q p = -Matrix.symplecticJ n p q := by
      have h := congrFun (congrFun (Matrix.symplecticJ_transpose n) p) q
      simpa using h
    simp [ht]
  rw [hC', hJ', smul_neg, neg_div, neg_smul, neg_neg]

@[simp]
theorem quadVar_zero (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    quadVar C (0 : Fin n → ℂ) = 0 := by
  simp [quadVar_def]

@[simp]
theorem quadVar_smul (C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (t : ℝ) (u : Fin n → ℂ) :
    quadVar C (t • u) = t ^ 2 * quadVar C u := by
  simp only [quadVar_def, toRealPhase_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

theorem quadVar_nonneg_of_posDef {C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hC : C.PosDef) (u : Fin n → ℂ) : 0 ≤ quadVar C u := by
  rw [quadVar_def]
  exact hC.posSemidef.dotProduct_mulVec_nonneg (toRealPhase u)

@[simp]
theorem charFun_zero (ρ : GaussianState n) : charFun ρ 0 = 1 := by
  simp [charFun_def, charExponent_def, symplecticForm_def]

/-- **Equation (2.17)**: for all $t \in \mathbb{R}$ and $\mathbf{u} = \mathbf{x} + i\mathbf{y}$,
$\widehat{\rho}(t\mathbf{u}) = \exp\left[t(\langle \mathbf{m} \vert \mathbf{u} \rangle -
\langle \mathbf{u} \vert \mathbf{m} \rangle) - t^2 q_C(\mathbf{u})\right]$. -/
theorem charFun_smul (ρ : GaussianState n) (t : ℝ) (u : Fin n → ℂ) :
    charFun ρ (t • u) =
      Complex.exp
        ((t : ℂ) * (diracInner ρ.mean u - diracInner u ρ.mean) -
          ((t ^ 2 * quadVar ρ.cov u : ℝ) : ℂ)) := by
  rw [charFun_def, charExponent_def, symplecticForm_smul_left, quadVar_smul]
  have hdiff : diracInner ρ.mean u - diracInner u ρ.mean =
      -2 * Complex.I * (symplecticForm u ρ.mean : ℂ) := by
    have h := diracInner_sub_diracInner_eq u ρ.mean
    linear_combination -h
  rw [hdiff]
  push_cast
  ring_nf

/-- Equivalence of `charFun` with the imaginary-part Dirac expression
$\exp(-2i\,\mathrm{Im}\langle\mathbf{u}\vert\mathbf{m}\rangle - q_C(\mathbf{u}))$. -/
theorem charFun_eq_im_form (ρ : GaussianState n) (u : Fin n → ℂ) :
    charFun ρ u =
      Complex.exp
        (-2 * Complex.I * ((diracInner u ρ.mean).im : ℂ) - (quadVar ρ.cov u : ℂ)) := by
  rw [diracInner_im_eq_symplecticForm, charFun_def, charExponent_def]

theorem charFun_neg (ρ : GaussianState n) (u : Fin n → ℂ) :
    charFun ρ (-u) = star (charFun ρ u) := by
  have hω : symplecticForm (-u) ρ.mean = -symplecticForm u ρ.mean := by
    simpa using symplecticForm_smul_left (-1 : ℝ) u ρ.mean
  have hq : quadVar ρ.cov (-u) = quadVar ρ.cov u := by
    simpa using quadVar_smul ρ.cov (-1 : ℝ) u
  rw [charFun_def, charFun_def, charExponent_def, charExponent_def, hω, hq,
    RCLike.star_def, ← Complex.exp_conj]
  congr 1
  apply Complex.ext <;> simp

theorem norm_charFun (ρ : GaussianState n) (u : Fin n → ℂ) :
    ‖charFun ρ u‖ = Real.exp (-quadVar ρ.cov u) := by
  rw [charFun_def, charExponent_def]
  have hre : (-2 * Complex.I * (symplecticForm u ρ.mean : ℂ) - (quadVar ρ.cov u : ℂ)).re =
      -quadVar ρ.cov u := by
    simp
  rw [Complex.norm_exp, hre]

theorem norm_charFun_le_one (ρ : GaussianState n) (u : Fin n → ℂ) :
    ‖charFun ρ u‖ ≤ 1 := by
  rw [norm_charFun, Real.exp_le_one_iff, neg_nonpos]
  exact quadVar_nonneg_of_posDef ρ.cov_isGaussian.posDef u

/-- The characteristic exponent uniquely determines the mean $\mathbf{m}$ and covariance matrix
$C$ of a Gaussian state (Section 2, lines 162–167). -/
theorem charExponent_injective : Function.Injective (charExponent (n := n)) := by
  intro ρ₁ ρ₂ h
  ext
  · rename_i k
    have hre := congrArg Complex.im (congrFun h (canonicalBasis n k))
    have him := congrArg Complex.im (congrFun h (Complex.I • canonicalBasis n k))
    simp only [charExponent_def, symplecticForm_canonicalBasis_left,
      symplecticForm_I_smul_canonicalBasis_left, Complex.sub_im, Complex.mul_im,
      Complex.re_ofNat, Complex.I_im, mul_one, Complex.im_ofNat, Complex.I_re, mul_zero,
      add_zero, Complex.ofReal_re, Complex.ofReal_im, sub_zero, neg_mul,
      Complex.neg_im] at hre him
    apply Complex.ext <;> linarith
  · rename_i p q
    have hquad (u : Fin n → ℂ) : quadVar ρ₁.cov u = quadVar ρ₂.cov u := by
      have hre := congrArg Complex.re (congrFun h u)
      simpa [charExponent_def] using hre
    have hvec (w : Fin n ⊕ Fin n → ℝ) :
        dotProduct w (ρ₁.cov.mulVec w) = dotProduct w (ρ₂.cov.mulVec w) := by
      simpa [quadVar_def] using hquad (ofRealPhase w)
    have hsingle (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (a b : Fin n ⊕ Fin n) :
        dotProduct (Pi.single a (1 : ℝ)) (M.mulVec (Pi.single b (1 : ℝ))) = M a b := by
      simp
    have hsym₁ : ρ₁.cov.IsSymm := ρ₁.cov_isGaussian.posDef.isHermitian
    have hsym₂ : ρ₂.cov.IsSymm := ρ₂.cov_isGaussian.posDef.isHermitian
    have hpol := hvec (Pi.single p 1 + Pi.single q 1)
    have hp := hvec (Pi.single p 1)
    have hq := hvec (Pi.single q 1)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hsingle] at hpol hp hq
    have hpq₁ : ρ₁.cov q p = ρ₁.cov p q := congrFun (congrFun hsym₁ p) q
    have hpq₂ : ρ₂.cov q p = ρ₂.cov p q := congrFun (congrFun hsym₂ p) q
    linarith

/-- The quantum characteristic function `charFun` uniquely determines `GaussianState n`. -/
theorem charFun_injective : Function.Injective (charFun (n := n)) := by
  intro ρ₁ ρ₂ h
  refine charExponent_injective (funext fun u ↦ ?_)
  have hnorm (t : ℝ) : ‖charFun ρ₁ (t • u)‖ = ‖charFun ρ₂ (t • u)‖ :=
    congrArg norm (congrFun h (t • u))
  have hq : quadVar ρ₁.cov u = quadVar ρ₂.cov u := by
    have h1 := hnorm 1
    simp only [one_smul, norm_charFun, Real.exp_eq_exp, neg_inj] at h1
    exact h1
  have hexp_eq (t : ℝ) :
      Complex.exp (Complex.I * ((-2 * t * (symplecticForm u ρ₁.mean -
        symplecticForm u ρ₂.mean) : ℝ) : ℂ)) = 1 := by
    have ht := congrFun h (t • u)
    simp only [charFun_def, charExponent_def, symplecticForm_smul_left, quadVar_smul, hq,
      sub_eq_add_neg, Complex.exp_add] at ht
    have hne : Complex.exp (-(↑(t ^ 2 * quadVar ρ₂.cov u) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hphase := mul_right_cancel₀ hne ht
    have hdiv := congrArg (· * (Complex.exp (-2 * Complex.I *
      (↑(t * symplecticForm u ρ₂.mean) : ℂ)))⁻¹) hphase
    rw [mul_inv_cancel₀ (Complex.exp_ne_zero _), ← Complex.exp_neg, ← Complex.exp_add] at hdiv
    convert hdiv using 2
    push_cast
    ring
  let d : ℝ := symplecticForm u ρ₁.mean - symplecticForm u ρ₂.mean
  have hderiv :
      HasDerivAt (fun t : ℝ ↦
        Complex.exp (Complex.I * ((-2 * t * d : ℝ) : ℂ)))
        (Complex.I * ((-2 * d : ℝ) : ℂ)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((-2 * t * d : ℝ) : ℂ))
        (Complex.I * ((-2 * d : ℝ) : ℂ)) 0 := by
      have hreal : HasDerivAt (fun t : ℝ ↦ -2 * t * d) (-2 * d) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).mul_const d
      simpa [mul_assoc] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hreal).const_mul
        Complex.I
    simpa using hlin.cexp
  have hconst : (fun t : ℝ ↦ Complex.exp (Complex.I * ((-2 * t * d : ℝ) : ℂ))) =
      fun _ ↦ 1 := funext hexp_eq
  have hzero : HasDerivAt (fun t : ℝ ↦
      Complex.exp (Complex.I * ((-2 * t * d : ℝ) : ℂ))) 0 0 := by
    rw [hconst]
    exact hasDerivAt_const 0 (1 : ℂ)
  have heq0 := hderiv.unique hzero
  have hd0 : d = 0 := by
    have him := congrArg Complex.im heq0
    simp at him
    linarith
  have hω : symplecticForm u ρ₁.mean = symplecticForm u ρ₂.mean := sub_eq_zero.mp hd0
  rw [charExponent_def, charExponent_def, hω, hq]

/-- Block decomposition $C = \begin{pmatrix} C_{11} & C_{12} \\ C_{21} & C_{22} \end{pmatrix}$ of
a Gaussian covariance matrix with $C_{12} = C_{21}^T$ (Eq. 2.19–2.20). -/
theorem cov_fromBlocks_toBlocks (ρ : GaussianState n) :
    ρ.cov =
      Matrix.fromBlocks ρ.cov.toBlocks₁₁ ρ.cov.toBlocks₁₂ ρ.cov.toBlocks₂₁ ρ.cov.toBlocks₂₂ ∧
    ρ.cov.toBlocks₁₂ = (ρ.cov.toBlocks₂₁)ᵀ := by
  refine ⟨(Matrix.fromBlocks_toBlocks ρ.cov).symm, ?_⟩
  have hsym : ρ.covᵀ = ρ.cov := ρ.cov_isGaussian.posDef.isHermitian
  ext j k
  have h := congrFun (congrFun hsym (Sum.inl j)) (Sum.inr k)
  simpa [toBlocks₁₂, toBlocks₂₁] using h.symm

@[simp]
theorem weylShift_zero (ρ : GaussianState n) : weylShift 0 ρ = ρ := by
  ext <;> simp

theorem weylShift_add (z₁ z₂ : Fin n → ℂ) (ρ : GaussianState n) :
    weylShift z₁ (weylShift z₂ ρ) = weylShift (z₁ + z₂) ρ := by
  ext k
  · simp [add_assoc, add_comm]
  · simp

/-- Effect of Weyl translation $W(\mathbf{z}) \rho(\mathbf{m}, C) W(\mathbf{z})^\dagger =
\rho(\mathbf{m} + \mathbf{z}, C)$ (Eq. 2.21) on the quantum characteristic function. -/
theorem charFun_weylShift (z : Fin n → ℂ) (ρ : GaussianState n) (u : Fin n → ℂ) :
    charFun (weylShift z ρ) u =
      Complex.exp (-2 * Complex.I * (symplecticForm u z : ℂ)) * charFun ρ u := by
  simp only [charFun_def, charExponent_def, weylShift_mean, weylShift_cov,
    symplecticForm_add_right, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Vacuum covariance matrix $\frac{1}{2} I_{2n}$ satisfies `IsGaussianCovariance`. -/
theorem isGaussianCovariance_half_one (n : ℕ) :
    IsGaussianCovariance ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by
  refine ⟨Matrix.PosDef.one.smul (by norm_num), ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_uncertaintyMatrix (by simp), fun w ↦ ?_⟩
  have hmv_inl (k : Fin n) :
      ((uncertaintyMatrix ((1 / 2 : ℝ) •
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))).mulVec w) (Sum.inl k) =
        ((1 / 2 : ℝ) : ℂ) * (w (Sum.inl k) + Complex.I * w (Sum.inr k)) := by
    simp only [uncertaintyMatrix_def, Matrix.symplecticJ_def, mulVec, dotProduct,
      Fintype.sum_sum_type]
    simp [Matrix.one_apply, apply_ite]
    ring
  have hmv_inr (k : Fin n) :
      ((uncertaintyMatrix ((1 / 2 : ℝ) •
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))).mulVec w) (Sum.inr k) =
        ((1 / 2 : ℝ) : ℂ) * (w (Sum.inr k) - Complex.I * w (Sum.inl k)) := by
    simp only [uncertaintyMatrix_def, Matrix.symplecticJ_def, mulVec, dotProduct,
      Fintype.sum_sum_type]
    simp [Matrix.one_apply, apply_ite]
    ring
  have hdot :
      dotProduct (star w)
          ((uncertaintyMatrix ((1 / 2 : ℝ) •
            (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))).mulVec w) =
        ∑ k : Fin n, ((1 / 2 : ℝ) : ℂ) *
          (star (w (Sum.inl k) + Complex.I * w (Sum.inr k)) *
            (w (Sum.inl k) + Complex.I * w (Sum.inr k))) := by
    simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, hmv_inl, hmv_inr,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    apply Complex.ext <;> simp <;> ring
  rw [hdot]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  refine mul_nonneg ?_ (star_mul_self_nonneg _)
  rw [Complex.zero_le_real]
  norm_num

/-- The $n$-mode Fock vacuum Gaussian state $\rho(\mathbf{0}, \frac{1}{2} I_{2n})$. -/
def vacuumGaussianState (n : ℕ) : GaussianState n where
  mean := 0
  cov := (1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  cov_isGaussian := isGaussianCovariance_half_one n

@[simp]
theorem vacuumGaussianState_mean (n : ℕ) : (vacuumGaussianState n).mean = 0 := by rfl

@[simp]
theorem vacuumGaussianState_cov (n : ℕ) :
    (vacuumGaussianState n).cov = (1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  rfl

/-- The coherent Gaussian state $\rho(\mathbf{m}, \frac{1}{2} I_{2n})$ associated to
$\vert W(\mathbf{m})\Omega\rangle$. -/
def coherentGaussianState (m : Fin n → ℂ) : GaussianState n :=
  weylShift m (vacuumGaussianState n)

@[simp]
theorem coherentGaussianState_mean (m : Fin n → ℂ) :
    (coherentGaussianState m).mean = m := by
  simp [coherentGaussianState]

@[simp]
theorem coherentGaussianState_cov (m : Fin n → ℂ) :
    (coherentGaussianState m).cov =
      (1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  simp [coherentGaussianState]

/-- **Section 2 sign discrepancy witness (`README.md`)**: for $n = 1$, $\mathbf{m} = 1$, and
$\mathbf{u} = i$, the characteristic exponent $-2i\,\omega(\mathbf{u}, \mathbf{m})$ of Eq. (2.17)
(line 160) equals $+2i$, whereas the printed expression $+2i(\mathbf{x}^T\mathrm{Im}\,\mathbf{m}
- \mathbf{y}^T\mathrm{Re}\,\mathbf{m})$ in Eq. (2.18) (lines 164–165) equals $-2i$, and the
printed momentum mean in line 152 has the opposite sign of Eq. (2.4) and Eq. (2.7). -/
theorem exists_charFun_eq_2_18_printed_ne :
    ∃ (ρ : GaussianState 1) (u : Fin 1 → ℂ),
      charFun ρ u ≠
        Complex.exp
          (2 * Complex.I * (symplecticForm u ρ.mean : ℂ) - (quadVar ρ.cov u : ℂ)) ∧
      (diracInner ρ.mean u - diracInner u ρ.mean) / (Complex.I * Real.sqrt 2) ≠
        (diracInner u ρ.mean - diracInner ρ.mean u) / (Complex.I * Real.sqrt 2) := by
  refine ⟨coherentGaussianState (fun _ ↦ (1 : ℂ)), fun _ ↦ Complex.I, ?_, ?_⟩
  · intro heq
    have hmul : Complex.exp (2 * Complex.I - (1 / 2 : ℂ)) =
        Complex.exp (-2 * Complex.I - (1 / 2 : ℂ)) := by
      have h1 := heq
      simp only [charFun_def, charExponent_def, coherentGaussianState_mean,
        coherentGaussianState_cov, symplecticForm_eq_sum, quadVar_def, Fin.sum_univ_one] at h1
      convert h1 using 2 <;>
        simp [toRealPhase_def, dotProduct, mulVec, Fintype.sum_sum_type]
    have hdiv : Complex.exp (4 * Complex.I) = 1 := by
      have h1 := congrArg (· * (Complex.exp (-2 * Complex.I - (1 / 2 : ℂ)))⁻¹) hmul
      rw [mul_inv_cancel₀ (Complex.exp_ne_zero _), ← Complex.exp_neg, ← Complex.exp_add] at h1
      convert h1 using 2
      ring
    rw [Complex.exp_eq_one_iff] at hdiv
    obtain ⟨k, hk⟩ := hdiv
    have hre : (4 : ℝ) = 2 * Real.pi * k := by
      have h := congrArg Complex.im hk
      simpa [mul_comm] using h
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ (k : ℝ) := Int.cast_one_le_of_pos hk0
      nlinarith
  · intro heq
    have hsub : diracInner (coherentGaussianState (fun _ : Fin 1 ↦ (1 : ℂ))).mean
        (fun _ : Fin 1 ↦ Complex.I) -
        diracInner (fun _ : Fin 1 ↦ Complex.I)
          (coherentGaussianState (fun _ : Fin 1 ↦ (1 : ℂ))).mean = 2 * Complex.I := by
      simp [diracInner_def]
      ring
    have hsub' : diracInner (fun _ : Fin 1 ↦ Complex.I)
        (coherentGaussianState (fun _ : Fin 1 ↦ (1 : ℂ))).mean -
        diracInner (coherentGaussianState (fun _ : Fin 1 ↦ (1 : ℂ))).mean
          (fun _ : Fin 1 ↦ Complex.I) = -2 * Complex.I := by
      simp [diracInner_def]
      ring
    rw [hsub, hsub'] at heq
    have hne : Complex.I * ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne')
    have hmul := congrArg (· * (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))) heq
    rw [div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at hmul
    have him := congrArg Complex.im hmul
    norm_num at him

end Papers.arxiv_2102_06708
