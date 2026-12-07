module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zdzislaw Burda, Andrzej Jarosz, "Cleaning
   large-dimensional covariance matrices for correlated samples", arXiv:2107.01352,
   https://arxiv.org/abs/2107.01352, DOI: https://doi.org/10.1103/PhysRevE.105.034136. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic
public import PaperLib.Probability.FreeProbability.STransform
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import PaperLib.Analysis.Complex.HilbertTransform.PerturbedSokhotski
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Random Matrix Theory Transforms, Free Multiplication, and Rectangular Scaling

This module formalizes under standard Lean axioms the matrix and scalar random matrix theory
transforms, Sokhotski--Plemelj boundary identities, analytic inverse and $S$-transforms,
self-adjoint free multiplication laws, and rectangular matrix scaling relations developed for
large-dimensional covariance cleaning with correlated samples.

## Main declarations

* `Papers.arxiv_2107_01352.matrixResolvent`, `Papers.arxiv_2107_01352.finiteStieltjes`,
  `Papers.arxiv_2107_01352.stieltjesTransform`: matrix Green function $G_E(z) = (z I - E)^{-1}$,
  its normalized trace $g_E(z) = N^{-1} \mathrm{Tr}\,G_E(z)$, and the measure Stieltjes transform
  $\int (z - \lambda)^{-1}\,d\rho(\lambda)$, with invertibility off the real axis, spectral
  projector expansion, eigenvector action, and empirical spectral measure bridge.
* `Papers.arxiv_2107_01352.densityHilbert`,
  `Papers.arxiv_2107_01352.tendsto_stieltjesTransform_sokhotski`,
  `Papers.arxiv_2107_01352.tendsto_mul_im_inner_matrixResolvent_eigenspace`: principal-value
  Hilbert transform $h_\rho(x)$, continuum Sokhotski--Plemelj boundary limit at $x - i 0^+$, and
  finite-$N$ eigenspace residue limit.
* `Papers.arxiv_2107_01352.matrixMTransform`, `Papers.arxiv_2107_01352.finiteMTransform`,
  `Papers.arxiv_2107_01352.scalarMTransform`, `Papers.arxiv_2107_01352.measureMoment`,
  `Papers.arxiv_2107_01352.matrixMoment`, `Papers.arxiv_2107_01352.psiTransform`: matrix and
  scalar $M$-transforms, spectral moments, convergent Laurent expansion in $z^{-1}$, and free
  probability $\psi$-transform with convergent power series, conjugation symmetry, and strict
  derivative at the origin.
* `Papers.arxiv_2107_01352.HasCompactNonzeroMean`, `Papers.arxiv_2107_01352.chiTransform`,
  `Papers.arxiv_2107_01352.sTransform`: local analytic functional inverse $\chi_\rho$ via the
  complex inverse function theorem and analytic $S$-transform
  $S_\rho(w) = \frac{1 + w}{w}\chi_\rho(w)$ extended continuously across $w = 0$.
* `Papers.arxiv_2107_01352.isHermitian_and_trace_pow_sqrt_mul_mul_sqrt`,
  `Papers.arxiv_2107_01352.sSeries_sandwich_of_sq_eq`: self-adjoint free product moment equality
  $\mathrm{Tr}((\sqrt{A} B \sqrt{A})^k) = \mathrm{Tr}((A B)^k)$ and multiplicativity of
  Voiculescu's $S$-series on tracial self-adjoint sandwiches $s b s$ with $s^2 = a$.
* `Papers.arxiv_2107_01352.matrixMoment_mul_comm_rect`,
  `Papers.arxiv_2107_01352.finiteMTransform_mul_comm_rect`,
  `Papers.arxiv_2107_01352.sTransform_rect_eq`: rectangular matrix cyclic scaling for moments,
  finite $M$-transforms, $\chi$-transforms, and $S$-transforms at aspect ratio $q = N / T$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.01352`), Sections III.A,
III.B, IV.A (resolvent spectral formulas), and Appendix A:

* Eq. (16), Eq. (17), Eq. (18), Eq. (46):
  `matrixResolvent`, `isUnit_smul_one_sub_of_im_ne_zero`, `mul_matrixResolvent`,
  `matrixResolvent_map_ofReal_eq_sum`, `matrixResolvent_mulVec_of_mulVec_eq_smul`,
  `finiteStieltjes`, `stieltjesTransform`, `stieltjesTransform_eq_integral`,
  `finiteStieltjes_map_ofReal_eq_stieltjesTransform`.
* Eq. (19), Eq. (20), Eq. (21), Eq. (44), Eq. (45):
  `densityHilbert`, `tendsto_stieltjesTransform_sokhotski`,
  `tendsto_smul_im_matrixResolvent_eigenspace`,
  `tendsto_mul_im_dotProduct_matrixResolvent_eigenspace`,
  `tendsto_mul_im_inner_matrixResolvent_eigenspace`.
* Eq. (22), Eq. (23), Eq. (24), Eq. (25), Eq. (26):
  `matrixMTransform`, `matrixMTransform_eq_mul_matrixResolvent`, `finiteMTransform`,
  `scalarMTransform`, `scalarMTransform_eq_integral`, `measureMoment`, `matrixMoment`,
  `scalarMTransform_eq_tsum`, `psiTransform`, `psiTransform_eq_scalarMTransform_inv`,
  `psiTransform_eq_tsum`, `psiTransform_conj`, `hasStrictDerivAt_psiTransform_zero`.
* Eq. (27), Eq. (28), Eq. (29), Eq. (64):
  `HasCompactNonzeroMean`, `chiTransform`, `chiTransform_zero`,
  `eventually_chiTransform_psiTransform`, `eventually_psiTransform_chiTransform`,
  `hasStrictDerivAt_chiTransform_zero`, `eventually_chiTransform_conj`, `sTransform`,
  `continuousAt_sTransform_zero`, `chiTransform_eq_mul_sTransform`,
  `isHermitian_and_trace_pow_sqrt_mul_mul_sqrt`, `sSeries_mul_free`,
  `sSeries_sandwich_of_sq_eq`, `matrixMoment_mul_comm_rect`, `finiteMTransform_mul_comm_rect`,
  `sTransform_rect_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory PaperLib Set
open scoped Topology ComplexConjugate ENNReal InnerProductSpace Matrix MatrixOrder PowerSeries

namespace Papers.arxiv_2107_01352

/-! ### Section 1: Matrix Resolvent and Stieltjes Transforms -/

/-- The matrix resolvent (Green function) $G_E(z) = (z I - E)^{-1}$ of an $N \times N$ complex
matrix $E$ at spectral parameter $z \in \mathbb{C}$. -/
def matrixResolvent {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E)⁻¹

/-- Definitional unfolding of `matrixResolvent`. -/
theorem matrixResolvent_def {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    matrixResolvent E z = (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E)⁻¹ := by rw [matrixResolvent]

/-- Sign relation $G_E(z) = -(E - z I)^{-1}$ between `matrixResolvent` and $(E - z I)^{-1}$. -/
theorem matrixResolvent_eq_neg_inv_sub_smul_one {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    matrixResolvent E z = -(E - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ := by
  rw [matrixResolvent_def, show z • (1 : Matrix (Fin N) (Fin N) ℂ) - E =
      -(E - z • (1 : Matrix (Fin N) (Fin N) ℂ)) by abel]
  by_cases hu : IsUnit (E - z • (1 : Matrix (Fin N) (Fin N) ℂ))
  · exact Matrix.inv_eq_right_inv (by
      rw [neg_mul_neg]; exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu))
  · have hnu' : ¬ IsUnit (E - z • (1 : Matrix (Fin N) (Fin N) ℂ)).det :=
      fun hd ↦ hu ((Matrix.isUnit_iff_isUnit_det _).mpr hd)
    have hnu : ¬ IsUnit (-(E - z • (1 : Matrix (Fin N) (Fin N) ℂ))).det := fun hd ↦ by
      rw [Matrix.det_neg, IsUnit.mul_iff] at hd; exact hnu' hd.2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hnu, Matrix.nonsing_inv_apply_not_isUnit _ hnu',
      neg_zero]

/-- Invertibility of $z I - E$ for a Hermitian matrix $E$ whenever $\mathrm{Im}\,z \neq 0$. -/
theorem isUnit_smul_one_sub_of_im_ne_zero {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ}
    (hE : E.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E) := by
  rw [show z • (1 : Matrix (Fin N) (Fin N) ℂ) - E = -(E - z • 1) by abel]
  exact (hE.isUnit_sub_smul_one_of_im_ne_zero hz).neg

/-- Right inverse identity $(z I - E) G_E(z) = I$ when $z I - E$ is invertible. -/
theorem mul_matrixResolvent {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hu : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E)) :
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E) * matrixResolvent E z = 1 := by
  rw [matrixResolvent_def]; exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- Left inverse identity $G_E(z) (z I - E) = I$ when $z I - E$ is invertible. -/
theorem matrixResolvent_mul {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hu : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E)) :
    matrixResolvent E z * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E) = 1 := by
  rw [matrixResolvent_def]; exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- Right inverse identity $(z I - E) G_E(z) = I$ for Hermitian $E$ and $\mathrm{Im}\,z \neq 0$. -/
theorem smul_one_sub_mul_matrixResolvent_of_im_ne_zero {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ}
    (hE : E.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E) * matrixResolvent E z = 1 :=
  mul_matrixResolvent (isUnit_smul_one_sub_of_im_ne_zero hE hz)

/-- Left inverse identity $G_E(z) (z I - E) = I$ for Hermitian $E$ and $\mathrm{Im}\,z \neq 0$. -/
theorem matrixResolvent_mul_smul_one_sub_of_im_ne_zero {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ}
    (hE : E.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    matrixResolvent E z * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E) = 1 :=
  matrixResolvent_mul (isUnit_smul_one_sub_of_im_ne_zero hE hz)

/-- Conjugate-transpose symmetry $(G_E(z))^{\mathrm{H}} = G_E(\bar{z})$ for Hermitian $E$. -/
theorem conjTranspose_matrixResolvent {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ}
    (hE : E.IsHermitian) (z : ℂ) : (matrixResolvent E z)ᴴ = matrixResolvent E (star z) := by
  rw [matrixResolvent_def, matrixResolvent_def, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hE.eq]

/-- Spectral rank-one projector expansion of the matrix resolvent of a real symmetric matrix $E_0$
embedded in $M_N(\mathbb{C})$ for $\mathrm{Im}\,z \neq 0$:
$$G_{E_0}(z) = \sum_{i=1}^N (z - \lambda_i)^{-1} |\lambda_i\rangle\langle\lambda_i|.$$ -/
theorem matrixResolvent_map_ofReal_eq_sum {N : ℕ} {E₀ : Matrix (Fin N) (Fin N) ℝ}
    (hE₀ : E₀.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    matrixResolvent (E₀.map Complex.ofReal) z =
      ∑ i : Fin N, (z - (hE₀.eigenvalues i : ℂ))⁻¹ •
        Matrix.of (fun r s ↦ ((hE₀.eigenvectorBasis i r : ℝ) : ℂ) *
          ((hE₀.eigenvectorBasis i s : ℝ) : ℂ)) := by
  have hE : (E₀.map Complex.ofReal).IsHermitian := by
    ext r s; simp [Matrix.conjTranspose_apply, ← hE₀.apply r s]
  rw [matrixResolvent_def]; refine Matrix.inv_eq_right_inv ?_
  have hUU : (hE₀.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      (hE₀.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hE₀.eigenvectorUnitary
  have hU_orth : (hE₀.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ *
      (hE₀.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hE₀.eigenvectorUnitary
  have horth (j i : Fin N) :
      ∑ k : Fin N, ((hE₀.eigenvectorBasis j k : ℝ) : ℂ) * ((hE₀.eigenvectorBasis i k : ℝ) : ℂ) =
        if j = i then 1 else 0 := by
    have h := congrArg (Complex.ofReal : ℝ → ℂ) (congrFun (congrFun hU_orth j) i)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Complex.ofReal_sum, Complex.ofReal_mul] at h
    rw [h]; split_ifs <;> simp
  have hrow_sum (r k : Fin N) :
      ∑ j : Fin N, ((hE₀.eigenvectorBasis j r : ℝ) : ℂ) * ((hE₀.eigenvectorBasis j k : ℝ) : ℂ) =
        if r = k then 1 else 0 := by
    have h := congrArg (Complex.ofReal : ℝ → ℂ) (congrFun (congrFun hUU r) k)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Complex.ofReal_sum, Complex.ofReal_mul] at h
    rw [h]; split_ifs <;> simp
  have hshift (r k : Fin N) :
      (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E₀.map Complex.ofReal) r k =
        ∑ j : Fin N, ((hE₀.eigenvectorBasis j r : ℝ) : ℂ) * (z - (hE₀.eigenvalues j : ℂ)) *
          ((hE₀.eigenvectorBasis j k : ℝ) : ℂ) := by
    have hEc : E₀ r k =
        ∑ j : Fin N, hE₀.eigenvalues j * hE₀.eigenvectorBasis j r * hE₀.eigenvectorBasis j k := by
      simpa [Matrix.IsHermitian.eigenvectorUnitary_apply] using hE₀.apply_eq_sum_eigenvalues r k
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ← hrow_sum r k,
      Matrix.map_apply, hEc, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  ext r s; rw [Matrix.mul_apply, Matrix.one_apply, ← hrow_sum r s]
  have hrhs (k : Fin N) :
      (∑ i : Fin N, (z - (hE₀.eigenvalues i : ℂ))⁻¹ •
        Matrix.of (fun r s ↦ ((hE₀.eigenvectorBasis i r : ℝ) : ℂ) *
          ((hE₀.eigenvectorBasis i s : ℝ) : ℂ))) k s =
        ∑ i : Fin N, (z - (hE₀.eigenvalues i : ℂ))⁻¹ *
          ((hE₀.eigenvectorBasis i k : ℝ) : ℂ) * ((hE₀.eigenvectorBasis i s : ℝ) : ℂ) := by
    rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; ring
  simp_rw [hshift, hrhs, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner (j : Fin N) :
      ∑ k : Fin N, ((hE₀.eigenvectorBasis j r : ℝ) : ℂ) * (z - (hE₀.eigenvalues j : ℂ)) *
          ((hE₀.eigenvectorBasis j k : ℝ) : ℂ) * ((z - (hE₀.eigenvalues i : ℂ))⁻¹ *
            ((hE₀.eigenvectorBasis i k : ℝ) : ℂ) * ((hE₀.eigenvectorBasis i s : ℝ) : ℂ)) =
        if j = i then ((hE₀.eigenvectorBasis i r : ℝ) : ℂ) *
          ((hE₀.eigenvectorBasis i s : ℝ) : ℂ) else 0 := by
    have hfac : ∑ k : Fin N, ((hE₀.eigenvectorBasis j r : ℝ) : ℂ) *
        (z - (hE₀.eigenvalues j : ℂ)) * ((hE₀.eigenvectorBasis j k : ℝ) : ℂ) *
        ((z - (hE₀.eigenvalues i : ℂ))⁻¹ * ((hE₀.eigenvectorBasis i k : ℝ) : ℂ) *
          ((hE₀.eigenvectorBasis i s : ℝ) : ℂ)) =
        (((hE₀.eigenvectorBasis j r : ℝ) : ℂ) * (z - (hE₀.eigenvalues j : ℂ)) *
          (z - (hE₀.eigenvalues i : ℂ))⁻¹ * ((hE₀.eigenvectorBasis i s : ℝ) : ℂ)) *
          ∑ k : Fin N, ((hE₀.eigenvectorBasis j k : ℝ) : ℂ) *
            ((hE₀.eigenvectorBasis i k : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac, horth]; split_ifs with hji
    · subst hji
      have hne : z - (hE₀.eigenvalues j : ℂ) ≠ 0 :=
        fun heq ↦ hz (by simpa using congrArg Complex.im heq)
      rw [mul_one, mul_assoc ((hE₀.eigenvectorBasis j r : ℝ) : ℂ), mul_inv_cancel₀ hne, mul_one]
    · simp
  refine (Finset.sum_congr rfl fun j _ ↦ hinner j).trans ?_
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]

/-- Action of the matrix resolvent on an eigenvector: if $E v = c v$, $z \neq c$, and $z I - E$ is
invertible, then $G_E(z) v = (z - c)^{-1} v$. -/
theorem matrixResolvent_mulVec_of_mulVec_eq_smul {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ}
    {v : Fin N → ℂ} {c z : ℂ} (hv : E *ᵥ v = c • v) (hzc : z ≠ c)
    (hu : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E)) :
    matrixResolvent E z *ᵥ v = (z - c)⁻¹ • v := by
  have hshift : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E) *ᵥ v = (z - c) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_smul]
  have hmul : matrixResolvent E z *ᵥ ((z • (1 : Matrix (Fin N) (Fin N) ℂ) - E) *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, matrixResolvent_mul hu, Matrix.one_mulVec]
  rw [hshift, Matrix.mulVec_smul] at hmul
  rw [← inv_smul_smul₀ (sub_ne_zero.mpr hzc) (matrixResolvent E z *ᵥ v), hmul]

/-- Quadratic-form evaluation $\langle v, G_E(z) v\rangle = (z - c)^{-1}$ for a unit eigenvector
$v$ satisfying $v^* \cdot v = 1$ and $E v = c v$. -/
theorem dotProduct_star_matrixResolvent_mulVec_of_mulVec_eq_smul {N : ℕ}
    {E : Matrix (Fin N) (Fin N) ℂ} {v : Fin N → ℂ} {c z : ℂ} (hv : E *ᵥ v = c • v)
    (hnorm : dotProduct (star v) v = 1) (hzc : z ≠ c)
    (hu : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E)) :
    dotProduct (star v) (matrixResolvent E z *ᵥ v) = (z - c)⁻¹ := by
  rw [matrixResolvent_mulVec_of_mulVec_eq_smul hv hzc hu, dotProduct_smul, hnorm, smul_eq_mul,
    mul_one]

/-- The finite-$N$ normalized trace of the resolvent, $g_E(z) = N^{-1} \mathrm{Tr}\,G_E(z)$. -/
def finiteStieltjes {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : ℂ :=
  (N : ℂ)⁻¹ * (matrixResolvent E z).trace

/-- Definitional unfolding of `finiteStieltjes`. -/
theorem finiteStieltjes_def {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    finiteStieltjes E z = (N : ℂ)⁻¹ * (matrixResolvent E z).trace := by rw [finiteStieltjes]

/-- The Stieltjes (Cauchy) transform $g_\rho(z) = \int (z - \lambda)^{-1}\,d\rho(\lambda)$ of a
Borel measure $\rho$ on $\mathbb{R}$. -/
def stieltjesTransform (ρ : Measure ℝ) (z : ℂ) : ℂ := ProbabilityTheory.cauchyTransform ρ z

/-- Definitional unfolding of `stieltjesTransform`. -/
theorem stieltjesTransform_def (ρ : Measure ℝ) (z : ℂ) :
    stieltjesTransform ρ z = ProbabilityTheory.cauchyTransform ρ z := by rw [stieltjesTransform]

/-- Integral representation $g_\rho(z) = \int (z - x)^{-1}\,d\rho(x)$ of `stieltjesTransform`. -/
theorem stieltjesTransform_eq_integral (ρ : Measure ℝ) (z : ℂ) :
    stieltjesTransform ρ z = ∫ x, (z - (x : ℂ))⁻¹ ∂ρ := by
  rw [stieltjesTransform_def, ProbabilityTheory.cauchyTransform_eq_integral]

/-- Stieltjes transform of a Dirac point mass $\delta_a$. -/
@[simp, grind =]
theorem stieltjesTransform_dirac (a : ℝ) (z : ℂ) :
    stieltjesTransform (Measure.dirac a) z = (z - (a : ℂ))⁻¹ := by
  rw [stieltjesTransform_def, ProbabilityTheory.cauchyTransform_dirac]

/-- For a complex Hermitian matrix $E$ of positive dimension $N$ and $\mathrm{Im}\,z \neq 0$,
`finiteStieltjes E z` equals the Stieltjes transform of its empirical spectral measure. -/
theorem finiteStieltjes_eq_stieltjesTransform {N : ℕ} [NeZero N]
    {E : Matrix (Fin N) (Fin N) ℂ} (hE : E.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    finiteStieltjes E z = stieltjesTransform (E.spectralMeasure hE) z := by
  rw [stieltjesTransform_def, ProbabilityTheory.cauchyTransform_def,
    Matrix.resolventTransform_spectralMeasure E hE (hE.notMem_spectrum_of_im_ne_zero hz),
    Fintype.card_fin, finiteStieltjes_def, matrixResolvent_eq_neg_inv_sub_smul_one,
    Matrix.trace_neg, mul_neg]

/-- Empirical spectral measure bridge for a real symmetric matrix $E_0$: when $1 \le N$ and
$\mathrm{Im}\,z \neq 0$, `finiteStieltjes (E₀.map Complex.ofReal) z` equals the Stieltjes transform
of `E₀.spectralMeasure hE₀`. -/
theorem finiteStieltjes_map_ofReal_eq_stieltjesTransform {N : ℕ} [NeZero N]
    {E₀ : Matrix (Fin N) (Fin N) ℝ} (hE₀ : E₀.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    finiteStieltjes (E₀.map Complex.ofReal) z = stieltjesTransform (E₀.spectralMeasure hE₀) z := by
  have hE : (E₀.map Complex.ofReal).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, ← hE₀.apply i j]
  have hroots : (E₀.map Complex.ofReal).charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ hE₀.eigenvalues) Finset.univ.val := by
    have hmap : E₀.map Complex.ofReal = E₀.map Complex.ofRealHom := rfl
    rw [hmap, Matrix.charpoly_map E₀ Complex.ofRealHom, hE₀.charpoly_eq, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RCLike.ofReal_real_eq_id,
      id_eq, Complex.ofRealHom_eq_coe]
    rw [Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hmeas : (E₀.map Complex.ofReal).spectralMeasure hE = E₀.spectralMeasure hE₀ := by
    rw [Matrix.spectralMeasure_def, Matrix.spectralMeasure_def]
    apply TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq
    apply Multiset.map_injective (RCLike.ofReal_injective (K := ℂ))
    rw [Multiset.map_map, ← hE.roots_charpoly_eq_eigenvalues, hroots, Multiset.map_map]
  rw [finiteStieltjes_eq_stieltjesTransform hE hz, hmeas]

/-! ### Section 2: Sokhotski--Plemelj Boundary Formula and Eigenspace Residues -/

/-- The principal-value Hilbert transform
$h_\rho(x) = \pi^{-1}\,\mathrm{p.v.}\int \frac{\rho(t)}{x - t}\,dt$ of a real-valued density
$\rho : \mathbb{R} \to \mathbb{R}$. -/
def densityHilbert (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Complex.hilbertTransformPV (fun t ↦ (ρ t : ℂ)) x).re

/-- Definitional unfolding of `densityHilbert`. -/
theorem densityHilbert_def (ρ : ℝ → ℝ) (x : ℝ) :
    densityHilbert ρ x = (Complex.hilbertTransformPV (fun t ↦ (ρ t : ℂ)) x).re := by
  rw [densityHilbert]

/-- The Hilbert transform of the zero density vanishes identically. -/
@[simp, grind =]
theorem densityHilbert_zero (x : ℝ) : densityHilbert 0 x = 0 := by
  rw [densityHilbert_def, show (fun t : ℝ ↦ ((0 : ℝ → ℝ) t : ℂ)) = 0 from funext fun _ ↦ by simp,
    Complex.hilbertTransformPV_zero, zero_re]

/-- For a compactly supported $C^1$ real density $\rho$, `Complex.hilbertTransformPV` is purely
real and equals `(densityHilbert ρ x : ℂ)`. -/
theorem hilbertTransformPV_ofReal_eq_densityHilbert {ρ : ℝ → ℝ}
    (hsupp : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (x : ℝ) :
    Complex.hilbertTransformPV (fun t ↦ (ρ t : ℂ)) x = (densityHilbert ρ x : ℂ) := by
  apply Complex.ext
  · simp [densityHilbert_def]
  · simpa using Complex.hilbertTransformPV_real_im_eq_zero hsupp hρ x

/-- **Sokhotski--Plemelj boundary limit for the Stieltjes transform**: for a nonnegative compactly
supported $C^1$ density $\rho : \mathbb{R} \to \mathbb{R}$ and every $x \in \mathbb{R}$,
$$g_\rho(x - i\varepsilon) \longrightarrow \pi h_\rho(x) + i \pi \rho(x)
  \quad (\varepsilon \to 0^+).$$ -/
theorem tendsto_stieltjesTransform_sokhotski {ρ : ℝ → ℝ}
    (hsupp : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (hnonneg : ∀ t, 0 ≤ ρ t) (x : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ stieltjesTransform (volume.withDensity fun t ↦ ENNReal.ofReal (ρ t))
        ((x : ℂ) - Complex.I * (ε : ℂ)))
      (𝓝[>] 0)
      (𝓝 ((Real.pi * densityHilbert ρ x : ℂ) + Complex.I * (Real.pi * ρ x : ℂ))) := by
  let g₀ : ℝ → ℂ := fun t ↦ (ρ t : ℂ)
  have hg₀_c1 : ContDiff ℝ 1 g₀ := Complex.ofRealCLM.contDiff.comp hρ
  have hg₀_supp_c : HasCompactSupport g₀ := hsupp.comp_left Complex.ofReal_zero
  obtain ⟨R, hRpos, hR⟩ := hg₀_supp_c.exists_pos_le_norm
  have hg₀_supp : Function.support g₀ ⊆ Icc (-R) R := fun t ht ↦ by
    by_contra hnot; refine ht (hR t ?_); rw [Real.norm_eq_abs]
    by_contra hlt; push Not at hlt; exact hnot (abs_le.mp hlt.le)
  obtain ⟨L_d, hLd⟩ := (hg₀_c1.continuous_deriv le_rfl).bounded_above_of_compact_support
    hg₀_supp_c.deriv
  let L_g : ℝ := max L_d 0
  have hg₀_lip : ∀ s₁ ∈ Icc (-R) R, ∀ s₂ ∈ Icc (-R) R, ‖g₀ s₁ - g₀ s₂‖ ≤ L_g * |s₁ - s₂| :=
    fun s₁ _ s₂ _ ↦ by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ (hg₀_c1.differentiable one_ne_zero) z)
        (fun z _ ↦ (hLd z).trans (le_max_left _ _)) convex_univ (mem_univ s₂) (mem_univ s₁)
  obtain ⟨M_g, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := g₀) hg₀_c1.continuous.continuousOn
  have hg_unif : TendstoUniformlyOn (fun (_ : ℝ) s' ↦ g₀ s') g₀ (𝓝[>] 0) (Icc (-R) R) := by
    rw [Metric.tendstoUniformlyOn_iff]; exact fun _ hδ ↦ .of_forall fun _ _ _ ↦ by simpa using hδ
  have hW_unif : TendstoUniformlyOn (fun (_ : ℝ) (_ : ℝ) ↦ -Complex.I)
      (fun _ ↦ -Complex.I) (𝓝[>] 0) (Icc (-R) R) := by
    rw [Metric.tendstoUniformlyOn_iff]; exact fun _ hδ ↦ .of_forall fun _ _ _ ↦ by simpa using hδ
  have hlim := Complex.tendsto_integral_div_perturbed_sokhotski
    (s := x) (R := R) (ε₀ := 1) (M_g := M_g) (L_g := L_g) (M_W := 1) (L_W := 0) (c₀ := 1)
    hRpos zero_lt_one zero_lt_one
    (g := fun s' _ ↦ g₀ s') (W := fun _ _ ↦ -Complex.I) (g₀ := g₀) (W₀ := fun _ ↦ -Complex.I)
    (fun _ _ ↦ hg₀_supp) (fun _ _ ↦ hg₀_c1.continuous) (fun _ _ ↦ hg₀_lip) (fun _ _ ↦ hMg)
    hg_unif hg₀_c1 hg₀_supp (fun _ _ ↦ continuousOn_const) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ _ ↦ by simp) hW_unif (by simp)
  have htarget : (Real.pi : ℂ) * Complex.hilbertTransformPV g₀ x -
      Complex.I * (Real.pi : ℂ) * (Real.sign (-Complex.I).im : ℂ) * g₀ x =
      (Real.pi * densityHilbert ρ x : ℂ) + Complex.I * (Real.pi * ρ x : ℂ) := by
    rw [show (-Complex.I).im = -1 by simp, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0),
      hilbertTransformPV_ofReal_eq_densityHilbert hsupp hρ x]
    simp only [g₀]; push_cast; ring
  rw [htarget] at hlim; refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (_hε : 0 < ε)
  rw [stieltjesTransform_eq_integral, integral_withDensity_eq_integral_toReal_smul
    (hρ.continuous.measurable.ennreal_ofReal) (ae_of_all _ fun t ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hnonneg t), Complex.real_smul]
  simp only [g₀, div_eq_mul_inv]; congr 2; push_cast; ring

/-- Finite-$N$ complex matrix residue limit of the resolvent at an arbitrary real point $c_0$:
$$\varepsilon G_{E_0}(c_0 - i\varepsilon) \longrightarrow
  i \sum_{\lambda_j = c_0} |\lambda_j\rangle\langle\lambda_j| \quad (\varepsilon \to 0^+).$$ -/
theorem tendsto_smul_matrixResolvent_eigenspace {N : ℕ} {E₀ : Matrix (Fin N) (Fin N) ℝ}
    (hE₀ : E₀.IsHermitian) (c₀ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ (ε : ℂ) • matrixResolvent (E₀.map Complex.ofReal)
        ((c₀ : ℂ) - Complex.I * (ε : ℂ)))
      (𝓝[>] 0)
      (𝓝 (Complex.I • ∑ i ∈ Finset.univ.filter (fun i ↦ hE₀.eigenvalues i = c₀),
        Matrix.of (fun r s ↦ ((hE₀.eigenvectorBasis i r : ℝ) : ℂ) *
          ((hE₀.eigenvectorBasis i s : ℝ) : ℂ)))) := by
  let P : Fin N → Matrix (Fin N) (Fin N) ℂ := fun i ↦
    Matrix.of (fun r s ↦ ((hE₀.eigenvectorBasis i r : ℝ) : ℂ) *
      ((hE₀.eigenvectorBasis i s : ℝ) : ℂ))
  have hterm (i : Fin N) :
      Tendsto (fun ε : ℝ ↦ ((ε : ℂ) * (((c₀ : ℂ) - Complex.I * (ε : ℂ)) -
          (hE₀.eigenvalues i : ℂ))⁻¹) • P i) (𝓝[>] 0)
        (𝓝 ((if hE₀.eigenvalues i = c₀ then Complex.I else 0) • P i)) := by
    refine Tendsto.smul_const ?_ (P i)
    split_ifs with hi
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      rw [hi, show (c₀ : ℂ) - Complex.I * (ε : ℂ) - (c₀ : ℂ) = -(Complex.I * (ε : ℂ)) by ring]
      exact (eq_mul_inv_iff_mul_eq₀ (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hεc))).mpr
        (by rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring)
    · have hcont : ContinuousAt (fun ε : ℝ ↦ (ε : ℂ) * (((c₀ : ℂ) - Complex.I * (ε : ℂ)) -
          (hE₀.eigenvalues i : ℂ))⁻¹) 0 := by
        refine Complex.continuous_ofReal.continuousAt.mul (ContinuousAt.inv₀ (by fun_prop) ?_)
        simp only [ofReal_zero, mul_zero, sub_zero]
        exact sub_ne_zero.mpr (Complex.ofReal_injective.ne (Ne.symm hi))
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun i _ ↦ hterm i
  have hrhs : (∑ i : Fin N, (if hE₀.eigenvalues i = c₀ then Complex.I else 0) • P i) =
      Complex.I • ∑ i ∈ Finset.univ.filter (fun i ↦ hE₀.eigenvalues i = c₀), P i := by
    rw [Finset.smul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hrhs] at hsum; refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [matrixResolvent_map_ofReal_eq_sum hE₀ (by simp [hε.ne']), Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul _ _ _).symm

/-- Finite-$N$ imaginary-part matrix residue Sokhotski--Plemelj identity:
$$\varepsilon\,\mathrm{Im}\,G_{E_0}(c_0 - i\varepsilon) \longrightarrow
  \sum_{\lambda_j = c_0} |\lambda_j\rangle\langle\lambda_j| \quad (\varepsilon \to 0^+).$$ -/
theorem tendsto_smul_im_matrixResolvent_eigenspace {N : ℕ} {E₀ : Matrix (Fin N) (Fin N) ℝ}
    (hE₀ : E₀.IsHermitian) (c₀ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ ε • (matrixResolvent (E₀.map Complex.ofReal)
        ((c₀ : ℂ) - Complex.I * (ε : ℂ))).map Complex.im)
      (𝓝[>] 0)
      (𝓝 (∑ i ∈ Finset.univ.filter (fun i ↦ hE₀.eigenvalues i = c₀),
        Matrix.of (fun r s ↦ hE₀.eigenvectorBasis i r * hE₀.eigenvectorBasis i s))) := by
  have hcont : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.map Complex.im) := by fun_prop
  have hlim := (hcont.tendsto _).comp (tendsto_smul_matrixResolvent_eigenspace hE₀ c₀)
  have hrhs :
      (Complex.I • ∑ i ∈ Finset.univ.filter (fun i ↦ hE₀.eigenvalues i = c₀),
          Matrix.of (fun r s ↦ ((hE₀.eigenvectorBasis i r : ℝ) : ℂ) *
            ((hE₀.eigenvectorBasis i s : ℝ) : ℂ))).map Complex.im =
        ∑ i ∈ Finset.univ.filter (fun i ↦ hE₀.eigenvalues i = c₀),
          Matrix.of (fun r s ↦ hE₀.eigenvectorBasis i r * hE₀.eigenvectorBasis i s) := by
    ext r s; simp [Matrix.sum_apply, Complex.im_sum]
  rw [hrhs] at hlim; refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (_hε : 0 < ε); ext r s; simp

/-- Finite-$N$ eigenspace overlap residue identity in `dotProduct` / `mulVec` form: as
$\varepsilon \to 0^+$, $\varepsilon\,\mathrm{Im}\,(v \cdot G_{E_0}(c_0 - i\varepsilon) v)$
converges to $\sum_{\lambda_i = c_0} \langle v, u_i\rangle^2$. -/
theorem tendsto_mul_im_dotProduct_matrixResolvent_eigenspace {N : ℕ}
    {E₀ : Matrix (Fin N) (Fin N) ℝ} (hE₀ : E₀.IsHermitian) (c₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    Tendsto
      (fun ε : ℝ ↦ ε * (dotProduct (fun r ↦ (v r : ℂ))
        ((matrixResolvent (E₀.map Complex.ofReal)
          ((c₀ : ℂ) - Complex.I * (ε : ℂ))).mulVec (fun r ↦ (v r : ℂ)))).im)
      (𝓝[>] 0)
      (𝓝 (∑ i ∈ Finset.univ.filter (fun i ↦ hE₀.eigenvalues i = c₀),
        ⟪v, hE₀.eigenvectorBasis i⟫_ℝ ^ 2)) := by
  have hcont : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦
      dotProduct v.ofLp (M.mulVec v.ofLp)) := by simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hlim := (hcont.tendsto _).comp (tendsto_smul_im_matrixResolvent_eigenspace hE₀ c₀)
  have hrhs :
      dotProduct v.ofLp ((∑ i ∈ Finset.univ.filter (fun i ↦ hE₀.eigenvalues i = c₀),
        Matrix.of (fun r s ↦ hE₀.eigenvectorBasis i r * hE₀.eigenvectorBasis i s)).mulVec v.ofLp) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ hE₀.eigenvalues i = c₀),
        ⟪v, hE₀.eigenvectorBasis i⟫_ℝ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.of_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs] at hlim; refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (_hε : 0 < ε)
  simp only [Function.comp_def, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite-$N$ eigenspace overlap residue identity in `EuclideanSpace` inner-product form: as
$\varepsilon \to 0^+$, $\varepsilon\,\mathrm{Im}\,\langle v, G_{E_0}(c_0 - i\varepsilon) v\rangle$
converges to $\sum_{\lambda_i = c_0} \langle v, u_i\rangle^2$. -/
theorem tendsto_mul_im_inner_matrixResolvent_eigenspace {N : ℕ}
    {E₀ : Matrix (Fin N) (Fin N) ℝ} (hE₀ : E₀.IsHermitian) (c₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    Tendsto
      (fun ε : ℝ ↦ ε * (⟪WithLp.toLp 2 (fun r ↦ (v r : ℂ)),
        WithLp.toLp 2 ((matrixResolvent (E₀.map Complex.ofReal)
          ((c₀ : ℂ) - Complex.I * (ε : ℂ))).mulVec (fun r ↦ (v r : ℂ)))⟫_ℂ).im)
      (𝓝[>] 0)
      (𝓝 (∑ i ∈ Finset.univ.filter (fun i ↦ hE₀.eigenvalues i = c₀),
        ⟪v, hE₀.eigenvectorBasis i⟫_ℝ ^ 2)) := by
  refine (tendsto_mul_im_dotProduct_matrixResolvent_eigenspace hE₀ c₀ v).congr fun ε ↦ ?_
  congr 2; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; congr 1; ext r; simp

/-! ### Section 3: Matrix & Scalar $M$-Transforms, Moment Series, and $\psi$-Transform -/

/-- The matrix $M$-transform (matrix moment-generating function) $M_E(z) = z G_E(z) - I$. -/
def matrixMTransform {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ := z • matrixResolvent E z - 1

/-- Definitional unfolding of `matrixMTransform`. -/
theorem matrixMTransform_def {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    matrixMTransform E z = z • matrixResolvent E z - 1 := by rw [matrixMTransform]

/-- At $z = 0$ for an invertible matrix $E$, $M_E(0) = -I$. -/
theorem matrixMTransform_zero {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ} (_hE : IsUnit E) :
    matrixMTransform E 0 = -1 := by simp [matrixMTransform_def]

/-- Algebraic factorization $M_E(z) = E G_E(z)$ whenever $z I - E$ is invertible. -/
theorem matrixMTransform_eq_mul_matrixResolvent {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hu : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E)) :
    matrixMTransform E z = E * matrixResolvent E z := by
  have h := mul_matrixResolvent hu; rw [sub_mul, smul_mul_assoc, one_mul] at h
  rw [matrixMTransform_def, ← h]; abel

/-- Commuted factorization $M_E(z) = G_E(z) E$ whenever $z I - E$ is invertible. -/
theorem matrixMTransform_eq_matrixResolvent_mul {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hu : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E)) :
    matrixMTransform E z = matrixResolvent E z * E := by
  have h := matrixResolvent_mul hu; rw [mul_sub, mul_smul_comm, mul_one] at h
  rw [matrixMTransform_def, ← h]; abel

/-- Equality of matrix $M$-transforms $M_E(z) = M_C(Z)$ at $z \neq 0$ implies
$G_E(z) = (Z / z) G_C(Z)$. -/
theorem matrixResolvent_eq_of_matrixMTransform_eq {N : ℕ} {E C : Matrix (Fin N) (Fin N) ℂ}
    {z Z : ℂ} (hz : z ≠ 0) (hM : matrixMTransform E z = matrixMTransform C Z) :
    matrixResolvent E z = (Z / z) • matrixResolvent C Z := by
  rw [matrixMTransform_def, matrixMTransform_def, sub_left_inj] at hM
  rw [← inv_smul_smul₀ hz (matrixResolvent E z), hM, smul_smul, div_eq_inv_mul]

/-- The finite-$N$ scalar $M$-transform $m_E(z) = N^{-1} \mathrm{Tr}\,M_E(z)$. -/
def finiteMTransform {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : ℂ :=
  (N : ℂ)⁻¹ * (matrixMTransform E z).trace

/-- Definitional unfolding of `finiteMTransform`. -/
theorem finiteMTransform_def {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    finiteMTransform E z = (N : ℂ)⁻¹ * (matrixMTransform E z).trace := by rw [finiteMTransform]

/-- Relation $m_E(z) = z g_E(z) - 1$ for $1 \le N$. -/
theorem finiteMTransform_eq_mul_finiteStieltjes_sub_one {N : ℕ} (hN : 1 ≤ N)
    (E : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    finiteMTransform E z = z * finiteStieltjes E z - 1 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < N).ne'
  rw [finiteMTransform_def, matrixMTransform_def, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, finiteStieltjes_def, smul_eq_mul]
  field_simp [hNc]

/-- Trace factorization $m_E(z) = N^{-1}\mathrm{Tr}(E G_E(z))$ when $z I - E$ is invertible. -/
theorem finiteMTransform_eq_trace_mul_matrixResolvent {N : ℕ} {E : Matrix (Fin N) (Fin N) ℂ}
    {z : ℂ} (hu : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - E)) :
    finiteMTransform E z = (N : ℂ)⁻¹ * (E * matrixResolvent E z).trace := by
  rw [finiteMTransform_def, matrixMTransform_eq_mul_matrixResolvent hu]

/-- The scalar $M$-transform $m_\rho(z) = z g_\rho(z) - 1$ of a Borel measure $\rho$ on
$\mathbb{R}$. -/
def scalarMTransform (ρ : Measure ℝ) (z : ℂ) : ℂ := z * stieltjesTransform ρ z - 1

/-- Definitional unfolding of `scalarMTransform`. -/
theorem scalarMTransform_def (ρ : Measure ℝ) (z : ℂ) :
    scalarMTransform ρ z = z * stieltjesTransform ρ z - 1 := by rw [scalarMTransform]

/-- At $z = 0$ when $0 \notin \mathrm{supp}(\rho)$ for a probability measure $\rho$,
$m_\rho(0) = -1$. -/
theorem scalarMTransform_zero {ρ : Measure ℝ} [_hρ : IsProbabilityMeasure ρ] (_h0 : 0 ∉ ρ.support) :
    scalarMTransform ρ 0 = -1 := by
  simp [scalarMTransform_def]

/-- Empirical spectral measure bridge for `finiteMTransform` when $\mathrm{Im}\,z \neq 0$. -/
theorem finiteMTransform_map_ofReal_eq_scalarMTransform {N : ℕ} [NeZero N]
    {E₀ : Matrix (Fin N) (Fin N) ℝ} (hE₀ : E₀.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    finiteMTransform (E₀.map Complex.ofReal) z = scalarMTransform (E₀.spectralMeasure hE₀) z := by
  rw [finiteMTransform_eq_mul_finiteStieltjes_sub_one (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)),
    scalarMTransform_def, finiteStieltjes_map_ofReal_eq_stieltjesTransform hE₀ hz]

/-- Integral representation $m_\rho(z) = \int \frac{x}{z - x}\,d\rho(x)$ for any probability measure
$\rho$ on $\mathbb{R}$ and $\mathrm{Im}\,z \neq 0$. -/
theorem scalarMTransform_eq_integral (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {z : ℂ}
    (hz : z.im ≠ 0) : scalarMTransform ρ z = ∫ x, (x : ℂ) / (z - (x : ℂ)) ∂ρ := by
  have hint_res : Integrable (fun x : ℝ ↦ (z - (x : ℂ))⁻¹) ρ :=
    (integrable_resolvent_of_im_ne_zero (μ := ρ) hz).neg.congr (ae_of_all _ fun x ↦ by
      simp only [Pi.neg_apply, resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, ← inv_neg,
        neg_sub])
  have h1 : (1 : ℂ) = ∫ _ : ℝ, (1 : ℂ) ∂ρ := by rw [integral_const, probReal_univ, one_smul]
  rw [scalarMTransform_def, stieltjesTransform_eq_integral, ← integral_const_mul, h1,
    ← integral_sub (hint_res.const_mul z) (integrable_const _)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hzx : z - (x : ℂ) ≠ 0 := fun heq ↦ hz (by simpa using congrArg Complex.im heq)
  field_simp [hzx]; ring

/-- Scalar $M$-transform of a Dirac point mass $\delta_c$ for $z \neq c$. -/
theorem scalarMTransform_dirac {c : ℝ} {z : ℂ} (hz : z ≠ (c : ℂ)) :
    scalarMTransform (Measure.dirac c) z = (c : ℂ) / (z - (c : ℂ)) := by
  rw [scalarMTransform_def, stieltjesTransform_dirac]; field_simp [sub_ne_zero.mpr hz]; ring

/-- Sokhotski--Plemelj boundary limit for `scalarMTransform` at $x - i 0^+$:
$$m_\rho(x - i\varepsilon) \longrightarrow (\pi x h_\rho(x) - 1) + i \pi x \rho(x)
  \quad (\varepsilon \to 0^+).$$ -/
theorem tendsto_scalarMTransform_sokhotski {ρ : ℝ → ℝ}
    (hsupp : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (hnonneg : ∀ t, 0 ≤ ρ t) (x : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ scalarMTransform (volume.withDensity fun t ↦ ENNReal.ofReal (ρ t))
        ((x : ℂ) - Complex.I * (ε : ℂ)))
      (𝓝[>] 0)
      (𝓝 (((Real.pi * x * densityHilbert ρ x - 1 : ℝ) : ℂ) +
        Complex.I * ((Real.pi * x * ρ x : ℝ) : ℂ))) := by
  have hz : Tendsto (fun ε : ℝ ↦ (x : ℂ) - Complex.I * (ε : ℂ)) (𝓝[>] 0) (𝓝 (x : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
      ((by fun_prop : Continuous (fun ε : ℝ ↦ (x : ℂ) - Complex.I * (ε : ℂ))).tendsto 0))
  have hlim := (hz.mul (tendsto_stieltjesTransform_sokhotski hsupp hρ hnonneg x)).sub_const 1
  have htarget :
      (x : ℂ) * ((Real.pi * densityHilbert ρ x : ℂ) + Complex.I * (Real.pi * ρ x : ℂ)) - 1 =
        ((Real.pi * x * densityHilbert ρ x - 1 : ℝ) : ℂ) +
          Complex.I * ((Real.pi * x * ρ x : ℝ) : ℂ) := by push_cast; ring
  rw [htarget] at hlim; exact hlim.congr fun _ ↦ (scalarMTransform_def _ _).symm

/-- The $k$-th moment $m_{\rho, k} = \int x^k\,d\rho(x)$ of a Borel measure $\rho$ on
$\mathbb{R}$. -/
def measureMoment (ρ : Measure ℝ) (k : ℕ) : ℝ := ∫ x, x ^ k ∂ρ

/-- Definitional unfolding of `measureMoment`. -/
theorem measureMoment_def (ρ : Measure ℝ) (k : ℕ) :
    measureMoment ρ k = ∫ x, x ^ k ∂ρ := by rw [measureMoment]

/-- Zeroth moment of a probability measure equals $1$. -/
@[simp, grind =] theorem measureMoment_zero (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    measureMoment ρ 0 = 1 := by simp [measureMoment_def]

/-- Moments of a Dirac point mass $\delta_c$. -/
@[simp, grind =] theorem measureMoment_dirac (c : ℝ) (k : ℕ) :
    measureMoment (Measure.dirac c) k = c ^ k := by simp [measureMoment_def]

/-- The $k$-th normalized matrix moment $m_{E, k} = N^{-1}\mathrm{Tr}(E^k)$. -/
def matrixMoment {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) : ℂ := (N : ℂ)⁻¹ * (E ^ k).trace

/-- Definitional unfolding of `matrixMoment`. -/
theorem matrixMoment_def {N : ℕ} (E : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    matrixMoment E k = (N : ℂ)⁻¹ * (E ^ k).trace := by rw [matrixMoment]

/-- Zeroth normalized matrix moment equals $1$ for $1 \le N$. -/
theorem matrixMoment_zero {N : ℕ} (hN : 1 ≤ N) (E : Matrix (Fin N) (Fin N) ℂ) :
    matrixMoment E 0 = 1 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < N).ne'
  rw [matrixMoment_def, pow_zero, Matrix.trace_one, Fintype.card_fin, inv_mul_cancel₀ hNc]

/-- Empirical spectral measure bridge for matrix moments of a real symmetric matrix $E_0$. -/
theorem matrixMoment_map_ofReal_eq_measureMoment {N : ℕ} [NeZero N]
    {E₀ : Matrix (Fin N) (Fin N) ℝ} (hE₀ : E₀.IsHermitian) (k : ℕ) :
    matrixMoment (E₀.map Complex.ofReal) k = (measureMoment (E₀.spectralMeasure hE₀) k : ℂ) := by
  rw [measureMoment_def, Matrix.integral_pow_spectralMeasure, Fintype.card_fin, matrixMoment_def,
    RCLike.re_to_real]
  have hpow : (E₀.map Complex.ofReal) ^ k = (E₀ ^ k).map Complex.ofReal :=
    ((Complex.ofRealHom.mapMatrix : Matrix (Fin N) (Fin N) ℝ →+* _).map_pow E₀ k).symm
  rw [hpow, Matrix.trace]; simp [Matrix.trace]

private lemma ae_abs_le_of_support_subset_Icc {ρ : Measure ℝ} {R : ℝ}
    (hsupp : ρ.support ⊆ Set.Icc (-R) R) : ∀ᵐ x : ℝ ∂ρ, |x| ≤ R := by
  filter_upwards [Measure.support_mem_ae (μ := ρ)] with x hx; exact abs_le.mpr (hsupp hx)

/-- Convergent Laurent series `HasSum` for `scalarMTransform` of a probability measure supported
in $[-R, R]$ when $R < \|z\|$. -/
theorem hasSum_scalarMTransform {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ρ.support ⊆ Set.Icc (-R) R) {z : ℂ} (hz : R < ‖z‖) :
    HasSum (fun k : ℕ ↦ (measureMoment ρ (k + 1) : ℂ) * (z ^ (k + 1))⁻¹)
      (scalarMTransform ρ z) := by
  have hae : ∀ᵐ x : ℝ ∂ρ, ‖(x : ℂ) - 0‖ ≤ R := by
    filter_upwards [ae_abs_le_of_support_subset_Icc hsupp] with x hx
    simpa [Real.norm_eq_abs] using hx
  have hres := (MeasureTheory.hasSum_resolventTransform_of_ae_norm_le (μ := ρ) (c := 0) hae
    (by simpa using hz)).neg
  rw [← ProbabilityTheory.cauchyTransform_def, ← stieltjesTransform_def] at hres
  have hmul := hres.mul_left z
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt hR hz)
  have hterm (n : ℕ) :
      z * -(-(∫ x : ℝ, ((x : ℂ) - 0) ^ n ∂ρ) * (z - 0)⁻¹ ^ (n + 1)) =
        (measureMoment ρ n : ℂ) * z * z⁻¹ ^ (n + 1) := by
    simp only [sub_zero, neg_neg, neg_mul]
    have hint : ∫ x : ℝ, (x : ℂ) ^ n ∂ρ = (measureMoment ρ n : ℂ) := by
      rw [measureMoment_def, ← integral_complex_ofReal]; congr 1; ext x; simp
    rw [hint]; ring
  simp_rw [hterm] at hmul
  have hshift := (hasSum_nat_add_iff' 1).mpr hmul
  rw [Finset.sum_range_one, measureMoment_zero, Complex.ofReal_one, one_mul, zero_add, pow_one,
    mul_inv_cancel₀ hz_ne, ← scalarMTransform_def] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  rw [pow_succ' z⁻¹, ← mul_assoc, mul_assoc (measureMoment ρ (k + 1) : ℂ), mul_inv_cancel₀ hz_ne,
    mul_one, inv_pow]

/-- Laurent series expansion $m_\rho(z) = \sum_{k=0}^\infty m_{\rho, k+1} z^{-(k+1)}$ for a
probability measure supported in $[-R, R]$ and $R < \|z\|$. -/
theorem scalarMTransform_eq_tsum {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ρ.support ⊆ Set.Icc (-R) R) {z : ℂ} (hz : R < ‖z‖) :
    scalarMTransform ρ z = ∑' k : ℕ, (measureMoment ρ (k + 1) : ℂ) * (z ^ (k + 1))⁻¹ :=
  (hasSum_scalarMTransform hR hsupp hz).tsum_eq.symm

/-- Free-probability $\psi$-transform
$\psi_\rho(z) = \int \frac{z x}{1 - z x}\,d\rho(x)$ of a Borel measure $\rho$ on $\mathbb{R}$. -/
def psiTransform (ρ : Measure ℝ) (z : ℂ) : ℂ := ∫ x, (z * (x : ℂ)) / (1 - z * (x : ℂ)) ∂ρ

/-- Definitional unfolding of `psiTransform`. -/
theorem psiTransform_def (ρ : Measure ℝ) (z : ℂ) :
    psiTransform ρ z = ∫ x, (z * (x : ℂ)) / (1 - z * (x : ℂ)) ∂ρ := by rw [psiTransform]

/-- At $z = 0$, $\psi_\rho(0) = 0$. -/
@[simp, grind =]
theorem psiTransform_zero (ρ : Measure ℝ) : psiTransform ρ 0 = 0 := by simp [psiTransform_def]

/-- $\psi$-transform of a Dirac point mass $\delta_c$. -/
@[simp, grind =]
theorem psiTransform_dirac (c : ℝ) (z : ℂ) :
    psiTransform (Measure.dirac c) z = (z * (c : ℂ)) / (1 - z * (c : ℂ)) := by
  rw [psiTransform_def, integral_dirac]

/-- Reciprocal-argument identity $\psi_\rho(z) = m_\rho(z^{-1})$ for a probability measure $\rho$
whenever $\mathrm{Im}\,z \neq 0$. -/
theorem psiTransform_eq_scalarMTransform_inv (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {z : ℂ}
    (hz : z.im ≠ 0) : psiTransform ρ z = scalarMTransform ρ z⁻¹ := by
  have hz_ne : z ≠ 0 := fun h ↦ hz (by simp [h])
  have hinv_im : (z⁻¹).im ≠ 0 := by
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hz) (Complex.normSq_pos.mpr hz_ne).ne'
  rw [scalarMTransform_eq_integral ρ hinv_im, psiTransform_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hden1 : z⁻¹ - (x : ℂ) ≠ 0 := fun h ↦ hinv_im (by simpa using congrArg Complex.im h)
  have hden2 : 1 - z * (x : ℂ) ≠ 0 := fun h ↦ hden1 (by
    calc z⁻¹ - (x : ℂ) = z⁻¹ * (1 - z * (x : ℂ)) := by field_simp [hz_ne]
      _ = 0 := by rw [h, mul_zero])
  field_simp [hz_ne, hden1, hden2]

/-- Convergent power-series `HasSum` for `psiTransform`: if $\rho$ is a finite measure supported in
$[-R, R]$ and $\|z\| R < 1$, then
$\psi_\rho(z) = \sum_{k=0}^\infty m_{\rho, k+1} z^{k+1}$. -/
theorem hasSum_psiTransform {ρ : Measure ℝ} [IsFiniteMeasure ρ] {R : ℝ}
    (hsupp : ρ.support ⊆ Set.Icc (-R) R) {z : ℂ} (hz : ‖z‖ * R < 1) :
    HasSum (fun k : ℕ ↦ (measureMoment ρ (k + 1) : ℂ) * z ^ (k + 1)) (psiTransform ρ z) := by
  have hae : ∀ᵐ x : ℝ ∂ρ, |x| ≤ R := ae_abs_le_of_support_subset_Icc hsupp
  let r : ℝ := max (‖z‖ * R) 0
  have hterm (k : ℕ) : (measureMoment ρ (k + 1) : ℂ) * z ^ (k + 1) =
      ∫ x : ℝ, (z * (x : ℂ)) ^ (k + 1) ∂ρ := by
    rw [measureMoment_def, ← integral_complex_ofReal]
    have hpow : (fun x : ℝ ↦ (z * (x : ℂ)) ^ (k + 1)) =
        fun x : ℝ ↦ ((x ^ (k + 1) : ℝ) : ℂ) * z ^ (k + 1) := by ext x; push_cast; ring
    rw [hpow, integral_mul_const]
  simp_rw [hterm]; rw [psiTransform_def]
  refine hasSum_integral_of_dominated_convergence (fun k _ ↦ r ^ (k + 1)) (fun k ↦ by fun_prop)
    (fun k ↦ ?_) (ae_of_all _ fun _ ↦ ?_) (integrable_const _) ?_
  · filter_upwards [hae] with x hx
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg z)).trans (le_max_left _ _)) (k + 1)
  · simpa [pow_succ] using
      (summable_geometric_of_lt_one (le_max_right _ _) (max_lt hz zero_lt_one)).mul_right r
  · filter_upwards [hae] with x hx
    have hzx : ‖z * (x : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hx (norm_nonneg z)).trans_lt hz
    simpa [pow_succ', div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one hzx).mul_left (z * (x : ℂ))

/-- Power-series expansion $\psi_\rho(z) = \sum_{k=0}^\infty m_{\rho, k+1} z^{k+1}$ for a finite
measure $\rho$ supported in $[-R, R]$ when $\|z\| R < 1$. -/
theorem psiTransform_eq_tsum {ρ : Measure ℝ} [IsFiniteMeasure ρ] {R : ℝ}
    (hsupp : ρ.support ⊆ Set.Icc (-R) R) {z : ℂ} (hz : ‖z‖ * R < 1) :
    psiTransform ρ z = ∑' k : ℕ, (measureMoment ρ (k + 1) : ℂ) * z ^ (k + 1) :=
  (hasSum_psiTransform hsupp hz).tsum_eq.symm

/-- Schwarz reflection / conjugation symmetry $\psi_\rho(\bar{z}) = \overline{\psi_\rho(z)}$. -/
theorem psiTransform_conj (ρ : Measure ℝ) (z : ℂ) :
    psiTransform ρ (star z) = star (psiTransform ρ z) := by
  rw [psiTransform_def, psiTransform_def]
  change (∫ x : ℝ, (conj z * (x : ℂ)) / (1 - conj z * (x : ℂ)) ∂ρ) =
    conj (∫ x : ℝ, (z * (x : ℂ)) / (1 - z * (x : ℂ)) ∂ρ)
  rw [← integral_conj]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp)

/-- **Strict complex differentiability of `psiTransform` at $0$**: for any compactly supported
finite Borel measure $\rho$ on $\mathbb{R}$, $\psi_\rho$ has strict complex derivative
$m_{\rho, 1} = \int x\,d\rho(x)$ at $0$. -/
theorem hasStrictDerivAt_psiTransform_zero {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hsupp : ∃ R ≥ (0 : ℝ), ρ.support ⊆ Set.Icc (-R) R) :
    HasStrictDerivAt (psiTransform ρ) (measureMoment ρ 1 : ℂ) 0 := by
  obtain ⟨R, hR, hRsupp⟩ := hsupp
  have hae : ∀ᵐ x : ℝ ∂ρ, |x| ≤ R := ae_abs_le_of_support_subset_Icc hRsupp
  rw [HasStrictDerivAt, hasDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let δ₁ : ℝ := 1 / (2 * (R + 1))
  let C : ℝ := 6 * R ^ 2 * ρ.real Set.univ
  have hC : 0 ≤ C := by positivity
  let δ : ℝ := min δ₁ (c / (2 * (C + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [Metric.ball_mem_nhds ((0 : ℂ), (0 : ℂ)) hδ] with ⟨z, w⟩ hp
  simp only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] at hp
  have hzR : ‖z‖ * R ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (R + 1))).mp
      (hp.1.trans_le (min_le_left _ _))
    nlinarith [norm_nonneg z]
  have hwR : ‖w‖ * R ≤ 1 / 2 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (R + 1))).mp
      (hp.2.trans_le (min_le_left _ _))
    nlinarith [norm_nonneg w]
  have hden_ge (u : ℂ) (hu : ‖u‖ * R ≤ 1 / 2) (x : ℝ) (hx : |x| ≤ R) :
      (1 / 2 : ℝ) ≤ ‖1 - u * (x : ℂ)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (u * (x : ℂ))
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
    linarith [(mul_le_mul_of_nonneg_left hx (norm_nonneg u)).trans hu]
  have hint_u (u : ℂ) (hu : ‖u‖ * R ≤ 1 / 2) :
      Integrable (fun x : ℝ ↦ (u * (x : ℂ)) / (1 - u * (x : ℂ))) ρ := by
    refine Integrable.of_bound ((measurable_const.mul Complex.continuous_ofReal.measurable).div
      (measurable_const.sub (measurable_const.mul
        Complex.continuous_ofReal.measurable))).aestronglyMeasurable (2 * (‖u‖ * R)) ?_
    filter_upwards [hae] with x hx
    have hd := hden_ge u hu x hx
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      div_le_iff₀ (lt_of_lt_of_le (by positivity) hd)]
    linarith [(mul_le_mul_of_nonneg_left hx (norm_nonneg u)),
      mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 2 * (‖u‖ * R))]
  have hint_lin : Integrable (fun x : ℝ ↦ (z - w) * (x : ℂ)) ρ := by
    refine Integrable.of_bound (by fun_prop) (‖z - w‖ * R) ?_
    filter_upwards [hae] with x hx; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have hlin_eq : (z - w) • (measureMoment ρ 1 : ℂ) = ∫ x : ℝ, (z - w) * (x : ℂ) ∂ρ := by
    rw [smul_eq_mul, measureMoment_def, ← integral_complex_ofReal, ← integral_const_mul]
    congr 1; ext x; simp
  have hint_diff :
      (∫ x : ℝ, (z * (x : ℂ)) / (1 - z * (x : ℂ)) ∂ρ) -
          (∫ x : ℝ, (w * (x : ℂ)) / (1 - w * (x : ℂ)) ∂ρ) -
          (∫ x : ℝ, (z - w) * (x : ℂ) ∂ρ) =
        ∫ x : ℝ, ((z * (x : ℂ)) / (1 - z * (x : ℂ)) - (w * (x : ℂ)) / (1 - w * (x : ℂ)) -
          (z - w) * (x : ℂ)) ∂ρ :=
    (congrArg (· - ∫ x : ℝ, (z - w) * (x : ℂ) ∂ρ)
      (integral_sub (hint_u z hzR) (hint_u w hwR)).symm).trans
      (integral_sub ((hint_u z hzR).sub (hint_u w hwR)) hint_lin).symm
  dsimp only; rw [psiTransform_def, psiTransform_def, hlin_eq, hint_diff]
  have hbound :
      ‖∫ x : ℝ, ((z * (x : ℂ)) / (1 - z * (x : ℂ)) - (w * (x : ℂ)) / (1 - w * (x : ℂ)) -
          (z - w) * (x : ℂ)) ∂ρ‖ ≤ C * (‖z‖ + ‖w‖) * ‖z - w‖ := by
    refine (norm_integral_le_of_norm_le
      (integrable_const (6 * R ^ 2 * (‖z‖ + ‖w‖) * ‖z - w‖)) ?_).trans ?_
    · filter_upwards [hae] with x hx
      have hdz := hden_ge z hzR x hx; have hdw := hden_ge w hwR x hx
      have hdz_ne : 1 - z * (x : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hdz)
      have hdw_ne : 1 - w * (x : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hdw)
      have halg : (z * (x : ℂ)) / (1 - z * (x : ℂ)) - (w * (x : ℂ)) / (1 - w * (x : ℂ)) -
          (z - w) * (x : ℂ) = ((z - w) * (x : ℂ) ^ 2 * (z + w - z * w * (x : ℂ))) /
            ((1 - z * (x : ℂ)) * (1 - w * (x : ℂ))) := by
        apply eq_div_of_mul_eq (mul_ne_zero hdz_ne hdw_ne)
        have h1 : ((z * (x : ℂ)) / (1 - z * (x : ℂ))) *
            ((1 - z * (x : ℂ)) * (1 - w * (x : ℂ))) = z * (x : ℂ) * (1 - w * (x : ℂ)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hdz_ne]
        have h2 : ((w * (x : ℂ)) / (1 - w * (x : ℂ))) *
            ((1 - z * (x : ℂ)) * (1 - w * (x : ℂ))) = w * (x : ℂ) * (1 - z * (x : ℂ)) := by
          rw [mul_comm (1 - z * (x : ℂ)), ← mul_assoc, div_mul_cancel₀ _ hdw_ne]
        rw [sub_mul, sub_mul, h1, h2]; ring
      rw [halg, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      have hden_prod : (1 / 4 : ℝ) ≤ ‖1 - z * (x : ℂ)‖ * ‖1 - w * (x : ℂ)‖ := by
        nlinarith [norm_nonneg (1 - z * (x : ℂ)), norm_nonneg (1 - w * (x : ℂ))]
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden_prod)]
      have hnum_z : ‖z + w - z * w * (x : ℂ)‖ ≤ 3 / 2 * (‖z‖ + ‖w‖) := by
        have h3 : ‖z * w * (x : ℂ)‖ ≤ ‖z‖ * (1 / 2) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hx (norm_nonneg w)).trans hwR) (norm_nonneg z)
        nlinarith [norm_sub_le (z + w) (z * w * (x : ℂ)), norm_add_le z w, norm_nonneg w]
      have hstep1 : ‖z - w‖ * |x| ^ 2 * ‖z + w - z * w * (x : ℂ)‖ ≤
          ‖z - w‖ * R ^ 2 * (3 / 2 * (‖z‖ + ‖w‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx 2)
          (norm_nonneg _)) hnum_z (norm_nonneg _) (by positivity)
      have hstep1' : ‖z - w‖ * R ^ 2 * (3 / 2 * (‖z‖ + ‖w‖)) =
          6 * R ^ 2 * (‖z‖ + ‖w‖) * ‖z - w‖ * (1 / 4) := by ring
      exact (hstep1.trans_eq hstep1').trans (mul_le_mul_of_nonneg_left hden_prod (by positivity))
    · rw [integral_const, smul_eq_mul]; exact le_of_eq (by simp only [C]; ring)
  refine hbound.trans ?_
  have hzw_sum : ‖z‖ + ‖w‖ ≤ 2 * (c / (2 * (C + 1))) := by
    linarith [hp.1.le.trans (min_le_right δ₁ _), hp.2.le.trans (min_le_right δ₁ _)]
  have hC_lt : C * (2 * (c / (2 * (C + 1)))) ≤ c := by
    have hpos : (0 : ℝ) < C + 1 := by positivity
    calc C * (2 * (c / (2 * (C + 1)))) = c * (C / (C + 1)) := by field_simp [hpos.ne']
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) hc.le
      _ = c := mul_one c
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hzw_sum hC).trans hC_lt) (norm_nonneg (z - w))

/-! ### Section 4: Analytic $\chi$-Transform, $S$-Transform, Free Product & Rectangular Scaling -/

/-- Domain condition for local analytic invertibility of $\psi_\rho$ at $0$: $\rho$ is a finite
compactly supported Borel measure on $\mathbb{R}$ with nonzero first moment
$m_{\rho, 1} = \int x\,d\rho(x) \neq 0$. -/
def HasCompactNonzeroMean (ρ : Measure ℝ) : Prop :=
  IsFiniteMeasure ρ ∧ (∃ R ≥ (0 : ℝ), ρ.support ⊆ Set.Icc (-R) R) ∧ measureMoment ρ 1 ≠ 0

/-- Definitional unfolding of `HasCompactNonzeroMean`. -/
theorem hasCompactNonzeroMean_def (ρ : Measure ℝ) :
    HasCompactNonzeroMean ρ =
      (IsFiniteMeasure ρ ∧ (∃ R ≥ (0 : ℝ), ρ.support ⊆ Set.Icc (-R) R) ∧ measureMoment ρ 1 ≠ 0) :=
  by rw [HasCompactNonzeroMean]

/-- Logical characterization of `HasCompactNonzeroMean`. -/
@[simp, grind =]
theorem hasCompactNonzeroMean_iff (ρ : Measure ℝ) :
    HasCompactNonzeroMean ρ ↔
      IsFiniteMeasure ρ ∧ (∃ R ≥ (0 : ℝ), ρ.support ⊆ Set.Icc (-R) R) ∧ measureMoment ρ 1 ≠ 0 :=
  by rw [hasCompactNonzeroMean_def]

/-- A Dirac point mass $\delta_c$ with $c \neq 0$ satisfies `HasCompactNonzeroMean`. -/
theorem hasCompactNonzeroMean_dirac {c : ℝ} (hc : c ≠ 0) :
    HasCompactNonzeroMean (Measure.dirac c) := by
  rw [hasCompactNonzeroMean_iff]
  refine ⟨inferInstance, ⟨|c|, abs_nonneg c, fun x hx ↦ ?_⟩, by simpa using hc⟩
  have hmem : x ∈ ({c} : Set ℝ) := by
    by_contra hxc
    exact (Measure.notMem_support_iff.mpr
      (Filter.eventually_smallSets.mpr ⟨{c}ᶜ, isClosed_singleton.isOpen_compl.mem_nhds hxc,
        fun t ht ↦ measure_mono_null ht (by simp)⟩)) hx
  rw [mem_singleton_iff.mp hmem]; exact abs_le.mp le_rfl

/-- The empirical spectral measure of a real symmetric matrix $A$ of positive size with nonzero
trace satisfies `HasCompactNonzeroMean`. -/
theorem hasCompactNonzeroMean_spectralMeasure {T : ℕ} [NeZero T]
    {A : Matrix (Fin T) (Fin T) ℝ} (hA : A.IsHermitian) (htr : A.trace ≠ 0) :
    HasCompactNonzeroMean (A.spectralMeasure hA) := by
  rw [hasCompactNonzeroMean_iff]; refine ⟨inferInstance, ?_, ?_⟩
  · let R : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |hA.eigenvalues i|
    have hR : 0 ≤ R := (abs_nonneg (hA.eigenvalues 0)).trans
      (Finset.le_sup' (fun i ↦ |hA.eigenvalues i|) (Finset.mem_univ 0))
    refine ⟨R, hR, fun x hx ↦ ?_⟩; by_contra hnot
    have hopen : IsOpen ((Set.Icc (-R) R)ᶜ) := isClosed_Icc.isOpen_compl
    have hnull : (A.spectralMeasure hA : Measure ℝ) ((Set.Icc (-R) R)ᶜ) = 0 := by
      rw [Matrix.spectralMeasure_apply A hA hopen.measurableSet]
      have hsum : ∑ i : Fin T, ((Set.Icc (-R) R)ᶜ).indicator (1 : ℝ → ℝ≥0∞) (hA.eigenvalues i) =
          0 := Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by
            rw [Set.mem_compl_iff, not_not]
            exact abs_le.mp (Finset.le_sup' (fun j ↦ |hA.eigenvalues j|) (Finset.mem_univ i))) _
      rw [hsum, mul_zero]
    exact (Measure.notMem_support_iff.mpr
      (Filter.eventually_smallSets.mpr ⟨(Set.Icc (-R) R)ᶜ, hopen.mem_nhds hnot,
        fun t ht ↦ measure_mono_null ht hnull⟩)) hx
  · rw [measureMoment_def, Matrix.integral_pow_spectralMeasure, Fintype.card_fin, pow_one,
      RCLike.re_to_real]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne T))) htr

/-- The analytic $\chi$-transform $\chi_\rho : \mathbb{C} \to \mathbb{C}$, constructed via the
inverse `OpenPartialHomeomorph` of `psiTransform ρ` at $0$ when `HasCompactNonzeroMean ρ` holds
(and identically $0$ otherwise). -/
def chiTransform (ρ : Measure ℝ) (w : ℂ) : ℂ :=
  @dite _ (HasCompactNonzeroMean ρ) (Classical.propDecidable _)
    (fun hρ ↦ let h := (hasCompactNonzeroMean_iff ρ).mp hρ; let _ : IsFiniteMeasure ρ := h.1
      (((hasStrictDerivAt_psiTransform_zero h.2.1).hasStrictFDerivAt_equiv
        (Complex.ofReal_ne_zero.mpr h.2.2)).toOpenPartialHomeomorph (psiTransform ρ)).symm w)
    (fun _ ↦ 0)

/-- Definitional unfolding of `chiTransform`. -/
theorem chiTransform_def (ρ : Measure ℝ) (w : ℂ) :
    chiTransform ρ w =
      @dite _ (HasCompactNonzeroMean ρ) (Classical.propDecidable _)
        (fun hρ ↦ let h := (hasCompactNonzeroMean_iff ρ).mp hρ; let _ : IsFiniteMeasure ρ := h.1
          (((hasStrictDerivAt_psiTransform_zero h.2.1).hasStrictFDerivAt_equiv
            (Complex.ofReal_ne_zero.mpr h.2.2)).toOpenPartialHomeomorph (psiTransform ρ)).symm w)
        (fun _ ↦ 0) := by rw [chiTransform]

/-- Totalization fallback of `chiTransform`: outside `HasCompactNonzeroMean`, the Lean definition
`chiTransform ρ w` evaluates to the dummy value `0` (not a mathematical claim about $\chi_\rho$). -/
theorem chiTransform_of_not_hasCompactNonzeroMean {ρ : Measure ℝ}
    (hρ : ¬ HasCompactNonzeroMean ρ) (w : ℂ) : chiTransform ρ w = 0 := by
  classical
  rw [chiTransform_def]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hρ

private lemma chiTransform_eq_localInverse {ρ : Measure ℝ} (hρ : HasCompactNonzeroMean ρ) :
    let h := (hasCompactNonzeroMean_iff ρ).mp hρ; let _ : IsFiniteMeasure ρ := h.1
    chiTransform ρ = (hasStrictDerivAt_psiTransform_zero h.2.1).localInverse
      (psiTransform ρ) (measureMoment ρ 1 : ℂ) 0 (Complex.ofReal_ne_zero.mpr h.2.2) := by
  intro _ _; ext w; rw [chiTransform_def]; exact dite_eq_left_of_eq_true (eq_true hρ) ▸ rfl

/-- At $w = 0$ under `HasCompactNonzeroMean ρ`, $\chi_\rho(0) = 0$. -/
theorem chiTransform_zero {ρ : Measure ℝ} (hρ : HasCompactNonzeroMean ρ) :
    chiTransform ρ 0 = 0 := by
  obtain ⟨_, hsupp, hmean⟩ := (hasCompactNonzeroMean_iff ρ).mp hρ
  rw [chiTransform_eq_localInverse hρ]; simpa [psiTransform_zero] using
    ((hasStrictDerivAt_psiTransform_zero hsupp).hasStrictFDerivAt_equiv
      (Complex.ofReal_ne_zero.mpr hmean)).localInverse_apply_image

/-- Left functional inverse identity $\chi_\rho(\psi_\rho(z)) = z$ near $z = 0$. -/
theorem eventually_chiTransform_psiTransform {ρ : Measure ℝ} (hρ : HasCompactNonzeroMean ρ) :
    ∀ᶠ z in 𝓝 0, chiTransform ρ (psiTransform ρ z) = z := by
  obtain ⟨_, hsupp, hmean⟩ := (hasCompactNonzeroMean_iff ρ).mp hρ
  rw [chiTransform_eq_localInverse hρ]
  exact (hasStrictDerivAt_psiTransform_zero hsupp).eventually_left_inverse
    (Complex.ofReal_ne_zero.mpr hmean)

/-- Right functional inverse identity $\psi_\rho(\chi_\rho(w)) = w$ near $w = 0$. -/
theorem eventually_psiTransform_chiTransform {ρ : Measure ℝ} (hρ : HasCompactNonzeroMean ρ) :
    ∀ᶠ w in 𝓝 0, psiTransform ρ (chiTransform ρ w) = w := by
  obtain ⟨_, hsupp, hmean⟩ := (hasCompactNonzeroMean_iff ρ).mp hρ
  rw [chiTransform_eq_localInverse hρ]; simpa [psiTransform_zero] using
    (hasStrictDerivAt_psiTransform_zero hsupp).eventually_right_inverse
      (Complex.ofReal_ne_zero.mpr hmean)

/-- Local uniqueness of `chiTransform`: any function $k$ satisfying $k(\psi_\rho(z)) = z$ near $0$
agrees with $\chi_\rho$ on a neighborhood of $0$. -/
theorem eventually_eq_chiTransform_of_left_inv {ρ : Measure ℝ} (hρ : HasCompactNonzeroMean ρ)
    {k : ℂ → ℂ} (hk : ∀ᶠ z in 𝓝 0, k (psiTransform ρ z) = z) :
    ∀ᶠ w in 𝓝 0, k w = chiTransform ρ w := by
  obtain ⟨_, hsupp, hmean⟩ := (hasCompactNonzeroMean_iff ρ).mp hρ
  rw [chiTransform_eq_localInverse hρ]; simpa [psiTransform_zero] using
    ((hasStrictDerivAt_psiTransform_zero hsupp).hasStrictFDerivAt_equiv
      (Complex.ofReal_ne_zero.mpr hmean)).localInverse_unique hk

/-- Strict complex derivative of `chiTransform` at $0$: $\chi_\rho'(0) = m_{\rho, 1}^{-1}$. -/
theorem hasStrictDerivAt_chiTransform_zero {ρ : Measure ℝ} (hρ : HasCompactNonzeroMean ρ) :
    HasStrictDerivAt (chiTransform ρ) ((measureMoment ρ 1 : ℂ)⁻¹) 0 := by
  obtain ⟨_, hsupp, hmean⟩ := (hasCompactNonzeroMean_iff ρ).mp hρ
  rw [chiTransform_eq_localInverse hρ]
  simpa [psiTransform_zero] using (hasStrictDerivAt_psiTransform_zero hsupp).to_localInverse
    (Complex.ofReal_ne_zero.mpr hmean)

/-- Schwarz reflection symmetry $\chi_\rho(\bar{w}) = \overline{\chi_\rho(w)}$ near $w = 0$. -/
theorem eventually_chiTransform_conj {ρ : Measure ℝ} (hρ : HasCompactNonzeroMean ρ) :
    ∀ᶠ w in 𝓝 0, chiTransform ρ (star w) = star (chiTransform ρ w) := by
  have hstar_tend : Tendsto (star : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_star (R := ℂ)).tendsto (0 : ℂ)
  let k : ℂ → ℂ := fun w ↦ star (chiTransform ρ (star w))
  have hleft : ∀ᶠ z in 𝓝 0, k (psiTransform ρ z) = z := by
    filter_upwards [hstar_tend.eventually (eventually_chiTransform_psiTransform hρ)] with z hz
    simp only [k, ← psiTransform_conj, hz, star_star]
  filter_upwards [eventually_eq_chiTransform_of_left_inv hρ (k := k) hleft] with w hw
  have h1 : star (chiTransform ρ (star w)) = chiTransform ρ w := by simpa [k] using hw
  calc chiTransform ρ (star w)
      = star (star (chiTransform ρ (star w))) := (star_star _).symm
    _ = star (chiTransform ρ w) := congrArg star h1

/-- Imaginary-part ratio limit at the origin: under `HasCompactNonzeroMean ρ`,
$\mathrm{Im}\,\chi_\rho(w) / \mathrm{Im}\,w \to m_{\rho, 1}^{-1}$ as $w \to 0$ with
$\mathrm{Im}\,w \neq 0$. -/
theorem tendsto_im_chiTransform_div_im_zero {ρ : Measure ℝ} (hρ : HasCompactNonzeroMean ρ) :
    Tendsto (fun w : ℂ ↦ (chiTransform ρ w).im / w.im)
      (𝓝[{w : ℂ | w.im ≠ 0}] 0) (𝓝 (measureMoment ρ 1)⁻¹) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hstrict := hasStrictDerivAt_chiTransform_zero hρ
  rw [HasStrictDerivAt, hasDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff] at hstrict
  have hpair : Tendsto (fun w : ℂ ↦ (w, star w)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa using continuous_id.prodMk (continuous_star (R := ℂ)) |>.tendsto (0 : ℂ)
  filter_upwards [nhdsWithin_le_nhds (hpair.eventually (hstrict (half_pos hε))),
    nhdsWithin_le_nhds (eventually_chiTransform_conj hρ), self_mem_nhdsWithin]
    with w hbo hconj (hw_im : w.im ≠ 0)
  change ‖chiTransform ρ w - chiTransform ρ (star w) -
    (w - star w) • ((measureMoment ρ 1 : ℂ)⁻¹)‖ ≤ (ε / 2) * ‖w - star w‖ at hbo
  rw [hconj, smul_eq_mul, ← Complex.ofReal_inv] at hbo
  have hsub_u (z : ℂ) : z - star z = 2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> [simp; (simp; ring)]
  rw [hsub_u (chiTransform ρ w), hsub_u w] at hbo
  have hnorm_lhs : ‖2 * Complex.I * ((chiTransform ρ w).im : ℂ) -
      2 * Complex.I * (w.im : ℂ) * (((measureMoment ρ 1)⁻¹ : ℝ) : ℂ)‖ =
      2 * |(chiTransform ρ w).im - w.im * (measureMoment ρ 1)⁻¹| := by
    rw [show 2 * Complex.I * ((chiTransform ρ w).im : ℂ) -
            2 * Complex.I * (w.im : ℂ) * (((measureMoment ρ 1)⁻¹ : ℝ) : ℂ) =
          (2 : ℂ) * Complex.I * (((chiTransform ρ w).im - w.im * (measureMoment ρ 1)⁻¹ : ℝ) : ℂ)
        by push_cast; ring,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hnorm_rhs : ‖(2 : ℂ) * Complex.I * (w.im : ℂ)‖ = 2 * |w.im| := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hnorm_lhs, hnorm_rhs] at hbo
  rw [Real.dist_eq, show (chiTransform ρ w).im / w.im - (measureMoment ρ 1)⁻¹ =
      ((chiTransform ρ w).im - w.im * (measureMoment ρ 1)⁻¹) / w.im by field_simp [hw_im],
    abs_div, div_lt_iff₀ (abs_pos.mpr hw_im)]
  linarith [mul_pos hε (abs_pos.mpr hw_im)]

/-- Voiculescu's analytic $S$-transform $S_\rho(w) = \frac{1 + w}{w}\chi_\rho(w)$, extended
continuously to $w = 0$ by $S_\rho(0) = m_{\rho, 1}^{-1}$. -/
def sTransform (ρ : Measure ℝ) (w : ℂ) : ℂ :=
  if w = 0 then (measureMoment ρ 1 : ℂ)⁻¹ else ((1 + w) / w) * chiTransform ρ w

/-- Definitional unfolding of `sTransform`. -/
theorem sTransform_def (ρ : Measure ℝ) (w : ℂ) :
    sTransform ρ w =
      if w = 0 then (measureMoment ρ 1 : ℂ)⁻¹ else ((1 + w) / w) * chiTransform ρ w := by
  rw [sTransform]

/-- At $w = 0$ under `HasCompactNonzeroMean ρ`, $S_\rho(0) = m_{\rho, 1}^{-1}$. -/
theorem sTransform_zero {ρ : Measure ℝ} (_hρ : HasCompactNonzeroMean ρ) :
    sTransform ρ 0 = (measureMoment ρ 1 : ℂ)⁻¹ := by simp [sTransform_def]

/-- For $w \neq 0$, $S_\rho(w) = \frac{1 + w}{w}\chi_\rho(w)$. -/
theorem sTransform_of_ne_zero (ρ : Measure ℝ) {w : ℂ} (hw : w ≠ 0) :
    sTransform ρ w = ((1 + w) / w) * chiTransform ρ w := by
  rw [sTransform_def, ite_eq_right_iff.mpr fun h ↦ absurd h hw]

/-- Continuity of `sTransform ρ` at $w = 0$ under `HasCompactNonzeroMean ρ`. -/
theorem continuousAt_sTransform_zero {ρ : Measure ℝ} (hρ : HasCompactNonzeroMean ρ) :
    ContinuousAt (sTransform ρ) 0 := by
  rw [← continuousWithinAt_compl_self]
  change Tendsto (sTransform ρ) (𝓝[≠] 0) (𝓝 (sTransform ρ 0))
  rw [sTransform_zero hρ]
  have hslope0 : Tendsto (fun w : ℂ ↦ w⁻¹ * chiTransform ρ w) (𝓝[≠] 0)
      (𝓝 ((measureMoment ρ 1 : ℂ)⁻¹)) := by
    simpa [slope_def_field, chiTransform_zero hρ] using
      (hasStrictDerivAt_chiTransform_zero hρ).hasDerivAt.tendsto_slope_zero
  have h1w : Tendsto (fun w : ℂ ↦ 1 + w) (𝓝[≠] 0) (𝓝 (1 + (0 : ℂ))) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.add continuous_id').tendsto (0 : ℂ))
  rw [add_zero] at h1w
  have hprod := h1w.mul hslope0; rw [one_mul] at hprod; refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
  rw [sTransform_of_ne_zero ρ hw]; ring

/-- Recovery of `chiTransform` from `sTransform`: for every $w \neq -1$ (including $w = 0$),
$\chi_\rho(w) = \frac{w}{1 + w} S_\rho(w)$. -/
theorem chiTransform_eq_mul_sTransform (ρ : Measure ℝ) {w : ℂ} (hw : w ≠ -1) :
    chiTransform ρ w = (w / (1 + w)) * sTransform ρ w := by
  by_cases hw0 : w = 0
  · subst hw0
    by_cases hρ : HasCompactNonzeroMean ρ
    · simp [chiTransform_zero hρ]
    · simp [chiTransform_of_not_hasCompactNonzeroMean hρ 0]
  · have h1w : 1 + w ≠ 0 := fun h ↦ hw (eq_neg_of_add_eq_zero_right h)
    rw [sTransform_of_ne_zero ρ hw0]; field_simp [hw0, h1w]

/-- Ratio form $\frac{\chi_\rho(w)}{w} = \frac{S_\rho(w)}{1 + w}$ for $w \neq 0$ and $w \neq -1$. -/
theorem chiTransform_div_self (ρ : Measure ℝ) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ -1) :
    chiTransform ρ w / w = sTransform ρ w / (1 + w) := by
  have h1w : 1 + w ≠ 0 := fun h ↦ hw1 (eq_neg_of_add_eq_zero_right h)
  rw [chiTransform_eq_mul_sTransform ρ hw1]; field_simp [hw0, h1w]

/-- Schwarz reflection symmetry $S_\rho(\bar{w}) = \overline{S_\rho(w)}$ near $w = 0$. -/
theorem eventually_sTransform_conj {ρ : Measure ℝ} (hρ : HasCompactNonzeroMean ρ) :
    ∀ᶠ w in 𝓝 0, sTransform ρ (star w) = star (sTransform ρ w) := by
  filter_upwards [eventually_chiTransform_conj hρ] with w hw
  by_cases hw0 : w = 0
  · subst hw0; simp [sTransform_zero hρ, RCLike.star_def]
  · rw [sTransform_of_ne_zero ρ (star_ne_zero.mpr hw0), sTransform_of_ne_zero ρ hw0, hw]; simp

/-- Closed-form $\chi$-transform of a Dirac point mass $\delta_c$ ($c \neq 0$) near $0$:
$\chi_{\delta_c}(w) = \frac{w}{c(1 + w)}$. -/
theorem eventually_chiTransform_dirac {c : ℝ} (hc : c ≠ 0) :
    ∀ᶠ w in 𝓝 0, chiTransform (Measure.dirac c) w = w / ((c : ℂ) * (1 + w)) := by
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hopen : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - z * (c : ℂ) ≠ 0 :=
    (by fun_prop : ContinuousAt (fun z : ℂ ↦ 1 - z * (c : ℂ)) 0).eventually_ne (by simp)
  let k : ℂ → ℂ := fun w ↦ w / ((c : ℂ) * (1 + w))
  have hleft : ∀ᶠ z in 𝓝 (0 : ℂ), k (psiTransform (Measure.dirac c) z) = z := by
    filter_upwards [hopen] with z hz
    simp only [k, psiTransform_dirac]
    rw [show 1 + z * (c : ℂ) / (1 - z * (c : ℂ)) = (1 - z * (c : ℂ))⁻¹ by field_simp [hz]; ring]
    field_simp [hz, hcc]
  exact (eventually_eq_chiTransform_of_left_inv (hasCompactNonzeroMean_dirac hc)
    (k := k) hleft).mono fun _ hw ↦ hw.symm

/-- Closed-form $S$-transform of a Dirac point mass $\delta_c$ ($c \neq 0$) near $0$:
$S_{\delta_c}(w) = c^{-1}$ (in particular $S_{\delta_1}(w) = 1$). -/
theorem eventually_sTransform_dirac {c : ℝ} (hc : c ≠ 0) :
    ∀ᶠ w in 𝓝 0, sTransform (Measure.dirac c) w = (c : ℂ)⁻¹ := by
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have h1w : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + w ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ 1 + w) 0).eventually_ne (by simp)
  filter_upwards [eventually_chiTransform_dirac hc, h1w] with w hchi h1
  by_cases hw0 : w = 0
  · subst hw0; simp [sTransform_zero (hasCompactNonzeroMean_dirac hc)]
  · rw [sTransform_of_ne_zero _ hw0, hchi]; field_simp [hw0, h1, hcc]

/-! ### Self-Adjoint Free Product and Voiculescu's $S$-Series Multiplicativity -/

private lemma sandwich_pow_succ_eq {R : Type*} [Ring R] {s a : R} (hs : s * s = a) (b : R) :
    ∀ m : ℕ, (s * b * s) ^ (m + 1) = s * ((b * a) ^ m * b) * s
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ _ (m + 1), sandwich_pow_succ_eq hs b m, pow_succ]
    simp only [mul_assoc]; rw [← mul_assoc s s, hs]

private lemma mul_pow_mul_eq_pow_succ {R : Type*} [Ring R] (a b : R) :
    ∀ m : ℕ, a * ((b * a) ^ m * b) = (a * b) ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    calc a * ((b * a) ^ (m + 1) * b)
        = (a * b) * (a * ((b * a) ^ m * b)) := by rw [pow_succ' (b * a) m]; simp only [mul_assoc]
      _ = (a * b) * (a * b) ^ (m + 1) := by rw [mul_pow_mul_eq_pow_succ a b m]
      _ = (a * b) ^ (m + 2) := (pow_succ' (a * b) (m + 1)).symm

/-- For any real symmetric $B$ and $A \in M_N(\mathbb{R})$, the symmetric sandwich
$\sqrt{A} B \sqrt{A}$ is Hermitian (real symmetric). -/
theorem isHermitian_sqrt_mul_mul_sqrt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {B : Matrix (Fin N) (Fin N) ℝ} (hB : B.IsHermitian) :
    (CFC.sqrt A * B * CFC.sqrt A).IsHermitian := by
  have hS : (CFC.sqrt A).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS.eq, hB.eq,
    mul_assoc]

/-- Cyclic trace moment identity for the self-adjoint free product: for positive semidefinite $A$
and any $B \in M_N(\mathbb{R})$, $\mathrm{Tr}((\sqrt{A} B \sqrt{A})^k) = \mathrm{Tr}((A B)^k)$
for all $k \ge 1$. -/
theorem trace_sqrt_mul_mul_sqrt_pow {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef)
    (B : Matrix (Fin N) (Fin N) ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((CFC.sqrt A * B * CFC.sqrt A) ^ k).trace = ((A * B) ^ k).trace := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [sandwich_pow_succ_eq hsq B m, Matrix.trace_mul_comm, ← mul_assoc, hsq,
    mul_pow_mul_eq_pow_succ A B m]

/-- Combined self-adjointness and moment identity for the matrix product $\sqrt{A} B \sqrt{A}$
when $A$ is positive semidefinite and $B$ is real symmetric. -/
theorem isHermitian_and_trace_pow_sqrt_mul_mul_sqrt {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) (hB : B.IsHermitian) :
    (CFC.sqrt A * B * CFC.sqrt A).IsHermitian ∧
      ∀ k ≥ 1, ((CFC.sqrt A * B * CFC.sqrt A) ^ k).trace = ((A * B) ^ k).trace :=
  ⟨isHermitian_sqrt_mul_mul_sqrt A hB, fun _ hk ↦ trace_sqrt_mul_mul_sqrt_pow hA B hk⟩

/-- Under a tracial map $\varphi$ ($\varphi(x y) = \varphi(y x)$) and $s^2 = a$, the formal moment
series of the symmetric sandwich $s b s$ equals that of $a b$. -/
theorem momentSeries_sandwich_of_sq_eq {R A : Type*} [Semiring R] [Ring A] {φ : A → R}
    (htr : ∀ x y : A, φ (x * y) = φ (y * x)) {s a : A} (hs : s ^ 2 = a) (b : A) :
    TauCeti.momentSeries φ (s * b * s) = TauCeti.momentSeries φ (a * b) := by
  have hss : s * s = a := by rwa [sq] at hs
  ext (_ | m)
  · simp
  · rw [TauCeti.coeff_momentSeries, TauCeti.coeff_momentSeries, sandwich_pow_succ_eq hss b m,
      htr (s * ((b * a) ^ m * b)) s, ← mul_assoc s s, hss, mul_pow_mul_eq_pow_succ a b m]

/-- Multiplicativity of Voiculescu's formal $S$-series on freely independent subalgebras:
$S_{\varphi, a b} = S_{\varphi, a} S_{\varphi, b}$. -/
theorem sSeries_mul_free {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] {φ : A →ₗ[R] R}
    {B : ι → Subalgebra R A} (hfree : TauCeti.IsFreelyIndependent φ B) (hφ : φ 1 = 1)
    {i j : ι} (hij : i ≠ j) {a b : A} (ha : a ∈ B i) (hb : b ∈ B j)
    (ha_unit : IsUnit (φ a)) (hb_unit : IsUnit (φ b)) :
    TauCeti.sSeries φ (a * b)
        (by rw [hfree.apply_mul_of_ne hφ hij ha hb]; exact ha_unit.mul hb_unit) =
      TauCeti.sSeries φ a ha_unit * TauCeti.sSeries φ b hb_unit :=
  hfree.sSeries_mul_s_transform hφ hij ha hb ha_unit hb_unit

/-- **Tracial self-adjoint free product law for Voiculescu's $S$-series** (subalgebra form):
if $s^2 = a$, $\varphi$ is tracial with $\varphi(1) = 1$, and $a \in B_i$, $b \in B_j$ ($i \neq j$)
are freely independent with unit means, then
$S_{\varphi, s b s} = S_{\varphi, a} S_{\varphi, b}$. -/
theorem sSeries_sandwich_of_sq_eq {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    {φ : A →ₗ[R] R} (htr : ∀ x y : A, φ (x * y) = φ (y * x)) (hφ : φ 1 = 1)
    {B : ι → Subalgebra R A} (hfree : TauCeti.IsFreelyIndependent φ B)
    {i j : ι} (hij : i ≠ j) {s a b : A} (hs : s ^ 2 = a)
    (ha : a ∈ B i) (hb : b ∈ B j) (ha_unit : IsUnit (φ a)) (hb_unit : IsUnit (φ b)) :
    TauCeti.sSeries φ (s * b * s) (by
        rw [mul_assoc, htr s (b * s), mul_assoc b s s, ← sq, hs, htr b a,
          hfree.apply_mul_of_ne hφ hij ha hb]; exact ha_unit.mul hb_unit) =
      TauCeti.sSeries φ a ha_unit * TauCeti.sSeries φ b hb_unit :=
  (TauCeti.sSeries_congr (s * b * s) _
      (by rw [hfree.apply_mul_of_ne hφ hij ha hb]; exact ha_unit.mul hb_unit)
      (momentSeries_sandwich_of_sq_eq htr hs b)).trans
    (hfree.sSeries_mul_s_transform hφ hij ha hb ha_unit hb_unit)

/-- **Tracial self-adjoint free product law for Voiculescu's $S$-series** (element form):
if $s^2 = c_i$, $\varphi$ is tracial with $\varphi(1) = 1$, and $c_i, c_j$ ($i \neq j$) belong to
a freely independent family of elements with unit means, then
$S_{\varphi, s c_j s} = S_{\varphi, c_i} S_{\varphi, c_j}$. -/
theorem sSeries_elements_sandwich_of_sq_eq {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    {φ : A →ₗ[R] R} (htr : ∀ x y : A, φ (x * y) = φ (y * x)) (hφ : φ 1 = 1)
    {c : ι → A} (hfree : TauCeti.IsFreelyIndependentElements φ c)
    {i j : ι} (hij : i ≠ j) {s : A} (hs : s ^ 2 = c i)
    (hi : IsUnit (φ (c i))) (hj : IsUnit (φ (c j))) :
    TauCeti.sSeries φ (s * c j * s) (by
        rw [mul_assoc, htr s (c j * s), mul_assoc (c j) s s, ← sq, hs, htr (c j) (c i),
          hfree.apply_mul_of_ne hφ hij]; exact hi.mul hj) =
      TauCeti.sSeries φ (c i) hi * TauCeti.sSeries φ (c j) hj :=
  sSeries_sandwich_of_sq_eq htr hφ (TauCeti.isFreelyIndependentElements_iff.mp hfree) hij hs
    (Algebra.self_mem_adjoin_singleton R _) (Algebra.self_mem_adjoin_singleton R _) hi hj

/-! ### Appendix A: Rectangular Matrix Scaling Relations -/

/-- Rectangular cyclic moment scaling: for $1 \le N$, $1 \le T$, $W \in M_{N \times T}(\mathbb{C})$,
and $V \in M_{T \times N}(\mathbb{C})$, with $q = N / T$,
$m_{V W, k} = q\, m_{W V, k}$ for every $k \ge 1$. -/
theorem matrixMoment_mul_comm_rect {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T)
    (W : Matrix (Fin N) (Fin T) ℂ) (V : Matrix (Fin T) (Fin N) ℂ) {k : ℕ} (hk : 1 ≤ k) :
    matrixMoment (V * W) k = (((N : ℝ) / (T : ℝ) : ℝ) : ℂ) * matrixMoment (W * V) k := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < N).ne'
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < T).ne'
  rw [matrixMoment_def, matrixMoment_def, Matrix.trace_mul_pow_comm_of_ne_zero V W (by omega)]
  push_cast; field_simp [hNc, hTc]

/-- Woodbury--Sylvester invertibility transfer for rectangular products: if $z \neq 0$ and
$z I_N - W V$ is invertible, then $z I_T - V W$ is invertible with explicit inverse
$z^{-1}(I_T + V G_{W V}(z) W)$. -/
theorem isUnit_smul_one_sub_mul_comm_rect {N T : ℕ} {W : Matrix (Fin N) (Fin T) ℂ}
    {V : Matrix (Fin T) (Fin N) ℂ} {z : ℂ} (hz : z ≠ 0)
    (hu : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - W * V)) :
    (z • (1 : Matrix (Fin T) (Fin T) ℂ) - V * W) *
        (z⁻¹ • (1 + V * matrixResolvent (W * V) z * W)) = 1 ∧
      IsUnit (z • (1 : Matrix (Fin T) (Fin T) ℂ) - V * W) := by
  have hM : W * V * matrixResolvent (W * V) z = z • matrixResolvent (W * V) z - 1 := by
    rw [← matrixMTransform_eq_mul_matrixResolvent hu, matrixMTransform_def]
  have hmul : (z • (1 : Matrix (Fin T) (Fin T) ℂ) - V * W) *
      (z⁻¹ • (1 + V * matrixResolvent (W * V) z * W)) = 1 := by
    rw [mul_smul_comm, Matrix.sub_mul, Matrix.mul_add, smul_mul_assoc, Matrix.one_mul,
      smul_mul_assoc, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
    have hassoc : V * W * (V * matrixResolvent (W * V) z * W) =
        V * (W * V * matrixResolvent (W * V) z) * W := by simp only [Matrix.mul_assoc]
    rw [hassoc, hM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, show z • (1 : Matrix (Fin T) (Fin T) ℂ) +
        z • (V * matrixResolvent (W * V) z * W) - (V * W +
          (z • (V * matrixResolvent (W * V) z * W) - V * W)) =
        z • (1 : Matrix (Fin T) (Fin T) ℂ) by abel, smul_smul, inv_mul_cancel₀ hz, one_smul]
  exact ⟨hmul, (Matrix.isUnit_iff_isUnit_det _).mpr
    (IsUnit.of_mul_eq_one _ (by simpa [Matrix.det_mul] using congrArg Matrix.det hmul))⟩

/-- Explicit Woodbury--Sylvester formula for `matrixResolvent (V * W) z` in terms of
`matrixResolvent (W * V) z` when $z \neq 0$ and $z I_N - W V$ is invertible. -/
theorem matrixResolvent_mul_comm_rect {N T : ℕ} {W : Matrix (Fin N) (Fin T) ℂ}
    {V : Matrix (Fin T) (Fin N) ℂ} {z : ℂ} (hz : z ≠ 0)
    (hu : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - W * V)) :
    matrixResolvent (V * W) z = z⁻¹ • (1 + V * matrixResolvent (W * V) z * W) := by
  rw [matrixResolvent_def]
  exact Matrix.inv_eq_right_inv (isUnit_smul_one_sub_mul_comm_rect hz hu).1

/-- Matrix $M$-transform intertwining identity $M_{V W}(z) = V G_{W V}(z) W$ for $z \neq 0$ and
invertible $z I_N - W V$. -/
theorem matrixMTransform_mul_comm_rect {N T : ℕ} {W : Matrix (Fin N) (Fin T) ℂ}
    {V : Matrix (Fin T) (Fin N) ℂ} {z : ℂ} (hz : z ≠ 0)
    (hu : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - W * V)) :
    matrixMTransform (V * W) z = V * matrixResolvent (W * V) z * W := by
  rw [matrixMTransform_def, matrixResolvent_mul_comm_rect hz hu, smul_smul, mul_inv_cancel₀ hz,
    one_smul, add_sub_cancel_left]

/-- Rectangular finite $M$-transform scaling: for $1 \le N$, $1 \le T$, $z \neq 0$, and invertible
$z I_N - W V$, $z I_T - V W$ is invertible and $m_{V W}(z) = (N / T)\,m_{W V}(z)$. -/
theorem finiteMTransform_mul_comm_rect {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T)
    (W : Matrix (Fin N) (Fin T) ℂ) (V : Matrix (Fin T) (Fin N) ℂ) {z : ℂ} (hz : z ≠ 0)
    (hu : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - W * V)) :
    IsUnit (z • (1 : Matrix (Fin T) (Fin T) ℂ) - V * W) ∧
      finiteMTransform (V * W) z =
        (((N : ℝ) / (T : ℝ) : ℝ) : ℂ) * finiteMTransform (W * V) z := by
  refine ⟨(isUnit_smul_one_sub_mul_comm_rect hz hu).2, ?_⟩
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < N).ne'
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega) : 0 < T).ne'
  have htr : (matrixMTransform (V * W) z).trace = (matrixMTransform (W * V) z).trace := by
    rw [matrixMTransform_mul_comm_rect hz hu, Matrix.mul_assoc, Matrix.trace_mul_comm V,
      Matrix.mul_assoc, Matrix.trace_mul_comm (matrixResolvent (W * V) z) (W * V),
      ← matrixMTransform_eq_mul_matrixResolvent hu]
  rw [finiteMTransform_def, finiteMTransform_def, htr]; push_cast; field_simp [hNc, hTc]

/-- First-moment scaling implied by local $\psi$-transform scaling
$\psi_{\mu_{V W}}(z) = q\,\psi_{\mu_{W V}}(z)$ near $z = 0$. -/
theorem measureMoment_one_eq_of_psiTransform_eq {μ_WV μ_VW : Measure ℝ}
    [IsFiniteMeasure μ_WV] [IsFiniteMeasure μ_VW]
    (hWV_supp : ∃ R ≥ (0 : ℝ), μ_WV.support ⊆ Set.Icc (-R) R)
    (hVW_supp : ∃ R ≥ (0 : ℝ), μ_VW.support ⊆ Set.Icc (-R) R)
    {q : ℝ} (hpsi : ∀ᶠ z in 𝓝 0, psiTransform μ_VW z = (q : ℂ) * psiTransform μ_WV z) :
    measureMoment μ_VW 1 = q * measureMoment μ_WV 1 := by
  have hd_VW := (hasStrictDerivAt_psiTransform_zero hVW_supp).hasDerivAt
  have hd_WV := (hasStrictDerivAt_psiTransform_zero hWV_supp).hasDerivAt.const_mul (q : ℂ)
  exact Complex.ofReal_injective (by simpa using hd_VW.unique (hd_WV.congr_of_eventuallyEq hpsi))

/-- Transfer of `HasCompactNonzeroMean` along local $\psi$-transform scaling
$\psi_{\mu_{V W}}(z) = q\,\psi_{\mu_{W V}}(z)$ ($q \neq 0$) near $z = 0$. -/
theorem hasCompactNonzeroMean_of_psiTransform_eq {μ_WV μ_VW : Measure ℝ}
    [IsFiniteMeasure μ_VW] (hWV : HasCompactNonzeroMean μ_WV)
    (hVW_supp : ∃ R ≥ (0 : ℝ), μ_VW.support ⊆ Set.Icc (-R) R)
    {q : ℝ} (hq : q ≠ 0)
    (hpsi : ∀ᶠ z in 𝓝 0, psiTransform μ_VW z = (q : ℂ) * psiTransform μ_WV z) :
    HasCompactNonzeroMean μ_VW := by
  obtain ⟨_, hWV_supp, hWV_mean⟩ := (hasCompactNonzeroMean_iff μ_WV).mp hWV
  exact (hasCompactNonzeroMean_iff μ_VW).mpr ⟨inferInstance, hVW_supp,
    (measureMoment_one_eq_of_psiTransform_eq hWV_supp hVW_supp hpsi) ▸ mul_ne_zero hq hWV_mean⟩

/-- Rectangular scaling of the analytic $\chi$-transform near $w = 0$:
$\chi_{\mu_{W V}}(w) = \chi_{\mu_{V W}}(q w)$. -/
theorem eventually_chiTransform_rect_eq {μ_WV μ_VW : Measure ℝ} [IsFiniteMeasure μ_VW]
    (hWV : HasCompactNonzeroMean μ_WV)
    (hVW_supp : ∃ R ≥ (0 : ℝ), μ_VW.support ⊆ Set.Icc (-R) R)
    {q : ℝ} (hq : q ≠ 0)
    (hpsi : ∀ᶠ z in 𝓝 0, psiTransform μ_VW z = (q : ℂ) * psiTransform μ_WV z) :
    ∀ᶠ w in 𝓝 0, chiTransform μ_WV w = chiTransform μ_VW ((q : ℂ) * w) := by
  have hVW := hasCompactNonzeroMean_of_psiTransform_eq hWV hVW_supp hq hpsi
  let k : ℂ → ℂ := fun w ↦ chiTransform μ_VW ((q : ℂ) * w)
  have hleft : ∀ᶠ z in 𝓝 0, k (psiTransform μ_WV z) = z := by
    filter_upwards [eventually_chiTransform_psiTransform hVW, hpsi] with z hchi hz
    simp only [k, ← hz, hchi]
  exact (eventually_eq_chiTransform_of_left_inv hWV (k := k) hleft).mono fun _ hw ↦ hw.symm

/-- **Rectangular scaling law for the analytic $S$-transform**: if `HasCompactNonzeroMean μ_WV`,
$\mu_{V W}$ is a compactly supported finite measure, $q \neq 0$, and
$\psi_{\mu_{V W}}(z) = q\,\psi_{\mu_{W V}}(z)$ near $0$, then `HasCompactNonzeroMean μ_VW`,
$\chi_{\mu_{W V}}(w) = \chi_{\mu_{V W}}(q w)$ near $0$, and
$$S_{\mu_{W V}}(w) = \frac{q (1 + w)}{1 + q w}\, S_{\mu_{V W}}(q w)$$
on a full neighborhood of $w = 0$ (including $w = 0$). -/
theorem sTransform_rect_eq {μ_WV μ_VW : Measure ℝ} [IsFiniteMeasure μ_VW]
    (hWV : HasCompactNonzeroMean μ_WV)
    (hVW_supp : ∃ R ≥ (0 : ℝ), μ_VW.support ⊆ Set.Icc (-R) R) {q : ℝ} (hq : q ≠ 0)
    (hpsi : ∀ᶠ z in 𝓝 0, psiTransform μ_VW z = (q : ℂ) * psiTransform μ_WV z) :
    HasCompactNonzeroMean μ_VW ∧
      (∀ᶠ w in 𝓝 0, chiTransform μ_WV w = chiTransform μ_VW ((q : ℂ) * w)) ∧
      (∀ᶠ w in 𝓝 0, sTransform μ_WV w =
        ((q : ℂ) * (1 + w) / (1 + (q : ℂ) * w)) * sTransform μ_VW ((q : ℂ) * w)) := by
  obtain ⟨_, hWV_supp, hWV_mean⟩ := (hasCompactNonzeroMean_iff μ_WV).mp hWV
  have hVW := hasCompactNonzeroMean_of_psiTransform_eq hWV hVW_supp hq hpsi
  have hchi := eventually_chiTransform_rect_eq hWV hVW_supp hq hpsi
  have hm1 := measureMoment_one_eq_of_psiTransform_eq hWV_supp hVW_supp hpsi
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have hden : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + (q : ℂ) * w ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ 1 + (q : ℂ) * w) 0).eventually_ne (by simp)
  refine ⟨hVW, hchi, ?_⟩
  filter_upwards [hchi, hden] with w hw_chi hw_den
  by_cases hw0 : w = 0
  · subst hw0
    simp only [mul_zero, add_zero, mul_one, div_one, sTransform_zero hWV, sTransform_zero hVW, hm1,
      Complex.ofReal_mul]
    field_simp [hqc, Complex.ofReal_ne_zero.mpr hWV_mean]
  · rw [sTransform_of_ne_zero μ_WV hw0, sTransform_of_ne_zero μ_VW (mul_ne_zero hqc hw0), hw_chi]
    generalize chiTransform μ_VW ((q : ℂ) * w) = u
    field_simp [hw0, hqc, hw_den, (by rwa [mul_comm] : 1 + w * (q : ℂ) ≠ 0)]

/-- Concrete empirical-spectral-measure instantiation of rectangular $S$-transform scaling for
rectangular real matrices $W \in M_{N \times T}(\mathbb{R})$, $V \in M_{T \times N}(\mathbb{R})$
whose products $W V$ and $V W$ are symmetric with $\mathrm{Tr}(W V) \neq 0$. -/
theorem eventually_sTransform_spectralMeasure_mul_comm_rect {N T : ℕ} [NeZero N] [NeZero T]
    {W : Matrix (Fin N) (Fin T) ℝ} {V : Matrix (Fin T) (Fin N) ℝ}
    (hWV_herm : (W * V).IsHermitian) (hVW_herm : (V * W).IsHermitian)
    (htr : (W * V).trace ≠ 0) :
    let q : ℝ := (N : ℝ) / (T : ℝ)
    ∀ᶠ w in 𝓝 0, sTransform ((W * V).spectralMeasure hWV_herm) w =
      ((q : ℂ) * (1 + w) / (1 + (q : ℂ) * w)) *
        sTransform ((V * W).spectralMeasure hVW_herm) ((q : ℂ) * w) := by
  intro q
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hT : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (NeZero.ne T)
  have hq : q ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr (NeZero.ne N)) (Nat.cast_ne_zero.mpr (NeZero.ne T))
  have hWV_mean := hasCompactNonzeroMean_spectralMeasure hWV_herm htr
  have hVW_mean := hasCompactNonzeroMean_spectralMeasure hVW_herm (by rwa [Matrix.trace_mul_comm])
  obtain ⟨_, ⟨R₁, hR₁, hsupp₁⟩, _⟩ := (hasCompactNonzeroMean_iff _).mp hWV_mean
  obtain ⟨_, ⟨R₂, hR₂, hsupp₂⟩, _⟩ := (hasCompactNonzeroMean_iff _).mp hVW_mean
  let R : ℝ := max R₁ R₂ + 1
  have hR_pos : 0 < R := by positivity
  have hpsi : ∀ᶠ z in 𝓝 0, psiTransform ((V * W).spectralMeasure hVW_herm) z =
      (q : ℂ) * psiTransform ((W * V).spectralMeasure hWV_herm) z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hR_pos)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzR : ‖z‖ * R < 1 := by
      have h := mul_lt_mul_of_pos_right hz hR_pos; rwa [inv_mul_cancel₀ hR_pos.ne'] at h
    have hz1 : ‖z‖ * R₁ < 1 := (mul_le_mul_of_nonneg_left
      ((le_max_left R₁ R₂).trans (by simp only [R]; linarith)) (norm_nonneg z)).trans_lt hzR
    have hz2 : ‖z‖ * R₂ < 1 := (mul_le_mul_of_nonneg_left
      ((le_max_right R₁ R₂).trans (by simp only [R]; linarith)) (norm_nonneg z)).trans_lt hzR
    refine (hasSum_psiTransform hsupp₂ hz2).unique
      (((hasSum_psiTransform hsupp₁ hz1).mul_left (q : ℂ)).congr_fun fun k ↦ ?_)
    have hm : (measureMoment ((V * W).spectralMeasure hVW_herm) (k + 1) : ℂ) =
        (q : ℂ) * (measureMoment ((W * V).spectralMeasure hWV_herm) (k + 1) : ℂ) := by
      rw [← matrixMoment_map_ofReal_eq_measureMoment hVW_herm (k + 1),
        ← matrixMoment_map_ofReal_eq_measureMoment hWV_herm (k + 1),
        show (V * W).map Complex.ofReal = V.map Complex.ofReal * W.map Complex.ofReal by
          ext r s; simp [Matrix.mul_apply],
        show (W * V).map Complex.ofReal = W.map Complex.ofReal * V.map Complex.ofReal by
          ext r s; simp [Matrix.mul_apply]]
      exact matrixMoment_mul_comm_rect hN hT (W.map Complex.ofReal) (V.map Complex.ofReal)
        (Nat.succ_le_succ (Nat.zero_le k))
    rw [hm, mul_assoc]
  exact (sTransform_rect_eq hWV_mean ⟨R₂, hR₂, hsupp₂⟩ hq hpsi).2.2

end Papers.arxiv_2107_01352
