module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On Fundamental Solutions
   of Higher-Order Space-Fractional Dirac equations", arXiv:2104.01500,
   https://arxiv.org/abs/2104.01500, DOI: https://doi.org/10.1002/mma.7714. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Papers.arxiv_2104_01500.Defs
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Riesz–Hilbert Transforms, Polar Exponential Representation, and Spectral Projections

This module formalizes the Riesz–Hilbert pseudo-differential operators, the fractional
Riesz–Hilbert transform, the Clifford spectral projections, and the Dirac Fourier-sign analysis
from Nelson Faustino, *On Fundamental Solutions of Higher-Order Space-Fractional Dirac equations*
(`arXiv:2104.01500v2`):

* `fracLaplacianSymbol`, `fracLaplacianFun`, `paperFourierL2`, `fracLaplacianFromL2`: fractional
  Laplacian $(-\Delta)^{\alpha/2} = \mathcal{F}^{-1} |\xi|^\alpha \mathcal{F}$ and $\alpha = 2m$
  consistency on Schwartz space.
* `rieszHilbertSymbol`, `rieszHilbertFun`, `rieszHilbertL2`, `rieszTransformLp`, `rieszHilbertLp`:
  Riesz–Hilbert multiplier $h(\xi) = -i\xi / |\xi|$ and operator $\mathcal{H}$ on pointwise
  functions, $L^2$, and Bochner $L^p$ ($1 < p < \infty$), with $\mathcal{H}^2 = I$.
* Sharp Dirac factorization $\mathbf{D} = -(-\Delta)^{1/2} \mathcal{H}$ and Schwartz
  counterexamples.
* `fracRieszHilbertLp`, `fracRieszHilbertL2`, `fracRieszHilbertFun`, `rieszProjPos`,
  `rieszProjNeg`, `rieszProjOpPlus`, `rieszProjOpMinus`: Banach-algebra exponential, polar
  formula, $L^p$ bounds, $L^2$ isometry, and complementary spectral projections $\chi_\pm(\xi)$.

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_01500

open MeasureTheory Complex Filter
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal SchwartzMap TemperedDistribution
  FourierTransform Topology

/-! ### 1. Fractional Laplacian and Riesz–Hilbert Symbol -/

/-- Radial Fourier multiplier $|\xi|^\alpha$ of $(-\Delta)^{\alpha/2}$. -/
noncomputable def fracLaplacianSymbol (α : ℝ) {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖ξ‖ ^ α

theorem fracLaplacianSymbol_def (α : ℝ) {n : ℕ} :
    fracLaplacianSymbol (n := n) α = fun ξ ↦ ‖ξ‖ ^ α := by rfl

@[simp] theorem fracLaplacianSymbol_apply (α : ℝ) {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    fracLaplacianSymbol α ξ = ‖ξ‖ ^ α := by rfl

/-- Pointwise fractional Laplacian $\mathcal{F}^{-1}(|\xi|^\alpha \mathcal{F}\Psi)$. -/
noncomputable def fracLaplacianFun (α : ℝ) {n : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) (x : EuclideanSpace ℝ (Fin n)) :
    ComplexClifford n :=
  paperFourierInv (fun ξ ↦ (‖ξ‖ ^ α : ℝ) • paperFourier Ψ ξ) x

theorem fracLaplacianFun_def (α : ℝ) {n : ℕ} (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) :
    fracLaplacianFun α Ψ =
      fun x ↦ paperFourierInv (fun ξ ↦ (‖ξ‖ ^ α : ℝ) • paperFourier Ψ ξ) x := by rfl

@[simp] theorem fracLaplacianFun_apply (α : ℝ) {n : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) (x : EuclideanSpace ℝ (Fin n)) :
    fracLaplacianFun α Ψ x =
      paperFourierInv (fun ξ ↦ (‖ξ‖ ^ α : ℝ) • paperFourier Ψ ξ) x := by rfl

private theorem paperFourier_neg_laplacianSchwartz (n : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier ((-laplacianSchwartz n) Ψ) ξ = (‖ξ‖ ^ 2 : ℝ) • paperFourier Ψ ξ := by
  rw [show (-laplacianSchwartz n) Ψ = diracSchwartz n (diracSchwartz n Ψ) by
      rw [neg_apply, diracSchwartz_sq],
    paperFourier_diracSchwartz, paperFourier_diracSchwartz, ← mul_assoc, smul_mul_smul_comm,
    Complex.I_mul_I, cliffordVec_sq, smul_neg, neg_one_smul, neg_neg,
    algebraMap_real_complexClifford_eq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Complex.coe_smul]

private theorem paperFourier_iterate_neg_laplacianSchwartz (n m : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier (((-laplacianSchwartz n)^[m] Ψ :
      𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n))) ξ =
      (‖ξ‖ ^ (2 * m) : ℝ) • paperFourier Ψ ξ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', paperFourier_neg_laplacianSchwartz, ih, smul_smul,
      ← pow_add, show 2 + 2 * m = 2 * (m + 1) by omega]

/-- Consistency of `fracLaplacianFun` at $\alpha = 2m$ with $(-\Delta)^m$ on Schwartz space. -/
theorem fracLaplacianFun_two_mul_nat_schwartz {n : ℕ} (m : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (x : EuclideanSpace ℝ (Fin n)) :
    fracLaplacianFun (2 * (m : ℝ)) Ψ x = ((-laplacianSchwartz n)^[m] Ψ) x := by
  rw [fracLaplacianFun_apply]
  have hfun : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (‖ξ‖ ^ (2 * (m : ℝ)) : ℝ) • paperFourier Ψ ξ) =
      paperFourier (((-laplacianSchwartz n)^[m] Ψ :
        𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
        EuclideanSpace ℝ (Fin n) → ComplexClifford n) := by
    ext ξ; rw [paperFourier_iterate_neg_laplacianSchwartz,
      show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hfun, paperFourierInv_paperFourier_schwartz]

/-- Consistency of `fracLaplacianFun` at $\alpha = 2$ with $-\Delta$ on Schwartz space. -/
theorem fracLaplacianFun_two_schwartz {n : ℕ}
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (x : EuclideanSpace ℝ (Fin n)) :
    fracLaplacianFun 2 Ψ x = (-laplacianSchwartz n Ψ) x := by
  simpa using fracLaplacianFun_two_mul_nat_schwartz 1 Ψ x

/-- Riesz–Hilbert Fourier multiplier $h(\xi) = -i\xi / |\xi|$. -/
noncomputable def rieszHilbertSymbol (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ComplexClifford n :=
  (-Complex.I * (‖ξ‖⁻¹ : ℂ)) • cliffordVec n ξ

theorem rieszHilbertSymbol_def (n : ℕ) :
    rieszHilbertSymbol n = fun ξ ↦ (-Complex.I * (‖ξ‖⁻¹ : ℂ)) • cliffordVec n ξ := by rfl

@[simp] theorem rieszHilbertSymbol_apply (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    rieszHilbertSymbol n ξ = (-Complex.I * (‖ξ‖⁻¹ : ℂ)) • cliffordVec n ξ := by rfl

theorem rieszHilbertSymbol_zero (n : ℕ) : rieszHilbertSymbol n 0 = 0 := by
  simp [rieszHilbertSymbol_apply]

/-- Zero-homogeneity $h(t\xi) = h(\xi)$ for $t > 0$. -/
theorem rieszHilbertSymbol_smul (n : ℕ) {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin n)) :
    rieszHilbertSymbol n (t • ξ) = rieszHilbertSymbol n ξ := by
  rw [rieszHilbertSymbol_apply, rieszHilbertSymbol_apply, norm_smul, Real.norm_of_nonneg ht.le,
    Complex.ofReal_mul, mul_inv, LinearMap.map_smul, ← Complex.coe_smul, smul_smul]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  congr 1; field_simp [ht']

/-- Directional Riesz decomposition $h(\xi) = \sum_{j=1}^n \frac{-i\xi_j}{|\xi|} \mathbf{e}_j$. -/
theorem rieszHilbertSymbol_eq_sum (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    rieszHilbertSymbol n ξ =
      ∑ j : Fin n, TauCeti.rieszSymbol (stdBasisVec n j) ξ • cliffordGen n j := by
  rw [rieszHilbertSymbol_apply, cliffordVec_eq_sum_complex, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.rieszSymbol_apply, smul_smul]; congr 1
  rw [show ⟪ξ, stdBasisVec n j⟫_ℝ = ξ j by
    rw [stdBasisVec_def, EuclideanSpace.inner_single_right]; simp,
    div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]; ring

theorem measurable_rieszHilbertSymbol (n : ℕ) : Measurable (rieszHilbertSymbol n) := by
  rw [funext (rieszHilbertSymbol_eq_sum n)]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (TauCeti.measurable_rieszSymbol (stdBasisVec n j)).smul_const (cliffordGen n j)

/-- Left multiplication norm identity $\|h(\xi)\Psi\| = \|\Psi\|$ for $\xi \neq 0$. -/
theorem norm_rieszHilbertSymbol_mul (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0)
    (Ψ : ComplexClifford n) : ‖rieszHilbertSymbol n ξ * Ψ‖ = ‖Ψ‖ := by
  rw [rieszHilbertSymbol_apply, smul_mul_assoc, norm_smul, norm_cliffordVec_mul, norm_mul,
    norm_neg, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg ξ), inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hξ)]

theorem norm_rieszHilbertSymbol_mul_le (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n))
    (Ψ : ComplexClifford n) : ‖rieszHilbertSymbol n ξ * Ψ‖ ≤ ‖Ψ‖ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · exact (norm_rieszHilbertSymbol_mul n hξ Ψ).le

theorem norm_rieszHilbertSymbol (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ‖rieszHilbertSymbol n ξ‖ = 1 := by simpa using norm_rieszHilbertSymbol_mul n hξ 1

theorem norm_rieszHilbertSymbol_le (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖rieszHilbertSymbol n ξ‖ ≤ 1 := by simpa using norm_rieszHilbertSymbol_mul_le n ξ 1

/-- Hermiticity $h(\xi)^\dagger = h(\xi)$ under Clifford $\dagger$-conjugation. -/
theorem dagConj_rieszHilbertSymbol (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    dagConj n (rieszHilbertSymbol n ξ) = rieszHilbertSymbol n ξ := by
  rw [rieszHilbertSymbol_apply, LinearMap.map_smulₛₗ, dagConj_cliffordVec, smul_neg, ← neg_smul]
  congr 1; simp

/-- Unitarity $h(\xi)^2 = 1$ of the Riesz–Hilbert symbol for $\xi \neq 0$. -/
theorem rieszHilbertSymbol_sq (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    rieszHilbertSymbol n ξ * rieszHilbertSymbol n ξ = 1 := by
  rw [rieszHilbertSymbol_apply, smul_mul_smul_comm, cliffordVec_sq, smul_neg,
    algebraMap_real_complexClifford_eq, Algebra.algebraMap_eq_smul_one, smul_smul, ← neg_smul]
  have hnorm : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hξ
  rw [show -((-Complex.I * (‖ξ‖ : ℂ)⁻¹) * (-Complex.I * (‖ξ‖ : ℂ)⁻¹) *
      ((‖ξ‖ ^ 2 : ℝ) : ℂ)) = 1 by
    push_cast
    calc -((-Complex.I * (‖ξ‖ : ℂ)⁻¹) * (-Complex.I * (‖ξ‖ : ℂ)⁻¹) * (‖ξ‖ : ℂ) ^ 2)
      _ = -((Complex.I * Complex.I) * ((‖ξ‖ : ℂ)⁻¹ ^ 2 * (‖ξ‖ : ℂ) ^ 2)) := by ring
      _ = 1 := by rw [Complex.I_mul_I, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hnorm)]; ring,
    one_smul]

/-- Even powers $h(\xi)^{2k} = 1$ for $\xi \neq 0$. -/
theorem rieszHilbertSymbol_pow_even (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (k : ℕ) :
    rieszHilbertSymbol n ξ ^ (2 * k) = 1 := by
  rw [pow_mul, sq, rieszHilbertSymbol_sq n hξ, one_pow]

/-- Odd powers $h(\xi)^{2k+1} = h(\xi)$ for $\xi \neq 0$. -/
theorem rieszHilbertSymbol_pow_odd (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (k : ℕ) :
    rieszHilbertSymbol n ξ ^ (2 * k + 1) = rieszHilbertSymbol n ξ := by
  rw [pow_add, pow_one, rieszHilbertSymbol_pow_even n hξ k, one_mul]

/-! ### Algebraic Involution Exponential Helpers -/

private theorem involution_idem_props {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] {h : 𝔸}
    (hh : h * h = 1) :
    ((2⁻¹ : ℂ) • (1 + h) + (2⁻¹ : ℂ) • (1 - h) = 1) ∧
    ((2⁻¹ : ℂ) • (1 + h) * ((2⁻¹ : ℂ) • (1 + h)) = (2⁻¹ : ℂ) • (1 + h)) ∧
    ((2⁻¹ : ℂ) • (1 - h) * ((2⁻¹ : ℂ) • (1 - h)) = (2⁻¹ : ℂ) • (1 - h)) ∧
    ((2⁻¹ : ℂ) • (1 + h) * ((2⁻¹ : ℂ) • (1 - h)) = 0) ∧
    ((2⁻¹ : ℂ) • (1 - h) * ((2⁻¹ : ℂ) • (1 + h)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ (1 : 𝔸), smul_smul]; norm_num
  · rw [smul_mul_smul_comm, show (1 + h) * (1 + h) = (2 : ℂ) • (1 + h) by
      simp only [add_mul, mul_add, mul_one, one_mul, hh, two_smul]; abel, smul_smul]
    congr 1; norm_num
  · rw [smul_mul_smul_comm, show (1 - h) * (1 - h) = (2 : ℂ) • (1 - h) by
      simp only [sub_mul, mul_sub, mul_one, one_mul, hh, two_smul]; abel, smul_smul]
    congr 1; norm_num
  · rw [smul_mul_smul_comm, show (1 + h) * (1 - h) = 0 by
      simp only [add_mul, mul_sub, mul_one, one_mul, hh]; abel, smul_zero]
  · rw [smul_mul_smul_comm, show (1 - h) * (1 + h) = 0 by
      simp only [sub_mul, mul_add, mul_one, one_mul, hh]; abel, smul_zero]

private theorem idempotent_linear_comb_pow {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] {h : 𝔸}
    (hh : h * h = 1) (c₁ c₂ : ℂ) (k : ℕ) :
    (c₁ • ((2⁻¹ : ℂ) • (1 + h)) + c₂ • ((2⁻¹ : ℂ) • (1 - h))) ^ k =
      (c₁ ^ k) • ((2⁻¹ : ℂ) • (1 + h)) + (c₂ ^ k) • ((2⁻¹ : ℂ) • (1 - h)) := by
  rcases involution_idem_props hh with ⟨hsum, h1, h2, h12, h21⟩
  generalize (2⁻¹ : ℂ) • (1 + h) = pNeg, (2⁻¹ : ℂ) • (1 - h) = pPos at hsum h1 h2 h12 h21 ⊢
  induction k with
  | zero => simp [hsum.symm]
  | succ k ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, h1, h2, h12, h21, smul_zero, smul_zero,
      add_zero, zero_add, pow_succ, pow_succ]

private theorem exp_idempotent_linear_comb {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]
    [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] [ContinuousSMul ℂ 𝔸] [T2Space 𝔸] {h : 𝔸}
    (hh : h * h = 1) (c₁ c₂ : ℂ) :
    NormedSpace.exp (c₁ • ((2⁻¹ : ℂ) • (1 + h)) + c₂ • ((2⁻¹ : ℂ) • (1 - h))) =
      Complex.exp c₁ • ((2⁻¹ : ℂ) • (1 + h)) + Complex.exp c₂ • ((2⁻¹ : ℂ) • (1 - h)) := by
  have hp := idempotent_linear_comb_pow hh c₁ c₂
  generalize (2⁻¹ : ℂ) • (1 + h) = pNeg, (2⁻¹ : ℂ) • (1 - h) = pPos at hp ⊢
  rw [congr_fun (NormedSpace.exp_eq_tsum ℂ) (c₁ • pNeg + c₂ • pPos), show
    (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (c₁ • pNeg + c₂ • pPos) ^ k) =
      fun k : ℕ ↦ (c₁ ^ k / (k.factorial : ℂ)) • pNeg + (c₂ ^ k / (k.factorial : ℂ)) • pPos by
    ext k; rw [hp k, smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]]
  have hs₁ : HasSum (fun k : ℕ ↦ (c₁ ^ k / (k.factorial : ℂ)) • pNeg)
      (Complex.exp c₁ • pNeg) := by
    rw [Complex.exp_eq_exp_ℂ]; exact (NormedSpace.expSeries_div_hasSum_exp c₁).smul_const pNeg
  have hs₂ : HasSum (fun k : ℕ ↦ (c₂ ^ k / (k.factorial : ℂ)) • pPos)
      (Complex.exp c₂ • pPos) := by
    rw [Complex.exp_eq_exp_ℂ]; exact (NormedSpace.expSeries_div_hasSum_exp c₂).smul_const pPos
  exact (hs₁.add hs₂).tsum_eq

private theorem euler_idem_comb {M : Type*} [AddCommGroup M] [Module ℂ M] (e h : M) (w : ℝ) :
    Complex.exp (Complex.I * (w : ℂ)) • ((2⁻¹ : ℂ) • (e + h)) +
      Complex.exp (-(Complex.I * (w : ℂ))) • ((2⁻¹ : ℂ) • (e - h)) =
      (Real.cos w : ℂ) • e + (Complex.I * (Real.sin w : ℂ)) • h := by
  have hexp₁ : Complex.exp (Complex.I * (w : ℂ)) =
      (Real.cos w : ℂ) + Complex.I * (Real.sin w : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hexp₂ : Complex.exp (-(Complex.I * (w : ℂ))) =
      (Real.cos w : ℂ) - Complex.I * (Real.sin w : ℂ) := by
    rw [show -(Complex.I * (w : ℂ)) = (-(w : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  set a : ℂ := ((Real.cos w : ℂ) + Complex.I * (Real.sin w : ℂ)) * 2⁻¹
  set b : ℂ := ((Real.cos w : ℂ) - Complex.I * (Real.sin w : ℂ)) * 2⁻¹
  rw [hexp₁, hexp₂, smul_smul, smul_smul, smul_add, smul_sub,
    show a • e + a • h + (b • e - b • h) = (a + b) • e + (a - b) • h by
      rw [add_smul, sub_smul]; abel]
  dsimp only [a, b]; congr 1 <;> (congr 1; ring)

private theorem exp_smul_involution_polar {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]
    [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸] [ContinuousSMul ℂ 𝔸] [T2Space 𝔸] {h : 𝔸}
    (hh : h * h = 1) (w : ℝ) :
    NormedSpace.exp ((Complex.I * (w : ℂ)) • h) =
      (Real.cos w : ℂ) • (1 : 𝔸) + (Complex.I * (Real.sin w : ℂ)) • h := by
  let z : ℂ := Complex.I * (w : ℂ)
  have hz : z • h = z • ((2⁻¹ : ℂ) • (1 + h)) + (-z) • ((2⁻¹ : ℂ) • (1 - h)) := by
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, ← smul_sub, add_sub_sub_cancel,
      ← two_smul ℂ h, smul_smul, smul_smul]; congr 1; ring
  rw [show (Complex.I * (w : ℂ)) • h = z • h from rfl, hz, exp_idempotent_linear_comb hh z (-z)]
  exact euler_idem_comb 1 h w

/-- Polar formula $\exp\left(\frac{i\pi\theta}{2} h(\xi)\right) =
\cos\left(\frac{\pi\theta}{2}\right) + i\sin\left(\frac{\pi\theta}{2}\right) h(\xi)$
for $\xi \neq 0$. -/
theorem exp_rieszHilbertSymbol (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * Real.pi * θ / 2 : ℂ) • rieszHilbertSymbol n ξ) =
      (Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
        (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertSymbol n ξ := by
  rw [show (Complex.I * Real.pi * θ / 2 : ℂ) = Complex.I * ((Real.pi * θ / 2 : ℝ) : ℂ) by
    push_cast; ring, exp_smul_involution_polar (rieszHilbertSymbol_sq n hξ) (Real.pi * θ / 2)]

/-- Even-odd series splitting of $\exp((i\pi\theta/2) h(\xi))$ for $\xi \neq 0$. -/
theorem exp_rieszHilbertSymbol_eq_even_add_odd_tsum (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * Real.pi * θ / 2 : ℂ) • rieszHilbertSymbol n ξ) =
      (∑' j : ℕ, ((-1 : ℂ) ^ j * ((Real.pi * θ / 2 : ℝ) : ℂ) ^ (2 * j) /
        ((2 * j).factorial : ℂ)) • (rieszHilbertSymbol n ξ ^ (2 * j))) +
      ∑' j : ℕ, ((-1 : ℂ) ^ j * ((Real.pi * θ / 2 : ℝ) : ℂ) ^ (2 * j + 1) /
        ((2 * j + 1).factorial : ℂ)) • (Complex.I • (rieszHilbertSymbol n ξ ^ (2 * j + 1))) := by
  rw [exp_rieszHilbertSymbol n hξ θ]
  simp_rw [rieszHilbertSymbol_pow_even n hξ, rieszHilbertSymbol_pow_odd n hξ]
  have hcos : HasSum (fun j : ℕ ↦
      ((-1 : ℂ) ^ j * ((Real.pi * θ / 2 : ℝ) : ℂ) ^ (2 * j) / ((2 * j).factorial : ℂ)) •
        (1 : ComplexClifford n))
      ((Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n)) := by
    rw [Complex.ofReal_cos]
    exact (Complex.hasSum_cos (Real.pi * θ / 2 : ℝ)).smul_const (1 : ComplexClifford n)
  have hsin : HasSum (fun j : ℕ ↦
      ((-1 : ℂ) ^ j * ((Real.pi * θ / 2 : ℝ) : ℂ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℂ)) •
        (Complex.I • rieszHilbertSymbol n ξ))
      ((Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertSymbol n ξ) := by
    rw [mul_comm Complex.I, ← smul_smul, Complex.ofReal_sin]
    exact (Complex.hasSum_sin (Real.pi * θ / 2 : ℝ)).smul_const
      (Complex.I • rieszHilbertSymbol n ξ)
  rw [hcos.tsum_eq, hsin.tsum_eq]

/-- Clifford-vector polar form $\cos(\pi\theta/2) + \frac{\sin(\pi\theta/2)}{|\xi|}\,\xi$
for $\xi \neq 0$. -/
theorem exp_rieszHilbertSymbol_eq_cliffordVec (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0)
    (θ : ℝ) :
    NormedSpace.exp ((Complex.I * Real.pi * θ / 2 : ℂ) • rieszHilbertSymbol n ξ) =
      (Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
        (Real.sin (Real.pi * θ / 2) / ‖ξ‖ : ℝ) • cliffordVec n ξ := by
  rw [exp_rieszHilbertSymbol n hξ θ, rieszHilbertSymbol_apply, smul_smul, ← Complex.coe_smul]
  congr 2; rw [Complex.ofReal_div]
  calc (Complex.I * (Real.sin (Real.pi * θ / 2) : ℂ)) * (-Complex.I * (‖ξ‖ : ℂ)⁻¹)
    _ = -(Complex.I * Complex.I) * ((Real.sin (Real.pi * θ / 2) : ℂ) / (‖ξ‖ : ℂ)) := by
      rw [div_eq_mul_inv]; ring
    _ = (Real.sin (Real.pi * θ / 2) : ℂ) / (‖ξ‖ : ℂ) := by rw [Complex.I_mul_I]; ring

/-- Direct Clifford-vector unit exponential formula for $\xi \neq 0$:
$\exp\left(\frac{\pi\theta}{2}\frac{\xi}{|\xi|}\right) = \cos\left(\frac{\pi\theta}{2}\right) +
\frac{\sin(\pi\theta / 2)}{|\xi|}\,\xi$. -/
theorem exp_cliffordVec_unit (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) (θ : ℝ) :
    NormedSpace.exp ((Real.pi * θ / (2 * ‖ξ‖) : ℝ) • cliffordVec n ξ) =
      (Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
        (Real.sin (Real.pi * θ / 2) / ‖ξ‖ : ℝ) • cliffordVec n ξ := by
  rw [show ((Real.pi * θ / (2 * ‖ξ‖) : ℝ) • cliffordVec n ξ) =
      (Complex.I * Real.pi * θ / 2 : ℂ) • rieszHilbertSymbol n ξ by
    rw [rieszHilbertSymbol_apply, smul_smul, ← Complex.coe_smul]; congr 1; push_cast
    calc (Real.pi : ℂ) * θ / (2 * (‖ξ‖ : ℂ))
      _ = -(Complex.I * Complex.I) * ((Real.pi : ℂ) * θ / 2 * (‖ξ‖ : ℂ)⁻¹) := by
        rw [Complex.I_mul_I]; field_simp
      _ = Complex.I * Real.pi * θ / 2 * (-Complex.I * (‖ξ‖ : ℂ)⁻¹) := by ring,
    exp_rieszHilbertSymbol_eq_cliffordVec n hξ θ]

/-! ### 2. Riesz–Hilbert Operator on Pointwise Functions, $L^2$, and $L^p$ ($1 < p < \infty$) -/

/-- Pointwise Fourier-multiplier Riesz–Hilbert operator
$(\mathcal{H}\Psi)(x) = \mathcal{F}^{-1}(h(\xi)\,\mathcal{F}\Psi(\xi))(x)$. -/
noncomputable def rieszHilbertFun (n : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) (x : EuclideanSpace ℝ (Fin n)) :
    ComplexClifford n :=
  paperFourierInv (fun ξ ↦ rieszHilbertSymbol n ξ * paperFourier Ψ ξ) x

theorem rieszHilbertFun_def (n : ℕ) (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) :
    rieszHilbertFun n Ψ =
      fun x ↦ paperFourierInv (fun ξ ↦ rieszHilbertSymbol n ξ * paperFourier Ψ ξ) x := by rfl

@[simp] theorem rieszHilbertFun_apply (n : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) (x : EuclideanSpace ℝ (Fin n)) :
    rieszHilbertFun n Ψ x =
      paperFourierInv (fun ξ ↦ rieszHilbertSymbol n ξ * paperFourier Ψ ξ) x := by rfl

/-- Riesz–Hilbert operator $\mathcal{H} = \sum_{j=1}^n \mathbf{e}_j R_j$ on $L^2$. -/
noncomputable def rieszHilbertL2 (n : ℕ) :
    Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ∑ j : Fin n, (mulLeftCLM n (cliffordGen n j)).compLpL 2
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ∘L
    TauCeti.rieszTransform (ComplexClifford n) (stdBasisVec n j)

theorem rieszHilbertL2_def (n : ℕ) :
    rieszHilbertL2 n = ∑ j : Fin n, (mulLeftCLM n (cliffordGen n j)).compLpL 2
      (volume : Measure (EuclideanSpace ℝ (Fin n))) ∘L
      TauCeti.rieszTransform (ComplexClifford n) (stdBasisVec n j) := by rfl

private theorem fourier_postcompCLM_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {n : ℕ} (L : F →L[ℂ] ComplexClifford n)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), F)) (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (u.postcompCLM (𝕜 := ℂ) L) ξ = L (𝓕 u ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I) • u x) := by
    refine Integrable.mono' (u.integrable (μ := volume)).norm ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul
          continuous_const)).smul u.continuous).aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp,
        show (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I).re = 0 by simp, Real.exp_zero, one_mul]
  rw [← L.integral_comp_comm hint]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)

private theorem fourier_compLpL_two {n : ℕ} (L : ComplexClifford n →L[ℂ] ComplexClifford n)
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    𝓕 (L.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) f) =
      L.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) (𝓕 f) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  let F := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n))
    (ComplexClifford n)).toContinuousLinearEquiv.toContinuousLinearMap
  suffices hT : F ∘L L.compLpL 2 μ = L.compLpL 2 μ ∘L F from congr_arg (fun T ↦ T f) hT
  ext1 g; refine DenseRange.induction_on (denseRange_schwartz_toLp n (by norm_num)) g
    (isClosed_eq (F ∘L L.compLpL 2 μ).continuous (L.compLpL 2 μ ∘L F).continuous) fun u ↦ ?_
  change 𝓕 (L.compLpL 2 μ (u.toLp 2 μ)) = L.compLpL 2 μ (𝓕 (u.toLp 2 μ))
  have hLu : L.compLpL 2 μ (u.toLp 2 μ) = (u.postcompCLM (𝕜 := ℂ) L).toLp 2 μ := Lp.ext <| by
    filter_upwards [L.coeFn_compLpL (u.toLp 2 μ), u.coeFn_toLp 2 μ,
      (u.postcompCLM (𝕜 := ℂ) L).coeFn_toLp 2 μ] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, SchwartzMap.postcompCLM_apply]
  rw [hLu, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]; apply Lp.ext
  filter_upwards [(𝓕 (u.postcompCLM (𝕜 := ℂ) L)).coeFn_toLp 2 μ,
    L.coeFn_compLpL ((𝓕 u).toLp 2 μ), (𝓕 u).coeFn_toLp 2 μ] with ξ h1 h2 h3
  rw [h1, h2, h3, fourier_postcompCLM_schwartz]

/-- Fourier multiplier action $\widehat{\mathcal{H}f}(\xi) = h(\xi)\,\widehat{f}(\xi)$ a.e. -/
theorem fourier_rieszHilbertL2_ae (n : ℕ)
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(𝓕 (rieszHilbertL2 n f) :
      Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      fun ξ ↦ rieszHilbertSymbol n ξ *
        (𝓕 f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  have hsum : (𝓕 (rieszHilbertL2 n f) : Lp (ComplexClifford n) 2 μ) = ∑ j : Fin n,
      (mulLeftCLM n (cliffordGen n j)).compLpL 2 μ
        (TauCeti.rieszSymbolLp (stdBasisVec n j) • 𝓕 f) := by
    rw [rieszHilbertL2_def, sum_apply]
    change (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) (ComplexClifford n))
      (∑ j : Fin n, ((mulLeftCLM n (cliffordGen n j)).compLpL 2 μ)
        (TauCeti.rieszTransform (ComplexClifford n) (stdBasisVec n j) f)) = _
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change 𝓕 (((mulLeftCLM n (cliffordGen n j)).compLpL 2 μ)
      (TauCeti.rieszTransform (ComplexClifford n) (stdBasisVec n j) f)) = _
    rw [fourier_compLpL_two, TauCeti.fourier_rieszTransform]
  rw [hsum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Fin n ↦
      (mulLeftCLM n (cliffordGen n j)).compLpL 2 μ
        (TauCeti.rieszSymbolLp (stdBasisVec n j) • (𝓕 f : Lp (ComplexClifford n) 2 μ))),
    ae_all_iff.mpr (fun j : Fin n ↦ (mulLeftCLM n (cliffordGen n j)).coeFn_compLpL
      (TauCeti.rieszSymbolLp (stdBasisVec n j) • (𝓕 f : Lp (ComplexClifford n) 2 μ))),
    ae_all_iff.mpr (fun j : Fin n ↦ Lp.coeFn_lpSMul (r := 2)
      (TauCeti.rieszSymbolLp (stdBasisVec n j)) (𝓕 f : Lp (ComplexClifford n) 2 μ)),
    ae_all_iff.mpr (fun j : Fin n ↦ TauCeti.coeFn_rieszSymbolLp (stdBasisVec n j))]
    with ξ h1 h2 h3 h4
  rw [h1, Finset.sum_apply, rieszHilbertSymbol_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h2 j, mulLeftCLM_apply, h3 j, Pi.smul_apply', h4 j, mul_smul_comm, smul_mul_assoc]

private theorem nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨0, stdBasisVec n ⟨0, hn⟩, fun h ↦ by have hnorm := congr_arg norm h; simp at hnorm⟩

/-- Involution $\mathcal{H}^2 = I$ on $L^2$ for $n \ge 1$. -/
theorem rieszHilbertL2_comp_self {n : ℕ} (hn : 1 ≤ n) :
    rieszHilbertL2 n ∘L rieszHilbertL2 n =
      ContinuousLinearMap.id ℂ
        (Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  ext1 f; apply (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) (ComplexClifford n)).injective
  apply Lp.ext
  change ⇑(𝓕 (rieszHilbertL2 n (rieszHilbertL2 n f)) : Lp (ComplexClifford n) 2 volume) =ᵐ[volume]
    ⇑(𝓕 f : Lp (ComplexClifford n) 2 volume)
  filter_upwards [fourier_rieszHilbertL2_ae n (rieszHilbertL2 n f), fourier_rieszHilbertL2_ae n f,
    Measure.ae_ne (volume : Measure (EuclideanSpace ℝ (Fin n))) 0] with ξ h1 h2 hξ
  rw [h1, h2, ← mul_assoc, rieszHilbertSymbol_sq n hξ, one_mul]

@[simp] theorem rieszHilbertL2_apply_rieszHilbertL2 {n : ℕ} (hn : 1 ≤ n)
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    rieszHilbertL2 n (rieszHilbertL2 n f) = f :=
  congr_arg (fun T ↦ T f) (rieszHilbertL2_comp_self hn)

/-- Exact $L^2$ isometry $\|\mathcal{H}f\|_{L^2} = \|f\|_{L^2}$ for $n \ge 1$. -/
theorem norm_rieszHilbertL2_apply {n : ℕ} (hn : 1 ≤ n)
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖rieszHilbertL2 n f‖ = ‖f‖ := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  let F₁ : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    𝓕 (rieszHilbertL2 n f)
  let F₂ : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := 𝓕 f
  rw [← Lp.norm_fourier_eq (rieszHilbertL2 n f), ← Lp.norm_fourier_eq f, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable F₁) (Lp.aestronglyMeasurable F₂) ?_
  filter_upwards [fourier_rieszHilbertL2_ae n f,
    Measure.ae_ne (volume : Measure (EuclideanSpace ℝ (Fin n))) 0] with ξ h1 hξ
  rw [show F₁ ξ = _ from h1, norm_rieszHilbertSymbol_mul n hξ]

private theorem coeFn_fourierInv_toLp {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ComplexClifford n} (hg : Integrable g) (hg₂ : MemLp g 2) :
    ⇑(𝓕⁻ (hg₂.toLp g) : Lp (ComplexClifford n) 2 volume) =ᵐ[volume] 𝓕⁻ g := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq
    (𝓕⁻ (hg₂.toLp g)) hg.continuous_fourierInv.locallyIntegrable fun u ↦ ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply (hg₂.toLp g) hg hg₂.coeFn_toLp u

private theorem integrable_comp_two_pi {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → E) :
    Integrable (fun η ↦ g ((2 * Real.pi) • η)) ↔ Integrable g := by
  let h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.smul (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')
  rw [show (fun η ↦ g ((2 * Real.pi) • η)) = g ∘ h from rfl,
    ← h.measurableEmbedding.integrable_map_iff,
    show (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = ((2 * Real.pi) • ·) from rfl,
    Measure.map_addHaar_smul volume Real.two_pi_pos.ne']
  refine integrable_smul_measure ?_ ENNReal.ofReal_ne_top
  rw [ne_eq, ENNReal.ofReal_eq_zero]; push Not
  exact abs_pos.mpr (inv_ne_zero (pow_ne_zero _ Real.two_pi_pos.ne'))

private theorem integrable_rieszHilbertSymbol_mul {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ComplexClifford n} (hg : Integrable g) :
    Integrable (fun ξ ↦ rieszHilbertSymbol n ξ * g ξ) :=
  Integrable.mono' hg.norm
    ((measurable_rieszHilbertSymbol n).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ norm_rieszHilbertSymbol_mul_le n ξ (g ξ))

/-- Agreement of `rieszHilbertL2` with `rieszHilbertFun` a.e. on $L^1 \cap L^2$. -/
theorem rieszHilbertL2_ae_eq_rieszHilbertFun {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n} (hΨ₁ : Integrable Ψ)
    (hΨ₂ : MemLp Ψ 2 volume) (hFΨ : Integrable (paperFourier Ψ)) :
    (rieszHilbertL2 n (hΨ₂.toLp Ψ) : EuclideanSpace ℝ (Fin n) → ComplexClifford n) =ᵐ[volume]
      rieszHilbertFun n Ψ := by
  let m : EuclideanSpace ℝ (Fin n) → ComplexClifford n :=
    fun ξ ↦ rieszHilbertSymbol n ξ * paperFourier Ψ ξ
  let g : EuclideanSpace ℝ (Fin n) → ComplexClifford n := fun η ↦ m ((2 * Real.pi) • η)
  have hg_int : Integrable g :=
    (integrable_comp_two_pi m).mpr (integrable_rieszHilbertSymbol_mul hFΨ)
  have hF_ae : ⇑(𝓕 (rieszHilbertL2 n (hΨ₂.toLp Ψ)) :
      Lp (ComplexClifford n) 2 volume) =ᵐ[volume] g := by
    filter_upwards [fourier_rieszHilbertL2_ae n (hΨ₂.toLp Ψ),
      hΨ₁.coeFn_fourier_toLp hΨ₂] with η h1 h2
    rw [h1, h2]; dsimp [g, m]
    rw [rieszHilbertSymbol_smul n Real.two_pi_pos η, ← fourier_eq_paperFourier]
  have hg₂ : MemLp g 2 volume :=
    (Lp.memLp (𝓕 (rieszHilbertL2 n (hΨ₂.toLp Ψ)) : Lp (ComplexClifford n) 2 volume)).ae_eq hF_ae
  rw [show rieszHilbertL2 n (hΨ₂.toLp Ψ) = 𝓕⁻ (hg₂.toLp g) by
    rw [Lp.ext (hg₂.coeFn_toLp.trans hF_ae.symm), FourierTransform.fourierInv_fourier_eq]]
  filter_upwards [coeFn_fourierInv_toLp hg_int hg₂] with x hx
  rw [hx, rieszHilbertFun_apply, paperFourierInv_eq_fourierInv]

/-- Agreement of `rieszHilbertL2` and `rieszHilbertFun` a.e. on Schwartz space. -/
theorem rieszHilbertL2_toLp_schwartz_ae (n : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) :
    (rieszHilbertL2 n (Ψ.toLp 2 volume) : EuclideanSpace ℝ (Fin n) → ComplexClifford n) =ᵐ[volume]
      rieszHilbertFun n Ψ :=
  rieszHilbertL2_ae_eq_rieszHilbertFun Ψ.integrable (Ψ.memLp 2)
    ((coe_paperFourierSchwartz Ψ) ▸ (paperFourierSchwartz (ComplexClifford n) n Ψ).integrable)

/-! ### Strong-Type $L^p$ Extension over $\mathbb{C}$ ($1 < p < \infty$) -/

private theorem exists_eLpNorm_rieszTransform_clifford_le (n : ℕ) {p : ℝ≥0∞} (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ C : ℝ≥0, ∀ f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))),
      MemLp f p volume → eLpNorm (TauCeti.rieszTransform (ComplexClifford n) v f) p volume ≤
        C * eLpNorm f p volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun f _ ↦ ?_⟩; rw [Subsingleton.elim v 0, TauCeti.rieszTransform_zero, zero_apply,
      eLpNorm_congr_ae (Lp.coeFn_zero (ComplexClifford 0) 2 volume)]; simp
  · have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
    obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_rieszTransform_le
      (E := EuclideanSpace ℝ (Fin n)) (F := ComplexClifford n) hp1 hp_top
    exact ⟨C * ‖v‖₊, fun f _ ↦ by simpa [ENNReal.coe_mul] using hC v f⟩

private theorem lp_clm_eq_of_ae_on_L2_inter_Lp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {S₁ S₂ : Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (h : ∀ (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (hf : MemLp f p volume),
      (S₁ (hf.toLp f) : EuclideanSpace ℝ (Fin n) → ComplexClifford n) =ᵐ[volume] S₂ (hf.toLp f)) :
    S₁ = S₂ := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  ext1 u; refine (isClosed_eq S₁.continuous S₂.continuous).closure_subset_iff.mpr (fun w hw ↦ ?_)
    (dense_lpTwoSubmodule (E := ComplexClifford n) hp_top u)
  have hw2 : MemLp (w : EuclideanSpace ℝ (Fin n) → ComplexClifford n) 2 μ :=
    (mem_lpTwoSubmodule w).mp hw
  let f : Lp (ComplexClifford n) 2 μ := hw2.toLp w
  have hfp : MemLp f p μ := (Lp.memLp w).ae_eq hw2.coeFn_toLp.symm
  change S₁ w = S₂ w; rw [← Lp.ext (hfp.coeFn_toLp.trans hw2.coeFn_toLp)]
  exact Lp.ext (h f hfp)

/-- Bounded directional Riesz transform $R_v$ on Bochner $L^p$ ($1 < p < \infty$). -/
noncomputable def rieszTransformLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (v : EuclideanSpace ℝ (Fin n)) :
    Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  let T := TauCeti.rieszTransform (ComplexClifford n) v
  let hex := exists_eLpNorm_rieszTransform_clifford_le n hp1 hp_top v
  let C : ℝ≥0 := Classical.choose hex
  let hT := Classical.choose_spec hex
  let extR : Lp (ComplexClifford n) p μ →L[ℝ] Lp (ComplexClifford n) p μ :=
    ContinuousLinearMap.strongTypeExtension (T.restrictScalars ℝ) C hT hp_top
  { toLinearMap :=
      { toFun := extR
        map_add' := extR.map_add
        map_smul' := fun c u ↦ by
          refine (isClosed_eq (extR.continuous.comp (continuous_const_smul c))
            ((continuous_const_smul c).comp extR.continuous)).closure_subset_iff.mpr
            (fun w hw ↦ ?_) (dense_lpTwoSubmodule (E := ComplexClifford n) hp_top u)
          have hw2 : MemLp (w : EuclideanSpace ℝ (Fin n) → ComplexClifford n) 2 μ :=
            (mem_lpTwoSubmodule w).mp hw
          let f : Lp (ComplexClifford n) 2 μ := hw2.toLp w
          have hfp : MemLp f p μ := (Lp.memLp w).ae_eq hw2.coeFn_toLp.symm
          have hcfp : MemLp (c • f : Lp (ComplexClifford n) 2 μ) p μ :=
            (hfp.const_smul c).ae_eq (Lp.coeFn_smul c f).symm
          have hcfw : hcfp.toLp (c • f : Lp (ComplexClifford n) 2 μ) = c • w := Lp.ext <| by
            filter_upwards [hcfp.coeFn_toLp, Lp.coeFn_smul c f, hw2.coeFn_toLp,
              Lp.coeFn_smul c w] with x hx1 hx2 hx3 hx4
            rw [hx1, hx2, Pi.smul_apply, hx3, hx4, Pi.smul_apply]
          change extR (c • w) = c • extR w
          rw [← hcfw, ← Lp.ext (hfp.coeFn_toLp.trans hw2.coeFn_toLp)]; apply Lp.ext
          filter_upwards [ContinuousLinearMap.strongTypeExtension_apply_of_memLp
              (T.restrictScalars ℝ) C hT hp_top (c • f) hcfp, Lp.coeFn_smul c (extR (hfp.toLp f)),
            ContinuousLinearMap.strongTypeExtension_apply_of_memLp
              (T.restrictScalars ℝ) C hT hp_top f hfp, Lp.coeFn_smul c (T f)] with x h1 h2 h3 h4
          rw [h1, h2, Pi.smul_apply, h3]
          change ((T.restrictScalars ℝ) (c • f)) x = c • (T f) x
          rw [show (T.restrictScalars ℝ) (c • f) = c • T f from T.map_smul c f, h4,
            Pi.smul_apply] }
    cont := extR.continuous }

theorem rieszTransformLp_apply_of_memLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (v : EuclideanSpace ℝ (Fin n))
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hf : MemLp f p volume) :
    (rieszTransformLp n p hp1 hp_top v (hf.toLp f) :
      EuclideanSpace ℝ (Fin n) → ComplexClifford n) =ᵐ[volume]
      TauCeti.rieszTransform (ComplexClifford n) v f := by
  exact ContinuousLinearMap.strongTypeExtension_apply_of_memLp
    ((TauCeti.rieszTransform (ComplexClifford n) v).restrictScalars ℝ)
    (Classical.choose (exists_eLpNorm_rieszTransform_clifford_le n hp1 hp_top v))
    (Classical.choose_spec (exists_eLpNorm_rieszTransform_clifford_le n hp1 hp_top v)) hp_top f hf

/-- Bounded Riesz–Hilbert operator $\mathcal{H} = \sum_{j=1}^n \mathbf{e}_j R_j$ on Bochner $L^p$
($1 < p < \infty$). -/
noncomputable def rieszHilbertLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) :
    Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ∑ j : Fin n, (mulLeftCLM n (cliffordGen n j)).compLpL p
    (volume : Measure (EuclideanSpace ℝ (Fin n))) ∘L
    rieszTransformLp n p hp1 hp_top (stdBasisVec n j)

theorem rieszHilbertLp_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    rieszHilbertLp n p hp1 hp_top = ∑ j : Fin n, (mulLeftCLM n (cliffordGen n j)).compLpL p
      (volume : Measure (EuclideanSpace ℝ (Fin n))) ∘L
      rieszTransformLp n p hp1 hp_top (stdBasisVec n j) := by rfl

/-- Linear combination representation $\mathcal{H} = \sum_{j=1}^n \mathbf{e}_j R_j$ on $L^p$. -/
theorem rieszHilbertLp_eq_sum (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    rieszHilbertLp n p hp1 hp_top = ∑ j : Fin n, (mulLeftCLM n (cliffordGen n j)).compLpL p
      (volume : Measure (EuclideanSpace ℝ (Fin n))) ∘L
      rieszTransformLp n p hp1 hp_top (stdBasisVec n j) := by rfl

/-- Compatibility of `rieszHilbertLp` with `rieszHilbertL2` on $L^2 \cap L^p$. -/
theorem rieszHilbertLp_apply_of_memLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hf : MemLp f p volume) :
    (rieszHilbertLp n p hp1 hp_top (hf.toLp f) :
      EuclideanSpace ℝ (Fin n) → ComplexClifford n) =ᵐ[volume] rieszHilbertL2 n f := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  rw [rieszHilbertLp_def, rieszHilbertL2_def, sum_apply, sum_apply]
  dsimp only [ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j : Fin n ↦
      ((mulLeftCLM n (cliffordGen n j)).compLpL p μ)
        (rieszTransformLp n p hp1 hp_top (stdBasisVec n j) (hf.toLp f))),
    Lp.coeFn_finsetSum Finset.univ (fun j : Fin n ↦
      ((mulLeftCLM n (cliffordGen n j)).compLpL 2 μ)
        (TauCeti.rieszTransform (ComplexClifford n) (stdBasisVec n j) f)),
    ae_all_iff.mpr (fun j : Fin n ↦ (mulLeftCLM n (cliffordGen n j)).coeFn_compLpL
      (rieszTransformLp n p hp1 hp_top (stdBasisVec n j) (hf.toLp f))),
    ae_all_iff.mpr (fun j : Fin n ↦ (mulLeftCLM n (cliffordGen n j)).coeFn_compLpL
      (TauCeti.rieszTransform (ComplexClifford n) (stdBasisVec n j) f)),
    ae_all_iff.mpr (fun j : Fin n ↦
      rieszTransformLp_apply_of_memLp n p hp1 hp_top (stdBasisVec n j) f hf)]
    with x hx1 hx2 hx3 hx4 hx5
  change (∑ j : Fin n, ((mulLeftCLM n (cliffordGen n j)).compLpL p μ)
      (rieszTransformLp n p hp1 hp_top (stdBasisVec n j) (hf.toLp f)) :
        Lp (ComplexClifford n) p μ) x =
    (∑ j : Fin n, ((mulLeftCLM n (cliffordGen n j)).compLpL 2 μ)
      (TauCeti.rieszTransform (ComplexClifford n) (stdBasisVec n j) f) :
        Lp (ComplexClifford n) 2 μ) x
  rw [hx1, hx2, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hx3 j, hx4 j, hx5 j]

@[simp] theorem rieszHilbertLp_two (n : ℕ) :
    rieszHilbertLp n 2 (by norm_num) (by norm_num) = rieszHilbertL2 n := by
  ext1 f; have hf : MemLp f 2 volume := Lp.memLp f
  conv_lhs => rw [← show hf.toLp f = f from Lp.ext hf.coeFn_toLp]
  exact Lp.ext (rieszHilbertLp_apply_of_memLp n 2 (by norm_num) (by norm_num) f hf)

/-- Involution $\mathcal{H}^2 = I$ on Bochner $L^p$ for $n \ge 1$ and $1 < p < \infty$. -/
theorem rieszHilbertLp_comp_self {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) :
    rieszHilbertLp n p hp1 hp_top ∘L rieszHilbertLp n p hp1 hp_top =
      ContinuousLinearMap.id ℂ
        (Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
  refine lp_clm_eq_of_ae_on_L2_inter_Lp hp_top fun f hf ↦ ?_
  have h1 := rieszHilbertLp_apply_of_memLp n p hp1 hp_top f hf
  have hgf : MemLp (rieszHilbertL2 n f) p volume :=
    (Lp.memLp (rieszHilbertLp n p hp1 hp_top (hf.toLp f))).ae_eq h1
  change (rieszHilbertLp n p hp1 hp_top (rieszHilbertLp n p hp1 hp_top (hf.toLp f)) :
    EuclideanSpace ℝ (Fin n) → ComplexClifford n) =ᵐ[volume] hf.toLp f
  rw [← show hgf.toLp (rieszHilbertL2 n f) = rieszHilbertLp n p hp1 hp_top (hf.toLp f) from
    Lp.ext (hgf.coeFn_toLp.trans h1.symm)]
  refine (rieszHilbertLp_apply_of_memLp n p hp1 hp_top (rieszHilbertL2 n f) hgf).trans ?_
  rw [rieszHilbertL2_apply_rieszHilbertL2 hn f]; exact hf.coeFn_toLp.symm

@[simp] theorem rieszHilbertLp_apply_rieszHilbertLp {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (f : Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    rieszHilbertLp n p hp1 hp_top (rieszHilbertLp n p hp1 hp_top f) = f :=
  congr_arg (fun T ↦ T f) (rieszHilbertLp_comp_self hn p hp1 hp_top)

theorem rieszHilbertLp_ae_eq_rieszHilbertFun {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) {Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n} (hΨ₁ : Integrable Ψ)
    (hΨ₂ : MemLp Ψ 2 volume) (hΨp : MemLp Ψ p volume) (hFΨ : Integrable (paperFourier Ψ)) :
    (rieszHilbertLp n p hp1 hp_top (hΨp.toLp Ψ) :
      EuclideanSpace ℝ (Fin n) → ComplexClifford n) =ᵐ[volume] rieszHilbertFun n Ψ := by
  have hf_p : MemLp (hΨ₂.toLp Ψ) p volume := hΨp.ae_eq hΨ₂.coeFn_toLp.symm
  rw [← show hf_p.toLp (hΨ₂.toLp Ψ) = hΨp.toLp Ψ from
    Lp.ext (hf_p.coeFn_toLp.trans (hΨ₂.coeFn_toLp.trans hΨp.coeFn_toLp.symm))]
  exact (rieszHilbertLp_apply_of_memLp n p hp1 hp_top (hΨ₂.toLp Ψ) hf_p).trans
    (rieszHilbertL2_ae_eq_rieszHilbertFun hΨ₁ hΨ₂ hFΨ)

/-! ### Dirac Factorization and Fourier-Sign Counterexamples -/

/-- Plancherel $L^2$ version $(\mathcal{F}_{L^2} f)(\xi) = \widehat{f}((2\pi)^{-1}\xi)$ of the
paper's Fourier transform. -/
noncomputable def paperFourierL2 (n : ℕ)
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ξ : EuclideanSpace ℝ (Fin n)) : ComplexClifford n :=
  (𝓕 f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    ((2 * Real.pi)⁻¹ • ξ)

theorem paperFourierL2_def (n : ℕ)
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    paperFourierL2 n f = fun ξ ↦ (𝓕 f : Lp (ComplexClifford n) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n)))) ((2 * Real.pi)⁻¹ • ξ) := by rfl

@[simp] theorem paperFourierL2_apply (n : ℕ)
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourierL2 n f ξ = (𝓕 f : Lp (ComplexClifford n) 2
      (volume : Measure (EuclideanSpace ℝ (Fin n)))) ((2 * Real.pi)⁻¹ • ξ) := by rfl

/-- Fractional Laplacian applied to an $L^2$ input via its Plancherel Fourier transform. -/
noncomputable def fracLaplacianFromL2 (α : ℝ) {n : ℕ}
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n)) : ComplexClifford n :=
  paperFourierInv (fun ξ ↦ (‖ξ‖ ^ α : ℝ) • paperFourierL2 n f ξ) x

theorem fracLaplacianFromL2_def (α : ℝ) {n : ℕ}
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fracLaplacianFromL2 α f =
      fun x ↦ paperFourierInv (fun ξ ↦ (‖ξ‖ ^ α : ℝ) • paperFourierL2 n f ξ) x := by rfl

@[simp] theorem fracLaplacianFromL2_apply (α : ℝ) {n : ℕ}
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n)) :
    fracLaplacianFromL2 α f x =
      paperFourierInv (fun ξ ↦ (‖ξ‖ ^ α : ℝ) • paperFourierL2 n f ξ) x := by rfl

private theorem ae_comp_inv_two_pi {n : ℕ} {P : EuclideanSpace ℝ (Fin n) → Prop}
    (hP : ∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), P η) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), P ((2 * Real.pi)⁻¹ • ξ) := by
  refine QuasiMeasurePreserving.ae
    ⟨(measurable_id.const_smul ((2 * Real.pi)⁻¹ : ℝ)).aemeasurable,
      Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ ?_⟩ hP
  change (Measure.map (fun x ↦ (2 * Real.pi)⁻¹ • x) volume) s = 0
  rw [Measure.map_addHaar_smul volume (inv_ne_zero Real.two_pi_pos.ne'), smul_apply, h0,
    smul_zero]

theorem paperFourierL2_toLp_ae {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ComplexClifford n}
    (hu₁ : Integrable u) (hu₂ : MemLp u 2 volume) :
    paperFourierL2 n (hu₂.toLp u) =ᵐ[volume] paperFourier u := by
  filter_upwards [ae_comp_inv_two_pi (hu₁.coeFn_fourier_toLp hu₂)] with ξ hξ
  rw [paperFourierL2_apply, hξ, ← paperFourier_eq_fourier]

theorem fracLaplacianFromL2_toLp_eq_fracLaplacianFun (α : ℝ) {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ComplexClifford n} (hu₁ : Integrable u)
    (hu₂ : MemLp u 2 volume) (x : EuclideanSpace ℝ (Fin n)) :
    fracLaplacianFromL2 α (hu₂.toLp u) x = fracLaplacianFun α u x := by
  rw [fracLaplacianFromL2_apply, fracLaplacianFun_apply, paperFourierInv_apply,
    paperFourierInv_apply]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [paperFourierL2_toLp_ae hu₁ hu₂] with ξ hξ; rw [hξ]

/-- Spherical Dirac symbol decomposition $(i\xi) = -|\xi| \, h(\xi)$. -/
theorem cliffordVec_I_eq_neg_fracLaplacianSymbol_rieszHilbertSymbol (n : ℕ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    Complex.I • cliffordVec n ξ =
      -((fracLaplacianSymbol 1 ξ : ℝ) • rieszHilbertSymbol n ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [fracLaplacianSymbol_apply, Real.rpow_one, rieszHilbertSymbol_apply, ← Complex.coe_smul,
      smul_smul, ← neg_smul]
    have hne : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hξ
    congr 1; rw [← mul_assoc, mul_comm (‖ξ‖ : ℂ) (-Complex.I), mul_assoc, mul_inv_cancel₀ hne]
    ring

/-- Fourier-side Dirac factorization $(\mathcal{F}(\mathbf{D}\Psi))(\xi) =
-|\xi| \, h(\xi) \, (\mathcal{F}\Psi)(\xi)$ on Schwartz space. -/
theorem paperFourier_diracSchwartz_eq_neg_rieszHilbertSymbol (n : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier (diracSchwartz n Ψ) ξ =
      -((fracLaplacianSymbol 1 ξ : ℝ) • (rieszHilbertSymbol n ξ * paperFourier Ψ ξ)) := by
  rw [paperFourier_diracSchwartz, cliffordVec_I_eq_neg_fracLaplacianSymbol_rieszHilbertSymbol,
    neg_mul, smul_mul_assoc]

/-- Sharp Dirac factorization $\mathbf{D}\Psi = -(-\Delta)^{1/2}(\mathcal{H}\Psi)$ on Schwartz
space via `rieszHilbertL2`. -/
theorem diracSchwartz_eq_neg_fracLaplacianFromL2_rieszHilbertL2 (n : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (x : EuclideanSpace ℝ (Fin n)) :
    diracSchwartz n Ψ x = -fracLaplacianFromL2 1 (rieszHilbertL2 n (Ψ.toLp 2 volume)) x := by
  rw [← congr_fun (paperFourierInv_paperFourier_schwartz (diracSchwartz n Ψ)) x,
    fracLaplacianFromL2_apply, paperFourierInv_apply, paperFourierInv_apply, ← smul_neg,
    ← integral_neg]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [ae_comp_inv_two_pi (fourier_rieszHilbertL2_ae n (Ψ.toLp 2 volume)),
    ae_comp_inv_two_pi (Ψ.integrable.coeFn_fourier_toLp (Ψ.memLp 2))] with ξ h1 h2
  rw [paperFourierL2_apply, h1, show Ψ.toLp 2 volume = (Ψ.memLp 2).toLp Ψ from rfl, h2,
    rieszHilbertSymbol_smul n (inv_pos.mpr Real.two_pi_pos) ξ, ← paperFourier_eq_fourier,
    paperFourier_diracSchwartz_eq_neg_rieszHilbertSymbol, fracLaplacianSymbol_apply, smul_neg]

/-- Pointwise Dirac factorization $\mathbf{D}\Psi = -(-\Delta)^{1/2}(\mathcal{H}\Psi)$ when
`rieszHilbertFun n Ψ` is integrable. -/
theorem diracSchwartz_eq_neg_fracLaplacian_rieszHilbert {n : ℕ}
    {Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)} (hInt : Integrable (rieszHilbertFun n Ψ))
    (x : EuclideanSpace ℝ (Fin n)) :
    diracSchwartz n Ψ x = -fracLaplacianFun 1 (rieszHilbertFun n Ψ) x := by
  have hae := rieszHilbertL2_toLp_schwartz_ae n Ψ
  have hMem2 : MemLp (rieszHilbertFun n Ψ) 2 volume :=
    (Lp.memLp (rieszHilbertL2 n (Ψ.toLp 2 volume))).ae_eq hae
  rw [← fracLaplacianFromL2_toLp_eq_fracLaplacianFun 1 hInt hMem2 x,
    Lp.ext (hMem2.coeFn_toLp.trans hae.symm)]
  exact diracSchwartz_eq_neg_fracLaplacianFromL2_rieszHilbertL2 n Ψ x

private theorem ne_zero_smul_cliffordGen_zero {z : ℂ} (hz : z ≠ 0) :
    (z • cliffordGen 1 0 : ComplexClifford 1) ≠ 0 := fun h ↦ by
  have hnorm := congr_arg norm h
  rw [norm_smul, norm_cliffordGen, mul_one, norm_zero] at hnorm
  exact hz (norm_eq_zero.mp hnorm)

private theorem eq_zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module ℂ M] {v : M}
    (hv : v = -v) : v = 0 := by
  have htwo : (2 : ℂ) • v = 0 := by
    rw [two_smul]; (conv_lhs => lhs; rw [hv]); exact neg_add_cancel v
  exact (smul_eq_zero.mp htwo).resolve_left (two_ne_zero' ℂ)

/-- Gaussian Schwartz counterexample in dimension $n = 1$ demonstrating the Dirac Fourier and
spatial sign discrepancy. -/
theorem exists_gaussian_dirac_fourier_sign_discrepancy :
    ∃ Ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ComplexClifford 1),
      (∃ ξ : EuclideanSpace ℝ (Fin 1),
        paperFourier (diracSchwartz 1 Ψ) ξ ≠ (-Complex.I • cliffordVec 1 ξ) * paperFourier Ψ ξ) ∧
      (∃ x : EuclideanSpace ℝ (Fin 1),
        diracSchwartz 1 Ψ x ≠
          fracLaplacianFromL2 1 (rieszHilbertL2 1 (Ψ.toLp 2 volume)) x) := by
  have hb : 0 < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  let g0 : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := SchwartzMap.gaussian hb
  let algCLM := (Algebra.linearMap ℂ (ComplexClifford 1)).toContinuousLinearMap
  let Ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ComplexClifford 1) := g0.postcompCLM (𝕜 := ℂ) algCLM
  let ξ₀ : EuclideanSpace ℝ (Fin 1) := stdBasisVec 1 0
  let c₀ : ℂ := Complex.exp (-((‖ξ₀‖ ^ 2 / (4 * Real.pi) : ℝ) : ℂ))
  have hc₀ : c₀ ≠ 0 := Complex.exp_ne_zero _
  have hFΨ₀ : paperFourier Ψ ξ₀ = c₀ • (1 : ComplexClifford 1) := by
    rw [paperFourier_eq_fourier]; dsimp only [Ψ]
    rw [← SchwartzMap.fourier_coe, fourier_postcompCLM_schwartz algCLM g0 ((2 * Real.pi)⁻¹ • ξ₀),
      SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace hb,
      finrank_euclideanSpace_fin, Nat.cast_one, div_self (by exact_mod_cast Real.pi_pos.ne'),
      Complex.one_cpow, one_mul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
    change algebraMap ℂ (ComplexClifford 1) _ = c₀ • 1
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    rw [Algebra.algebraMap_eq_smul_one]; congr 2; push_cast; field_simp [hpi]; ring
  have hFD₀ : paperFourier (diracSchwartz 1 Ψ) ξ₀ = (Complex.I * c₀) • cliffordGen 1 0 := by
    rw [paperFourier_diracSchwartz, hFΨ₀, smul_mul_smul_comm, mul_one, ← cliffordGen_def]
  have hξ₀_ne : paperFourier (diracSchwartz 1 Ψ) ξ₀ ≠
      (-Complex.I • cliffordVec 1 ξ₀) * paperFourier Ψ ξ₀ := by
    rw [hFD₀, hFΨ₀, smul_mul_smul_comm, mul_one, ← cliffordGen_def]; intro hEq
    refine ne_zero_smul_cliffordGen_zero
      (mul_ne_zero (mul_ne_zero (two_ne_zero' ℂ) Complex.I_ne_zero) hc₀) ?_
    have h1 := sub_eq_zero.mpr hEq; rw [← sub_smul] at h1; convert h1 using 2; ring
  refine ⟨Ψ, ⟨ξ₀, hξ₀_ne⟩, ?_⟩
  by_contra hAll; push Not at hAll
  have hzero : diracSchwartz 1 Ψ = 0 := by
    ext x; exact eq_zero_of_eq_neg (by
      have hx := diracSchwartz_eq_neg_fracLaplacianFromL2_rieszHilbertL2 1 Ψ x
      rwa [← hAll x] at hx)
  rw [hzero, show paperFourier (0 : 𝓢(EuclideanSpace ℝ (Fin 1), ComplexClifford 1)) ξ₀ = 0 by
    simp [paperFourier_apply]] at hFD₀
  exact ne_zero_smul_cliffordGen_zero (mul_ne_zero Complex.I_ne_zero hc₀) hFD₀.symm

/-- Frequency-localized Schwartz counterexample in dimension $n = 1$ with integrable pointwise
Riesz–Hilbert transform where $\mathbf{D}\Psi \neq (-\Delta)^{1/2}(\mathcal{H}\Psi)$. -/
theorem exists_schwartz_integrable_rieszHilbert_dirac_sign_discrepancy :
    ∃ Ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ComplexClifford 1),
      Integrable (rieszHilbertFun 1 Ψ) ∧
      (∃ ξ : EuclideanSpace ℝ (Fin 1),
        paperFourier (diracSchwartz 1 Ψ) ξ ≠ (-Complex.I • cliffordVec 1 ξ) * paperFourier Ψ ξ) ∧
      (∃ x : EuclideanSpace ℝ (Fin 1),
        diracSchwartz 1 Ψ x ≠ fracLaplacianFun 1 (rieszHilbertFun 1 Ψ) x) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := stdBasisVec 1 0
  let c : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e₀
  let b : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let bFun := fun ξ : EuclideanSpace ℝ (Fin 1) ↦ (b ξ : ℝ) • (1 : ComplexClifford 1)
  let χ : 𝓢(EuclideanSpace ℝ (Fin 1), ComplexClifford 1) :=
    (b.hasCompactSupport.smul_right : HasCompactSupport bFun).toSchwartzMap
      (b.contDiff.smul contDiff_const)
  let Ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ComplexClifford 1) :=
    paperFourierInvSchwartz (ComplexClifford 1) 1 χ
  have hFΨ : paperFourier (Ψ : EuclideanSpace ℝ (Fin 1) → ComplexClifford 1) = χ := by
    rw [coe_paperFourierInvSchwartz, paperFourier_paperFourierInv_schwartz]
  have hsupp_pos : ∀ ξ : EuclideanSpace ℝ (Fin 1), b ξ ≠ 0 → 0 < ξ 0 := fun ξ hne ↦ by
    have hmem : ξ ∈ Function.support b := hne; rw [b.support_eq] at hmem
    have hdist : ‖ξ - c‖ < 1 := Metric.mem_ball.mp hmem
    have hsq : ‖ξ - c‖ ^ 2 = |(ξ - c) 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
    have habs : |(ξ - c) 0| = ‖ξ - c‖ := by
      nlinarith [norm_nonneg (ξ - c), abs_nonneg ((ξ - c) 0)]
    rw [show (ξ - c) 0 = ξ 0 - 2 by simp [c, e₀]] at habs
    linarith [(abs_lt.mp (habs ▸ hdist)).1]
  have hmul : (fun ξ ↦ rieszHilbertSymbol 1 ξ * χ ξ) =
      (χ.postcompCLM (𝕜 := ℂ) (mulLeftCLM 1 ((-Complex.I) • cliffordGen 1 0)) :
        EuclideanSpace ℝ (Fin 1) → ComplexClifford 1) := by
    ext ξ; rw [SchwartzMap.postcompCLM_apply, mulLeftCLM_apply]
    change rieszHilbertSymbol 1 ξ * ((b ξ : ℝ) • (1 : ComplexClifford 1)) =
      ((-Complex.I) • cliffordGen 1 0) * ((b ξ : ℝ) • (1 : ComplexClifford 1))
    by_cases hb0 : b ξ = 0
    · simp [hb0]
    · have hpos : 0 < ξ 0 := hsupp_pos ξ hb0
      have hnorm : ‖ξ‖ = ξ 0 := by
        have hsq : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_of_nonneg hpos.le]
        nlinarith [norm_nonneg ξ]
      have hne : (ξ 0 : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [show rieszHilbertSymbol 1 ξ = (-Complex.I) • cliffordGen 1 0 by
        rw [rieszHilbertSymbol_apply, hnorm, cliffordVec_eq_sum, Fin.sum_univ_one,
          ← Complex.coe_smul, smul_smul]; congr 1; field_simp [hne]]
  let HΨ : 𝓢(EuclideanSpace ℝ (Fin 1), ComplexClifford 1) :=
    paperFourierInvSchwartz (ComplexClifford 1) 1
      (χ.postcompCLM (𝕜 := ℂ) (mulLeftCLM 1 ((-Complex.I) • cliffordGen 1 0)))
  have hHΨ_eq : rieszHilbertFun 1 Ψ = HΨ := by
    ext x; rw [rieszHilbertFun_apply, hFΨ, hmul, ← coe_paperFourierInvSchwartz]
  have hInt : Integrable (rieszHilbertFun 1 Ψ) := hHΨ_eq ▸ HΨ.integrable
  have hc_one : χ c = 1 := by
    change (b c : ℝ) • (1 : ComplexClifford 1) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num)), one_smul]
  have hvec_c : cliffordVec 1 c = (2 : ℂ) • cliffordGen 1 0 := by
    dsimp [c, e₀]; rw [LinearMap.map_smul, ← cliffordGen_def, ← Complex.coe_smul]; push_cast; rfl
  have hc_dirac : paperFourier (diracSchwartz 1 Ψ) c = (2 * Complex.I) • cliffordGen 1 0 := by
    rw [paperFourier_diracSchwartz, hFΨ, hc_one, mul_one, hvec_c, smul_smul, mul_comm]
  have hc_ne : paperFourier (diracSchwartz 1 Ψ) c ≠
      (-Complex.I • cliffordVec 1 c) * paperFourier Ψ c := by
    rw [hc_dirac, hFΨ, hc_one, mul_one, hvec_c, smul_smul]; intro hEq
    refine ne_zero_smul_cliffordGen_zero
      (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) Complex.I_ne_zero) ?_
    have h1 := sub_eq_zero.mpr hEq; rw [← sub_smul] at h1; convert h1 using 2; ring
  refine ⟨Ψ, hInt, ⟨c, hc_ne⟩, ?_⟩
  by_contra hAll; push Not at hAll
  have hzero : diracSchwartz 1 Ψ = 0 := by
    ext x; exact eq_zero_of_eq_neg
      (by have hx := diracSchwartz_eq_neg_fracLaplacian_rieszHilbert hInt x; rwa [← hAll x] at hx)
  rw [hzero, show paperFourier (0 : 𝓢(EuclideanSpace ℝ (Fin 1), ComplexClifford 1)) c = 0 by
    simp [paperFourier_apply]] at hc_dirac
  exact ne_zero_smul_cliffordGen_zero (mul_ne_zero (two_ne_zero' ℂ) Complex.I_ne_zero)
    hc_dirac.symm

/-! ### 3. Fractional Riesz–Hilbert Transform (Lemma 1) and Spectral Projections -/

local instance instIsTopologicalRingLpCLM (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsTopologicalRing
      (Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
        Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _ _

/-- Fractional Riesz–Hilbert transform $\exp\left(\frac{i\pi\theta}{2}\mathcal{H}\right)$ on $L^p$
($1 < p < \infty$), via the Banach-algebra exponential. -/
noncomputable def fracRieszHilbertLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (θ : ℝ) :
    Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  NormedSpace.exp ((Complex.I * Real.pi * θ / 2 : ℂ) • rieszHilbertLp n p hp1 hp_top)

theorem fracRieszHilbertLp_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (θ : ℝ) : fracRieszHilbertLp n p hp1 hp_top θ =
      NormedSpace.exp ((Complex.I * Real.pi * θ / 2 : ℂ) • rieszHilbertLp n p hp1 hp_top) := by
  rfl

/-- Fractional Riesz–Hilbert transform $\exp((i\pi\theta/2)\mathcal{H})$ on $L^2$. -/
noncomputable def fracRieszHilbertL2 (n : ℕ) (θ : ℝ) :
    Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  NormedSpace.exp ((Complex.I * Real.pi * θ / 2 : ℂ) • rieszHilbertL2 n)

theorem fracRieszHilbertL2_def (n : ℕ) (θ : ℝ) :
    fracRieszHilbertL2 n θ =
      NormedSpace.exp ((Complex.I * Real.pi * θ / 2 : ℂ) • rieszHilbertL2 n) := by rfl

@[simp] theorem fracRieszHilbertLp_two (n : ℕ) (θ : ℝ) :
    fracRieszHilbertLp n 2 (by norm_num) (by norm_num) θ = fracRieszHilbertL2 n θ := by
  rw [fracRieszHilbertLp_def, fracRieszHilbertL2_def, rieszHilbertLp_two]

/-- Pointwise polar formula for the fractional Riesz–Hilbert transform. -/
noncomputable def fracRieszHilbertFun (n : ℕ) (θ : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) (x : EuclideanSpace ℝ (Fin n)) :
    ComplexClifford n :=
  (Real.cos (Real.pi * θ / 2) : ℂ) • Ψ x +
    (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertFun n Ψ x

theorem fracRieszHilbertFun_def (n : ℕ) (θ : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) :
    fracRieszHilbertFun n θ Ψ = fun x ↦ (Real.cos (Real.pi * θ / 2) : ℂ) • Ψ x +
      (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertFun n Ψ x := by rfl

@[simp] theorem fracRieszHilbertFun_apply (n : ℕ) (θ : ℝ)
    (Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n) (x : EuclideanSpace ℝ (Fin n)) :
    fracRieszHilbertFun n θ Ψ x = (Real.cos (Real.pi * θ / 2) : ℂ) • Ψ x +
      (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertFun n Ψ x := by rfl

/-- Power-series expansion $\exp\left(\frac{i\pi\theta}{2}\mathcal{H}\right) =
\sum_{k=0}^\infty \frac{i^k \pi^k \theta^k}{2^k k!} \mathcal{H}^k$ on $L^p$ ($1 < p < \infty$). -/
theorem fracRieszHilbertLp_eq_tsum (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (θ : ℝ) :
    fracRieszHilbertLp n p hp1 hp_top θ =
      ∑' k : ℕ, ((Complex.I ^ k * (Real.pi : ℂ) ^ k * (θ : ℂ) ^ k) /
        ((2 : ℂ) ^ k * (k.factorial : ℂ))) • (rieszHilbertLp n p hp1 hp_top ^ k) := by
  rw [fracRieszHilbertLp_def, congr_fun (NormedSpace.exp_eq_tsum ℂ) _]
  refine tsum_congr fun k ↦ ?_
  rw [smul_pow, smul_smul]; congr 1
  rw [div_pow, mul_pow, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Polar operator representation $\exp\left(\frac{i\pi\theta}{2}\mathcal{H}\right) =
\cos\left(\frac{\pi\theta}{2}\right) I + i\sin\left(\frac{\pi\theta}{2}\right) \mathcal{H}$ on
$L^p$ ($n \ge 1$, $1 < p < \infty$). -/
theorem fracRieszHilbertLp_eq_polar {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (θ : ℝ) :
    fracRieszHilbertLp n p hp1 hp_top θ =
      (Real.cos (Real.pi * θ / 2) : ℂ) •
        ContinuousLinearMap.id ℂ
          (Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))) +
        (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertLp n p hp1 hp_top := by
  rw [fracRieszHilbertLp_def,
    show (Complex.I * Real.pi * θ / 2 : ℂ) = Complex.I * ((Real.pi * θ / 2 : ℝ) : ℂ) by
      push_cast; ring,
    exp_smul_involution_polar (rieszHilbertLp_comp_self hn p hp1 hp_top) (Real.pi * θ / 2)]; rfl

/-- Polar operator representation of `fracRieszHilbertL2` for $n \ge 1$. -/
theorem fracRieszHilbertL2_eq_polar {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    fracRieszHilbertL2 n θ =
      (Real.cos (Real.pi * θ / 2) : ℂ) •
        ContinuousLinearMap.id ℂ
          (Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) +
        (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertL2 n := by
  rw [← fracRieszHilbertLp_two, fracRieszHilbertLp_eq_polar hn 2 (by norm_num) (by norm_num) θ,
    rieszHilbertLp_two]

/-- Almost-everywhere agreement of `fracRieszHilbertLp` with `fracRieszHilbertFun` on
$L^1 \cap L^2 \cap L^p$ ($n \ge 1$). -/
theorem fracRieszHilbertLp_ae_eq_fracRieszHilbertFun {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (θ : ℝ)
    {Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n} (hΨ₁ : Integrable Ψ)
    (hΨ₂ : MemLp Ψ 2 volume) (hΨp : MemLp Ψ p volume) (hFΨ : Integrable (paperFourier Ψ)) :
    (fracRieszHilbertLp n p hp1 hp_top θ (hΨp.toLp Ψ) :
      EuclideanSpace ℝ (Fin n) → ComplexClifford n) =ᵐ[volume] fracRieszHilbertFun n θ Ψ := by
  rw [fracRieszHilbertLp_eq_polar hn p hp1 hp_top θ, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_apply]
  let c₁ : ℂ := Real.cos (Real.pi * θ / 2)
  let c₂ : ℂ := Complex.I * Real.sin (Real.pi * θ / 2)
  filter_upwards [Lp.coeFn_add (c₁ • hΨp.toLp Ψ)
      (c₂ • rieszHilbertLp n p hp1 hp_top (hΨp.toLp Ψ)), Lp.coeFn_smul c₁ (hΨp.toLp Ψ),
    Lp.coeFn_smul c₂ (rieszHilbertLp n p hp1 hp_top (hΨp.toLp Ψ)), hΨp.coeFn_toLp,
    rieszHilbertLp_ae_eq_rieszHilbertFun p hp1 hp_top hΨ₁ hΨ₂ hΨp hFΨ] with x hx1 hx2 hx3 hx4 hx5
  change (c₁ • hΨp.toLp Ψ + c₂ • rieszHilbertLp n p hp1 hp_top (hΨp.toLp Ψ) :
    Lp (ComplexClifford n) p volume) x = _
  rw [hx1, Pi.add_apply, hx2, hx3, Pi.smul_apply, Pi.smul_apply, hx4, hx5,
    fracRieszHilbertFun_apply]

/-- Continuity of `fracRieszHilbertLp` on Bochner $L^p$ ($1 < p < \infty$). -/
theorem continuous_fracRieszHilbertLp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (θ : ℝ) :
    Continuous (fracRieszHilbertLp n p hp1 hp_top θ) :=
  (fracRieszHilbertLp n p hp1 hp_top θ).continuous

/-- Operator norm bound $\|\exp((i\pi\theta/2)\mathcal{H})\|_{L^p \to L^p} \le
|\cos(\pi\theta/2)| + |\sin(\pi\theta/2)|\,\|\mathcal{H}\|_{L^p \to L^p}$ ($n \ge 1$). -/
theorem norm_fracRieszHilbertLp_le {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (θ : ℝ) :
    ‖fracRieszHilbertLp n p hp1 hp_top θ‖ ≤
      |Real.cos (Real.pi * θ / 2)| +
        |Real.sin (Real.pi * θ / 2)| * ‖rieszHilbertLp n p hp1 hp_top‖ := by
  let E := Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))
  rw [fracRieszHilbertLp_eq_polar hn p hp1 hp_top θ]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ E‖ ≤ 1)
  · rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Fourier multiplier identity on $L^2$ for `fracRieszHilbertL2` ($n \ge 1$). -/
theorem fourier_fracRieszHilbertL2_ae {n : ℕ} (hn : 1 ≤ n) (θ : ℝ)
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ⇑(𝓕 (fracRieszHilbertL2 n θ f) :
      Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) =ᵐ[volume]
      fun ξ ↦ NormedSpace.exp ((Complex.I * Real.pi * θ / 2 : ℂ) • rieszHilbertSymbol n ξ) *
        (𝓕 f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  let c₁ : ℂ := Real.cos (Real.pi * θ / 2)
  let c₂ : ℂ := Complex.I * Real.sin (Real.pi * θ / 2)
  have hF : (𝓕 (fracRieszHilbertL2 n θ f) : Lp (ComplexClifford n) 2 volume) =
      c₁ • 𝓕 f + c₂ • 𝓕 (rieszHilbertL2 n f) := by
    rw [fracRieszHilbertL2_eq_polar hn θ, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_apply]
    change (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) (ComplexClifford n))
      (c₁ • f + c₂ • rieszHilbertL2 n f) = _
    rw [map_add, map_smul, map_smul]; rfl
  rw [hF]
  filter_upwards [Lp.coeFn_add (c₁ • 𝓕 f) (c₂ • 𝓕 (rieszHilbertL2 n f)),
    Lp.coeFn_smul c₁ (𝓕 f), Lp.coeFn_smul c₂ (𝓕 (rieszHilbertL2 n f)),
    fourier_rieszHilbertL2_ae n f,
    Measure.ae_ne (volume : Measure (EuclideanSpace ℝ (Fin n))) 0] with ξ h1 h2 h3 h4 hξ
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, exp_rieszHilbertSymbol n hξ θ,
    add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]

/-- Paper-frequency Fourier multiplier identity on $L^2$ for `fracRieszHilbertL2` ($n \ge 1$). -/
theorem paperFourierL2_fracRieszHilbertL2_ae {n : ℕ} (hn : 1 ≤ n) (θ : ℝ)
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    paperFourierL2 n (fracRieszHilbertL2 n θ f) =ᵐ[volume]
      fun ξ ↦ NormedSpace.exp ((Complex.I * Real.pi * θ / 2 : ℂ) • rieszHilbertSymbol n ξ) *
        paperFourierL2 n f ξ := by
  filter_upwards [ae_comp_inv_two_pi (fourier_fracRieszHilbertL2_ae hn θ f)] with ξ hξ
  rw [paperFourierL2_apply, paperFourierL2_apply, hξ,
    rieszHilbertSymbol_smul n (inv_pos.mpr Real.two_pi_pos) ξ]

/-- Exact $L^2$ isometry $\left\|\exp\left(\frac{i\pi\theta}{2}\mathcal{H}\right)f\right\|_{L^2} =
\|f\|_{L^2}$ for $n \ge 1$. -/
theorem norm_fracRieszHilbertL2_apply {n : ℕ} (hn : 1 ≤ n) (θ : ℝ)
    (f : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖fracRieszHilbertL2 n θ f‖ = ‖f‖ := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  let F₁ : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    𝓕 (fracRieszHilbertL2 n θ f)
  let F₂ : Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) := 𝓕 f
  rw [← Lp.norm_fourier_eq (fracRieszHilbertL2 n θ f), ← Lp.norm_fourier_eq f, Lp.norm_def,
    Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable F₁) (Lp.aestronglyMeasurable F₂) ?_
  filter_upwards [fourier_fracRieszHilbertL2_ae hn θ f,
    Measure.ae_ne (volume : Measure (EuclideanSpace ℝ (Fin n))) 0] with ξ h1 hξ
  rw [show F₁ ξ = _ from h1]
  set U : ComplexClifford n :=
    NormedSpace.exp ((Complex.I * Real.pi * θ / 2 : ℂ) • rieszHilbertSymbol n ξ)
  set v : ComplexClifford n := F₂ ξ
  have hU_unit : dagConj n U * U = 1 := by
    let c : ℂ := Real.cos (Real.pi * θ / 2)
    let s : ℂ := Real.sin (Real.pi * θ / 2)
    have hU : U = c • (1 : ComplexClifford n) + (Complex.I * s) • rieszHilbertSymbol n ξ :=
      exp_rieszHilbertSymbol n hξ θ
    rw [hU, map_add, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, dagConj_one,
      dagConj_rieszHilbertSymbol, show conj c = c from Complex.conj_ofReal _,
      show conj (Complex.I * s) = -(Complex.I * s) by
        rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul],
      neg_smul, ← sub_eq_add_neg, sub_mul, mul_add, mul_add, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, one_mul,
      rieszHilbertSymbol_sq n hξ, show (Complex.I * s) * c = c * (Complex.I * s) by ring,
      show (c * c) • (1 : ComplexClifford n) + (c * (Complex.I * s)) • rieszHilbertSymbol n ξ -
        ((c * (Complex.I * s)) • rieszHilbertSymbol n ξ +
          (Complex.I * s * (Complex.I * s)) • 1) =
        (c * c - (Complex.I * s) * (Complex.I * s)) • 1 by rw [sub_smul]; abel]
    have hsc : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [c, s]; exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * θ / 2)
    rw [show c * c - (Complex.I * s) * (Complex.I * s) = 1 by
      calc c * c - (Complex.I * s) * (Complex.I * s)
        _ = c ^ 2 - (Complex.I * Complex.I) * s ^ 2 := by ring
        _ = c ^ 2 + s ^ 2 := by rw [Complex.I_mul_I]; ring
        _ = 1 := hsc, one_smul]
  have hsq : ‖U * v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_re_scalarPart_dagConj_mul_self, norm_sq_eq_re_scalarPart_dagConj_mul_self,
      dagConj_mul, mul_assoc, ← mul_assoc (dagConj n U), hU_unit, one_mul]
  nlinarith [norm_nonneg (U * v), norm_nonneg v]

/-- Higher-order even Dirac specialization at $\theta = 0$. -/
theorem diracSchwartz_iterate_even_eq_fracLaplacian {n : ℕ} (m : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (x : EuclideanSpace ℝ (Fin n)) :
    ((diracSchwartz n)^[2 * m] Ψ) x =
      fracLaplacianFromL2 (2 * (m : ℝ)) (fracRieszHilbertL2 n 0 (Ψ.toLp 2 volume)) x := by
  have hexp0 : fracRieszHilbertL2 n 0 = ContinuousLinearMap.id ℂ
      (Lp (ComplexClifford n) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
    rw [fracRieszHilbertL2_def, Complex.ofReal_zero, mul_zero, zero_div, zero_smul,
      NormedSpace.exp_zero]; rfl
  rw [hexp0, ContinuousLinearMap.id_apply, diracSchwartz_iterate_even,
    ← fracLaplacianFun_two_mul_nat_schwartz m Ψ x]
  exact (fracLaplacianFromL2_toLp_eq_fracLaplacianFun (2 * (m : ℝ)) Ψ.integrable (Ψ.memLp 2)
    x).symm

/-- Sharp higher-order odd Dirac specialization at $\theta = 1$ ($n \ge 1$). -/
theorem smul_I_diracSchwartz_iterate_odd_eq {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (x : EuclideanSpace ℝ (Fin n)) :
    Complex.I • (((diracSchwartz n)^[2 * m + 1] Ψ) x) =
      -fracLaplacianFromL2 (2 * (m : ℝ) + 1) (fracRieszHilbertL2 n 1 (Ψ.toLp 2 volume)) x := by
  have hpolar : fracRieszHilbertL2 n 1 = Complex.I • rieszHilbertL2 n := by
    ext1 f; rw [fracRieszHilbertL2_eq_polar hn 1, show Real.pi * 1 / 2 = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  rw [hpolar, smul_apply, diracSchwartz_iterate_odd]
  let u : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n) :=
    (-laplacianSchwartz n)^[m] (diracSchwartz n Ψ)
  change Complex.I • u x = _
  rw [← congr_fun (paperFourierInv_paperFourier_schwartz u) x, fracLaplacianFromL2_apply,
    paperFourierInv_apply, paperFourierInv_apply, ← smul_neg,
    smul_comm Complex.I ((2 * Real.pi) ^ (-(n : ℤ)) : ℝ), ← integral_smul, ← integral_neg]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [ae_comp_inv_two_pi (Lp.coeFn_smul Complex.I (𝓕 (rieszHilbertL2 n
      (Ψ.toLp 2 volume)) : Lp (ComplexClifford n) 2 volume)),
    ae_comp_inv_two_pi (fourier_rieszHilbertL2_ae n (Ψ.toLp 2 volume)),
    ae_comp_inv_two_pi (Ψ.integrable.coeFn_fourier_toLp (Ψ.memLp 2))] with ξ h1 h2 h3
  rw [paperFourierL2_apply, show (𝓕 (Complex.I • rieszHilbertL2 n (Ψ.toLp 2 volume)) :
      Lp (ComplexClifford n) 2 volume) = Complex.I • (𝓕 (rieszHilbertL2 n (Ψ.toLp 2 volume)) :
      Lp (ComplexClifford n) 2 volume) from
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) (ComplexClifford n)).map_smul _ _,
    h1, Pi.smul_apply, h2, show Ψ.toLp 2 volume = (Ψ.memLp 2).toLp Ψ from rfl, h3,
    rieszHilbertSymbol_smul n (inv_pos.mpr Real.two_pi_pos) ξ, ← paperFourier_eq_fourier,
    show paperFourier (u : EuclideanSpace ℝ (Fin n) → ComplexClifford n) ξ =
        (‖ξ‖ ^ (2 * m) : ℝ) • ((Complex.I • cliffordVec n ξ) * paperFourier Ψ ξ) by
      dsimp [u]; rw [paperFourier_iterate_neg_laplacianSchwartz, paperFourier_diracSchwartz],
    cliffordVec_I_eq_neg_fracLaplacianSymbol_rieszHilbertSymbol, fracLaplacianSymbol_apply,
    Real.rpow_one, neg_mul, smul_mul_assoc, smul_neg, smul_neg, smul_neg]
  congr 1; by_cases hξ0 : ξ = 0
  · subst hξ0; simp
  · rw [smul_smul (‖ξ‖ ^ (2 * m) : ℝ) ‖ξ‖, show (‖ξ‖ ^ (2 * m) : ℝ) * ‖ξ‖ =
        ‖ξ‖ ^ (2 * (m : ℝ) + 1) by
      rw [show (2 * (m : ℝ) + 1) = ((2 * m : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.rpow_add (norm_pos_iff.mpr hξ0), Real.rpow_natCast, Real.rpow_one],
      smul_comm Complex.I, smul_comm Complex.I]

/-! ### Clifford Spectral Projections $\chi_\pm(\xi)$ -/

/-- Positive Clifford spectral projection $\chi_+(\xi) = \frac{1}{2}(1 + i\xi/|\xi|)$. -/
noncomputable def rieszProjPos (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ComplexClifford n :=
  (2⁻¹ : ℂ) • (1 + (Complex.I * (‖ξ‖⁻¹ : ℂ)) • cliffordVec n ξ)

theorem rieszProjPos_def (n : ℕ) : rieszProjPos n =
    fun ξ ↦ (2⁻¹ : ℂ) • (1 + (Complex.I * (‖ξ‖⁻¹ : ℂ)) • cliffordVec n ξ) := by rfl

@[simp] theorem rieszProjPos_apply (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    rieszProjPos n ξ = (2⁻¹ : ℂ) • (1 + (Complex.I * (‖ξ‖⁻¹ : ℂ)) • cliffordVec n ξ) := by rfl

/-- Negative Clifford spectral projection $\chi_-(\xi) = \frac{1}{2}(1 - i\xi/|\xi|)$. -/
noncomputable def rieszProjNeg (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ComplexClifford n :=
  (2⁻¹ : ℂ) • (1 - (Complex.I * (‖ξ‖⁻¹ : ℂ)) • cliffordVec n ξ)

theorem rieszProjNeg_def (n : ℕ) : rieszProjNeg n =
    fun ξ ↦ (2⁻¹ : ℂ) • (1 - (Complex.I * (‖ξ‖⁻¹ : ℂ)) • cliffordVec n ξ) := by rfl

@[simp] theorem rieszProjNeg_apply (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    rieszProjNeg n ξ = (2⁻¹ : ℂ) • (1 - (Complex.I * (‖ξ‖⁻¹ : ℂ)) • cliffordVec n ξ) := by rfl

theorem rieszProjPos_eq_sub_rieszHilbertSymbol (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    rieszProjPos n ξ = (2⁻¹ : ℂ) • (1 - rieszHilbertSymbol n ξ) := by
  rw [rieszProjPos_apply, rieszHilbertSymbol_apply, neg_mul, neg_smul, sub_neg_eq_add]

theorem rieszProjNeg_eq_add_rieszHilbertSymbol (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    rieszProjNeg n ξ = (2⁻¹ : ℂ) • (1 + rieszHilbertSymbol n ξ) := by
  rw [rieszProjNeg_apply, rieszHilbertSymbol_apply, neg_mul, neg_smul, sub_eq_add_neg]

/-- Completeness $\chi_+(\xi) + \chi_-(\xi) = 1$. -/
theorem rieszProjPos_add_rieszProjNeg (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    rieszProjPos n ξ + rieszProjNeg n ξ = 1 := by
  rw [rieszProjPos_eq_sub_rieszHilbertSymbol, rieszProjNeg_eq_add_rieszHilbertSymbol, ← smul_add,
    sub_add_add_cancel, ← two_smul ℂ (1 : ComplexClifford n), smul_smul]; norm_num

theorem rieszProjNeg_sub_rieszProjPos (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    rieszProjNeg n ξ - rieszProjPos n ξ = rieszHilbertSymbol n ξ := by
  rw [rieszProjNeg_eq_add_rieszHilbertSymbol, rieszProjPos_eq_sub_rieszHilbertSymbol, ← smul_sub,
    add_sub_sub_cancel, ← two_smul ℂ (rieszHilbertSymbol n ξ), smul_smul]; norm_num

/-- Idempotence $\chi_+(\xi)^2 = \chi_+(\xi)$ for $\xi \neq 0$. -/
theorem rieszProjPos_sq (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    rieszProjPos n ξ * rieszProjPos n ξ = rieszProjPos n ξ := by
  rw [rieszProjPos_eq_sub_rieszHilbertSymbol]
  exact (involution_idem_props (rieszHilbertSymbol_sq n hξ)).2.2.1

/-- Idempotence $\chi_-(\xi)^2 = \chi_-(\xi)$ for $\xi \neq 0$. -/
theorem rieszProjNeg_sq (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    rieszProjNeg n ξ * rieszProjNeg n ξ = rieszProjNeg n ξ := by
  rw [rieszProjNeg_eq_add_rieszHilbertSymbol]
  exact (involution_idem_props (rieszHilbertSymbol_sq n hξ)).2.1

/-- Mutual orthogonality $\chi_+(\xi)\,\chi_-(\xi) = 0$ for $\xi \neq 0$. -/
theorem rieszProjPos_mul_rieszProjNeg (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    rieszProjPos n ξ * rieszProjNeg n ξ = 0 := by
  rw [rieszProjPos_eq_sub_rieszHilbertSymbol, rieszProjNeg_eq_add_rieszHilbertSymbol]
  exact (involution_idem_props (rieszHilbertSymbol_sq n hξ)).2.2.2.2

/-- Mutual orthogonality $\chi_-(\xi)\,\chi_+(\xi) = 0$ for $\xi \neq 0$. -/
theorem rieszProjNeg_mul_rieszProjPos (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    rieszProjNeg n ξ * rieszProjPos n ξ = 0 := by
  rw [rieszProjNeg_eq_add_rieszHilbertSymbol, rieszProjPos_eq_sub_rieszHilbertSymbol]
  exact (involution_idem_props (rieszHilbertSymbol_sq n hξ)).2.2.2.1

/-- Power identity $(c_1 \chi_-(\xi) + c_2 \chi_+(\xi))^k = c_1^k \chi_-(\xi) + c_2^k \chi_+(\xi)$
for $\xi \neq 0$. -/
theorem rieszProj_linear_comb_pow (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0)
    (c₁ c₂ : ℂ) (k : ℕ) :
    (c₁ • rieszProjNeg n ξ + c₂ • rieszProjPos n ξ) ^ k =
      (c₁ ^ k) • rieszProjNeg n ξ + (c₂ ^ k) • rieszProjPos n ξ := by
  rw [rieszProjNeg_eq_add_rieszHilbertSymbol, rieszProjPos_eq_sub_rieszHilbertSymbol]
  exact idempotent_linear_comb_pow (rieszHilbertSymbol_sq n hξ) c₁ c₂ k

/-- Exponential identity $\exp(c_1 \chi_-(\xi) + c_2 \chi_+(\xi)) =
e^{c_1}\chi_-(\xi) + e^{c_2}\chi_+(\xi)$ for $\xi \neq 0$. -/
theorem exp_rieszProj_linear_comb (n : ℕ) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0)
    (c₁ c₂ : ℂ) :
    NormedSpace.exp (c₁ • rieszProjNeg n ξ + c₂ • rieszProjPos n ξ) =
      Complex.exp c₁ • rieszProjNeg n ξ + Complex.exp c₂ • rieszProjPos n ξ := by
  rw [rieszProjNeg_eq_add_rieszHilbertSymbol, rieszProjPos_eq_sub_rieszHilbertSymbol]
  exact exp_idempotent_linear_comb (rieszHilbertSymbol_sq n hξ) c₁ c₂

/-- Polar-to-idempotent identity $\cos(\pi\theta/2) + i\sin(\pi\theta/2) h(\xi) =
e^{i\pi\theta/2}\chi_-(\xi) + e^{-i\pi\theta/2}\chi_+(\xi)$. -/
theorem polar_rieszHilbertSymbol_eq_rieszProj (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    (Real.cos (Real.pi * θ / 2) : ℂ) • (1 : ComplexClifford n) +
        (Complex.I * Real.sin (Real.pi * θ / 2)) • rieszHilbertSymbol n ξ =
      Complex.exp (Complex.I * Real.pi * θ / 2) • rieszProjNeg n ξ +
        Complex.exp (-Complex.I * Real.pi * θ / 2) • rieszProjPos n ξ := by
  rw [rieszProjNeg_eq_add_rieszHilbertSymbol, rieszProjPos_eq_sub_rieszHilbertSymbol,
    show (Complex.I * Real.pi * θ / 2 : ℂ) = Complex.I * ((Real.pi * θ / 2 : ℝ) : ℂ) by
      push_cast; ring,
    show (-Complex.I * Real.pi * θ / 2 : ℂ) = -(Complex.I * ((Real.pi * θ / 2 : ℝ) : ℂ)) by
      push_cast; ring]
  exact (euler_idem_comb (1 : ComplexClifford n) (rieszHilbertSymbol n ξ) (Real.pi * θ / 2)).symm

private theorem integrable_exp_smul {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ComplexClifford n} (hg : Integrable g) :
    Integrable (fun ξ ↦ Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)) • g ξ) := by
  refine Integrable.mono' hg.norm ?_ (Eventually.of_forall fun ξ ↦ ?_)
  · exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))).aestronglyMeasurable.smul hg.aestronglyMeasurable
  · rw [norm_smul, Complex.norm_exp, show (Complex.I * (⟪x, ξ⟫_ℝ : ℂ)).re = 0 by simp,
      Real.exp_zero, one_mul]

/-- Pseudo-differential identity $\frac{1}{2}(I + \mathcal{H})\Psi =
\mathcal{F}^{-1}(\chi_-(\xi)\,\mathcal{F}\Psi)$ for continuous integrable functions. -/
theorem rieszProjNeg_paperFourierInv_eq {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n} (hcont : Continuous Ψ) (hΨ : Integrable Ψ)
    (hFΨ : Integrable (paperFourier Ψ)) (x : EuclideanSpace ℝ (Fin n)) :
    (2⁻¹ : ℂ) • (Ψ x + rieszHilbertFun n Ψ x) =
      paperFourierInv (fun ξ ↦ rieszProjNeg n ξ * paperFourier Ψ ξ) x := by
  conv_lhs => rw [← congr_fun (paperFourierInv_paperFourier_eq hcont hΨ hFΨ) x]
  rw [rieszHilbertFun_apply, paperFourierInv_apply, paperFourierInv_apply, paperFourierInv_apply,
    ← smul_add, ← integral_add (integrable_exp_smul x hFΨ)
      (integrable_exp_smul x (integrable_rieszHilbertSymbol_mul hFΨ)), smul_comm (2⁻¹ : ℂ),
    ← integral_smul]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [rieszProjNeg_eq_add_rieszHilbertSymbol, smul_mul_assoc, add_mul, one_mul,
    smul_comm (Complex.exp _), ← smul_add]

/-- Pseudo-differential identity $\frac{1}{2}(I - \mathcal{H})\Psi =
\mathcal{F}^{-1}(\chi_+(\xi)\,\mathcal{F}\Psi)$ for continuous integrable functions. -/
theorem rieszProjPos_paperFourierInv_eq {n : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin n) → ComplexClifford n} (hcont : Continuous Ψ) (hΨ : Integrable Ψ)
    (hFΨ : Integrable (paperFourier Ψ)) (x : EuclideanSpace ℝ (Fin n)) :
    (2⁻¹ : ℂ) • (Ψ x - rieszHilbertFun n Ψ x) =
      paperFourierInv (fun ξ ↦ rieszProjPos n ξ * paperFourier Ψ ξ) x := by
  conv_lhs => rw [← congr_fun (paperFourierInv_paperFourier_eq hcont hΨ hFΨ) x]
  rw [rieszHilbertFun_apply, paperFourierInv_apply, paperFourierInv_apply, paperFourierInv_apply,
    ← smul_sub, ← integral_sub (integrable_exp_smul x hFΨ)
      (integrable_exp_smul x (integrable_rieszHilbertSymbol_mul hFΨ)), smul_comm (2⁻¹ : ℂ),
    ← integral_smul]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [rieszProjPos_eq_sub_rieszHilbertSymbol, smul_mul_assoc, sub_mul, one_mul,
    smul_comm (Complex.exp _), ← smul_sub]

/-- Schwartz identity $\frac{1}{2}(\Psi + \mathcal{H}\Psi) =
\mathcal{F}^{-1}(\chi_-(\xi)\,\mathcal{F}\Psi)$. -/
theorem rieszProjNeg_paperFourierInv_schwartz {n : ℕ}
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (x : EuclideanSpace ℝ (Fin n)) :
    (2⁻¹ : ℂ) • (Ψ x + rieszHilbertFun n Ψ x) =
      paperFourierInv (fun ξ ↦ rieszProjNeg n ξ * paperFourier Ψ ξ) x :=
  rieszProjNeg_paperFourierInv_eq Ψ.continuous Ψ.integrable
    ((coe_paperFourierSchwartz Ψ) ▸ (paperFourierSchwartz (ComplexClifford n) n Ψ).integrable) x

/-- Schwartz identity $\frac{1}{2}(\Psi - \mathcal{H}\Psi) =
\mathcal{F}^{-1}(\chi_+(\xi)\,\mathcal{F}\Psi)$. -/
theorem rieszProjPos_paperFourierInv_schwartz {n : ℕ}
    (Ψ : 𝓢(EuclideanSpace ℝ (Fin n), ComplexClifford n)) (x : EuclideanSpace ℝ (Fin n)) :
    (2⁻¹ : ℂ) • (Ψ x - rieszHilbertFun n Ψ x) =
      paperFourierInv (fun ξ ↦ rieszProjPos n ξ * paperFourier Ψ ξ) x :=
  rieszProjPos_paperFourierInv_eq Ψ.continuous Ψ.integrable
    ((coe_paperFourierSchwartz Ψ) ▸ (paperFourierSchwartz (ComplexClifford n) n Ψ).integrable) x

/-- Bounded spectral projection $\frac{1}{2}(I + \mathcal{H})$ on $L^p$ ($1 < p < \infty$). -/
noncomputable def rieszProjOpPlus (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) :
    Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ
    (Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))) +
    rieszHilbertLp n p hp1 hp_top)

theorem rieszProjOpPlus_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    rieszProjOpPlus n p hp1 hp_top = (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ
      (Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))) +
      rieszHilbertLp n p hp1 hp_top) := by rfl

@[simp] theorem rieszProjOpPlus_apply (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞)
    (f : Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    rieszProjOpPlus n p hp1 hp_top f = (2⁻¹ : ℂ) • (f + rieszHilbertLp n p hp1 hp_top f) := by rfl

/-- Bounded spectral projection $\frac{1}{2}(I - \mathcal{H})$ on $L^p$ ($1 < p < \infty$). -/
noncomputable def rieszProjOpMinus (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) :
    Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ
    (Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))) -
    rieszHilbertLp n p hp1 hp_top)

theorem rieszProjOpMinus_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    rieszProjOpMinus n p hp1 hp_top = (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ
      (Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))) -
      rieszHilbertLp n p hp1 hp_top) := by rfl

@[simp] theorem rieszProjOpMinus_apply (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞)
    (f : Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    rieszProjOpMinus n p hp1 hp_top f = (2⁻¹ : ℂ) • (f - rieszHilbertLp n p hp1 hp_top f) := by rfl

@[simp] theorem rieszProjOpPlus_add_rieszProjOpMinus (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    rieszProjOpPlus n p hp1 hp_top + rieszProjOpMinus n p hp1 hp_top =
      ContinuousLinearMap.id ℂ
        (Lp (ComplexClifford n) p (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
  ext1 f; rw [add_apply, rieszProjOpPlus_apply, rieszProjOpMinus_apply, ← smul_add,
    add_add_sub_cancel, ← two_smul ℂ f, smul_smul, ContinuousLinearMap.id_apply]; norm_num

theorem rieszProjOpPlus_comp_self {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) :
    rieszProjOpPlus n p hp1 hp_top ∘L rieszProjOpPlus n p hp1 hp_top =
      rieszProjOpPlus n p hp1 hp_top := by
  rw [rieszProjOpPlus_def]
  exact (involution_idem_props (rieszHilbertLp_comp_self hn p hp1 hp_top)).2.1

theorem rieszProjOpMinus_comp_self {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) :
    rieszProjOpMinus n p hp1 hp_top ∘L rieszProjOpMinus n p hp1 hp_top =
      rieszProjOpMinus n p hp1 hp_top := by
  rw [rieszProjOpMinus_def]
  exact (involution_idem_props (rieszHilbertLp_comp_self hn p hp1 hp_top)).2.2.1

theorem rieszProjOpPlus_comp_rieszProjOpMinus {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    rieszProjOpPlus n p hp1 hp_top ∘L rieszProjOpMinus n p hp1 hp_top = 0 := by
  rw [rieszProjOpPlus_def, rieszProjOpMinus_def]
  exact (involution_idem_props (rieszHilbertLp_comp_self hn p hp1 hp_top)).2.2.2.1

theorem rieszProjOpMinus_comp_rieszProjOpPlus {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    rieszProjOpMinus n p hp1 hp_top ∘L rieszProjOpPlus n p hp1 hp_top = 0 := by
  rw [rieszProjOpMinus_def, rieszProjOpPlus_def]
  exact (involution_idem_props (rieszHilbertLp_comp_self hn p hp1 hp_top)).2.2.2.2

/-- Spectral decomposition $\exp\left(\frac{i\pi\theta}{2}\mathcal{H}\right) =
e^{i\pi\theta/2}\,\frac{1}{2}(I + \mathcal{H}) + e^{-i\pi\theta/2}\,\frac{1}{2}(I - \mathcal{H})$
on $L^p$ ($n \ge 1$, $1 < p < \infty$). -/
theorem fracRieszHilbertLp_eq_rieszProjOp {n : ℕ} (hn : 1 ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (θ : ℝ) :
    fracRieszHilbertLp n p hp1 hp_top θ =
      Complex.exp (Complex.I * Real.pi * θ / 2) • rieszProjOpPlus n p hp1 hp_top +
        Complex.exp (-Complex.I * Real.pi * θ / 2) • rieszProjOpMinus n p hp1 hp_top := by
  ext1 f; rw [fracRieszHilbertLp_eq_polar hn p hp1 hp_top θ, add_apply, add_apply, smul_apply,
    smul_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply, rieszProjOpPlus_apply,
    rieszProjOpMinus_apply,
    show (Complex.I * Real.pi * θ / 2 : ℂ) = Complex.I * ((Real.pi * θ / 2 : ℝ) : ℂ) by
      push_cast; ring,
    show (-Complex.I * Real.pi * θ / 2 : ℂ) = -(Complex.I * ((Real.pi * θ / 2 : ℝ) : ℂ)) by
      push_cast; ring]
  exact (euler_idem_comb f (rieszHilbertLp n p hp1 hp_top f) (Real.pi * θ / 2)).symm

end Papers.arxiv_2104_01500
