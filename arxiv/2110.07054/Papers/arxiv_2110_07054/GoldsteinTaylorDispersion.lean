module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bruna, M. Burger, A. Esposito, S. M.
   Schulz, "Phase Separation in Systems of Interacting Active Brownian Particles",
   arXiv:2110.07054 (v4), https://arxiv.org/abs/2110.07054. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07054.GoldsteinTaylor
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fourier Dispersion, Symmetric Spectrum, and Instability Containment for 1D Goldstein–Taylor

This module formalizes the exact complex Fourier eigenvalue dispersion relation of the full
linearized crowded Goldstein–Taylor operator `L`, the real spectrum and smooth eigenmodes of its
symmetric part `L^S`, the containment of the full instability region inside the symmetric
instability region (tangent uniquely at `φ = 2 / 3`), and a smooth zero-mean counterexample to the
converse of symmetric-to-full linear stability for *Phase Separation in Systems of Interacting
Active Brownian Particles* (`arXiv:2110.07054v4`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_07054.cderiv`, `Papers.arxiv_2110_07054.gtLinearizedOpC`,
  `Papers.arxiv_2110_07054.gtFourierMatrix`, `Papers.arxiv_2110_07054.gtGrowthFactor`,
  `Papers.arxiv_2110_07054.gtDiscriminant`, `Papers.arxiv_2110_07054.gtDispersionRoot`,
  `Papers.arxiv_2110_07054.gtEigenvaluePlus`, `Papers.arxiv_2110_07054.gtEigenvalueMinus`:
  complex spatial derivative, complexified linearized Goldstein–Taylor generator, `2 × 2` Fourier
  symbol matrix, crowding growth factor `r(φ) = (1 - φ)(2 φ - 1)`, dispersion discriminant, and
  principal dispersion eigenvalue branches `λ_±(n)`.
* `Papers.arxiv_2110_07054.gtLinearizedOpC_fourier_mode`,
  `Papers.arxiv_2110_07054.gtFourierMatrix_charpoly`,
  `Papers.arxiv_2110_07054.gtFourierMatrix_ratio_iff`,
  `Papers.arxiv_2110_07054.gtFourierMatrix_eigenvalue_iff`: action on Fourier modes,
  characteristic determinant factorization, eigenvector amplitude-ratio equations, and exact
  complex Fourier spectrum of `gtLinearizedOp`.
* `Papers.arxiv_2110_07054.gtGrowthFactor_properties`,
  `Papers.arxiv_2110_07054.gtEigenvalueMinus_re_neg`,
  `Papers.arxiv_2110_07054.gtEigenvalue_re_neg_of_le_one_half`,
  `Papers.arxiv_2110_07054.gtEigenvaluePlus_re_pos_iff`,
  `Papers.arxiv_2110_07054.gtCriticalPeSq`,
  `Papers.arxiv_2110_07054.gtCriticalPeSq_minimizers`: sign and maximum `r(3 / 4) = 1 / 8` of
  `gtGrowthFactor`, unconditional stability for `φ ≤ 1 / 2`, exact linear instability threshold
  for `φ ∈ (1 / 2, 1)`, and optimality of mode `n = 1` and volume fraction `φ = 3 / 4`.
* `Papers.arxiv_2110_07054.gtSymEigenvaluePlus`,
  `Papers.arxiv_2110_07054.gtSymEigenvalueMinus`,
  `Papers.arxiv_2110_07054.gtSymEigenmodePlus`,
  `Papers.arxiv_2110_07054.gtSymEigenmodeMinus`,
  `Papers.arxiv_2110_07054.gtSymmetricOp_eigenmodes`,
  `Papers.arxiv_2110_07054.gtSymEigenvaluePlus_pos_iff`,
  `Papers.arxiv_2110_07054.gtSymEigenvaluePlus_pos_of_gtEigenvaluePlus_re_pos`,
  `Papers.arxiv_2110_07054.gtSymCriticalPe`, `Papers.arxiv_2110_07054.gtFullCriticalPe`,
  `Papers.arxiv_2110_07054.gtSymCriticalPe_le_and_eq_iff`,
  `Papers.arxiv_2110_07054.exists_gtSymmetricOp_unstable_and_gtLinearizedOp_stable`: real
  eigenvalues and smooth eigenmodes of `L^S`, instability-region containment and unique tangency
  at `φ = 2 / 3`, and explicit smooth zero-mean counterexample to the converse of
  symmetric-to-full linear stability.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`):
  `\label{rem:antisymmetric}` (lines 576–582), `\label{sec:1dinstability}` (lines 1028–1090),
  `\label{eig_1dsym}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology
open scoped ContDiff Matrix

/-! ### Complex Extension and Exact Fourier Eigenvalue Analysis of `L` -/

/-- Complex spatial derivative `∂_x h = ∂_x(Re h) + i ∂_x(Im h)` on `UnitAddCircle`. -/
def cderiv (h : UnitAddCircle → ℂ) (x : UnitAddCircle) : ℂ :=
  (addCircleDeriv (fun y ↦ (h y).re) x : ℂ) +
    Complex.I * (addCircleDeriv (fun y ↦ (h y).im) x : ℂ)

theorem cderiv_def (h : UnitAddCircle → ℂ) :
    cderiv h = fun x ↦ (addCircleDeriv (fun y ↦ (h y).re) x : ℂ) +
      Complex.I * (addCircleDeriv (fun y ↦ (h y).im) x : ℂ) := by
  rfl

@[simp, grind =]
theorem cderiv_apply (h : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    cderiv h x = (addCircleDeriv (fun y ↦ (h y).re) x : ℂ) +
      Complex.I * (addCircleDeriv (fun y ↦ (h y).im) x : ℂ) := by
  rfl

/-- Compatibility of `cderiv` with `addCircleDeriv` on real-valued functions. -/
theorem cderiv_ofReal (u : UnitAddCircle → ℝ) (x : UnitAddCircle) :
    cderiv (fun y ↦ (u y : ℂ)) x = (addCircleDeriv u x : ℂ) := by
  simp [cderiv_apply]

private lemma fourier_unit_coe_re_im (n : ℤ) (s : ℝ) :
    (fourier (T := (1 : ℝ)) n (s : UnitAddCircle)).re = Real.cos (2 * Real.pi * n * s) ∧
      (fourier (T := (1 : ℝ)) n (s : UnitAddCircle)).im = Real.sin (2 * Real.pi * n * s) := by
  have h := fourier_coe_apply (T := (1 : ℝ)) (n := n) (x := s)
  have hexp : fourier (T := (1 : ℝ)) n (s : UnitAddCircle) =
      Complex.exp (((2 * Real.pi * n * s : ℝ) : ℂ) * Complex.I) := by
    rw [h]; congr 1; push_cast; ring
  rw [hexp]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

private lemma isSmoothCircle_fourier_re (m : WithTop ℕ∞) (n : ℤ) :
    IsSmoothCircle m (fun x : UnitAddCircle ↦ (fourier n x).re) := by
  rw [isSmoothCircle_iff]
  have heq : (fun s : ℝ ↦ (fourier (T := (1 : ℝ)) n (s : UnitAddCircle)).re) =
      fun s : ℝ ↦ Real.cos (2 * Real.pi * n * s) :=
    funext fun s ↦ (fourier_unit_coe_re_im n s).1
  rw [heq]
  exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private lemma isSmoothCircle_fourier_im (m : WithTop ℕ∞) (n : ℤ) :
    IsSmoothCircle m (fun x : UnitAddCircle ↦ (fourier n x).im) := by
  rw [isSmoothCircle_iff]
  have heq : (fun s : ℝ ↦ (fourier (T := (1 : ℝ)) n (s : UnitAddCircle)).im) =
      fun s : ℝ ↦ Real.sin (2 * Real.pi * n * s) :=
    funext fun s ↦ (fourier_unit_coe_re_im n s).2
  rw [heq]
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private lemma addCircleDeriv_fourier_re (n : ℤ) (x : UnitAddCircle) :
    addCircleDeriv (fun y : UnitAddCircle ↦ (fourier n y).re) x =
      -(2 * Real.pi * n) * (fourier n x).im := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [addCircleDeriv_coe, (fourier_unit_coe_re_im n s).2]
  have heq : (fun r : ℝ ↦ (fourier (T := (1 : ℝ)) n (r : UnitAddCircle)).re) =
      fun r : ℝ ↦ Real.cos ((2 * Real.pi * n) * r) :=
    funext fun r ↦ (fourier_unit_coe_re_im n r).1
  rw [heq]
  exact ((Real.hasDerivAt_cos ((2 * Real.pi * n) * s)).comp s
    ((hasDerivAt_id s).const_mul (2 * Real.pi * n)) |>.congr_deriv (by ring)).deriv

private lemma addCircleDeriv_fourier_im (n : ℤ) (x : UnitAddCircle) :
    addCircleDeriv (fun y : UnitAddCircle ↦ (fourier n y).im) x =
      (2 * Real.pi * n) * (fourier n x).re := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [addCircleDeriv_coe, (fourier_unit_coe_re_im n s).1]
  have heq : (fun r : ℝ ↦ (fourier (T := (1 : ℝ)) n (r : UnitAddCircle)).im) =
      fun r : ℝ ↦ Real.sin ((2 * Real.pi * n) * r) :=
    funext fun r ↦ (fourier_unit_coe_re_im n r).2
  rw [heq]
  exact ((Real.hasDerivAt_sin ((2 * Real.pi * n) * s)).comp s
    ((hasDerivAt_id s).const_mul (2 * Real.pi * n)) |>.congr_deriv (by ring)).deriv

/-- Exact action of `cderiv` on Fourier characters `fourier n` on `UnitAddCircle`. -/
theorem cderiv_fourier (n : ℤ) (x : UnitAddCircle) :
    cderiv (fun y : UnitAddCircle ↦ fourier n y) x =
      (2 * Real.pi * Complex.I * n) * fourier n x := by
  rw [cderiv_apply, addCircleDeriv_fourier_re, addCircleDeriv_fourier_im]
  have hz := Complex.re_add_im (fourier n x)
  calc ((-(2 * Real.pi * (n : ℝ)) * (fourier n x).im : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * (n : ℝ) * (fourier n x).re : ℝ) : ℂ)
      = (2 * Real.pi * Complex.I * n) *
          (((fourier n x).re : ℂ) + ((fourier n x).im : ℂ) * Complex.I) := by
          push_cast; ring_nf; rw [Complex.I_sq]; ring
    _ = (2 * Real.pi * Complex.I * n) * fourier n x := by rw [hz]

private lemma cderiv_const_mul_fourier (α : ℂ) (n : ℤ) (x : UnitAddCircle) :
    cderiv (fun y : UnitAddCircle ↦ α * fourier n y) x =
      α * ((2 * Real.pi * Complex.I * n) * fourier n x) := by
  have hre_sm := isSmoothCircle_fourier_re 1 n
  have him_sm := isSmoothCircle_fourier_im 1 n
  have hre : (fun y : UnitAddCircle ↦ (α * fourier n y).re) =
      fun y ↦ α.re * (fourier n y).re - α.im * (fourier n y).im :=
    funext fun y ↦ Complex.mul_re α (fourier n y)
  have him : (fun y : UnitAddCircle ↦ (α * fourier n y).im) =
      fun y ↦ α.re * (fourier n y).im + α.im * (fourier n y).re :=
    funext fun y ↦ Complex.mul_im α (fourier n y)
  rw [cderiv_apply, hre, him,
    addCircleDeriv_sub_eq (hre_sm.const_mul α.re) (him_sm.const_mul α.im),
    addCircleDeriv_add_eq (him_sm.const_mul α.re) (hre_sm.const_mul α.im),
    addCircleDeriv_const_mul_eq, addCircleDeriv_const_mul_eq,
    addCircleDeriv_const_mul_eq, addCircleDeriv_const_mul_eq,
    addCircleDeriv_fourier_re, addCircleDeriv_fourier_im]
  have ha := Complex.re_add_im α
  have hz := Complex.re_add_im (fourier n x)
  calc (((α.re * (-(2 * Real.pi * (n : ℝ)) * (fourier n x).im) -
          α.im * (2 * Real.pi * (n : ℝ) * (fourier n x).re)) : ℝ) : ℂ) +
        Complex.I * (((α.re * (2 * Real.pi * (n : ℝ) * (fourier n x).re) +
          α.im * (-(2 * Real.pi * (n : ℝ)) * (fourier n x).im)) : ℝ) : ℂ)
      = ((α.re : ℂ) + (α.im : ℂ) * Complex.I) * ((2 * Real.pi * Complex.I * n) *
          (((fourier n x).re : ℂ) + ((fourier n x).im : ℂ) * Complex.I)) := by
          push_cast
          ring_nf
          rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
          ring
    _ = α * ((2 * Real.pi * Complex.I * n) * fourier n x) := by rw [ha, hz]

private lemma cderiv_two_const_mul_fourier (α : ℂ) (n : ℤ) (x : UnitAddCircle) :
    cderiv (cderiv (fun y : UnitAddCircle ↦ α * fourier n y)) x =
      -((2 * Real.pi * n : ℂ) ^ 2) * (α * fourier n x) := by
  have h1 : cderiv (fun y : UnitAddCircle ↦ α * fourier n y) =
      fun y ↦ (α * (2 * Real.pi * Complex.I * n)) * fourier n y :=
    funext fun y ↦ by rw [cderiv_const_mul_fourier]; ring
  rw [h1, cderiv_const_mul_fourier]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Complex extension of `gtLinearizedOp φ Pe` acting on pairs `(UnitAddCircle → ℂ)²`. -/
def gtLinearizedOpC (φ Pe : ℝ)
    (f : (UnitAddCircle → ℂ) × (UnitAddCircle → ℂ)) :
    (UnitAddCircle → ℂ) × (UnitAddCircle → ℂ) :=
  (fun x ↦ cderiv (cderiv f.1) x - (f.1 x - f.2 x) -
      (Pe : ℂ) * cderiv (fun y ↦ (1 - φ : ℂ) * f.1 y - (φ / 2 : ℂ) * (f.1 y + f.2 y)) x,
   fun x ↦ cderiv (cderiv f.2) x + (f.1 x - f.2 x) -
      (Pe : ℂ) * cderiv (fun y ↦ -(1 - φ : ℂ) * f.2 y + (φ / 2 : ℂ) * (f.1 y + f.2 y)) x)

theorem gtLinearizedOpC_def (φ Pe : ℝ)
    (f : (UnitAddCircle → ℂ) × (UnitAddCircle → ℂ)) :
    gtLinearizedOpC φ Pe f =
      (fun x ↦ cderiv (cderiv f.1) x - (f.1 x - f.2 x) -
          (Pe : ℂ) * cderiv (fun y ↦ (1 - φ : ℂ) * f.1 y - (φ / 2 : ℂ) * (f.1 y + f.2 y)) x,
       fun x ↦ cderiv (cderiv f.2) x + (f.1 x - f.2 x) -
          (Pe : ℂ) * cderiv (fun y ↦ -(1 - φ : ℂ) * f.2 y + (φ / 2 : ℂ) * (f.1 y + f.2 y)) x) := by
  rfl

@[simp, grind =]
theorem gtLinearizedOpC_fst (φ Pe : ℝ) (f : (UnitAddCircle → ℂ) × (UnitAddCircle → ℂ))
    (x : UnitAddCircle) :
    (gtLinearizedOpC φ Pe f).1 x =
      cderiv (cderiv f.1) x - (f.1 x - f.2 x) -
        (Pe : ℂ) * cderiv (fun y ↦ (1 - φ : ℂ) * f.1 y - (φ / 2 : ℂ) * (f.1 y + f.2 y)) x := by
  rfl

@[simp, grind =]
theorem gtLinearizedOpC_snd (φ Pe : ℝ) (f : (UnitAddCircle → ℂ) × (UnitAddCircle → ℂ))
    (x : UnitAddCircle) :
    (gtLinearizedOpC φ Pe f).2 x =
      cderiv (cderiv f.2) x + (f.1 x - f.2 x) -
        (Pe : ℂ) * cderiv (fun y ↦ -(1 - φ : ℂ) * f.2 y + (φ / 2 : ℂ) * (f.1 y + f.2 y)) x := by
  rfl

/-- `gtLinearizedOpC` agrees with `gtLinearizedOp` on real-valued density pairs. -/
theorem gtLinearizedOpC_ofReal (φ Pe : ℝ)
    (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) :
    gtLinearizedOpC φ Pe (fun x ↦ (f.1 x : ℂ), fun x ↦ (f.2 x : ℂ)) =
      (fun x ↦ ((gtLinearizedOp φ Pe f).1 x : ℂ),
       fun x ↦ ((gtLinearizedOp φ Pe f).2 x : ℂ)) := by
  have hd1 : ∀ u : UnitAddCircle → ℝ, cderiv (fun y ↦ (u y : ℂ)) =
      fun y ↦ (addCircleDeriv u y : ℂ) := fun u ↦ funext (cderiv_ofReal u)
  ext x
  · dsimp only
    rw [gtLinearizedOpC_fst, gtLinearizedOp_fst, hd1, hd1]
    have hrew : (fun y : UnitAddCircle ↦
          (1 - (φ : ℂ)) * (f.1 y : ℂ) - ((φ : ℂ) / 2) * ((f.1 y : ℂ) + (f.2 y : ℂ))) =
        fun y ↦ (((1 - φ) * f.1 y - (φ / 2) * gtDensity f.1 f.2 y : ℝ) : ℂ) :=
      funext fun y ↦ by simp [gtDensity_apply]
    rw [hrew, cderiv_ofReal]
    simp [gtPolarisation_apply]
  · dsimp only
    rw [gtLinearizedOpC_snd, gtLinearizedOp_snd, hd1, hd1]
    have hrew : (fun y : UnitAddCircle ↦
          -(1 - (φ : ℂ)) * (f.2 y : ℂ) + ((φ : ℂ) / 2) * ((f.1 y : ℂ) + (f.2 y : ℂ))) =
        fun y ↦ ((-(1 - φ) * f.2 y + (φ / 2) * gtDensity f.1 f.2 y : ℝ) : ℂ) :=
      funext fun y ↦ by simp [gtDensity_apply]
    rw [hrew, cderiv_ofReal]
    simp [gtPolarisation_apply]

/-- Exact `2 × 2` complex Fourier symbol matrix of `gtLinearizedOp φ Pe` at integer mode `n`. -/
def gtFourierMatrix (φ Pe : ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(2 * Real.pi * n : ℂ) ^ 2 - 1 - (Pe : ℂ) * (Complex.I * 2 * Real.pi * n) * (1 - 3 * φ / 2),
      1 + (Pe : ℂ) * (Complex.I * 2 * Real.pi * n) * (φ / 2);
     1 - (Pe : ℂ) * (Complex.I * 2 * Real.pi * n) * (φ / 2),
      -(2 * Real.pi * n : ℂ) ^ 2 - 1 - (Pe : ℂ) * (Complex.I * 2 * Real.pi * n) * (3 * φ / 2 - 1)]

theorem gtFourierMatrix_def (φ Pe : ℝ) (n : ℤ) :
    gtFourierMatrix φ Pe n =
      !![-(2 * Real.pi * n : ℂ) ^ 2 - 1 -
          (Pe : ℂ) * (Complex.I * 2 * Real.pi * n) * (1 - 3 * φ / 2),
          1 + (Pe : ℂ) * (Complex.I * 2 * Real.pi * n) * (φ / 2);
         1 - (Pe : ℂ) * (Complex.I * 2 * Real.pi * n) * (φ / 2),
          -(2 * Real.pi * n : ℂ) ^ 2 - 1 -
          (Pe : ℂ) * (Complex.I * 2 * Real.pi * n) * (3 * φ / 2 - 1)] := by
  rfl

/-- On every Fourier mode `(α e^{i 2π n x}, β e^{i 2π n x})`, `gtLinearizedOpC φ Pe` acts via
matrix-vector multiplication by `gtFourierMatrix φ Pe n`. -/
theorem gtLinearizedOpC_fourier_mode (φ Pe : ℝ) (n : ℤ) (α β : ℂ) (x : UnitAddCircle) :
    (gtLinearizedOpC φ Pe (fun y ↦ α * fourier n y, fun y ↦ β * fourier n y)).1 x =
      ((gtFourierMatrix φ Pe n *ᵥ ![α, β]) 0) * fourier n x ∧
    (gtLinearizedOpC φ Pe (fun y ↦ α * fourier n y, fun y ↦ β * fourier n y)).2 x =
      ((gtFourierMatrix φ Pe n *ᵥ ![α, β]) 1) * fourier n x := by
  refine ⟨?_, ?_⟩
  · have hlin : (fun y : UnitAddCircle ↦ (1 - (φ : ℂ)) * (α * fourier n y) -
          ((φ : ℂ) / 2) * (α * fourier n y + β * fourier n y)) =
        fun y ↦ ((1 - 3 * (φ : ℂ) / 2) * α - ((φ : ℂ) / 2) * β) * fourier n y :=
      funext fun y ↦ by ring
    rw [gtLinearizedOpC_fst, cderiv_two_const_mul_fourier, hlin, cderiv_const_mul_fourier]
    simp [gtFourierMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · have hlin : (fun y : UnitAddCircle ↦ -(1 - (φ : ℂ)) * (β * fourier n y) +
          ((φ : ℂ) / 2) * (α * fourier n y + β * fourier n y)) =
        fun y ↦ ((3 * (φ : ℂ) / 2 - 1) * β + ((φ : ℂ) / 2) * α) * fourier n y :=
      funext fun y ↦ by ring
    rw [gtLinearizedOpC_snd, cderiv_two_const_mul_fourier, hlin, cderiv_const_mul_fourier]
    simp [gtFourierMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Crowding growth factor `r(φ) = (1 - φ)(2 φ - 1)` governing 1D linear instability. -/
def gtGrowthFactor (φ : ℝ) : ℝ :=
  (1 - φ) * (2 * φ - 1)

theorem gtGrowthFactor_def : gtGrowthFactor = fun φ ↦ (1 - φ) * (2 * φ - 1) := by rfl

@[simp, grind =]
theorem gtGrowthFactor_apply (φ : ℝ) : gtGrowthFactor φ = (1 - φ) * (2 * φ - 1) := by rfl

/-- Real discriminant `1 + (2 π n Pe)² r(φ)` of the 1D Fourier dispersion relation. -/
def gtDiscriminant (φ Pe : ℝ) (n : ℤ) : ℝ :=
  1 + (2 * Real.pi * n * Pe) ^ 2 * gtGrowthFactor φ

theorem gtDiscriminant_def (φ Pe : ℝ) :
    gtDiscriminant φ Pe = fun n : ℤ ↦ 1 + (2 * Real.pi * n * Pe) ^ 2 * gtGrowthFactor φ := by
  rfl

@[simp, grind =]
theorem gtDiscriminant_apply (φ Pe : ℝ) (n : ℤ) :
    gtDiscriminant φ Pe n = 1 + (2 * Real.pi * n * Pe) ^ 2 * gtGrowthFactor φ := by
  rfl

/-- Principal complex square root of `gtDiscriminant φ Pe n` with explicit real and imaginary
parts. -/
def gtDispersionRoot (φ Pe : ℝ) (n : ℤ) : ℂ :=
  if 0 ≤ gtDiscriminant φ Pe n then
    (Real.sqrt (gtDiscriminant φ Pe n) : ℂ)
  else
    Complex.I * (Real.sqrt (-gtDiscriminant φ Pe n) : ℂ)

theorem gtDispersionRoot_def (φ Pe : ℝ) :
    gtDispersionRoot φ Pe = fun n : ℤ ↦
      if 0 ≤ gtDiscriminant φ Pe n then
        (Real.sqrt (gtDiscriminant φ Pe n) : ℂ)
      else
        Complex.I * (Real.sqrt (-gtDiscriminant φ Pe n) : ℂ) := by
  rfl

@[simp, grind =]
theorem gtDispersionRoot_apply (φ Pe : ℝ) (n : ℤ) :
    gtDispersionRoot φ Pe n =
      if 0 ≤ gtDiscriminant φ Pe n then
        (Real.sqrt (gtDiscriminant φ Pe n) : ℂ)
      else
        Complex.I * (Real.sqrt (-gtDiscriminant φ Pe n) : ℂ) := by
  rfl

/-- Squaring `gtDispersionRoot φ Pe n` recovers `gtDiscriminant φ Pe n` in `ℂ`. -/
theorem gtDispersionRoot_sq (φ Pe : ℝ) (n : ℤ) :
    gtDispersionRoot φ Pe n ^ 2 = (gtDiscriminant φ Pe n : ℂ) := by
  rw [gtDispersionRoot_apply]
  split_ifs with hD
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hD]
  · have hneg : 0 ≤ -gtDiscriminant φ Pe n := by linarith
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hneg]
    push_cast; ring

/-- Leading dispersion branch `λ_+(n) = -1 - (2 π n)² + √(1 + (2 π n Pe)² r(φ))`. -/
def gtEigenvaluePlus (φ Pe : ℝ) (n : ℤ) : ℂ :=
  -(1 : ℂ) - (2 * Real.pi * n : ℂ) ^ 2 + gtDispersionRoot φ Pe n

theorem gtEigenvaluePlus_def (φ Pe : ℝ) :
    gtEigenvaluePlus φ Pe =
      fun n : ℤ ↦ -(1 : ℂ) - (2 * Real.pi * n : ℂ) ^ 2 + gtDispersionRoot φ Pe n := by
  rfl

@[simp, grind =]
theorem gtEigenvaluePlus_apply (φ Pe : ℝ) (n : ℤ) :
    gtEigenvaluePlus φ Pe n =
      -(1 : ℂ) - (2 * Real.pi * n : ℂ) ^ 2 + gtDispersionRoot φ Pe n := by
  rfl

/-- Subleading dispersion branch `λ_-(n) = -1 - (2 π n)² - √(1 + (2 π n Pe)² r(φ))`. -/
def gtEigenvalueMinus (φ Pe : ℝ) (n : ℤ) : ℂ :=
  -(1 : ℂ) - (2 * Real.pi * n : ℂ) ^ 2 - gtDispersionRoot φ Pe n

theorem gtEigenvalueMinus_def (φ Pe : ℝ) :
    gtEigenvalueMinus φ Pe =
      fun n : ℤ ↦ -(1 : ℂ) - (2 * Real.pi * n : ℂ) ^ 2 - gtDispersionRoot φ Pe n := by
  rfl

@[simp, grind =]
theorem gtEigenvalueMinus_apply (φ Pe : ℝ) (n : ℤ) :
    gtEigenvalueMinus φ Pe n =
      -(1 : ℂ) - (2 * Real.pi * n : ℂ) ^ 2 - gtDispersionRoot φ Pe n := by
  rfl

/-- Characteristic determinant factorization of `gtFourierMatrix φ Pe n`. -/
theorem gtFourierMatrix_charpoly (φ Pe : ℝ) (n : ℤ) (μ : ℂ) :
    (gtFourierMatrix φ Pe n - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (μ - gtEigenvaluePlus φ Pe n) * (μ - gtEigenvalueMinus φ Pe n) := by
  have hdet : (gtFourierMatrix φ Pe n - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (μ + 1 + (2 * Real.pi * n : ℂ) ^ 2) ^ 2 - (gtDiscriminant φ Pe n : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [gtFourierMatrix, gtDiscriminant_apply, gtGrowthFactor_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    simp only [↓reduceIte, Fin.zero_eq_one_iff, Fin.reduceEq, mul_one, mul_zero, sub_zero]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hdet, ← gtDispersionRoot_sq φ Pe n, gtEigenvaluePlus_apply, gtEigenvalueMinus_apply]
  ring

private lemma gtFourierMatrix_zero_one_ne_zero (φ Pe : ℝ) (n : ℤ) :
    gtFourierMatrix φ Pe n 0 1 ≠ 0 := by
  intro h
  have hre : (gtFourierMatrix φ Pe n 0 1).re = 1 := by
    simp [gtFourierMatrix, mul_comm Complex.I]
  rw [h] at hre
  norm_num at hre

/-- Amplitude-ratio equivalence: every nonzero eigenvector `(α, β)` of `gtFourierMatrix φ Pe n`
has `α ≠ 0`, and its ratio `γ = β / α` solves the coupled dispersion ratio equations. -/
theorem gtFourierMatrix_ratio_iff (φ Pe : ℝ) (n : ℤ) (μ : ℂ) {α β : ℂ}
    (hne : ![α, β] ≠ 0) :
    gtFourierMatrix φ Pe n *ᵥ ![α, β] = μ • ![α, β] ↔
      α ≠ 0 ∧
        μ = -(2 * Real.pi * n : ℂ) ^ 2 - 1 + (β / α) -
          2 * Real.pi * n * Pe * Complex.I * (1 - 3 * φ / 2 - (φ / 2) * (β / α)) ∧
        μ * (β / α) = -(β / α) * (2 * Real.pi * n : ℂ) ^ 2 + 1 - (β / α) -
          2 * Real.pi * n * Pe * Complex.I * ((3 * φ / 2 - 1) * (β / α) + φ / 2) := by
  constructor
  · intro heig
    have h0 := congrFun heig 0
    have h1 := congrFun heig 1
    have hα : α ≠ 0 := by
      intro hα0
      subst hα0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_zero,
        zero_add] at h0
      have hβ0 : β = 0 := (mul_eq_zero.mp h0).resolve_left (gtFourierMatrix_zero_one_ne_zero φ Pe n)
      subst hβ0
      apply hne
      ext i; fin_cases i <;> rfl
    refine ⟨hα, ?_, ?_⟩
    · simp only [gtFourierMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul] at h0
      apply mul_right_cancel₀ hα
      calc μ * α = (μ • ![α, β]) 0 := by simp
        _ = _ := h0.symm
        _ = _ := by field_simp [hα]; ring
    · simp only [gtFourierMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul] at h1
      apply mul_right_cancel₀ hα
      calc (μ * (β / α)) * α = μ * β := by field_simp [hα]
        _ = _ := h1.symm
        _ = _ := by field_simp [hα]; ring
  · rintro ⟨hα, hμ0, hμ1⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, gtFourierMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul]
      have := congrArg (· * α) hμ0
      linear_combination - (by field_simp [hα]; ring :
        (-(2 * Real.pi * n : ℂ) ^ 2 - 1 + β / α -
          2 * Real.pi * n * Pe * Complex.I * (1 - 3 * φ / 2 - φ / 2 * (β / α))) * α =
        (-(2 * Real.pi * n : ℂ) ^ 2 - 1 -
            Pe * (Complex.I * 2 * Real.pi * n) * (1 - 3 * φ / 2)) * α +
          (1 + Pe * (Complex.I * 2 * Real.pi * n) * (φ / 2)) * β) - this
    · simp only [Fin.mk_one, gtFourierMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul]
      have := congrArg (· * α) hμ1
      linear_combination - (by field_simp [hα]; ring :
        (-(β / α) * (2 * Real.pi * n : ℂ) ^ 2 + 1 - β / α -
          2 * Real.pi * n * Pe * Complex.I * ((3 * φ / 2 - 1) * (β / α) + φ / 2)) * α =
        (1 - Pe * (Complex.I * 2 * Real.pi * n) * (φ / 2)) * α +
          (-(2 * Real.pi * n : ℂ) ^ 2 - 1 - Pe * (Complex.I * 2 * Real.pi * n) * (3 * φ / 2 - 1)) *
            β) + (by field_simp [hα] : (μ * (β / α)) * α = μ * β) - this +
        (by ring : (0 : ℂ) = 0)

/-- Exact Fourier eigenvalue theorem: `μ ∈ ℂ` is an eigenvalue of `gtFourierMatrix φ Pe n` if and
only if `det (gtFourierMatrix φ Pe n - μ • 1) = 0`, if and only if `μ = gtEigenvaluePlus φ Pe n`
or `μ = gtEigenvalueMinus φ Pe n`. -/
theorem gtFourierMatrix_eigenvalue_iff (φ Pe : ℝ) (n : ℤ) (μ : ℂ) :
    ((∃ v : Fin 2 → ℂ, v ≠ 0 ∧ gtFourierMatrix φ Pe n *ᵥ v = μ • v) ↔
      (gtFourierMatrix φ Pe n - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) ∧
    ((∃ v : Fin 2 → ℂ, v ≠ 0 ∧ gtFourierMatrix φ Pe n *ᵥ v = μ • v) ↔
      μ = gtEigenvaluePlus φ Pe n ∨ μ = gtEigenvalueMinus φ Pe n) := by
  set M := gtFourierMatrix φ Pe n
  have hdet_iff : (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v) ↔
      (M - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    constructor
    · rintro ⟨v, hv, heig⟩
      have h0 := congrFun heig 0
      have h1 := congrFun heig 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h0 h1
      have hv0 : v 0 ≠ 0 := by
        intro hz
        rw [hz, mul_zero, mul_zero, zero_add] at h0
        have hv1 : v 1 = 0 :=
          (mul_eq_zero.mp h0).resolve_left (gtFourierMatrix_zero_one_ne_zero φ Pe n)
        apply hv
        ext i; fin_cases i
        · exact hz
        · exact hv1
      have hmul : (M - μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det * v 0 = 0 := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero]
        linear_combination (M 1 1 - μ) * h0 - M 0 1 * h1
      exact (mul_eq_zero.mp hmul).resolve_right hv0
    · intro hdet
      refine ⟨![M 0 1, μ - M 0 0], ?_, ?_⟩
      · intro hz
        exact gtFourierMatrix_zero_one_ne_zero φ Pe n (congrFun hz 0)
      · rw [Matrix.det_fin_two] at hdet
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, sub_zero] at hdet
        ext i
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
            smul_eq_mul]
        · ring
        · linear_combination -hdet
  refine ⟨hdet_iff, hdet_iff.trans ?_⟩
  rw [gtFourierMatrix_charpoly, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ### Stability and Instability Thresholds of the Full Linearized Operator -/

/-- Sign, roots, and unique global maximum `r(3 / 4) = 1 / 8` of `gtGrowthFactor`. -/
theorem gtGrowthFactor_properties :
    (∀ φ : ℝ, φ < 1 / 2 → gtGrowthFactor φ < 0) ∧
      gtGrowthFactor (1 / 2) = 0 ∧
      (∀ φ : ℝ, φ ∈ Ioo (1 / 2 : ℝ) 1 → 0 < gtGrowthFactor φ) ∧
      gtGrowthFactor (3 / 4) = 1 / 8 ∧
      (∀ φ : ℝ, gtGrowthFactor φ ≤ 1 / 8) ∧
      (∀ φ : ℝ, gtGrowthFactor φ = 1 / 8 ↔ φ = 3 / 4) := by
  refine ⟨fun φ hφ ↦ ?_, by norm_num [gtGrowthFactor_apply], fun φ hφ ↦ ?_,
    by norm_num [gtGrowthFactor_apply], fun φ ↦ ?_, fun φ ↦ ?_⟩
  · rw [gtGrowthFactor_apply]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rw [gtGrowthFactor_apply]
    exact mul_pos (by linarith [hφ.2]) (by linarith [hφ.1])
  · rw [gtGrowthFactor_apply]
    nlinarith [sq_nonneg (φ - 3 / 4)]
  · rw [gtGrowthFactor_apply]
    constructor
    · intro h
      have hsq : (φ - 3 / 4) ^ 2 = 0 := by nlinarith
      linarith [sq_eq_zero_iff.mp hsq]
    · rintro rfl; norm_num

private lemma gtDispersionRoot_re_nonneg (φ Pe : ℝ) (n : ℤ) :
    0 ≤ (gtDispersionRoot φ Pe n).re := by
  rw [gtDispersionRoot_apply]
  split_ifs with hD
  · simp
  · simp

/-- The subleading branch `gtEigenvalueMinus` has strictly negative real part (`≤ -1 < 0`) for
all parameters `φ, Pe` and all integer modes `n`. -/
theorem gtEigenvalueMinus_re_neg (φ Pe : ℝ) (n : ℤ) :
    (gtEigenvalueMinus φ Pe n).re ≤ -1 - (2 * Real.pi * n) ^ 2 ∧
      (gtEigenvalueMinus φ Pe n).re < 0 := by
  have hre : (gtEigenvalueMinus φ Pe n).re =
      -1 - (2 * Real.pi * n) ^ 2 - (gtDispersionRoot φ Pe n).re := by
    simp [gtEigenvalueMinus_apply, sq]
  have hnn := gtDispersionRoot_re_nonneg φ Pe n
  have hsq := sq_nonneg (2 * Real.pi * (n : ℝ))
  exact ⟨by linarith, by linarith⟩

/-- For `φ ≤ 1 / 2` and every nonzero mode `n ≠ 0`, both dispersion branches of `gtLinearizedOp`
have strictly negative real part bounded above by `-4 π² < 0`. -/
theorem gtEigenvalue_re_neg_of_le_one_half {φ : ℝ} (hφ : φ ≤ 1 / 2) (Pe : ℝ) {n : ℤ}
    (hn : n ≠ 0) :
    (gtEigenvaluePlus φ Pe n).re ≤ -4 * Real.pi ^ 2 ∧
      (gtEigenvaluePlus φ Pe n).re < 0 ∧
      (gtEigenvalueMinus φ Pe n).re ≤ -1 - 4 * Real.pi ^ 2 ∧
      (gtEigenvalueMinus φ Pe n).re < 0 := by
  have hr : gtGrowthFactor φ ≤ 0 := by
    rw [gtGrowthFactor_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hD : gtDiscriminant φ Pe n ≤ 1 := by
    rw [gtDiscriminant_apply]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (2 * Real.pi * n * Pe)) hr]
  have hroot_le : (gtDispersionRoot φ Pe n).re ≤ 1 := by
    rw [gtDispersionRoot_apply]
    split_ifs with hD0
    · simp only [Complex.ofReal_re]
      exact Real.sqrt_le_one.mpr hD
    · simp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have habs : 1 ≤ |n| := Int.one_le_abs hn
    have hcast : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs (n : ℝ)]
  have hpi2 : 4 * Real.pi ^ 2 ≤ (2 * Real.pi * n) ^ 2 := by
    have : 4 * Real.pi ^ 2 * 1 ≤ 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hn1 (by positivity)
    linarith [show (2 * Real.pi * (n : ℝ)) ^ 2 = 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 by ring]
  have hpos_pi : 0 < 4 * Real.pi ^ 2 := by positivity
  have hre_plus : (gtEigenvaluePlus φ Pe n).re =
      -1 - (2 * Real.pi * n) ^ 2 + (gtDispersionRoot φ Pe n).re := by
    simp [gtEigenvaluePlus_apply, sq]
  have hminus := gtEigenvalueMinus_re_neg φ Pe n
  exact ⟨by linarith, by linarith, by linarith [hminus.1], hminus.2⟩

/-- Exact linear instability criterion for `gtLinearizedOp`: for `φ ∈ [0, 1)` and integer mode
`n ≥ 1`, `0 < Re(gtEigenvaluePlus φ Pe n)` if and only if `1 / 2 < φ` and
`Pe² r(φ) > 2 + (2 π n)²`. -/
theorem gtEigenvaluePlus_re_pos_iff {φ : ℝ} (hφ : φ ∈ Ico (0 : ℝ) 1) (Pe : ℝ) {n : ℤ}
    (hn : 1 ≤ n) :
    0 < (gtEigenvaluePlus φ Pe n).re ↔
      1 / 2 < φ ∧ 2 + (2 * Real.pi * n) ^ 2 < Pe ^ 2 * gtGrowthFactor φ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set K : ℝ := (2 * Real.pi * n) ^ 2
  have hK_pos : 0 < K := by positivity
  have hre : (gtEigenvaluePlus φ Pe n).re = -1 - K + (gtDispersionRoot φ Pe n).re := by
    simp [gtEigenvaluePlus_apply, K, sq]
  rw [hre]
  constructor
  · intro hpos
    rw [gtDispersionRoot_apply] at hpos
    split_ifs at hpos with hD0
    · simp only [Complex.ofReal_re] at hpos
      have h1K : 0 < 1 + K := by linarith
      have hlt : 1 + K < Real.sqrt (gtDiscriminant φ Pe n) := by linarith
      have hsq : (1 + K) ^ 2 < gtDiscriminant φ Pe n := by
        calc (1 + K) ^ 2 < Real.sqrt (gtDiscriminant φ Pe n) ^ 2 :=
              pow_lt_pow_left₀ hlt h1K.le two_ne_zero
          _ = gtDiscriminant φ Pe n := Real.sq_sqrt hD0
      have hKP : K * (2 + K) < K * (Pe ^ 2 * gtGrowthFactor φ) := by
        rw [gtDiscriminant_apply] at hsq
        have hrew : (2 * Real.pi * n * Pe) ^ 2 * gtGrowthFactor φ =
            K * (Pe ^ 2 * gtGrowthFactor φ) := by simp [K]; ring
        linarith
      have hPe : 2 + K < Pe ^ 2 * gtGrowthFactor φ := lt_of_mul_lt_mul_left hKP hK_pos.le
      have hr_pos : 0 < gtGrowthFactor φ := by
        by_contra hle
        push Not at hle
        have : Pe ^ 2 * gtGrowthFactor φ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Pe) hle
        linarith
      have hφ_half : 1 / 2 < φ := by
        rw [gtGrowthFactor_apply] at hr_pos
        have h1φ : 0 < 1 - φ := by linarith [hφ.2]
        have : 0 < 2 * φ - 1 := pos_of_mul_pos_right hr_pos h1φ.le
        linarith
      exact ⟨hφ_half, hPe⟩
    · simp at hpos
      linarith
  · rintro ⟨_, hPe⟩
    have hKP : K * (2 + K) < K * (Pe ^ 2 * gtGrowthFactor φ) :=
      mul_lt_mul_of_pos_left hPe hK_pos
    have hsq : (1 + K) ^ 2 < gtDiscriminant φ Pe n := by
      rw [gtDiscriminant_apply]
      have hrew : (2 * Real.pi * n * Pe) ^ 2 * gtGrowthFactor φ =
          K * (Pe ^ 2 * gtGrowthFactor φ) := by simp [K]; ring
      linarith
    have hD0 : 0 ≤ gtDiscriminant φ Pe n := le_trans (sq_nonneg _) hsq.le
    rw [gtDispersionRoot_apply, ite_eq_left_iff.mpr fun h ↦ (h hD0).elim]
    simp only [Complex.ofReal_re]
    have hlt : 1 + K < Real.sqrt (gtDiscriminant φ Pe n) :=
      Real.lt_sqrt_of_sq_lt hsq
    linarith

/-- Critical squared Péclet number `(2 + (2 π n)²) / r(φ)` for mode `n` of `gtLinearizedOp`. -/
def gtCriticalPeSq (φ : ℝ) (n : ℤ) : ℝ :=
  (2 + (2 * Real.pi * n) ^ 2) / gtGrowthFactor φ

theorem gtCriticalPeSq_def (φ : ℝ) :
    gtCriticalPeSq φ = fun n : ℤ ↦ (2 + (2 * Real.pi * n) ^ 2) / gtGrowthFactor φ := by
  rfl

@[simp, grind =]
theorem gtCriticalPeSq_apply (φ : ℝ) (n : ℤ) :
    gtCriticalPeSq φ n = (2 + (2 * Real.pi * n) ^ 2) / gtGrowthFactor φ := by
  rfl

/-- Mode `n = 1` minimizes `gtCriticalPeSq φ n` across all `n ≥ 1`, and volume fraction
`φ = 3 / 4` minimizes `gtCriticalPeSq φ n` across all `φ ∈ (1 / 2, 1)`. -/
theorem gtCriticalPeSq_minimizers {φ : ℝ} (hφ : φ ∈ Ioo (1 / 2 : ℝ) 1) {n : ℤ} (hn : 1 ≤ n) :
    gtCriticalPeSq φ 1 ≤ gtCriticalPeSq φ n ∧
      (gtCriticalPeSq φ 1 = gtCriticalPeSq φ n ↔ n = 1) ∧
      gtCriticalPeSq (3 / 4) n ≤ gtCriticalPeSq φ n ∧
      (gtCriticalPeSq (3 / 4) n = gtCriticalPeSq φ n ↔ φ = 3 / 4) := by
  have hr_pos : 0 < gtGrowthFactor φ := gtGrowthFactor_properties.2.2.1 φ hφ
  have hr34 : gtGrowthFactor (3 / 4) = 1 / 8 := gtGrowthFactor_properties.2.2.2.1
  have hr_le : gtGrowthFactor φ ≤ gtGrowthFactor (3 / 4) := by
    rw [hr34]; exact gtGrowthFactor_properties.2.2.2.2.1 φ
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hnum_le : 2 + (2 * Real.pi * (1 : ℤ)) ^ 2 ≤ 2 + (2 * Real.pi * n) ^ 2 := by
    have : 4 * Real.pi ^ 2 * 1 ≤ 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hn_sq (by positivity)
    push_cast
    linarith [show (2 * Real.pi * (n : ℝ)) ^ 2 = 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 by ring,
      show (2 * Real.pi * (1 : ℝ)) ^ 2 = 4 * Real.pi ^ 2 * 1 by ring]
  have hnum_pos : 0 < 2 + (2 * Real.pi * n) ^ 2 := by positivity
  refine ⟨div_le_div_of_nonneg_right hnum_le hr_pos.le, ?_,
    div_le_div_of_nonneg_left hnum_pos.le hr_pos hr_le, ?_⟩
  · simp only [gtCriticalPeSq_apply, div_left_inj₀ hr_pos.ne']
    constructor
    · intro h
      have hsq1 : (n : ℝ) ^ 2 = 1 := by
        have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
        have : 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 = 4 * Real.pi ^ 2 * 1 := by
          push_cast at h; nlinarith
        exact mul_left_cancel₀ hpi.ne' this
      have hn1 : (n : ℝ) = 1 := by nlinarith
      exact_mod_cast hn1
    · rintro rfl; rfl
  · simp only [gtCriticalPeSq_apply]
    constructor
    · intro h
      have heq_r : gtGrowthFactor φ = gtGrowthFactor (3 / 4) := by
        have h1 := (div_eq_div_iff (by linarith [hr34] : gtGrowthFactor (3 / 4) ≠ 0)
          hr_pos.ne').mp h
        exact mul_left_cancel₀ hnum_pos.ne' h1
      rw [hr34] at heq_r
      exact (gtGrowthFactor_properties.2.2.2.2.2 φ).mp heq_r
    · rintro rfl; rfl

/-! ### Spectrum of `L^S`, Instability Region Containment, and Converse Counterexample -/

/-- Leading real eigenvalue `λ_+^S(n) = -1 - (2 π n)² + √(1 + (n π φ Pe)²)` of `gtSymmetricOp`. -/
def gtSymEigenvaluePlus (φ Pe : ℝ) (n : ℤ) : ℝ :=
  -1 - (2 * Real.pi * n) ^ 2 + Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2)

theorem gtSymEigenvaluePlus_def (φ Pe : ℝ) :
    gtSymEigenvaluePlus φ Pe =
      fun n : ℤ ↦ -1 - (2 * Real.pi * n) ^ 2 + Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) := by
  rfl

@[simp, grind =]
theorem gtSymEigenvaluePlus_apply (φ Pe : ℝ) (n : ℤ) :
    gtSymEigenvaluePlus φ Pe n =
      -1 - (2 * Real.pi * n) ^ 2 + Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) := by
  rfl

/-- Subleading real eigenvalue `λ_-^S(n) = -1 - (2 π n)² - √(1 + (n π φ Pe)²)` of
`gtSymmetricOp`. -/
def gtSymEigenvalueMinus (φ Pe : ℝ) (n : ℤ) : ℝ :=
  -1 - (2 * Real.pi * n) ^ 2 - Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2)

theorem gtSymEigenvalueMinus_def (φ Pe : ℝ) :
    gtSymEigenvalueMinus φ Pe =
      fun n : ℤ ↦ -1 - (2 * Real.pi * n) ^ 2 - Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) := by
  rfl

@[simp, grind =]
theorem gtSymEigenvalueMinus_apply (φ Pe : ℝ) (n : ℤ) :
    gtSymEigenvalueMinus φ Pe n =
      -1 - (2 * Real.pi * n) ^ 2 - Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) := by
  rfl

/-- Explicit smooth real eigenmode of `gtSymmetricOp φ Pe` on `UnitAddCircle` with eigenvalue
`gtSymEigenvaluePlus φ Pe n`. -/
def gtSymEigenmodePlus (φ Pe : ℝ) (n : ℤ) :
    (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ) :=
  (fun x ↦ (fourier n x).re - (Real.pi * n * φ * Pe) * (fourier n x).im,
   fun x ↦ Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) * (fourier n x).re)

theorem gtSymEigenmodePlus_def (φ Pe : ℝ) (n : ℤ) :
    gtSymEigenmodePlus φ Pe n =
      (fun x ↦ (fourier n x).re - (Real.pi * n * φ * Pe) * (fourier n x).im,
       fun x ↦ Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) * (fourier n x).re) := by
  rfl

@[simp, grind =]
theorem gtSymEigenmodePlus_fst (φ Pe : ℝ) (n : ℤ) (x : UnitAddCircle) :
    (gtSymEigenmodePlus φ Pe n).1 x =
      (fourier n x).re - (Real.pi * n * φ * Pe) * (fourier n x).im := by
  rfl

@[simp, grind =]
theorem gtSymEigenmodePlus_snd (φ Pe : ℝ) (n : ℤ) (x : UnitAddCircle) :
    (gtSymEigenmodePlus φ Pe n).2 x =
      Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) * (fourier n x).re := by
  rfl

/-- Explicit smooth real eigenmode of `gtSymmetricOp φ Pe` on `UnitAddCircle` with eigenvalue
`gtSymEigenvalueMinus φ Pe n`. -/
def gtSymEigenmodeMinus (φ Pe : ℝ) (n : ℤ) :
    (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ) :=
  (fun x ↦ (fourier n x).re - (Real.pi * n * φ * Pe) * (fourier n x).im,
   fun x ↦ -Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) * (fourier n x).re)

theorem gtSymEigenmodeMinus_def (φ Pe : ℝ) (n : ℤ) :
    gtSymEigenmodeMinus φ Pe n =
      (fun x ↦ (fourier n x).re - (Real.pi * n * φ * Pe) * (fourier n x).im,
       fun x ↦ -Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) * (fourier n x).re) := by
  rfl

@[simp, grind =]
theorem gtSymEigenmodeMinus_fst (φ Pe : ℝ) (n : ℤ) (x : UnitAddCircle) :
    (gtSymEigenmodeMinus φ Pe n).1 x =
      (fourier n x).re - (Real.pi * n * φ * Pe) * (fourier n x).im := by
  rfl

@[simp, grind =]
theorem gtSymEigenmodeMinus_snd (φ Pe : ℝ) (n : ℤ) (x : UnitAddCircle) :
    (gtSymEigenmodeMinus φ Pe n).2 x =
      -Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) * (fourier n x).re := by
  rfl

private lemma integral_fourier_re_im_eq_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ x : UnitAddCircle, (fourier n x).re) = 0 ∧
      (∫ x : UnitAddCircle, (fourier n x).im) = 0 := by
  have hn0 : (2 * Real.pi * (n : ℝ)) ≠ 0 :=
    mul_ne_zero Real.two_pi_pos.ne' (Int.cast_ne_zero.mpr hn)
  have hre : (fun x : UnitAddCircle ↦ (fourier n x).re) =
      fun x ↦ (2 * Real.pi * (n : ℝ))⁻¹ *
        addCircleDeriv (fun y : UnitAddCircle ↦ (fourier n y).im) x :=
    funext fun x ↦ by rw [addCircleDeriv_fourier_im]; field_simp [hn0]
  have him : (fun x : UnitAddCircle ↦ (fourier n x).im) =
      fun x ↦ -(2 * Real.pi * (n : ℝ))⁻¹ *
        addCircleDeriv (fun y : UnitAddCircle ↦ (fourier n y).re) x :=
    funext fun x ↦ by rw [addCircleDeriv_fourier_re]; field_simp [hn0]
  refine ⟨?_, ?_⟩
  · rw [hre, integral_const_mul, (isSmoothCircle_fourier_im 1 n).integral_addCircleDeriv_eq_zero,
      mul_zero]
  · rw [him, integral_const_mul, (isSmoothCircle_fourier_re 1 n).integral_addCircleDeriv_eq_zero,
      mul_zero]

/-- Smoothness, nontriviality, zero-mean property (for `n ≠ 0`), and exact eigenvalue equations
`L^S(f_±) = λ_±^S f_±` for `gtSymEigenmodePlus` and `gtSymEigenmodeMinus` on `UnitAddCircle`. -/
theorem gtSymmetricOp_eigenmodes (φ Pe : ℝ) (n : ℤ) :
    IsSmoothGTPair ⊤ (gtSymEigenmodePlus φ Pe n) ∧
      IsSmoothGTPair ⊤ (gtSymEigenmodeMinus φ Pe n) ∧
      gtSymEigenmodePlus φ Pe n ≠ (0, 0) ∧
      gtSymEigenmodeMinus φ Pe n ≠ (0, 0) ∧
      (n ≠ 0 → (∫ x : UnitAddCircle, (gtSymEigenmodePlus φ Pe n).1 x) = 0 ∧
        (∫ x : UnitAddCircle, (gtSymEigenmodePlus φ Pe n).2 x) = 0) ∧
      gtSymmetricOp φ Pe (gtSymEigenmodePlus φ Pe n) =
        (fun x ↦ gtSymEigenvaluePlus φ Pe n * (gtSymEigenmodePlus φ Pe n).1 x,
         fun x ↦ gtSymEigenvaluePlus φ Pe n * (gtSymEigenmodePlus φ Pe n).2 x) ∧
      gtSymmetricOp φ Pe (gtSymEigenmodeMinus φ Pe n) =
        (fun x ↦ gtSymEigenvalueMinus φ Pe n * (gtSymEigenmodeMinus φ Pe n).1 x,
         fun x ↦ gtSymEigenvalueMinus φ Pe n * (gtSymEigenmodeMinus φ Pe n).2 x) := by
  set A : ℝ := Real.pi * n * φ * Pe
  set S : ℝ := Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = 1 + A ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have hsm_re := fun m ↦ isSmoothCircle_fourier_re m n
  have hsm_im := fun m ↦ isSmoothCircle_fourier_im m n
  have hsm_p : IsSmoothGTPair ⊤ (gtSymEigenmodePlus φ Pe n) :=
    (isSmoothGTPair_iff _ _).mpr ⟨(hsm_re ⊤).sub ((hsm_im ⊤).const_mul A),
      (hsm_re ⊤).const_mul S⟩
  have hsm_m : IsSmoothGTPair ⊤ (gtSymEigenmodeMinus φ Pe n) :=
    (isSmoothGTPair_iff _ _).mpr ⟨(hsm_re ⊤).sub ((hsm_im ⊤).const_mul A),
      (hsm_re ⊤).const_mul (-S)⟩
  have hne_p : gtSymEigenmodePlus φ Pe n ≠ (0, 0) := by
    intro h
    have h0 := congrFun (congrArg Prod.snd h) ((0 : ℝ) : UnitAddCircle)
    simp only [gtSymEigenmodePlus_snd, Pi.zero_apply] at h0
    rw [(fourier_unit_coe_re_im n 0).1] at h0
    simp only [mul_zero, Real.cos_zero, mul_one] at h0
    exact hS_pos.ne' h0
  have hne_m : gtSymEigenmodeMinus φ Pe n ≠ (0, 0) := by
    intro h
    have h0 := congrFun (congrArg Prod.snd h) ((0 : ℝ) : UnitAddCircle)
    simp only [gtSymEigenmodeMinus_snd, Pi.zero_apply] at h0
    rw [(fourier_unit_coe_re_im n 0).1] at h0
    simp only [mul_zero, Real.cos_zero, mul_one, neg_eq_zero] at h0
    exact hS_pos.ne' h0
  have hmean : n ≠ 0 → (∫ x : UnitAddCircle, (gtSymEigenmodePlus φ Pe n).1 x) = 0 ∧
      (∫ x : UnitAddCircle, (gtSymEigenmodePlus φ Pe n).2 x) = 0 := fun hn ↦ by
    obtain ⟨h0re, h0im⟩ := integral_fourier_re_im_eq_zero hn
    have ire := integrable_of_continuous_circle (continuous_of_isSmoothCircle (hsm_re 1))
    have iim := integrable_of_continuous_circle (continuous_of_isSmoothCircle (hsm_im 1))
    refine ⟨?_, ?_⟩
    · change (∫ x : UnitAddCircle, (fourier n x).re - A * (fourier n x).im) = 0
      rw [integral_sub ire (iim.const_mul A), integral_const_mul, h0re, h0im]
      ring
    · change (∫ x : UnitAddCircle, S * (fourier n x).re) = 0
      rw [integral_const_mul, h0re, mul_zero]
  have hdf1 : addCircleDeriv (fun y : UnitAddCircle ↦ (fourier n y).re - A * (fourier n y).im) =
      fun y ↦ -(2 * Real.pi * n) * (fourier n y).im -
        A * ((2 * Real.pi * n) * (fourier n y).re) :=
    funext fun y ↦ by
      rw [addCircleDeriv_sub_eq (hsm_re 1) ((hsm_im 1).const_mul A),
        addCircleDeriv_const_mul_eq, addCircleDeriv_fourier_re, addCircleDeriv_fourier_im]
  have hddf1 : ∀ x : UnitAddCircle,
      addCircleDeriv (addCircleDeriv
        (fun y : UnitAddCircle ↦ (fourier n y).re - A * (fourier n y).im)) x =
        -(2 * Real.pi * n) ^ 2 * ((fourier n x).re - A * (fourier n x).im) := fun x ↦ by
    rw [hdf1, addCircleDeriv_sub_eq ((hsm_im 1).const_mul (-(2 * Real.pi * n)))
      (((hsm_re 1).const_mul (2 * Real.pi * n)).const_mul A),
      addCircleDeriv_const_mul_eq, addCircleDeriv_const_mul_eq, addCircleDeriv_const_mul_eq,
      addCircleDeriv_fourier_im, addCircleDeriv_fourier_re]
    ring
  have hddf2 : ∀ (c : ℝ) (x : UnitAddCircle),
      addCircleDeriv (addCircleDeriv (fun y : UnitAddCircle ↦ c * (fourier n y).re)) x =
        -(2 * Real.pi * n) ^ 2 * (c * (fourier n x).re) := fun c x ↦ by
    have hd : addCircleDeriv (fun y : UnitAddCircle ↦ c * (fourier n y).re) =
        fun y ↦ (-c * (2 * Real.pi * n)) * (fourier n y).im :=
      funext fun y ↦ by rw [addCircleDeriv_const_mul_eq, addCircleDeriv_fourier_re]; ring
    rw [hd, addCircleDeriv_const_mul_eq, addCircleDeriv_fourier_im]
    ring
  have heig : ∀ (c : ℝ), c ^ 2 = 1 + A ^ 2 →
      gtSymmetricOp φ Pe (fun x ↦ (fourier n x).re - A * (fourier n x).im,
          fun x ↦ c * (fourier n x).re) =
        (fun x ↦ (-1 - (2 * Real.pi * n) ^ 2 + c) * ((fourier n x).re - A * (fourier n x).im),
         fun x ↦ (-1 - (2 * Real.pi * n) ^ 2 + c) * (c * (fourier n x).re)) := by
    intro c hc
    ext x
    · rw [gtSymmetricOp_fst, hddf1 x]
      have hsub : (fun y : UnitAddCircle ↦
            gtDensity (fun z ↦ (fourier n z).re - A * (fourier n z).im)
              (fun z ↦ c * (fourier n z).re) y -
            gtPolarisation (fun z ↦ (fourier n z).re - A * (fourier n z).im)
              (fun z ↦ c * (fourier n z).re) y) =
          fun y ↦ (2 * c) * (fourier n y).re :=
        funext fun y ↦ by simp [gtDensity_apply, gtPolarisation_apply]; ring
      rw [hsub, addCircleDeriv_const_mul_eq, addCircleDeriv_fourier_re]
      simp [gtPolarisation_apply, A]
      ring
    · rw [gtSymmetricOp_snd, hddf2 c x]
      have hsub : (fun y : UnitAddCircle ↦
            -gtDensity (fun z ↦ (fourier n z).re - A * (fourier n z).im)
              (fun z ↦ c * (fourier n z).re) y -
            gtPolarisation (fun z ↦ (fourier n z).re - A * (fourier n z).im)
              (fun z ↦ c * (fourier n z).re) y) =
          fun y ↦ (-2) * ((fourier n y).re - A * (fourier n y).im) :=
        funext fun y ↦ by simp [gtDensity_apply, gtPolarisation_apply]; ring
      rw [hsub, addCircleDeriv_const_mul_eq, hdf1]
      simp only [gtPolarisation_apply]
      have hA : (Pe * φ / 4) * ((-2) * (-(2 * Real.pi * n) * (fourier n x).im -
          A * (2 * Real.pi * n * (fourier n x).re))) =
          A * (fourier n x).im + A ^ 2 * (fourier n x).re := by
        simp only [A]; ring
      rw [hA]
      linear_combination -(fourier n x).re * hc
  refine ⟨hsm_p, hsm_m, hne_p, hne_m, hmean, ?_, ?_⟩
  · simpa [gtSymEigenmodePlus_def, gtSymEigenvaluePlus_apply, A, S] using heig S hS_sq
  · simpa [gtSymEigenmodeMinus_def, gtSymEigenvalueMinus_apply, A, S, sub_eq_add_neg] using
      heig (-S) (by rw [neg_sq]; exact hS_sq)

/-- Exact instability criterion for `gtSymmetricOp` at nonzero mode `n ≠ 0`:
`0 < gtSymEigenvaluePlus φ Pe n ↔ 8 (1 + 2 (n π)²) < (φ Pe)²`. -/
theorem gtSymEigenvaluePlus_pos_iff (φ Pe : ℝ) {n : ℤ} (hn : n ≠ 0) :
    0 < gtSymEigenvaluePlus φ Pe n ↔ 8 * (1 + 2 * (n * Real.pi) ^ 2) < (φ * Pe) ^ 2 := by
  rw [gtSymEigenvaluePlus_apply]
  set K : ℝ := (2 * Real.pi * n) ^ 2
  have h1K : 0 < 1 + K := by positivity
  have hn_sq_pos : 0 < (n * Real.pi) ^ 2 := by
    have : (n : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Real.pi_ne_zero
    positivity
  have hsqrt : 0 < -1 - K + Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) ↔
      (1 + K) ^ 2 < 1 + (n * Real.pi * φ * Pe) ^ 2 := by
    constructor
    · intro h
      have hlt : 1 + K < Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) := by linarith
      calc (1 + K) ^ 2 < Real.sqrt (1 + (n * Real.pi * φ * Pe) ^ 2) ^ 2 :=
            pow_lt_pow_left₀ hlt h1K.le two_ne_zero
        _ = 1 + (n * Real.pi * φ * Pe) ^ 2 := Real.sq_sqrt (by positivity)
    · intro h
      have hlt := Real.lt_sqrt_of_sq_lt h
      linarith
  rw [hsqrt]
  have halg : (1 + K) ^ 2 - 1 = (n * Real.pi) ^ 2 * (8 * (1 + 2 * (n * Real.pi) ^ 2)) := by
    simp only [K]; ring
  have hrhs : (n * Real.pi * φ * Pe) ^ 2 = (n * Real.pi) ^ 2 * (φ * Pe) ^ 2 := by ring
  constructor <;> intro h
  · exact lt_of_mul_lt_mul_left (by linarith) hn_sq_pos.le
  · have := mul_lt_mul_of_pos_left h hn_sq_pos
    linarith

/-- Mode `n = 1` instability threshold `|Pe| > √(8 (1 + 2 π²)) / φ` for `gtSymmetricOp`
when `φ > 0`. -/
theorem gtSymEigenvaluePlus_one_pos_iff {φ : ℝ} (hφ : 0 < φ) (Pe : ℝ) :
    0 < gtSymEigenvaluePlus φ Pe 1 ↔ Real.sqrt (8 * (1 + 2 * Real.pi ^ 2)) / φ < |Pe| := by
  rw [gtSymEigenvaluePlus_pos_iff φ Pe one_ne_zero]
  simp only [Int.cast_one, one_mul]
  rw [div_lt_iff₀' hφ]
  have hC : 0 < 8 * (1 + 2 * Real.pi ^ 2) := by positivity
  constructor
  · intro h
    have habs : Real.sqrt (8 * (1 + 2 * Real.pi ^ 2)) < |φ * Pe| :=
      Real.sqrt_lt' (abs_pos.mpr fun hz ↦ by rw [hz] at h; linarith) |>.mpr (by rwa [sq_abs])
    rwa [abs_mul, abs_of_pos hφ] at habs
  · intro h
    have hnn : 0 ≤ Real.sqrt (8 * (1 + 2 * Real.pi ^ 2)) := Real.sqrt_nonneg _
    have hsq := pow_lt_pow_left₀ h hnn two_ne_zero
    rwa [Real.sq_sqrt hC.le, mul_pow, sq_abs, ← mul_pow] at hsq

/-- Exact algebraic square identity `φ² - 4 r(φ) = (3 φ - 2)²`. -/
theorem sq_sub_four_mul_gtGrowthFactor (φ : ℝ) :
    φ ^ 2 - 4 * gtGrowthFactor φ = (3 * φ - 2) ^ 2 := by
  rw [gtGrowthFactor_apply]; ring

/-- Instability-region containment: for every `φ ∈ [0, 1)`, `Pe : ℝ`, and integer mode `n ≥ 1`,
if the full linearized operator `gtLinearizedOp φ Pe` is unstable at mode `n`, then the symmetric
operator `gtSymmetricOp φ Pe` is also unstable at mode `n`. -/
theorem gtSymEigenvaluePlus_pos_of_gtEigenvaluePlus_re_pos {φ : ℝ} (hφ : φ ∈ Ico (0 : ℝ) 1)
    (Pe : ℝ) {n : ℤ} (hn : 1 ≤ n)
    (hfull : 0 < (gtEigenvaluePlus φ Pe n).re) :
    0 < gtSymEigenvaluePlus φ Pe n := by
  obtain ⟨_, hPe⟩ := (gtEigenvaluePlus_re_pos_iff hφ Pe hn).mp hfull
  rw [gtSymEigenvaluePlus_pos_iff φ Pe (by omega)]
  have hdiff := sq_sub_four_mul_gtGrowthFactor φ
  have hle : 4 * gtGrowthFactor φ ≤ φ ^ 2 := by linarith [sq_nonneg (3 * φ - 2)]
  have hmul : Pe ^ 2 * (4 * gtGrowthFactor φ) ≤ (φ * Pe) ^ 2 := by
    nlinarith [sq_nonneg Pe]
  have hrew : 4 * (2 + (2 * Real.pi * (n : ℝ)) ^ 2) = 8 * (1 + 2 * (n * Real.pi) ^ 2) := by ring
  linarith

/-- Positive critical Péclet curve `Pe_sym(φ) = √(8 (1 + 2 π²)) / φ` of `gtSymmetricOp`. -/
def gtSymCriticalPe (φ : ℝ) : ℝ :=
  Real.sqrt (8 * (1 + 2 * Real.pi ^ 2)) / φ

theorem gtSymCriticalPe_def :
    gtSymCriticalPe = fun φ ↦ Real.sqrt (8 * (1 + 2 * Real.pi ^ 2)) / φ := by
  rfl

@[simp, grind =]
theorem gtSymCriticalPe_apply (φ : ℝ) :
    gtSymCriticalPe φ = Real.sqrt (8 * (1 + 2 * Real.pi ^ 2)) / φ := by
  rfl

/-- Positive critical Péclet curve `Pe_full(φ) = √((2 + 4 π²) / r(φ))` of `gtLinearizedOp`. -/
def gtFullCriticalPe (φ : ℝ) : ℝ :=
  Real.sqrt ((2 + 4 * Real.pi ^ 2) / gtGrowthFactor φ)

theorem gtFullCriticalPe_def :
    gtFullCriticalPe = fun φ ↦ Real.sqrt ((2 + 4 * Real.pi ^ 2) / gtGrowthFactor φ) := by
  rfl

@[simp, grind =]
theorem gtFullCriticalPe_apply (φ : ℝ) :
    gtFullCriticalPe φ = Real.sqrt ((2 + 4 * Real.pi ^ 2) / gtGrowthFactor φ) := by
  rfl

/-- On `φ ∈ (1 / 2, 1)`, the symmetric critical curve lies below the full critical curve
(`gtSymCriticalPe φ ≤ gtFullCriticalPe φ`), with equality if and only if `φ = 2 / 3`. -/
theorem gtSymCriticalPe_le_and_eq_iff {φ : ℝ} (hφ : φ ∈ Ioo (1 / 2 : ℝ) 1) :
    gtSymCriticalPe φ ≤ gtFullCriticalPe φ ∧
      (gtSymCriticalPe φ = gtFullCriticalPe φ ↔ φ = 2 / 3) := by
  have hφ_pos : 0 < φ := by linarith [hφ.1]
  have hr_pos : 0 < gtGrowthFactor φ := gtGrowthFactor_properties.2.2.1 φ hφ
  set C : ℝ := 2 + 4 * Real.pi ^ 2
  have hC_pos : 0 < C := by positivity
  have h8 : 8 * (1 + 2 * Real.pi ^ 2) = 4 * C := by simp [C]; ring
  have hsym_eq : gtSymCriticalPe φ = Real.sqrt (4 * C / φ ^ 2) := by
    rw [gtSymCriticalPe_apply, h8, Real.sqrt_div (by positivity), Real.sqrt_sq hφ_pos.le]
  have hfull_eq : gtFullCriticalPe φ = Real.sqrt (4 * C / (4 * gtGrowthFactor φ)) := by
    rw [gtFullCriticalPe_apply]
    congr 1; simp [C]; field_simp
  have h4r_le : 4 * gtGrowthFactor φ ≤ φ ^ 2 := by
    linarith [sq_sub_four_mul_gtGrowthFactor φ, sq_nonneg (3 * φ - 2)]
  rw [hsym_eq, hfull_eq]
  refine ⟨Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (by positivity) h4r_le),
    ?_⟩
  have h0a : 0 ≤ 4 * C / φ ^ 2 := by positivity
  have h0b : 0 ≤ 4 * C / (4 * gtGrowthFactor φ) := by positivity
  rw [Real.sqrt_inj h0a h0b, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have heq : φ ^ 2 = 4 * gtGrowthFactor φ := mul_left_cancel₀ (by positivity : 4 * C ≠ 0) h.symm
    have hsq : (3 * φ - 2) ^ 2 = 0 := by linarith [sq_sub_four_mul_gtGrowthFactor φ]
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl
    norm_num [gtGrowthFactor_apply]

/-- Minimum value `Pe_full(3 / 4) = √(8 (2 + 4 π²))` of the full critical Péclet curve at
`φ = 3 / 4`. -/
theorem gtFullCriticalPe_three_fourths :
    gtFullCriticalPe (3 / 4) = Real.sqrt (8 * (2 + 4 * Real.pi ^ 2)) := by
  rw [gtFullCriticalPe_apply, gtGrowthFactor_properties.2.2.2.1]
  congr 1
  ring

/-- On `φ ∈ (1 / 2, 1)`, the full critical Péclet curve attains its unique global minimum at
`φ = 3 / 4`: `gtFullCriticalPe (3 / 4) ≤ gtFullCriticalPe φ`, with equality if and only if
`φ = 3 / 4`. -/
theorem gtFullCriticalPe_three_fourths_le_and_eq_iff {φ : ℝ} (hφ : φ ∈ Ioo (1 / 2 : ℝ) 1) :
    gtFullCriticalPe (3 / 4) ≤ gtFullCriticalPe φ ∧
      (gtFullCriticalPe (3 / 4) = gtFullCriticalPe φ ↔ φ = 3 / 4) := by
  have hsq_eq (ψ : ℝ) : gtFullCriticalPe ψ = Real.sqrt (gtCriticalPeSq ψ 1) := by
    rw [gtFullCriticalPe_apply, gtCriticalPeSq_apply]
    congr 2
    push_cast
    ring
  obtain ⟨_, _, hle, heq⟩ := gtCriticalPeSq_minimizers hφ le_rfl
  have hnn : 0 ≤ gtCriticalPeSq (3 / 4) 1 := by
    rw [gtCriticalPeSq_apply, gtGrowthFactor_properties.2.2.2.1]
    positivity
  rw [hsq_eq (3 / 4), hsq_eq φ]
  exact ⟨Real.sqrt_le_sqrt hle, (Real.sqrt_inj hnn (hnn.trans hle)).trans heq⟩

/-- Strict counterexample to the converse of symmetric-to-full linear stability: at `φ = 1 / 2`
and `Pe = 2 √(8 (1 + 2 π²)) + 1`, `gtSymmetricOp φ Pe` admits a smooth nonzero zero-mean real
eigenmode on `UnitAddCircle` with strictly positive eigenvalue, whereas for every nonzero integer
Fourier mode `n ≠ 0` both eigenvalues of `gtLinearizedOp φ Pe` have strictly negative real part
bounded above by `-4 π² < 0`. -/
theorem exists_gtSymmetricOp_unstable_and_gtLinearizedOp_stable :
    ∃ (φ Pe : ℝ) (f : (UnitAddCircle → ℝ) × (UnitAddCircle → ℝ)) (μS : ℝ),
      φ ∈ Ioo (0 : ℝ) 1 ∧ 0 < Pe ∧
      IsSmoothGTPair ⊤ f ∧ f ≠ (0, 0) ∧
      (∫ x : UnitAddCircle, f.1 x) = 0 ∧ (∫ x : UnitAddCircle, f.2 x) = 0 ∧
      0 < μS ∧
      gtSymmetricOp φ Pe f = (fun x ↦ μS * f.1 x, fun x ↦ μS * f.2 x) ∧
      ∀ n : ℤ, n ≠ 0 →
        (gtEigenvaluePlus φ Pe n).re ≤ -4 * Real.pi ^ 2 ∧
        (gtEigenvalueMinus φ Pe n).re ≤ -1 - 4 * Real.pi ^ 2 := by
  let φ : ℝ := 1 / 2
  let Pe : ℝ := 2 * Real.sqrt (8 * (1 + 2 * Real.pi ^ 2)) + 1
  let f := gtSymEigenmodePlus φ Pe 1
  let μS := gtSymEigenvaluePlus φ Pe 1
  have hPe_pos : 0 < Pe := by
    have : 0 ≤ Real.sqrt (8 * (1 + 2 * Real.pi ^ 2)) := Real.sqrt_nonneg _
    linarith
  have heig := gtSymmetricOp_eigenmodes φ Pe 1
  have hμS_pos : 0 < μS := by
    rw [gtSymEigenvaluePlus_one_pos_iff (by norm_num : (0 : ℝ) < 1 / 2) Pe, abs_of_pos hPe_pos]
    dsimp only [Pe]
    linarith
  refine ⟨φ, Pe, f, μS, ⟨by norm_num, by norm_num⟩, hPe_pos, heig.1, heig.2.2.1,
    (heig.2.2.2.2.1 one_ne_zero).1, (heig.2.2.2.2.1 one_ne_zero).2,
    hμS_pos, heig.2.2.2.2.2.1, fun n hn ↦ ?_⟩
  have hneg := gtEigenvalue_re_neg_of_le_one_half (le_refl (1 / 2 : ℝ)) Pe hn
  exact ⟨hneg.1, hneg.2.2.1⟩

end Papers.arxiv_2110_07054
end
