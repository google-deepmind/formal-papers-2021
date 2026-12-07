module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Marquette, C. Quesne, "Algebraic
   construction of associated functions of nondiagonalizable models with anharmonic oscillator
   complex interaction", arXiv:2111.01617 (v1), https://arxiv.org/abs/2111.01617. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01617.Operators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Compactly Supported Wirtinger Integration by Parts and `P₂`-Pseudo-Hermiticity

This module proves planar Wirtinger integration by parts on compactly supported smooth functions
and deduces formal `P₂`-pseudo-Hermiticity (equivalently `P₂T`-Hermiticity) of `hamiltonianOp a F`
on compactly supported `SmoothPlane` test functions (Section 3.1 of `arXiv:2111.01617v3`).

## Main declarations

- `Papers.«arxiv-2111.01617».integral_dz_eq_zero_of_hasCompactSupport`:
  `∫ z : ℂ, dz u z = 0` for compactly supported `u : SmoothPlane`.
- `Papers.«arxiv-2111.01617».integral_dzBar_eq_zero_of_hasCompactSupport`:
  `∫ z : ℂ, dzBar u z = 0` for compactly supported `u : SmoothPlane`.
- `Papers.«arxiv-2111.01617».pseudoHermitian_compactSupport`: formal `P₂`-pseudo-Hermiticity of
  `hamiltonianOp a F` for real `a` and real-coefficient `F`.

## Source correspondence

- `main.tex`, Section 3.1 (`\label{eq:sp}`).
-/

public section

namespace Papers.arxiv_2111_01617

open Complex Polynomial MeasureTheory
open scoped ComplexConjugate Topology

private lemma deriv_real_slice_re (u : SmoothPlane) (y : ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ u ((t : ℂ) + (y : ℂ) * I))
      (fderiv ℝ (u : ℂ → ℂ) ((x : ℂ) + (y : ℂ) * I) 1) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt).add_const ((y : ℂ) * I)
  exact (u.differentiableAt _).hasFDerivAt.comp_hasDerivAt x h1

private lemma deriv_real_slice_im (u : SmoothPlane) (x : ℝ) (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u ((x : ℂ) + (s : ℂ) * I))
      (fderiv ℝ (u : ℂ → ℂ) ((x : ℂ) + (y : ℂ) * I) I) y := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * I) I y := by
    have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * I) (1 * I) y :=
      ((Complex.ofRealCLM.hasFDerivAt (x := y)).hasDerivAt).mul_const I
    simpa using hmul.const_add (x : ℂ)
  exact (u.differentiableAt _).hasFDerivAt.comp_hasDerivAt y h1

private lemma slice_integral_deriv_eq_zero {g g' : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t) (hcont : Continuous g')
    (hzero : ∀ t : ℝ, R ≤ |t| → g t = 0) :
    ∫ t : ℝ, g' t = 0 := by
  have hzero' : ∀ t : ℝ, R < |t| → g' t = 0 := by
    intro t ht
    have hev : g =ᶠ[𝓝 t] 0 := by
      have hopen : IsOpen {s : ℝ | R < |s|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact hzero s hs.le
    simpa using (hev.deriv_eq.symm.trans (hderiv t).deriv).symm
  have hsupp : ∀ t : ℝ, t ∉ Set.Icc (-2 * R) (2 * R) → g' t = 0 := by
    intro t ht
    apply hzero'
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h <;> linarith [le_abs_self t, neg_le_abs t]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hcont.intervalIntegrable _ _)]
  have hR1 : R ≤ |-2 * R| := by rw [abs_of_neg (by linarith)]; linarith
  have hR2 : R ≤ |2 * R| := by rw [abs_of_pos (by linarith)]; linarith
  rw [hzero (2 * R) hR2, hzero (-2 * R) hR1, sub_zero]

private lemma integrable_fderiv_realProd (u : SmoothPlane) (hu : HasCompactSupport (u : ℂ → ℂ))
    (v : ℂ) :
    Integrable (fun p : ℝ × ℝ ↦ fderiv ℝ (u : ℂ → ℂ) (Complex.equivRealProd.symm p) v) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      fderiv ℝ (u : ℂ → ℂ) (Complex.equivRealProd.symm p) v) :=
    ((u.contDiff.continuous_fderiv (by simp)).comp
      Complex.equivRealProdCLM.symm.continuous).clm_apply continuous_const
  obtain ⟨R, _, hball⟩ := (hu.isCompact).isBounded.subset_ball_lt 0 (0 : ℂ)
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R) ?_)
  intro p hp
  rw [Function.mem_support] at hp
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  rw [not_le] at hlt
  have hnorm : R ≤ ‖Complex.equivRealProd.symm p‖ := by
    have h1 : |p.1| ≤ ‖(p.1 : ℂ) + (p.2 : ℂ) * I‖ := by
      rw [Complex.norm_add_mul_I, ← Real.sqrt_sq_eq_abs p.1]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg p.2))
    have h2 : |p.2| ≤ ‖(p.1 : ℂ) + (p.2 : ℂ) * I‖ := by
      rw [Complex.norm_add_mul_I, ← Real.sqrt_sq_eq_abs p.2]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg p.1))
    have heq : ‖p‖ ≤ ‖Complex.equivRealProd.symm p‖ := by
      rw [Complex.equivRealProd_symm_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le h1 h2
    linarith [heq]
  have hnot : Complex.equivRealProd.symm p ∉ tsupport (u : ℂ → ℂ) := fun hmem ↦
    not_lt_of_ge hnorm (mem_ball_zero_iff.mp (hball hmem))
  have hev : (u : ℂ → ℂ) =ᶠ[𝓝 (Complex.equivRealProd.symm p)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfd : fderiv ℝ (u : ℂ → ℂ) (Complex.equivRealProd.symm p) = 0 := by
    rw [hev.fderiv_eq]; simp
  exact hp (by rw [hfd]; simp)

private lemma integral_fderiv_dir_eq_zero (u : SmoothPlane) (hu : HasCompactSupport (u : ℂ → ℂ))
    (v : ℂ) (hv : v = 1 ∨ v = I) :
    ∫ z : ℂ, fderiv ℝ (u : ℂ → ℂ) z v = 0 := by
  have hint := integrable_fderiv_realProd u hu v
  have hvol : ∫ z : ℂ, fderiv ℝ (u : ℂ → ℂ) z v =
      ∫ p : ℝ × ℝ, fderiv ℝ (u : ℂ → ℂ) (Complex.equivRealProd.symm p) v := by
    have hcomp := Complex.volume_preserving_equiv_real_prod.integral_comp'
      (fun p : ℝ × ℝ ↦ fderiv ℝ (u : ℂ → ℂ) (Complex.equivRealProd.symm p) v)
    simpa [Complex.measurableEquivRealProd] using hcomp
  rw [hvol]
  obtain ⟨R, hR, hball⟩ := (hu.isCompact).isBounded.subset_ball_lt 0 (0 : ℂ)
  have hvanish : ∀ x y : ℝ, R ≤ |x| ∨ R ≤ |y| → u ((x : ℂ) + (y : ℂ) * I) = 0 := by
    intro x y hxy
    have hnorm : R ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
      have hx : |x| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
        rw [Complex.norm_add_mul_I, ← Real.sqrt_sq_eq_abs x]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y))
      have hy : |y| ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
        rw [Complex.norm_add_mul_I, ← Real.sqrt_sq_eq_abs y]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg x))
      rcases hxy with hx' | hy' <;> linarith
    have hnot : (x : ℂ) + (y : ℂ) * I ∉ tsupport (u : ℂ → ℂ) := fun hmem ↦
      not_lt_of_ge hnorm (mem_ball_zero_iff.mp (hball hmem))
    exact image_eq_zero_of_notMem_tsupport hnot
  rcases hv with rfl | rfl
  · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _
      (by rwa [← MeasureTheory.Measure.volume_eq_prod])]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hcont : Continuous (fun x : ℝ ↦
        fderiv ℝ (u : ℂ → ℂ) ((x : ℂ) + (y : ℂ) * I) 1) :=
      ((u.contDiff.continuous_fderiv (by simp)).comp
        (Complex.ofRealCLM.continuous.add continuous_const)).clm_apply continuous_const
    simpa [Complex.equivRealProd_symm_apply] using
      slice_integral_deriv_eq_zero hR (deriv_real_slice_re u y) hcont
        (fun x hx ↦ hvanish x y (Or.inl hx))
  · rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod _
      (by rwa [← MeasureTheory.Measure.volume_eq_prod])]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hcont : Continuous (fun y : ℝ ↦
        fderiv ℝ (u : ℂ → ℂ) ((x : ℂ) + (y : ℂ) * I) I) :=
      ((u.contDiff.continuous_fderiv (by simp)).comp
        (continuous_const.add (Complex.ofRealCLM.continuous.mul continuous_const))).clm_apply
          continuous_const
    simpa [Complex.equivRealProd_symm_apply] using
      slice_integral_deriv_eq_zero hR (deriv_real_slice_im u x) hcont
        (fun y hy ↦ hvanish x y (Or.inr hy))

private lemma integrable_fderiv_complex (u : SmoothPlane) (hu : HasCompactSupport (u : ℂ → ℂ))
    (v : ℂ) :
    Integrable (fun z : ℂ ↦ fderiv ℝ (u : ℂ → ℂ) z v) := by
  have h1 := integrable_fderiv_realProd u hu v
  have hfun : (fun p : ℝ × ℝ ↦ fderiv ℝ (u : ℂ → ℂ) (Complex.equivRealProd.symm p) v) =
      (fun z : ℂ ↦ fderiv ℝ (u : ℂ → ℂ) z v) ∘ Complex.measurableEquivRealProd.symm := rfl
  rw [hfun] at h1
  exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding).mp h1

/-- Integral of `∂_z u` over `ℂ` vanishes for compactly supported `u : SmoothPlane`. -/
theorem integral_dz_eq_zero_of_hasCompactSupport (u : SmoothPlane)
    (hu : HasCompactSupport (u : ℂ → ℂ)) :
    ∫ z : ℂ, dz u z = 0 := by
  have hi1 := integrable_fderiv_complex u hu 1
  have hiI := integrable_fderiv_complex u hu I
  have heq : (fun z : ℂ ↦ dz u z) =
      fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (u : ℂ → ℂ) z 1 - I * fderiv ℝ (u : ℂ → ℂ) z I) := by
    ext z
    rw [dz_apply, Complex.planarWirtingerDeriv_eq_fderiv]
  rw [heq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub hi1 (hiI.const_mul I), MeasureTheory.integral_const_mul,
    integral_fderiv_dir_eq_zero u hu 1 (Or.inl rfl),
    integral_fderiv_dir_eq_zero u hu I (Or.inr rfl)]
  simp

/-- Integral of `∂_{\bar z} u` over `ℂ` vanishes for compactly supported `u : SmoothPlane`. -/
theorem integral_dzBar_eq_zero_of_hasCompactSupport (u : SmoothPlane)
    (hu : HasCompactSupport (u : ℂ → ℂ)) :
    ∫ z : ℂ, dzBar u z = 0 := by
  have hi1 := integrable_fderiv_complex u hu 1
  have hiI := integrable_fderiv_complex u hu I
  have heq : (fun z : ℂ ↦ dzBar u z) =
      fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (u : ℂ → ℂ) z 1 + I * fderiv ℝ (u : ℂ → ℂ) z I) := by
    ext z
    rw [dzBar_apply, Complex.planarWirtingerDerivBar_eq_fderiv]
  rw [heq, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add hi1 (hiI.const_mul I), MeasureTheory.integral_const_mul,
    integral_fderiv_dir_eq_zero u hu 1 (Or.inl rfl),
    integral_fderiv_dir_eq_zero u hu I (Or.inr rfl)]
  simp

private lemma hasCompactSupport_dz {f : SmoothPlane}
    (hf : HasCompactSupport (f : ℂ → ℂ)) :
    HasCompactSupport (dz f : ℂ → ℂ) := by
  refine HasCompactSupport.of_support_subset_isCompact hf.isCompact ?_
  intro z hz
  rw [Function.mem_support] at hz
  by_contra hnot
  have hev : (f : ℂ → ℂ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hdz : dz f z = 0 := by
    rw [dz_apply, Complex.planarWirtingerDeriv_eq_fderiv, hev.fderiv_eq]
    simp
  exact hz hdz

private lemma hasCompactSupport_dzBar {f : SmoothPlane}
    (hf : HasCompactSupport (f : ℂ → ℂ)) :
    HasCompactSupport (dzBar f : ℂ → ℂ) := by
  refine HasCompactSupport.of_support_subset_isCompact hf.isCompact ?_
  intro z hz
  rw [Function.mem_support] at hz
  by_contra hnot
  have hev : (f : ℂ → ℂ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hdz : dzBar f z = 0 := by
    rw [dzBar_apply, Complex.planarWirtingerDerivBar_eq_fderiv, hev.fderiv_eq]
    simp
  exact hz hdz

private lemma integrable_smooth_mul_left (g f : SmoothPlane)
    (hf : HasCompactSupport (f : ℂ → ℂ)) :
    Integrable (fun z : ℂ ↦ (g * f) z) := by
  have hcont : Continuous (g * f : ℂ → ℂ) := (g * f).contDiff.continuous
  exact hcont.integrable_of_hasCompactSupport hf.mul_left

/-- Formal `P₂`-pseudo-Hermiticity (equivalently `P₂T`-Hermiticity) of `hamiltonianOp a F` on
compactly supported smooth functions when `a` and the coefficients of `F` are real. -/
theorem pseudoHermitian_compactSupport {a : ℂ} {F : Polynomial ℂ} (ha : a.im = 0)
    (hF : ∀ k, (F.coeff k).im = 0) (f g : SmoothPlane)
    (hf : HasCompactSupport (f : ℂ → ℂ)) :
    ∫ z : ℂ, conj (p2Op g z) * hamiltonianOp a F f z =
      ∫ z : ℂ, conj (p2Op (hamiltonianOp a F g) z) * f z := by
  have hp2 (h : SmoothPlane) (z : ℂ) : conj (p2Op h z) = p2TOp h z := by
    simp [p2Op_apply, p2TOp_apply]
  have hcomm_L : (fun z : ℂ ↦ conj (p2Op g z) * hamiltonianOp a F f z) =
      fun z ↦ p2TOp g z * hamiltonianOp a F f z := by
    ext z; rw [hp2 g z]
  have hcomm_R : (fun z : ℂ ↦ conj (p2Op (hamiltonianOp a F g) z) * f z) =
      fun z ↦ hamiltonianOp a F (p2TOp g) z * f z := by
    ext z; rw [hp2 (hamiltonianOp a F g) z, p2TOp_hamiltonianOp ha hF]
  rw [hcomm_L, hcomm_R]
  have hfbar : HasCompactSupport (dzBar f : ℂ → ℂ) := hasCompactSupport_dzBar hf
  have hfdz : HasCompactSupport (dz (dzBar f) : ℂ → ℂ) := hasCompactSupport_dz hfbar
  have hibp1 : ∫ z : ℂ, dz (p2TOp g * dzBar f) z = 0 :=
    integral_dz_eq_zero_of_hasCompactSupport _ hfbar.mul_left
  have hibp2 : ∫ z : ℂ, dzBar (dz (p2TOp g) * f) z = 0 :=
    integral_dzBar_eq_zero_of_hasCompactSupport _ hf.mul_left
  have hstep1 : ∫ z : ℂ, (p2TOp g * dz (dzBar f)) z =
      -∫ z : ℂ, (dz (p2TOp g) * dzBar f) z := by
    have hleib : (fun z : ℂ ↦ dz (p2TOp g * dzBar f) z) =
        fun z ↦ (p2TOp g * dz (dzBar f)) z + (dz (p2TOp g) * dzBar f) z := by
      ext z; simp [Derivation.leibniz, smul_eq_mul]; ring
    have hiA := integrable_smooth_mul_left (p2TOp g) (dz (dzBar f)) hfdz
    have hiB := integrable_smooth_mul_left (dz (p2TOp g)) (dzBar f) hfbar
    rw [hleib, MeasureTheory.integral_add hiA hiB] at hibp1
    exact eq_neg_of_add_eq_zero_left hibp1
  have hstep2 : ∫ z : ℂ, (dz (p2TOp g) * dzBar f) z =
      -∫ z : ℂ, (dzBar (dz (p2TOp g)) * f) z := by
    have hleib : (fun z : ℂ ↦ dzBar (dz (p2TOp g) * f) z) =
        fun z ↦ (dz (p2TOp g) * dzBar f) z + (dzBar (dz (p2TOp g)) * f) z := by
      ext z; simp [Derivation.leibniz, smul_eq_mul]; ring
    have hiA := integrable_smooth_mul_left (dz (p2TOp g)) (dzBar f) hfbar
    have hiB := integrable_smooth_mul_left (dzBar (dz (p2TOp g))) f hf
    rw [hleib, MeasureTheory.integral_add hiA hiB] at hibp2
    exact eq_neg_of_add_eq_zero_left hibp2
  have hlap_ibp : ∫ z : ℂ, (p2TOp g * dz (dzBar f)) z =
      ∫ z : ℂ, (dz (dzBar (p2TOp g)) * f) z := by
    rw [hstep1, hstep2, neg_neg, dz_dzBar_comm]
  let V : SmoothPlane :=
    (4 * a ^ 2) • (zCoord * zBarCoord) +
      (4 * a) • (zBarCoord * polyZBar (Polynomial.derivative F))
  have hi_kinL : Integrable (fun z : ℂ ↦ (-4 : ℂ) * (p2TOp g * dz (dzBar f)) z) :=
    (integrable_smooth_mul_left (p2TOp g) (dz (dzBar f)) hfdz).const_mul (-4 : ℂ)
  have hi_kinR : Integrable (fun z : ℂ ↦ (-4 : ℂ) * (dz (dzBar (p2TOp g)) * f) z) :=
    (integrable_smooth_mul_left (dz (dzBar (p2TOp g))) f hf).const_mul (-4 : ℂ)
  have hi_pot : Integrable (fun z : ℂ ↦ (p2TOp g * V * f) z) :=
    integrable_smooth_mul_left (p2TOp g * V) f hf
  have hL : (fun z : ℂ ↦ p2TOp g z * hamiltonianOp a F f z) =
      fun z ↦ (-4 : ℂ) * (p2TOp g * dz (dzBar f)) z + (p2TOp g * V * f) z := by
    ext z; simp [V, hamiltonianOp_apply]; ring
  have hR : (fun z : ℂ ↦ hamiltonianOp a F (p2TOp g) z * f z) =
      fun z ↦ (-4 : ℂ) * (dz (dzBar (p2TOp g)) * f) z + (p2TOp g * V * f) z := by
    ext z; simp [V, hamiltonianOp_apply]; ring
  rw [hL, hR, MeasureTheory.integral_add hi_kinL hi_pot,
    MeasureTheory.integral_add hi_kinR hi_pot, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hlap_ibp]

end Papers.arxiv_2111_01617
