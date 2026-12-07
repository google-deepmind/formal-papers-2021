module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00355.TimeFractionalSystem
public import Papers.arxiv_2105_00355.DiscreteConvolution
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Analysis.DifferenceEquation.LatticeDifferential.BesselKernel
import Papers.arxiv_2105_00355.DiscreteFourier
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Analytic Semigroup, Discrete Heat Kernel, and Wiener $\ell_1$ Kernel Calculus

Discrete heat kernel $K(x, z)$, 1D modified Bessel integral representation and counterexample for
eq. `ModifiedBessel`, closed Bessel product formula (`ClosedFormulaBessel`), discrete convolution
representation of $\exp(t e^{i\theta} \Delta_h)$, arbitrary-target discrete Fourier inversion,
scalar Wiener $\ell_1$ convolution algebra, and $\ell_1$ convolution kernels for
$(-\Delta_h)^\sigma$ and $\exp(-t e^{i\theta}(-\Delta_h)^\alpha)$ from Section 4.1 of Nelson
Faustino, *On fractional semidiscrete Dirac operators of Lévy-Leblond type*
(`arXiv:2105.00355v2`), under standard Lean axioms.

## Source correspondence

* Section 4.1, eqs. `discreteConvolutionHeat`, `IntegralDiscreteHeat`, `ClosedFormulaBessel`,
  `ModifiedBessel` (`LevyLeblond_Preprint.tex:687-734`): `discreteHeatKernel`,
  `complex_besselI_int_eq_integral`, `modifiedBessel_eq_counterexample`,
  `discreteHeatKernel_eq_besselI_prod`,
  `fractionalSemigroup_one_eq_discreteConv_discreteHeatKernel`,
  `IsRapidDecayLattice.fractionalSemigroup_one`.
* Scalar Wiener $\ell_1$ convolution algebra and $\ell_1$ heat-kernel identity approximation:
  `scalarUnit`, `scalarConv`, `tsum_norm_discreteHeatKernel_sub_scalarUnit_le`,
  `discreteFourier_scalarConv`, `IsRapidDecayLattice.scalarConv`.

## Formalization Notes

* Section 4.1, eq. `ModifiedBessel` (`LevyLeblond_Preprint.tex:707`, `arXiv:2105.00355v2`) writes
  $I_k(z) = \frac{1}{\pi}\int_0^\pi e^{z\cos\omega} e^{-ik\omega}\,d\omega$, omitting the negative
  half $[-\pi, 0]$ (or $\cos(k\omega)$ projection). `modifiedBessel_eq_counterexample` exhibits the
  failure at $k = 1, z = 0$, while `complex_besselI_int_eq_integral` proves the repaired identity
  with $\frac{1}{2\pi}\int_{-\pi}^\pi$.
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter Set PaperLib

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h

/-! ### 1. Brillouin-Zone Fubini, Discrete Heat Kernel, and Bessel Formula -/

private theorem setIntegral_brillouinZone_prod {n : ℕ} {h : ℝ} (hh : 0 < h)
    (f : Fin n → ℝ → ℂ) :
    ∫ ξ in brillouinZone n h, (∏ j : Fin n, f j (ξ.ofLp j)) =
      ∏ j : Fin n, ∫ u in (-(Real.pi / h))..(Real.pi / h), f j u := by
  let a : ℝ := -(Real.pi / h)
  let b : ℝ := Real.pi / h
  have hab : a ≤ b := by dsimp [a, b]; have := div_pos Real.pi_pos hh; linarith
  let e : Rn n ≃ᵐ (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hmp : MeasurePreserving e (volume : Measure (Rn n)) (volume : Measure (Fin n → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hpre : e ⁻¹' (Set.univ.pi fun _ : Fin n ↦ Set.Ioc a b) = brillouinZone n h := by
    ext ξ; simp [e, mem_brillouinZone_iff, a, b]
  have hmap_res : Measure.map e ((volume : Measure (Rn n)).restrict (brillouinZone n h)) =
      (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ ↦ Set.Ioc a b) := by
    refine Measure.ext fun t ht ↦ ?_
    have hbox : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ Set.Ioc a b) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    rw [Measure.map_apply e.measurable ht, Measure.restrict_apply (e.measurable ht),
      Measure.restrict_apply ht, ← hpre, ← Set.preimage_inter,
      hmp.measure_preimage (ht.inter hbox).nullMeasurableSet]
  have hint := (integral_map_equiv e (μ := (volume : Measure (Rn n)).restrict (brillouinZone n h))
    (fun u : Fin n → ℝ ↦ ∏ j, f j (u j))).symm
  have hcoe : (fun ξ : Rn n ↦ ∏ j, f j (e ξ j)) = fun ξ : Rn n ↦ ∏ j, f j (ξ.ofLp j) := rfl
  rw [hcoe, hmap_res] at hint
  rw [hint]
  change ∫ u : Fin n → ℝ, ∏ j, f j (u j) ∂((Measure.pi fun _ ↦ volume).restrict
    (Set.univ.pi fun _ ↦ Set.Ioc a b)) = _
  rw [Measure.restrict_pi_pi, MeasureTheory.integral_fintype_prod_eq_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_of_le hab]

/-- Discrete heat kernel $K(x, z) = (2\pi)^{-n} \int_{Q_h} e^{-z d_h(\xi)^2 - i x \cdot \xi}\,
d\xi$ on $h\mathbb{Z}^n$ (`LevyLeblond_Preprint.tex:699`). -/
noncomputable def discreteHeatKernel {n : ℕ} (h : ℝ) (z : ℂ) (x : latticeSubgroup n h) : ℂ :=
  (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) * ∫ ξ in brillouinZone n h,
    Complex.exp (-z * (laplacianSymbol h ξ : ℂ)) *
      Complex.exp (-Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ))

/-- Unfolding equation for `discreteHeatKernel`. -/
theorem discreteHeatKernel_def {n : ℕ} (h : ℝ) (z : ℂ) (x : latticeSubgroup n h) :
    discreteHeatKernel h z x = (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) *
      ∫ ξ in brillouinZone n h, Complex.exp (-z * (laplacianSymbol h ξ : ℂ)) *
        Complex.exp (-Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) := by
  rfl

@[simp, grind =] theorem discreteHeatKernel_apply {n : ℕ} (h : ℝ) (z : ℂ)
    (x : latticeSubgroup n h) :
    discreteHeatKernel h z x = (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) *
      ∫ ξ in brillouinZone n h, Complex.exp (-z * (laplacianSymbol h ξ : ℂ)) *
        Complex.exp (-Complex.I * (@inner ℝ _ _ (x : EuclideanSpace ℝ (Fin n)) ξ : ℂ)) := by
  rfl

/-- Repaired 1D integer-order modified Bessel integral representation on $[-\pi, \pi]$
(`LevyLeblond_Preprint.tex:707`):
$I_k(z) = \frac{1}{2\pi}\int_{-\pi}^\pi e^{z\cos u} e^{-iku}\,du$. -/
theorem complex_besselI_int_eq_integral (k : ℤ) (z : ℂ) :
    Complex.besselI (k : ℂ) z = (2 * Real.pi : ℂ)⁻¹ * ∫ u in (-Real.pi)..Real.pi,
      Complex.exp (z * Complex.cos u) * Complex.exp (-Complex.I * (k : ℂ) * u) := by
  let g : ℝ → ℂ := fun u ↦
    Complex.exp (z * Complex.cos u) * Complex.exp (-Complex.I * (k : ℂ) * u)
  have hg : Continuous g := by fun_prop
  have hsplit : ∫ u in (-Real.pi)..Real.pi, g u =
      (∫ u in (-Real.pi)..0, g u) + ∫ u in (0 : ℝ)..Real.pi, g u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-Real.pi) 0) (hg.intervalIntegrable 0 Real.pi)).symm
  have hneg : ∫ u in (-Real.pi)..0, g u = ∫ u in (0 : ℝ)..Real.pi,
      Complex.exp (z * Complex.cos u) * Complex.exp (Complex.I * (k : ℂ) * u) := by
    have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) g).symm
    rw [neg_zero] at h
    rw [h]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [g, Complex.cos_neg]
  have hcomb : ∫ u in (0 : ℝ)..Real.pi,
        (Complex.exp (z * Complex.cos u) * Complex.exp (Complex.I * (k : ℂ) * u) + g u) =
      2 * ∫ u in (0 : ℝ)..Real.pi, Complex.exp (z * Complex.cos u) * Complex.cos (k * u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [g]
    have hcos : Complex.cos ((k : ℂ) * u) =
        (Complex.exp (Complex.I * (k : ℂ) * u) + Complex.exp (-Complex.I * (k : ℂ) * u)) / 2 := by
      rw [Complex.cos, show (k : ℂ) * u * Complex.I = Complex.I * k * u by ring,
        show -((k : ℂ) * u) * Complex.I = -Complex.I * k * u by ring]
    rw [hcos]; ring
  rw [hsplit, hneg, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (z * Complex.cos u) * Complex.exp (Complex.I * (k : ℂ) * u)).intervalIntegrable
      0 Real.pi)
    (hg.intervalIntegrable 0 Real.pi), hcomb, Complex.besselI_int_eq_integral]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Explicit counterexample (`Erratum 4`) showing that the literal half-range integral
$\frac{1}{\pi}\int_0^\pi e^{z\cos u}e^{-iku}\,du$ in eq. `ModifiedBessel`
(`LevyLeblond_Preprint.tex:707`, `arXiv:2105.00355v2`) fails at $k = 1, z = 0$. -/
theorem modifiedBessel_eq_counterexample :
    Complex.besselI (1 : ℂ) 0 ≠ (Real.pi : ℂ)⁻¹ * ∫ u in (0 : ℝ)..Real.pi,
      Complex.exp ((0 : ℂ) * Complex.cos u) * Complex.exp (-Complex.I * (1 : ℂ) * u) := by
  have hlhs : Complex.besselI (1 : ℂ) 0 = 0 := by simp [Complex.besselI_zero]
  have hrhs_int : ∫ u in (0 : ℝ)..Real.pi,
      Complex.exp ((0 : ℂ) * Complex.cos u) * Complex.exp (-Complex.I * (1 : ℂ) * u) =
      -2 * Complex.I := by
    have hsimp : ∫ u in (0 : ℝ)..Real.pi,
        Complex.exp ((0 : ℂ) * Complex.cos u) * Complex.exp (-Complex.I * (1 : ℂ) * u) =
        ∫ u in (0 : ℝ)..Real.pi, Complex.exp (-Complex.I * (u : ℂ)) := by
      refine intervalIntegral.integral_congr fun u _ ↦ by simp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ Complex.I * Complex.exp (-Complex.I * (u : ℂ)))
      (f' := fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ)))
      (a := 0) (b := Real.pi)
      (fun u _ ↦ by
        have hd1 : HasDerivAt (fun x : ℝ ↦ -Complex.I * (x : ℂ)) (-Complex.I) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-Complex.I)
        refine (hd1.cexp.const_mul Complex.I).congr_deriv ?_
        calc Complex.I * (Complex.exp (-Complex.I * (u : ℂ)) * -Complex.I)
            = -(Complex.I * Complex.I) * Complex.exp (-Complex.I * (u : ℂ)) := by ring
          _ = Complex.exp (-Complex.I * (u : ℂ)) := by rw [Complex.I_mul_I, neg_neg, one_mul])
      ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ))).intervalIntegrable
        0 Real.pi)
    rw [hsimp, hftc]
    have hpi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hpi]; ring
  rw [hlhs, hrhs_int]
  intro h0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2I : (-2 * Complex.I : ℂ) = 0 := by
    calc (-2 * Complex.I : ℂ) = (Real.pi : ℂ) * ((Real.pi : ℂ)⁻¹ * (-2 * Complex.I)) := by
          field_simp [hpi]
      _ = 0 := by rw [← h0, mul_zero]
  have hre : ((-2 * Complex.I : ℂ)).im = 0 := by rw [h2I]; simp
  norm_num at hre

/-- Closed modified Bessel product formula for the discrete heat kernel
(`LevyLeblond_Preprint.tex:703`, eq. `ClosedFormulaBessel`). -/
theorem discreteHeatKernel_eq_besselI_prod {n : ℕ} {h : ℝ} (hh : 0 < h) (z : ℂ)
    (x : latticeSubgroup n h) :
    discreteHeatKernel h z x = ((h : ℂ) ^ (-(n : ℤ))) *
      Complex.exp (-(2 * (n : ℂ) * z) / (h : ℂ) ^ 2) *
      ∏ j : Fin n, Complex.besselI (((latticeEquiv n hh).symm x j : ℤ) : ℂ)
        (2 * z / (h : ℂ) ^ 2) := by
  let k : Fin n → ℤ := (latticeEquiv n hh).symm x
  let w : ℂ := 2 * z / (h : ℂ) ^ 2
  have hprod_int : ∫ ξ in brillouinZone n h,
      Complex.exp (-z * (laplacianSymbol h ξ : ℂ)) *
        Complex.exp (-Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ)) =
      ∏ j : Fin n, ∫ u in (-(Real.pi / h))..(Real.pi / h),
        Complex.exp (-w * (1 - Complex.cos (h * u))) *
          Complex.exp (-Complex.I * (k j : ℂ) * (h * u)) := by
    rw [← setIntegral_brillouinZone_prod hh]
    refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
    rw [laplacianSymbol_eq_sum_one_sub_cos, PiLp.inner_apply, Complex.ofReal_sum,
      Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, Complex.exp_sum, Complex.exp_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cos, ← mul_latticeEquiv_symm n hh x j]
    congr 1 <;> [congr 1; congr 1] <;> push_cast <;> (try dsimp [w]) <;> ring
  have hcoord (j : Fin n) :
      ∫ u in (-(Real.pi / h))..(Real.pi / h),
        Complex.exp (-w * (1 - Complex.cos (h * u))) *
          Complex.exp (-Complex.I * (k j : ℂ) * (h * u)) =
      (h : ℂ)⁻¹ * (2 * Real.pi : ℂ) * Complex.exp (-w) * Complex.besselI (k j : ℂ) w := by
    let φ : ℝ → ℂ := fun v ↦ Complex.exp (-w * (1 - Complex.cos v)) *
      Complex.exp (-Complex.I * (k j : ℂ) * v)
    have hcomp : ∫ u in (-(Real.pi / h))..(Real.pi / h), φ (h * u) =
        h⁻¹ • ∫ v in (h * -(Real.pi / h))..(h * (Real.pi / h)), φ v :=
      intervalIntegral.integral_comp_mul_left φ hh.ne'
    have hpull : ∫ v in (-Real.pi)..Real.pi, φ v = Complex.exp (-w) *
        ∫ v in (-Real.pi)..Real.pi,
          Complex.exp (w * Complex.cos v) * Complex.exp (-Complex.I * (k j : ℂ) * v) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      dsimp [φ]; rw [← mul_assoc]; congr 1; rw [← Complex.exp_add]; congr 1; ring
    have hpi2 : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hint_eq : ∫ v in (-Real.pi)..Real.pi,
        Complex.exp (w * Complex.cos v) * Complex.exp (-Complex.I * (k j : ℂ) * v) =
        (2 * Real.pi : ℂ) * Complex.besselI (k j : ℂ) w := by
      rw [complex_besselI_int_eq_integral (k j) w]; field_simp [hpi2]
    have hφ : (fun u : ℝ ↦ Complex.exp (-w * (1 - Complex.cos (h * u))) *
        Complex.exp (-Complex.I * (k j : ℂ) * (h * u))) = fun u : ℝ ↦ φ (h * u) := by
      ext u; dsimp [φ]; push_cast; rfl
    rw [hφ, hcomp, show h * -(Real.pi / h) = -Real.pi by field_simp [hh.ne'],
      show h * (Real.pi / h) = Real.pi by field_simp [hh.ne'], hpull, hint_eq,
      Complex.real_smul, Complex.ofReal_inv]; ring
  rw [discreteHeatKernel_def, hprod_int]
  simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hc2pi : (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) * (2 * Real.pi : ℂ) ^ n = 1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_add Real.two_pi_pos, neg_add_cancel,
      Real.rpow_zero, Complex.ofReal_one]
  have hexp : Complex.exp (-w) ^ n = Complex.exp (-(2 * (n : ℂ) * z) / (h : ℂ) ^ 2) := by
    rw [← Complex.exp_nat_mul]; congr 1; dsimp [w]; ring
  have hch : (h : ℂ)⁻¹ ^ n = (h : ℂ) ^ (-(n : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
  rw [← mul_pow (2 : ℂ) (Real.pi : ℂ) n]
  calc (((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) * ((h : ℂ)⁻¹ ^ n * (2 * Real.pi : ℂ) ^ n *
        Complex.exp (-w) ^ n * ∏ j : Fin n, Complex.besselI (k j : ℂ) w)
      = ((((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) : ℂ) * (2 * Real.pi : ℂ) ^ n) *
          ((h : ℂ)⁻¹ ^ n * Complex.exp (-w) ^ n) *
          ∏ j : Fin n, Complex.besselI (k j : ℂ) w := by ring
    _ = ((h : ℂ) ^ (-(n : ℤ))) * Complex.exp (-(2 * (n : ℂ) * z) / (h : ℂ) ^ 2) *
          ∏ j : Fin n, Complex.besselI (k j : ℂ) w := by rw [hc2pi, one_mul, hch, hexp]

/-- Product factorization of `discreteHeatKernel` in terms of `Lattice.complexHeatKernel`. -/
theorem discreteHeatKernel_eq_complexHeatKernel_prod {n : ℕ} {h : ℝ} (hh : 0 < h) (z : ℂ)
    (x : latticeSubgroup n h) :
    discreteHeatKernel h z x = (h : ℂ) ^ (-(n : ℤ)) *
      ∏ j : Fin n,
        Lattice.complexHeatKernel 1 ((latticeEquiv n hh).symm x j) (z / (h : ℂ) ^ 2) := by
  rw [discreteHeatKernel_eq_besselI_prod hh z x]
  simp_rw [Lattice.complexHeatKernel_def, mul_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Complex.exp_nat_mul,
    show (n : ℂ) * (-2 * (z / (h : ℂ) ^ 2)) = -(2 * (n : ℂ) * z) / (h : ℂ) ^ 2 by ring,
    show 2 * (z / (h : ℂ) ^ 2) = 2 * z / (h : ℂ) ^ 2 by ring, mul_assoc]

/-- Real product factorization of `discreteHeatKernel h (s : ℂ)` via `Lattice.heatKernel`. -/
theorem discreteHeatKernel_ofReal_eq_heatKernel_prod {n : ℕ} {h : ℝ} (hh : 0 < h) (s : ℝ)
    (x : latticeSubgroup n h) :
    discreteHeatKernel h (s : ℂ) x = ((h ^ (-(n : ℤ)) *
      ∏ j : Fin n, Lattice.heatKernel 1 ((latticeEquiv n hh).symm x j) (s / h ^ 2) : ℝ) : ℂ) := by
  rw [discreteHeatKernel_eq_complexHeatKernel_prod hh (s : ℂ) x, Complex.ofReal_mul,
    Complex.ofReal_zpow, Complex.ofReal_prod]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Lattice.complexHeatKernel_ofReal 1 _ (s / h ^ 2)]; push_cast; rfl

private theorem hasSum_pi_prod_complex {n : ℕ}
    (f : Fin n → ℤ → ℂ) (hf_norm : ∀ j, Summable (fun m : ℤ ↦ ‖f j m‖))
    (s : Fin n → ℂ) (hf : ∀ j, HasSum (f j) (s j)) :
    HasSum (fun k : Fin n → ℤ ↦ ∏ j : Fin n, f j (k j)) (∏ j : Fin n, s j) ∧
      Summable (fun k : Fin n → ℤ ↦ ∏ j : Fin n, ‖f j (k j)‖) := by
  induction n with
  | zero =>
    exact ⟨by simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact hasSum_unique _,
      by simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact Summable.of_finite⟩
  | succ n ih =>
    obtain ⟨ih_sum, ih_norm⟩ := ih (fun j ↦ f j.succ) (fun j ↦ hf_norm j.succ)
      (fun j ↦ s j.succ) (fun j ↦ hf j.succ)
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
    have hprod_norm : Summable (fun p : ℤ × (Fin n → ℤ) ↦
        ‖f 0 p.1‖ * ‖∏ j : Fin n, f j.succ (p.2 j)‖) :=
      ((hf_norm 0).mul_of_nonneg ih_norm (fun _ ↦ norm_nonneg _)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).congr fun p ↦ by rw [norm_prod]
    have hprod_sum : HasSum (fun p : ℤ × (Fin n → ℤ) ↦
        f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) (s 0 * ∏ j : Fin n, s j.succ) :=
      (hf 0).mul ih_sum (Summable.of_norm_bounded hprod_norm fun p ↦ (norm_mul _ _).le)
    refine ⟨?_, ?_⟩
    · rw [← e.hasSum_iff, Fin.prod_univ_succ]
      exact hprod_sum.congr_fun fun p ↦ by simp [e, Fin.prod_univ_succ]
    · rw [← e.summable_iff]
      exact ((hf_norm 0).mul_of_nonneg ih_norm (fun _ ↦ norm_nonneg _)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).congr fun p ↦ by
          simp [e, Fin.prod_univ_succ]

private theorem summable_norm_1d_complexHeatKernel (w : ℂ) :
    Summable (fun m : ℤ ↦ ‖Lattice.complexHeatKernel 1 m w‖) := by
  let C := Real.exp (-2 * (1 : ℂ) * w).re * Real.exp (‖(1 : ℂ) * w‖ ^ 2)
  let r := ‖(1 : ℂ) * w‖
  have hnat : Summable (fun k : ℕ ↦ C * (r ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial r).mul_left C
  have hint : Summable (fun m : ℤ ↦ C * (r ^ m.natAbs / (m.natAbs.factorial : ℝ))) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨hnat, by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hnat⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hint
  exact (Lattice.norm_complexHeatKernel_le_factorial 1 w m).trans_eq (by dsimp [C, r]; ring)

/-- $\ell_1$ norm summability of `discreteHeatKernel` for every $h > 0$ and $z \in \mathbb{C}$. -/
theorem summable_norm_discreteHeatKernel {n : ℕ} {h : ℝ} (hh : 0 < h) (z : ℂ) :
    Summable (fun x : latticeSubgroup n h ↦ ‖discreteHeatKernel h z x‖) := by
  obtain ⟨_, hprod⟩ := hasSum_pi_prod_complex
    (fun (_ : Fin n) m ↦ Lattice.complexHeatKernel 1 m (z / (h : ℂ) ^ 2))
    (fun _ ↦ summable_norm_1d_complexHeatKernel _) (fun _ ↦ 1)
    (fun _ ↦ Lattice.hasSum_complexHeatKernel 1 (z / (h : ℂ) ^ 2))
  rw [← (latticeEquiv n hh).toEquiv.summable_iff]
  refine (hprod.mul_left ‖(h : ℂ) ^ (-(n : ℤ))‖).congr fun k ↦ ?_
  change _ = ‖discreteHeatKernel h z (latticeEquiv n hh k)‖
  rw [discreteHeatKernel_eq_complexHeatKernel_prod hh z (latticeEquiv n hh k), norm_mul,
    (latticeEquiv n hh).symm_apply_apply, norm_prod]

/-- Periodic discrete Fourier transform of `discreteHeatKernel h z` for every $z \in \mathbb{C}$
and $\xi \in \mathbb{R}^n$. -/
theorem discreteFourierPeriodic_discreteHeatKernel {n : ℕ} {h : ℝ} (hh : 0 < h) (z : ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierPeriodic h (discreteHeatKernel h z) ξ =
      (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (-z * (laplacianSymbol h ξ : ℂ)) := by
  let w : ℂ := 2 * z / (h : ℂ) ^ 2
  let f : Fin n → ℤ → ℂ := fun j m ↦ Lattice.complexHeatKernel 1 m (z / (h : ℂ) ^ 2) *
    Complex.exp (Complex.I * (h : ℂ) * (ξ.ofLp j : ℂ) * (m : ℂ))
  have hf_norm (j : Fin n) : Summable (fun m : ℤ ↦ ‖f j m‖) := by
    refine (summable_norm_1d_complexHeatKernel (z / (h : ℂ) ^ 2)).congr fun m ↦ ?_
    have hnorm : ‖Complex.exp (Complex.I * (h : ℂ) * (ξ.ofLp j : ℂ) * (m : ℂ))‖ = 1 := by
      rw [show Complex.I * (h : ℂ) * (ξ.ofLp j : ℂ) * (m : ℂ) =
          (((h * ξ.ofLp j * (m : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    dsimp [f]; rw [norm_mul, hnorm, mul_one]
  have hf_sum (j : Fin n) : HasSum (f j)
      (Complex.exp (-z * ((2 / h ^ 2) * (1 - Real.cos (h * ξ.ofLp j)) : ℝ))) := by
    let t : ℂ := Complex.exp (Complex.I * (h : ℂ) * (ξ.ofLp j : ℂ))
    have hb := (Complex.hasSum_besselI_mul_zpow w (t := t) (Complex.exp_ne_zero _)).mul_left
      (Complex.exp (-w))
    have hcos : t + t⁻¹ = 2 * (Real.cos (h * ξ.ofLp j) : ℂ) := by
      dsimp [t]; rw [← Complex.exp_neg]
      have h1 := Complex.exp_mul_I (((h * ξ.ofLp j : ℝ) : ℂ))
      have h2 := Complex.exp_mul_I (-(((h * ξ.ofLp j : ℝ) : ℂ)))
      rw [Complex.cos_neg, Complex.sin_neg] at h2
      rw [show Complex.I * (h : ℂ) * (ξ.ofLp j : ℂ) = (((h * ξ.ofLp j : ℝ) : ℂ)) * Complex.I by
          push_cast; ring,
        show -((((h * ξ.ofLp j : ℝ) : ℂ)) * Complex.I) =
          -(((h * ξ.ofLp j : ℝ) : ℂ)) * Complex.I by ring, h1, h2, Complex.ofReal_cos]; ring
    rw [show Complex.exp (-w) * Complex.exp (w / 2 * (t + t⁻¹)) =
        Complex.exp (-z * ((2 / h ^ 2) * (1 - Real.cos (h * ξ.ofLp j)) : ℝ)) by
      rw [← Complex.exp_add, hcos]; congr 1; dsimp [w]; push_cast; ring] at hb
    refine hb.congr_fun fun m ↦ ?_
    dsimp [f, t]; rw [Lattice.complexHeatKernel_def, mul_one, ← Complex.exp_int_mul]
    rw [show Complex.exp ((m : ℂ) * (Complex.I * (h : ℂ) * (ξ.ofLp j : ℂ))) =
        Complex.exp (Complex.I * (h : ℂ) * (ξ.ofLp j : ℂ) * (m : ℂ)) by congr 1; ring,
      show (2 : ℂ) * 1 * (z / (h : ℂ) ^ 2) = w by dsimp [w]; ring,
      show -2 * (z / (h : ℂ) ^ 2) = -w by dsimp [w]; ring]; ring
  obtain ⟨hprod_sum, _⟩ := hasSum_pi_prod_complex f hf_norm _ hf_sum
  have hlhs : ∑' x : Lat n h,
      Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) * discreteHeatKernel h z x =
      ((h : ℂ) ^ (-(n : ℤ))) * Complex.exp (-z * (laplacianSymbol h ξ : ℂ)) := by
    rw [← (latticeEquiv n hh).toEquiv.tsum_eq]
    have hterm : (fun k : Fin n → ℤ ↦
        Complex.exp (Complex.I * (@inner ℝ (Rn n) _ ((latticeEquiv n hh).toEquiv k : Rn n) ξ : ℂ)) *
          discreteHeatKernel h z ((latticeEquiv n hh).toEquiv k)) =
        fun k : Fin n → ℤ ↦ (h : ℂ) ^ (-(n : ℤ)) * ∏ j : Fin n, f j (k j) := by
      ext k; change Complex.exp _ * discreteHeatKernel h z (latticeEquiv n hh k) = _
      rw [discreteHeatKernel_eq_complexHeatKernel_prod hh z (latticeEquiv n hh k),
        (latticeEquiv n hh).symm_apply_apply, PiLp.inner_apply, Complex.ofReal_sum,
        Finset.mul_sum, Complex.exp_sum, ← mul_assoc,
        mul_comm (∏ x : Fin n, _) ((h : ℂ) ^ (-(n : ℤ))), mul_assoc, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp [f]; simp only [conj_trivial, latticeEquiv_apply, latticePoint_ofLp,
        Complex.ofReal_mul, Complex.ofReal_intCast]
      rw [mul_comm (Complex.exp _)]; congr 2; ring
    rw [hterm, tsum_mul_left, hprod_sum.tsum_eq]
    congr 1; rw [← Complex.exp_sum, laplacianSymbol_eq_sum_one_sub_cos, Complex.ofReal_sum,
      Finset.mul_sum]
  rw [discreteFourierPeriodic_def]; simp only [smul_eq_mul] at hlhs ⊢; rw [hlhs]
  have hh_pow : ((h ^ n : ℝ) : ℂ) * (h : ℂ) ^ (-(n : ℤ)) = 1 := by
    rw [Complex.ofReal_pow, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hh.ne'))]
  rw [show (((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)) =
      ((h ^ n : ℝ) : ℂ) * (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) by
    rw [Real.rpow_neg Real.two_pi_pos.le, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]]
  calc (((h ^ n : ℝ) : ℂ) * (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ)) *
        ((h : ℂ) ^ (-(n : ℤ)) * Complex.exp (-z * (laplacianSymbol h ξ : ℂ)))
      = (((h ^ n : ℝ) : ℂ) * (h : ℂ) ^ (-(n : ℤ))) *
          ((((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (-z * (laplacianSymbol h ξ : ℂ))) := by ring
    _ = (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
          Complex.exp (-z * (laplacianSymbol h ξ : ℂ)) := by rw [hh_pow, one_mul]

/-- Mass conservation $\sum_{x \in h\mathbb{Z}^n} h^n K(x, s) = 1$ for real $s : \mathbb{R}$. -/
theorem tsum_discreteHeatKernel_ofReal_eq_one {n : ℕ} {h : ℝ} (hh : 0 < h) (s : ℝ) :
    (∑' x : latticeSubgroup n h, ((h ^ n : ℝ) : ℂ) * discreteHeatKernel h (s : ℂ) x) = 1 := by
  have hf := discreteFourierPeriodic_discreteHeatKernel hh (s : ℂ) (0 : Rn n)
  rw [discreteFourierPeriodic_def, laplacianSymbol_def] at hf
  simp only [PiLp.zero_apply, mul_zero, Complex.ofReal_zero, Complex.exp_zero, inner_zero_right,
    smul_eq_mul] at hf
  simp only [zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at hf
  have hc_ne : (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.two_pi_pos _).ne'
  rw [show (((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)) =
      (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * ((h ^ n : ℝ) : ℂ) by
    rw [Real.rpow_neg Real.two_pi_pos.le, div_eq_mul_inv, mul_comm, Complex.ofReal_mul,
      Complex.ofReal_inv], mul_assoc, ← tsum_mul_left] at hf
  exact mul_left_cancel₀ hc_ne (by simpa [mul_one] using hf)

/-- Unit $\ell_1$ norm $\sum_{x \in h\mathbb{Z}^n} h^n \|K(x, s)\| = 1$ for $h > 0$ and
$s \ge 0$. -/
theorem tsum_norm_discreteHeatKernel_ofReal {n : ℕ} {h s : ℝ} (hh : 0 < h) (hs : 0 ≤ s) :
    (∑' x : latticeSubgroup n h, h ^ n * ‖discreteHeatKernel h (s : ℂ) x‖) = 1 := by
  have hterm (x : Lat n h) : h ^ n * ‖discreteHeatKernel h (s : ℂ) x‖ =
      Complex.reCLM (((h ^ n : ℝ) : ℂ) * discreteHeatKernel h (s : ℂ) x) := by
    rw [Complex.reCLM_apply, discreteHeatKernel_ofReal_eq_heatKernel_prod hh s x, Complex.norm_real,
      Real.norm_eq_abs, ← Complex.ofReal_mul, Complex.ofReal_re, abs_of_nonneg]
    exact mul_nonneg (zpow_nonneg hh.le _)
      (Finset.prod_nonneg fun _ _ ↦ Lattice.heatKernel_nonneg zero_le_one (by positivity) _)
  have hsum_c : Summable (fun x : Lat n h ↦ ((h ^ n : ℝ) : ℂ) * discreteHeatKernel h (s : ℂ) x) :=
    Summable.of_norm <| ((summable_norm_discreteHeatKernel hh (s : ℂ)).mul_left (h ^ n)).congr
      fun x ↦ (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hh.le n)])
  simp_rw [hterm]
  rw [← Complex.reCLM.map_tsum hsum_c, tsum_discreteHeatKernel_ofReal_eq_one hh s]
  simp

private theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have hsum : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc 1 + (a i + ∑ j ∈ s, a j) ≤ (1 + a i) * (1 + ∑ j ∈ s, a j) := by nlinarith
      _ ≤ (1 + a i) * ∏ j ∈ s, (1 + a j) :=
          mul_le_mul_of_nonneg_left (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
            (by positivity)

private theorem bdd_1d_heatKernel_weight (h : ℝ) (z : ℂ) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℤ,
      (1 + h ^ 2 * (m : ℝ) ^ 2) ^ M *
        ‖Lattice.complexHeatKernel 1 m (z / (h : ℂ) ^ 2)‖ ≤ C := by
  let r : ℝ := ‖(1 : ℂ) * (z / (h : ℂ) ^ 2)‖
  let K : ℝ := Real.exp (-2 * (1 : ℂ) * (z / (h : ℂ) ^ 2)).re * Real.exp (r ^ 2)
  let c₀ : ℝ := (1 + h ^ 2) ^ M * K * ((2 * M).factorial : ℝ)
  have hsum : Summable (fun k : ℕ ↦ ((r * Real.exp 1) ^ k / (k.factorial : ℝ))) :=
    Real.summable_pow_div_factorial (r * Real.exp 1)
  have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, (r * Real.exp 1) ^ k / (k.factorial : ℝ) ≤ B := by
    refine ⟨∑' k : ℕ, (r * Real.exp 1) ^ k / (k.factorial : ℝ),
      tsum_nonneg fun _ ↦ by positivity, fun k ↦ ?_⟩
    exact hsum.le_tsum k fun _ _ ↦ by positivity
  obtain ⟨B, hB0, hB⟩ := hbdd
  refine ⟨Real.exp 1 * (c₀ * B), by positivity, fun m ↦ ?_⟩
  have hfac := Lattice.norm_complexHeatKernel_le_factorial 1 (z / (h : ℂ) ^ 2) m
  have h1 : 1 + h ^ 2 * (m : ℝ) ^ 2 ≤ (1 + h ^ 2) * (1 + (m.natAbs : ℝ)) ^ 2 := by
    have hm : (m : ℝ) ^ 2 = (m.natAbs : ℝ) ^ 2 := by simp
    rw [hm]
    nlinarith [sq_nonneg (m.natAbs : ℝ), Nat.cast_nonneg (α := ℝ) m.natAbs, sq_nonneg h]
  have h2 : (1 + (m.natAbs : ℝ)) ^ (2 * M) ≤
      ((2 * M).factorial : ℝ) * Real.exp (1 + (m.natAbs : ℝ)) := by
    have hexp := Real.pow_div_factorial_le_exp (1 + (m.natAbs : ℝ)) (by positivity) (2 * M)
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < ((2 * M).factorial : ℝ))).mp hexp |>.trans_eq
      (mul_comm _ _)
  have hpow : (1 + h ^ 2 * (m : ℝ) ^ 2) ^ M ≤
      (1 + h ^ 2) ^ M * ((2 * M).factorial : ℝ) * Real.exp 1 * Real.exp (m.natAbs : ℝ) := by
    calc (1 + h ^ 2 * (m : ℝ) ^ 2) ^ M
        ≤ ((1 + h ^ 2) * (1 + (m.natAbs : ℝ)) ^ 2) ^ M := pow_le_pow_left₀ (by positivity) h1 M
      _ = (1 + h ^ 2) ^ M * (1 + (m.natAbs : ℝ)) ^ (2 * M) := by rw [mul_pow, ← pow_mul]
      _ ≤ (1 + h ^ 2) ^ M * (((2 * M).factorial : ℝ) * Real.exp (1 + (m.natAbs : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 + h ^ 2) ^ M * ((2 * M).factorial : ℝ) * Real.exp 1 * Real.exp (m.natAbs : ℝ) := by
          rw [Real.exp_add]; ring
  calc (1 + h ^ 2 * (m : ℝ) ^ 2) ^ M * ‖Lattice.complexHeatKernel 1 m (z / (h : ℂ) ^ 2)‖
      ≤ ((1 + h ^ 2) ^ M * ((2 * M).factorial : ℝ) * Real.exp 1 * Real.exp (m.natAbs : ℝ)) *
          (K * r ^ m.natAbs / (m.natAbs.factorial : ℝ)) :=
        mul_le_mul hpow (hfac.trans_eq (by dsimp [K, r]; ring)) (norm_nonneg _) (by positivity)
    _ = c₀ * (Real.exp 1 * ((r * Real.exp 1) ^ m.natAbs / (m.natAbs.factorial : ℝ))) := by
        dsimp [c₀]; rw [mul_pow, ← Real.exp_nat_mul, mul_one]; ring
    _ = Real.exp 1 * (c₀ * ((r * Real.exp 1) ^ m.natAbs / (m.natAbs.factorial : ℝ))) := by ring
    _ ≤ Real.exp 1 * (c₀ * B) := by gcongr; exact hB m.natAbs

/-! ### 2. Rapid Decay, Scalar Dirac Unit, and $\ell_1$ Heat-Kernel Convergence -/

/-- Rapid decay of `discreteHeatKernel h z` on $h\mathbb{Z}^n$ for every $h > 0$ and
$z \in \mathbb{C}$. -/
theorem isRapidDecayLattice_discreteHeatKernel {n : ℕ} {h : ℝ} (hh : 0 < h) (z : ℂ) :
    IsRapidDecayLattice (discreteHeatKernel (n := n) h z) := by
  rw [isRapidDecayLattice_iff_nat]
  intro M
  obtain ⟨C, _, hC⟩ := bdd_1d_heatKernel_weight h z M
  refine ⟨‖(h : ℂ) ^ (-(n : ℤ))‖ * C ^ n, by positivity, fun x ↦ ?_⟩
  let k : Fin n → ℤ := (latticeEquiv n hh).symm x
  have hnorm_sq : ‖(x : Rn n)‖ ^ 2 = ∑ j : Fin n, h ^ 2 * (k j : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [k]; rw [← mul_latticeEquiv_symm n hh x j, mul_pow]
  have h1 : 1 + ‖(x : Rn n)‖ ^ 2 ≤ ∏ j : Fin n, (1 + h ^ 2 * (k j : ℝ) ^ 2) := by
    rw [hnorm_sq]; exact one_add_sum_le_prod_one_add Finset.univ _ fun _ _ ↦ by positivity
  have hpow : (1 + ‖(x : Rn n)‖ ^ 2) ^ M ≤ ∏ j : Fin n, (1 + h ^ 2 * (k j : ℝ) ^ 2) ^ M := by
    simpa [Finset.prod_pow] using pow_le_pow_left₀ (by positivity) h1 M
  rw [discreteHeatKernel_eq_complexHeatKernel_prod hh z x, norm_mul, norm_prod]
  calc (1 + ‖(x : Rn n)‖ ^ 2) ^ M *
        (‖(h : ℂ) ^ (-(n : ℤ))‖ * ∏ j : Fin n, ‖Lattice.complexHeatKernel 1 (k j) (z / h ^ 2)‖)
      ≤ ‖(h : ℂ) ^ (-(n : ℤ))‖ *
          ((∏ j : Fin n, (1 + h ^ 2 * (k j : ℝ) ^ 2) ^ M) *
            ∏ j : Fin n, ‖Lattice.complexHeatKernel 1 (k j) (z / h ^ 2)‖) := by
        rw [← mul_assoc, mul_comm ((1 + ‖(x : Rn n)‖ ^ 2) ^ M) ‖(h : ℂ) ^ (-(n : ℤ))‖, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          (norm_nonneg _)
    _ = ‖(h : ℂ) ^ (-(n : ℤ))‖ *
          ∏ j : Fin n, (1 + h ^ 2 * (k j : ℝ) ^ 2) ^ M *
            ‖Lattice.complexHeatKernel 1 (k j) (z / h ^ 2)‖ := by
        rw [Finset.prod_mul_distrib]
    _ ≤ ‖(h : ℂ) ^ (-(n : ℤ))‖ * ∏ _j : Fin n, C := by gcongr with j _; exact hC (k j)
    _ = ‖(h : ℂ) ^ (-(n : ℤ))‖ * C ^ n := by rw [Finset.prod_const, Finset.card_fin]

/-- Scalar convolution identity $\delta_0(x) / h^n$ on $h\mathbb{Z}^n$. -/
noncomputable def scalarUnit {n : ℕ} (h : ℝ) (x : latticeSubgroup n h) : ℂ :=
  @ite _ (x = 0) (Classical.propDecidable _) (((h ^ n)⁻¹ : ℝ) : ℂ) 0

/-- Unfolding equation for `scalarUnit`. -/
theorem scalarUnit_def {n : ℕ} (h : ℝ) (x : latticeSubgroup n h) :
    scalarUnit h x = @ite _ (x = 0) (Classical.propDecidable _) (((h ^ n)⁻¹ : ℝ) : ℂ) 0 := by rfl

@[simp, grind =] theorem scalarUnit_apply {n : ℕ} (h : ℝ) (x : latticeSubgroup n h) :
    scalarUnit h x = @ite _ (x = 0) (Classical.propDecidable _) (((h ^ n)⁻¹ : ℝ) : ℂ) 0 := by rfl

theorem scalarUnit_zero {n : ℕ} (h : ℝ) :
    scalarUnit h (0 : latticeSubgroup n h) = (((h ^ n)⁻¹ : ℝ) : ℂ) := by simp

theorem scalarUnit_of_ne_zero {n : ℕ} (h : ℝ) {x : latticeSubgroup n h} (hx : x ≠ 0) :
    scalarUnit h x = 0 := by simp [hx]

/-- At $z = 0$, `discreteHeatKernel h 0` equals `scalarUnit h` for $h > 0$. -/
theorem discreteHeatKernel_zero {n : ℕ} {h : ℝ} (hh : 0 < h) (x : latticeSubgroup n h) :
    discreteHeatKernel h 0 x = scalarUnit h x := by
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, discreteHeatKernel_ofReal_eq_heatKernel_prod hh 0 x,
    zero_div]
  simp_rw [Lattice.heatKernel_zero_time]
  by_cases hx : x = 0
  · subst hx
    simp [zpow_neg, zpow_natCast]
  · have hk : ∃ j : Fin n, (latticeEquiv n hh).symm x j ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx ((latticeEquiv n hh).symm.injective (by ext j; simp [h0 j]))
    obtain ⟨j₀, hj₀⟩ := hk
    have hprod : (∏ j : Fin n, if (latticeEquiv n hh).symm x j = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hprod, mul_zero, Complex.ofReal_zero, scalarUnit_of_ne_zero h hx]

/-- $\ell_1$ norm summability of `scalarUnit h`. -/
theorem summable_norm_scalarUnit {n : ℕ} (h : ℝ) :
    Summable (fun x : latticeSubgroup n h ↦ ‖scalarUnit h x‖) := by
  classical
  refine (hasSum_ite_eq (0 : Lat n h) ‖(((h ^ n)⁻¹ : ℝ) : ℂ)‖).summable.congr fun x ↦ ?_
  by_cases hx : x = 0 <;> simp [hx]

/-- Unit $\ell_1$ norm $\sum_{x \in h\mathbb{Z}^n} h^n \|\delta_0(x)/h^n\| = 1$ for $h > 0$. -/
theorem tsum_norm_scalarUnit {n : ℕ} {h : ℝ} (hh : 0 < h) :
    (∑' x : latticeSubgroup n h, h ^ n * ‖scalarUnit h x‖) = 1 := by
  rw [tsum_eq_single (0 : Lat n h) (fun x hx ↦ by simp [hx]), scalarUnit_zero,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hh.le n)),
    mul_inv_cancel₀ (pow_ne_zero n hh.ne')]

/-- Periodic discrete Fourier transform of `scalarUnit h` equals $(2\pi)^{-n/2}$ for $h > 0$. -/
theorem discreteFourierPeriodic_scalarUnit {n : ℕ} {h : ℝ} (hh : 0 < h)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierPeriodic h (scalarUnit h) ξ =
      (((2 * Real.pi) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) := by
  rw [discreteFourierPeriodic_def, tsum_eq_single (0 : Lat n h) (fun x hx ↦ by simp [hx])]
  simp only [AddSubgroup.coe_zero, inner_zero_left, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, scalarUnit_zero, smul_eq_mul]
  have hhn : (h : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hh.ne')
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_pow]
  field_simp [hhn]
  rw [one_div, ← Complex.ofReal_inv, ← Real.rpow_neg Real.two_pi_pos.le]

/-- Rapid decay of `scalarUnit h` on $h\mathbb{Z}^n$. -/
theorem isRapidDecayLattice_scalarUnit {n : ℕ} (h : ℝ) :
    IsRapidDecayLattice (scalarUnit (n := n) h) := by
  rw [isRapidDecayLattice_iff_nat]
  intro k
  refine ⟨‖(((h ^ n)⁻¹ : ℝ) : ℂ)‖, norm_nonneg _, fun x ↦ ?_⟩
  by_cases hx : x = 0 <;> simp [hx]

/-- $\ell_1$ summability of `discreteHeatKernel h z - scalarUnit h` for $h > 0$. -/
theorem summable_norm_discreteHeatKernel_sub_scalarUnit {n : ℕ} {h : ℝ} (hh : 0 < h) (z : ℂ) :
    Summable (fun x : latticeSubgroup n h ↦ ‖discreteHeatKernel h z x - scalarUnit h x‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
    ((summable_norm_discreteHeatKernel hh z).add (summable_norm_scalarUnit h))

private theorem one_sub_pow_le_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    1 - p ^ m ≤ (m : ℝ) * (1 - p) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : 1 - p ^ (k + 1) = (1 - p) * p ^ k + (1 - p ^ k) := by ring
    have h2 : (1 - p) * p ^ k ≤ 1 - p :=
      mul_le_of_le_one_right (sub_nonneg.mpr hp1) (pow_le_one₀ hp0 hp1)
    push_cast; linarith

/-- Quantitative $\ell_1$ identity approximation bound
$\sum_{x \in h\mathbb{Z}^n} h^n \|K(x, s) - \delta_0(x)/h^n\| \le \min(2, 4ns / h^2)$ for
$h > 0$ and $s \ge 0$. -/
theorem tsum_norm_discreteHeatKernel_sub_scalarUnit_le {n : ℕ} {h s : ℝ} (hh : 0 < h)
    (hs : 0 ≤ s) :
    (∑' x : latticeSubgroup n h, h ^ n * ‖discreteHeatKernel h (s : ℂ) x - scalarUnit h x‖) ≤
      min 2 (4 * (n : ℝ) * s / h ^ 2) := by
  let p : ℝ := Lattice.heatKernel 1 0 (s / h ^ 2)
  have hp_nonneg : 0 ≤ p := Lattice.heatKernel_nonneg zero_le_one (by positivity) 0
  have hp_le_one : p ≤ 1 := by
    simpa [p] using (Lattice.hasSum_heatKernel 1 (s / h ^ 2)).summable.le_tsum (0 : ℤ) fun ℓ _ ↦
      Lattice.heatKernel_nonneg zero_le_one (by positivity) ℓ
  have hpn_le_one : p ^ n ≤ 1 := pow_le_one₀ hp_nonneg hp_le_one
  have hK0' : h ^ n * ‖((h ^ (-(n : ℤ)) *
      ∏ _j : Fin n, Lattice.heatKernel 1 (0 : ℤ) (s / h ^ 2) : ℝ) : ℂ)‖ = p ^ n := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hh.le _)
      (Finset.prod_nonneg fun _ _ ↦ Lattice.heatKernel_nonneg zero_le_one (by positivity) _))]
    simp only [Finset.prod_const, Finset.card_fin, p, zpow_neg, zpow_natCast]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hh.ne'), one_mul]
  have hterm (x : Lat n h) :
      h ^ n * ‖discreteHeatKernel h (s : ℂ) x - scalarUnit h x‖ =
        h ^ n * ‖discreteHeatKernel h (s : ℂ) x‖ +
          @ite _ (x = 0) (Classical.propDecidable _) (1 - 2 * p ^ n) 0 := by
    by_cases hx : x = 0
    · subst hx
      rw [discreteHeatKernel_ofReal_eq_heatKernel_prod hh s (0 : Lat n h), scalarUnit_zero,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, map_zero]
      simp only [Pi.zero_apply]
      have h0_eq : h ^ (-(n : ℤ)) *
          ∏ _j : Fin n, Lattice.heatKernel 1 (0 : ℤ) (s / h ^ 2) - (h ^ n)⁻¹ =
          (h ^ n)⁻¹ * (p ^ n - 1) := by
        simp only [Finset.prod_const, Finset.card_fin, zpow_neg, zpow_natCast, p]; ring
      rw [h0_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hh.le n)),
        abs_of_nonpos (sub_nonpos.mpr hpn_le_one), ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero n hh.ne'), one_mul, hK0']
      simp; ring
    · simp [hx]
  have hsumK : Summable (fun x : Lat n h ↦ h ^ n * ‖discreteHeatKernel h (s : ℂ) x‖) :=
    (summable_norm_discreteHeatKernel hh (s : ℂ)).mul_left (h ^ n)
  have hsumI : Summable (fun x : Lat n h ↦
      @ite _ (x = 0) (Classical.propDecidable _) (1 - 2 * p ^ n) 0) := by
    classical
    exact (hasSum_ite_eq (0 : Lat n h) (1 - 2 * p ^ n)).summable.congr fun x ↦ by
      by_cases hx : x = 0 <;> simp [hx]
  have htsum_eq :
      (∑' x : Lat n h, h ^ n * ‖discreteHeatKernel h (s : ℂ) x - scalarUnit h x‖) =
        2 * (1 - p ^ n) := by
    simp_rw [hterm]
    rw [hsumK.tsum_add hsumI, tsum_norm_discreteHeatKernel_ofReal hh hs,
      tsum_eq_single (0 : Lat n h) (fun x hx ↦ by simp [hx])]
    simp; ring
  rw [htsum_eq, le_min_iff]
  refine ⟨by linarith [pow_nonneg hp_nonneg n], ?_⟩
  have hpow_le : 1 - p ^ n ≤ (n : ℝ) * (1 - p) := one_sub_pow_le_mul hp_nonneg hp_le_one n
  have hp_diff : 1 - p ≤ 2 * (s / h ^ 2) := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have hp1 : p = 1 := by simp [p]
      rw [hp1]; norm_num
    · have hdiv_pos : 0 < s / h ^ 2 := div_pos hs_pos (sq_pos_of_pos hh)
      let g : ℝ → ℝ := Lattice.heatKernel 1 0
      let g' : ℝ → ℝ := fun u ↦
        1 * (Lattice.heatKernel 1 (-1) u - 2 * Lattice.heatKernel 1 0 u +
          Lattice.heatKernel 1 1 u)
      have hg_diff : ∀ u, HasDerivAt g (g' u) u := fun u ↦ Lattice.hasDerivAt_heatKernel 1 0 u
      have hg_cont : ContinuousOn g (Set.Icc 0 (s / h ^ 2)) :=
        (continuous_iff_continuousAt.mpr fun u ↦
          (hg_diff u).differentiableAt.continuousAt).continuousOn
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hdiv_pos hg_cont
        (fun u _ ↦ hg_diff u)
      have hc0 : 0 ≤ c := hc.1.le
      have hc_le_one : Lattice.heatKernel 1 0 c ≤ 1 := by
        simpa using (Lattice.hasSum_heatKernel 1 c).summable.le_tsum (0 : ℤ) fun ℓ _ ↦
          Lattice.heatKernel_nonneg zero_le_one hc0 ℓ
      have hg'_ge : -2 ≤ g' c := by
        dsimp [g']
        linarith [Lattice.heatKernel_nonneg zero_le_one hc0 (-1),
          Lattice.heatKernel_nonneg zero_le_one hc0 1]
      have hg0 : g 0 = 1 := by simp [g]
      have hdiv_eq : (p - 1) / (s / h ^ 2) = g' c := by
        simpa [g, p, hg0, sub_zero] using hslope.symm
      have hle' : -2 * (s / h ^ 2) ≤ p - 1 := by
        linarith [(div_eq_iff hdiv_pos.ne').mp hdiv_eq,
          mul_le_mul_of_nonneg_right hg'_ge hdiv_pos.le]
      linarith
  calc 2 * (1 - p ^ n) ≤ 2 * ((n : ℝ) * (1 - p)) := by linarith
    _ ≤ 2 * ((n : ℝ) * (2 * (s / h ^ 2))) := by gcongr
    _ = 4 * (n : ℝ) * s / h ^ 2 := by ring

/-! ### 3. Arbitrary-Target Fourier Inversion and Zero-Mode Lipschitz Bound -/

private theorem intervalIntegral_cexp_I_mul_int (m : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * u) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      ↓reduceIte, Complex.real_smul]; push_cast; ring
  · simp only [hm, ↓reduceIte]
    have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    let c : ℂ := -Complex.I / (m : ℂ)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ c * Complex.exp (Complex.I * (m : ℂ) * u))
      (f' := fun u : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * u))
      (a := -Real.pi) (b := Real.pi)
      (fun u _ ↦ by
        have hd1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (m : ℂ) * (x : ℂ))
            (Complex.I * (m : ℂ)) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * (m : ℂ))
        refine (hd1.cexp.const_mul c).congr_deriv ?_
        calc c * (Complex.exp (Complex.I * (m : ℂ) * u) * (Complex.I * (m : ℂ)))
            = (c * (Complex.I * (m : ℂ))) * Complex.exp (Complex.I * (m : ℂ) * u) := by ring
          _ = Complex.exp (Complex.I * (m : ℂ) * u) := by
            dsimp [c]; field_simp [hm_ne]; rw [Complex.I_sq, neg_neg])
      ((by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (Complex.I * (m : ℂ) * u)).intervalIntegrable (-Real.pi) Real.pi)
    rw [hftc]
    have hpos : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        (Real.cos (m * Real.pi) : ℂ) := by
      rw [show Complex.I * (m : ℂ) * (Real.pi : ℂ) = (((m * Real.pi : ℝ) : ℂ)) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.sin_int_mul_pi, Complex.ofReal_zero, zero_mul, add_zero]
    have hneg : Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) =
        (Real.cos (m * Real.pi) : ℂ) := by
      rw [show Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) =
          (((-(m * Real.pi) : ℝ) : ℂ)) * Complex.I by push_cast; ring, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.sin_int_mul_pi, neg_zero, Complex.ofReal_zero, zero_mul, add_zero]
    rw [hpos, hneg, sub_self]

private theorem setIntegral_brillouinZone_cexp_inner {n : ℕ} {h : ℝ} (hh : 0 < h)
    (x y : Lat n h) :
    ∫ ξ in brillouinZone n h,
      Complex.exp (-Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ)) *
        Complex.exp (Complex.I * (@inner ℝ _ _ (y : Rn n) ξ : ℂ)) =
      if y = x then (((2 * Real.pi / h) ^ n : ℝ) : ℂ) else 0 := by
  let k : Fin n → ℤ := (latticeEquiv n hh).symm (y - x)
  have hprod : ∫ ξ in brillouinZone n h,
      Complex.exp (-Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ)) *
        Complex.exp (Complex.I * (@inner ℝ _ _ (y : Rn n) ξ : ℂ)) =
      ∏ j : Fin n, ∫ u in (-(Real.pi / h))..(Real.pi / h),
        Complex.exp (Complex.I * (k j : ℂ) * (h * u)) := by
    rw [← setIntegral_brillouinZone_prod hh]
    refine setIntegral_congr_fun (measurableSet_brillouinZone n h) fun ξ _ ↦ ?_
    rw [← Complex.exp_add, show -Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ) +
        Complex.I * (@inner ℝ _ _ (y : Rn n) ξ : ℂ) =
        Complex.I * (@inner ℝ _ _ ((y - x : Lat n h) : Rn n) ξ : ℂ) by
      rw [AddSubgroup.coe_sub, inner_sub_left, Complex.ofReal_sub]; ring]
    rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul,
      ← mul_latticeEquiv_symm n hh (y - x) j]
    congr 1; push_cast; dsimp [k]; ring
  have hcoord (j : Fin n) :
      ∫ u in (-(Real.pi / h))..(Real.pi / h), Complex.exp (Complex.I * (k j : ℂ) * (h * u)) =
        if k j = 0 then ((2 * Real.pi / h : ℝ) : ℂ) else 0 := by
    let φ : ℝ → ℂ := fun v ↦ Complex.exp (Complex.I * (k j : ℂ) * v)
    have hcomp := intervalIntegral.integral_comp_mul_left (a := -(Real.pi / h))
      (b := Real.pi / h) φ hh.ne'
    have hφ : (fun u : ℝ ↦ Complex.exp (Complex.I * (k j : ℂ) * (h * u))) =
        fun u : ℝ ↦ φ (h * u) := by ext u; dsimp [φ]; push_cast; rfl
    rw [hφ, hcomp, show h * -(Real.pi / h) = -Real.pi by field_simp [hh.ne'],
      show h * (Real.pi / h) = Real.pi by field_simp [hh.ne'],
      intervalIntegral_cexp_I_mul_int (k j), Complex.real_smul, Complex.ofReal_inv]
    by_cases hkj : k j = 0
    · simp only [hkj, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    · simp [hkj]
  rw [hprod]; simp_rw [hcoord]
  by_cases hyx : y = x
  · have hk0 : ∀ j : Fin n, k j = 0 := fun j ↦ by simp [k, hyx]
    simp only [hyx, ↓reduceIte, hk0, Finset.prod_const, Finset.card_fin, Complex.ofReal_pow]
  · have hkne : ∃ j₀ : Fin n, k j₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hyx (sub_eq_zero.mp ((latticeEquiv n hh).symm.injective (by ext j; simp [k, hall j])))
    obtain ⟨j₀, hj₀⟩ := hkne
    simp only [hyx, ↓reduceIte]; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Pointwise Fourier inversion $\mathcal{F}_h^{-1}(\mathcal{F}_{h,\mathrm{per}} \Phi) = \Phi$
for any $\ell_1$ lattice function $\Phi : h\mathbb{Z}^n \to E$ valued in an arbitrary complete
complex normed space $E$ ($h > 0$). -/
theorem discreteFourierInv_discreteFourierPeriodic_of_summable {n : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    discreteFourierInv h (discreteFourierPeriodic h Φ) x = Φ x := by
  let _ : IsFiniteMeasure (volume.restrict (brillouinZone n h)) :=
    instIsFiniteMeasureRestrictBrillouinZone n h
  let c₁ : ℝ := (2 * Real.pi) ^ (-((n : ℝ) / 2))
  let c₂ : ℝ := h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)
  let F : Lat n h → Rn n → E := fun y ξ ↦
    (Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) *
      Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (y : Rn n) ξ : ℂ))) • Φ y
  have hF_norm (y : Lat n h) (ξ : Rn n) : ‖F y ξ‖ = ‖Φ y‖ := by
    dsimp [F]
    rw [norm_smul, norm_mul,
      show -Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ) =
        ((-(@inner ℝ (Rn n) _ (x : Rn n) ξ : ℝ) : ℝ) : ℂ) * Complex.I by
        rw [Complex.ofReal_neg]; ring,
      show Complex.I * (@inner ℝ (Rn n) _ (y : Rn n) ξ : ℂ) =
        ((@inner ℝ (Rn n) _ (y : Rn n) ξ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
  have hF_int (y : Lat n h) : Integrable (F y) (volume.restrict (brillouinZone n h)) := by
    have hcont : Continuous (F y) :=
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id))).cexp.mul
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id))).cexp).smul continuous_const
    exact Integrable.of_bound hcont.aestronglyMeasurable ‖Φ y‖
      (Filter.Eventually.of_forall fun ξ ↦ (hF_norm y ξ).le)
  have hF_sum : Summable (fun y : Lat n h ↦ ∫ ξ in brillouinZone n h, ‖F y ξ‖) := by
    refine (hΦ.mul_left ((2 * Real.pi / h) ^ n)).congr fun y ↦ ?_
    simp_rw [hF_norm y]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_brillouinZone n hh,
      ENNReal.toReal_ofReal (by positivity)]
  have hintegrand (ξ : Rn n) :
      Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) •
          discreteFourierPeriodic h Φ ξ = (c₂ : ℂ) • ∑' y : Lat n h, F y ξ := by
    rw [discreteFourierPeriodic_def]; change _ • ((c₂ : ℂ) • ∑' y : Lat n h, _) = _
    rw [smul_comm _ (c₂ : ℂ)]; congr 1
    let eCLM : E →L[ℂ] E :=
      Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) • ContinuousLinearMap.id ℂ E
    rw [show Complex.exp (-Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) •
        ∑' y : Lat n h, Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (y : Rn n) ξ : ℂ)) • Φ y =
      eCLM (∑' y : Lat n h, _) from rfl,
      eCLM.map_tsum (summable_exp_inner_smul_of_summable_norm hΦ ξ)]
    refine tsum_congr fun y ↦ ?_
    dsimp [eCLM, F]; rw [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
  rw [discreteFourierInv_def]; change (c₁ : ℂ) • ∫ ξ in brillouinZone n h, _ = Φ x
  simp_rw [hintegrand]; rw [integral_smul,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm (y : Lat n h) : ∫ ξ in brillouinZone n h, F y ξ =
      (if y = x then (((2 * Real.pi / h) ^ n : ℝ) : ℂ) else 0) • Φ y := by
    change ∫ ξ in brillouinZone n h, _ • Φ y = _
    rw [integral_smul_const, setIntegral_brillouinZone_cexp_inner hh x y]
  simp_rw [hterm]; rw [tsum_eq_single x (fun y hy ↦ by simp [hy])]
  simp only [↓reduceIte, smul_smul, ← Complex.ofReal_mul]
  have hc_one : c₁ * (c₂ * (2 * Real.pi / h) ^ n) = 1 := by
    dsimp [c₁, c₂]; rw [Real.rpow_neg Real.two_pi_pos.le, div_pow,
      ← Real.rpow_natCast (2 * Real.pi) n]
    have hmul : (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ ((n : ℝ) / 2) =
        (2 * Real.pi) ^ (n : ℝ) := by rw [← Real.rpow_add Real.two_pi_pos, add_halves]
    have h2pi_pos : 0 < (2 * Real.pi) ^ ((n : ℝ) / 2) :=
      Real.rpow_pos_of_pos Real.two_pi_pos _
    have hh_pos : 0 < h ^ n := pow_pos hh n
    calc ((2 * Real.pi) ^ ((n : ℝ) / 2))⁻¹ *
          ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)) * ((2 * Real.pi) ^ (n : ℝ) / h ^ n))
        = (h ^ n / h ^ n) * ((2 * Real.pi) ^ (n : ℝ) /
            ((2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ ((n : ℝ) / 2))) := by ring
      _ = 1 := by rw [hmul, div_self hh_pos.ne', div_self (by positivity), mul_one]
  rw [hc_one, Complex.ofReal_one, one_smul]

/-- Pointwise Fourier inversion $\mathcal{F}_h^{-1}(\mathcal{F}_h \Phi) = \Phi$ for any $\ell_1$
lattice function $\Phi : h\mathbb{Z}^n \to E$ valued in an arbitrary complete complex normed space
$E$ ($h > 0$). -/
theorem discreteFourierInv_discreteFourier_l1 {n : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    discreteFourierInv h (discreteFourier h Φ) x = Φ x := by
  have hae : discreteFourier h Φ =ᵐ[volume.restrict (brillouinZone n h)]
      discreteFourierPeriodic h Φ := by
    filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
    exact discreteFourier_of_mem Φ hξ
  rw [discreteFourierInv_congr_ae hae x,
    discreteFourierInv_discreteFourierPeriodic_of_summable hh hΦ x]

/-- Continuity of `discreteFourierPeriodic h Φ` on $\mathbb{R}^n$ for any $\ell_1$ function
$\Phi : h\mathbb{Z}^n \to E$. -/
theorem continuous_discreteFourierPeriodic_of_summable {n : ℕ} (h : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) :
    Continuous (discreteFourierPeriodic h Φ) := by
  rw [show discreteFourierPeriodic h Φ = fun ξ ↦
      ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • ∑' x : Lat n h,
        Complex.exp (Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ)) • Φ x from
    funext fun ξ ↦ discreteFourierPeriodic_def h Φ ξ]
  refine continuous_const.smul (continuous_tsum (fun x ↦ ?_) hΦ fun x ξ ↦ ?_)
  · exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id))).cexp).smul continuous_const
  · rw [norm_smul, show Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ) =
        ((@inner ℝ _ _ (x : Rn n) ξ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem norm_cexp_I_mul_sub_one_le (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ)) - 1‖ ≤ |r| := by
  have hftc : Complex.exp (Complex.I * (r : ℂ)) - 1 =
      ∫ t in (0 : ℝ)..r, Complex.I * Complex.exp (Complex.I * (t : ℂ)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (f' := fun t : ℝ ↦ Complex.I * Complex.exp (Complex.I * (t : ℂ))) (a := 0) (b := r)
      (fun t _ ↦ by
        have hd1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
        simpa [mul_comm] using hd1.cexp)
      ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.I * Complex.exp (Complex.I * (t : ℂ))).intervalIntegrable 0 r)
    simpa using h.symm
  rw [hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦ ?_).trans_eq
    (by simp)
  rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- Lipschitz bound at the origin $\xi = 0$ for `discreteFourierPeriodic h Φ` when
$\|x\|\,\|\Phi(x)\|$ is summable. -/
theorem norm_discreteFourierPeriodic_sub_zero_le {n : ℕ} (h : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖))
    (hxΦ : Summable (fun x : latticeSubgroup n h ↦
      ‖(x : EuclideanSpace ℝ (Fin n))‖ * ‖Φ x‖))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖discreteFourierPeriodic h Φ ξ - discreteFourierPeriodic h Φ 0‖ ≤
      (|h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)| *
        ∑' x : latticeSubgroup n h, ‖(x : EuclideanSpace ℝ (Fin n))‖ * ‖Φ x‖) * ‖ξ‖ := by
  let c : ℝ := h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)
  have hdiff : discreteFourierPeriodic h Φ ξ - discreteFourierPeriodic h Φ 0 =
      (c : ℂ) • ∑' x : Lat n h,
        (Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) - 1) • Φ x := by
    rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def, ← smul_sub]; congr 1
    rw [← (summable_exp_inner_smul_of_summable_norm hΦ ξ).tsum_sub
      (summable_exp_inner_smul_of_summable_norm hΦ 0)]
    exact tsum_congr fun x ↦ by simp [sub_smul]
  have hsum_term : Summable (fun x : Lat n h ↦
      ‖(Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) - 1) • Φ x‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (hxΦ.mul_right ‖ξ‖)
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right ((norm_cexp_I_mul_sub_one_le _).trans
      (abs_real_inner_le_norm (x : Rn n) ξ)) (norm_nonneg (Φ x))).trans_eq (by ring)
  have hsum_le :
      (∑' x : Lat n h,
        ‖(Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) - 1) • Φ x‖) ≤
        (∑' x : Lat n h, ‖(x : Rn n)‖ * ‖Φ x‖) * ‖ξ‖ := by
    calc _ ≤ ∑' x : Lat n h, (‖(x : Rn n)‖ * ‖Φ x‖) * ‖ξ‖ := by
          refine hsum_term.tsum_le_tsum (fun x ↦ ?_) (hxΦ.mul_right ‖ξ‖)
          rw [norm_smul]
          calc ‖Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) - 1‖ * ‖Φ x‖
              ≤ |@inner ℝ (Rn n) _ (x : Rn n) ξ| * ‖Φ x‖ :=
                mul_le_mul_of_nonneg_right (norm_cexp_I_mul_sub_one_le _) (norm_nonneg _)
            _ ≤ (‖(x : Rn n)‖ * ‖ξ‖) * ‖Φ x‖ :=
                mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (x : Rn n) ξ) (norm_nonneg _)
            _ = (‖(x : Rn n)‖ * ‖Φ x‖) * ‖ξ‖ := by ring
      _ = (∑' x : Lat n h, ‖(x : Rn n)‖ * ‖Φ x‖) * ‖ξ‖ := tsum_mul_right
  calc ‖discreteFourierPeriodic h Φ ξ - discreteFourierPeriodic h Φ 0‖
      = |c| * ‖∑' x : Lat n h,
          (Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) - 1) • Φ x‖ := by
        rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |c| * ∑' x : Lat n h,
          ‖(Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ)) - 1) • Φ x‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_term) (abs_nonneg _)
    _ ≤ |c| * ((∑' x : Lat n h, ‖(x : Rn n)‖ * ‖Φ x‖) * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    _ = (|h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)| *
          ∑' x : Lat n h, ‖(x : Rn n)‖ * ‖Φ x‖) * ‖ξ‖ := by dsimp [c]; ring

private theorem summable_norm_mul_norm_of_isRapidDecayLattice {n : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [SeminormedAddCommGroup E] {Φ : Lat n h → E} (hΦ : IsRapidDecayLattice Φ) :
    Summable (fun x : Lat n h ↦ ‖(x : Rn n)‖ * ‖Φ x‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
    (hΦ.summable_weight_mul_norm hh 1)
  have h1 : ‖(x : Rn n)‖ ≤ (1 + ‖(x : Rn n)‖ ^ 2) ^ 1 := by
    rw [pow_one]; nlinarith [sq_nonneg (1 - ‖(x : Rn n)‖)]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Linear-in-$\|\xi\|$ bound on `discreteFourierPeriodic h Φ` when $\Phi$ has rapid decay and
zero mean ($\mathcal{F}_{h,\mathrm{per}} \Phi(0) = 0$). -/
theorem norm_discreteFourierPeriodic_le_mul_norm_of_zero {n : ℕ} {h : ℝ} (hh : 0 < h)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : latticeSubgroup n h → E} (hΦ : IsRapidDecayLattice Φ)
    (h0 : discreteFourierPeriodic h Φ 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖discreteFourierPeriodic h Φ ξ‖ ≤ C * ‖ξ‖ := by
  let C : ℝ := |h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2)| *
    ∑' x : Lat n h, ‖(x : Rn n)‖ * ‖Φ x‖
  refine ⟨C, mul_nonneg (abs_nonneg _) (tsum_nonneg fun _ ↦ by positivity), fun ξ ↦ ?_⟩
  simpa [h0, C] using norm_discreteFourierPeriodic_sub_zero_le h (hΦ.summable_norm hh)
    (summable_norm_mul_norm_of_isRapidDecayLattice hh hΦ) ξ

/-- Linear-in-$\|\xi\|$ bound on `discreteFourier h Φ` when $\Phi$ has rapid decay and zero mean
($\mathcal{F}_h \Phi(0) = 0$). -/
theorem norm_discreteFourier_le_mul_norm_of_zero {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : latticeSubgroup n h → E} (hΦ : IsRapidDecayLattice Φ)
    (h0 : discreteFourier h Φ 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin n), ‖discreteFourier h Φ ξ‖ ≤ C * ‖ξ‖ := by
  have h0' : discreteFourierPeriodic h Φ 0 = 0 := by
    rwa [← discreteFourier_of_mem Φ (zero_mem_brillouinZone hh)]
  obtain ⟨C, hC0, hC⟩ := norm_discreteFourierPeriodic_le_mul_norm_of_zero hh hΦ h0'
  refine ⟨C, hC0, fun ξ ↦ ?_⟩
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [discreteFourier_of_mem Φ hξ]; exact hC ξ
  · rw [discreteFourier_of_notMem Φ hξ, norm_zero]; positivity

/-! ### 4. Scalar Convolution and Wiener $\ell_1$ Algebra -/

/-- Scalar-kernel discrete convolution
$(K \star_h \Phi)(x) = \sum_{y \in h\mathbb{Z}^n} h^n K(x - y) \Phi(y)$ for an arbitrary
complete normed complex vector space $E$. -/
noncomputable def scalarConv {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (K : latticeSubgroup n h → ℂ) (Φ : latticeSubgroup n h → E)
    (x : latticeSubgroup n h) : E :=
  (h ^ n : ℝ) • ∑' y : latticeSubgroup n h, K (x - y) • Φ y

/-- Unfolding equation for `scalarConv`. -/
theorem scalarConv_def {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] (K : latticeSubgroup n h → ℂ) (Φ : latticeSubgroup n h → E)
    (x : latticeSubgroup n h) :
    scalarConv h K Φ x = (h ^ n : ℝ) • ∑' y : latticeSubgroup n h, K (x - y) • Φ y := by rfl

@[simp, grind =] theorem scalarConv_apply {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (K : latticeSubgroup n h → ℂ)
    (Φ : latticeSubgroup n h → E) (x : latticeSubgroup n h) :
    scalarConv h K Φ x = (h ^ n : ℝ) • ∑' y : latticeSubgroup n h, K (x - y) • Φ y := by rfl

/-- Compatibility of `scalarConv` with `discreteConv` on `ClComplex p q`. -/
theorem scalarConv_eq_discreteConv {n p q : ℕ} (h : ℝ) (K : latticeSubgroup n h → ℂ)
    (Φ : latticeSubgroup n h → ClComplex p q) (x : latticeSubgroup n h) :
    scalarConv h K Φ x = discreteConv h (fun y ↦ algebraMap ℂ (ClComplex p q) (K y)) Φ x :=
  (discreteConv_algebraMap_right h K Φ x).symm

private def scalarShearEquiv (n : ℕ) (h : ℝ) : Lat n h × Lat n h ≃ Lat n h × Lat n h where
  toFun p := (p.1 - p.2, p.2)
  invFun q := (q.1 + q.2, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

private theorem summable_prod_norm_scalarConv {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    {K : Lat n h → ℂ} {Φ : Lat n h → E} (hK : Summable (fun z ↦ ‖K z‖))
    (hΦ : Summable (fun y ↦ ‖Φ y‖)) :
    Summable (fun p : Lat n h × Lat n h ↦ ‖K (p.1 - p.2)‖ * ‖Φ p.2‖) := by
  rw [← (scalarShearEquiv n h).symm.summable_iff]
  exact (hK.mul_of_nonneg hΦ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun q ↦ by
    simp [scalarShearEquiv]

/-- $\ell_1$ summability of `scalarConv h K Φ` when `K` and `Φ` are $\ell_1$. -/
theorem summable_norm_scalarConv {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {K : latticeSubgroup n h → ℂ}
    {Φ : latticeSubgroup n h → E} (hK : Summable (fun z : latticeSubgroup n h ↦ ‖K z‖))
    (hΦ : Summable (fun y : latticeSubgroup n h ↦ ‖Φ y‖)) :
    Summable (fun x : latticeSubgroup n h ↦ ‖scalarConv h K Φ x‖) := by
  obtain ⟨hslice, hiter⟩ := (summable_prod_of_nonneg fun p : Lat n h × Lat n h ↦
    mul_nonneg (norm_nonneg (K (p.1 - p.2))) (norm_nonneg (Φ p.2))).mp
      (summable_prod_norm_scalarConv hK hΦ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    (hiter.mul_left ‖(h ^ n : ℝ)‖)
  rw [scalarConv_def, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hsx : Summable (fun y : Lat n h ↦ ‖K (x - y) • Φ y‖) :=
    (hslice x).congr fun y ↦ (norm_smul (K (x - y)) (Φ y)).symm
  exact (norm_tsum_le_tsum_norm hsx).trans_eq (tsum_congr fun y ↦ norm_smul _ _)

/-- $\ell_1$ norm inequality for `scalarConv` ($h \ge 0$). -/
theorem tsum_norm_scalarConv_le {n : ℕ} {h : ℝ} (hh : 0 ≤ h) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {K : latticeSubgroup n h → ℂ}
    {Φ : latticeSubgroup n h → E} (hK : Summable (fun z : latticeSubgroup n h ↦ ‖K z‖))
    (hΦ : Summable (fun y : latticeSubgroup n h ↦ ‖Φ y‖)) :
    (∑' x : latticeSubgroup n h, ‖scalarConv h K Φ x‖) ≤
      h ^ n * (∑' z : latticeSubgroup n h, ‖K z‖) * (∑' y : latticeSubgroup n h, ‖Φ y‖) := by
  have hprod := summable_prod_norm_scalarConv hK hΦ
  obtain ⟨hslice, hiter⟩ := (summable_prod_of_nonneg fun p : Lat n h × Lat n h ↦
    mul_nonneg (norm_nonneg (K (p.1 - p.2))) (norm_nonneg (Φ p.2))).mp hprod
  have hpt (x : Lat n h) : ‖scalarConv h K Φ x‖ ≤ h ^ n * ∑' y : Lat n h, ‖K (x - y)‖ * ‖Φ y‖ := by
    rw [scalarConv_def, norm_smul, Real.norm_of_nonneg (pow_nonneg hh n)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh n)
    have hsx : Summable (fun y : Lat n h ↦ ‖K (x - y) • Φ y‖) :=
      (hslice x).congr fun y ↦ (norm_smul (K (x - y)) (Φ y)).symm
    exact (norm_tsum_le_tsum_norm hsx).trans_eq (tsum_congr fun y ↦ norm_smul _ _)
  calc (∑' x : Lat n h, ‖scalarConv h K Φ x‖)
      ≤ ∑' x : Lat n h, h ^ n * ∑' y : Lat n h, ‖K (x - y)‖ * ‖Φ y‖ :=
        (summable_norm_scalarConv h hK hΦ).tsum_le_tsum hpt (hiter.mul_left (h ^ n))
    _ = h ^ n * ∑' p : Lat n h × Lat n h, ‖K (p.1 - p.2)‖ * ‖Φ p.2‖ := by
        rw [tsum_mul_left, hprod.tsum_prod]
    _ = h ^ n * ∑' q : Lat n h × Lat n h, ‖K q.1‖ * ‖Φ q.2‖ := by
        rw [← (scalarShearEquiv n h).symm.tsum_eq]; congr 1
        exact tsum_congr fun q ↦ by simp [scalarShearEquiv]
    _ = h ^ n * (∑' z : Lat n h, ‖K z‖) * (∑' y : Lat n h, ‖Φ y‖) := by
        rw [← hK.tsum_mul_tsum hΦ (hK.mul_of_nonneg hΦ (fun _ ↦ norm_nonneg _)
          (fun _ ↦ norm_nonneg _)), ← mul_assoc]

/-- Weighted Banach-algebra $\ell_1(h\mathbb{Z}^n)$ norm inequality for `scalarConv`
($h \ge 0$). -/
theorem tsum_mul_norm_scalarConv_le {n : ℕ} {h : ℝ} (hh : 0 ≤ h) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] {K : latticeSubgroup n h → ℂ}
    {Φ : latticeSubgroup n h → E} (hK : Summable (fun z : latticeSubgroup n h ↦ ‖K z‖))
    (hΦ : Summable (fun y : latticeSubgroup n h ↦ ‖Φ y‖)) :
    (∑' x : latticeSubgroup n h, h ^ n * ‖scalarConv h K Φ x‖) ≤
      (∑' z : latticeSubgroup n h, h ^ n * ‖K z‖) *
        (∑' y : latticeSubgroup n h, h ^ n * ‖Φ y‖) := by
  have hle := mul_le_mul_of_nonneg_left (tsum_norm_scalarConv_le hh hK hΦ) (pow_nonneg hh n)
  rw [← tsum_mul_left] at hle
  calc (∑' x : Lat n h, h ^ n * ‖scalarConv h K Φ x‖)
      ≤ h ^ n * (h ^ n * (∑' z : Lat n h, ‖K z‖) * (∑' y : Lat n h, ‖Φ y‖)) := hle
    _ = (h ^ n * ∑' z : Lat n h, ‖K z‖) * (h ^ n * ∑' y : Lat n h, ‖Φ y‖) := by ring
    _ = (∑' z : Lat n h, h ^ n * ‖K z‖) * (∑' y : Lat n h, h ^ n * ‖Φ y‖) := by
        rw [tsum_mul_left, tsum_mul_left]

theorem scalarConv_zero_left {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (Φ : latticeSubgroup n h → E)
    (x : latticeSubgroup n h) : scalarConv h 0 Φ x = 0 := by simp [scalarConv]

theorem scalarConv_zero_right {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (K : latticeSubgroup n h → ℂ)
    (x : latticeSubgroup n h) : scalarConv h K (0 : latticeSubgroup n h → E) x = 0 := by
  simp [scalarConv]

private theorem summable_scalarConv_term {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {h : ℝ} {K : Lat n h → ℂ} {Φ : Lat n h → E}
    (hK : Summable (fun z ↦ ‖K z‖)) (hΦ : Summable (fun y ↦ ‖Φ y‖)) (x : Lat n h) :
    Summable (fun y : Lat n h ↦ K (x - y) • Φ y) := by
  refine Summable.of_norm_bounded (hΦ.mul_left (∑' z : Lat n h, ‖K z‖)) fun y ↦ ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hK.le_tsum (x - y) fun _ _ ↦ norm_nonneg _) (norm_nonneg _)

theorem scalarConv_add_left {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [CompleteSpace E] {K₁ K₂ : latticeSubgroup n h → ℂ}
    {Φ : latticeSubgroup n h → E} (hK₁ : Summable (fun z ↦ ‖K₁ z‖))
    (hK₂ : Summable (fun z ↦ ‖K₂ z‖)) (hΦ : Summable (fun y ↦ ‖Φ y‖))
    (x : latticeSubgroup n h) :
    scalarConv h (fun z ↦ K₁ z + K₂ z) Φ x = scalarConv h K₁ Φ x + scalarConv h K₂ Φ x := by
  simp_rw [scalarConv_def, add_smul]
  rw [(summable_scalarConv_term hK₁ hΦ x).tsum_add (summable_scalarConv_term hK₂ hΦ x), smul_add]

theorem scalarConv_add_right {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [CompleteSpace E] {K : latticeSubgroup n h → ℂ}
    {Φ₁ Φ₂ : latticeSubgroup n h → E} (hK : Summable (fun z ↦ ‖K z‖))
    (hΦ₁ : Summable (fun y ↦ ‖Φ₁ y‖)) (hΦ₂ : Summable (fun y ↦ ‖Φ₂ y‖))
    (x : latticeSubgroup n h) :
    scalarConv h K (fun y ↦ Φ₁ y + Φ₂ y) x = scalarConv h K Φ₁ x + scalarConv h K Φ₂ x := by
  simp_rw [scalarConv_def, smul_add]
  rw [(summable_scalarConv_term hK hΦ₁ x).tsum_add (summable_scalarConv_term hK hΦ₂ x), smul_add]

theorem scalarConv_smul_left {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (c : ℂ) (K : latticeSubgroup n h → ℂ)
    (Φ : latticeSubgroup n h → E) (x : latticeSubgroup n h) :
    scalarConv h (fun z ↦ c * K z) Φ x = c • scalarConv h K Φ x := by
  simp_rw [scalarConv_def, mul_smul]
  rw [tsum_const_smul'' (L := SummationFilter.unconditional _) c,
    ← algebraMap_smul ℂ (h ^ n), ← algebraMap_smul ℂ (h ^ n), smul_comm]

theorem scalarConv_smul_right {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (c : ℂ) (K : latticeSubgroup n h → ℂ)
    (Φ : latticeSubgroup n h → E) (x : latticeSubgroup n h) :
    scalarConv h K (fun y ↦ c • Φ y) x = c • scalarConv h K Φ x := by
  simp_rw [scalarConv_def, smul_comm _ c]
  rw [tsum_const_smul'' (L := SummationFilter.unconditional _) c,
    ← algebraMap_smul ℂ (h ^ n), ← algebraMap_smul ℂ (h ^ n), smul_comm]

theorem scalarUnit_scalarConv {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (Φ : latticeSubgroup n h → E) (x : latticeSubgroup n h) :
    scalarConv h (scalarUnit h) Φ x = Φ x := by
  rw [scalarConv_def, tsum_eq_single x (fun y hy ↦ by
    rw [scalarUnit_of_ne_zero h (sub_ne_zero.mpr hy.symm), zero_smul])]
  rw [sub_self, scalarUnit_zero, ← algebraMap_smul ℂ (h ^ n), smul_smul, Complex.coe_algebraMap,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero n hh.ne'), Complex.ofReal_one, one_smul]

theorem scalarConv_scalarUnit {n : ℕ} {h : ℝ} (hh : 0 < h) (K : latticeSubgroup n h → ℂ)
    (x : latticeSubgroup n h) : scalarConv h K (scalarUnit h) x = K x := by
  rw [scalarConv_def, tsum_eq_single (0 : Lat n h) (fun y hy ↦ by
    rw [scalarUnit_of_ne_zero h hy, smul_zero])]
  rw [sub_zero, scalarUnit_zero, ← algebraMap_smul ℂ (h ^ n), smul_smul, Complex.coe_algebraMap,
    smul_eq_mul, mul_right_comm, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero n hh.ne'),
    Complex.ofReal_one, one_mul]

/-- Commutativity of `scalarConv` on complex-valued kernels. -/
theorem scalarConv_comm_complex {n : ℕ} (h : ℝ) (K L : latticeSubgroup n h → ℂ)
    (x : latticeSubgroup n h) : scalarConv h K L x = scalarConv h L K x := by
  rw [scalarConv_def, scalarConv_def]
  congr 1
  let e : Lat n h ≃ Lat n h :=
    { toFun := fun y ↦ x - y, invFun := fun y ↦ x - y
      left_inv := fun y ↦ sub_sub_cancel x y, right_inv := fun y ↦ sub_sub_cancel x y }
  rw [← e.tsum_eq]
  exact tsum_congr fun y ↦ by dsimp [e]; rw [sub_sub_cancel, mul_comm]

/-- Associativity of `scalarConv` for $\ell_1$ kernels $K, L : h\mathbb{Z}^n \to \mathbb{C}$
and $\Phi : h\mathbb{Z}^n \to E$. -/
theorem scalarConv_assoc {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {K L : latticeSubgroup n h → ℂ} {Φ : latticeSubgroup n h → E}
    (hK : Summable (fun z : latticeSubgroup n h ↦ ‖K z‖))
    (hL : Summable (fun z : latticeSubgroup n h ↦ ‖L z‖))
    (hΦ : Summable (fun z : latticeSubgroup n h ↦ ‖Φ z‖)) (x : latticeSubgroup n h) :
    scalarConv h K (scalarConv h L Φ) x = scalarConv h (scalarConv h K L) Φ x := by
  let F : Lat n h × Lat n h → E := fun p ↦ (K (x - p.1) * L (p.1 - p.2)) • Φ p.2
  have hF_norm : Summable (fun p : Lat n h × Lat n h ↦ ‖F p‖) := by
    have hK_shift : Summable (fun y : Lat n h ↦ ‖K (x - y)‖) := by
      let ex : Lat n h ≃ Lat n h :=
        { toFun := fun y ↦ x - y, invFun := fun y ↦ x - y
          left_inv := fun y ↦ sub_sub_cancel x y, right_inv := fun y ↦ sub_sub_cancel x y }
      exact ex.summable_iff.mpr hK
    have hprod_KΦ := hK_shift.mul_of_nonneg hΦ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (hprod_KΦ.mul_left (∑' w : Lat n h, ‖L w‖))
    dsimp [F]; rw [norm_smul, norm_mul]
    calc ‖K (x - p.1)‖ * ‖L (p.1 - p.2)‖ * ‖Φ p.2‖
        ≤ ‖K (x - p.1)‖ * (∑' w : Lat n h, ‖L w‖) * ‖Φ p.2‖ := by
          gcongr; exact hL.le_tsum (p.1 - p.2) fun _ _ ↦ norm_nonneg _
      _ = (∑' w : Lat n h, ‖L w‖) * (‖K (x - p.1)‖ * ‖Φ p.2‖) := by ring
  have hF : Summable F := Summable.of_norm hF_norm
  let e : Lat n h × Lat n h ≃ Lat n h × Lat n h :=
    { toFun := fun p ↦ (p.1 - p.2, p.2), invFun := fun q ↦ (q.1 + q.2, q.2)
      left_inv := fun p ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp }
  have hFe : Summable (fun q : Lat n h × Lat n h ↦ F (e.symm q)) :=
    e.symm.summable_iff.mpr hF
  have htermL (y : Lat n h) :
      K (x - y) • scalarConv h L Φ y = ((h ^ n : ℝ) : ℂ) • ∑' z : Lat n h, F (y, z) := by
    rw [scalarConv_def, ← algebraMap_smul ℂ (h ^ n), Complex.coe_algebraMap,
      smul_comm (K (x - y)) ((h ^ n : ℝ) : ℂ),
      ← tsum_const_smul'' (L := SummationFilter.unconditional _)]
    congr 1; exact tsum_congr fun z ↦ by dsimp [F]; rw [smul_smul]
  have htermR (z : Lat n h) :
      scalarConv h K L (x - z) • Φ z =
        ((h ^ n : ℝ) : ℂ) • ∑' u : Lat n h, F (e.symm (u, z)) := by
    rw [scalarConv_def, ← algebraMap_smul ℂ (h ^ n), Complex.coe_algebraMap, smul_assoc]
    congr 1
    let Rz : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight (Φ z)
    change Rz (∑' u : Lat n h, K ((x - z) - u) • L u) = _
    rw [Rz.map_tsum (summable_scalarConv_term hK hL (x - z))]
    refine tsum_congr fun u ↦ ?_
    change (K ((x - z) - u) • L u) • Φ z = F (u + z, z)
    dsimp [F]
    rw [add_sub_cancel_right, show x - (u + z) = (x - z) - u by abel]
  have hlhs : scalarConv h K (scalarConv h L Φ) x = ((h ^ n * h ^ n : ℝ) : ℂ) • ∑' p, F p := by
    rw [scalarConv_def, ← algebraMap_smul ℂ (h ^ n), Complex.coe_algebraMap]
    simp_rw [htermL]
    rw [tsum_const_smul'' (L := SummationFilter.unconditional _), ← hF.tsum_prod, smul_smul,
      ← Complex.ofReal_mul]
  have hrhs : scalarConv h (scalarConv h K L) Φ x = ((h ^ n * h ^ n : ℝ) : ℂ) • ∑' p, F p := by
    rw [scalarConv_def, ← algebraMap_smul ℂ (h ^ n), Complex.coe_algebraMap]
    simp_rw [htermR]
    let pc := Equiv.prodComm (Lat n h) (Lat n h)
    have hFpc : Summable (fun q : Lat n h × Lat n h ↦ F (e.symm (pc q))) :=
      pc.summable_iff.mpr hFe
    have htsum_eq : (∑' z : Lat n h, ∑' u : Lat n h, F (e.symm (u, z))) =
        ∑' q : Lat n h × Lat n h, F (e.symm q) := by
      rw [← pc.tsum_eq (fun q ↦ F (e.symm q))]; exact hFpc.tsum_prod.symm
    rw [tsum_const_smul'' (L := SummationFilter.unconditional _), htsum_eq, e.symm.tsum_eq,
      smul_smul, ← Complex.ofReal_mul]
  exact hlhs.trans hrhs.symm

/-- Periodic discrete Fourier convolution theorem for `scalarConv` on $\ell_1$ kernels ($E$ any
complete normed $\mathbb{C}$-vector space). -/
theorem discreteFourierPeriodic_scalarConv {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {K : latticeSubgroup n h → ℂ} {Φ : latticeSubgroup n h → E}
    (hK : Summable (fun z : latticeSubgroup n h ↦ ‖K z‖))
    (hΦ : Summable (fun y : latticeSubgroup n h ↦ ‖Φ y‖))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourierPeriodic h (scalarConv h K Φ) ξ =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        (discreteFourierPeriodic h K ξ • discreteFourierPeriodic h Φ ξ) := by
  let e : Lat n h → ℂ := fun x ↦ Complex.exp (Complex.I * (@inner ℝ _ _ (x : Rn n) ξ : ℂ))
  have he_norm (x : Lat n h) : ‖e x‖ = 1 := by
    dsimp [e]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have he_add (z y : Lat n h) : e (z + y) = e z * e y := by
    dsimp [e]; rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  let u : Lat n h → ℂ := fun z ↦ e z * K z
  let v : Lat n h → E := fun y ↦ e y • Φ y
  have hu : Summable u := by simpa [u] using summable_exp_inner_smul_of_summable_norm hK ξ
  have hv : Summable v := summable_exp_inner_smul_of_summable_norm hΦ ξ
  let P : Lat n h × Lat n h → E := fun r ↦ u r.1 • v r.2
  have hP : Summable P := by
    refine Summable.of_norm <| (hK.mul_of_nonneg hΦ (fun _ ↦ norm_nonneg _)
      (fun _ ↦ norm_nonneg _)).congr fun r ↦ ?_
    dsimp [P, u, v]; rw [norm_smul, norm_mul, norm_smul, he_norm, he_norm, one_mul, one_mul]
  let M : Lat n h × Lat n h → E := fun p ↦ e p.1 • (K (p.1 - p.2) • Φ p.2)
  have hMP (r : Lat n h × Lat n h) : M ((scalarShearEquiv n h).symm r) = P r := by
    dsimp [M, P, u, v, scalarShearEquiv]
    rw [add_sub_cancel_right, he_add r.1 r.2]; simp only [smul_smul]; congr 1; ring
  have hM : Summable M := ((scalarShearEquiv n h).summable_iff.mpr hP).congr fun p ↦ by
    simpa using (hMP (scalarShearEquiv n h p)).symm
  let c2pi : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2)
  let ch : ℝ := h ^ n / c2pi
  have hc2pi_pos : 0 < c2pi := Real.rpow_pos_of_pos Real.two_pi_pos ((n : ℝ) / 2)
  have hconst : ch * h ^ n = c2pi * (ch * ch) := by dsimp [ch]; field_simp [hc2pi_pos.ne']
  have hterm_M (x : Lat n h) :
      e x • scalarConv h K Φ x = ((h ^ n : ℝ) : ℂ) • ∑' y : Lat n h, M (x, y) := by
    rw [scalarConv_def, ← algebraMap_smul ℂ (h ^ n), Complex.coe_algebraMap,
      smul_comm (e x) ((h ^ n : ℝ) : ℂ),
      ← tsum_const_smul'' (L := SummationFilter.unconditional _)]
  rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def, discreteFourierPeriodic_def]
  change (ch : ℂ) • ∑' x : Lat n h, e x • scalarConv h K Φ x =
    (c2pi : ℂ) • (((ch : ℂ) • ∑' z : Lat n h, u z) • ((ch : ℂ) • ∑' y : Lat n h, v y))
  simp_rw [hterm_M]
  rw [tsum_const_smul'' (L := SummationFilter.unconditional _), ← hM.tsum_prod, smul_smul,
    ← Complex.ofReal_mul, hconst, Complex.ofReal_mul, Complex.ofReal_mul,
    ← smul_smul (c2pi : ℂ)]
  congr 1
  rw [smul_eq_mul, mul_smul (ch : ℂ) (∑' z : Lat n h, u z),
    smul_comm (∑' z : Lat n h, u z) (ch : ℂ), smul_smul (ch : ℂ) (ch : ℂ)]
  congr 1
  calc ∑' p : Lat n h × Lat n h, M p
      = ∑' r : Lat n h × Lat n h, M ((scalarShearEquiv n h).symm r) :=
        ((scalarShearEquiv n h).symm.tsum_eq M).symm
    _ = ∑' r : Lat n h × Lat n h, P r := tsum_congr hMP
    _ = ∑' z : Lat n h, ∑' y : Lat n h, u z • v y := hP.tsum_prod
    _ = ∑' z : Lat n h, ((ContinuousLinearMap.id ℂ ℂ).smulRight (∑' y : Lat n h, v y)) (u z) :=
        tsum_congr fun z ↦ by
          change ∑' y : Lat n h, u z • v y = u z • ∑' y : Lat n h, v y
          rw [tsum_const_smul'' (L := SummationFilter.unconditional _) (u z)]
    _ = (∑' z : Lat n h, u z) • ∑' y : Lat n h, v y :=
        (((ContinuousLinearMap.id ℂ ℂ).smulRight (∑' y : Lat n h, v y)).map_tsum hu).symm

/-- Discrete Fourier convolution theorem for `scalarConv` on $\ell_1$ kernels ($E$ any complete
normed $\mathbb{C}$-vector space). -/
theorem discreteFourier_scalarConv {n : ℕ} (h : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {K : latticeSubgroup n h → ℂ} {Φ : latticeSubgroup n h → E}
    (hK : Summable (fun z : latticeSubgroup n h ↦ ‖K z‖))
    (hΦ : Summable (fun y : latticeSubgroup n h ↦ ‖Φ y‖))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    discreteFourier h (scalarConv h K Φ) ξ =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        (discreteFourier h K ξ • discreteFourier h Φ ξ) := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [discreteFourier_of_mem _ hξ, discreteFourier_of_mem _ hξ, discreteFourier_of_mem _ hξ,
      discreteFourierPeriodic_scalarConv h hK hΦ ξ]
  · simp [discreteFourier_of_notMem, hξ]

/-- Commutation of a continuous $\mathbb{C}$-linear map with `scalarConv`. -/
theorem ContinuousLinearMap.comp_scalarConv {n : ℕ} (h : ℝ) {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] (L : E →L[ℂ] F) {K : latticeSubgroup n h → ℂ}
    {Φ : latticeSubgroup n h → E} (hK : Summable (fun z : latticeSubgroup n h ↦ ‖K z‖))
    (hΦ : Summable (fun y : latticeSubgroup n h ↦ ‖Φ y‖)) (x : latticeSubgroup n h) :
    L (scalarConv h K Φ x) = scalarConv h K (fun y ↦ L (Φ y)) x := by
  rw [scalarConv_def, scalarConv_def]
  change (L.restrictScalars ℝ) ((h ^ n : ℝ) • ∑' y : Lat n h, K (x - y) • Φ y) = _
  rw [(L.restrictScalars ℝ).map_smul, ContinuousLinearMap.coe_restrictScalars',
    L.map_tsum (summable_scalarConv_term hK hΦ x)]
  congr 1; exact tsum_congr fun y ↦ L.map_smul _ _

private theorem one_add_norm_sq_pow_le_sub' {n : ℕ} (x y : Rn n) (k : ℕ) :
    (1 + ‖x‖ ^ 2) ^ k ≤ 2 ^ k * (1 + ‖y‖ ^ 2) ^ k * (1 + ‖x - y‖ ^ 2) ^ k := by
  have h1 : 1 + ‖x‖ ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) * (1 + ‖x - y‖ ^ 2) := by
    have hadd : ‖x‖ ^ 2 ≤ (‖y‖ + ‖x - y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [add_sub_cancel] using norm_add_le y (x - y)) 2
    nlinarith [sq_nonneg (‖y‖ - ‖x - y‖), mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg ‖x - y‖)]
  calc (1 + ‖x‖ ^ 2) ^ k
      ≤ (2 * (1 + ‖y‖ ^ 2) * (1 + ‖x - y‖ ^ 2)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = 2 ^ k * (1 + ‖y‖ ^ 2) ^ k * (1 + ‖x - y‖ ^ 2) ^ k := by rw [mul_pow, mul_pow]

/-- Preservation of rapid decay under `scalarConv` ($h > 0$). -/
theorem IsRapidDecayLattice.scalarConv {n : ℕ} {h : ℝ} (hh : 0 < h) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    {K : latticeSubgroup n h → ℂ} {Φ : latticeSubgroup n h → E}
    (hK : IsRapidDecayLattice K) (hΦ : IsRapidDecayLattice Φ) :
    IsRapidDecayLattice (Papers.arxiv_2105_00355.scalarConv h K Φ) := by
  refine isRapidDecayLattice_iff_nat.mpr fun k ↦ ?_
  obtain ⟨CK, hCK0, hCK⟩ := isRapidDecayLattice_iff_nat.mp hK k
  let S : ℝ := ∑' y : Lat n h, (1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  refine ⟨h ^ n * (2 ^ k * CK) * S, by positivity, fun x ↦ ?_⟩
  have hsum_norm : Summable (fun y : Lat n h ↦ ‖K (x - y) • Φ y‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
      ((hΦ.summable_norm hh).mul_left (∑' z : Lat n h, ‖K z‖))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((hK.summable_norm hh).le_tsum (x - y) fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
  have hterm (y : Lat n h) :
      (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖K (x - y) • Φ y‖ ≤
        (2 ^ k * CK) * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) := by
    have hp : (1 + ‖(x : Rn n)‖ ^ 2) ^ k ≤
        2 ^ k * (1 + ‖(y : Rn n)‖ ^ 2) ^ k * (1 + ‖((x - y : Lat n h) : Rn n)‖ ^ 2) ^ k := by
      simpa [AddSubgroup.coe_sub] using one_add_norm_sq_pow_le_sub' (x : Rn n) (y : Rn n) k
    rw [norm_smul]
    calc (1 + ‖(x : Rn n)‖ ^ 2) ^ k * (‖K (x - y)‖ * ‖Φ y‖)
        ≤ (2 ^ k * (1 + ‖(y : Rn n)‖ ^ 2) ^ k *
            (1 + ‖((x - y : Lat n h) : Rn n)‖ ^ 2) ^ k) * (‖K (x - y)‖ * ‖Φ y‖) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = 2 ^ k * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) *
            ((1 + ‖((x - y : Lat n h) : Rn n)‖ ^ 2) ^ k * ‖K (x - y)‖) := by ring
      _ ≤ 2 ^ k * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) * CK :=
          mul_le_mul_of_nonneg_left (hCK (x - y)) (by positivity)
      _ = (2 ^ k * CK) * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) := by ring
  calc (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Papers.arxiv_2105_00355.scalarConv h K Φ x‖
      = h ^ n * ((1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖∑' y : Lat n h, K (x - y) • Φ y‖) := by
        rw [scalarConv_def, norm_smul, Real.norm_of_nonneg (pow_nonneg hh.le n)]; ring
    _ ≤ h ^ n * ((1 + ‖(x : Rn n)‖ ^ 2) ^ k * ∑' y : Lat n h, ‖K (x - y) • Φ y‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_norm) (by positivity))
          (pow_nonneg hh.le n)
    _ = h ^ n * ∑' y : Lat n h, (1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖K (x - y) • Φ y‖ := by
        rw [← tsum_mul_left]
    _ ≤ h ^ n * ∑' y : Lat n h, (2 ^ k * CK) * ((1 + ‖(y : Rn n)‖ ^ 2) ^ k * ‖Φ y‖) :=
        mul_le_mul_of_nonneg_left
          (Summable.tsum_le_tsum hterm (hsum_norm.mul_left _)
            ((hΦ.summable_weight_mul_norm hh k).mul_left (2 ^ k * CK)))
          (pow_nonneg hh.le n)
    _ = h ^ n * (2 ^ k * CK) * S := by rw [tsum_mul_left]; dsimp [S]; ring

/-! ### 5. Semidiscrete Heat Semigroup ($\alpha = 1$) via `discreteHeatKernel` -/

/-- Convolution representation $\exp(t e^{i\theta} \Delta_h) \Phi = K(\cdot, t e^{i\theta})
\star_h \Phi$ (`LevyLeblond_Preprint.tex:695`, eq. `discreteConvolutionHeat`). -/
theorem fractionalSemigroup_one_eq_scalarConv_discreteHeatKernel {n : ℕ} {h : ℝ} (hh : 0 < h)
    (θ t : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    fractionalSemigroup h 1 θ t Φ x =
      scalarConv h (discreteHeatKernel h ((t : ℂ) * Complex.exp (Complex.I * θ))) Φ x := by
  let z : ℂ := (t : ℂ) * Complex.exp (Complex.I * θ)
  have hK : Summable (fun y : Lat n h ↦ ‖discreteHeatKernel h z y‖) :=
    summable_norm_discreteHeatKernel hh z
  rw [← discreteFourierInv_discreteFourier_l1 hh (summable_norm_scalarConv h hK hΦ) x,
    fractionalSemigroup_def]
  refine discreteFourierInv_congr_ae ?_ x
  filter_upwards [ae_restrict_mem (measurableSet_brillouinZone n h)] with ξ hξ
  rw [discreteFourier_scalarConv h hK hΦ ξ, discreteFourier_of_mem (discreteHeatKernel h z) hξ,
    discreteFourier_of_mem Φ hξ, discreteFourierPeriodic_discreteHeatKernel hh z ξ, ← smul_assoc,
    smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add Real.two_pi_pos,
    add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul, Real.rpow_one]
  congr 1; dsimp [z]; ring_nf

/-- Explicit Clifford discrete-convolution form (`eq. discreteConvolutionHeat`) of
$\exp(t e^{i\theta} \Delta_h) \Phi$. -/
theorem fractionalSemigroup_one_eq_discreteConv_discreteHeatKernel {n p q : ℕ} {h : ℝ}
    (hh : 0 < h) (θ t : ℝ) {Φ : latticeSubgroup n h → ClComplex p q}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    fractionalSemigroup h 1 θ t Φ x = discreteConv h
      (fun y ↦ algebraMap ℂ (ClComplex p q)
        (discreteHeatKernel h ((t : ℂ) * Complex.exp (Complex.I * θ)) y)) Φ x := by
  rw [fractionalSemigroup_one_eq_scalarConv_discreteHeatKernel hh θ t hΦ x,
    scalarConv_eq_discreteConv]

/-- Pointwise series form $\sum_{y \in h\mathbb{Z}^n} h^n K(x - y, t e^{i\theta}) \Phi(y)$ of
$\exp(t e^{i\theta}\Delta_h)\Phi$ (`LevyLeblond_Preprint.tex:695`). -/
theorem fractionalSemigroup_one_eq_tsum_discreteHeatKernel {n : ℕ} {h : ℝ} (hh : 0 < h)
    (θ t : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : Summable (fun x : latticeSubgroup n h ↦ ‖Φ x‖)) (x : latticeSubgroup n h) :
    fractionalSemigroup h 1 θ t Φ x = ∑' y : latticeSubgroup n h,
      ((h ^ n : ℝ) : ℂ) •
        (discreteHeatKernel h ((t : ℂ) * Complex.exp (Complex.I * θ)) (x - y) • Φ y) := by
  rw [fractionalSemigroup_one_eq_scalarConv_discreteHeatKernel hh θ t hΦ x, scalarConv_def,
    ← algebraMap_smul ℂ (h ^ n), Complex.coe_algebraMap,
    tsum_const_smul'' (L := SummationFilter.unconditional _)]

/-- Preservation of rapid decay by the $\alpha = 1$ semidiscrete heat semigroup
$\exp(t e^{i\theta}\Delta_h)$ ($h > 0$). -/
theorem IsRapidDecayLattice.fractionalSemigroup_one {n : ℕ} {h : ℝ} (hh : 0 < h) (θ t : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] {Φ : latticeSubgroup n h → E}
    (hΦ : IsRapidDecayLattice Φ) :
    IsRapidDecayLattice (Papers.arxiv_2105_00355.fractionalSemigroup h 1 θ t Φ) := by
  have heq : Papers.arxiv_2105_00355.fractionalSemigroup h 1 θ t Φ =
      Papers.arxiv_2105_00355.scalarConv h
        (discreteHeatKernel h ((t : ℂ) * Complex.exp (Complex.I * θ))) Φ :=
    funext fun x ↦ fractionalSemigroup_one_eq_scalarConv_discreteHeatKernel hh θ t
      (hΦ.summable_norm hh) x
  rw [heq]
  exact (isRapidDecayLattice_discreteHeatKernel hh _).scalarConv hh hΦ

end Papers.arxiv_2105_00355
