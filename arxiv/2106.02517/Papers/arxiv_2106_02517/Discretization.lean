module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Michael Perlmutter, Nada
   Sissouno, Aditya Viswanathan, "Phase Retrieval for $L^2([-\pi,\pi])$ via the Provably
   Accurate and Noise Robust Numerical Inversion of Spectrogram Measurements", arXiv:2106.02517,
   https://arxiv.org/abs/2106.02517, DOI: https://doi.org/10.1007/s00041-022-09988-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02517.FourierMasks

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Continuous-to-Discrete Discretization of Spectrogram Measurements

Formalization of Section 2 and Appendix A of
*Phase Retrieval for $L^2([-\pi,\pi])$ via the Provably Accurate and Noise Robust Numerical
Inversion of Spectrogram Measurements* (`arXiv:2106.02517`), approximating continuous STFT
spectrogram measurements `Z` by truncated trigonometric polynomial integrals `T` and discrete DFT
measurements `T'`.

## Main declarations

* `Papers.arxiv_2106_02517.measZFull`, `Papers.arxiv_2106_02517.measZ`,
  `Papers.arxiv_2106_02517.measT`, `Papers.arxiv_2106_02517.measTPrime`,
  `Papers.arxiv_2106_02517.sampleGrid`, `Papers.arxiv_2106_02517.vecX`,
  `Papers.arxiv_2106_02517.vecY`, `Papers.arxiv_2106_02517.vecZ`: continuous and discretized
  spectrogram matrices and grid-sampled vectors (Eqs. (1), (3), (7), (8), (10)).
* `Papers.arxiv_2106_02517.measZ_eq_measZFull`,
  `Papers.arxiv_2106_02517.measZ_eq_periodizeMask`: reduction of the continuous measurement
  integral to `[-π, π]` and to the `2π`-periodized mask (Eq. (4)).
* `Papers.arxiv_2106_02517.fourierProj_uniform_bound`: boundedness and uniform approximation
  error of truncated Fourier projections.
* `Papers.arxiv_2106_02517.measZ_sub_measT_trigPoly_le`,
  `Papers.arxiv_2106_02517.measZ_sub_measT_compact_le`: `\ell^\infty` bounds on `Z - T` under
  trigonometric polynomial and compactly supported masks.
* `Papers.arxiv_2106_02517.integral_fourierProj_mul_eq_sum`,
  `Papers.arxiv_2106_02517.measT_eq_measTPrime`: exact quadrature identity converting `T` into
  the discrete sum `T'`.
* `Papers.arxiv_2106_02517.measT_sub_measTPrime_compact_le`,
  `Papers.arxiv_2106_02517.measZ_sub_measTPrime_compact_le`: `\ell^\infty` bounds comparing `T`
  and `T'`.
* `Papers.arxiv_2106_02517.dftVec_vecX_eq_fourierCoeffPi`,
  `Papers.arxiv_2106_02517.vecZ_mem_centeredRange_of_ne_zero`: DFT identity `x̂_n = f̂(n)` on
  `[s]_c` and support localization of `z` in `[δ]_c ⊆ [δ + 1]_c`.

## Source correspondence

* `arXiv_main.tex`: Sec 2 & App A (Eqs. (3), (4), (10)).

## Formalization notes

None.
-/

public section

open scoped BigOperators ComplexConjugate Matrix
open MeasureTheory

namespace Papers.arxiv_2106_02517

/-! ### 1. Continuous and Discretized Measurements and Sampled Vectors -/

section Definitions

/-- Full-line continuous spectrogram matrix
`Z^{full}_{ω,ℓ} = ‖∫ (x : ℝ), f(x) m̃(x - 2πℓ/d) exp(-i ω x) dx‖²`. -/
@[expose] noncomputable def measZFull (f m_tilde : ℝ → ℂ) (d : ℕ) :
    Matrix (centeredRange d) (centeredRange d) ℂ :=
  Matrix.of fun ω ℓ ↦
    ((‖∫ x : ℝ, f x * m_tilde (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
      Complex.exp (-Complex.I * (ω.1 : ℝ) * x)‖ ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `measZFull`. -/
theorem measZFull_def (f m_tilde : ℝ → ℂ) (d : ℕ) :
    measZFull f m_tilde d = Matrix.of fun ω ℓ ↦
      ((‖∫ x : ℝ, f x * m_tilde (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
        Complex.exp (-Complex.I * (ω.1 : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) := rfl

/-- Pointwise entry formula for `measZFull`. -/
@[simp, grind =]
theorem measZFull_apply (f m_tilde : ℝ → ℂ) (d : ℕ) (ω ℓ : centeredRange d) :
    measZFull f m_tilde d ω ℓ =
      ((‖∫ x : ℝ, f x * m_tilde (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
        Complex.exp (-Complex.I * (ω.1 : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) := rfl

/-- Interval-restricted continuous spectrogram matrix
`Z_{ω,ℓ} = ‖∫_{-π}^{π} f(x) m(x - 2πℓ/d) exp(-i ω x) dx‖²`. -/
@[expose] noncomputable def measZ (f m : ℝ → ℂ) (d : ℕ) :
    Matrix (centeredRange d) (centeredRange d) ℂ :=
  Matrix.of fun ω ℓ ↦
    ((‖∫ x in (-Real.pi)..Real.pi, f x * m (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
      Complex.exp (-Complex.I * (ω.1 : ℝ) * x)‖ ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `measZ`. -/
theorem measZ_def (f m : ℝ → ℂ) (d : ℕ) :
    measZ f m d = Matrix.of fun ω ℓ ↦
      ((‖∫ x in (-Real.pi)..Real.pi, f x * m (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
        Complex.exp (-Complex.I * (ω.1 : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) := rfl

/-- Pointwise entry formula for `measZ`. -/
@[simp, grind =]
theorem measZ_apply (f m : ℝ → ℂ) (d : ℕ) (ω ℓ : centeredRange d) :
    measZ f m d ω ℓ =
      ((‖∫ x in (-Real.pi)..Real.pi, f x * m (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
        Complex.exp (-Complex.I * (ω.1 : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) := rfl

/-- Projected continuous spectrogram matrix
`T_{ω,ℓ} = ‖∫_{-π}^{π} (P_S f)(x) (P_R m)(x - 2πℓ/d) exp(-i ω x) dx‖²`. -/
@[expose] noncomputable def measT (f m : ℝ → ℂ) (d s r : ℕ) :
    Matrix (centeredRange d) (centeredRange d) ℂ :=
  Matrix.of fun ω ℓ ↦
    ((‖∫ x in (-Real.pi)..Real.pi,
      fourierProj (centeredRange s) f x *
        fourierProj (centeredRange r) m (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
        Complex.exp (-Complex.I * (ω.1 : ℝ) * x)‖ ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `measT`. -/
theorem measT_def (f m : ℝ → ℂ) (d s r : ℕ) :
    measT f m d s r = Matrix.of fun ω ℓ ↦
      ((‖∫ x in (-Real.pi)..Real.pi,
        fourierProj (centeredRange s) f x *
          fourierProj (centeredRange r) m (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
          Complex.exp (-Complex.I * (ω.1 : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) := rfl

/-- Pointwise entry formula for `measT`. -/
@[simp, grind =]
theorem measT_apply (f m : ℝ → ℂ) (d s r : ℕ) (ω ℓ : centeredRange d) :
    measT f m d s r ω ℓ =
      ((‖∫ x in (-Real.pi)..Real.pi,
        fourierProj (centeredRange s) f x *
          fourierProj (centeredRange r) m (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
          Complex.exp (-Complex.I * (ω.1 : ℝ) * x)‖ ^ 2 : ℝ) : ℂ) := rfl

/-- Equispaced grid sampling `g(2π p / d)` on `p ∈ ℤ`. -/
@[expose] noncomputable def sampleGrid (d : ℕ) (g : ℝ → ℂ) (p : ℤ) : ℂ :=
  g (2 * Real.pi * (p : ℝ) / d)

/-- Definitional formula for `sampleGrid`. -/
theorem sampleGrid_def (d : ℕ) (g : ℝ → ℂ) :
    sampleGrid d g = fun p : ℤ ↦ g (2 * Real.pi * (p : ℝ) / d) := rfl

/-- Pointwise evaluation formula for `sampleGrid`. -/
@[simp, grind =]
theorem sampleGrid_apply (d : ℕ) (g : ℝ → ℂ) (p : ℤ) :
    sampleGrid d g p = g (2 * Real.pi * (p : ℝ) / d) := rfl

/-- Discretized projected signal vector `x_p = (P_S f)(2π p / d)`. -/
@[expose] noncomputable def vecX (f : ℝ → ℂ) (d s : ℕ) : ℤ → ℂ :=
  sampleGrid d (fourierProj (centeredRange s) f)

/-- Definitional formula for `vecX`. -/
theorem vecX_def (f : ℝ → ℂ) (d s : ℕ) :
    vecX f d s = sampleGrid d (fourierProj (centeredRange s) f) := rfl

/-- Pointwise evaluation formula for `vecX`. -/
@[simp, grind =]
theorem vecX_apply (f : ℝ → ℂ) (d s : ℕ) (p : ℤ) :
    vecX f d s p = fourierProj (centeredRange s) f (2 * Real.pi * (p : ℝ) / d) := rfl

/-- Discretized projected mask vector `y_p = (P_R m)(2π p / d)`. -/
@[expose] noncomputable def vecY (m : ℝ → ℂ) (d r : ℕ) : ℤ → ℂ :=
  sampleGrid d (fourierProj (centeredRange r) m)

/-- Definitional formula for `vecY`. -/
theorem vecY_def (m : ℝ → ℂ) (d r : ℕ) :
    vecY m d r = sampleGrid d (fourierProj (centeredRange r) m) := rfl

/-- Pointwise evaluation formula for `vecY`. -/
@[simp, grind =]
theorem vecY_apply (m : ℝ → ℂ) (d r : ℕ) (p : ℤ) :
    vecY m d r p = fourierProj (centeredRange r) m (2 * Real.pi * (p : ℝ) / d) := rfl

/-- Discretized mask vector `z_p = m(2π p / d)`. -/
@[expose] noncomputable def vecZ (m : ℝ → ℂ) (d : ℕ) : ℤ → ℂ :=
  sampleGrid d m

/-- Definitional formula for `vecZ`. -/
theorem vecZ_def (m : ℝ → ℂ) (d : ℕ) : vecZ m d = sampleGrid d m := rfl

/-- Pointwise evaluation formula for `vecZ`. -/
@[simp, grind =]
theorem vecZ_apply (m : ℝ → ℂ) (d : ℕ) (p : ℤ) :
    vecZ m d p = m (2 * Real.pi * (p : ℝ) / d) := rfl

/-- Discrete spectrogram matrix
`T'_{ω,ℓ} = (4π² / d²) |∑_{p ∈ [d]_c} x_p (S_{-ℓ} z)_p exp(-2π i ω p / d)|²`. -/
@[expose] noncomputable def measTPrime (x z : ℤ → ℂ) (d : ℕ) :
    Matrix (centeredRange d) (centeredRange d) ℂ :=
  Matrix.of fun ω ℓ ↦
    ((4 * Real.pi ^ 2 * ‖dftVec d (fun p ↦ x p * circShift d (-ℓ.1) z p) ω.1‖ ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `measTPrime`. -/
theorem measTPrime_def (x z : ℤ → ℂ) (d : ℕ) :
    measTPrime x z d = Matrix.of fun ω ℓ ↦
      ((4 * Real.pi ^ 2 * ‖dftVec d (fun p ↦ x p * circShift d (-ℓ.1) z p) ω.1‖ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Pointwise entry formula for `measTPrime`. -/
@[simp, grind =]
theorem measTPrime_apply (x z : ℤ → ℂ) (d : ℕ) (ω ℓ : centeredRange d) :
    measTPrime x z d ω ℓ =
      ((4 * Real.pi ^ 2 * ‖dftVec d (fun p ↦ x p * circShift d (-ℓ.1) z p) ω.1‖ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Equivalent sum form of `measTPrime` matching Eq. (10) for `0 < d`. -/
theorem measTPrime_apply_eq_sum {d : ℕ} (hd : 0 < d) (x z : ℤ → ℂ) (ω ℓ : centeredRange d) :
    measTPrime x z d ω ℓ =
      ((‖(2 * Real.pi / d : ℂ) * ∑ p ∈ centeredRange d,
        x p * circShift d (-ℓ.1) z p *
          Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d)‖ ^ 2 : ℝ) : ℂ) := by
  rw [measTPrime_apply, dftVec_apply]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  congr 1
  have hnorm : ‖(2 * Real.pi / d : ℂ) * ∑ p ∈ centeredRange d,
      x p * circShift d (-ℓ.1) z p *
        Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d)‖ =
      2 * Real.pi * ‖(d : ℂ)⁻¹ * ∑ p ∈ centeredRange d,
        x p * circShift d (-ℓ.1) z p *
          Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_div, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_natCast,
      norm_inv, Complex.norm_natCast, div_eq_mul_inv]
    ring
  rw [hnorm, mul_pow]
  ring

end Definitions

/-! ### 2. Domain Restriction and Periodization of Continuous Measurements -/

section DomainAndPeriodization

private lemma neg_pi_lt_pi : -Real.pi < Real.pi := by linarith [Real.pi_pos]

/-- Grid sampling of a `2π`-periodic function depends only on `p modCentered d`. -/
theorem sampleGrid_modCentered {d : ℕ} (hd : 0 < d) {g : ℝ → ℂ}
    (hper : Function.Periodic g (2 * Real.pi)) (p : ℤ) :
    sampleGrid d g (modCentered d p) = sampleGrid d g p := by
  rw [sampleGrid_apply, sampleGrid_apply]
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (modCentered_modeq d p).symm
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have harg : 2 * Real.pi * (modCentered d p : ℝ) / d =
      2 * Real.pi * (p : ℝ) / d + (q : ℝ) * (2 * Real.pi) := by
    have hq_r : (modCentered d p : ℝ) = (p : ℝ) + (d : ℝ) * (q : ℝ) := by
      exact_mod_cast (by linarith : modCentered d p = p + (d : ℤ) * q)
    rw [hq_r]; field_simp
  rw [harg]
  simpa [zsmul_eq_mul] using hper.zsmul q (2 * Real.pi * (p : ℝ) / d)

/-- Shifting `sampleGrid d g` circularly coincides with shifting its argument by `ℓ` when `g` is
`2π`-periodic. -/
theorem circShift_sampleGrid {d : ℕ} (hd : 0 < d) {g : ℝ → ℂ}
    (hper : Function.Periodic g (2 * Real.pi)) (ℓ p : ℤ) :
    circShift d ℓ (sampleGrid d g) p = g (2 * Real.pi * ((p + ℓ : ℤ) : ℝ) / d) := by
  rw [circShift_apply, sampleGrid_modCentered hd hper (p + ℓ), sampleGrid_apply]

/-- For a continuous function supported in `[-π, π]`, its support is actually contained in the
open interval `(-π, π)`. -/
theorem support_subset_Ioo_of_continuous_of_support_Icc {f : ℝ → ℂ} (hf : Continuous f)
    (hsupp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi) :
    Function.support f ⊆ Set.Ioo (-Real.pi) Real.pi := by
  have hnot_mem : ∀ x : ℝ, x ∉ Set.Icc (-Real.pi) Real.pi → f x = 0 := fun x hx ↦
    Function.notMem_support.mp fun h ↦ hx (hsupp h)
  have hpi : f Real.pi = 0 := by
    have hlim : Filter.Tendsto (fun y : ℝ ↦ (0 : ℂ)) (nhdsWithin Real.pi (Set.Ioi Real.pi))
        (nhds (f Real.pi)) := by
      refine (hf.continuousWithinAt).tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hnot_mem y (fun hc ↦ (Set.mem_Ioi.mp hy).not_ge hc.2)
    exact (tendsto_const_nhds_iff.mp hlim).symm
  have hnpi : f (-Real.pi) = 0 := by
    have hlim : Filter.Tendsto (fun y : ℝ ↦ (0 : ℂ))
        (nhdsWithin (-Real.pi) (Set.Iio (-Real.pi))) (nhds (f (-Real.pi))) := by
      refine (hf.continuousWithinAt).tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hnot_mem y (fun hc ↦ (Set.mem_Iio.mp hy).not_ge hc.1)
    exact (tendsto_const_nhds_iff.mp hlim).symm
  intro x hx
  have hcc := hsupp hx
  refine ⟨lt_of_le_of_ne hcc.1 fun h ↦ hx (h ▸ hnpi),
    lt_of_le_of_ne hcc.2 fun h ↦ hx (h.symm ▸ hpi)⟩

/-- Equality Eq. (3): when `supp(f) ⊆ [-π, π]` and `f` is continuous,
the full-line spectrogram `measZFull` equals `measZ` over `[-π, π]`. -/
theorem measZ_eq_measZFull {f m_tilde : ℝ → ℂ} (hf : Continuous f)
    (hsupp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi) (d : ℕ) :
    measZ f m_tilde d = measZFull f m_tilde d := by
  ext ω ℓ
  rw [measZ_apply, measZFull_apply]
  have hinter : ∫ x in Set.Ioc (-Real.pi) Real.pi,
      f x * m_tilde (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
        Complex.exp (-Complex.I * (ω.1 : ℝ) * x) =
      ∫ x : ℝ, f x * m_tilde (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
        Complex.exp (-Complex.I * (ω.1 : ℝ) * x) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hfx : f x = 0 := by
      by_contra hne
      have hIoo := support_subset_Ioo_of_continuous_of_support_Icc hf hsupp hne
      exact hx ⟨hIoo.1, hIoo.2.le⟩
    simp [hfx]
  rw [intervalIntegral.integral_of_le neg_pi_lt_pi.le, hinter]

/-- Equality Eq. (4): under `supp(f) ⊆ (-a, a)` and `supp(m̃) ⊆ (-b, b)`
with `a + b ≤ π` and odd `d`, replacing `m̃` by `periodizeMask m̃` leaves `measZ` unchanged. -/
theorem measZ_eq_periodizeMask {f m_tilde : ℝ → ℂ} {a b : ℝ}
    (hf_supp : Function.support f ⊆ Set.Ioo (-a) a)
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b)
    (hab : a + b ≤ Real.pi) {d : ℕ} (hd : Odd d) :
    measZ f m_tilde d = measZ f (periodizeMask m_tilde) d := by
  ext ω ℓ
  rw [measZ_apply, measZ_apply]
  have hinter : ∫ x in (-Real.pi)..Real.pi,
      f x * m_tilde (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
        Complex.exp (-Complex.I * (ω.1 : ℝ) * x) =
      ∫ x in (-Real.pi)..Real.pi,
        f x * periodizeMask m_tilde (x - 2 * Real.pi * (ℓ.1 : ℝ) / d) *
          Complex.exp (-Complex.I * (ω.1 : ℝ) * x) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    by_cases hfx : f x = 0
    · simp [hfx]
    · have hx := hf_supp hfx
      rw [Set.mem_Ioo] at hx
      have hℓ := (mem_centeredRange_iff_abs_of_odd hd).mp ℓ.2
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
      have hshift_lt : |2 * Real.pi * (ℓ.1 : ℝ) / d| < Real.pi := by
        have hℓ_r : |2 * (ℓ.1 : ℝ)| ≤ (d : ℝ) - 1 := by exact_mod_cast hℓ
        have h1 : |2 * Real.pi * (ℓ.1 : ℝ) / d| = Real.pi * |2 * (ℓ.1 : ℝ)| / d := by
          rw [abs_div, abs_of_pos hd_pos,
            show 2 * Real.pi * (ℓ.1 : ℝ) = Real.pi * (2 * (ℓ.1 : ℝ)) by ring,
            abs_mul, abs_of_pos Real.pi_pos]
        rw [h1, div_lt_iff₀ hd_pos]
        nlinarith [Real.pi_pos, hℓ_r]
      have hsub_lt : |x - 2 * Real.pi * (ℓ.1 : ℝ) / d| < 2 * Real.pi - b := by
        have htri := abs_sub x (2 * Real.pi * (ℓ.1 : ℝ) / d)
        have hxa : |x| < a := abs_lt.mpr hx
        linarith
      rw [periodizeMask_eq_self_of_abs_lt hm_supp hsub_lt]
  rw [hinter]

end DomainAndPeriodization

/-! ### 3. Fourier Coefficient Decay and `lem:Intbound` -/

section FourierDecayAndIntbound

private instance period_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private lemma fourierCoeffPi_eq_addCircle_fourierCoeff
    (g : ℝ → ℂ) (hper : Function.Periodic g (2 * Real.pi)) (n : ℤ) :
    fourierCoeffPi g n = fourierCoeff (hper.lift) n := by
  have heq : (fun x : ℝ ↦ hper.lift (x : AddCircle (2 * Real.pi))) = g := funext fun _ ↦ rfl
  rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (a := -Real.pi) (f := hper.lift) n, heq,
    fourierCoeffPi_eq_fourierCoeffOn (hab := neg_pi_lt_pi)]
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  have hpi2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hdiff : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hpi2, hdiff]

/-- Fourier coefficient decay `|n|^k * ‖ĝ(n)‖ ≤ C` for a `2π`-periodic `C^k` function. -/
theorem exists_abs_pow_mul_norm_fourierCoeffPi_le_of_periodic {g : ℝ → ℂ} {k : ℕ}
    (hg : ContDiff ℝ k g) (hper : Function.Periodic g (2 * Real.pi)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, |(n : ℝ)| ^ k * ‖fourierCoeffPi g n‖ ≤ C := by
  have hg_lift : ContDiff ℝ k (fun x : ℝ ↦ hper.lift (x : AddCircle (2 * Real.pi))) := hg
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le (T := 2 * Real.pi) hg_lift
  refine ⟨max C 0, le_max_right _ _, fun n ↦ ?_⟩
  rw [fourierCoeffPi_eq_addCircle_fourierCoeff g hper n]
  exact (hC n).trans (le_max_left _ _)

/-- Fourier coefficients of `periodizeMask f` coincide with those of `f` on `[-π, π]` when
`supp(f) ⊆ [-π, π]` and `f` is continuous. -/
theorem fourierCoeffPi_periodizeMask_eq {f : ℝ → ℂ} (hf : Continuous f)
    (hsupp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi) (n : ℤ) :
    fourierCoeffPi (periodizeMask f) n = fourierCoeffPi f n := by
  have hIoo := support_subset_Ioo_of_continuous_of_support_Icc hf hsupp
  rw [fourierCoeffPi_def, fourierCoeffPi_def]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le neg_pi_lt_pi.le] at hx
  rw [periodizeMask_eq_self_on_Icc le_rfl hIoo hx]

private lemma summable_norm_fourierCoeffPi_of_decay {g : ℝ → ℂ} {k : ℕ} (hk : 2 ≤ k) {C : ℝ}
    (_hC : 0 ≤ C) (hdecay : ∀ n : ℤ, |(n : ℝ)| ^ k * ‖fourierCoeffPi g n‖ ≤ C) :
    Summable (fun n : ℤ ↦ ‖fourierCoeffPi g n‖) := by
  have hbound : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeffPi g n‖ ≤ C * (|(n : ℝ)| ^ k)⁻¹ := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hpow_pos : (0 : ℝ) < |(n : ℝ)| ^ k := pow_pos hn_pos k
    exact le_mul_inv_iff₀ hpow_pos |>.mpr (by simpa [mul_comm] using hdecay n)
  have hsum_nat : Summable (fun m : ℕ ↦ C * ((m : ℝ) ^ k)⁻¹) := by
    refine Summable.mul_left C ?_
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    simpa [Real.rpow_natCast] using Real.summable_one_div_nat_rpow.mpr hk1
  have hsum_succ : Summable (fun m : ℕ ↦ C * (((m + 1 : ℕ) : ℝ) ^ k)⁻¹) :=
    hsum_nat.comp_injective Nat.succ_injective
  have hsum_pos : Summable (fun m : ℕ ↦ ‖fourierCoeffPi g (m : ℤ)‖) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_succ
    have hle := hbound ((m + 1 : ℕ) : ℤ) (by omega)
    have hm_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [Int.cast_natCast, abs_of_nonneg hm_nonneg] at hle
    exact hle
  have hsum_neg : Summable (fun m : ℕ ↦ ‖fourierCoeffPi g (-(m : ℤ))‖) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_succ
    have hle := hbound (-((m + 1 : ℕ) : ℤ)) (by omega)
    have hm_nonneg : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hm_nonneg] at hle
    exact hle
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hsum_pos, hsum_neg⟩

private lemma hasSum_fourierSeries_of_periodic_decay {g : ℝ → ℂ} {k : ℕ} (hk : 2 ≤ k)
    (hg : ContDiff ℝ k g) (hper : Function.Periodic g (2 * Real.pi)) (x : ℝ) :
    HasSum (fun n : ℤ ↦ fourierCoeffPi g n * Complex.exp (Complex.I * n * x)) (g x) := by
  obtain ⟨C, hC0, hdecay⟩ := exists_abs_pow_mul_norm_fourierCoeffPi_le_of_periodic hg hper
  have hsumm_norm := summable_norm_fourierCoeffPi_of_decay hk hC0 hdecay
  let G : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hg.continuous⟩
  have hsumm : Summable (fourierCoeff G) := by
    refine Summable.of_norm ?_
    change Summable fun n ↦ ‖fourierCoeff hper.lift n‖
    simpa only [← fourierCoeffPi_eq_addCircle_fourierCoeff g hper] using hsumm_norm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumm (x : AddCircle (2 * Real.pi))
  have hterm : (fun n : ℤ ↦ fourierCoeff G n • fourier n (x : AddCircle (2 * Real.pi))) =
      fun n : ℤ ↦ fourierCoeffPi g n * Complex.exp (Complex.I * n * x) := by
    ext n
    have hcoeff : fourierCoeff G n = fourierCoeffPi g n :=
      (fourierCoeffPi_eq_addCircle_fourierCoeff g hper n).symm
    rw [smul_eq_mul, hcoeff, fourier_coe_apply]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp
  change HasSum _ (g x) at hpt
  rwa [hterm] at hpt

private lemma inv_pow_le_sub_inv_pow {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    ((m : ℝ) ^ k)⁻¹ ≤ (((m - 1 : ℕ) : ℝ) ^ (k - 1))⁻¹ - ((m : ℝ) ^ (k - 1))⁻¹ := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < m - 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hr : 1 ≤ k - 1 := by omega
  have hm_cast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : m = m - 1 + 1)
  have hm_lt : ((m - 1 : ℕ) : ℝ) < (m : ℝ) := by rw [hm_cast]; linarith
  have hge : ((m - 1 : ℕ) : ℝ) ^ (k - 1) ≤
      (m : ℝ) * ((m : ℝ) ^ (k - 1) - ((m - 1 : ℕ) : ℝ) ^ (k - 1)) := by
    set r := k - 1
    have hgeom : (m : ℝ) ^ r - ((m - 1 : ℕ) : ℝ) ^ r =
        ((m : ℝ) - ((m - 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range r, (m : ℝ) ^ j * ((m - 1 : ℕ) : ℝ) ^ (r - 1 - j) := by
      rw [← mul_sum_geom]
    have hstep : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by linarith
    have hterm : ∀ j ∈ Finset.range r,
        ((m - 1 : ℕ) : ℝ) ^ (r - 1) ≤ (m : ℝ) ^ j * ((m - 1 : ℕ) : ℝ) ^ (r - 1 - j) := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hpow_le : ((m - 1 : ℕ) : ℝ) ^ j ≤ (m : ℝ) ^ j := by gcongr
      calc ((m - 1 : ℕ) : ℝ) ^ (r - 1)
          = ((m - 1 : ℕ) : ℝ) ^ j * ((m - 1 : ℕ) : ℝ) ^ (r - 1 - j) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        _ ≤ (m : ℝ) ^ j * ((m - 1 : ℕ) : ℝ) ^ (r - 1 - j) := by
            gcongr
    have h0_mem : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    have hsum_ge : ((m - 1 : ℕ) : ℝ) ^ (r - 1) ≤
        ∑ j ∈ Finset.range r, (m : ℝ) ^ j * ((m - 1 : ℕ) : ℝ) ^ (r - 1 - j) :=
      (hterm 0 h0_mem).trans
        (Finset.single_le_sum (f := fun j ↦ (m : ℝ) ^ j * ((m - 1 : ℕ) : ℝ) ^ (r - 1 - j))
          (fun j _ ↦ by positivity) h0_mem)
    rw [hgeom, hstep, one_mul]
    calc ((m - 1 : ℕ) : ℝ) ^ r
        = ((m - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (r - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hr]
      _ ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (r - 1) := by gcongr
      _ ≤ (m : ℝ) * ∑ j ∈ Finset.range r, (m : ℝ) ^ j * ((m - 1 : ℕ) : ℝ) ^ (r - 1 - j) := by
          gcongr
  have hk_eq : (m : ℝ) ^ k = (m : ℝ) * (m : ℝ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hp1 : 0 < ((m - 1 : ℕ) : ℝ) ^ (k - 1) := pow_pos hm1_pos _
  have hp2 : 0 < (m : ℝ) ^ (k - 1) := pow_pos hm_pos _
  have hp3 : 0 < (m : ℝ) ^ k := pow_pos hm_pos _
  rw [inv_sub_inv hp1.ne' hp2.ne', inv_eq_one_div, div_le_div_iff₀ hp3 (mul_pos hp1 hp2),
    one_mul, hk_eq]
  nlinarith [hp2.le]
  where
    mul_sum_geom (a b : ℝ) (r : ℕ) :
        (a - b) * ∑ j ∈ Finset.range r, a ^ j * b ^ (r - 1 - j) = a ^ r - b ^ r := by
      induction r with
      | zero => simp
      | succ n ih =>
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
              a ^ j * b ^ (n + 1 - 1 - j) = b * (a ^ j * b ^ (n - 1 - j)) := by
            rw [Finset.mem_range] at hj
            have h1 : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
            rw [h1, pow_succ']; ring
          rw [Finset.sum_range_succ, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
            mul_add, ← mul_assoc, mul_comm (a - b) b, mul_assoc, ih]
          simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
          ring

private lemma tsum_tail_inv_pow_le {M k : ℕ} (hM : 1 ≤ M) (hk : 2 ≤ k) :
    ∑' m : {m : ℕ // M + 1 ≤ m}, (((m : ℕ) : ℝ) ^ k)⁻¹ ≤ (((M : ℕ) : ℝ) ^ (k - 1))⁻¹ := by
  let g : ℕ → ℝ := fun m ↦ (((m : ℝ) ^ (k - 1))⁻¹)
  have hk_pos : 0 < k - 1 := by omega
  have hg_tend : Filter.Tendsto (fun n : ℕ ↦ g (M + n)) Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun n : ℕ ↦ ((M + n : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp
        (by simpa only [Nat.add_comm] using Filter.tendsto_add_atTop_nat M)
    have hbase : Filter.Tendsto (fun n : ℕ ↦ (((M + n : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hnat
    have hpow : Filter.Tendsto (fun n : ℕ ↦ ((((M + n : ℕ) : ℝ))⁻¹) ^ (k - 1)) Filter.atTop
        (nhds ((0 : ℝ) ^ (k - 1))) :=
      (continuous_pow (k - 1)).continuousAt.tendsto.comp hbase
    rw [zero_pow hk_pos.ne'] at hpow
    refine hpow.congr fun n ↦ ?_
    simp [g, inv_pow, Nat.cast_add]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (((M + 1 + n : ℕ) : ℝ) ^ k)⁻¹ ≤
      g M - g (M + N) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hm2 : 2 ≤ M + 1 + N := by omega
      have hstep := inv_pow_le_sub_inv_pow hm2 hk
      have hsub : M + 1 + N - 1 = M + N := by omega
      rw [hsub] at hstep
      have hgoal : (((M + 1 + N : ℕ) : ℝ) ^ k)⁻¹ ≤ g (M + N) - g (M + (N + 1)) := by
        simpa [g, show (M + 1 + N : ℝ) = (M + (N + 1) : ℝ) by ring] using hstep
      linarith
  have hsumm : Summable (fun n : ℕ ↦ (((M + 1 + n : ℕ) : ℝ) ^ k)⁻¹) := by
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hall : Summable (fun m : ℕ ↦ ((m : ℝ) ^ k)⁻¹) := by
      simpa [Real.rpow_natCast] using Real.summable_one_div_nat_rpow.mpr hk1
    exact hall.comp_injective fun a b h ↦ by omega
  have htsum_eq : ∑' m : {m : ℕ // M + 1 ≤ m}, (((m : ℕ) : ℝ) ^ k)⁻¹ =
      ∑' n : ℕ, (((M + 1 + n : ℕ) : ℝ) ^ k)⁻¹ := by
    let e : ℕ ≃ {m : ℕ // M + 1 ≤ m} :=
      { toFun := fun n ↦ ⟨M + 1 + n, by omega⟩
        invFun := fun m ↦ m.1 - (M + 1)
        left_inv := fun n ↦ by dsimp; omega
        right_inv := fun m ↦ Subtype.ext (by dsimp; omega) }
    exact (Equiv.tsum_eq e _).symm
  rw [htsum_eq]
  have htend : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (((M + 1 + n : ℕ) : ℝ) ^ k)⁻¹)
      Filter.atTop (nhds (∑' n : ℕ, (((M + 1 + n : ℕ) : ℝ) ^ k)⁻¹)) :=
    hsumm.hasSum.tendsto_sum_nat
  have htend_rhs : Filter.Tendsto (fun N : ℕ ↦ g M - g (M + N)) Filter.atTop (nhds (g M - 0)) :=
    tendsto_const_nhds.sub hg_tend
  simpa [g] using le_of_tendsto_of_tendsto' htend htend_rhs hpart

private lemma norm_cexp_I_real (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_I_int_mul_real (m : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))‖ = 1 := by
  simpa using norm_cexp_I_real (m : ℝ) x

private lemma norm_cexp_neg_I_real (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  simpa using norm_cexp_I_real (-a) b

private lemma norm_cexp_neg_two_pi_I_mul_div (ω p : ℤ) (d : ℕ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (ω : ℤ) * (p : ℤ) / d)‖ = 1 := by
  rw [show (-2 * Real.pi * Complex.I * (ω : ℤ) * (p : ℤ) / d : ℂ) =
      ((-2 * Real.pi * (ω : ℝ) * (p : ℝ) / d : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma fourierProj_uniform_bound_periodic {k : ℕ} (hk : 2 ≤ k) {g : ℝ → ℂ}
    (hg : ContDiff ℝ k g) (hper : Function.Periodic g (2 * Real.pi)) :
    ∃ C_g : ℝ, 0 < C_g ∧
      (∀ (A : Finset ℤ) (x : ℝ), ‖fourierProj A g x‖ ≤ C_g) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
        ‖g x - fourierProj (centeredRange n) g x‖ ≤ C_g * ((n : ℝ)⁻¹) ^ (k - 1)) := by
  obtain ⟨C₀, hC₀_nonneg, hdecay⟩ := exists_abs_pow_mul_norm_fourierCoeffPi_le_of_periodic hg hper
  have hsumm_norm : Summable (fun m : ℤ ↦ ‖fourierCoeffPi g m‖) :=
    summable_norm_fourierCoeffPi_of_decay hk hC₀_nonneg hdecay
  let S_all : ℝ := ∑' m : ℤ, ‖fourierCoeffPi g m‖
  let C_g : ℝ := max (S_all + 1) (2 * C₀ * (3 : ℝ) ^ (k - 1) + 1)
  have hCg_pos : 0 < C_g := by
    have : 0 ≤ S_all := tsum_nonneg fun _ ↦ norm_nonneg _
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C_g, hCg_pos, fun A x ↦ ?_, fun {n} hn x _ ↦ ?_⟩
  · have hA_le : ‖fourierProj A g x‖ ≤ ∑ m ∈ A, ‖fourierCoeffPi g m‖ := by
      rw [fourierProj_apply]
      refine (norm_sum_le A _).trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [norm_mul, norm_cexp_I_int_mul_real, mul_one]
    have hsum_le : ∑ m ∈ A, ‖fourierCoeffPi g m‖ ≤ S_all :=
      hsumm_norm.sum_le_tsum A (fun _ _ ↦ norm_nonneg _)
    exact hA_le.trans (hsum_le.trans (le_trans (by linarith) (le_max_left _ _)))
  · have hhas := hasSum_fourierSeries_of_periodic_decay hk hg hper x
    have hsub := (centeredRange n).hasSum_iff_compl.mp hhas
    have hsumm_c : Summable (fun m : {m : ℤ // m ∉ centeredRange n} ↦
        fourierCoeffPi g m.1 * Complex.exp (Complex.I * m.1 * x)) :=
      (hsumm_norm.subtype _).of_norm_bounded fun m ↦ by
        rw [Function.comp_apply, norm_mul, norm_cexp_I_int_mul_real, mul_one]
    have hrem : ‖g x - fourierProj (centeredRange n) g x‖ ≤
        ∑' m : {m : ℤ // m ∉ centeredRange n}, ‖fourierCoeffPi g m.1‖ := by
      rw [fourierProj_apply, ← hsub.tsum_eq]
      refine (norm_tsum_le_tsum_norm hsumm_c.norm).trans_eq ?_
      exact tsum_congr fun m ↦ by rw [norm_mul, norm_cexp_I_int_mul_real, mul_one]
    set M : ℕ := n / 2
    have hM_pos : 1 ≤ M := by omega
    have hsplit : ∑' m : {m : ℤ // m ∉ centeredRange n}, ‖fourierCoeffPi g m.1‖ ≤
        ∑' m : {m : ℕ // M + 1 ≤ m},
          (‖fourierCoeffPi g (m.1 : ℤ)‖ + ‖fourierCoeffPi g (-(m.1 : ℤ))‖) := by
      let f_pos : {m : ℕ // M + 1 ≤ m} → {m : ℤ // m ∉ centeredRange n} :=
        fun m ↦ ⟨(m.1 : ℤ), by rw [mem_centeredRange_iff]; omega⟩
      let f_neg : {m : ℕ // M + 1 ≤ m} → {m : ℤ // m ∉ centeredRange n} :=
        fun m ↦ ⟨-(m.1 : ℤ), by rw [mem_centeredRange_iff]; omega⟩
      have hsum_pos_m : Summable (fun m : {m : ℕ // M + 1 ≤ m} ↦ ‖fourierCoeffPi g (m.1 : ℤ)‖) :=
        hsumm_norm.comp_injective fun a b h ↦ Subtype.ext (by exact_mod_cast h)
      have hsum_neg_m :
          Summable (fun m : {m : ℕ // M + 1 ≤ m} ↦ ‖fourierCoeffPi g (-(m.1 : ℤ))‖) :=
        hsumm_norm.comp_injective fun a b h ↦ Subtype.ext (by omega)
      let equivSide :
          {m : ℕ // M + 1 ≤ m} ⊕ {m : ℕ // M + 1 ≤ m} ≃ {m : ℤ // m ∉ centeredRange n} :=
        { toFun := Sum.elim f_pos f_neg
          invFun := fun z ↦
            if hz : 0 ≤ z.1 then
              Sum.inl ⟨z.1.toNat, by have hz' := z.2; rw [mem_centeredRange_iff] at hz'; omega⟩
            else
              Sum.inr ⟨(-z.1).toNat, by have hz' := z.2; rw [mem_centeredRange_iff] at hz'; omega⟩
          left_inv := fun s ↦ by
            rcases s with ⟨m, hm⟩ | ⟨m, hm⟩
            · simp [f_pos, show (0 : ℤ) ≤ m by omega]
            · have hm0 : m ≠ 0 := by omega
              simp [f_neg, hm0]
          right_inv := fun ⟨z, hz⟩ ↦ by
            by_cases h0 : 0 ≤ z
            · simp [f_pos, h0]
            · simp [f_neg, h0]; omega }
      have hL : Summable ((fun m ↦ ‖fourierCoeffPi g (equivSide m).1‖) ∘ Sum.inl) := hsum_pos_m
      have hR : Summable ((fun m ↦ ‖fourierCoeffPi g (equivSide m).1‖) ∘ Sum.inr) := hsum_neg_m
      rw [← Equiv.tsum_eq equivSide, hL.tsum_sum hR]
      change ∑' i, ‖fourierCoeffPi g (equivSide (Sum.inl i)).1‖ +
          ∑' i, ‖fourierCoeffPi g (equivSide (Sum.inr i)).1‖ ≤ _
      rw [show (fun i ↦ ‖fourierCoeffPi g (equivSide (Sum.inl i)).1‖) =
            fun m ↦ ‖fourierCoeffPi g (m.1 : ℤ)‖ from rfl,
          show (fun i ↦ ‖fourierCoeffPi g (equivSide (Sum.inr i)).1‖) =
            fun m ↦ ‖fourierCoeffPi g (-(m.1 : ℤ))‖ from rfl,
          ← hsum_pos_m.tsum_add hsum_neg_m]
    have hbound_pos : ∀ m : {m : ℕ // M + 1 ≤ m},
        ‖fourierCoeffPi g (m.1 : ℤ)‖ + ‖fourierCoeffPi g (-(m.1 : ℤ))‖ ≤
          2 * C₀ * (((m.1 : ℝ) ^ k)⁻¹) := fun m ↦ by
      have hm_pos : (0 : ℝ) < (m.1 : ℝ) := by exact_mod_cast (by omega : 0 < m.1)
      have hpow_pos : (0 : ℝ) < (m.1 : ℝ) ^ k := pow_pos hm_pos k
      have h1 : ‖fourierCoeffPi g (m.1 : ℤ)‖ ≤ C₀ * (((m.1 : ℝ) ^ k)⁻¹) :=
        (le_mul_inv_iff₀ hpow_pos).mpr
          (by simpa [mul_comm, abs_of_nonneg hm_pos.le] using hdecay (m.1 : ℤ))
      have h2 : ‖fourierCoeffPi g (-(m.1 : ℤ))‖ ≤ C₀ * (((m.1 : ℝ) ^ k)⁻¹) :=
        (le_mul_inv_iff₀ hpow_pos).mpr
          (by simpa [mul_comm, abs_of_nonneg hm_pos.le] using hdecay (-(m.1 : ℤ)))
      linarith
    have hsum_inv_k : Summable (fun m : {m : ℕ // M + 1 ≤ m} ↦ (((m.1 : ℝ) ^ k)⁻¹)) := by
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      exact (Real.summable_one_div_nat_rpow.mpr hk1).comp_injective Subtype.coe_injective |>.congr
        fun m ↦ by simp [Real.rpow_natCast]
    have htsum_bound : ∑' m : {m : ℕ // M + 1 ≤ m},
          (‖fourierCoeffPi g (m.1 : ℤ)‖ + ‖fourierCoeffPi g (-(m.1 : ℤ))‖) ≤
        2 * C₀ * (((M : ℝ) ^ (k - 1))⁻¹) := by
      have hsum_lhs : Summable (fun m : {m : ℕ // M + 1 ≤ m} ↦
          ‖fourierCoeffPi g (m.1 : ℤ)‖ + ‖fourierCoeffPi g (-(m.1 : ℤ))‖) :=
        (hsumm_norm.comp_injective fun a b h ↦ Subtype.ext (by exact_mod_cast h)).add
          (hsumm_norm.comp_injective fun a b h ↦ Subtype.ext (by omega))
      calc ∑' m : {m : ℕ // M + 1 ≤ m},
              (‖fourierCoeffPi g (m.1 : ℤ)‖ + ‖fourierCoeffPi g (-(m.1 : ℤ))‖)
          ≤ ∑' m : {m : ℕ // M + 1 ≤ m}, (2 * C₀ * (((m.1 : ℝ) ^ k)⁻¹)) :=
            hsum_lhs.tsum_le_tsum hbound_pos (hsum_inv_k.mul_left _)
        _ = 2 * C₀ * ∑' m : {m : ℕ // M + 1 ≤ m}, (((m.1 : ℝ) ^ k)⁻¹) := tsum_mul_left
        _ ≤ 2 * C₀ * (((M : ℝ) ^ (k - 1))⁻¹) :=
            mul_le_mul_of_nonneg_left (tsum_tail_inv_pow_le hM_pos hk) (by positivity)
    have hn_le_3M : (n : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * M)
    have hM_inv : (M : ℝ)⁻¹ ≤ 3 * (n : ℝ)⁻¹ := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hMp hn_pos]
      linarith
    have hpow_inv : ((M : ℝ) ^ (k - 1))⁻¹ ≤ (3 : ℝ) ^ (k - 1) * ((n : ℝ)⁻¹) ^ (k - 1) := by
      rw [← inv_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hM_inv _
    calc ‖g x - fourierProj (centeredRange n) g x‖
        ≤ 2 * C₀ * (((M : ℝ) ^ (k - 1))⁻¹) := hrem.trans (hsplit.trans htsum_bound)
      _ ≤ 2 * C₀ * ((3 : ℝ) ^ (k - 1) * ((n : ℝ)⁻¹) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left hpow_inv (by positivity)
      _ = (2 * C₀ * (3 : ℝ) ^ (k - 1)) * ((n : ℝ)⁻¹) ^ (k - 1) := by ring
      _ ≤ C_g * ((n : ℝ)⁻¹) ^ (k - 1) := by
          gcongr; exact le_trans (by linarith) (le_max_right _ _)

/-- Auxiliary uniform Fourier projection estimate: for a `C^k` (`k ≥ 2`)
function that is either `2π`-periodic or supported in `[-π, π]`, there is a constant `C_g > 0`
(depending only on `g` and `k`) bounding both `‖P_A g(x)‖ ≤ C_g` for any finite frequency set
`A` and `‖g(x) - P_N g(x)‖ ≤ C_g / n^(k-1)` for all `n ≥ 2` and `x ∈ [-π, π]`. -/
theorem fourierProj_uniform_bound {k : ℕ} (hk : 2 ≤ k) {g : ℝ → ℂ} (hg : ContDiff ℝ k g)
    (hper_or_supp : Function.Periodic g (2 * Real.pi) ∨
      Function.support g ⊆ Set.Icc (-Real.pi) Real.pi) :
    ∃ C_g : ℝ, 0 < C_g ∧
      (∀ (A : Finset ℤ) (x : ℝ), ‖fourierProj A g x‖ ≤ C_g) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ x ∈ Set.Icc (-Real.pi) Real.pi,
        ‖g x - fourierProj (centeredRange n) g x‖ ≤ C_g * ((n : ℝ)⁻¹) ^ (k - 1)) := by
  rcases hper_or_supp with hp | hsupp
  · exact fourierProj_uniform_bound_periodic hk hg hp
  · have hIoo := support_subset_Ioo_of_continuous_of_support_Icc hg.continuous hsupp
    obtain ⟨C_g, hCg_pos, hproj, herr⟩ := fourierProj_uniform_bound_periodic hk
      (periodizeMask_contDiff hg hIoo) (periodizeMask_periodic g)
    have hcoeff (n : ℤ) : fourierCoeffPi (periodizeMask g) n = fourierCoeffPi g n :=
      fourierCoeffPi_periodizeMask_eq hg.continuous hsupp n
    have hproj_eq (A : Finset ℤ) : fourierProj A (periodizeMask g) = fourierProj A g := by
      ext x; simp only [fourierProj_apply, hcoeff]
    refine ⟨C_g, hCg_pos, fun A x ↦ by simpa only [hproj_eq A] using hproj A x,
      fun {n} hn x hx ↦ ?_⟩
    rw [← periodizeMask_eq_self_on_Icc le_rfl hIoo hx, ← hproj_eq (centeredRange n)]
    exact herr hn x hx

end FourierDecayAndIntbound

/-! ### 4. Error Bounds on `Z - T` -/

section ZSubTBounds

private lemma norm_ofReal_sq_sub (a b : ℝ) :
    ‖((a : ℂ) - (b : ℂ))‖ = |a - b| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma sq_norm_sub_sq_norm_le {u v : ℂ} {M A B : ℝ} (hu : ‖u‖ ≤ M)
    (hdiff : ‖v - u‖ ≤ A + B) :
    |‖v‖ ^ 2 - ‖u‖ ^ 2| ≤ (2 * M + A + B) * (A + B) := by
  have h1 : |‖v‖ - ‖u‖| ≤ ‖v - u‖ := abs_norm_sub_norm_le v u
  have hsum : ‖v‖ + ‖u‖ ≤ 2 * M + A + B := by
    have htri : ‖v‖ ≤ ‖u‖ + ‖v - u‖ := by
      nth_rw 1 [show v = u + (v - u) by abel]
      exact norm_add_le u (v - u)
    linarith
  calc |‖v‖ ^ 2 - ‖u‖ ^ 2|
      = (‖v‖ + ‖u‖) * |‖v‖ - ‖u‖| := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (2 * M + A + B) * (A + B) :=
        mul_le_mul hsum (h1.trans hdiff) (abs_nonneg _) (by linarith [norm_nonneg v, norm_nonneg u])

private lemma periodizeMask_uniform_bound {k : ℕ} (hk : 2 ≤ k) {m_tilde : ℝ → ℂ} {b : ℝ}
    (hm : ContDiff ℝ k m_tilde) (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) :
    ContDiff ℝ k (periodizeMask m_tilde) ∧
    ∃ C_m : ℝ, 0 < C_m ∧
      (∀ (A : Finset ℤ) (y : ℝ), ‖fourierProj A (periodizeMask m_tilde) y‖ ≤ C_m) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ y : ℝ,
        ‖periodizeMask m_tilde y - fourierProj (centeredRange n) (periodizeMask m_tilde) y‖ ≤
          C_m * ((n : ℝ)⁻¹) ^ (k - 1)) ∧
      (∀ y : ℝ, ‖periodizeMask m_tilde y‖ ≤ 2 * C_m) := by
  let m : ℝ → ℂ := periodizeMask m_tilde
  have hm_cd : ContDiff ℝ k m := periodizeMask_contDiff hm hm_supp
  have hm_per : Function.Periodic m (2 * Real.pi) := periodizeMask_periodic m_tilde
  obtain ⟨C_m, hCm_pos, hproj, herr⟩ := fourierProj_uniform_bound hk hm_cd (.inl hm_per)
  have herr_all : ∀ {n : ℕ}, 2 ≤ n → ∀ y : ℝ,
      ‖m y - fourierProj (centeredRange n) m y‖ ≤ C_m * ((n : ℝ)⁻¹) ^ (k - 1) := by
    intro n hn y
    let q : ℤ := Int.floor ((y + Real.pi) / (2 * Real.pi))
    let y₀ : ℝ := y - (q : ℝ) * (2 * Real.pi)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 : (q : ℝ) * (2 * Real.pi) ≤ y + Real.pi :=
      (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have h2 : y + Real.pi < ((q : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hy₀ : y₀ ∈ Set.Icc (-Real.pi) Real.pi := ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
    have hy_eq : y = y₀ + q • (2 * Real.pi) := by dsimp [y₀]; rw [zsmul_eq_mul]; ring
    have hm_eq : m y = m y₀ := by conv_lhs => rw [hy_eq]; exact hm_per.zsmul q y₀
    have hp_eq : fourierProj (centeredRange n) m y = fourierProj (centeredRange n) m y₀ := by
      conv_lhs => rw [hy_eq]; exact (fourierProj_periodic (centeredRange n) m).zsmul q y₀
    rw [hm_eq, hp_eq]; exact herr hn y₀ hy₀
  have hm_bound : ∀ y : ℝ, ‖m y‖ ≤ 2 * C_m := fun y ↦ by
    have htri :=
      norm_add_le (fourierProj (centeredRange 2) m y) (m y - fourierProj (centeredRange 2) m y)
    have hinv2 : ((2 : ℝ)⁻¹) ^ (k - 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have herr2 := herr_all (n := 2) le_rfl y
    calc ‖m y‖
        ≤ ‖fourierProj (centeredRange 2) m y‖ +
            ‖m y - fourierProj (centeredRange 2) m y‖ := by
          simpa [add_sub_cancel] using htri
      _ ≤ C_m + C_m * ((2 : ℝ)⁻¹) ^ (k - 1) := add_le_add (hproj (centeredRange 2) y) herr2
      _ ≤ C_m + C_m * 1 := by gcongr
      _ = 2 * C_m := by ring
  exact ⟨hm_cd, C_m, hCm_pos, hproj, herr_all, hm_bound⟩

/-- For a trigonometric polynomial mask `m̃ = trigPolyMask c ρ` whose bandwidth is covered by
`centeredRange r` (i.e. `(ρ + 1) / 2 ≤ r / 2`), `fourierProj (centeredRange r) m̃` equals `m̃`. -/
theorem fourierProj_trigPolyMask_eq_self (c : ℤ → ℂ) {ρ r : ℕ} (hρr : (ρ + 1) / 2 ≤ r / 2) :
    fourierProj (centeredRange r) (trigPolyMask c ρ) = trigPolyMask c ρ := by
  ext x
  rw [fourierProj_apply, trigPolyMask_apply]
  have hsub : centeredRange (ρ + 1) ⊆ centeredRange r := by
    intro p hp
    rw [mem_centeredRange_iff] at hp ⊢
    omega
  have hterm : ∀ n ∈ centeredRange r,
      fourierCoeffPi (trigPolyMask c ρ) n * Complex.exp (Complex.I * n * x) =
        if n ∈ centeredRange (ρ + 1) then c n * Complex.exp (Complex.I * n * x) else 0 :=
    fun n _ ↦ by rw [fourierCoeffPi_trigPolyMask]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext n
  simp only [Finset.mem_filter]
  exact ⟨And.right, fun hn ↦ ⟨hsub hn, hn⟩⟩

/-- Convenience specialization of `fourierProj_trigPolyMask_eq_self` for even `ρ ≤ r`. -/
theorem fourierProj_trigPolyMask_eq_self_of_even (c : ℤ → ℂ) {ρ r : ℕ} (hρ : Even ρ)
    (hρr : ρ ≤ r) :
    fourierProj (centeredRange r) (trigPolyMask c ρ) = trigPolyMask c ρ :=
  fourierProj_trigPolyMask_eq_self c (by obtain ⟨m, rfl⟩ := hρ; omega)

/-- Entrywise bound on `Z - T` under Assumption 1 (Lemma 1, trigonometric
polynomial mask case). -/
theorem measZ_sub_measT_trigPoly_le {k : ℕ} (hk : 2 ≤ k) {f : ℝ → ℂ} (hf : ContDiff ℝ k f)
    (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi) (c : ℤ → ℂ) {ρ : ℕ}
    (hρ : Even ρ) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d s r : ℕ}, 2 ≤ s → ρ ≤ r →
      entrySupNorm (measZ f (trigPolyMask c ρ) d - measT f (trigPolyMask c ρ) d s r) ≤
        C_fm * ((s : ℝ)⁻¹) ^ (k - 1) := by
  obtain ⟨C_f, hCf_pos, hPf_bound, hf_err⟩ := fourierProj_uniform_bound hk hf (.inr hf_supp)
  let B_m : ℝ := ∑ p ∈ centeredRange (ρ + 1), ‖c p‖ + 1
  have hBm_pos : 0 < B_m := by
    have : 0 ≤ ∑ p ∈ centeredRange (ρ + 1), ‖c p‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hm_bound : ∀ y : ℝ, ‖trigPolyMask c ρ y‖ ≤ B_m := fun y ↦ by
    rw [trigPolyMask_apply]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∑ p ∈ centeredRange (ρ + 1),
        ‖c p * Complex.exp (Complex.I * (p : ℂ) * (y : ℂ))‖ =
        ∑ p ∈ centeredRange (ρ + 1), ‖c p‖ := Finset.sum_congr rfl fun p _ ↦ by
      rw [norm_mul, norm_cexp_I_int_mul_real, mul_one]
    rw [hterm]; linarith
  let K0 : ℝ := 2 * Real.pi * C_f * B_m
  let C_fm : ℝ := 3 * K0 * K0 + 1
  have hK0_pos : 0 < K0 := by positivity
  refine ⟨C_fm, by positivity, fun {d s r} hs hρr ↦ ?_⟩
  have hs_inv_le : ((s : ℝ)⁻¹) ^ (k - 1) ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ s)))
  rw [entrySupNorm_le_iff (by positivity)]
  intro ω ℓ
  rw [Matrix.sub_apply, measZ_apply, measT_apply, fourierProj_trigPolyMask_eq_self_of_even c hρ hρr,
    norm_ofReal_sq_sub]
  let t : ℝ := 2 * Real.pi * (ℓ.1 : ℝ) / d
  let U : ℂ := ∫ x in (-Real.pi)..Real.pi,
    fourierProj (centeredRange s) f x * trigPolyMask c ρ (x - t) *
      Complex.exp (-Complex.I * (ω.1 : ℝ) * x)
  let M : ℂ := ∫ x in (-Real.pi)..Real.pi,
    f x * trigPolyMask c ρ (x - t) * Complex.exp (-Complex.I * (ω.1 : ℝ) * x)
  have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
    rw [sub_neg_eq_add, abs_of_pos (by positivity)]; ring
  have hU_le : ‖U‖ ≤ K0 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_f * B_m)
      fun x _ ↦ ?_).trans ?_
    · rw [norm_mul, norm_mul, norm_cexp_neg_I_real, mul_one]
      exact mul_le_mul (hPf_bound (centeredRange s) x) (hm_bound (x - t)) (norm_nonneg _) hCf_pos.le
    · rw [hlen]; exact le_of_eq (by dsimp [K0]; ring)
  have hm_cd : Continuous (fun x : ℝ ↦ trigPolyMask c ρ (x - t)) :=
    (trigPolyMask_contDiff c ρ 0).continuous.comp (continuous_id.sub continuous_const)
  have hMU_int_M : IntervalIntegrable (fun x : ℝ ↦
      f x * trigPolyMask c ρ (x - t) * Complex.exp (-Complex.I * (ω.1 : ℝ) * x))
      volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable ((hf.continuous.mul hm_cd).mul (by fun_prop)) _ _
  have hMU_int_U : IntervalIntegrable (fun x : ℝ ↦
      fourierProj (centeredRange s) f x * trigPolyMask c ρ (x - t) *
        Complex.exp (-Complex.I * (ω.1 : ℝ) * x))
      volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable
      (((fourierProj_continuous (centeredRange s) f).mul hm_cd).mul (by fun_prop)) _ _
  have hMU_le : ‖M - U‖ ≤ K0 * ((s : ℝ)⁻¹) ^ (k - 1) := by
    have hdiff_eq : M - U = ∫ x in (-Real.pi)..Real.pi,
        (f x - fourierProj (centeredRange s) f x) * trigPolyMask c ρ (x - t) *
          Complex.exp (-Complex.I * (ω.1 : ℝ) * x) := by
      dsimp only [M, U]
      rw [← intervalIntegral.integral_sub hMU_int_M hMU_int_U]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hdiff_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C_f * ((s : ℝ)⁻¹) ^ (k - 1) * B_m) fun x hx ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le neg_pi_lt_pi.le] at hx
      rw [norm_mul, norm_mul, norm_cexp_neg_I_real, mul_one]
      exact mul_le_mul (hf_err hs x ⟨hx.1.le, hx.2⟩) (hm_bound (x - t)) (norm_nonneg _)
        (by positivity)
    · rw [hlen]; exact le_of_eq (by dsimp [K0]; ring)
  have hsq := sq_norm_sub_sq_norm_le (M := K0) (A := K0 * ((s : ℝ)⁻¹) ^ (k - 1)) (B := 0)
    hU_le (by simpa using hMU_le)
  rw [add_zero, add_zero] at hsq
  change |‖M‖ ^ 2 - ‖U‖ ^ 2| ≤ C_fm * ((s : ℝ)⁻¹) ^ (k - 1)
  calc |‖M‖ ^ 2 - ‖U‖ ^ 2|
      ≤ (2 * K0 + K0 * ((s : ℝ)⁻¹) ^ (k - 1)) * (K0 * ((s : ℝ)⁻¹) ^ (k - 1)) := hsq
    _ ≤ (2 * K0 + K0 * 1) * (K0 * ((s : ℝ)⁻¹) ^ (k - 1)) := by gcongr
    _ = 3 * K0 * K0 * ((s : ℝ)⁻¹) ^ (k - 1) := by ring
    _ ≤ C_fm * ((s : ℝ)⁻¹) ^ (k - 1) := by gcongr; dsimp [C_fm]; linarith

/-- Entrywise bound on `Z - T` under Assumption 2 (Lemma 1, compactly
supported mask case). -/
theorem measZ_sub_measT_compact_le {k : ℕ} (hk : 2 ≤ k) {f m_tilde : ℝ → ℂ} {a b : ℝ}
    (hf : ContDiff ℝ k f) (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi)
    (hf_a : Function.support f ⊆ Set.Ioo (-a) a) (hm : ContDiff ℝ k m_tilde)
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) (hab : a + b ≤ Real.pi) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d s r : ℕ}, Odd d → 2 ≤ s → 2 ≤ r →
      entrySupNorm (measZ f m_tilde d - measT f (periodizeMask m_tilde) d s r) ≤
        C_fm * (((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1)) := by
  let m : ℝ → ℂ := periodizeMask m_tilde
  obtain ⟨hm_per_cd, C_m, hCm_pos, hPm_bound, hm_err, hm_bound⟩ :=
    periodizeMask_uniform_bound hk hm hm_supp
  obtain ⟨C_f, hCf_pos, hPf_bound, hf_err⟩ := fourierProj_uniform_bound hk hf (.inr hf_supp)
  let K0 : ℝ := 2 * Real.pi * C_f * C_m
  let K1 : ℝ := 4 * Real.pi * C_f * C_m
  let C_fm : ℝ := (2 * K0 + 2 * K1) * K1 + 1
  have hK0_pos : 0 < K0 := by positivity
  have hK1_pos : 0 < K1 := by positivity
  refine ⟨C_fm, by positivity, fun {d s r} hd hs hr ↦ ?_⟩
  rw [measZ_eq_periodizeMask hf_a hm_supp hab hd]
  have hs_inv_le : ((s : ℝ)⁻¹) ^ (k - 1) ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ s)))
  have hr_inv_le : ((r : ℝ)⁻¹) ^ (k - 1) ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ r)))
  rw [entrySupNorm_le_iff (by positivity)]
  intro ω ℓ
  rw [Matrix.sub_apply, measZ_apply, measT_apply, norm_ofReal_sq_sub]
  let t : ℝ := 2 * Real.pi * (ℓ.1 : ℝ) / d
  let U : ℂ := ∫ x in (-Real.pi)..Real.pi,
    fourierProj (centeredRange s) f x * fourierProj (centeredRange r) m (x - t) *
      Complex.exp (-Complex.I * (ω.1 : ℝ) * x)
  let M : ℂ := ∫ x in (-Real.pi)..Real.pi,
    f x * m (x - t) * Complex.exp (-Complex.I * (ω.1 : ℝ) * x)
  have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
    rw [sub_neg_eq_add, abs_of_pos (by positivity)]; ring
  have hU_le : ‖U‖ ≤ K0 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_f * C_m)
      fun x _ ↦ ?_).trans ?_
    · rw [norm_mul, norm_mul, norm_cexp_neg_I_real, mul_one]
      exact mul_le_mul (hPf_bound (centeredRange s) x) (hPm_bound (centeredRange r) (x - t))
        (norm_nonneg _) hCf_pos.le
    · rw [hlen]; exact le_of_eq (by dsimp [K0]; ring)
  have hM_int : IntervalIntegrable (fun x : ℝ ↦
      f x * m (x - t) * Complex.exp (-Complex.I * (ω.1 : ℝ) * x)) volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable ((hf.continuous.mul
      (hm_per_cd.continuous.comp (continuous_id.sub continuous_const))).mul (by fun_prop)) _ _
  have hU_int : IntervalIntegrable (fun x : ℝ ↦
      fourierProj (centeredRange s) f x * fourierProj (centeredRange r) m (x - t) *
        Complex.exp (-Complex.I * (ω.1 : ℝ) * x)) volume (-Real.pi) Real.pi :=
    Continuous.intervalIntegrable (((fourierProj_continuous (centeredRange s) f).mul
      ((fourierProj_continuous (centeredRange r) m).comp (continuous_id.sub continuous_const))).mul
      (by fun_prop)) _ _
  have hMU_le : ‖M - U‖ ≤ K1 * ((s : ℝ)⁻¹) ^ (k - 1) + K1 * ((r : ℝ)⁻¹) ^ (k - 1) := by
    have hdiff_eq : M - U = ∫ x in (-Real.pi)..Real.pi,
        ((f x - fourierProj (centeredRange s) f x) * m (x - t) +
          fourierProj (centeredRange s) f x *
            (m (x - t) - fourierProj (centeredRange r) m (x - t))) *
          Complex.exp (-Complex.I * (ω.1 : ℝ) * x) := by
      dsimp only [M, U]
      rw [← intervalIntegral.integral_sub hM_int hU_int]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hdiff_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * C_f * C_m * (((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1))) fun x hx ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le neg_pi_lt_pi.le] at hx
      rw [norm_mul, norm_cexp_neg_I_real, mul_one]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h1 : ‖f x - fourierProj (centeredRange s) f x‖ * ‖m (x - t)‖ ≤
          2 * C_f * C_m * ((s : ℝ)⁻¹) ^ (k - 1) :=
        (mul_le_mul (hf_err hs x ⟨hx.1.le, hx.2⟩) (hm_bound (x - t)) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
      have h2 : ‖fourierProj (centeredRange s) f x‖ *
            ‖m (x - t) - fourierProj (centeredRange r) m (x - t)‖ ≤
          2 * C_f * C_m * ((r : ℝ)⁻¹) ^ (k - 1) := by
        calc ‖fourierProj (centeredRange s) f x‖ *
              ‖m (x - t) - fourierProj (centeredRange r) m (x - t)‖
            ≤ C_f * (C_m * ((r : ℝ)⁻¹) ^ (k - 1)) :=
              mul_le_mul (hPf_bound (centeredRange s) x) (hm_err hr (x - t))
                (norm_nonneg _) hCf_pos.le
          _ ≤ 2 * C_f * C_m * ((r : ℝ)⁻¹) ^ (k - 1) := by
              have : 0 ≤ C_f * C_m * ((r : ℝ)⁻¹) ^ (k - 1) := by positivity
              linarith
      linarith
    · rw [hlen]; dsimp [K1]; linarith
  have hsq := sq_norm_sub_sq_norm_le (M := K0)
    (A := K1 * ((s : ℝ)⁻¹) ^ (k - 1)) (B := K1 * ((r : ℝ)⁻¹) ^ (k - 1)) hU_le hMU_le
  change |‖M‖ ^ 2 - ‖U‖ ^ 2| ≤ C_fm * (((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1))
  calc |‖M‖ ^ 2 - ‖U‖ ^ 2|
      ≤ (2 * K0 + K1 * ((s : ℝ)⁻¹) ^ (k - 1) + K1 * ((r : ℝ)⁻¹) ^ (k - 1)) *
          (K1 * ((s : ℝ)⁻¹) ^ (k - 1) + K1 * ((r : ℝ)⁻¹) ^ (k - 1)) := hsq
    _ ≤ (2 * K0 + K1 * 1 + K1 * 1) *
          (K1 * (((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1))) := by
        rw [show K1 * ((s : ℝ)⁻¹) ^ (k - 1) + K1 * ((r : ℝ)⁻¹) ^ (k - 1) =
          K1 * (((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1)) by ring]
        gcongr
    _ = (2 * K0 + 2 * K1) * K1 * (((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1)) := by ring
    _ ≤ C_fm * (((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1)) := by gcongr; dsimp [C_fm]; linarith

end ZSubTBounds

/-! ### 5. Exact Quadrature and `T` vs `T'` -/

section DiscreteSumAndTPrime

private lemma integral_cexp_int_mul_eq_ite (a : ℤ) :
    ∫ x in (-Real.pi)..Real.pi, Complex.exp (Complex.I * a * x) =
      if a = 0 then (2 * (Real.pi : ℂ)) else 0 := by
  have hcoeff := fourierCoeffPi_exp a 0
  rw [fourierCoeffPi_def] at hcoeff
  have hsimp : (fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) *
      Complex.exp (-Complex.I * ((0 : ℤ) : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) := by
    ext x; simp
  rw [hsimp] at hcoeff
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  simpa only [one_div, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul, mul_ite, mul_one, mul_zero]
    using congrArg ((2 * (Real.pi : ℂ)) * ·) hcoeff

/-- Exact quadrature identity: when `r, s, d` are odd with `r + s < d`,
the integral of `P_S f(x) * P_R m(x - 2πℓ/d) * exp(-i ω x)` equals `(2π/d)` times the DFT of
`x ∘ S_{-ℓ} y`. -/
theorem integral_fourierProj_mul_eq_sum {d r s : ℕ} (hd : Odd d) (hr : Odd r) (hs : Odd s)
    (hrs : r + s < d) (f m : ℝ → ℂ) (ω : centeredRange d) (ℓ : ℤ) :
    ∫ x in (-Real.pi)..Real.pi,
      fourierProj (centeredRange s) f x *
        fourierProj (centeredRange r) m (x - 2 * Real.pi * (ℓ : ℝ) / d) *
        Complex.exp (-Complex.I * (ω.1 : ℝ) * x) =
      (2 * Real.pi / d : ℂ) * ∑ p ∈ centeredRange d,
        vecX f d s p * circShift d (-ℓ) (vecY m d r) p *
          Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d) := by
  have hd_pos : 0 < d := hd.pos
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hlhs : ∫ x in (-Real.pi)..Real.pi,
        fourierProj (centeredRange s) f x *
          fourierProj (centeredRange r) m (x - 2 * Real.pi * (ℓ : ℝ) / d) *
          Complex.exp (-Complex.I * (ω.1 : ℝ) * x) =
      ∑ k ∈ centeredRange r, ∑ n ∈ centeredRange s,
        fourierCoeffPi f n * fourierCoeffPi m k *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) / d) *
          (if k + n - ω.1 = 0 then (2 * (Real.pi : ℂ)) else 0) := by
    have hexpand : (fun x : ℝ ↦
        fourierProj (centeredRange s) f x *
          fourierProj (centeredRange r) m (x - 2 * Real.pi * (ℓ : ℝ) / d) *
          Complex.exp (-Complex.I * (ω.1 : ℝ) * x)) =
        fun x : ℝ ↦ ∑ k ∈ centeredRange r, ∑ n ∈ centeredRange s,
          (fourierCoeffPi f n * fourierCoeffPi m k *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) / d)) *
            Complex.exp (Complex.I * ((k + n - ω.1 : ℤ) : ℂ) * (x : ℂ)) := by
      ext x
      simp_rw [fourierProj_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      have harg : Complex.I * (n : ℂ) * (x : ℂ) +
            Complex.I * (k : ℂ) * ((x - 2 * Real.pi * (ℓ : ℝ) / d : ℝ) : ℂ) +
            (-Complex.I * (ω.1 : ℂ) * (x : ℂ)) =
          (-2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) / d) +
            Complex.I * ((k + n - ω.1 : ℤ) : ℂ) * (x : ℂ) := by
        push_cast; ring
      calc fourierCoeffPi f n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) *
            (fourierCoeffPi m k *
              Complex.exp (Complex.I * (k : ℂ) * ((x - 2 * Real.pi * (ℓ : ℝ) / d : ℝ) : ℂ))) *
            Complex.exp (-Complex.I * (ω.1 : ℝ) * x)
          = fourierCoeffPi f n * fourierCoeffPi m k *
              (Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) *
                Complex.exp (Complex.I * (k : ℂ) * ((x - 2 * Real.pi * (ℓ : ℝ) / d : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (ω.1 : ℂ) * (x : ℂ))) := by push_cast; ring
        _ = fourierCoeffPi f n * fourierCoeffPi m k *
              Complex.exp (Complex.I * (n : ℂ) * (x : ℂ) +
                Complex.I * (k : ℂ) * ((x - 2 * Real.pi * (ℓ : ℝ) / d : ℝ) : ℂ) +
                (-Complex.I * (ω.1 : ℂ) * (x : ℂ))) := by
              rw [Complex.exp_add, Complex.exp_add]
        _ = fourierCoeffPi f n * fourierCoeffPi m k *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) / d) *
              Complex.exp (Complex.I * ((k + n - ω.1 : ℤ) : ℂ) * (x : ℂ)) := by
              rw [harg, Complex.exp_add]; ring
    rw [hexpand, intervalIntegral.integral_finsetSum
      (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum
      (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_cexp_int_mul_eq_ite (k + n - ω.1)]
  have hrhs : (2 * Real.pi / d : ℂ) * ∑ p ∈ centeredRange d,
        vecX f d s p * circShift d (-ℓ) (vecY m d r) p *
          Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d) =
      ∑ k ∈ centeredRange r, ∑ n ∈ centeredRange s,
        fourierCoeffPi f n * fourierCoeffPi m k *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) / d) *
          (if (d : ℤ) ∣ (k + n - ω.1) then (2 * (Real.pi : ℂ)) else 0) := by
    have hshift : ∀ p : ℤ, circShift d (-ℓ) (vecY m d r) p =
        fourierProj (centeredRange r) m (2 * Real.pi * ((p + (-ℓ) : ℤ) : ℝ) / d) := fun p ↦ by
      rw [vecY_def]
      exact circShift_sampleGrid hd_pos (fourierProj_periodic (centeredRange r) m) (-ℓ) p
    have hexpand_r : (fun p : ℤ ↦ vecX f d s p * circShift d (-ℓ) (vecY m d r) p *
          Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d)) =
        fun p : ℤ ↦ ∑ k ∈ centeredRange r, ∑ n ∈ centeredRange s,
          (fourierCoeffPi f n * fourierCoeffPi m k *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) / d)) *
            Complex.exp (2 * Real.pi * Complex.I * ((k + n - ω.1 : ℤ) : ℂ) * (p : ℂ) / d) := by
      ext p
      rw [hshift, vecX_apply]
      simp_rw [fourierProj_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      have harg : Complex.I * (n : ℂ) * ((2 * Real.pi * (p : ℝ) / d : ℝ) : ℂ) +
            Complex.I * (k : ℂ) * ((2 * Real.pi * ((p + (-ℓ) : ℤ) : ℝ) / d : ℝ) : ℂ) +
            (-2 * Real.pi * Complex.I * (ω.1 : ℂ) * (p : ℂ) / d) =
          (-2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) / d) +
            2 * Real.pi * Complex.I * ((k + n - ω.1 : ℤ) : ℂ) * (p : ℂ) / d := by
        push_cast; ring
      calc fourierCoeffPi f n *
            Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi * (p : ℝ) / d : ℝ) : ℂ)) *
            (fourierCoeffPi m k * Complex.exp (Complex.I * (k : ℂ) *
              ((2 * Real.pi * ((p + (-ℓ) : ℤ) : ℝ) / d : ℝ) : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d)
          = fourierCoeffPi f n * fourierCoeffPi m k *
              (Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi * (p : ℝ) / d : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (k : ℂ) *
                  ((2 * Real.pi * ((p + (-ℓ) : ℤ) : ℝ) / d : ℝ) : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℂ) * (p : ℂ) / d)) := by
              push_cast; ring
        _ = fourierCoeffPi f n * fourierCoeffPi m k *
              Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) / d) *
              Complex.exp (2 * Real.pi * Complex.I * ((k + n - ω.1 : ℤ) : ℂ) * (p : ℂ) / d) := by
              rw [← Complex.exp_add, ← Complex.exp_add, harg, Complex.exp_add]; ring
    simp_rw [hexpand_r]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.mul_sum]
    have hsum_p := sum_centeredRange_cexp_eq_ite hd (k + n - ω.1)
    push_cast at hsum_p ⊢
    rw [hsum_p]
    split_ifs with hdiv
    · field_simp [hd_ne]
    · simp
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun n hn ↦ ?_
  have hk' := (mem_centeredRange_iff_of_odd hr).mp hk
  have hn' := (mem_centeredRange_iff_of_odd hs).mp hn
  have hω' := (mem_centeredRange_iff_of_odd hd).mp ω.2
  have hlt : |k + n - ω.1| < (d : ℤ) := by rw [abs_lt]; omega
  have hequiv : (d : ℤ) ∣ (k + n - ω.1) ↔ k + n - ω.1 = 0 := by
    refine ⟨fun hdiv ↦ ?_, fun hz ↦ hz ▸ dvd_zero _⟩
    obtain ⟨q, hq⟩ := hdiv
    rcases eq_or_ne q 0 with rfl | hq0
    · simpa using hq
    · have hge : (d : ℤ) ≤ |(d : ℤ) * q| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
        nlinarith [Int.natCast_nonneg d, Int.one_le_abs hq0]
      rw [← hq] at hge
      linarith
  simp only [hequiv]

/-- Equality `T = T'` (with `y` in place of `z`) under `r, s, d` odd and `r + s < d`
(Eq. (9)). -/
theorem measT_eq_measTPrime {d r s : ℕ} (hd : Odd d) (hr : Odd r) (hs : Odd s) (hrs : r + s < d)
    (f m : ℝ → ℂ) :
    measT f m d s r = measTPrime (vecX f d s) (vecY m d r) d := by
  ext ω ℓ
  rw [measT_apply, measTPrime_apply_eq_sum hd.pos,
    integral_fourierProj_mul_eq_sum hd hr hs hrs f m ω ℓ.1]

/-- Under Assumption 1 (`m̃ = trigPolyMask c ρ` with `(ρ + 1) / 2 ≤ r / 2`),
`vecY m̃ d r = vecZ m̃ d` and hence `T - T' = 0`. -/
theorem measT_sub_measTPrime_trigPoly_eq_zero (f : ℝ → ℂ) (c : ℤ → ℂ) {ρ d s r : ℕ}
    (hd : Odd d) (hr : Odd r) (hs : Odd s) (hrs : r + s < d) (hρr : (ρ + 1) / 2 ≤ r / 2) :
    measT f (trigPolyMask c ρ) d s r -
      measTPrime (vecX f d s) (vecZ (trigPolyMask c ρ) d) d = 0 := by
  have hyz : vecY (trigPolyMask c ρ) d r = vecZ (trigPolyMask c ρ) d := by
    rw [vecY_def, vecZ_def, fourierProj_trigPolyMask_eq_self c hρr]
  rw [measT_eq_measTPrime hd hr hs hrs f (trigPolyMask c ρ), hyz, sub_self]

/-- On grid vectors sampled from `periodizeMask m_tilde` when `supp(m_tilde) ⊆ (-b, b)` with
`b ≤ π` and odd `d`, `measTPrime` agrees with the unperiodized mask samples `vecZ m_tilde d`. -/
theorem measTPrime_vecZ_periodizeMask_eq {m_tilde : ℝ → ℂ} {b : ℝ} (hb : b ≤ Real.pi)
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) {d : ℕ} (hd : Odd d)
    (x : ℤ → ℂ) :
    measTPrime x (vecZ (periodizeMask m_tilde) d) d = measTPrime x (vecZ m_tilde d) d := by
  ext ω ℓ
  rw [measTPrime_apply_eq_sum hd.pos, measTPrime_apply_eq_sum hd.pos]
  congr 4
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hmem := mem_centeredRange_iff_of_odd hd |>.mp (modCentered_mem hd.pos (p + (-ℓ.1)))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  have hx_pi : 2 * Real.pi * (modCentered d (p + (-ℓ.1)) : ℝ) / d ∈
      Set.Icc (-Real.pi) Real.pi := by
    have hlo : -((d : ℝ) - 1) ≤ 2 * (modCentered d (p + (-ℓ.1)) : ℝ) := by exact_mod_cast hmem.1
    have hhi : 2 * (modCentered d (p + (-ℓ.1)) : ℝ) ≤ (d : ℝ) - 1 := by exact_mod_cast hmem.2
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hd_pos]; nlinarith [Real.pi_pos]
    · rw [div_le_iff₀ hd_pos]; nlinarith [Real.pi_pos]
  have hz_eq : circShift d (-ℓ.1) (vecZ (periodizeMask m_tilde) d) p =
      circShift d (-ℓ.1) (vecZ m_tilde d) p := by
    rw [circShift_apply, circShift_apply, vecZ_apply, vecZ_apply]
    exact periodizeMask_eq_self_on_Icc hb hm_supp hx_pi
  rw [hz_eq]

/-- Uniform error bound `‖T - T'‖_∞ ≤ C_{f, m} * (1 / r)^(k - 1)` under Assumption 2. -/
theorem measT_sub_measTPrime_compact_le {k : ℕ} (hk : 2 ≤ k) {f m_tilde : ℝ → ℂ} {b : ℝ}
    (hf : ContDiff ℝ k f) (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi)
    (hm : ContDiff ℝ k m_tilde) (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b)
    (hb : b ≤ Real.pi) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d s r : ℕ}, Odd d → Odd r → Odd s → r + s < d → 2 ≤ r →
      entrySupNorm (measT f (periodizeMask m_tilde) d s r -
        measTPrime (vecX f d s) (vecZ m_tilde d) d) ≤ C_fm * ((r : ℝ)⁻¹) ^ (k - 1) := by
  let m : ℝ → ℂ := periodizeMask m_tilde
  obtain ⟨_, C_m, hCm_pos, _, hm_err, hm_bound⟩ := periodizeMask_uniform_bound hk hm hm_supp
  obtain ⟨C_f, hCf_pos, hPf_bound, _⟩ := fourierProj_uniform_bound hk hf (.inr hf_supp)
  let K0 : ℝ := 2 * Real.pi * C_f * (2 * C_m)
  let K1 : ℝ := 2 * Real.pi * C_f * C_m
  let C_fm : ℝ := (2 * K0 + K1) * K1 + 1
  have hK0_pos : 0 < K0 := by positivity
  have hK1_pos : 0 < K1 := by positivity
  refine ⟨C_fm, by positivity, fun {d s r} hd hr hs hrs hr2 ↦ ?_⟩
  rw [measT_eq_measTPrime hd hr hs hrs f m, ← measTPrime_vecZ_periodizeMask_eq hb hm_supp hd]
  have hr_inv_le : ((r : ℝ)⁻¹) ^ (k - 1) ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ r)))
  rw [entrySupNorm_le_iff (by positivity)]
  intro ω ℓ
  rw [Matrix.sub_apply, measTPrime_apply_eq_sum hd.pos, measTPrime_apply_eq_sum hd.pos,
    norm_ofReal_sq_sub]
  let U : ℂ := (2 * Real.pi / d : ℂ) * ∑ p ∈ centeredRange d,
    vecX f d s p * circShift d (-ℓ.1) (vecY m d r) p *
      Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d)
  let U' : ℂ := (2 * Real.pi / d : ℂ) * ∑ p ∈ centeredRange d,
    vecX f d s p * circShift d (-ℓ.1) (vecZ m d) p *
      Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.pos
  have hcard : (centeredRange d).card = d := card_centeredRange_of_odd hd
  have hpref : ‖(2 * Real.pi / d : ℂ)‖ = 2 * Real.pi / d := by
    rw [Complex.norm_div, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_natCast]
  have hU'_le : ‖U'‖ ≤ K0 := by
    dsimp only [U']; rw [norm_mul, hpref]
    have hsum_le : ‖∑ p ∈ centeredRange d,
          vecX f d s p * circShift d (-ℓ.1) (vecZ m d) p *
            Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d)‖ ≤
        (d : ℝ) * (C_f * (2 * C_m)) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ p ∈ centeredRange d,
          ‖vecX f d s p * circShift d (-ℓ.1) (vecZ m d) p *
            Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d)‖ ≤
            C_f * (2 * C_m) := fun p _ ↦ by
        rw [norm_mul, norm_mul, norm_cexp_neg_two_pi_I_mul_div, mul_one,
          vecX_apply, circShift_apply, vecZ_apply]
        exact mul_le_mul (hPf_bound (centeredRange s) _) (hm_bound _) (norm_nonneg _) hCf_pos.le
      calc ∑ p ∈ centeredRange d, _ ≤ ∑ _p ∈ centeredRange d, (C_f * (2 * C_m)) :=
            Finset.sum_le_sum hterm_le
        _ = (d : ℝ) * (C_f * (2 * C_m)) := by simp [hcard, nsmul_eq_mul]
    calc (2 * Real.pi / d) * _ ≤ (2 * Real.pi / d) * ((d : ℝ) * (C_f * (2 * C_m))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = K0 := by dsimp only [K0]; field_simp [hd_pos.ne']
  have hUU'_le : ‖U - U'‖ ≤ K1 * ((r : ℝ)⁻¹) ^ (k - 1) := by
    have hdiff : U - U' = (2 * Real.pi / d : ℂ) * ∑ p ∈ centeredRange d,
        vecX f d s p * (circShift d (-ℓ.1) (vecY m d r) p - circShift d (-ℓ.1) (vecZ m d) p) *
          Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d) := by
      dsimp only [U, U']; rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hdiff, norm_mul, hpref]
    have hsum_le : ‖∑ p ∈ centeredRange d,
          vecX f d s p * (circShift d (-ℓ.1) (vecY m d r) p - circShift d (-ℓ.1) (vecZ m d) p) *
            Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d)‖ ≤
        (d : ℝ) * (C_f * (C_m * ((r : ℝ)⁻¹) ^ (k - 1))) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_le : ∀ p ∈ centeredRange d,
          ‖vecX f d s p * (circShift d (-ℓ.1) (vecY m d r) p - circShift d (-ℓ.1) (vecZ m d) p) *
            Complex.exp (-2 * Real.pi * Complex.I * (ω.1 : ℤ) * (p : ℤ) / d)‖ ≤
            C_f * (C_m * ((r : ℝ)⁻¹) ^ (k - 1)) := fun p _ ↦ by
        rw [norm_mul, norm_mul, norm_cexp_neg_two_pi_I_mul_div, mul_one,
          vecX_apply, circShift_apply, circShift_apply, vecY_apply, vecZ_apply, norm_sub_rev]
        exact mul_le_mul (hPf_bound (centeredRange s) _) (hm_err hr2 _) (norm_nonneg _) hCf_pos.le
      calc ∑ p ∈ centeredRange d, _ ≤
            ∑ _p ∈ centeredRange d, (C_f * (C_m * ((r : ℝ)⁻¹) ^ (k - 1))) :=
            Finset.sum_le_sum hterm_le
        _ = (d : ℝ) * (C_f * (C_m * ((r : ℝ)⁻¹) ^ (k - 1))) := by simp [hcard, nsmul_eq_mul]
    calc (2 * Real.pi / d) * _ ≤
          (2 * Real.pi / d) * ((d : ℝ) * (C_f * (C_m * ((r : ℝ)⁻¹) ^ (k - 1)))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = K1 * ((r : ℝ)⁻¹) ^ (k - 1) := by dsimp only [K1]; field_simp [hd_pos.ne']
  have hsq := sq_norm_sub_sq_norm_le (M := K0) (A := K1 * ((r : ℝ)⁻¹) ^ (k - 1)) (B := 0)
    hU'_le (by simpa using hUU'_le)
  rw [add_zero, add_zero] at hsq
  change |‖U‖ ^ 2 - ‖U'‖ ^ 2| ≤ C_fm * ((r : ℝ)⁻¹) ^ (k - 1)
  calc |‖U‖ ^ 2 - ‖U'‖ ^ 2|
      ≤ (2 * K0 + K1 * ((r : ℝ)⁻¹) ^ (k - 1)) * (K1 * ((r : ℝ)⁻¹) ^ (k - 1)) := hsq
    _ ≤ (2 * K0 + K1 * 1) * (K1 * ((r : ℝ)⁻¹) ^ (k - 1)) := by gcongr
    _ = (2 * K0 + K1) * K1 * ((r : ℝ)⁻¹) ^ (k - 1) := by ring
    _ ≤ C_fm * ((r : ℝ)⁻¹) ^ (k - 1) := by gcongr; dsimp [C_fm]; linarith

/-- Combined discretization bound `‖Z - T'‖_∞ ≤ C_{f,m} ((1/s)^(k-1) + (1/r)^(k-1))` under
Assumption 2. -/
theorem measZ_sub_measTPrime_compact_le {k : ℕ} (hk : 2 ≤ k) {f m_tilde : ℝ → ℂ} {a b : ℝ}
    (hf : ContDiff ℝ k f) (hf_supp : Function.support f ⊆ Set.Icc (-Real.pi) Real.pi)
    (hf_a : Function.support f ⊆ Set.Ioo (-a) a) (hm : ContDiff ℝ k m_tilde)
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) (hb : b ≤ Real.pi)
    (hab : a + b ≤ Real.pi) :
    ∃ C_fm : ℝ, 0 < C_fm ∧ ∀ {d s r : ℕ}, Odd d → Odd r → Odd s → r + s < d → 2 ≤ s → 2 ≤ r →
      entrySupNorm (measZ f m_tilde d - measTPrime (vecX f d s) (vecZ m_tilde d) d) ≤
        C_fm * (((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1)) := by
  obtain ⟨C1, hC1, hZT⟩ := measZ_sub_measT_compact_le hk hf hf_supp hf_a hm hm_supp hab
  obtain ⟨C2, hC2, hTT⟩ := measT_sub_measTPrime_compact_le hk hf hf_supp hm hm_supp hb
  refine ⟨C1 + C2, by positivity, fun {d s r} hd hr hs hrs hs2 hr2 ↦ ?_⟩
  have hsplit : measZ f m_tilde d - measTPrime (vecX f d s) (vecZ m_tilde d) d =
      (measZ f m_tilde d - measT f (periodizeMask m_tilde) d s r) +
      (measT f (periodizeMask m_tilde) d s r - measTPrime (vecX f d s) (vecZ m_tilde d) d) := by
    abel
  rw [hsplit]
  have htri := entrySupNorm_add_le
    (measZ f m_tilde d - measT f (periodizeMask m_tilde) d s r)
    (measT f (periodizeMask m_tilde) d s r - measTPrime (vecX f d s) (vecZ m_tilde d) d)
  have h1 := hZT hd hs2 hr2
  have h2 := hTT hd hr hs hrs hr2
  have h2' : C2 * ((r : ℝ)⁻¹) ^ (k - 1) ≤ C2 * (((s : ℝ)⁻¹) ^ (k - 1) + ((r : ℝ)⁻¹) ^ (k - 1)) := by
    have : 0 ≤ ((s : ℝ)⁻¹) ^ (k - 1) := by positivity
    nlinarith [hC2]
  linarith

end DiscreteSumAndTPrime

/-! ### 6. DFT Identity for `vecX`, Support of `vecZ`, and `L²` Tail Error -/

section DiscreteIdentities

/-- For odd `s ≤ d` and `n ∈ [d]_c`, `dftVec d (vecX f d s) n` equals `f̂(n)` on `[s]_c` and `0`
outside `[s]_c`. -/
theorem dftVec_vecX_eq_fourierCoeffPi {d s : ℕ} (hd : Odd d) (hs : Odd s) (hsd : s ≤ d)
    (f : ℝ → ℂ) {n : ℤ} (hn : n ∈ centeredRange d) :
    dftVec d (vecX f d s) n = if n ∈ centeredRange s then fourierCoeffPi f n else 0 := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.pos.ne'
  rw [dftVec_apply]
  have hterm : ∀ p : ℤ,
      vecX f d s p * Complex.exp (-2 * Real.pi * Complex.I * n * p / d) =
      ∑ m ∈ centeredRange s,
        fourierCoeffPi f m *
          Complex.exp (2 * Real.pi * Complex.I * (m - n : ℤ) * p / d) := fun p ↦ by
    rw [vecX_apply, fourierProj_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hinner : ∀ m ∈ centeredRange s,
      (d : ℂ)⁻¹ * ∑ p ∈ centeredRange d,
        fourierCoeffPi f m * Complex.exp (2 * Real.pi * Complex.I * (m - n : ℤ) * p / d) =
      if m = n then fourierCoeffPi f n else 0 := fun m hm ↦ by
    rw [← Finset.mul_sum, sum_centeredRange_cexp_eq_ite hd (m - n)]
    have hm' := (mem_centeredRange_iff_of_odd hs).mp hm
    have hn' := (mem_centeredRange_iff_of_odd hd).mp hn
    have hlt : |m - n| < (d : ℤ) := by rw [abs_lt]; omega
    have hequiv : (d : ℤ) ∣ (m - n) ↔ m = n := by
      refine ⟨fun hdiv ↦ ?_, fun h ↦ h ▸ by simp⟩
      obtain ⟨q, hq⟩ := hdiv
      rcases eq_or_ne q 0 with rfl | hq0
      · omega
      · have hge : (d : ℤ) ≤ |(d : ℤ) * q| := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
          nlinarith [Int.natCast_nonneg d, Int.one_le_abs hq0]
        rw [← hq] at hge
        linarith
    simp only [hequiv]
    split_ifs with hmn
    · rw [hmn, mul_left_comm, inv_mul_cancel₀ hd_ne, mul_one]
    · simp
  rw [Finset.sum_congr rfl hinner]
  simp [eq_comm]

/-- Support localization of `vecZ m_tilde d`: if `supp(m_tilde) ⊆ (-b, b)`, then every `p ∈ [d]_c`
with `vecZ m_tilde d p ≠ 0` lies in `[⌊bd/π⌋]_c ⊆ [⌊bd/π⌋ + 1]_c`. -/
theorem vecZ_mem_centeredRange_of_ne_zero {m_tilde : ℝ → ℂ} {b : ℝ}
    (hm_supp : Function.support m_tilde ⊆ Set.Ioo (-b) b) {d : ℕ} (hd : 0 < d)
    {p : ℤ} (hp : vecZ m_tilde d p ≠ 0) :
    p ∈ centeredRange (Nat.floor (b * (d : ℝ) / Real.pi)) ∧
      p ∈ centeredRange (Nat.floor (b * (d : ℝ) / Real.pi) + 1) := by
  rw [vecZ_apply] at hp
  have hmem := hm_supp hp
  rw [Set.mem_Ioo] at hmem
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have habs_real : |2 * (p : ℝ)| < b * (d : ℝ) / Real.pi := by
    have habs : |2 * Real.pi * (p : ℝ) / d| < b := abs_lt.mpr hmem
    have h1 : |2 * Real.pi * (p : ℝ) / d| = Real.pi * |2 * (p : ℝ)| / d := by
      rw [abs_div, abs_of_pos hd_pos,
        show 2 * Real.pi * (p : ℝ) = Real.pi * (2 * (p : ℝ)) by ring,
        abs_mul, abs_of_pos Real.pi_pos]
    rw [h1, div_lt_iff₀ hd_pos] at habs
    rw [lt_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hnat_le : (2 * p).natAbs ≤ Nat.floor (b * (d : ℝ) / Real.pi) := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (Nat.floor (b * (d : ℝ) / Real.pi) + 1 : ℝ) ≤ ((2 * p).natAbs : ℝ) := by
      exact_mod_cast hlt
    have hfl := Nat.lt_floor_add_one (b * (d : ℝ) / Real.pi)
    have hnat_eq : ((2 * p).natAbs : ℝ) = |2 * (p : ℝ)| := by
      rw [← Int.cast_natCast (2 * p).natAbs, Int.natCast_natAbs, Int.cast_abs]
      push_cast; rfl
    linarith
  have hmem_δ : p ∈ centeredRange (Nat.floor (b * (d : ℝ) / Real.pi)) := by
    rw [mem_centeredRange_iff]
    have hle_z : |2 * p| ≤ (Nat.floor (b * (d : ℝ) / Real.pi) : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hnat_le
    rw [abs_le] at hle_z
    omega
  exact ⟨hmem_δ, centeredRange_mono (Nat.le_succ _) hmem_δ⟩

/-- `L²([-π, π])` truncation tail bound `‖f - P_S f‖_{L²}² ≤ C_f * (1 / s)^(2k - 2)` for `C^k`
(`k ≥ 2`) functions that are `2π`-periodic or supported in `[-π, π]`. -/
theorem intervalL2Sq_sub_fourierProj_le {k : ℕ} (hk : 2 ≤ k) {g : ℝ → ℂ} (hg : ContDiff ℝ k g)
    (hper_or_supp : Function.Periodic g (2 * Real.pi) ∨
      Function.support g ⊆ Set.Icc (-Real.pi) Real.pi) :
    ∃ C_g : ℝ, 0 < C_g ∧ ∀ {s : ℕ}, 2 ≤ s →
      intervalL2Sq (fun x ↦ g x - fourierProj (centeredRange s) g x) ≤
        C_g * ((s : ℝ)⁻¹) ^ (2 * k - 2) := by
  obtain ⟨C₀, hC₀_pos, _, herr⟩ := fourierProj_uniform_bound hk hg hper_or_supp
  refine ⟨2 * Real.pi * C₀ ^ 2, by positivity, fun {s} hs ↦ ?_⟩
  have hg_int : IntervalIntegrable (fun x ↦ ‖g x - fourierProj (centeredRange s) g x‖ ^ 2)
      volume (-Real.pi) Real.pi :=
    (((hg.continuous.sub (fourierProj_continuous _ _)).norm.pow 2).intervalIntegrable
      (-Real.pi) Real.pi)
  have hle := intervalL2Sq_le_two_pi_mul_sup (g := fun x ↦ g x - fourierProj (centeredRange s) g x)
    (M := C₀ * ((s : ℝ)⁻¹) ^ (k - 1)) (by positivity) hg_int (fun x hx ↦ herr hs x hx)
  have hexp : 2 * k - 2 = (k - 1) * 2 := by omega
  calc intervalL2Sq (fun x ↦ g x - fourierProj (centeredRange s) g x)
      ≤ 2 * Real.pi * (C₀ * ((s : ℝ)⁻¹) ^ (k - 1)) ^ 2 := hle
    _ = 2 * Real.pi * C₀ ^ 2 * ((s : ℝ)⁻¹) ^ ((k - 1) * 2) := by
        rw [mul_pow, ← pow_mul]; ring
    _ = (2 * Real.pi * C₀ ^ 2) * ((s : ℝ)⁻¹) ^ (2 * k - 2) := by rw [hexp]

end DiscreteIdentities

end Papers.arxiv_2106_02517
