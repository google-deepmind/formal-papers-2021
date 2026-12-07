module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Volodymyr Shyianov, Faouzi
   Bellili, Amine Mezghani, Robert W. Heath, "Achievable Rate of Near-Field Communications Based
   on Physically Consistent Models", arXiv:2111.08928 (v2), https://arxiv.org/abs/2111.08928.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2111_08928.ChuAntennaCircuit

/-!
# Radiated EM Fields and Chu--Hertz Radiation Resistance Equivalence

This module formalizes Section IV.A.1 (Result 1) and Appendix A of
*Achievable Rate of Near-Field Communications Based on Physically Consistent Models*
(`arXiv:2111.08928v2`) under standard Lean axioms.

We formalize Chu's general $\mathrm{TM}_n$ spherical multipole electromagnetic field expansion on
canonical spherical Hankel (`Complex.sphericalHankel2`) and Legendre
(`Polynomial.legendre`, `Real.assocLegendreUnsigned`) functions together with its specialization
to the $\mathrm{TM}_1$-mode Chu electric antenna, the radiated fields of an infinitesimal Hertz
dipole, the surface equivalence principle matching their impressed surface currents, the exact
Poynting vector surface integral over a sphere of radius $a$, and Result 1 establishing the
equivalence between the $\mathrm{TM}_1$ mode coefficient $A_1$ and equality of Chu and Hertz
radiation resistances.

## Main declarations

- `Papers.arxiv_2111_08928.chuSphericalHankel2`,
  `Papers.arxiv_2111_08928.sphericalHankel2Order1`,
  `Papers.arxiv_2111_08928.chuSphericalHankel2_one_eq_sphericalHankel2Order1`: Chu's
  phase-normalized spherical Hankel function $(-j)^{n+1} h_n^{(2)}(z)$ built from
  `Complex.sphericalHankel2` and its closed-form order-$1$ identity.
- `Papers.arxiv_2111_08928.chuMultipoleMagneticPhi`,
  `Papers.arxiv_2111_08928.chuMultipoleElectricRadial`,
  `Papers.arxiv_2111_08928.chuMultipoleElectricTheta`: Chu's general $\mathrm{TM}_n$ spherical
  multipole expansion in terms of `Polynomial.legendre`, `Real.assocLegendreUnsigned`, and
  `chuSphericalHankel2`, together with finite-support summability and $\mathrm{TM}_1$ single-mode
  specialization (`chuMultipoleMagneticPhi_single_one`, `chuMultipoleElectricRadial_single_one`,
  `chuMultipoleElectricTheta_single_one`).
- `Papers.arxiv_2111_08928.chuMagneticPhi`, `Papers.arxiv_2111_08928.chuElectricTheta`,
  `Papers.arxiv_2111_08928.chuElectricRadial`,
  `Papers.arxiv_2111_08928.chuElectricRadialRepaired`: radiated electromagnetic field
  components of a Chu electric antenna operating in the $\mathrm{TM}_1$ mode, together with their
  spherical Hankel representations (`chuMagneticPhi_eq_sphericalHankel2Order1`,
  `chuElectricRadialRepaired_eq_sphericalHankel2Order1`,
  `chuElectricTheta_eq_deriv_sphericalHankel2Order1`).
- `Papers.arxiv_2111_08928.hertzMagneticPhi`, `Papers.arxiv_2111_08928.hertzElectricTheta`,
  `Papers.arxiv_2111_08928.hertzElectricRadial`: radiated electromagnetic field components of
  an infinitesimal Hertz dipole.
- `Papers.arxiv_2111_08928.chuHertzModeCoeffFromLength`,
  `Papers.arxiv_2111_08928.hertzRadiationResistance`,
  `Papers.arxiv_2111_08928.chuHertzModeCoeff`: $\mathrm{TM}_1$ mode coefficient $A_1$ obtained
  from the surface equivalence principle and Hertz dipole radiation resistance.
- `Papers.arxiv_2111_08928.chuRadiatedPowerIntegral`,
  `Papers.arxiv_2111_08928.chuRadiatedPowerIntegral_eq`: exact Poynting vector surface
  integral over a sphere of radius $a$ evaluating to
  $\frac{4\pi}{3}\frac{\eta}{k^2}\|A_1\|^2$.
- `Papers.arxiv_2111_08928.result1_chu_hertz_radiation_resistance_equiv`,
  `Papers.arxiv_2111_08928.result1_chu_hertz_modeCoeff_iff`,
  `Papers.arxiv_2111_08928.result1_chuImpedance_modeCoeff_iff`,
  `Papers.arxiv_2111_08928.neg_chuHertzModeCoeff_counterexample`: equivalence between the
  choice of $\mathrm{TM}_1$ mode coefficient $A_1$ and equality of Chu and Hertz radiation
  resistances, together with a phase counterexample justifying the phase condition.

## Source correspondence

- Section IV.A.1, Result 1 (``), Eq. (14)
  (``), and Appendix A
  (``, Fig. 14, Eqs. (31a)–(39), lines 490–500, 928–1024):
  `chuSphericalHankel2`, `sphericalHankel2Order1`,
  `chuSphericalHankel2_one_eq_sphericalHankel2Order1`, `chuMultipoleMagneticPhi`,
  `chuMultipoleElectricRadial`, `chuMultipoleElectricTheta`,
  `chuMultipoleMagneticPhi_single_one`, `chuMultipoleElectricRadial_single_one`,
  `chuMultipoleElectricTheta_single_one`, `chuMagneticPhi`, `chuElectricTheta`,
  `chuElectricRadial`, `chuElectricRadialRepaired`, `chuMagneticPhi_eq_sphericalHankel2Order1`,
  `chuElectricRadialRepaired_eq_sphericalHankel2Order1`,
  `chuElectricTheta_eq_deriv_sphericalHankel2Order1`, `hertzMagneticPhi`, `hertzElectricTheta`,
  `hertzElectricRadial`, `chuHertzModeCoeffFromLength`, `hertzRadiationResistance`,
  `chuHertzModeCoeff`, `chuRadiatedPowerIntegral`, `chuRadiatedPowerIntegral_eq`,
  `norm_sq_modeCoeff_iff_radiatedPower`, `result1_chu_hertz_radiation_resistance_equiv`,
  `result1_chu_hertz_modeCoeff_iff`, `result1_chuImpedance_modeCoeff_iff`,
  `neg_chuHertzModeCoeff_counterexample`.

## Formalization Notes

- In Section IV.A.1, Result 1, Eq. (14)
  (``, line 494), the complex equality
  $A_1 = j \frac{I k^2 c}{4\pi f}\sqrt{\frac{3 \Re[Z^{\mathrm{Hertz}}]}{2\pi\eta}}$ fixes a
  specific phase convention relative to the radiated-power equivalence
  $R_{\mathrm{Chu}} = R_{\mathrm{Hertz}}$ (`neg_chuHertzModeCoeff_counterexample`,
  `result1_chu_hertz_radiation_resistance_equiv`, `result1_chu_hertz_modeCoeff_iff`).
- In Appendix A, Eq. (32c) (``, line 962), the leading minus sign
  from Eq. (31b) (``, line 941) is dropped in $E_r^{\mathrm{Chu}}$, giving
  $E_r^{\mathrm{Chu}} = -E_r^{\mathrm{Hertz}}$ under Eq. (35)
  (`chuElectricRadial_ne_hertzElectricRadial`, `chuElectricRadial_eq_neg_hertzElectricRadial`,
  `chuElectricRadialRepaired_eq_hertzElectricRadial`).
-/

public section

namespace Papers.arxiv_2111_08928

open Real

/-! ### Appendix A & Result 1: Radiated EM Fields and Chu--Hertz Radiation Resistance Equivalence -/

/-- Chu's phase-normalized spherical Hankel function of the second kind
$h_n^{\mathrm{Chu}}(z) = (-j)^{n+1} h_n^{(2)}(z)$, whose asymptotic outgoing spherical-wave form
is $e^{-j z} / z$ for every mode order $n$. -/
noncomputable def chuSphericalHankel2 (n : ℕ) (z : ℂ) : ℂ :=
  (-Complex.I) ^ (n + 1) * Complex.sphericalHankel2 n z

/-- Unfolding lemma for `chuSphericalHankel2`. -/
theorem chuSphericalHankel2_def (n : ℕ) (z : ℂ) :
    chuSphericalHankel2 n z = (-Complex.I) ^ (n + 1) * Complex.sphericalHankel2 n z := by rfl

/-- Chu's normalized spherical Hankel function of the second kind of order $1$,
$h_1(x) = \frac{e^{-j x}}{x}\left(1 + \frac{1}{j x}\right)$. -/
noncomputable def sphericalHankel2Order1 (x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * x) / (x : ℂ) * (1 + 1 / (Complex.I * x))

/-- Unfolding lemma for `sphericalHankel2Order1`. -/
theorem sphericalHankel2Order1_def (x : ℝ) :
    sphericalHankel2Order1 x =
      Complex.exp (-Complex.I * x) / (x : ℂ) * (1 + 1 / (Complex.I * x)) := by rfl

/-- Closed form of the standard order-$1$ spherical Hankel function of the second kind
`Complex.sphericalHankel2 1 z` for $z \neq 0$. -/
theorem sphericalHankel2_one_eq {z : ℂ} (hz : z ≠ 0) :
    Complex.sphericalHankel2 1 z =
      -Complex.exp (-Complex.I * z) / z * (1 + 1 / (Complex.I * z)) := by
  rw [Complex.sphericalHankel2_def, Complex.sphericalBesselJ_one_eq hz,
    Complex.sphericalBesselY_one]
  have hexp : Complex.cos z - Complex.I * Complex.sin z = Complex.exp (-Complex.I * z) := by
    have h := Complex.cos_add_sin_I (-z)
    rw [Complex.cos_neg, Complex.sin_neg, show -z * Complex.I = -Complex.I * z by ring] at h
    linear_combination h
  rw [← hexp]
  field_simp [hz, Complex.I_ne_zero]
  linear_combination (Complex.cos z) * Complex.I_sq

/-- For $x \neq 0$, Chu's phase-normalized order-$1$ spherical Hankel function
`chuSphericalHankel2 1 (x : ℂ)` coincides with `sphericalHankel2Order1 x`. -/
theorem chuSphericalHankel2_one_eq_sphericalHankel2Order1 {x : ℝ} (hx : x ≠ 0) :
    chuSphericalHankel2 1 (x : ℂ) = sphericalHankel2Order1 x := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  rw [chuSphericalHankel2_def, sphericalHankel2_one_eq hxc, sphericalHankel2Order1_def]
  have hI2 : (-Complex.I) ^ (1 + 1) = (-1 : ℂ) := by
    rw [pow_two, neg_mul_neg, Complex.I_mul_I]
  rw [hI2]
  ring

/-- General $\mathrm{TM}_n$ spherical multipole azimuthal magnetic field expansion
$$H_\phi = \sum_{n=1}^\infty A_n P_n^1(\cos\theta) h_n(k r)$$
of an omnidirectional linearly polarized Chu antenna enclosed in a sphere. -/
noncomputable def chuMultipoleMagneticPhi (k r θ : ℝ) (A : ℕ → ℂ) : ℂ :=
  ∑' m : ℕ,
    A (m + 1) * (Real.assocLegendreUnsigned (m + 1) 1 (Real.cos θ) : ℂ) *
      chuSphericalHankel2 (m + 1) ((k * r : ℝ) : ℂ)

/-- Unfolding lemma for `chuMultipoleMagneticPhi`. -/
theorem chuMultipoleMagneticPhi_def (k r θ : ℝ) (A : ℕ → ℂ) :
    chuMultipoleMagneticPhi k r θ A =
      ∑' m : ℕ,
        A (m + 1) * (Real.assocLegendreUnsigned (m + 1) 1 (Real.cos θ) : ℂ) *
          chuSphericalHankel2 (m + 1) ((k * r : ℝ) : ℂ) := by rfl

/-- General $\mathrm{TM}_n$ spherical multipole radial electric field expansion
$$E_r = -j \eta \sum_{n=1}^\infty A_n n(n+1) P_n(\cos\theta) \frac{h_n(k r)}{k r}$$
of an omnidirectional linearly polarized Chu antenna enclosed in a sphere. -/
noncomputable def chuMultipoleElectricRadial (η k r θ : ℝ) (A : ℕ → ℂ) : ℂ :=
  -Complex.I * (η : ℂ) *
    ∑' m : ℕ,
      A (m + 1) * (((m + 1) * (m + 2) : ℕ) : ℂ) *
        (((Polynomial.legendre (m + 1)).eval (Real.cos θ) : ℝ) : ℂ) *
        (chuSphericalHankel2 (m + 1) ((k * r : ℝ) : ℂ) / ((k * r : ℝ) : ℂ))

/-- Unfolding lemma for `chuMultipoleElectricRadial`. -/
theorem chuMultipoleElectricRadial_def (η k r θ : ℝ) (A : ℕ → ℂ) :
    chuMultipoleElectricRadial η k r θ A =
      -Complex.I * (η : ℂ) *
        ∑' m : ℕ,
          A (m + 1) * (((m + 1) * (m + 2) : ℕ) : ℂ) *
            (((Polynomial.legendre (m + 1)).eval (Real.cos θ) : ℝ) : ℂ) *
            (chuSphericalHankel2 (m + 1) ((k * r : ℝ) : ℂ) / ((k * r : ℝ) : ℂ)) := by rfl

/-- General $\mathrm{TM}_n$ spherical multipole polar electric field expansion
$$E_\theta = j \eta \sum_{n=1}^\infty A_n P_n^1(\cos\theta) \frac{1}{k r}
\frac{\partial}{\partial r}\bigl(r\, h_n(k r)\bigr)$$
of an omnidirectional linearly polarized Chu antenna enclosed in a sphere. -/
noncomputable def chuMultipoleElectricTheta (η k r θ : ℝ) (A : ℕ → ℂ) : ℂ :=
  Complex.I * (η : ℂ) *
    ∑' m : ℕ,
      A (m + 1) * (Real.assocLegendreUnsigned (m + 1) 1 (Real.cos θ) : ℂ) *
        (1 / ((k * r : ℝ) : ℂ)) *
        deriv (fun r' : ℝ ↦ (r' : ℂ) * chuSphericalHankel2 (m + 1) ((k * r' : ℝ) : ℂ)) r

/-- Unfolding lemma for `chuMultipoleElectricTheta`. -/
theorem chuMultipoleElectricTheta_def (η k r θ : ℝ) (A : ℕ → ℂ) :
    chuMultipoleElectricTheta η k r θ A =
      Complex.I * (η : ℂ) *
        ∑' m : ℕ,
          A (m + 1) * (Real.assocLegendreUnsigned (m + 1) 1 (Real.cos θ) : ℂ) *
            (1 / ((k * r : ℝ) : ℂ)) *
            deriv (fun r' : ℝ ↦ (r' : ℂ) * chuSphericalHankel2 (m + 1) ((k * r' : ℝ) : ℂ)) r := by
  rfl

/-- Any finitely supported $\mathrm{TM}_n$ mode sequence ($A_n = 0$ for $n > N$) produces
summable multipole series for $H_\phi$, $E_r$, and $E_\theta$. -/
theorem summable_chuMultipole_of_eventually_zero {A : ℕ → ℂ} {N : ℕ}
    (hA : ∀ n, N < n → A n = 0) (k r θ : ℝ) :
    Summable (fun m : ℕ ↦
      A (m + 1) * (Real.assocLegendreUnsigned (m + 1) 1 (Real.cos θ) : ℂ) *
        chuSphericalHankel2 (m + 1) ((k * r : ℝ) : ℂ)) ∧
    Summable (fun m : ℕ ↦
      A (m + 1) * (((m + 1) * (m + 2) : ℕ) : ℂ) *
        (((Polynomial.legendre (m + 1)).eval (Real.cos θ) : ℝ) : ℂ) *
        (chuSphericalHankel2 (m + 1) ((k * r : ℝ) : ℂ) / ((k * r : ℝ) : ℂ))) ∧
    Summable (fun m : ℕ ↦
      A (m + 1) * (Real.assocLegendreUnsigned (m + 1) 1 (Real.cos θ) : ℂ) *
        (1 / ((k * r : ℝ) : ℂ)) *
        deriv (fun r' : ℝ ↦ (r' : ℂ) * chuSphericalHankel2 (m + 1) ((k * r' : ℝ) : ℂ)) r) := by
  refine ⟨summable_of_ne_finset_zero (s := Finset.range N) fun m hm ↦ ?_,
    summable_of_ne_finset_zero (s := Finset.range N) fun m hm ↦ ?_,
    summable_of_ne_finset_zero (s := Finset.range N) fun m hm ↦ ?_⟩ <;>
  · rw [Finset.mem_range, not_lt] at hm
    rw [hA (m + 1) (by omega)]
    simp

/-- Azimuthal magnetic field $H_\phi$ of a Chu electric antenna operating in the $\mathrm{TM}_1$
mode at wavenumber $k$, radial distance $r$, polar angle $\theta$, and mode coefficient $A_1$. -/
noncomputable def chuMagneticPhi (k r θ : ℝ) (A₁ : ℂ) : ℂ :=
  A₁ / (k : ℂ) * (Real.sin θ : ℂ) * (Complex.exp (-Complex.I * (k * r)) / (r : ℂ)) *
    (1 + 1 / (Complex.I * (k * r)))

/-- Unfolding lemma for `chuMagneticPhi`. -/
theorem chuMagneticPhi_def (k r θ : ℝ) (A₁ : ℂ) :
    chuMagneticPhi k r θ A₁ =
      A₁ / (k : ℂ) * (Real.sin θ : ℂ) * (Complex.exp (-Complex.I * (k * r)) / (r : ℂ)) *
        (1 + 1 / (Complex.I * (k * r))) := by rfl

/-- Polar electric field $E_\theta$ of a Chu electric antenna operating in the $\mathrm{TM}_1$
mode with wave impedance $\eta$, wavenumber $k$, radial distance $r$, polar angle $\theta$, and
mode coefficient $A_1$. -/
noncomputable def chuElectricTheta (η k r θ : ℝ) (A₁ : ℂ) : ℂ :=
  (η : ℂ) * (A₁ / (k : ℂ)) * (Real.sin θ : ℂ) *
    (Complex.exp (-Complex.I * (k * r)) / (r : ℂ)) *
    (1 + 1 / (Complex.I * (k * r)) - 1 / ((k * r : ℝ) : ℂ) ^ 2)

/-- Unfolding lemma for `chuElectricTheta`. -/
theorem chuElectricTheta_def (η k r θ : ℝ) (A₁ : ℂ) :
    chuElectricTheta η k r θ A₁ =
      (η : ℂ) * (A₁ / (k : ℂ)) * (Real.sin θ : ℂ) *
        (Complex.exp (-Complex.I * (k * r)) / (r : ℂ)) *
        (1 + 1 / (Complex.I * (k * r)) - 1 / ((k * r : ℝ) : ℂ) ^ 2) := by rfl

/-- Radial electric field $E_r$ of a Chu electric antenna operating in the $\mathrm{TM}_1$ mode
with wave impedance $\eta$, wavenumber $k$, radial distance $r$, polar angle $\theta$, and mode
coefficient $A_1$. -/
noncomputable def chuElectricRadial (η k r θ : ℝ) (A₁ : ℂ) : ℂ :=
  2 * Complex.I * (η : ℂ) * (A₁ / (k : ℂ)) * (Real.cos θ : ℂ) *
    (Complex.exp (-Complex.I * (k * r)) / (r : ℂ)) *
    (1 / (k * r : ℂ) + 1 / (Complex.I * ((k * r : ℝ) : ℂ) ^ 2))

/-- Unfolding lemma for `chuElectricRadial`. -/
theorem chuElectricRadial_def (η k r θ : ℝ) (A₁ : ℂ) :
    chuElectricRadial η k r θ A₁ =
      2 * Complex.I * (η : ℂ) * (A₁ / (k : ℂ)) * (Real.cos θ : ℂ) *
        (Complex.exp (-Complex.I * (k * r)) / (r : ℂ)) *
        (1 / (k * r : ℂ) + 1 / (Complex.I * ((k * r : ℝ) : ℂ) ^ 2)) := by rfl

/-- Expression of `chuMagneticPhi` in terms of `sphericalHankel2Order1`. -/
theorem chuMagneticPhi_eq_sphericalHankel2Order1 (k r θ : ℝ) (A₁ : ℂ) :
    chuMagneticPhi k r θ A₁ =
      A₁ * (Real.sin θ : ℂ) * sphericalHankel2Order1 (k * r) := by
  unfold chuMagneticPhi sphericalHankel2Order1; push_cast; ring

/-- Azimuthal magnetic field $H_\phi$ radiated by a Hertz dipole of infinitesimal length $dl$
carrying uniform current $I$. -/
noncomputable def hertzMagneticPhi (k dl r θ : ℝ) (I : ℂ) : ℂ :=
  Complex.I * (k : ℂ) * (I * (dl : ℂ) / (4 * Real.pi)) * (Real.sin θ : ℂ) *
    (Complex.exp (-Complex.I * (k * r)) / (r : ℂ)) *
    (1 + 1 / (Complex.I * (k * r)))

/-- Unfolding lemma for `hertzMagneticPhi`. -/
theorem hertzMagneticPhi_def (k dl r θ : ℝ) (I : ℂ) :
    hertzMagneticPhi k dl r θ I =
      Complex.I * (k : ℂ) * (I * (dl : ℂ) / (4 * Real.pi)) * (Real.sin θ : ℂ) *
        (Complex.exp (-Complex.I * (k * r)) / (r : ℂ)) *
        (1 + 1 / (Complex.I * (k * r))) := by rfl

/-- Polar electric field $E_\theta$ radiated by a Hertz dipole of infinitesimal length $dl$
carrying uniform current $I$ in a medium of wave impedance $\eta$. -/
noncomputable def hertzElectricTheta (η k dl r θ : ℝ) (I : ℂ) : ℂ :=
  Complex.I * (k : ℂ) * (η : ℂ) * (I * (dl : ℂ) / (4 * Real.pi)) * (Real.sin θ : ℂ) *
    (Complex.exp (-Complex.I * (k * r)) / (r : ℂ)) *
    (1 + 1 / (Complex.I * (k * r)) - 1 / ((k * r : ℝ) : ℂ) ^ 2)

/-- Unfolding lemma for `hertzElectricTheta`. -/
theorem hertzElectricTheta_def (η k dl r θ : ℝ) (I : ℂ) :
    hertzElectricTheta η k dl r θ I =
      Complex.I * (k : ℂ) * (η : ℂ) * (I * (dl : ℂ) / (4 * Real.pi)) * (Real.sin θ : ℂ) *
        (Complex.exp (-Complex.I * (k * r)) / (r : ℂ)) *
        (1 + 1 / (Complex.I * (k * r)) - 1 / ((k * r : ℝ) : ℂ) ^ 2) := by rfl

/-- Radial electric field $E_r$ radiated by a Hertz dipole of infinitesimal length $dl$
carrying uniform current $I$ in a medium of wave impedance $\eta$. -/
noncomputable def hertzElectricRadial (η k dl r θ : ℝ) (I : ℂ) : ℂ :=
  (k : ℂ) * (η : ℂ) * (I * (dl : ℂ) / (2 * Real.pi)) * (Real.cos θ : ℂ) *
    (Complex.exp (-Complex.I * (k * r)) / (r : ℂ)) *
    (1 / (k * r : ℂ) + 1 / (Complex.I * ((k * r : ℝ) : ℂ) ^ 2))

/-- Unfolding lemma for `hertzElectricRadial`. -/
theorem hertzElectricRadial_def (η k dl r θ : ℝ) (I : ℂ) :
    hertzElectricRadial η k dl r θ I =
      (k : ℂ) * (η : ℂ) * (I * (dl : ℂ) / (2 * Real.pi)) * (Real.cos θ : ℂ) *
        (Complex.exp (-Complex.I * (k * r)) / (r : ℂ)) *
        (1 / (k * r : ℂ) + 1 / (Complex.I * ((k * r : ℝ) : ℂ) ^ 2)) := by rfl

/-- Equivalence-principle $\mathrm{TM}_1$ mode coefficient $A_1 = j k^2 \frac{I \, dl}{4\pi}$
matching the equivalent surface current distribution of a Chu electric antenna to a Hertz dipole
of length $dl$ and current $I$. -/
noncomputable def chuHertzModeCoeffFromLength (k dl : ℝ) (I : ℂ) : ℂ :=
  Complex.I * (k : ℂ) ^ 2 * (I * (dl : ℂ) / (4 * Real.pi))

/-- Unfolding lemma for `chuHertzModeCoeffFromLength`. -/
theorem chuHertzModeCoeffFromLength_def (k dl : ℝ) (I : ℂ) :
    chuHertzModeCoeffFromLength k dl I =
      Complex.I * (k : ℂ) ^ 2 * (I * (dl : ℂ) / (4 * Real.pi)) := by rfl

/-- Under the surface-equivalence mode coefficient $A_1 = j k^2 \frac{I \, dl}{4\pi}$, the Chu
and Hertz azimuthal magnetic fields $H_\phi$ coincide identically for $k \neq 0$. -/
theorem chuMagneticPhi_eq_hertzMagneticPhi {k : ℝ} (hk : k ≠ 0) (dl r θ : ℝ) (I : ℂ) :
    chuMagneticPhi k r θ (chuHertzModeCoeffFromLength k dl I) =
      hertzMagneticPhi k dl r θ I := by
  unfold chuMagneticPhi hertzMagneticPhi chuHertzModeCoeffFromLength
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  field_simp [hkc]

/-- Under the surface-equivalence mode coefficient $A_1 = j k^2 \frac{I \, dl}{4\pi}$, the Chu
and Hertz polar electric fields $E_\theta$ coincide identically for $k \neq 0$. -/
theorem chuElectricTheta_eq_hertzElectricTheta {k : ℝ} (hk : k ≠ 0) (η dl r θ : ℝ) (I : ℂ) :
    chuElectricTheta η k r θ (chuHertzModeCoeffFromLength k dl I) =
      hertzElectricTheta η k dl r θ I := by
  unfold chuElectricTheta hertzElectricTheta chuHertzModeCoeffFromLength
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  field_simp [hkc]

/-- Under the surface-equivalence mode coefficient $A_1 = j k^2 \frac{I \, dl}{4\pi}$, the Chu
radial electric field $E_r$ equals the negative of the Hertz radial electric field for
$k \neq 0$ (reflecting the $+2j$ versus $-2j$ radial sign convention in the $\mathrm{TM}_1$
display). -/
theorem chuElectricRadial_eq_neg_hertzElectricRadial {k : ℝ} (hk : k ≠ 0) (η dl r θ : ℝ)
    (I : ℂ) :
    chuElectricRadial η k r θ (chuHertzModeCoeffFromLength k dl I) =
      -hertzElectricRadial η k dl r θ I := by
  unfold chuElectricRadial hertzElectricRadial chuHertzModeCoeffFromLength
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hpre :
      2 * Complex.I * (η : ℂ) *
          (Complex.I * (k : ℂ) ^ 2 * (I * (dl : ℂ) / (4 * Real.pi)) / (k : ℂ)) =
        -((k : ℂ) * (η : ℂ) * (I * (dl : ℂ) / (2 * Real.pi))) := by
    calc
      2 * Complex.I * (η : ℂ) *
          (Complex.I * (k : ℂ) ^ 2 * (I * (dl : ℂ) / (4 * Real.pi)) / (k : ℂ))
        = (Complex.I * Complex.I) * ((k : ℂ) ^ 2 / (k : ℂ)) *
            (2 * (η : ℂ) * (I * (dl : ℂ) / (4 * Real.pi))) := by ring
      _ = -((k : ℂ) * (η : ℂ) * (I * (dl : ℂ) / (2 * Real.pi))) := by
            rw [Complex.I_mul_I, sq, mul_div_cancel_right₀ _ hkc]; ring
  rw [hpre]; ring

/-- Sign-repaired radial electric field $E_r^{\mathrm{Chu,rep}} = -E_r^{\mathrm{Chu}}$ of a Chu
electric antenna operating in the $\mathrm{TM}_1$ mode, retaining the leading minus sign from the
spherical vector Hankel curl expansion. -/
noncomputable def chuElectricRadialRepaired (η k r θ : ℝ) (A₁ : ℂ) : ℂ :=
  -chuElectricRadial η k r θ A₁

/-- Unfolding lemma for `chuElectricRadialRepaired`. -/
theorem chuElectricRadialRepaired_def (η k r θ : ℝ) (A₁ : ℂ) :
    chuElectricRadialRepaired η k r θ A₁ = -chuElectricRadial η k r θ A₁ := by rfl

/-- Expression of the sign-repaired radial electric field `chuElectricRadialRepaired` in terms of
`sphericalHankel2Order1` for the $\mathrm{TM}_1$ mode ($n(n+1) = 2$ and $P_1(\cos\theta) =
\cos\theta$). -/
theorem chuElectricRadialRepaired_eq_sphericalHankel2Order1 (η k r θ : ℝ) (A₁ : ℂ) :
    chuElectricRadialRepaired η k r θ A₁ =
      -Complex.I * (η : ℂ) * (2 * A₁ * (Real.cos θ : ℂ)) *
        (sphericalHankel2Order1 (k * r) / ((k * r : ℝ) : ℂ)) := by
  rw [chuElectricRadialRepaired_def, chuElectricRadial_def, sphericalHankel2Order1_def]
  push_cast
  simp only [div_eq_mul_inv, mul_inv, sq]
  ring

private theorem hasDerivAt_mul_sphericalHankel2Order1 {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun r' : ℝ ↦ (r' : ℂ) * sphericalHankel2Order1 (k * r'))
      (-Complex.I * Complex.exp (-Complex.I * (k * r)) *
        (1 + 1 / (Complex.I * (k * r)) - 1 / ((k * r : ℝ) : ℂ) ^ 2)) r := by
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have h_ofReal : HasDerivAt (fun r' : ℝ ↦ (r' : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
  have h_lin :
      HasDerivAt (fun r' : ℝ ↦ -Complex.I * ((k : ℂ) * (r' : ℂ))) (-Complex.I * (k : ℂ)) r := by
    convert h_ofReal.const_mul (-Complex.I * (k : ℂ)) using 1
    · ext r'; ring
    · ring
  have h_exp :
      HasDerivAt (fun r' : ℝ ↦ Complex.exp (-Complex.I * ((k : ℂ) * (r' : ℂ))))
        (Complex.exp (-Complex.I * ((k : ℂ) * (r : ℂ))) * (-Complex.I * (k : ℂ))) r :=
    h_lin.cexp
  have h_inv : HasDerivAt (fun r' : ℝ ↦ (r' : ℂ)⁻¹) (-1 / (r : ℂ) ^ 2) r := h_ofReal.inv hrc
  have h_fac :
      HasDerivAt (fun r' : ℝ ↦ (1 : ℂ) + (1 / (Complex.I * (k : ℂ))) * (r' : ℂ)⁻¹)
        ((1 / (Complex.I * (k : ℂ))) * (-1 / (r : ℂ) ^ 2)) r := by
    simpa using (h_inv.const_mul (1 / (Complex.I * (k : ℂ)))).const_add 1
  have h_prod := (h_exp.div_const (k : ℂ)).mul h_fac
  have h_ev :
      (fun r' : ℝ ↦
          Complex.exp (-Complex.I * ((k : ℂ) * (r' : ℂ))) / (k : ℂ) *
            ((1 : ℂ) + (1 / (Complex.I * (k : ℂ))) * (r' : ℂ)⁻¹)) =ᶠ[nhds r]
        (fun r' : ℝ ↦ (r' : ℂ) * sphericalHankel2Order1 (k * r')) := by
    filter_upwards [eventually_ne_nhds hr] with r' hr'
    have hrc' : (r' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr'
    rw [sphericalHankel2Order1_def]
    push_cast
    field_simp [hkc, hrc', Complex.I_ne_zero]
  refine (h_prod.congr_of_eventuallyEq h_ev.symm).congr_deriv ?_
  push_cast
  field_simp [hkc, hrc, Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Representation of the $\mathrm{TM}_1$ polar electric field `chuElectricTheta` via the radial
derivative $\frac{\mathrm{d}}{\mathrm{d}r}\bigl(r\, h_1(k r)\bigr)$ ($P_1^1(\cos\theta) =
\sin\theta$). -/
theorem chuElectricTheta_eq_deriv_sphericalHankel2Order1 {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0)
    (η θ : ℝ) (A₁ : ℂ) :
    Complex.I * (η : ℂ) * A₁ * (Real.sin θ : ℂ) * (1 / ((k * r : ℝ) : ℂ)) *
        deriv (fun r' : ℝ ↦ (r' : ℂ) * sphericalHankel2Order1 (k * r')) r =
      chuElectricTheta η k r θ A₁ := by
  rw [(hasDerivAt_mul_sphericalHankel2Order1 hk hr).deriv, chuElectricTheta_def,
    Complex.ofReal_mul k r]
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  calc
    Complex.I * (η : ℂ) * A₁ * (Real.sin θ : ℂ) * (1 / ((k : ℂ) * (r : ℂ))) *
        (-Complex.I * Complex.exp (-Complex.I * ((k : ℂ) * (r : ℂ))) *
          (1 + 1 / (Complex.I * ((k : ℂ) * (r : ℂ))) - 1 / ((k : ℂ) * (r : ℂ)) ^ 2))
      = -(Complex.I * Complex.I) *
          ((η : ℂ) * (A₁ / (k : ℂ)) * (Real.sin θ : ℂ) *
            (Complex.exp (-Complex.I * ((k : ℂ) * (r : ℂ))) / (r : ℂ)) *
            (1 + 1 / (Complex.I * ((k : ℂ) * (r : ℂ))) - 1 / ((k : ℂ) * (r : ℂ)) ^ 2)) := by
          field_simp [hkc, hrc]
    _ = (η : ℂ) * (A₁ / (k : ℂ)) * (Real.sin θ : ℂ) *
          (Complex.exp (-Complex.I * ((k : ℂ) * (r : ℂ))) / (r : ℂ)) *
          (1 + 1 / (Complex.I * ((k : ℂ) * (r : ℂ))) - 1 / ((k : ℂ) * (r : ℂ)) ^ 2) := by
          rw [Complex.I_mul_I]; ring

private theorem assocLegendreUnsigned_one_one_cos {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    Real.assocLegendreUnsigned 1 1 (Real.cos θ) = Real.sin θ := by
  rw [Real.assocLegendreUnsigned_cos 1 1 hθ]
  simp [Polynomial.legendre_one]

/-- Specializing Chu's $\mathrm{TM}_n$ azimuthal magnetic field series `chuMultipoleMagneticPhi`
to the single $\mathrm{TM}_1$ mode `Pi.single 1 A₁` yields `chuMagneticPhi` for
$\theta \in [0, \pi]$ and $k, r \neq 0$. -/
theorem chuMultipoleMagneticPhi_single_one {k r θ : ℝ} (hk : k ≠ 0) (hr : r ≠ 0)
    (hθ : θ ∈ Set.Icc 0 Real.pi) (A₁ : ℂ) :
    chuMultipoleMagneticPhi k r θ (Pi.single 1 A₁) = chuMagneticPhi k r θ A₁ := by
  rw [chuMultipoleMagneticPhi_def, tsum_eq_single 0]
  · simp only [zero_add, Pi.single_eq_same, assocLegendreUnsigned_one_one_cos hθ,
      chuSphericalHankel2_one_eq_sphericalHankel2Order1 (mul_ne_zero hk hr),
      chuMagneticPhi_eq_sphericalHankel2Order1]
  · intro m hm
    have hm1 : m + 1 ≠ 1 := by omega
    simp [Pi.single_eq_of_ne hm1]

/-- Specializing Chu's $\mathrm{TM}_n$ radial electric field series `chuMultipoleElectricRadial`
to the single $\mathrm{TM}_1$ mode `Pi.single 1 A₁` yields `chuElectricRadialRepaired` for
$k, r \neq 0$. -/
theorem chuMultipoleElectricRadial_single_one {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0)
    (η θ : ℝ) (A₁ : ℂ) :
    chuMultipoleElectricRadial η k r θ (Pi.single 1 A₁) =
      chuElectricRadialRepaired η k r θ A₁ := by
  rw [chuMultipoleElectricRadial_def, tsum_eq_single 0]
  · simp only [zero_add, Pi.single_eq_same, Polynomial.legendre_one, Polynomial.eval_X,
      chuSphericalHankel2_one_eq_sphericalHankel2Order1 (mul_ne_zero hk hr),
      chuElectricRadialRepaired_eq_sphericalHankel2Order1]
    push_cast
    ring
  · intro m hm
    have hm1 : m + 1 ≠ 1 := by omega
    simp [Pi.single_eq_of_ne hm1]

/-- Specializing Chu's $\mathrm{TM}_n$ polar electric field series `chuMultipoleElectricTheta`
to the single $\mathrm{TM}_1$ mode `Pi.single 1 A₁` yields `chuElectricTheta` for
$\theta \in [0, \pi]$ and $k, r \neq 0$. -/
theorem chuMultipoleElectricTheta_single_one {k r θ : ℝ} (hk : k ≠ 0) (hr : r ≠ 0)
    (hθ : θ ∈ Set.Icc 0 Real.pi) (η : ℝ) (A₁ : ℂ) :
    chuMultipoleElectricTheta η k r θ (Pi.single 1 A₁) = chuElectricTheta η k r θ A₁ := by
  rw [chuMultipoleElectricTheta_def, tsum_eq_single 0]
  · have hderiv :
        deriv (fun r' : ℝ ↦ (r' : ℂ) * chuSphericalHankel2 1 ((k * r' : ℝ) : ℂ)) r =
          deriv (fun r' : ℝ ↦ (r' : ℂ) * sphericalHankel2Order1 (k * r')) r := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [eventually_ne_nhds hr] with r' hr'
      rw [chuSphericalHankel2_one_eq_sphericalHankel2Order1 (mul_ne_zero hk hr')]
    simp only [zero_add, Pi.single_eq_same, assocLegendreUnsigned_one_one_cos hθ, hderiv]
    rw [← chuElectricTheta_eq_deriv_sphericalHankel2Order1 hk hr η θ A₁]
    ring
  · intro m hm
    have hm1 : m + 1 ≠ 1 := by omega
    simp [Pi.single_eq_of_ne hm1]

/-- Under the surface-equivalence mode coefficient $A_1 = j k^2 \frac{I \, dl}{4\pi}$, the
sign-repaired Chu radial electric field `chuElectricRadialRepaired` coincides identically with
`hertzElectricRadial` for $k \neq 0$. -/
theorem chuElectricRadialRepaired_eq_hertzElectricRadial {k : ℝ} (hk : k ≠ 0) (η dl r θ : ℝ)
    (I : ℂ) :
    chuElectricRadialRepaired η k r θ (chuHertzModeCoeffFromLength k dl I) =
      hertzElectricRadial η k dl r θ I := by
  rw [chuElectricRadialRepaired_def, chuElectricRadial_eq_neg_hertzElectricRadial hk, neg_neg]

/-- Concrete counterexample on positive physical parameters ($\eta = 1$, $k = 1$, $dl = 1$,
$r = 1$, $\theta = 0$, $I = 1$): under the surface-equivalence mode coefficient, the literal radial
electric field `chuElectricRadial` does not equal `hertzElectricRadial`. -/
theorem chuElectricRadial_ne_hertzElectricRadial :
    chuElectricRadial 1 1 1 0 (chuHertzModeCoeffFromLength 1 1 1) ≠
      hertzElectricRadial 1 1 1 1 0 1 := by
  rw [chuElectricRadial_eq_neg_hertzElectricRadial one_ne_zero]
  intro h
  have hz : hertzElectricRadial 1 1 1 1 0 1 = 0 := by linear_combination -h / 2
  unfold hertzElectricRadial at hz
  simp only [Complex.ofReal_one, one_mul, mul_one, Real.cos_zero, div_one, one_pow] at hz
  have hpi : (1 : ℂ) / (2 * (Real.pi : ℂ)) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hfac : (1 : ℂ) + 1 / Complex.I ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre
  exact mul_ne_zero (mul_ne_zero hpi (Complex.exp_ne_zero _)) hfac hz

/-- Conversely, matching $H_\phi^{\mathrm{Chu}} = H_\phi^{\mathrm{Hertz}}$ at any point
$(r, \theta)$ with $k \neq 0$, $r \neq 0$, and $\sin\theta \neq 0$ uniquely determines
$A_1 = j k^2 \frac{I \, dl}{4\pi}$. -/
theorem eq_chuHertzModeCoeffFromLength_of_chuMagneticPhi_eq {k r θ : ℝ} (hk : k ≠ 0)
    (hr : r ≠ 0) (hθ : Real.sin θ ≠ 0) (dl : ℝ) (A₁ I : ℂ)
    (hmatch : chuMagneticPhi k r θ A₁ = hertzMagneticPhi k dl r θ I) :
    A₁ = chuHertzModeCoeffFromLength k dl I := by
  unfold chuMagneticPhi hertzMagneticPhi chuHertzModeCoeffFromLength at *
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsin : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hexp : Complex.exp (-Complex.I * (k * r)) / (r : ℂ) ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) hrc
  have hfac : (1 + 1 / (Complex.I * (k * r)) : ℂ) ≠ 0 := by
    have hkr : Complex.I * ((k : ℂ) * (r : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (mul_ne_zero hkc hrc)
    intro h0
    have h1 : Complex.I * ((k * r : ℝ) : ℂ) + 1 = 0 := by
      calc
        Complex.I * ((k * r : ℝ) : ℂ) + 1
          = (1 + 1 / (Complex.I * ((k : ℂ) * (r : ℂ)))) *
              (Complex.I * ((k : ℂ) * (r : ℂ))) := by
              rw [add_mul, one_mul, div_mul_cancel₀ _ hkr]; push_cast; ring
        _ = 0 := by rw [h0, zero_mul]
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, sub_self, Complex.one_re, Complex.zero_re] at hre
    norm_num at hre
  have h3 := mul_right_cancel₀ hsin (mul_right_cancel₀ hexp (mul_right_cancel₀ hfac hmatch))
  calc
    A₁ = (A₁ / (k : ℂ)) * (k : ℂ) := by rw [div_mul_cancel₀ _ hkc]
    _ = (Complex.I * (k : ℂ) * (I * (dl : ℂ) / (4 * Real.pi))) * (k : ℂ) := by rw [h3]
    _ = Complex.I * (k : ℂ) ^ 2 * (I * (dl : ℂ) / (4 * Real.pi)) := by ring

/-- Radiation resistance $\Re[Z^{\mathrm{Hertz}}] = \frac{2\pi}{3}\eta\frac{dl^2}{\lambda^2}$
of a Hertz dipole of length $dl$ at wavelength $\lambda$ in a medium of wave impedance $\eta$. -/
noncomputable def hertzRadiationResistance (η dl lam : ℝ) : ℝ :=
  2 * Real.pi / 3 * η * (dl ^ 2 / lam ^ 2)

/-- Unfolding lemma for `hertzRadiationResistance`. -/
theorem hertzRadiationResistance_def (η dl lam : ℝ) :
    hertzRadiationResistance η dl lam = 2 * Real.pi / 3 * η * (dl ^ 2 / lam ^ 2) := by rfl

/-- $\mathrm{TM}_1$ mode coefficient $A_1 = j \frac{I k^2 c}{4\pi f}
\sqrt{\frac{3 \Re[Z^{\mathrm{Hertz}}]}{2\pi\eta}}$ expressed in terms of the Hertz dipole
radiation resistance $R_{\mathrm{Hertz}}$. -/
noncomputable def chuHertzModeCoeff (k c f η R_Hertz : ℝ) (I : ℂ) : ℂ :=
  Complex.I * (I * (k : ℂ) ^ 2 * (c : ℂ) / (4 * Real.pi * (f : ℂ))) *
    (Real.sqrt (3 * R_Hertz / (2 * Real.pi * η)) : ℂ)

/-- Unfolding lemma for `chuHertzModeCoeff`. -/
theorem chuHertzModeCoeff_def (k c f η R_Hertz : ℝ) (I : ℂ) :
    chuHertzModeCoeff k c f η R_Hertz I =
      Complex.I * (I * (k : ℂ) ^ 2 * (c : ℂ) / (4 * Real.pi * (f : ℂ))) *
        (Real.sqrt (3 * R_Hertz / (2 * Real.pi * η)) : ℂ) := by rfl

/-- Substituting the Hertz dipole radiation resistance
$R_{\mathrm{Hertz}} = \frac{2\pi}{3}\eta\frac{dl^2}{(c/f)^2}$ into `chuHertzModeCoeff` recovers
`chuHertzModeCoeffFromLength`. -/
theorem chuHertzModeCoeffFromLength_eq_chuHertzModeCoeff {η dl c f : ℝ} (hη : 0 < η)
    (hdl : 0 ≤ dl) (hc : 0 < c) (hf : 0 < f) (k : ℝ) (I : ℂ) :
    chuHertzModeCoeffFromLength k dl I =
      chuHertzModeCoeff k c f η (hertzRadiationResistance η dl (c / f)) I := by
  unfold chuHertzModeCoeffFromLength chuHertzModeCoeff hertzRadiationResistance
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hcf_nonneg : 0 ≤ dl * f / c := by positivity
  have hrad :
      3 * (2 * Real.pi / 3 * η * (dl ^ 2 / (c / f) ^ 2)) / (2 * Real.pi * η) =
        (dl * f / c) ^ 2 := by field_simp [hpi.ne', hη.ne', hc.ne', hf.ne']
  rw [hrad, Real.sqrt_sq hcf_nonneg]
  have hfc : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf.ne'
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  push_cast; field_simp [hfc, hcc]

/-! ### Exact Poynting Vector Surface Integral over a Sphere of Radius $a$ -/

private theorem mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem exp_neg_I_mul_star (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) * star (Complex.exp (-Complex.I * (x : ℂ))) = 1 := by
  rw [mul_star_self_eq_norm_sq]
  have hnorm : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
    rw [show (-Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-x)
  rw [hnorm]; norm_num

/-- Pointwise radial Poynting energy density identity on a sphere of radius $a$:
$\Re(E_\theta \overline{H_\phi}) \, a^2 = \frac{\eta \|A_1\|^2}{k^2} \sin^2\theta$. -/
theorem re_chuElectricTheta_mul_conj_chuMagneticPhi {k a : ℝ} (hk : k ≠ 0) (ha : a ≠ 0)
    (η θ : ℝ) (A₁ : ℂ) :
    (chuElectricTheta η k a θ A₁ * star (chuMagneticPhi k a θ A₁)).re * a ^ 2 =
      η * ‖A₁‖ ^ 2 / k ^ 2 * Real.sin θ ^ 2 := by
  unfold chuElectricTheta chuMagneticPhi
  have hk_mul_a : (k : ℂ) * (a : ℂ) = ((k * a : ℝ) : ℂ) := by push_cast; rfl
  rw [hk_mul_a]
  set x : ℝ := k * a
  set s : ℝ := Real.sin θ
  have hI : (1 / (Complex.I * (x : ℂ)) : ℂ) = -Complex.I * (1 / (x : ℂ)) := by
    rw [show (1 / (Complex.I * (x : ℂ)) : ℂ) = Complex.I⁻¹ * (1 / (x : ℂ)) by ring, Complex.inv_I]
  have h1 : (1 + 1 / (Complex.I * (x : ℂ)) - 1 / (x : ℂ) ^ 2 : ℂ) =
      (((1 - 1 / x ^ 2 : ℝ) : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ)) := by
    rw [hI]; push_cast; ring
  have h2 : (1 + 1 / (Complex.I * (x : ℂ)) : ℂ) = (1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ) := by
    rw [hI]; push_cast; ring
  rw [h1, h2]
  have hstar_fac :
      ((((1 - 1 / x ^ 2 : ℝ) : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ)) *
        star ((1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ))) =
      (1 : ℂ) - Complex.I * ((1 / x ^ 3 : ℝ) : ℂ) := by
    simp only [map_sub, map_one, map_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    calc
      (((1 - 1 / x ^ 2 : ℝ) : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ)) *
          (1 - -Complex.I * ((1 / x : ℝ) : ℂ))
        = (((1 - 1 / x ^ 2 : ℝ) : ℂ) - (Complex.I * Complex.I) * ((1 / x : ℝ) : ℂ) ^ 2) -
            Complex.I * (((1 / x : ℝ) : ℂ) -
              ((1 - 1 / x ^ 2 : ℝ) : ℂ) * ((1 / x : ℝ) : ℂ)) := by ring
      _ = (1 : ℂ) - Complex.I * ((1 / x ^ 3 : ℝ) : ℂ) := by
            rw [Complex.I_mul_I]; push_cast; ring
  have hprod :
      (((η : ℂ) * (A₁ / (k : ℂ)) * (s : ℂ) *
          (Complex.exp (-Complex.I * (x : ℂ)) / (a : ℂ)) *
          (((1 - 1 / x ^ 2 : ℝ) : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ))) *
        star (A₁ / (k : ℂ) * (s : ℂ) *
          (Complex.exp (-Complex.I * (x : ℂ)) / (a : ℂ)) *
          ((1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ)))) =
      (((η * ‖A₁‖ ^ 2 * s ^ 2 / (k ^ 2 * a ^ 2) : ℝ) : ℂ) *
        ((1 : ℂ) - Complex.I * ((1 / x ^ 3 : ℝ) : ℂ))) := by
    have hstar_lhs :
        star (A₁ / (k : ℂ) * (s : ℂ) *
          (Complex.exp (-Complex.I * (x : ℂ)) / (a : ℂ)) *
          ((1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ))) =
        (star A₁ / (k : ℂ)) * (s : ℂ) *
          (star (Complex.exp (-Complex.I * (x : ℂ))) / (a : ℂ)) *
          star ((1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ)) := by
      simp only [map_mul, map_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [hstar_lhs]
    calc
      ((η : ℂ) * (A₁ / (k : ℂ)) * (s : ℂ) *
          (Complex.exp (-Complex.I * (x : ℂ)) / (a : ℂ)) *
          (((1 - 1 / x ^ 2 : ℝ) : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ))) *
        ((star A₁ / (k : ℂ)) * (s : ℂ) *
          (star (Complex.exp (-Complex.I * (x : ℂ))) / (a : ℂ)) *
          star ((1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ)))
        = ((η : ℂ) * (A₁ * star A₁) * (s : ℂ) ^ 2 / ((k : ℂ) ^ 2 * (a : ℂ) ^ 2)) *
            (Complex.exp (-Complex.I * (x : ℂ)) * star (Complex.exp (-Complex.I * (x : ℂ)))) *
            ((((1 - 1 / x ^ 2 : ℝ) : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ)) *
              star ((1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ))) := by ring
      _ = (((η * ‖A₁‖ ^ 2 * s ^ 2 / (k ^ 2 * a ^ 2) : ℝ) : ℂ) *
            ((1 : ℂ) - Complex.I * ((1 / x ^ 3 : ℝ) : ℂ))) := by
            rw [mul_star_self_eq_norm_sq A₁, exp_neg_I_mul_star x, hstar_fac]; push_cast; ring
  rw [hprod]
  have hre :
      ((((η * ‖A₁‖ ^ 2 * s ^ 2 / (k ^ 2 * a ^ 2) : ℝ) : ℂ) *
        ((1 : ℂ) - Complex.I * ((1 / x ^ 3 : ℝ) : ℂ)))).re =
      η * ‖A₁‖ ^ 2 * s ^ 2 / (k ^ 2 * a ^ 2) := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_mul, one_mul, mul_zero, mul_one, sub_zero]
  rw [hre]; field_simp [hk, ha]

/-- The cross product term $E_r \overline{H_\phi}$ is purely imaginary on any sphere $r = a$,
so its real part vanishes identically. -/
theorem re_chuElectricRadial_mul_conj_chuMagneticPhi (η k a θ : ℝ) (A₁ : ℂ) :
    (chuElectricRadial η k a θ A₁ * star (chuMagneticPhi k a θ A₁)).re = 0 := by
  unfold chuElectricRadial chuMagneticPhi
  have hk_mul_a : (k : ℂ) * (a : ℂ) = ((k * a : ℝ) : ℂ) := by push_cast; rfl
  rw [hk_mul_a]
  set x : ℝ := k * a
  set s : ℝ := Real.sin θ
  set c : ℝ := Real.cos θ
  have h1 : (1 / (x : ℂ) + 1 / (Complex.I * (x : ℂ) ^ 2) : ℂ) =
      (((1 / x : ℝ) : ℂ) - Complex.I * ((1 / x ^ 2 : ℝ) : ℂ)) := by
    rw [show (1 / (Complex.I * (x : ℂ) ^ 2) : ℂ) = Complex.I⁻¹ * (1 / (x : ℂ) ^ 2) by ring,
      Complex.inv_I]; push_cast; ring
  have h2 : (1 + 1 / (Complex.I * (x : ℂ)) : ℂ) = (1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ) := by
    rw [show (1 / (Complex.I * (x : ℂ)) : ℂ) = Complex.I⁻¹ * (1 / (x : ℂ)) by ring,
      Complex.inv_I]; push_cast; ring
  rw [h1, h2]
  have hstar_fac :
      Complex.I * ((((1 / x : ℝ) : ℂ) - Complex.I * ((1 / x ^ 2 : ℝ) : ℂ)) *
        star ((1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ))) =
      Complex.I * ((1 / x + 1 / x ^ 3 : ℝ) : ℂ) := by
    simp only [map_sub, map_one, map_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    calc
      Complex.I * ((((1 / x : ℝ) : ℂ) - Complex.I * ((1 / x ^ 2 : ℝ) : ℂ)) *
          (1 - -Complex.I * ((1 / x : ℝ) : ℂ)))
        = Complex.I * ((((1 / x : ℝ) : ℂ) - (Complex.I * Complex.I) *
            (((1 / x ^ 2 : ℝ) : ℂ) * ((1 / x : ℝ) : ℂ))) +
            Complex.I * (((1 / x : ℝ) : ℂ) ^ 2 - ((1 / x ^ 2 : ℝ) : ℂ))) := by ring
      _ = Complex.I * ((1 / x + 1 / x ^ 3 : ℝ) : ℂ) := by
            rw [Complex.I_mul_I]; push_cast; ring
  have hprod :
      (2 * Complex.I * (η : ℂ) * (A₁ / (k : ℂ)) * (c : ℂ) *
          (Complex.exp (-Complex.I * (x : ℂ)) / (a : ℂ)) *
          (((1 / x : ℝ) : ℂ) - Complex.I * ((1 / x ^ 2 : ℝ) : ℂ))) *
        star (A₁ / (k : ℂ) * (s : ℂ) *
          (Complex.exp (-Complex.I * (x : ℂ)) / (a : ℂ)) *
          ((1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ))) =
      Complex.I *
        ((2 * η * ‖A₁‖ ^ 2 * c * s / (k ^ 2 * a ^ 2) *
          (1 / x + 1 / x ^ 3) : ℝ) : ℂ) := by
    have hstar_lhs :
        star (A₁ / (k : ℂ) * (s : ℂ) *
          (Complex.exp (-Complex.I * (x : ℂ)) / (a : ℂ)) *
          ((1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ))) =
        (star A₁ / (k : ℂ)) * (s : ℂ) *
          (star (Complex.exp (-Complex.I * (x : ℂ))) / (a : ℂ)) *
          star ((1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ)) := by
      simp only [map_mul, map_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [hstar_lhs]
    calc
      (2 * Complex.I * (η : ℂ) * (A₁ / (k : ℂ)) * (c : ℂ) *
          (Complex.exp (-Complex.I * (x : ℂ)) / (a : ℂ)) *
          (((1 / x : ℝ) : ℂ) - Complex.I * ((1 / x ^ 2 : ℝ) : ℂ))) *
        ((star A₁ / (k : ℂ)) * (s : ℂ) *
          (star (Complex.exp (-Complex.I * (x : ℂ))) / (a : ℂ)) *
          star ((1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ)))
        = (2 * (η : ℂ) * (A₁ * star A₁) * (c : ℂ) * (s : ℂ) /
            ((k : ℂ) ^ 2 * (a : ℂ) ^ 2)) *
            (Complex.exp (-Complex.I * (x : ℂ)) *
              star (Complex.exp (-Complex.I * (x : ℂ)))) *
            (Complex.I * ((((1 / x : ℝ) : ℂ) - Complex.I * ((1 / x ^ 2 : ℝ) : ℂ)) *
              star ((1 : ℂ) - Complex.I * ((1 / x : ℝ) : ℂ)))) := by ring
      _ = Complex.I *
            ((2 * η * ‖A₁‖ ^ 2 * c * s / (k ^ 2 * a ^ 2) *
              (1 / x + 1 / x ^ 3) : ℝ) : ℂ) := by
            rw [mul_star_self_eq_norm_sq A₁, exp_neg_I_mul_star x, hstar_fac]; push_cast; ring
  rw [hprod]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_self]

/-- Helper integral $\int_0^\pi \sin^3\theta \, d\theta = \frac{4}{3}$. -/
private theorem integral_sin_cube_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ 3 = 4 / 3 := by
  have hderiv :
      ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ => Real.cos t ^ 3 / 3 - Real.cos t) (Real.sin θ ^ 3) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => Real.cos t ^ 3 / 3) (-Real.cos θ ^ 2 * Real.sin θ) θ := by
      convert ((Real.hasDerivAt_cos θ).pow 3).div_const 3 using 1; ring
    convert h1.sub (Real.hasDerivAt_cos θ) using 1
    have hpyth : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    calc
      Real.sin θ ^ 3 = Real.sin θ * Real.sin θ ^ 2 := by ring
      _ = -Real.cos θ ^ 2 * Real.sin θ - -Real.sin θ := by rw [hpyth]; ring
  have hint : IntervalIntegrable (fun θ : ℝ => Real.sin θ ^ 3) MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_sin.pow 3).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.cos_pi, Real.cos_zero]
  norm_num

/-- Total radiated power $P_{\mathrm{Chu}}(a)$ obtained by integrating the Poynting energy
density over a sphere of radius $a$ in spherical coordinates $(\theta, \phi)$. -/
noncomputable def chuRadiatedPowerIntegral (η k a : ℝ) (A₁ : ℂ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ _φ in (0 : ℝ)..(2 * Real.pi),
      ∫ θ in (0 : ℝ)..Real.pi,
        ((chuElectricTheta η k a θ A₁ * star (chuMagneticPhi k a θ A₁) -
            chuElectricRadial η k a θ A₁ * star (chuMagneticPhi k a θ A₁)).re *
          a ^ 2 * Real.sin θ)

/-- Unfolding lemma for `chuRadiatedPowerIntegral`. -/
theorem chuRadiatedPowerIntegral_def (η k a : ℝ) (A₁ : ℂ) :
    chuRadiatedPowerIntegral η k a A₁ =
      (1 / 2 : ℝ) *
        ∫ _φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ in (0 : ℝ)..Real.pi,
            ((chuElectricTheta η k a θ A₁ * star (chuMagneticPhi k a θ A₁) -
                chuElectricRadial η k a θ A₁ * star (chuMagneticPhi k a θ A₁)).re *
              a ^ 2 * Real.sin θ) := by rfl

/-- Evaluation of the Poynting surface integral over a sphere of radius $a$:
$P_{\mathrm{Chu}}(a) = \frac{4\pi}{3}\frac{\eta}{k^2}\|A_1\|^2$, independent of the sphere
radius $a \neq 0$. -/
theorem chuRadiatedPowerIntegral_eq {k a : ℝ} (hk : k ≠ 0) (ha : a ≠ 0) (η : ℝ) (A₁ : ℂ) :
    chuRadiatedPowerIntegral η k a A₁ = 4 * Real.pi / 3 * (η / k ^ 2) * ‖A₁‖ ^ 2 := by
  unfold chuRadiatedPowerIntegral
  have hpoint :
      (fun θ : ℝ =>
        (chuElectricTheta η k a θ A₁ * star (chuMagneticPhi k a θ A₁) -
            chuElectricRadial η k a θ A₁ * star (chuMagneticPhi k a θ A₁)).re *
          a ^ 2 * Real.sin θ) =
      (fun θ : ℝ => (η * ‖A₁‖ ^ 2 / k ^ 2) * Real.sin θ ^ 3) := by
    ext θ
    rw [Complex.sub_re, re_chuElectricRadial_mul_conj_chuMagneticPhi η k a θ A₁, sub_zero,
      re_chuElectricTheta_mul_conj_chuMagneticPhi hk ha η θ A₁]; ring
  rw [hpoint, intervalIntegral.integral_const_mul, integral_sin_cube_zero_pi,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Equating the Chu radiated power $P_{\mathrm{Chu}}(a)$ to the resistive power loss
$\frac{1}{2}\|I\|^2 R_{\mathrm{Chu}}$ is equivalent to the mode-coefficient squared-norm
relation $\|A_1\|^2 = \frac{3 k^2 \|I\|^2}{8\pi\eta} R_{\mathrm{Chu}}$. -/
theorem norm_sq_modeCoeff_iff_radiatedPower {η k a : ℝ} (hη : η ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0)
    (R_Chu : ℝ) (A₁ I : ℂ) :
    chuRadiatedPowerIntegral η k a A₁ = (1 / 2 : ℝ) * ‖I‖ ^ 2 * R_Chu ↔
      ‖A₁‖ ^ 2 = 3 * k ^ 2 * ‖I‖ ^ 2 / (8 * Real.pi * η) * R_Chu := by
  rw [chuRadiatedPowerIntegral_eq hk ha η A₁]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    calc
      ‖A₁‖ ^ 2 = (4 * Real.pi / 3 * (η / k ^ 2) * ‖A₁‖ ^ 2) *
          (3 * k ^ 2 / (4 * Real.pi * η)) := by field_simp [hη, hk, hpi]
      _ = ((1 / 2 : ℝ) * ‖I‖ ^ 2 * R_Chu) * (3 * k ^ 2 / (4 * Real.pi * η)) := by rw [h]
      _ = 3 * k ^ 2 * ‖I‖ ^ 2 / (8 * Real.pi * η) * R_Chu := by field_simp [hη, hpi]; ring
  · intro h
    rw [h]; field_simp [hη, hk, hpi]; ring

/-- When the Chu Poynting surface integral `chuRadiatedPowerIntegral` on a sphere of radius
$a \neq 0$ equals the resistive power loss $\frac{1}{2}\|I\|^2 R_{\mathrm{Chu}}$ at wavenumber
$k = \text{wavenumber } c \, f$, matching $\|A_1\|$ to the Hertz mode coefficient magnitude
$\|\text{chuHertzModeCoeff } k \, c \, f \, \eta \, R_{\mathrm{Hertz}} \, I\|$ holds if and only
if the radiation resistances are equal ($R_{\mathrm{Chu}} = R_{\mathrm{Hertz}}$). -/
theorem result1_chu_hertz_radiation_resistance_equiv {η c f a R_Hertz R_Chu : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hf : 0 < f) (ha : a ≠ 0) (hRH : 0 ≤ R_Hertz)
    {I : ℂ} (hI : I ≠ 0) {A₁ : ℂ}
    (hPower :
      chuRadiatedPowerIntegral η (wavenumber c f) a A₁ = (1 / 2 : ℝ) * ‖I‖ ^ 2 * R_Chu) :
    ‖A₁‖ = ‖chuHertzModeCoeff (wavenumber c f) c f η R_Hertz I‖ ↔
      R_Chu = R_Hertz := by
  set k : ℝ := wavenumber c f
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk : 0 < k := wavenumber_pos hc hf
  have hInorm : 0 < ‖I‖ := norm_pos_iff.mpr hI
  have hA₁ : ‖A₁‖ ^ 2 = 3 * k ^ 2 * ‖I‖ ^ 2 / (8 * Real.pi * η) * R_Chu :=
    (norm_sq_modeCoeff_iff_radiatedPower hη.ne' hk.ne' ha R_Chu A₁ I).mp hPower
  have hHertz_norm_sq :
      ‖chuHertzModeCoeff k c f η R_Hertz I‖ ^ 2 =
        3 * k ^ 2 * ‖I‖ ^ 2 / (8 * Real.pi * η) * R_Hertz := by
    unfold chuHertzModeCoeff
    have hrad_nonneg : 0 ≤ 3 * R_Hertz / (2 * Real.pi * η) := by positivity
    have hnorm :
        ‖Complex.I * (I * (k : ℂ) ^ 2 * (c : ℂ) / (4 * (Real.pi : ℂ) * (f : ℂ))) *
            (Real.sqrt (3 * R_Hertz / (2 * Real.pi * η)) : ℂ)‖ =
          (‖I‖ * k ^ 2 * c / (4 * Real.pi * f)) *
            Real.sqrt (3 * R_Hertz / (2 * Real.pi * η)) := by
      simp only [norm_mul, norm_div, Complex.norm_I, one_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      rw [abs_of_pos hk, abs_of_pos hc, abs_of_pos hf, abs_of_pos hpi,
        abs_of_nonneg (Real.sqrt_nonneg _)]; norm_num
    rw [hnorm, mul_pow, Real.sq_sqrt hrad_nonneg]
    have hkc : k * c / f = 2 * Real.pi := by
      dsimp [k]; rw [wavenumber_def]; field_simp [hc.ne', hf.ne']
    calc
      (‖I‖ * k ^ 2 * c / (4 * Real.pi * f)) ^ 2 * (3 * R_Hertz / (2 * Real.pi * η))
        = (‖I‖ * k * (k * c / f) / (4 * Real.pi)) ^ 2 * (3 * R_Hertz / (2 * Real.pi * η)) := by
            field_simp [hpi.ne', hf.ne']
      _ = 3 * k ^ 2 * ‖I‖ ^ 2 / (8 * Real.pi * η) * R_Hertz := by
            rw [hkc]; field_simp [hpi.ne', hη.ne']; ring
  have hsq_iff :
      ‖A₁‖ = ‖chuHertzModeCoeff k c f η R_Hertz I‖ ↔
        ‖A₁‖ ^ 2 = ‖chuHertzModeCoeff k c f η R_Hertz I‖ ^ 2 := by
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    nlinarith [norm_nonneg A₁, norm_nonneg (chuHertzModeCoeff k c f η R_Hertz I)]
  rw [hsq_iff, hA₁, hHertz_norm_sq]
  have hfactor : 0 < 3 * k ^ 2 * ‖I‖ ^ 2 / (8 * Real.pi * η) := by positivity
  exact ⟨mul_left_cancel₀ hfactor.ne', fun h => by rw [h]⟩

/-- For a positive real dipole current $I > 0$ and purely imaginary mode coefficient
$A_1 = j \|A_1\|$ whose Poynting surface integral `chuRadiatedPowerIntegral` over a sphere of
radius $a \neq 0$ equals $\frac{1}{2} I^2 R_{\mathrm{Chu}}$ at wavenumber $k = 2\pi f / c$, the
complex mode-coefficient identity
$A_1 = j \frac{I k^2 c}{4\pi f}\sqrt{\frac{3 R_{\mathrm{Hertz}}}{2\pi\eta}}$ holds if and only
if $R_{\mathrm{Chu}} = R_{\mathrm{Hertz}}$. -/
theorem result1_chu_hertz_modeCoeff_iff {η c f a R_Hertz R_Chu I_real : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hf : 0 < f) (ha : a ≠ 0) (hRH : 0 ≤ R_Hertz)
    (hI : 0 < I_real) {A₁ : ℂ} (hA₁_phase : A₁ = Complex.I * (‖A₁‖ : ℂ))
    (hPower :
      chuRadiatedPowerIntegral η (wavenumber c f) a A₁ =
        (1 / 2 : ℝ) * ‖(I_real : ℂ)‖ ^ 2 * R_Chu) :
    A₁ = chuHertzModeCoeff (wavenumber c f) c f η R_Hertz (I_real : ℂ) ↔
      R_Chu = R_Hertz := by
  set k : ℝ := wavenumber c f
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk : 0 < k := wavenumber_pos hc hf
  have hIc : (I_real : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hI.ne'
  have hHertz_phase :
      chuHertzModeCoeff k c f η R_Hertz (I_real : ℂ) =
        Complex.I * (‖chuHertzModeCoeff k c f η R_Hertz (I_real : ℂ)‖ : ℂ) := by
    unfold chuHertzModeCoeff
    set r : ℝ :=
      I_real * k ^ 2 * c / (4 * Real.pi * f) * Real.sqrt (3 * R_Hertz / (2 * Real.pi * η))
    have hr_nonneg : 0 ≤ r := by positivity
    have hlhs :
        Complex.I * ((I_real : ℂ) * (k : ℂ) ^ 2 * (c : ℂ) / (4 * Real.pi * (f : ℂ))) *
          (Real.sqrt (3 * R_Hertz / (2 * Real.pi * η)) : ℂ) =
        Complex.I * (r : ℂ) := by dsimp [r]; push_cast; ring
    rw [hlhs, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr_nonneg]
  rw [← result1_chu_hertz_radiation_resistance_equiv hη hc hf ha hRH hIc hPower]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  rw [hA₁_phase, h, ← hHertz_phase]

/-- Specialization of Result 1 directly to the Chu $\mathrm{TM}_1$ equivalent-circuit radiation
resistance `(chuImpedance a c R f).re` and Hertz dipole radiation resistance
`hertzRadiationResistance η dl (wavelength c f)`: when the Poynting surface integral on the Chu
sphere of radius $a > 0$ equals $\frac{1}{2} I^2 \Re[Z_{\mathrm{Chu}}(f)]$, the complex mode
coefficient identity holds if and only if $\Re[Z_{\mathrm{Chu}}(f)] = \Re[Z_{\mathrm{Hertz}}(f)]$.
-/
theorem result1_chuImpedance_modeCoeff_iff {η c f a R dl I_real : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hf : 0 < f) (ha : 0 < a) (hI : 0 < I_real)
    {A₁ : ℂ} (hA₁_phase : A₁ = Complex.I * (‖A₁‖ : ℂ))
    (hPower :
      chuRadiatedPowerIntegral η (wavenumber c f) a A₁ =
        (1 / 2 : ℝ) * ‖(I_real : ℂ)‖ ^ 2 * (chuImpedance a c R f).re) :
    A₁ = chuHertzModeCoeff (wavenumber c f) c f η
        (hertzRadiationResistance η dl (wavelength c f)) (I_real : ℂ) ↔
      (chuImpedance a c R f).re = hertzRadiationResistance η dl (wavelength c f) := by
  have hRH : 0 ≤ hertzRadiationResistance η dl (wavelength c f) := by
    rw [hertzRadiationResistance_def]; positivity
  exact result1_chu_hertz_modeCoeff_iff hη hc hf ha.ne' hRH hI hA₁_phase hPower

/-- Phase counterexample for the complex mode-coefficient biconditional: on positive physical
parameters ($\eta = 1$, $c = 2\pi$, $f = 1$, $a = 1$, $R_{\mathrm{Hertz}} = R_{\mathrm{Chu}} = 1$,
$I = 1$, so $k = 1$), the negated mode coefficient
$A_1 = -\text{chuHertzModeCoeff } (\text{wavenumber } (2\pi) \, 1) \, (2\pi) \, 1 \, 1 \, 1 \, 1$
satisfies the Poynting radiated-power identity
`chuRadiatedPowerIntegral 1 (wavenumber (2 * π) 1) 1 A₁ = (1 / 2) * ‖1‖ ^ 2 * 1` with
$R_{\mathrm{Chu}} = R_{\mathrm{Hertz}} = 1$, yet violates the complex equality for $A_1$. -/
theorem neg_chuHertzModeCoeff_counterexample :
    chuRadiatedPowerIntegral 1 (wavenumber (2 * Real.pi) 1) 1
        (-chuHertzModeCoeff (wavenumber (2 * Real.pi) 1) (2 * Real.pi) 1 1 1 1) =
      (1 / 2 : ℝ) * ‖(1 : ℂ)‖ ^ 2 * 1 ∧
    -chuHertzModeCoeff (wavenumber (2 * Real.pi) 1) (2 * Real.pi) 1 1 1 1 ≠
      chuHertzModeCoeff (wavenumber (2 * Real.pi) 1) (2 * Real.pi) 1 1 1 1 := by
  set k : ℝ := wavenumber (2 * Real.pi) 1
  set A₀ : ℂ := chuHertzModeCoeff k (2 * Real.pi) 1 1 1 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hk1 : k = 1 := by dsimp [k]; rw [wavenumber_def]; field_simp [hpi.ne']
  have hsq : ‖-A₀‖ ^ 2 = 3 * k ^ 2 * ‖(1 : ℂ)‖ ^ 2 / (8 * Real.pi * 1) * 1 := by
    rw [norm_neg, norm_one]
    dsimp [A₀]
    rw [chuHertzModeCoeff_def, hk1]
    push_cast
    simp only [norm_mul, norm_div, Complex.norm_I, one_mul, mul_one, one_pow,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos hpi, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp [hpi.ne']; norm_num
  have hPow :
      chuRadiatedPowerIntegral 1 k 1 (-A₀) = (1 / 2 : ℝ) * ‖(1 : ℂ)‖ ^ 2 * 1 :=
    (norm_sq_modeCoeff_iff_radiatedPower one_ne_zero (by rw [hk1]; exact one_ne_zero)
      one_ne_zero 1 (-A₀) 1).mpr hsq
  refine ⟨hPow, fun h => ?_⟩
  have hA₀ : A₀ = 0 := by linear_combination -h / 2
  have hpos : 0 < ‖-A₀‖ ^ 2 := by rw [hsq, hk1, norm_one]; positivity
  rw [hA₀, neg_zero, norm_zero, zero_pow two_ne_zero] at hpos
  exact lt_irrefl 0 hpos

end Papers.arxiv_2111_08928
