module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Comment on `Exact solution of
   the position-dependent effective mass and angular frequency Schr\"odinger equation: harmonic
   oscillator model with quantized confinement parameter'", arXiv:2105.02707 (v2),
   https://arxiv.org/abs/2105.02707. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2105_02707.PointCanonical
public import Papers.arxiv_2105_02707.RosenMorseII
public import Papers.arxiv_2105_02707.HarmonicOscillator

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Confined Shifted Harmonic Oscillator with Position-Dependent Mass and Angular Frequency

Formalization of the position-dependent mass (PDM) confined shifted harmonic oscillator model on
`(-a, a)` obtained by point canonical transformation (PCT) from the general `B ≠ 0` Rosen–Morse II
potential, its parameter bounds, Jacobi-polynomial wavefunctions, `L²((-a, a))` normalization,
boundary vanishing, `b = 0` reduction, and non-vacuity witness from
`main.tex` (`arXiv:2105.02707v2`, standard Lean axioms).

## Main declarations

* `shiftedConfinedCBar`, `shiftedRosenMorseB`, `shiftedHarmonicPotential`: PCT parameters and
  shifted effective harmonic potential `(1 / 4) * ω₀^2 * (x - 2 * b / ω₀)^2`.
* `shiftedHarmonicNorm`, `shiftedHarmonicWavefunction`,
  `shiftedHarmonicWavefunction_contDiffAt`, `shiftedHarmonicWavefunction_schrodinger`,
  `shiftedHarmonicWavefunction_norm_sq`: Jacobi-polynomial wavefunctions, PDM Schrödinger equation,
  and `L²((-a, a))` normalization.
* `shiftedHarmonic_norm_bound_of_boundary_bound`, `shiftedHarmonic_boundary_condition_iff`,
  `shiftedHarmonic_norm_condition_iff`, `tendsto_shiftedHarmonicWavefunction_right_zero`,
  `tendsto_shiftedHarmonicWavefunction_left_zero`: parameter thresholds and endpoint vanishing.
* `shiftedHarmonicF`, `shiftedHarmonicG`, `shiftedHarmonicEnergy`,
  `shiftedHarmonicEnergy_second_diff_lt_zero`, `shiftedHarmonicEnergy_second_diff_ne_zero`: bound
  state spectrum and non-equidistance.
* `shiftedHarmonicWavefunction_zero_eq`, `shiftedHarmonic_nonvacuity_witness`: `b = 0` reduction and
  non-vacuity witness.

## Source correspondence

* Eq. (27) (L245–247), `L249`, and Eq. (28) (L251–253): `shiftedConfinedCBar`,
  `shiftedRosenMorseB`, `shiftedHarmonicPotential`, and `pctEffectivePotential_shifted_harmonic`.
* Eqs. (29)–(30) (L257–266): `shiftedHarmonicNorm`, `shiftedHarmonicWavefunction`,
  `pctWavefunction_shifted_eq`, `shiftedHarmonicWavefunction_contDiffAt`,
  `shiftedHarmonicWavefunction_schrodinger`, `shiftedHarmonicWavefunction_norm_sq`, and
  `shiftedHarmonicWavefunction_intervalIntegral_norm_sq`.
* Parameter bounds (L268) and Eq. (31) (L270–272): `shiftedHarmonic_norm_bound_of_boundary_bound`,
  `shiftedHarmonic_boundary_condition_iff`, `shiftedHarmonic_boundary_nonempty_iff`,
  `shiftedHarmonic_norm_condition_iff`, `tendsto_shiftedHarmonicWavefunction_right_zero`, and
  `tendsto_shiftedHarmonicWavefunction_left_zero`.
* Eq. (32) (L276–279) and Eqs. (33)–(34) (L283–287): `shiftedHarmonicF`, `shiftedHarmonicG`,
  `shiftedHarmonicEnergy`, `shiftedHarmonicF_eq_sq`, and `pctEnergy_shifted_eq`.
* Concluding remarks (L292): `b = 0` reductions (`shiftedConfinedCBar_zero`,
  `shiftedRosenMorseB_zero`, `shiftedHarmonicPotential_zero`, `shiftedHarmonicEnergy_zero`,
  `shiftedHarmonicWavefunction_zero_eq`), non-equidistance
  (`shiftedHarmonicEnergy_second_diff_lt_zero`, `shiftedHarmonicEnergy_second_diff_ne_zero`), and
  `shiftedHarmonic_nonvacuity_witness`.

## Formalization Notes

See `README.md#formalization-notes` (Erratum 3, `main.tex:268`): `L²((-a, a))` unit
normalization and the PDM Schrödinger equation hold for all `n < A - √|B|`, whereas the stronger
cutoff `n < A - (1 + √(1 + 2 * ω₀ * a^3 * |b|)) / 2` is needed for endpoint vanishing `ψ_n(±a) = 0`.
-/

public section

namespace Papers.arxiv_2105_02707

open Filter MeasureTheory Polynomial Set
open scoped ContDiff Topology

/-! ### 1. Model Definitions -/

/-- Energy shift constant `cBar = (1 / 4) * ω₀^2 * a^2 + 1 / a^2 + b^2` for the confined
shifted harmonic oscillator. -/
noncomputable def shiftedConfinedCBar (ω₀ a b : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 2 + 1 / a ^ 2 + b ^ 2

/-- Unapplied definitional formula for `shiftedConfinedCBar`. -/
theorem shiftedConfinedCBar_def :
    shiftedConfinedCBar = fun ω₀ a b ↦ (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 2 + 1 / a ^ 2 + b ^ 2 := by
  rfl

/-- Applied definitional formula for `shiftedConfinedCBar`. -/
@[simp, grind =]
theorem shiftedConfinedCBar_apply (ω₀ a b : ℝ) :
    shiftedConfinedCBar ω₀ a b = (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 2 + 1 / a ^ 2 + b ^ 2 := by
  rfl

/-- Rosen–Morse II asymmetry parameter `B = -(1 / 2) * ω₀ * a^3 * b` for the confined shifted
harmonic oscillator. -/
noncomputable def shiftedRosenMorseB (ω₀ a b : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ω₀ * a ^ 3 * b

/-- Unapplied definitional formula for `shiftedRosenMorseB`. -/
theorem shiftedRosenMorseB_def :
    shiftedRosenMorseB = fun ω₀ a b ↦ -(1 / 2 : ℝ) * ω₀ * a ^ 3 * b := by
  rfl

/-- Applied definitional formula for `shiftedRosenMorseB`. -/
@[simp, grind =]
theorem shiftedRosenMorseB_apply (ω₀ a b : ℝ) :
    shiftedRosenMorseB ω₀ a b = -(1 / 2 : ℝ) * ω₀ * a ^ 3 * b := by
  rfl

/-- Effective confined shifted harmonic oscillator potential
`V_eff(x) = (1 / 4) * ω₀^2 * (x - 2 * b / ω₀)^2`. -/
noncomputable def shiftedHarmonicPotential (ω₀ b x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ω₀ ^ 2 * (x - 2 * b / ω₀) ^ 2

/-- Unapplied definitional formula for `shiftedHarmonicPotential`. -/
theorem shiftedHarmonicPotential_def (ω₀ b : ℝ) :
    shiftedHarmonicPotential ω₀ b = fun x ↦ (1 / 4 : ℝ) * ω₀ ^ 2 * (x - 2 * b / ω₀) ^ 2 := by
  rfl

/-- Applied definitional formula for `shiftedHarmonicPotential`. -/
@[simp, grind =]
theorem shiftedHarmonicPotential_apply (ω₀ b x : ℝ) :
    shiftedHarmonicPotential ω₀ b x = (1 / 4 : ℝ) * ω₀ ^ 2 * (x - 2 * b / ω₀) ^ 2 := by
  rfl

/-- Normalization constant `N_n` for the bound-state wavefunction of the PDM confined shifted
harmonic oscillator. -/
noncomputable def shiftedHarmonicNorm (a A ω₀ b : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) - A) *
    Real.sqrt ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) *
      ((A - (n : ℝ)) ^ 2 - ω₀ ^ 2 * a ^ 6 * b ^ 2 / (4 * (A - (n : ℝ)) ^ 2)) /
      (a * (A - (n : ℝ)) * Real.Gamma (A + 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) *
        Real.Gamma (A + 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))))))

/-- Unapplied definitional formula for `shiftedHarmonicNorm`. -/
theorem shiftedHarmonicNorm_def :
    shiftedHarmonicNorm = fun a A ω₀ b (n : ℕ) ↦
      (2 : ℝ) ^ ((n : ℝ) - A) *
        Real.sqrt ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) *
          ((A - (n : ℝ)) ^ 2 - ω₀ ^ 2 * a ^ 6 * b ^ 2 / (4 * (A - (n : ℝ)) ^ 2)) /
          (a * (A - (n : ℝ)) * Real.Gamma (A + 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) *
            Real.Gamma (A + 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))))) := by
  rfl

/-- Applied definitional formula for `shiftedHarmonicNorm`. -/
@[simp, grind =]
theorem shiftedHarmonicNorm_apply (a A ω₀ b : ℝ) (n : ℕ) :
    shiftedHarmonicNorm a A ω₀ b n =
      (2 : ℝ) ^ ((n : ℝ) - A) *
        Real.sqrt ((n.factorial : ℝ) * Real.Gamma (2 * A - (n : ℝ) + 1) *
          ((A - (n : ℝ)) ^ 2 - ω₀ ^ 2 * a ^ 6 * b ^ 2 / (4 * (A - (n : ℝ)) ^ 2)) /
          (a * (A - (n : ℝ)) * Real.Gamma (A + 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) *
            Real.Gamma (A + 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))))) := by
  rfl

/-- Bound-state wavefunction `ψ_n(x)` of the PDM confined shifted harmonic oscillator on
`(-a, a)` in Jacobi-polynomial form. -/
noncomputable def shiftedHarmonicWavefunction (a A ω₀ b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  shiftedHarmonicNorm a A ω₀ b n *
    (1 - x / a) ^ ((A - (n : ℝ) - 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) *
    (1 + x / a) ^ ((A - (n : ℝ) - 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) *
    (jacobiPoly ℝ
      (A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))))
      (A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) n).eval (x / a)

/-- Unapplied definitional formula for `shiftedHarmonicWavefunction`. -/
theorem shiftedHarmonicWavefunction_def (a A ω₀ b : ℝ) (n : ℕ) :
    shiftedHarmonicWavefunction a A ω₀ b n = fun x ↦
      shiftedHarmonicNorm a A ω₀ b n *
        (1 - x / a) ^ ((A - (n : ℝ) - 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) *
        (1 + x / a) ^ ((A - (n : ℝ) - 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) *
        (jacobiPoly ℝ
          (A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))))
          (A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) n).eval (x / a) := by
  rfl

/-- Applied definitional formula for `shiftedHarmonicWavefunction`. -/
@[simp, grind =]
theorem shiftedHarmonicWavefunction_apply (a A ω₀ b : ℝ) (n : ℕ) (x : ℝ) :
    shiftedHarmonicWavefunction a A ω₀ b n x =
      shiftedHarmonicNorm a A ω₀ b n *
        (1 - x / a) ^ ((A - (n : ℝ) - 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) *
        (1 + x / a) ^ ((A - (n : ℝ) - 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) *
        (jacobiPoly ℝ
          (A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))))
          (A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) n).eval (x / a) := by
  rfl

/-- Auxiliary denominator function `f(n)` in the energy shift of the confined shifted harmonic
oscillator. -/
noncomputable def shiftedHarmonicF (ω₀ a : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1 / 2) ^ 2 - ω₀ * a ^ 2 * Real.sqrt (1 + (3 / (ω₀ * a ^ 2)) ^ 2) * ((n : ℝ) + 1 / 2) +
    (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 4 + 9 / 4

/-- Unapplied definitional formula for `shiftedHarmonicF`. -/
theorem shiftedHarmonicF_def :
    shiftedHarmonicF = fun ω₀ a (n : ℕ) ↦
      ((n : ℝ) + 1 / 2) ^ 2 -
        ω₀ * a ^ 2 * Real.sqrt (1 + (3 / (ω₀ * a ^ 2)) ^ 2) * ((n : ℝ) + 1 / 2) +
        (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 4 + 9 / 4 := by
  rfl

/-- Applied definitional formula for `shiftedHarmonicF`. -/
@[simp, grind =]
theorem shiftedHarmonicF_apply (ω₀ a : ℝ) (n : ℕ) :
    shiftedHarmonicF ω₀ a n =
      ((n : ℝ) + 1 / 2) ^ 2 -
        ω₀ * a ^ 2 * Real.sqrt (1 + (3 / (ω₀ * a ^ 2)) ^ 2) * ((n : ℝ) + 1 / 2) +
        (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 4 + 9 / 4 := by
  rfl

/-- Auxiliary numerator function `g(n) = f(n) - (1 / 4) * ω₀^2 * a^4` in the energy shift of
the confined shifted harmonic oscillator. -/
noncomputable def shiftedHarmonicG (ω₀ a : ℝ) (n : ℕ) : ℝ :=
  shiftedHarmonicF ω₀ a n - (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 4

/-- Unapplied definitional formula for `shiftedHarmonicG`. -/
theorem shiftedHarmonicG_def :
    shiftedHarmonicG = fun ω₀ a (n : ℕ) ↦
      shiftedHarmonicF ω₀ a n - (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 4 := by
  rfl

/-- Applied definitional formula for `shiftedHarmonicG`. -/
@[simp, grind =]
theorem shiftedHarmonicG_apply (ω₀ a : ℝ) (n : ℕ) :
    shiftedHarmonicG ω₀ a n = shiftedHarmonicF ω₀ a n - (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 4 := by
  rfl

/-- Bound-state energy eigenvalue `E_n` of the PDM confined shifted harmonic oscillator. -/
noncomputable def shiftedHarmonicEnergy (ω₀ a b : ℝ) (n : ℕ) : ℝ :=
  confinedHarmonicEnergy ω₀ a n + b ^ 2 * (shiftedHarmonicG ω₀ a n / shiftedHarmonicF ω₀ a n)

/-- Unapplied definitional formula for `shiftedHarmonicEnergy`. -/
theorem shiftedHarmonicEnergy_def :
    shiftedHarmonicEnergy = fun ω₀ a b (n : ℕ) ↦
      confinedHarmonicEnergy ω₀ a n +
        b ^ 2 * (shiftedHarmonicG ω₀ a n / shiftedHarmonicF ω₀ a n) := by
  rfl

/-- Applied definitional formula for `shiftedHarmonicEnergy`. -/
@[simp, grind =]
theorem shiftedHarmonicEnergy_apply (ω₀ a b : ℝ) (n : ℕ) :
    shiftedHarmonicEnergy ω₀ a b n =
      confinedHarmonicEnergy ω₀ a n +
        b ^ 2 * (shiftedHarmonicG ω₀ a n / shiftedHarmonicF ω₀ a n) := by
  rfl

/-! ### 2. Effective Potential and Parameter Regime Bounds -/

private lemma div_mem_Ioo_of_mem_Ioo {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    x / a ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by rw [lt_div_iff₀ ha]; linarith [hx.1], by rw [div_lt_iff₀ ha]; linarith [hx.2]⟩

private lemma one_sub_div_pos {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    0 < 1 - x / a :=
  sub_pos.mpr (div_mem_Ioo_of_mem_Ioo ha hx).2

private lemma one_add_div_pos {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    0 < 1 + x / a := by
  linarith [(div_mem_Ioo_of_mem_Ioo ha hx).1]

private lemma omega_mul_radius_cube {ω₀ A a : ℝ} (hω : 0 < ω₀) (hA : 1 < A)
    (ha : a = confinedRadius ω₀ A) :
    ω₀ * a ^ 3 = 2 * (Real.sqrt (ω₀ / 2))⁻¹ * (A * (A + 1) - 2) ^ (3 / 4 : ℝ) := by
  have hpoly : 0 < A * (A + 1) - 2 := by nlinarith
  have hsqrt_inv : Real.sqrt (2 / ω₀) = (Real.sqrt (ω₀ / 2))⁻¹ := by
    have hmul : Real.sqrt (2 / ω₀) * Real.sqrt (ω₀ / 2) = 1 := by
      rw [← Real.sqrt_mul (div_pos two_pos hω).le]
      have h1 : (2 / ω₀) * (ω₀ / 2) = 1 := by field_simp [hω.ne']
      rw [h1, Real.sqrt_one]
    exact eq_inv_of_mul_eq_one_left hmul
  have hsqrt3 : Real.sqrt (2 / ω₀) ^ 3 = (2 / ω₀) * (Real.sqrt (ω₀ / 2))⁻¹ := by
    calc
      Real.sqrt (2 / ω₀) ^ 3 = Real.sqrt (2 / ω₀) ^ 2 * Real.sqrt (2 / ω₀) := by ring
      _ = (2 / ω₀) * (Real.sqrt (ω₀ / 2))⁻¹ := by
        rw [Real.sq_sqrt (div_pos two_pos hω).le, hsqrt_inv]
  have hrpow3 : ((A * (A + 1) - 2) ^ (1 / 4 : ℝ)) ^ 3 = (A * (A + 1) - 2) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpoly.le]
    norm_num
  rw [ha, confinedRadius_apply, mul_pow, hsqrt3, hrpow3]
  field_simp [hω.ne']

/-- Choosing `a = confinedRadius ω₀ A`, `B = shiftedRosenMorseB ω₀ a b`, and
`cBar = shiftedConfinedCBar ω₀ a b` reduces the PCT effective potential from
`rosenMorseIIPotential A B` to `shiftedHarmonicPotential ω₀ b` on `(-a, a)`. -/
theorem pctEffectivePotential_shifted_harmonic {ω₀ A a b x : ℝ} (hω : 0 < ω₀) (hA : 1 < A)
    (ha : a = confinedRadius ω₀ A) (hx : x ∈ Ioo (-a) a) :
    pctEffectivePotential (confinedMass a)
        (rosenMorseIIPotential A (shiftedRosenMorseB ω₀ a b))
        (confinedCoord a) (1 / a) (shiftedConfinedCBar ω₀ a b) x =
      shiftedHarmonicPotential ω₀ b x := by
  have ha_pos : 0 < a := ha ▸ confinedRadius_pos hω hA
  have h0 := pctEffectivePotential_confined_harmonic hω hA ha hx
  have htanh : Real.tanh (confinedCoord a x) = x / a := by
    rw [confinedCoord_apply]
    exact Real.tanh_artanh (div_mem_Ioo_of_mem_Ioo ha_pos hx)
  rw [pctEffectivePotential_apply, rosenMorseIIPotential_apply, confinedCBar_apply,
    confinedHarmonicPotential_apply, mul_zero, zero_mul, add_zero] at h0
  rw [pctEffectivePotential_apply, rosenMorseIIPotential_apply, shiftedConfinedCBar_apply,
    shiftedRosenMorseB_apply, htanh, shiftedHarmonicPotential_apply]
  have hdiff :
      (1 / a) ^ 2 *
          (-A * (A + 1) * (Real.cosh (confinedCoord a x))⁻¹ ^ 2 +
            2 * (-(1 / 2 : ℝ) * ω₀ * a ^ 3 * b) * (x / a)) +
        deriv (deriv (confinedMass a)) x / (4 * (confinedMass a x) ^ 2) -
        7 * (deriv (confinedMass a) x) ^ 2 / (16 * (confinedMass a x) ^ 3) +
        ((1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 2 + 1 / a ^ 2 + b ^ 2) =
      ((1 / a) ^ 2 * (-A * (A + 1) * (Real.cosh (confinedCoord a x))⁻¹ ^ 2) +
        deriv (deriv (confinedMass a)) x / (4 * (confinedMass a x) ^ 2) -
        7 * (deriv (confinedMass a) x) ^ 2 / (16 * (confinedMass a x) ^ 3) +
        ((1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 2 + 1 / a ^ 2)) +
        ((1 / a) ^ 2 * (2 * (-(1 / 2 : ℝ) * ω₀ * a ^ 3 * b) * (x / a)) + b ^ 2) := by
    ring
  rw [hdiff, h0]
  field_simp [hω.ne', ha_pos.ne']
  ring

/-- The boundary-vanishing bound `n < A - (1 + √(1 + 2 * ω₀ * a^3 * |b|)) / 2` implies both
the `L²` normalizability bound `n < A - √|B|` and strict positivity of the boundary exponents
`(A - n - 1 ∓ ω₀ * a^3 * b / (2 * (A - n)))`. -/
theorem shiftedHarmonic_norm_bound_of_boundary_bound {ω₀ a A b : ℝ} {n : ℕ}
    (hω : 0 < ω₀) (ha : 0 < a)
    (hn : (n : ℝ) < A - (1 + Real.sqrt (1 + 2 * ω₀ * a ^ 3 * |b|)) / 2) :
    (n : ℝ) < A - Real.sqrt |shiftedRosenMorseB ω₀ a b| ∧
      0 < A - (n : ℝ) - 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))) ∧
      0 < A - (n : ℝ) - 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))) := by
  set S : ℝ := Real.sqrt (1 + 2 * ω₀ * a ^ 3 * |b|)
  have h1S : 1 ≤ S := by
    have hnonneg : 0 ≤ 2 * ω₀ * a ^ 3 * |b| := by positivity
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hAn_gt : 1 < A - (n : ℝ) := by linarith
  have hAn_pos : 0 < A - (n : ℝ) := by linarith
  have hS_lt : S < 2 * (A - (n : ℝ)) - 1 := by linarith
  have hsq : S ^ 2 < (2 * (A - (n : ℝ)) - 1) ^ 2 :=
    pow_lt_pow_left₀ hS_lt (Real.sqrt_nonneg _) two_ne_zero
  have hS2 : S ^ 2 = 1 + 2 * ω₀ * a ^ 3 * |b| := Real.sq_sqrt (by positivity)
  rw [hS2] at hsq
  have hprod : ω₀ * a ^ 3 * |b| < 2 * (A - (n : ℝ)) * (A - (n : ℝ) - 1) := by nlinarith
  have hB_abs : |shiftedRosenMorseB ω₀ a b| = (1 / 2 : ℝ) * (ω₀ * a ^ 3 * |b|) := by
    rw [shiftedRosenMorseB_apply, show -(1 / 2 : ℝ) * ω₀ * a ^ 3 * b =
        -(1 / 2 : ℝ) * (ω₀ * a ^ 3) * b by ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (by positivity)]
    ring
  have hB_sq : |shiftedRosenMorseB ω₀ a b| < (A - (n : ℝ)) ^ 2 := by
    rw [hB_abs]
    nlinarith
  have hnorm_bd : (n : ℝ) < A - Real.sqrt |shiftedRosenMorseB ω₀ a b| := by
    have hs : Real.sqrt |shiftedRosenMorseB ω₀ a b| < A - (n : ℝ) :=
      (Real.sqrt_lt' hAn_pos).mpr hB_sq
    linarith
  have hdiv_abs : ω₀ * a ^ 3 * |b| / (2 * (A - (n : ℝ))) < A - (n : ℝ) - 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hle_pos : ω₀ * a ^ 3 * b ≤ ω₀ * a ^ 3 * |b| :=
    mul_le_mul_of_nonneg_left (le_abs_self b) (by positivity)
  have hle_neg : -(ω₀ * a ^ 3 * |b|) ≤ ω₀ * a ^ 3 * b := by
    have h := neg_abs_le b
    nlinarith [show 0 < ω₀ * a ^ 3 by positivity]
  have hdiv_pos : ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))) < A - (n : ℝ) - 1 := by
    have h1 : ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))) ≤
        ω₀ * a ^ 3 * |b| / (2 * (A - (n : ℝ))) :=
      div_le_div_of_nonneg_right hle_pos (by positivity)
    linarith
  have hdiv_neg : -(A - (n : ℝ) - 1) < ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))) := by
    have h1 : -(ω₀ * a ^ 3 * |b| / (2 * (A - (n : ℝ)))) ≤
        ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hle_neg (by positivity)
    linarith
  exact ⟨hnorm_bd, by linarith, by linarith⟩

/-- Equivalence between the shift-parameter threshold `√(1 + 2 * ω₀ * a^3 * |b|) < 2 * A - 1`
and the explicit upper bound on `|b|` when `a = confinedRadius ω₀ A`. -/
theorem shiftedHarmonic_boundary_condition_iff {ω₀ A a b : ℝ} (hω : 0 < ω₀) (hA : 1 < A)
    (ha : a = confinedRadius ω₀ A) :
    Real.sqrt (1 + 2 * ω₀ * a ^ 3 * |b|) < 2 * A - 1 ↔
      |b| < Real.sqrt (ω₀ / 2) * (A * (A - 1)) / (A * (A + 1) - 2) ^ (3 / 4 : ℝ) := by
  have ha_pos : 0 < a := ha ▸ confinedRadius_pos hω hA
  have hpoly : 0 < A * (A + 1) - 2 := by nlinarith
  have hA2 : 0 < 2 * A - 1 := by linarith
  have hcoeff : 0 < (Real.sqrt (ω₀ / 2))⁻¹ * (A * (A + 1) - 2) ^ (3 / 4 : ℝ) := by positivity
  rw [Real.sqrt_lt' hA2, mul_assoc 2 ω₀ (a ^ 3), omega_mul_radius_cube hω hA ha]
  calc
    1 + 2 * (2 * (Real.sqrt (ω₀ / 2))⁻¹ * (A * (A + 1) - 2) ^ (3 / 4 : ℝ)) * |b| <
        (2 * A - 1) ^ 2 ↔
      ((Real.sqrt (ω₀ / 2))⁻¹ * (A * (A + 1) - 2) ^ (3 / 4 : ℝ)) * |b| < A * (A - 1) := by
        constructor <;> intro h <;> linarith
    _ ↔ |b| < (A * (A - 1)) /
        ((Real.sqrt (ω₀ / 2))⁻¹ * (A * (A + 1) - 2) ^ (3 / 4 : ℝ)) :=
      (lt_div_iff₀' hcoeff).symm
    _ ↔ |b| < Real.sqrt (ω₀ / 2) * (A * (A - 1)) / (A * (A + 1) - 2) ^ (3 / 4 : ℝ) := by
      have hdiv :
          (A * (A - 1)) / ((Real.sqrt (ω₀ / 2))⁻¹ * (A * (A + 1) - 2) ^ (3 / 4 : ℝ)) =
            Real.sqrt (ω₀ / 2) * (A * (A - 1)) / (A * (A + 1) - 2) ^ (3 / 4 : ℝ) := by
        have hs_ne : Real.sqrt (ω₀ / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hd_ne : (A * (A + 1) - 2) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpoly _).ne'
        field_simp [hs_ne, hd_ne]
      rw [hdiv]

/-- Existence of at least one bound-state index `n < A - (1 + √(1 + 2 * ω₀ * a^3 * |b|)) / 2`
is equivalent to `√(1 + 2 * ω₀ * a^3 * |b|) < 2 * A - 1`. -/
theorem shiftedHarmonic_boundary_nonempty_iff (ω₀ a A b : ℝ) :
    Real.sqrt (1 + 2 * ω₀ * a ^ 3 * |b|) < 2 * A - 1 ↔
      ∃ n : ℕ, (n : ℝ) < A - (1 + Real.sqrt (1 + 2 * ω₀ * a ^ 3 * |b|)) / 2 := by
  constructor
  · intro h
    refine ⟨0, ?_⟩
    simp only [Nat.cast_zero]
    linarith
  · rintro ⟨n, hn⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Equivalence between the Rosen–Morse II normalizability threshold `|B| < A^2` (for
`B = shiftedRosenMorseB ω₀ a b`) and the explicit upper bound on `|b|`. -/
theorem shiftedHarmonic_norm_condition_iff {ω₀ A a b : ℝ} (hω : 0 < ω₀) (hA : 1 < A)
    (ha : a = confinedRadius ω₀ A) :
    |shiftedRosenMorseB ω₀ a b| < A ^ 2 ↔
      |b| < Real.sqrt (ω₀ / 2) * A ^ 2 / (A * (A + 1) - 2) ^ (3 / 4 : ℝ) := by
  have hpoly : 0 < A * (A + 1) - 2 := by nlinarith
  have hcoeff : 0 < (Real.sqrt (ω₀ / 2))⁻¹ * (A * (A + 1) - 2) ^ (3 / 4 : ℝ) := by positivity
  have hB : |shiftedRosenMorseB ω₀ a b| =
      ((Real.sqrt (ω₀ / 2))⁻¹ * (A * (A + 1) - 2) ^ (3 / 4 : ℝ)) * |b| := by
    rw [shiftedRosenMorseB_apply, show -(1 / 2 : ℝ) * ω₀ * a ^ 3 * b =
        -(1 / 2 : ℝ) * (ω₀ * a ^ 3) * b by ring,
      abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (mul_pos hω (pow_pos (ha ▸ confinedRadius_pos hω hA) 3)),
      omega_mul_radius_cube hω hA ha]
    ring
  rw [hB, ← lt_div_iff₀' hcoeff]
  have hdiv :
      A ^ 2 / ((Real.sqrt (ω₀ / 2))⁻¹ * (A * (A + 1) - 2) ^ (3 / 4 : ℝ)) =
        Real.sqrt (ω₀ / 2) * A ^ 2 / (A * (A + 1) - 2) ^ (3 / 4 : ℝ) := by
    have hs_ne : Real.sqrt (ω₀ / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hd_ne : (A * (A + 1) - 2) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpoly _).ne'
    field_simp [hs_ne, hd_ne]
  rw [hdiv]

/-! ### 3. Wavefunctions, Energies, Regularity, and Schrödinger Equation -/

/-- The PCT transform of `rosenMorseIIWavefunction A (shiftedRosenMorseB ω₀ a b) n` with
prefactor `1 / √a` equals `shiftedHarmonicWavefunction a A ω₀ b n` on `(-a, a)`. -/
theorem pctWavefunction_shifted_eq {a A ω₀ b : ℝ} {n : ℕ} {x : ℝ}
    (ha : 0 < a) (hn : (n : ℝ) < A) (hx : x ∈ Ioo (-a) a) :
    pctWavefunction (confinedMass a) (confinedCoord a) (1 / Real.sqrt a)
        (rosenMorseIIWavefunction A (shiftedRosenMorseB ω₀ a b) n) x =
      shiftedHarmonicWavefunction a A ω₀ b n x := by
  have hxdiv : x / a ∈ Ioo (-1 : ℝ) 1 := div_mem_Ioo_of_mem_Ioo ha hx
  have hm : 0 < 1 - x / a := one_sub_div_pos ha hx
  have hp : 0 < 1 + x / a := one_add_div_pos ha hx
  have hAne : A - (n : ℝ) ≠ 0 := (sub_pos.mpr hn).ne'
  have htanh : Real.tanh (Real.artanh (x / a)) = x / a := Real.tanh_artanh hxdiv
  have hnorm : (1 / Real.sqrt a) * rosenMorseIINorm A (shiftedRosenMorseB ω₀ a b) n =
      shiftedHarmonicNorm a A ω₀ b n := by
    rw [rosenMorseIINorm_apply, shiftedHarmonicNorm_apply, shiftedRosenMorseB_apply]
    have hB2 : (-(1 / 2 : ℝ) * ω₀ * a ^ 3 * b) ^ 2 / (A - (n : ℝ)) ^ 2 =
        ω₀ ^ 2 * a ^ 6 * b ^ 2 / (4 * (A - (n : ℝ)) ^ 2) := by
      field_simp [hAne]
      ring
    have hB1 : -(1 / 2 : ℝ) * ω₀ * a ^ 3 * b / (A - (n : ℝ)) =
        -(ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) := by
      field_simp [hAne]
    rw [hB2, hB1, ← sub_eq_add_neg, sub_neg_eq_add]
    have hsqrt_inv : 1 / Real.sqrt a = Real.sqrt a⁻¹ := by rw [one_div, Real.sqrt_inv]
    rw [← mul_assoc, mul_comm (1 / Real.sqrt a), mul_assoc, hsqrt_inv,
      ← Real.sqrt_mul (inv_nonneg.mpr ha.le)]
    congr 2
    rw [mul_comm a⁻¹ _, ← div_eq_mul_inv, div_div]
    congr 1
    ring
  have hM_rpow : (confinedMass a x) ^ (1 / 4 : ℝ) =
      (1 - x / a) ^ (-(1 / 2 : ℝ)) * (1 + x / a) ^ (-(1 / 2 : ℝ)) := by
    rw [confinedMass_eq_inv_sq,
      show 1 - x ^ 2 / a ^ 2 = (1 - x / a) * (1 + x / a) by ring,
      Real.inv_rpow (sq_nonneg _),
      ← Real.rpow_natCast ((1 - x / a) * (1 + x / a)) 2,
      ← Real.rpow_mul (mul_pos hm hp).le,
      ← Real.rpow_neg (mul_pos hm hp).le,
      Real.mul_rpow hm.le hp.le]
    norm_num
  have hm_pow :
      (1 - x / a) ^ (-(1 / 2 : ℝ)) *
          (1 - x / a) ^ ((A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) =
        (1 - x / a) ^ ((A - (n : ℝ) - 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) := by
    rw [← Real.rpow_add hm]
    congr 1
    ring
  have hp_pow :
      (1 + x / a) ^ (-(1 / 2 : ℝ)) *
          (1 + x / a) ^ ((A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) =
        (1 + x / a) ^ ((A - (n : ℝ) - 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have hB1 : shiftedRosenMorseB ω₀ a b / (A - (n : ℝ)) =
      -(ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) := by
    rw [shiftedRosenMorseB_apply]
    field_simp [hAne]
  rw [pctWavefunction_apply, confinedCoord_apply, rosenMorseIIWavefunction_apply, htanh,
    shiftedHarmonicWavefunction_apply, ← hnorm, hB1, ← sub_eq_add_neg, sub_neg_eq_add]
  calc
    1 / Real.sqrt a * (confinedMass a x) ^ (1 / 4 : ℝ) *
        (rosenMorseIINorm A (shiftedRosenMorseB ω₀ a b) n *
          (1 - x / a) ^ ((A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) *
          (1 + x / a) ^ ((A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) *
          (jacobiPoly ℝ
            (A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))))
            (A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) n).eval (x / a)) =
      (1 / Real.sqrt a * rosenMorseIINorm A (shiftedRosenMorseB ω₀ a b) n) *
        ((confinedMass a x) ^ (1 / 4 : ℝ) *
          (1 - x / a) ^ ((A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2) *
          (1 + x / a) ^ ((A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2)) *
        (jacobiPoly ℝ
          (A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))))
          (A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) n).eval (x / a) := by ring
    _ = (1 / Real.sqrt a * rosenMorseIINorm A (shiftedRosenMorseB ω₀ a b) n) *
        (((1 - x / a) ^ (-(1 / 2 : ℝ)) *
          (1 - x / a) ^ ((A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2)) *
        ((1 + x / a) ^ (-(1 / 2 : ℝ)) *
          (1 + x / a) ^ ((A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2))) *
        (jacobiPoly ℝ
          (A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))))
          (A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) n).eval (x / a) := by
      rw [hM_rpow]
      ring
    _ = _ := by
      rw [hm_pow, hp_pow]
      ring

/-- Algebraic identity `shiftedHarmonicF ω₀ a n = (A - n)^2` when `a = confinedRadius ω₀ A`. -/
theorem shiftedHarmonicF_eq_sq {ω₀ A a : ℝ} (hω : 0 < ω₀) (hA : 1 < A)
    (ha : a = confinedRadius ω₀ A) (n : ℕ) :
    shiftedHarmonicF ω₀ a n = (A - (n : ℝ)) ^ 2 := by
  have h4 : a ^ 4 = 4 / ω₀ ^ 2 * (A * (A + 1) - 2) := ha ▸ confinedRadius_pow_four hω hA
  have hinv := confinedRadius_inv_eq hω hA ha
  have hsq : ω₀ * a ^ 2 * Real.sqrt (1 + (3 / (ω₀ * a ^ 2)) ^ 2) = 2 * (A + 1 / 2) := by
    linarith
  have hpoly : (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 4 = A * (A + 1) - 2 := by
    field_simp [hω.ne'] at h4 ⊢
    linarith
  rw [shiftedHarmonicF_apply, hsq, hpoly]
  ring

/-- Exact equality between the PCT energy `pctEnergy (1 / a) (shiftedConfinedCBar ω₀ a b) ...`
and `shiftedHarmonicEnergy ω₀ a b n` when `a = confinedRadius ω₀ A` and `(n : ℝ) ≠ A`. -/
theorem pctEnergy_shifted_eq {ω₀ A a b : ℝ} {n : ℕ} (hω : 0 < ω₀) (hA : 1 < A)
    (ha : a = confinedRadius ω₀ A) (hn : (n : ℝ) ≠ A) :
    pctEnergy (1 / a) (shiftedConfinedCBar ω₀ a b)
        (rosenMorseIIEnergy A (shiftedRosenMorseB ω₀ a b) n) =
      shiftedHarmonicEnergy ω₀ a b n := by
  have ha_pos : 0 < a := ha ▸ confinedRadius_pos hω hA
  have hAne : A - (n : ℝ) ≠ 0 := sub_ne_zero.mpr hn.symm
  have hF : shiftedHarmonicF ω₀ a n = (A - (n : ℝ)) ^ 2 := shiftedHarmonicF_eq_sq hω hA ha n
  have hE0 := confinedHarmonicEnergy_eq_sub hω hA ha (n := n)
  rw [pctEnergy_apply, shiftedConfinedCBar_apply, rosenMorseIIEnergy_apply,
    shiftedRosenMorseB_apply, shiftedHarmonicEnergy_apply, shiftedHarmonicG_apply, hF, hE0]
  field_simp [ha_pos.ne', hAne]
  ring

/-- `C²` regularity of `shiftedHarmonicWavefunction a A ω₀ b n` at every `x ∈ (-a, a)`. -/
theorem shiftedHarmonicWavefunction_contDiffAt {a A ω₀ b : ℝ} {n : ℕ} {x : ℝ}
    (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    ContDiffAt ℝ 2 (shiftedHarmonicWavefunction a A ω₀ b n) x := by
  rw [shiftedHarmonicWavefunction_def]
  have hm : 0 < 1 - x / a := one_sub_div_pos ha hx
  have hp : 0 < 1 + x / a := one_add_div_pos ha hx
  set α : ℝ := A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))
  set β : ℝ := A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))
  have hwt1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ (1 - t / a) ^ ((α - 1) / 2)) x :=
    (contDiffAt_const.sub (contDiffAt_id.div_const a)).rpow_const_of_ne hm.ne'
  have hwt2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ (1 + t / a) ^ ((β - 1) / 2)) x :=
    (contDiffAt_const.add (contDiffAt_id.div_const a)).rpow_const_of_ne hp.ne'
  have hpoly : ContDiffAt ℝ 2 (fun t : ℝ ↦ (jacobiPoly ℝ α β n).eval (t / a)) x := by
    have heq : (fun t : ℝ ↦ (jacobiPoly ℝ α β n).eval (t / a)) =
        fun t : ℝ ↦ aeval (t / a) (jacobiPoly ℝ α β n) := by
      ext t
      simp [aeval_def]
    rw [heq]
    exact ((jacobiPoly ℝ α β n).contDiff_aeval (n := (2 : ℕ∞ω))).contDiffAt.comp x
      (contDiffAt_id.div_const a)
  have hα : (α - 1) / 2 = (A - (n : ℝ) - 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2 := by
    dsimp [α]; ring
  have hβ : (β - 1) / 2 = (A - (n : ℝ) - 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2 := by
    dsimp [β]; ring
  rw [← hα, ← hβ]
  exact ((contDiffAt_const.mul hwt1).mul hwt2).mul hpoly

/-- The confined shifted harmonic oscillator wavefunction `shiftedHarmonicWavefunction a A ω₀ b n`
satisfies the PDM Schrödinger equation on `(-a, a)` with eigenvalue
`shiftedHarmonicEnergy ω₀ a b n`. -/
theorem shiftedHarmonicWavefunction_schrodinger {ω₀ A a b : ℝ} {n : ℕ} {x : ℝ}
    (hω : 0 < ω₀) (hA : 1 < A) (ha : a = confinedRadius ω₀ A)
    (hn : (n : ℝ) < A - Real.sqrt |shiftedRosenMorseB ω₀ a b|) (hx : x ∈ Ioo (-a) a) :
    pdmSchrodingerOp (confinedMass a) (shiftedHarmonicPotential ω₀ b)
        (shiftedHarmonicWavefunction a A ω₀ b n) x =
      shiftedHarmonicEnergy ω₀ a b n * shiftedHarmonicWavefunction a A ω₀ b n x := by
  have ha_pos : 0 < a := ha ▸ confinedRadius_pos hω hA
  have hnA : (n : ℝ) < A := lt_of_lt_of_le hn (sub_le_self _ (Real.sqrt_nonneg _))
  have hwf_ev :
      shiftedHarmonicWavefunction a A ω₀ b n =ᶠ[𝓝 x]
        pctWavefunction (confinedMass a) (confinedCoord a) (1 / Real.sqrt a)
          (rosenMorseIIWavefunction A (shiftedRosenMorseB ω₀ a b) n) :=
    (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ (pctWavefunction_shifted_eq ha_pos hnA ht).symm
  have hdu_ev : ∀ᶠ t in 𝓝 x, deriv (confinedCoord a) t = (1 / a) * Real.sqrt (confinedMass a t) :=
    (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ (hasDerivAt_confinedCoord ha_pos ht).deriv
  have hcongr := pdmSchrodingerOp_congr (M₁ := confinedMass a) (M₂ := confinedMass a)
    EventuallyEq.rfl (pctEffectivePotential_shifted_harmonic (b := b) hω hA ha hx).symm hwf_ev
  have hpct := pdmSchrodingerOp_pct_eigenvalue
    (U := rosenMorseIIPotential A (shiftedRosenMorseB ω₀ a b)) (aBar := 1 / a)
    (cBar := shiftedConfinedCBar ω₀ a b) (c := 1 / Real.sqrt a)
    (eps := rosenMorseIIEnergy A (shiftedRosenMorseB ω₀ a b) n)
    (confinedMass_pos ha_pos hx) (confinedMass_contDiffAt ha_pos hx)
    (contDiffAt_confinedCoord ha_pos hx) hdu_ev
    ((rosenMorseIIWavefunction_contDiff A (shiftedRosenMorseB ω₀ a b) n).contDiffAt)
    (rosenMorseIIWavefunction_schrodinger hnA.ne _)
  rw [hcongr, hpct, pctEnergy_shifted_eq hω hA ha hnA.ne,
    pctWavefunction_shifted_eq ha_pos hnA hx]

/-- Boundary-bound corollary of `shiftedHarmonicWavefunction_schrodinger`. -/
theorem shiftedHarmonicWavefunction_schrodinger_boundary {ω₀ A a b : ℝ} {n : ℕ} {x : ℝ}
    (hω : 0 < ω₀) (hA : 1 < A) (ha : a = confinedRadius ω₀ A)
    (hn : (n : ℝ) < A - (1 + Real.sqrt (1 + 2 * ω₀ * a ^ 3 * |b|)) / 2)
    (hx : x ∈ Ioo (-a) a) :
    pdmSchrodingerOp (confinedMass a) (shiftedHarmonicPotential ω₀ b)
        (shiftedHarmonicWavefunction a A ω₀ b n) x =
      shiftedHarmonicEnergy ω₀ a b n * shiftedHarmonicWavefunction a A ω₀ b n x :=
  shiftedHarmonicWavefunction_schrodinger hω hA ha
    (shiftedHarmonic_norm_bound_of_boundary_bound hω (ha ▸ confinedRadius_pos hω hA) hn).1 hx

/-- Exact `L²((-a, a))` integrability and unit normalization of
`shiftedHarmonicWavefunction a A ω₀ b n` under `(n : ℝ) < A - √|shiftedRosenMorseB ω₀ a b|`. -/
theorem shiftedHarmonicWavefunction_norm_sq {a A ω₀ b : ℝ} {n : ℕ}
    (ha : 0 < a) (hn : (n : ℝ) < A - Real.sqrt |shiftedRosenMorseB ω₀ a b|) :
    IntegrableOn (fun x ↦ (shiftedHarmonicWavefunction a A ω₀ b n x) ^ 2) (Ioo (-a) a) ∧
      ∫ x in Ioo (-a) a, (shiftedHarmonicWavefunction a A ω₀ b n x) ^ 2 = 1 := by
  have haBar : 0 < 1 / a := one_div_pos.mpr ha
  have hnA : (n : ℝ) < A := lt_of_lt_of_le hn (sub_le_self _ (Real.sqrt_nonneg _))
  have hsqrt : Real.sqrt (1 / a) = 1 / Real.sqrt a := by rw [one_div, Real.sqrt_inv, one_div]
  have hM : ∀ x ∈ Ioo (-a) a, 0 < confinedMass a x := fun _ hx ↦ confinedMass_pos ha hx
  have hu : ∀ x ∈ Ioo (-a) a,
      HasDerivAt (confinedCoord a) ((1 / a) * Real.sqrt (confinedMass a x)) x :=
    fun _ hx ↦ hasDerivAt_confinedCoord ha hx
  have hwf_eq : ∀ x ∈ Ioo (-a) a,
      (pctWavefunction (confinedMass a) (confinedCoord a) (Real.sqrt (1 / a))
          (rosenMorseIIWavefunction A (shiftedRosenMorseB ω₀ a b) n) x) ^ 2 =
        (shiftedHarmonicWavefunction a A ω₀ b n x) ^ 2 := fun x hx ↦ by
    rw [hsqrt, pctWavefunction_shifted_eq ha hnA hx]
  have hrm := rosenMorseIIWavefunction_norm_sq hn
  have hint_pct :
      IntegrableOn
        (fun x ↦ (pctWavefunction (confinedMass a) (confinedCoord a) (Real.sqrt (1 / a))
          (rosenMorseIIWavefunction A (shiftedRosenMorseB ω₀ a b) n) x) ^ 2)
        (Ioo (-a) a) := by
    rw [integrableOn_pctWavefunction_norm_sq_Ioo_iff haBar hM hu, confinedCoord_image ha,
      integrableOn_univ]
    exact hrm.1
  refine ⟨hint_pct.congr_fun hwf_eq measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo hwf_eq,
    integral_pctWavefunction_norm_sq_Ioo haBar hM hu, confinedCoord_image ha, setIntegral_univ]
  exact hrm.2

/-- Interval-integral form of `L²((-a, a))` normalization for `shiftedHarmonicWavefunction`. -/
theorem shiftedHarmonicWavefunction_intervalIntegral_norm_sq {a A ω₀ b : ℝ} {n : ℕ}
    (ha : 0 < a) (hn : (n : ℝ) < A - Real.sqrt |shiftedRosenMorseB ω₀ a b|) :
    IntervalIntegrable (fun x ↦ (shiftedHarmonicWavefunction a A ω₀ b n x) ^ 2) volume (-a) a ∧
      ∫ x in (-a)..a, (shiftedHarmonicWavefunction a A ω₀ b n x) ^ 2 = 1 := by
  have hnorm := shiftedHarmonicWavefunction_norm_sq (ω₀ := ω₀) (b := b) ha hn
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr hnorm.1,
    by rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
       exact hnorm.2⟩

/-- Boundary-bound corollary of `shiftedHarmonicWavefunction_norm_sq`. -/
theorem shiftedHarmonicWavefunction_norm_sq_boundary {a A ω₀ b : ℝ} {n : ℕ}
    (hω : 0 < ω₀) (ha : 0 < a)
    (hn : (n : ℝ) < A - (1 + Real.sqrt (1 + 2 * ω₀ * a ^ 3 * |b|)) / 2) :
    IntegrableOn (fun x ↦ (shiftedHarmonicWavefunction a A ω₀ b n x) ^ 2) (Ioo (-a) a) ∧
      ∫ x in Ioo (-a) a, (shiftedHarmonicWavefunction a A ω₀ b n x) ^ 2 = 1 :=
  shiftedHarmonicWavefunction_norm_sq ha
    (shiftedHarmonic_norm_bound_of_boundary_bound hω ha hn).1

/-- Boundary-bound corollary of `shiftedHarmonicWavefunction_intervalIntegral_norm_sq`. -/
theorem shiftedHarmonicWavefunction_intervalIntegral_norm_sq_boundary {a A ω₀ b : ℝ} {n : ℕ}
    (hω : 0 < ω₀) (ha : 0 < a)
    (hn : (n : ℝ) < A - (1 + Real.sqrt (1 + 2 * ω₀ * a ^ 3 * |b|)) / 2) :
    IntervalIntegrable (fun x ↦ (shiftedHarmonicWavefunction a A ω₀ b n x) ^ 2) volume (-a) a ∧
      ∫ x in (-a)..a, (shiftedHarmonicWavefunction a A ω₀ b n x) ^ 2 = 1 :=
  shiftedHarmonicWavefunction_intervalIntegral_norm_sq ha
    (shiftedHarmonic_norm_bound_of_boundary_bound hω ha hn).1

/-! ### 4. Boundary Vanishing, `b = 0` Reductions, and Non-Vacuity Witness -/

/-- Right-endpoint vanishing `lim_{x → a⁻} ψ_n(x) = 0` under the boundary-vanishing bound
`(n : ℝ) < A - (1 + √(1 + 2 * ω₀ * a^3 * |b|)) / 2`. -/
theorem tendsto_shiftedHarmonicWavefunction_right_zero {ω₀ a A b : ℝ} {n : ℕ}
    (hω : 0 < ω₀) (ha : 0 < a)
    (hn : (n : ℝ) < A - (1 + Real.sqrt (1 + 2 * ω₀ * a ^ 3 * |b|)) / 2) :
    Tendsto (shiftedHarmonicWavefunction a A ω₀ b n) (𝓝[<] a) (𝓝 0) := by
  have hp1 : 0 < (A - (n : ℝ) - 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2 :=
    half_pos (shiftedHarmonic_norm_bound_of_boundary_bound hω ha hn).2.1
  rw [shiftedHarmonicWavefunction_def]
  have hsub : Tendsto (fun x : ℝ ↦ 1 - x / a) (𝓝 a) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ 1 - x / a) :=
      continuous_const.sub (continuous_id.div_const a)
    have hval : 1 - a / a = 0 := by rw [div_self ha.ne', sub_self]
    simpa only [hval] using hcont.tendsto a
  have hpow1 :
      Tendsto
        (fun x : ℝ ↦ (1 - x / a) ^ ((A - (n : ℝ) - 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2))
        (𝓝 a) (𝓝 0) := by
    have hr := ((Real.continuous_rpow_const hp1.le).tendsto 0).comp hsub
    simpa only [Function.comp_def, Real.zero_rpow hp1.ne'] using hr
  have hpow2 :
      Tendsto
        (fun x : ℝ ↦ (1 + x / a) ^ ((A - (n : ℝ) - 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2))
        (𝓝 a)
        (𝓝 ((1 + a / a) ^ ((A - (n : ℝ) - 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2))) :=
    (Real.continuous_rpow_const (half_pos
      (shiftedHarmonic_norm_bound_of_boundary_bound hω ha hn).2.2).le).comp
      (continuous_const.add (continuous_id.div_const a)) |>.tendsto a
  have hpoly :
      Tendsto
        (fun x : ℝ ↦
          (jacobiPoly ℝ
            (A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))))
            (A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) n).eval (x / a))
        (𝓝 a)
        (𝓝 ((jacobiPoly ℝ
          (A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))))
          (A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) n).eval (a / a))) :=
    ((Polynomial.continuous _).comp (continuous_id.div_const a)).tendsto a
  have hprod :=
    ((tendsto_const_nhds (x := shiftedHarmonicNorm a A ω₀ b n)).mul hpow1).mul hpow2
  have htot := (hprod.mul hpoly).mono_left (nhdsWithin_le_nhds (s := Iio a))
  simpa only [mul_zero, zero_mul] using htot

/-- Left-endpoint vanishing `lim_{x → (-a)⁺} ψ_n(x) = 0` under the boundary-vanishing bound
`(n : ℝ) < A - (1 + √(1 + 2 * ω₀ * a^3 * |b|)) / 2`. -/
theorem tendsto_shiftedHarmonicWavefunction_left_zero {ω₀ a A b : ℝ} {n : ℕ}
    (hω : 0 < ω₀) (ha : 0 < a)
    (hn : (n : ℝ) < A - (1 + Real.sqrt (1 + 2 * ω₀ * a ^ 3 * |b|)) / 2) :
    Tendsto (shiftedHarmonicWavefunction a A ω₀ b n) (𝓝[>] (-a)) (𝓝 0) := by
  have hp2 : 0 < (A - (n : ℝ) - 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2 :=
    half_pos (shiftedHarmonic_norm_bound_of_boundary_bound hω ha hn).2.2
  rw [shiftedHarmonicWavefunction_def]
  have hadd : Tendsto (fun x : ℝ ↦ 1 + x / a) (𝓝 (-a)) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ 1 + x / a) :=
      continuous_const.add (continuous_id.div_const a)
    have hval : 1 + (-a) / a = 0 := by rw [neg_div, div_self ha.ne', add_neg_cancel]
    simpa only [hval] using hcont.tendsto (-a)
  have hpow1 :
      Tendsto
        (fun x : ℝ ↦ (1 - x / a) ^ ((A - (n : ℝ) - 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2))
        (𝓝 (-a))
        (𝓝 ((1 - (-a) / a) ^ ((A - (n : ℝ) - 1 - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2))) :=
    (Real.continuous_rpow_const (half_pos
      (shiftedHarmonic_norm_bound_of_boundary_bound hω ha hn).2.1).le).comp
      (continuous_const.sub (continuous_id.div_const a)) |>.tendsto (-a)
  have hpow2 :
      Tendsto
        (fun x : ℝ ↦ (1 + x / a) ^ ((A - (n : ℝ) - 1 + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) / 2))
        (𝓝 (-a)) (𝓝 0) := by
    have hr := ((Real.continuous_rpow_const hp2.le).tendsto 0).comp hadd
    simpa only [Function.comp_def, Real.zero_rpow hp2.ne'] using hr
  have hpoly :
      Tendsto
        (fun x : ℝ ↦
          (jacobiPoly ℝ
            (A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))))
            (A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) n).eval (x / a))
        (𝓝 (-a))
        (𝓝 ((jacobiPoly ℝ
          (A - (n : ℝ) - ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ))))
          (A - (n : ℝ) + ω₀ * a ^ 3 * b / (2 * (A - (n : ℝ)))) n).eval ((-a) / a))) :=
    ((Polynomial.continuous _).comp (continuous_id.div_const a)).tendsto (-a)
  have hprod :=
    ((tendsto_const_nhds (x := shiftedHarmonicNorm a A ω₀ b n)).mul hpow1).mul hpow2
  have htot := (hprod.mul hpoly).mono_left (nhdsWithin_le_nhds (s := Ioi (-a)))
  simpa only [mul_zero, zero_mul] using htot

/-- Reduction of `shiftedConfinedCBar` at `b = 0` to `confinedCBar`. -/
theorem shiftedConfinedCBar_zero (ω₀ a : ℝ) :
    shiftedConfinedCBar ω₀ a 0 = confinedCBar ω₀ a := by
  simp

/-- Reduction of `shiftedRosenMorseB` at `b = 0` to `0`. -/
theorem shiftedRosenMorseB_zero (ω₀ a : ℝ) :
    shiftedRosenMorseB ω₀ a 0 = 0 := by
  simp

/-- Reduction of `shiftedHarmonicPotential` at `b = 0` to `confinedHarmonicPotential`. -/
theorem shiftedHarmonicPotential_zero (ω₀ x : ℝ) :
    shiftedHarmonicPotential ω₀ 0 x = confinedHarmonicPotential ω₀ x := by
  simp

/-- Reduction of `shiftedHarmonicEnergy` at `b = 0` to `confinedHarmonicEnergy`. -/
theorem shiftedHarmonicEnergy_zero (ω₀ a : ℝ) (n : ℕ) :
    shiftedHarmonicEnergy ω₀ a 0 n = confinedHarmonicEnergy ω₀ a n := by
  simp

/-- Reduction of `shiftedHarmonicWavefunction` at `b = 0` to `confinedHarmonicWavefunction` on
`(-a, a)` for `(n : ℝ) < A`. -/
theorem shiftedHarmonicWavefunction_zero_eq {a A ω₀ : ℝ} {n : ℕ} {x : ℝ}
    (ha : 0 < a) (hn : (n : ℝ) < A) (hx : x ∈ Ioo (-a) a) :
    shiftedHarmonicWavefunction a A ω₀ 0 n x = confinedHarmonicWavefunction a A n x := by
  rw [← pctWavefunction_shifted_eq (ω₀ := ω₀) (b := 0) ha hn hx,
    shiftedRosenMorseB_zero]
  have hrm :
      rosenMorseIIWavefunction A 0 n (confinedCoord a x) =
        rosenMorseIIWavefunctionGegenbauer A n (confinedCoord a x) :=
    rosenMorseIIWavefunction_zero_eq_gegenbauer hn _
  rw [pctWavefunction_apply, hrm, ← pctWavefunction_apply, pctWavefunction_confined_eq ha hn hx]

/-- Strictly negative second forward difference of `shiftedHarmonicEnergy ω₀ a b` when
`a = confinedRadius ω₀ A` and `((n + 2 : ℕ) : ℝ) < A`. -/
theorem shiftedHarmonicEnergy_second_diff_lt_zero {ω₀ A a : ℝ} (b : ℝ) {n : ℕ}
    (hω : 0 < ω₀) (hA : 1 < A) (ha : a = confinedRadius ω₀ A) (hn2 : ((n + 2 : ℕ) : ℝ) < A) :
    (shiftedHarmonicEnergy ω₀ a b (n + 2) - shiftedHarmonicEnergy ω₀ a b (n + 1)) -
        (shiftedHarmonicEnergy ω₀ a b (n + 1) - shiftedHarmonicEnergy ω₀ a b n) <
      0 := by
  have ha_pos : 0 < a := ha ▸ confinedRadius_pos hω hA
  have hn0 : (n : ℝ) < A := by push_cast at hn2; linarith
  have hn1 : ((n + 1 : ℕ) : ℝ) < A := by push_cast at hn2 ⊢; linarith
  have hE0 := pctEnergy_shifted_eq hω hA ha hn0.ne (b := b)
  have hE1 := pctEnergy_shifted_eq hω hA ha hn1.ne (b := b)
  have hE2 := pctEnergy_shifted_eq hω hA ha hn2.ne (b := b)
  rw [← hE0, ← hE1, ← hE2]
  simp only [pctEnergy_apply, rosenMorseIIEnergy_apply]
  set B : ℝ := shiftedRosenMorseB ω₀ a b
  set x : ℝ := A - (n : ℝ) - 1
  have hx1 : 1 < x := by
    dsimp [x]
    push_cast at hn2
    linarith
  have hx0 : x - 1 ≠ 0 := by linarith
  have hx : x ≠ 0 := by linarith
  have hx2 : x + 1 ≠ 0 := by linarith
  have h0 : A - (n : ℝ) = x + 1 := by dsimp [x]; ring
  have h1 : A - ((n + 1 : ℕ) : ℝ) = x := by dsimp [x]; push_cast; ring
  have h2 : A - ((n + 2 : ℕ) : ℝ) = x - 1 := by dsimp [x]; push_cast; ring
  rw [h0, h1, h2]
  have hident :
      ((1 / a) ^ 2 * (-(x - 1) ^ 2 - B ^ 2 / (x - 1) ^ 2) + shiftedConfinedCBar ω₀ a b -
          ((1 / a) ^ 2 * (-x ^ 2 - B ^ 2 / x ^ 2) + shiftedConfinedCBar ω₀ a b)) -
        ((1 / a) ^ 2 * (-x ^ 2 - B ^ 2 / x ^ 2) + shiftedConfinedCBar ω₀ a b -
          ((1 / a) ^ 2 * (-(x + 1) ^ 2 - B ^ 2 / (x + 1) ^ 2) + shiftedConfinedCBar ω₀ a b)) =
        -(2 / a ^ 2 +
          B ^ 2 * (6 * x ^ 2 - 2) / (a ^ 2 * x ^ 2 * (x - 1) ^ 2 * (x + 1) ^ 2)) := by
    field_simp [ha_pos.ne', hx0, hx, hx2]
    ring
  rw [hident]
  have hnum : 0 < 6 * x ^ 2 - 2 := by nlinarith
  have hden : 0 < a ^ 2 * x ^ 2 * (x - 1) ^ 2 * (x + 1) ^ 2 := by positivity
  have hnonneg : 0 ≤ B ^ 2 * (6 * x ^ 2 - 2) / (a ^ 2 * x ^ 2 * (x - 1) ^ 2 * (x + 1) ^ 2) := by
    positivity
  have hlead : 0 < 2 / a ^ 2 := by positivity
  linarith

/-- Non-vanishing of the energy second forward difference for `shiftedHarmonicEnergy`, proving
spectral non-equidistance when `a = confinedRadius ω₀ A` and `((n + 2 : ℕ) : ℝ) < A`. -/
theorem shiftedHarmonicEnergy_second_diff_ne_zero {ω₀ A a : ℝ} (b : ℝ) {n : ℕ}
    (hω : 0 < ω₀) (hA : 1 < A) (ha : a = confinedRadius ω₀ A) (hn2 : ((n + 2 : ℕ) : ℝ) < A) :
    (shiftedHarmonicEnergy ω₀ a b (n + 2) - shiftedHarmonicEnergy ω₀ a b (n + 1)) -
        (shiftedHarmonicEnergy ω₀ a b (n + 1) - shiftedHarmonicEnergy ω₀ a b n) ≠
      0 :=
  (shiftedHarmonicEnergy_second_diff_lt_zero b hω hA ha hn2).ne

/-- Non-vacuity witness at `A = 17 / 5`, `ω₀ = 36 / 5`, `b = 1 / 2`, `n = 1` (with
`confinedRadius (36 / 5) (17 / 5) = 1`): confirms the `|b|` bound, boundary-vanishing index bound,
PDM Schrödinger equation at `x = 0`, unit `L²((-1, 1))` normalization, and vanishing at both
endpoints `±1`. -/
theorem shiftedHarmonic_nonvacuity_witness :
    confinedRadius (36 / 5) (17 / 5) = 1 ∧
      |(1 / 2 : ℝ)| <
        Real.sqrt ((36 / 5 : ℝ) / 2) * ((17 / 5 : ℝ) * (17 / 5 - 1)) /
          ((17 / 5 : ℝ) * (17 / 5 + 1) - 2) ^ (3 / 4 : ℝ) ∧
      ((1 : ℕ) : ℝ) <
        (17 / 5 : ℝ) -
          (1 + Real.sqrt (1 + 2 * (36 / 5) * (1 : ℝ) ^ 3 * |(1 / 2 : ℝ)|)) / 2 ∧
      pdmSchrodingerOp (confinedMass 1) (shiftedHarmonicPotential (36 / 5) (1 / 2))
          (shiftedHarmonicWavefunction 1 (17 / 5) (36 / 5) (1 / 2) 1) 0 =
        shiftedHarmonicEnergy (36 / 5) 1 (1 / 2) 1 *
          shiftedHarmonicWavefunction 1 (17 / 5) (36 / 5) (1 / 2) 1 0 ∧
      IntegrableOn
        (fun x ↦ (shiftedHarmonicWavefunction 1 (17 / 5) (36 / 5) (1 / 2) 1 x) ^ 2)
        (Ioo (-1 : ℝ) 1) ∧
      ∫ x in Ioo (-1 : ℝ) 1,
          (shiftedHarmonicWavefunction 1 (17 / 5) (36 / 5) (1 / 2) 1 x) ^ 2 = 1 ∧
      Tendsto (shiftedHarmonicWavefunction 1 (17 / 5) (36 / 5) (1 / 2) 1) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (shiftedHarmonicWavefunction 1 (17 / 5) (36 / 5) (1 / 2) 1) (𝓝[>] (-1)) (𝓝 0) := by
  have hω : (0 : ℝ) < 36 / 5 := by norm_num
  have hA : (1 : ℝ) < 17 / 5 := by norm_num
  have ha1 : (0 : ℝ) < 1 := by norm_num
  have hrad_pos : 0 < confinedRadius (36 / 5) (17 / 5) := confinedRadius_pos hω hA
  have hrad4 : (confinedRadius (36 / 5) (17 / 5)) ^ 4 = (1 : ℝ) ^ 4 := by
    rw [confinedRadius_pow_four hω hA]
    norm_num
  have hrad : confinedRadius (36 / 5) (17 / 5) = 1 :=
    (pow_left_inj₀ hrad_pos.le (by norm_num) (by norm_num)).mp hrad4
  have hsqrt_lt_3 : Real.sqrt (1 + 2 * (36 / 5) * (1 : ℝ) ^ 3 * |(1 / 2 : ℝ)|) < 3 := by
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    norm_num
  have hn_bd :
      ((1 : ℕ) : ℝ) <
        (17 / 5 : ℝ) -
          (1 + Real.sqrt (1 + 2 * (36 / 5) * (1 : ℝ) ^ 3 * |(1 / 2 : ℝ)|)) / 2 := by
    norm_num at hsqrt_lt_3 ⊢
    linarith
  have hsqrt_lt_bound :
      Real.sqrt (1 + 2 * (36 / 5) * (1 : ℝ) ^ 3 * |(1 / 2 : ℝ)|) < 2 * (17 / 5 : ℝ) - 1 := by
    linarith
  have hb_bd :
      |(1 / 2 : ℝ)| <
        Real.sqrt ((36 / 5 : ℝ) / 2) * ((17 / 5 : ℝ) * (17 / 5 - 1)) /
          ((17 / 5 : ℝ) * (17 / 5 + 1) - 2) ^ (3 / 4 : ℝ) :=
    (shiftedHarmonic_boundary_condition_iff hω hA hrad.symm).mp hsqrt_lt_bound
  have hnorm := shiftedHarmonicWavefunction_norm_sq_boundary hω ha1 hn_bd
  exact ⟨hrad, hb_bd, hn_bd,
    shiftedHarmonicWavefunction_schrodinger_boundary hω hA hrad.symm hn_bd
      ⟨by norm_num, by norm_num⟩,
    hnorm.1, hnorm.2,
    tendsto_shiftedHarmonicWavefunction_right_zero hω ha1 hn_bd,
    tendsto_shiftedHarmonicWavefunction_left_zero hω ha1 hn_bd⟩

end Papers.arxiv_2105_02707
