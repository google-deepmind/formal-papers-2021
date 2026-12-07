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
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2105_02707.PointCanonical
public import Papers.arxiv_2105_02707.RosenMorseII

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShiftedWeight
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Confined Harmonic Oscillator with Position-Dependent Mass and Angular Frequency

Formalization of the position-dependent mass (PDM) confined harmonic oscillator model on `(-a, a)`
obtained by point canonical transformation (PCT) from the `B = 0` Rosen–Morse II potential, its
unquantized confinement parameter, Jafarov et al. integer-parameter specialization, boundary
behavior, spectrum non-equidistance, and normalizability erratum witness from
`main.tex` (`arXiv:2105.02707v2`, standard Lean axioms).

## Main declarations

* `confinedMass`, `confinedHarmonicPotential`, `confinedHarmonicEnergy`: BenDaniel–Duke confined
  harmonic oscillator mass profile, quadratic potential, and energy eigenvalues.
* `confinedPrimitive`, `confinedCoord`, `confinedCBar`, `confinedRadius`: point canonical
  transformation coordinate `u(x) = artanh(x / a)` and continuous bijection `confinedRadius_bijOn`
  between `(1, ∞)` and `(0, ∞)`.
* `confinedHarmonicNorm`, `confinedHarmonicWavefunction`,
  `confinedHarmonicWavefunction_schrodinger`, `confinedHarmonicWavefunction_norm_sq`,
  `tendsto_confinedHarmonicWavefunction_right_zero`,
  `tendsto_confinedHarmonicWavefunction_left_zero`: Gegenbauer wavefunctions, PDM eigenvalue
  equation, `L²((-a, a))` normalization for `n < A`, and endpoint vanishing for `n < A - 1`.
* `jafarovRadius`, `jafarovNorm`, `jafarovWavefunction`, `jafarovWavefunction_schrodinger`: integer
  confinement specialization (`A = l ≥ 2`).
* `confinedHarmonicEnergy_second_diff_ne_zero`, `confinedHarmonic_normalizability_counterexample`,
  `confinedHarmonic_nonvacuity_witness`: non-equidistance, threshold witness, and non-vacuity.

## Source correspondence

* Eq. (2) `` (L61–64): `confinedMass`, `confinedHarmonicPotential`,
  `confinedMass_pos`, `confinedMass_eq_inv_sq`, `confinedMass_contDiffAt`.
* Eqs. (3)–(6) (L68–85): Jafarov et al. specialization `jafarovRadius`, `jafarovNorm`,
  `jafarovWavefunction`, `confinedHarmonicEnergy`, `jafarovRadius_eq`, `jafarovNorm_eq`, and
  `jafarovWavefunction_eq`.
* Eqs. (18)–(21) (L178–198): `confinedPrimitive`, `hasDerivAt_confinedPrimitive`,
  `confinedMass_pct_term`, `confinedCoord`, `hasDerivAt_confinedCoord`, `contDiffAt_confinedCoord`,
  `confinedCoord_bijOn`, and `confinedCoord_image`.
* Eq. (22) `` (L202–204) and Eq. (23) (L208–210): `confinedCBar` and
  `pctEffectivePotential_confined_eq`.
* Eq. (24) `` (L214–216): `confinedRadius`, `confinedRadius_pos`,
  `confinedRadius_pow_four`, `confinedRadius_inv_eq`, `confinedRadius_strictMonoOn`,
  `confinedRadius_surjOn`, `confinedRadius_bijOn`, and `pctEffectivePotential_confined_harmonic`.
* Eq. (25) `` (L220–224): `confinedHarmonicNorm`, `confinedHarmonicWavefunction`,
  `pctWavefunction_confined_eq`, `confinedHarmonicWavefunction_contDiffAt`,
  `confinedHarmonicWavefunction_norm_sq`, `tendsto_confinedHarmonicWavefunction_right_zero`, and
  `tendsto_confinedHarmonicWavefunction_left_zero`.
* Eq. (26) (L228–233): `pctEnergy_confined_eq`, `confinedHarmonicWavefunction_schrodinger`, and
  `confinedHarmonicEnergy_second_diff`.
* Normalizability threshold note (L232, L235): `confinedHarmonic_normalizability_counterexample` and
  non-vacuity witness `confinedHarmonic_nonvacuity_witness`.

## Formalization Notes

See `README.md#formalization-notes`:
* Erratum 3 (`main.tex:232, 235`): prose states `n < A - 1` is imposed by `L²((-a, a))`
  normalizability, whereas `L²((-a, a))` unit normalization holds for all `n < A` and `n < A - 1`
  is the boundary-vanishing condition `ψ_n(±a) = 0`
  (`confinedHarmonic_normalizability_counterexample`).
-/

public section

namespace Papers.arxiv_2105_02707

open Filter MeasureTheory Polynomial Set
open scoped ContDiff Topology

/-! ### 1. Model Definitions -/

/-- Position-dependent mass profile `M(x) = (1 - x^2 / a^2)^(-2)` on `(-a, a)`. -/
noncomputable def confinedMass (a x : ℝ) : ℝ := (1 - x ^ 2 / a ^ 2) ^ (-2 : ℤ)

/-- Unapplied definitional formula for `confinedMass`. -/
theorem confinedMass_def (a : ℝ) :
    confinedMass a = fun x ↦ (1 - x ^ 2 / a ^ 2) ^ (-2 : ℤ) := by rfl

/-- Applied definitional formula for `confinedMass`. -/
@[simp, grind =]
theorem confinedMass_apply (a x : ℝ) :
    confinedMass a x = (1 - x ^ 2 / a ^ 2) ^ (-2 : ℤ) := by rfl

/-- Effective confined harmonic oscillator potential `V_eff(x) = (1 / 4) * ω₀^2 * x^2`. -/
noncomputable def confinedHarmonicPotential (ω₀ x : ℝ) : ℝ := (1 / 4 : ℝ) * ω₀ ^ 2 * x ^ 2

/-- Unapplied definitional formula for `confinedHarmonicPotential`. -/
theorem confinedHarmonicPotential_def (ω₀ : ℝ) :
    confinedHarmonicPotential ω₀ = fun x ↦ (1 / 4 : ℝ) * ω₀ ^ 2 * x ^ 2 := by rfl

/-- Applied definitional formula for `confinedHarmonicPotential`. -/
@[simp, grind =]
theorem confinedHarmonicPotential_apply (ω₀ x : ℝ) :
    confinedHarmonicPotential ω₀ x = (1 / 4 : ℝ) * ω₀ ^ 2 * x ^ 2 := by rfl

/-- Primitive `v(x) = a * artanh (x / a)` of `√(confinedMass a x)` on `(-a, a)`. -/
noncomputable def confinedPrimitive (a x : ℝ) : ℝ := a * Real.artanh (x / a)

/-- Unapplied definitional formula for `confinedPrimitive`. -/
theorem confinedPrimitive_def (a : ℝ) :
    confinedPrimitive a = fun x ↦ a * Real.artanh (x / a) := by rfl

/-- Applied definitional formula for `confinedPrimitive`. -/
@[simp, grind =]
theorem confinedPrimitive_apply (a x : ℝ) :
    confinedPrimitive a x = a * Real.artanh (x / a) := by rfl

/-- PCT coordinate map `u(x) = artanh (x / a)` mapping `(-a, a)` bijectively onto `ℝ`. -/
noncomputable def confinedCoord (a x : ℝ) : ℝ := Real.artanh (x / a)

/-- Unapplied definitional formula for `confinedCoord`. -/
theorem confinedCoord_def (a : ℝ) : confinedCoord a = fun x ↦ Real.artanh (x / a) := by rfl

/-- Applied definitional formula for `confinedCoord`. -/
@[simp, grind =]
theorem confinedCoord_apply (a x : ℝ) : confinedCoord a x = Real.artanh (x / a) := by rfl

/-- Energy shift constant `cBar = (1 / 4) * ω₀^2 * a^2 + 1 / a^2`. -/
noncomputable def confinedCBar (ω₀ a : ℝ) : ℝ := (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 2 + 1 / a ^ 2

/-- Unapplied definitional formula for `confinedCBar`. -/
theorem confinedCBar_def :
    confinedCBar = fun ω₀ a ↦ (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 2 + 1 / a ^ 2 := by rfl

/-- Applied definitional formula for `confinedCBar`. -/
@[simp, grind =]
theorem confinedCBar_apply (ω₀ a : ℝ) :
    confinedCBar ω₀ a = (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 2 + 1 / a ^ 2 := by rfl

/-- Confinement radius `a = √(2 / ω₀) * (A * (A + 1) - 2)^(1 / 4)` for `ω₀ > 0` and `A > 1`. -/
noncomputable def confinedRadius (ω₀ A : ℝ) : ℝ :=
  Real.sqrt (2 / ω₀) * (A * (A + 1) - 2) ^ (1 / 4 : ℝ)

/-- Unapplied definitional formula for `confinedRadius`. -/
theorem confinedRadius_def :
    confinedRadius = fun ω₀ A ↦ Real.sqrt (2 / ω₀) * (A * (A + 1) - 2) ^ (1 / 4 : ℝ) := by rfl

/-- Applied definitional formula for `confinedRadius`. -/
@[simp, grind =]
theorem confinedRadius_apply (ω₀ A : ℝ) :
    confinedRadius ω₀ A = Real.sqrt (2 / ω₀) * (A * (A + 1) - 2) ^ (1 / 4 : ℝ) := by rfl

/-- Normalization constant for the confined harmonic oscillator wavefunction `ψ_n`. -/
noncomputable def confinedHarmonicNorm (a A : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (2 * A - 2 * (n : ℝ) + 1) /
      ((2 : ℝ) ^ (A - (n : ℝ)) * Real.Gamma (A - (n : ℝ) + 1)) *
    Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / (a * Real.Gamma (2 * A - (n : ℝ) + 1)))

/-- Unapplied definitional formula for `confinedHarmonicNorm`. -/
theorem confinedHarmonicNorm_def :
    confinedHarmonicNorm = fun a A (n : ℕ) ↦
      Real.Gamma (2 * A - 2 * (n : ℝ) + 1) /
          ((2 : ℝ) ^ (A - (n : ℝ)) * Real.Gamma (A - (n : ℝ) + 1)) *
        Real.sqrt
          ((A - (n : ℝ)) * (n.factorial : ℝ) / (a * Real.Gamma (2 * A - (n : ℝ) + 1))) := by rfl

/-- Applied definitional formula for `confinedHarmonicNorm`. -/
@[simp, grind =]
theorem confinedHarmonicNorm_apply (a A : ℝ) (n : ℕ) :
    confinedHarmonicNorm a A n =
      Real.Gamma (2 * A - 2 * (n : ℝ) + 1) /
          ((2 : ℝ) ^ (A - (n : ℝ)) * Real.Gamma (A - (n : ℝ) + 1)) *
        Real.sqrt
          ((A - (n : ℝ)) * (n.factorial : ℝ) / (a * Real.Gamma (2 * A - (n : ℝ) + 1))) := by rfl

/-- Bound-state wavefunction `ψ_n(x)` of the PDM confined harmonic oscillator on `(-a, a)`. -/
noncomputable def confinedHarmonicWavefunction (a A : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  confinedHarmonicNorm a A n * (1 - x ^ 2 / a ^ 2) ^ ((A - (n : ℝ) - 1) / 2) *
    (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval (x / a)

/-- Unapplied definitional formula for `confinedHarmonicWavefunction`. -/
theorem confinedHarmonicWavefunction_def (a A : ℝ) (n : ℕ) :
    confinedHarmonicWavefunction a A n = fun x ↦
      confinedHarmonicNorm a A n * (1 - x ^ 2 / a ^ 2) ^ ((A - (n : ℝ) - 1) / 2) *
        (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval (x / a) := by rfl

/-- Applied definitional formula for `confinedHarmonicWavefunction`. -/
@[simp, grind =]
theorem confinedHarmonicWavefunction_apply (a A : ℝ) (n : ℕ) (x : ℝ) :
    confinedHarmonicWavefunction a A n x =
      confinedHarmonicNorm a A n * (1 - x ^ 2 / a ^ 2) ^ ((A - (n : ℝ) - 1) / 2) *
        (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval (x / a) := by rfl

/-- Energy eigenvalue `E_n` of the PDM confined harmonic oscillator in terms of `ω₀` and `a`. -/
noncomputable def confinedHarmonicEnergy (ω₀ a : ℝ) (n : ℕ) : ℝ :=
  ω₀ * Real.sqrt (1 + (3 / (ω₀ * a ^ 2)) ^ 2) * ((n : ℝ) + 1 / 2) -
    ((n : ℝ) + 1 / 2) ^ 2 / a ^ 2 - 5 / (4 * a ^ 2)

/-- Unapplied definitional formula for `confinedHarmonicEnergy`. -/
theorem confinedHarmonicEnergy_def :
    confinedHarmonicEnergy = fun ω₀ a (n : ℕ) ↦
      ω₀ * Real.sqrt (1 + (3 / (ω₀ * a ^ 2)) ^ 2) * ((n : ℝ) + 1 / 2) -
        ((n : ℝ) + 1 / 2) ^ 2 / a ^ 2 - 5 / (4 * a ^ 2) := by rfl

/-- Applied definitional formula for `confinedHarmonicEnergy`. -/
@[simp, grind =]
theorem confinedHarmonicEnergy_apply (ω₀ a : ℝ) (n : ℕ) :
    confinedHarmonicEnergy ω₀ a n =
      ω₀ * Real.sqrt (1 + (3 / (ω₀ * a ^ 2)) ^ 2) * ((n : ℝ) + 1 / 2) -
        ((n : ℝ) + 1 / 2) ^ 2 / a ^ 2 - 5 / (4 * a ^ 2) := by rfl

/-- Quantized confinement radius `a_l` from Jafarov et al. (`l : ℕ`). -/
noncomputable def jafarovRadius (ω₀ : ℝ) (l : ℕ) : ℝ := confinedRadius ω₀ (l : ℝ)

/-- Unapplied definitional formula for `jafarovRadius`. -/
theorem jafarovRadius_def :
    jafarovRadius = fun ω₀ (l : ℕ) ↦ confinedRadius ω₀ (l : ℝ) := by rfl

/-- Applied definitional formula for `jafarovRadius`. -/
@[simp, grind =]
theorem jafarovRadius_apply (ω₀ : ℝ) (l : ℕ) :
    jafarovRadius ω₀ l = confinedRadius ω₀ (l : ℝ) := by rfl

/-- Factorial normalization constant `N_n` from Jafarov et al. (`l n : ℕ`). -/
noncomputable def jafarovNorm (a : ℝ) (l n : ℕ) : ℝ :=
  (((2 * l - 2 * n).factorial : ℝ) / ((2 : ℝ) ^ (l - n) * ((l - n).factorial : ℝ))) *
    Real.sqrt (((l : ℝ) - (n : ℝ)) * (n.factorial : ℝ) / (a * ((2 * l - n).factorial : ℝ)))

/-- Unapplied definitional formula for `jafarovNorm`. -/
theorem jafarovNorm_def :
    jafarovNorm = fun a (l n : ℕ) ↦
      (((2 * l - 2 * n).factorial : ℝ) / ((2 : ℝ) ^ (l - n) * ((l - n).factorial : ℝ))) *
        Real.sqrt
          (((l : ℝ) - (n : ℝ)) * (n.factorial : ℝ) / (a * ((2 * l - n).factorial : ℝ))) := by rfl

/-- Applied definitional formula for `jafarovNorm`. -/
@[simp, grind =]
theorem jafarovNorm_apply (a : ℝ) (l n : ℕ) :
    jafarovNorm a l n =
      (((2 * l - 2 * n).factorial : ℝ) / ((2 : ℝ) ^ (l - n) * ((l - n).factorial : ℝ))) *
        Real.sqrt
          (((l : ℝ) - (n : ℝ)) * (n.factorial : ℝ) / (a * ((2 * l - n).factorial : ℝ))) := by rfl

/-- Wavefunction `ψ_n(x)` from Jafarov et al. with integer parameter `l : ℕ`. -/
noncomputable def jafarovWavefunction (a : ℝ) (l n : ℕ) (x : ℝ) : ℝ :=
  jafarovNorm a l n * (1 - x ^ 2 / a ^ 2) ^ (((l : ℝ) - (n : ℝ) - 1) / 2) *
    (gegenbauerPoly ℝ ((l : ℝ) - (n : ℝ) + 1 / 2) n).eval (x / a)

/-- Unapplied definitional formula for `jafarovWavefunction`. -/
theorem jafarovWavefunction_def (a : ℝ) (l n : ℕ) :
    jafarovWavefunction a l n = fun x ↦
      jafarovNorm a l n * (1 - x ^ 2 / a ^ 2) ^ (((l : ℝ) - (n : ℝ) - 1) / 2) *
        (gegenbauerPoly ℝ ((l : ℝ) - (n : ℝ) + 1 / 2) n).eval (x / a) := by rfl

/-- Applied definitional formula for `jafarovWavefunction`. -/
@[simp, grind =]
theorem jafarovWavefunction_apply (a : ℝ) (l n : ℕ) (x : ℝ) :
    jafarovWavefunction a l n x =
      jafarovNorm a l n * (1 - x ^ 2 / a ^ 2) ^ (((l : ℝ) - (n : ℝ) - 1) / 2) *
        (gegenbauerPoly ℝ ((l : ℝ) - (n : ℝ) + 1 / 2) n).eval (x / a) := by rfl

/-! ### 2. Mass Profile, Coordinate Map, and PCT Intertwining Terms -/

private lemma div_mem_Ioo_of_mem_Ioo {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    x / a ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by rw [lt_div_iff₀ ha]; linarith [hx.1], by rw [div_lt_iff₀ ha]; linarith [hx.2]⟩

private lemma one_sub_sq_div_sq_pos {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    0 < 1 - x ^ 2 / a ^ 2 := by
  have hxdiv : x / a ∈ Ioo (-1 : ℝ) 1 := div_mem_Ioo_of_mem_Ioo ha hx
  have h1 : 0 < 1 - (x / a) ^ 2 := by nlinarith [hxdiv.1, hxdiv.2]
  rwa [div_pow] at h1

private lemma contDiffAt_two_of_eventually_hasDerivAt {f f' : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t) (hf' : ContDiffAt ℝ 1 f' x) :
    ContDiffAt ℝ 2 f x := by
  rw [show (2 : ℕ∞ω) = ((1 : ℕ) + 1) by norm_num, contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun t ↦ (f' t) • ContinuousLinearMap.id ℝ ℝ, ?_, hf'.smul contDiffAt_const⟩
  obtain ⟨s, hs, hsf⟩ := eventually_iff_exists_mem.mp hf
  refine ⟨s, hs, fun t ht ↦ (hsf t ht).hasFDerivAt.congr_fderiv ?_⟩
  ext
  simp [mul_comm]

private lemma hasDerivAt_one_sub_sq_div (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / a ^ 2) (-(2 * x / a ^ 2)) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / a ^ 2) (2 * x / a ^ 2) x := by
    simpa using (hasDerivAt_pow 2 x).div_const (a ^ 2)
  simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hp

/-- Explicit inverse-square formula `confinedMass a x = ((1 - x ^ 2 / a ^ 2) ^ 2)⁻¹`. -/
theorem confinedMass_eq_inv_sq (a x : ℝ) :
    confinedMass a x = ((1 - x ^ 2 / a ^ 2) ^ 2)⁻¹ := by
  rw [confinedMass_apply, zpow_neg]
  norm_cast

/-- Positivity of `confinedMass a x` on the open confinement interval `(-a, a)`. -/
theorem confinedMass_pos {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    0 < confinedMass a x := by
  rw [confinedMass_eq_inv_sq]
  exact inv_pos.mpr (sq_pos_of_pos (one_sub_sq_div_sq_pos ha hx))

/-- `C²` regularity of `confinedMass a` at every `x ∈ (-a, a)`. -/
theorem confinedMass_contDiffAt {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    ContDiffAt ℝ 2 (confinedMass a) x := by
  have hM_eq : confinedMass a = fun t ↦ ((1 - t ^ 2 / a ^ 2) ^ 2)⁻¹ :=
    funext (confinedMass_eq_inv_sq a)
  rw [hM_eq]
  have hbase : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 - t ^ 2 / a ^ 2) x :=
    contDiffAt_const.sub ((contDiffAt_id.pow 2).div_const (a ^ 2))
  exact (hbase.pow 2).inv (pow_ne_zero 2 (one_sub_sq_div_sq_pos ha hx).ne')

/-- Derivative of the primitive `confinedPrimitive a` on `(-a, a)`: `v'(x) = √(M(x))`. -/
theorem hasDerivAt_confinedPrimitive {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    HasDerivAt (confinedPrimitive a) (Real.sqrt (confinedMass a x)) x := by
  have h1 : 0 < 1 - x ^ 2 / a ^ 2 := one_sub_sq_div_sq_pos ha hx
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / a) (1 / a) x := (hasDerivAt_id x).div_const a
  have har := (Real.hasDerivAt_artanh (div_mem_Ioo_of_mem_Ioo ha hx)).comp x hdiv
  have hprim : HasDerivAt (confinedPrimitive a) (a * ((1 - (x / a) ^ 2)⁻¹ * (1 / a))) x := by
    simpa only [confinedPrimitive_def, Function.comp_def] using har.const_mul a
  refine hprim.congr_deriv ?_
  rw [confinedMass_eq_inv_sq, Real.sqrt_inv, Real.sqrt_sq h1.le, div_pow]
  field_simp [ha.ne']

/-- Derivative of the PCT coordinate map `confinedCoord a` on `(-a, a)`:
`u'(x) = (1 / a) * √(M(x))`. -/
theorem hasDerivAt_confinedCoord {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    HasDerivAt (confinedCoord a) ((1 / a) * Real.sqrt (confinedMass a x)) x := by
  have hprim := (hasDerivAt_confinedPrimitive ha hx).const_mul (1 / a)
  have hfun : (fun t ↦ (1 / a) * confinedPrimitive a t) = confinedCoord a := by
    ext t
    rw [confinedPrimitive_apply, confinedCoord_apply]
    field_simp [ha.ne']
  rwa [hfun] at hprim

/-- `C²` regularity of `confinedCoord a` at every `x ∈ (-a, a)`. -/
theorem contDiffAt_confinedCoord {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    ContDiffAt ℝ 2 (confinedCoord a) x := by
  have h1 : 0 < 1 - x ^ 2 / a ^ 2 := one_sub_sq_div_sq_pos ha hx
  have hev : ∀ᶠ t in 𝓝 x, HasDerivAt (confinedCoord a) ((1 - t ^ 2 / a ^ 2)⁻¹ * a⁻¹) t := by
    filter_upwards [isOpen_Ioo.eventually_mem hx] with t ht
    have h1t : 0 < 1 - t ^ 2 / a ^ 2 := one_sub_sq_div_sq_pos ha ht
    refine (hasDerivAt_confinedCoord ha ht).congr_deriv ?_
    rw [confinedMass_eq_inv_sq, Real.sqrt_inv, Real.sqrt_sq h1t.le]
    ring
  have hderiv_C1 : ContDiffAt ℝ 1 (fun t : ℝ ↦ (1 - t ^ 2 / a ^ 2)⁻¹ * a⁻¹) x :=
    ((contDiffAt_const.sub ((contDiffAt_id.pow 2).div_const (a ^ 2))).inv h1.ne').mul
      contDiffAt_const
  exact contDiffAt_two_of_eventually_hasDerivAt hev hderiv_C1

/-- Bijection property `Set.BijOn (confinedCoord a) (Ioo (-a) a) Set.univ` for `0 < a`. -/
theorem confinedCoord_bijOn {a : ℝ} (ha : 0 < a) :
    Set.BijOn (confinedCoord a) (Ioo (-a) a) Set.univ := by
  have hdiv : Set.BijOn (fun x : ℝ ↦ x / a) (Ioo (-a) a) (Ioo (-1 : ℝ) 1) := by
    refine ⟨fun _ hx ↦ div_mem_Ioo_of_mem_Ioo ha hx,
      fun _ _ _ _ hxy ↦ (div_left_inj₀ ha.ne').mp hxy,
      fun y hy ↦ ⟨a * y, ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩, by field_simp [ha.ne']⟩⟩
  simpa only [confinedCoord_def, Function.comp_def] using Real.artanh_bijOn.comp hdiv

/-- Range identity `confinedCoord a '' Ioo (-a) a = Set.univ` for `0 < a`. -/
theorem confinedCoord_image {a : ℝ} (ha : 0 < a) :
    confinedCoord a '' Ioo (-a) a = Set.univ :=
  (confinedCoord_bijOn ha).image_eq

private lemma hasDerivAt_confinedMass {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    HasDerivAt (confinedMass a) (4 * x / (a ^ 2 * (1 - x ^ 2 / a ^ 2) ^ 3)) x := by
  have h1 : 0 < 1 - x ^ 2 / a ^ 2 := one_sub_sq_div_sq_pos ha hx
  have hsq : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2 / a ^ 2) ^ 2)
      (-4 * x / a ^ 2 * (1 - x ^ 2 / a ^ 2)) x :=
    ((hasDerivAt_one_sub_sq_div a x).pow 2).congr_deriv (by ring)
  have hinv := hsq.fun_inv (pow_ne_zero 2 h1.ne')
  have hfun : (fun t : ℝ ↦ ((1 - t ^ 2 / a ^ 2) ^ 2)⁻¹) = confinedMass a :=
    (funext (confinedMass_eq_inv_sq a)).symm
  rw [hfun] at hinv
  refine hinv.congr_deriv ?_
  have hne : 1 - x ^ 2 / a ^ 2 ≠ 0 := h1.ne'
  field_simp [ha.ne', hne]

/-- Explicit evaluation of the PCT mass-derivative potential correction on `(-a, a)`. -/
theorem confinedMass_pct_term {a x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    deriv (deriv (confinedMass a)) x / (4 * (confinedMass a x) ^ 2) -
        7 * (deriv (confinedMass a) x) ^ 2 / (16 * (confinedMass a x) ^ 3) =
      -2 * x ^ 2 / a ^ 4 + 1 / a ^ 2 := by
  have h1 : 0 < 1 - x ^ 2 / a ^ 2 := one_sub_sq_div_sq_pos ha hx
  have hM_ev : deriv (confinedMass a) =ᶠ[𝓝 x]
      fun t ↦ 4 * t / (a ^ 2 * (1 - t ^ 2 / a ^ 2) ^ 3) :=
    (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ (hasDerivAt_confinedMass ha ht).deriv
  have hM1 : deriv (confinedMass a) x = 4 * x / (a ^ 2 * (1 - x ^ 2 / a ^ 2) ^ 3) :=
    (hasDerivAt_confinedMass ha hx).deriv
  have hM2 : deriv (deriv (confinedMass a)) x =
      (4 * (a ^ 2 * (1 - x ^ 2 / a ^ 2) ^ 3) -
          4 * x * (a ^ 2 * (3 * (1 - x ^ 2 / a ^ 2) ^ 2 * (-(2 * x / a ^ 2))))) /
        (a ^ 2 * (1 - x ^ 2 / a ^ 2) ^ 3) ^ 2 := by
    rw [hM_ev.deriv_eq]
    have hnum : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul 4
    have hden : HasDerivAt (fun t : ℝ ↦ a ^ 2 * (1 - t ^ 2 / a ^ 2) ^ 3)
        (a ^ 2 * (3 * (1 - x ^ 2 / a ^ 2) ^ 2 * (-(2 * x / a ^ 2)))) x :=
      (((hasDerivAt_one_sub_sq_div a x).pow 3).const_mul (a ^ 2)).congr_deriv (by ring)
    exact (hnum.div hden (mul_ne_zero (pow_ne_zero 2 ha.ne') (pow_ne_zero 3 h1.ne'))).deriv
  rw [hM1, hM2, confinedMass_eq_inv_sq]
  have hne : 1 - x ^ 2 / a ^ 2 ≠ 0 := h1.ne'
  have hax : a ^ 2 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  field_simp [ha.ne', hne, hax]
  ring

/-- Effective PCT potential induced from `rosenMorseIIPotential A 0` before specializing `a` to
`confinedRadius ω₀ A`. -/
theorem pctEffectivePotential_confined_eq {ω₀ a A x : ℝ} (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    pctEffectivePotential (confinedMass a) (rosenMorseIIPotential A 0)
        (confinedCoord a) (1 / a) (confinedCBar ω₀ a) x =
      (A * (A + 1) - 2) / a ^ 4 * x ^ 2 - (A * (A + 1) - 2) / a ^ 2 +
        (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 2 := by
  have h1 : 0 < 1 - x ^ 2 / a ^ 2 := one_sub_sq_div_sq_pos ha hx
  have hcosh : (Real.cosh (Real.artanh (x / a)))⁻¹ ^ 2 = 1 - x ^ 2 / a ^ 2 := by
    rw [Real.cosh_artanh (div_mem_Ioo_of_mem_Ioo ha hx), one_div, inv_inv, div_pow,
      Real.sq_sqrt h1.le]
  rw [pctEffectivePotential_apply, rosenMorseIIPotential_apply, confinedCoord_apply,
    confinedCBar_apply, hcosh, add_sub_assoc, confinedMass_pct_term ha hx]
  field_simp [ha.ne']
  ring

/-! ### 3. Confinement Radius and Unquantized Parameter Reduction -/

/-- Positivity of `confinedRadius ω₀ A` whenever `0 < ω₀` and `1 < A`. -/
theorem confinedRadius_pos {ω₀ A : ℝ} (hω : 0 < ω₀) (hA : 1 < A) :
    0 < confinedRadius ω₀ A := by
  have hpoly : 0 < A * (A + 1) - 2 := by nlinarith
  rw [confinedRadius_apply]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos two_pos hω)) (Real.rpow_pos_of_pos hpoly _)

/-- Fourth-power identity `(confinedRadius ω₀ A)^4 = 4 / ω₀^2 * (A * (A + 1) - 2)`. -/
theorem confinedRadius_pow_four {ω₀ A : ℝ} (hω : 0 < ω₀) (hA : 1 < A) :
    (confinedRadius ω₀ A) ^ 4 = 4 / ω₀ ^ 2 * (A * (A + 1) - 2) := by
  have hpoly : 0 < A * (A + 1) - 2 := by nlinarith
  rw [confinedRadius_apply, mul_pow]
  have hs4 : (Real.sqrt (2 / ω₀)) ^ 4 = 4 / ω₀ ^ 2 := by
    calc
      (Real.sqrt (2 / ω₀)) ^ 4 = ((Real.sqrt (2 / ω₀)) ^ 2) ^ 2 := by ring
      _ = (2 / ω₀) ^ 2 := by rw [Real.sq_sqrt (div_pos two_pos hω).le]
      _ = 4 / ω₀ ^ 2 := by ring
  have hr4 : ((A * (A + 1) - 2) ^ (1 / 4 : ℝ)) ^ 4 = A * (A + 1) - 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpoly.le]
    norm_num
  rw [hs4, hr4]

/-- Inversion relation expressing `A + 1 / 2` in terms of `ω₀` and `a = confinedRadius ω₀ A`. -/
theorem confinedRadius_inv_eq {ω₀ A a : ℝ} (hω : 0 < ω₀) (hA : 1 < A)
    (ha : a = confinedRadius ω₀ A) :
    A + 1 / 2 = (1 / 2 : ℝ) * ω₀ * a ^ 2 * Real.sqrt (1 + (3 / (ω₀ * a ^ 2)) ^ 2) := by
  have ha_pos : 0 < a := ha ▸ confinedRadius_pos hω hA
  have h4 : a ^ 4 = 4 / ω₀ ^ 2 * (A * (A + 1) - 2) := ha ▸ confinedRadius_pow_four hω hA
  have hrhs_pos :
      0 < (1 / 2 : ℝ) * ω₀ * a ^ 2 * Real.sqrt (1 + (3 / (ω₀ * a ^ 2)) ^ 2) := by positivity
  have hsq :
      (A + 1 / 2) ^ 2 =
        ((1 / 2 : ℝ) * ω₀ * a ^ 2 * Real.sqrt (1 + (3 / (ω₀ * a ^ 2)) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hA2 : (A + 1 / 2) ^ 2 = A * (A + 1) - 2 + 9 / 4 := by ring
    have hpoly : A * (A + 1) - 2 = ω₀ ^ 2 * a ^ 4 / 4 := by
      field_simp [hω.ne'] at h4 ⊢; linarith
    rw [hA2, hpoly]
    field_simp [hω.ne', ha_pos.ne']
    ring
  have hsq_eq := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (by linarith), Real.sqrt_sq hrhs_pos.le] at hsq_eq

/-- Strict monotonicity of `confinedRadius ω₀` on `(1, ∞)` for `0 < ω₀`. -/
theorem confinedRadius_strictMonoOn {ω₀ : ℝ} (hω : 0 < ω₀) :
    StrictMonoOn (confinedRadius ω₀) (Ioi 1) := by
  intro A₁ hA₁ A₂ hA₂ hlt
  have h1 : 0 < A₁ * (A₁ + 1) - 2 := by nlinarith [mem_Ioi.mp hA₁]
  have hpoly : A₁ * (A₁ + 1) - 2 < A₂ * (A₂ + 1) - 2 := by
    have hdiff :
        (A₂ * (A₂ + 1) - 2) - (A₁ * (A₁ + 1) - 2) = (A₂ - A₁) * (A₂ + A₁ + 1) := by ring
    have hpos : 0 < (A₂ - A₁) * (A₂ + A₁ + 1) :=
      mul_pos (sub_pos.mpr hlt) (by linarith [mem_Ioi.mp hA₁, mem_Ioi.mp hA₂])
    linarith
  rw [confinedRadius_apply, confinedRadius_apply]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow h1.le hpoly (by norm_num : (0 : ℝ) < 1 / 4))
    (Real.sqrt_pos.mpr (div_pos two_pos hω))

/-- Surjectivity of `confinedRadius ω₀` onto `(0, ∞)` without quantizing `A`. -/
theorem confinedRadius_surjOn {ω₀ a : ℝ} (hω : 0 < ω₀) (ha : 0 < a) :
    ∃ A : ℝ, 1 < A ∧ confinedRadius ω₀ A = a := by
  let S : ℝ := Real.sqrt ((1 / 2 * ω₀ * a ^ 2) ^ 2 + 9 / 4)
  have hS_lt : 3 / 2 < S := (Real.lt_sqrt (by norm_num)).mpr
    (by have hpos : 0 < (1 / 2 * ω₀ * a ^ 2) ^ 2 := sq_pos_of_pos (by positivity); linarith)
  have hA : 1 < -1 / 2 + S := by linarith
  refine ⟨-1 / 2 + S, hA, ?_⟩
  have hpow4 : (confinedRadius ω₀ (-1 / 2 + S)) ^ 4 = a ^ 4 := by
    rw [confinedRadius_pow_four hω hA]
    have hS2 : S ^ 2 = (1 / 2 * ω₀ * a ^ 2) ^ 2 + 9 / 4 := Real.sq_sqrt (by positivity)
    rw [show (-1 / 2 + S) * (-1 / 2 + S + 1) - 2 = S ^ 2 - 9 / 4 by ring, hS2]
    field_simp [hω.ne']
    ring
  exact (pow_left_inj₀ (confinedRadius_pos hω hA).le ha.le (by norm_num)).mp hpow4

/-- Bijectivity of `confinedRadius ω₀` from `(1, ∞)` onto `(0, ∞)` for `0 < ω₀`. -/
theorem confinedRadius_bijOn {ω₀ : ℝ} (hω : 0 < ω₀) :
    Set.BijOn (confinedRadius ω₀) (Ioi 1) (Ioi 0) :=
  ⟨fun _ hA ↦ confinedRadius_pos hω (mem_Ioi.mp hA),
    (confinedRadius_strictMonoOn hω).injOn,
    fun _ ha ↦ confinedRadius_surjOn hω (mem_Ioi.mp ha)⟩

/-- Choosing `a = confinedRadius ω₀ A` reduces the PCT effective potential to
`confinedHarmonicPotential ω₀ x` on `(-a, a)`. -/
theorem pctEffectivePotential_confined_harmonic {ω₀ A a x : ℝ} (hω : 0 < ω₀) (hA : 1 < A)
    (ha : a = confinedRadius ω₀ A) (hx : x ∈ Ioo (-a) a) :
    pctEffectivePotential (confinedMass a) (rosenMorseIIPotential A 0)
        (confinedCoord a) (1 / a) (confinedCBar ω₀ a) x =
      confinedHarmonicPotential ω₀ x := by
  have ha_pos : 0 < a := ha ▸ confinedRadius_pos hω hA
  have h4 : a ^ 4 = 4 / ω₀ ^ 2 * (A * (A + 1) - 2) := ha ▸ confinedRadius_pow_four hω hA
  have hpoly : A * (A + 1) - 2 = ω₀ ^ 2 * a ^ 4 / 4 := by
    field_simp [hω.ne'] at h4 ⊢; linarith
  rw [pctEffectivePotential_confined_eq ha_pos hx, hpoly, confinedHarmonicPotential_apply]
  field_simp [ha_pos.ne']
  ring

/-! ### 4. Wavefunctions, Energies, and the PDM Schrödinger Equation -/

/-- The PCT transform of `rosenMorseIIWavefunctionGegenbauer A n` with prefactor `1 / √a`
equals `confinedHarmonicWavefunction a A n` on `(-a, a)`. -/
theorem pctWavefunction_confined_eq {a A : ℝ} {n : ℕ} {x : ℝ} (ha : 0 < a) (hn : (n : ℝ) < A)
    (hx : x ∈ Ioo (-a) a) :
    pctWavefunction (confinedMass a) (confinedCoord a) (1 / Real.sqrt a)
        (rosenMorseIIWavefunctionGegenbauer A n) x =
      confinedHarmonicWavefunction a A n x := by
  have hxdiv : x / a ∈ Ioo (-1 : ℝ) 1 := div_mem_Ioo_of_mem_Ioo ha hx
  have h1 : 0 < 1 - x ^ 2 / a ^ 2 := one_sub_sq_div_sq_pos ha hx
  have htanh : Real.tanh (Real.artanh (x / a)) = x / a := Real.tanh_artanh hxdiv
  have hcosh : (Real.cosh (Real.artanh (x / a)))⁻¹ = Real.sqrt (1 - x ^ 2 / a ^ 2) := by
    rw [Real.cosh_artanh hxdiv, one_div, inv_inv, div_pow]
  have hΓ_pos : 0 < Real.Gamma (2 * A - (n : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsqrt_norm :
      (1 / Real.sqrt a) *
          Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / Real.Gamma (2 * A - (n : ℝ) + 1)) =
        Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / (a * Real.Gamma (2 * A - (n : ℝ) + 1))) := by
    rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr ha.le)]
    congr 1
    field_simp [ha.ne', hΓ_pos.ne']
  have hwt :
      (confinedMass a x) ^ (1 / 4 : ℝ) *
          (Real.cosh (Real.artanh (x / a)))⁻¹ ^ (A - (n : ℝ)) =
        (1 - x ^ 2 / a ^ 2) ^ ((A - (n : ℝ) - 1) / 2) := by
    rw [confinedMass_eq_inv_sq, hcosh, Real.inv_rpow (sq_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (1 - x ^ 2 / a ^ 2) 2, ← Real.rpow_mul h1.le,
      ← Real.rpow_mul h1.le, ← Real.rpow_neg h1.le, ← Real.rpow_add h1]
    congr 1; norm_num; ring
  rw [pctWavefunction_apply, confinedCoord_apply, rosenMorseIIWavefunctionGegenbauer_apply,
    confinedHarmonicWavefunction_apply, confinedHarmonicNorm_apply, htanh]
  calc
    _ = Real.Gamma (2 * A - 2 * (n : ℝ) + 1) /
            ((2 : ℝ) ^ (A - (n : ℝ)) * Real.Gamma (A - (n : ℝ) + 1)) *
          (1 / Real.sqrt a *
            Real.sqrt ((A - (n : ℝ)) * (n.factorial : ℝ) / Real.Gamma (2 * A - (n : ℝ) + 1))) *
          ((confinedMass a x) ^ (1 / 4 : ℝ) *
            (Real.cosh (Real.artanh (x / a)))⁻¹ ^ (A - (n : ℝ))) *
          (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval (x / a) := by ring
    _ = _ := by rw [hsqrt_norm, hwt]

/-- Intermediate PCT energy formula `- (A - n)^2 / a^2 + (1 / 4) * ω₀^2 * a^2 + 1 / a^2`. -/
theorem pctEnergy_confined_eq_sub (ω₀ a A : ℝ) (n : ℕ) :
    pctEnergy (1 / a) (confinedCBar ω₀ a) (rosenMorseIIEnergy A 0 n) =
      -(A - (n : ℝ)) ^ 2 / a ^ 2 + (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 2 + 1 / a ^ 2 := by
  rw [pctEnergy_apply, confinedCBar_apply, rosenMorseIIEnergy_zero]
  ring

/-- Exact equality between the PCT energy and `confinedHarmonicEnergy ω₀ a n` when
`a = confinedRadius ω₀ A`. -/
theorem pctEnergy_confined_eq {ω₀ A a : ℝ} {n : ℕ} (hω : 0 < ω₀) (hA : 1 < A)
    (ha : a = confinedRadius ω₀ A) :
    pctEnergy (1 / a) (confinedCBar ω₀ a) (rosenMorseIIEnergy A 0 n) =
      confinedHarmonicEnergy ω₀ a n := by
  have ha_pos : 0 < a := ha ▸ confinedRadius_pos hω hA
  have h4 : a ^ 4 = 4 / ω₀ ^ 2 * (A * (A + 1) - 2) := ha ▸ confinedRadius_pow_four hω hA
  have hinv := confinedRadius_inv_eq hω hA ha
  have hsq : ω₀ * Real.sqrt (1 + (3 / (ω₀ * a ^ 2)) ^ 2) = 2 * (A + 1 / 2) / a ^ 2 := by
    field_simp [ha_pos.ne'] at hinv ⊢; linarith
  have hpoly : (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 2 = (A * (A + 1) - 2) / a ^ 2 := by
    field_simp [hω.ne', ha_pos.ne'] at h4 ⊢; linarith
  rw [pctEnergy_confined_eq_sub, confinedHarmonicEnergy_apply, hsq, hpoly]
  field_simp [ha_pos.ne']
  ring

/-- Expansion of `confinedHarmonicEnergy ω₀ a n` in terms of `A` when `a = confinedRadius ω₀ A`. -/
theorem confinedHarmonicEnergy_eq_sub {ω₀ A a : ℝ} {n : ℕ} (hω : 0 < ω₀) (hA : 1 < A)
    (ha : a = confinedRadius ω₀ A) :
    confinedHarmonicEnergy ω₀ a n =
      -(A - (n : ℝ)) ^ 2 / a ^ 2 + (1 / 4 : ℝ) * ω₀ ^ 2 * a ^ 2 + 1 / a ^ 2 :=
  (pctEnergy_confined_eq hω hA ha).symm.trans (pctEnergy_confined_eq_sub ω₀ a A n)

/-- `C²` regularity of `confinedHarmonicWavefunction a A n` at every `x ∈ (-a, a)`. -/
theorem confinedHarmonicWavefunction_contDiffAt {a A : ℝ} {n : ℕ} {x : ℝ}
    (ha : 0 < a) (hx : x ∈ Ioo (-a) a) :
    ContDiffAt ℝ 2 (confinedHarmonicWavefunction a A n) x := by
  rw [confinedHarmonicWavefunction_def]
  have h1 : 0 < 1 - x ^ 2 / a ^ 2 := one_sub_sq_div_sq_pos ha hx
  have hwt : ContDiffAt ℝ 2 (fun t : ℝ ↦ (1 - t ^ 2 / a ^ 2) ^ ((A - (n : ℝ) - 1) / 2)) x :=
    (contDiffAt_const.sub ((contDiffAt_id.pow 2).div_const (a ^ 2))).rpow_const_of_ne h1.ne'
  have hpoly : ContDiffAt ℝ 2
      (fun t : ℝ ↦ (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval (t / a)) x := by
    have heq : (fun t : ℝ ↦ (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval (t / a)) =
        fun t : ℝ ↦ aeval (t / a) (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n) := by
      ext t; simp [aeval_def]
    rw [heq]
    exact ((gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).contDiff_aeval
      (n := (2 : ℕ∞ω))).contDiffAt.comp x (contDiffAt_id.div_const a)
  exact (contDiffAt_const.mul hwt).mul hpoly

/-- The confined harmonic oscillator wavefunction `confinedHarmonicWavefunction a A n` satisfies
the PDM Schrödinger equation on `(-a, a)` with eigenvalue `confinedHarmonicEnergy ω₀ a n`. -/
theorem confinedHarmonicWavefunction_schrodinger {ω₀ A a : ℝ} {n : ℕ} {x : ℝ}
    (hω : 0 < ω₀) (hA : 1 < A) (ha : a = confinedRadius ω₀ A) (hn : (n : ℝ) < A)
    (hx : x ∈ Ioo (-a) a) :
    pdmSchrodingerOp (confinedMass a) (confinedHarmonicPotential ω₀)
        (confinedHarmonicWavefunction a A n) x =
      confinedHarmonicEnergy ω₀ a n * confinedHarmonicWavefunction a A n x := by
  have ha_pos : 0 < a := ha ▸ confinedRadius_pos hω hA
  have hwf_ev :
      confinedHarmonicWavefunction a A n =ᶠ[𝓝 x]
        pctWavefunction (confinedMass a) (confinedCoord a) (1 / Real.sqrt a)
          (rosenMorseIIWavefunctionGegenbauer A n) :=
    (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ (pctWavefunction_confined_eq ha_pos hn ht).symm
  have hdu_ev : ∀ᶠ t in 𝓝 x, deriv (confinedCoord a) t = (1 / a) * Real.sqrt (confinedMass a t) :=
    (isOpen_Ioo.eventually_mem hx).mono fun t ht ↦ (hasDerivAt_confinedCoord ha_pos ht).deriv
  have hcongr := pdmSchrodingerOp_congr (M₁ := confinedMass a) (M₂ := confinedMass a)
    EventuallyEq.rfl (pctEffectivePotential_confined_harmonic hω hA ha hx).symm hwf_ev
  have hpct := pdmSchrodingerOp_pct_eigenvalue
    (U := rosenMorseIIPotential A 0) (aBar := 1 / a) (cBar := confinedCBar ω₀ a)
    (c := 1 / Real.sqrt a) (eps := rosenMorseIIEnergy A 0 n)
    (confinedMass_pos ha_pos hx) (confinedMass_contDiffAt ha_pos hx)
    (contDiffAt_confinedCoord ha_pos hx) hdu_ev
    ((rosenMorseIIWavefunctionGegenbauer_contDiff hn).contDiffAt)
    (by rw [rosenMorseIIEnergy_zero]; exact rosenMorseIIWavefunctionGegenbauer_schrodinger hn _)
  rw [hcongr, hpct, pctEnergy_confined_eq hω hA ha, pctWavefunction_confined_eq ha_pos hn hx]

/-- Exact `L²((-a, a))` integrability and unit normalization of `confinedHarmonicWavefunction a A n`
for all `(n : ℝ) < A`. -/
theorem confinedHarmonicWavefunction_norm_sq {a A : ℝ} {n : ℕ}
    (ha : 0 < a) (hn : (n : ℝ) < A) :
    IntegrableOn (fun x ↦ (confinedHarmonicWavefunction a A n x) ^ 2) (Ioo (-a) a) ∧
      ∫ x in Ioo (-a) a, (confinedHarmonicWavefunction a A n x) ^ 2 = 1 := by
  have haBar : 0 < 1 / a := one_div_pos.mpr ha
  have hsqrt : Real.sqrt (1 / a) = 1 / Real.sqrt a := by rw [one_div, Real.sqrt_inv, one_div]
  have hM : ∀ x ∈ Ioo (-a) a, 0 < confinedMass a x := fun _ hx ↦ confinedMass_pos ha hx
  have hu : ∀ x ∈ Ioo (-a) a,
      HasDerivAt (confinedCoord a) ((1 / a) * Real.sqrt (confinedMass a x)) x :=
    fun _ hx ↦ hasDerivAt_confinedCoord ha hx
  have hwf_eq : ∀ x ∈ Ioo (-a) a,
      (pctWavefunction (confinedMass a) (confinedCoord a) (Real.sqrt (1 / a))
          (rosenMorseIIWavefunctionGegenbauer A n) x) ^ 2 =
        (confinedHarmonicWavefunction a A n x) ^ 2 := fun x hx ↦ by
    rw [hsqrt, pctWavefunction_confined_eq ha hn hx]
  have hrm := rosenMorseIIWavefunctionGegenbauer_norm_sq hn
  have hint_pct :
      IntegrableOn
        (fun x ↦ (pctWavefunction (confinedMass a) (confinedCoord a) (Real.sqrt (1 / a))
          (rosenMorseIIWavefunctionGegenbauer A n) x) ^ 2)
        (Ioo (-a) a) := by
    rw [integrableOn_pctWavefunction_norm_sq_Ioo_iff haBar hM hu, confinedCoord_image ha,
      integrableOn_univ]
    exact hrm.1
  refine ⟨hint_pct.congr_fun hwf_eq measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo hwf_eq,
    integral_pctWavefunction_norm_sq_Ioo haBar hM hu, confinedCoord_image ha, setIntegral_univ]
  exact hrm.2

/-- Interval-integral form of `L²((-a, a))` normalization for `confinedHarmonicWavefunction`. -/
theorem confinedHarmonicWavefunction_intervalIntegral_norm_sq {a A : ℝ} {n : ℕ}
    (ha : 0 < a) (hn : (n : ℝ) < A) :
    IntervalIntegrable (fun x ↦ (confinedHarmonicWavefunction a A n x) ^ 2) volume (-a) a ∧
      ∫ x in (-a)..a, (confinedHarmonicWavefunction a A n x) ^ 2 = 1 := by
  have hnorm := confinedHarmonicWavefunction_norm_sq ha hn
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr hnorm.1,
    by rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
       exact hnorm.2⟩

/-! ### 5. Boundary Behavior and Normalizability Threshold Counterexample -/

private lemma tendsto_confinedHarmonicWavefunction_endpoint_zero {a A e : ℝ} {n : ℕ}
    (ha : 0 < a) (he : e ^ 2 = 1) (hn : (n : ℝ) < A - 1) :
    Tendsto (confinedHarmonicWavefunction a A n) (𝓝 (e * a)) (𝓝 0) := by
  rw [confinedHarmonicWavefunction_def]
  have hp : 0 < (A - (n : ℝ) - 1) / 2 := by linarith
  have hlim_base : Tendsto (fun x : ℝ ↦ 1 - x ^ 2 / a ^ 2) (𝓝 (e * a)) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ 1 - x ^ 2 / a ^ 2) :=
      continuous_const.sub ((continuous_pow 2).div_const (a ^ 2))
    have hval : 1 - (e * a) ^ 2 / a ^ 2 = 0 := by
      rw [mul_pow, he, one_mul, div_self (pow_ne_zero 2 ha.ne'), sub_self]
    simpa only [hval] using hcont.tendsto (e * a)
  have hlim_pow : Tendsto (fun x : ℝ ↦ (1 - x ^ 2 / a ^ 2) ^ ((A - (n : ℝ) - 1) / 2))
      (𝓝 (e * a)) (𝓝 0) := by
    have hr := ((Real.continuous_rpow_const hp.le).tendsto 0).comp hlim_base
    simpa only [Function.comp_def, Real.zero_rpow hp.ne'] using hr
  have hlim_poly : Tendsto
      (fun x : ℝ ↦ (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval (x / a))
      (𝓝 (e * a)) (𝓝 ((gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval e)) := by
    have hcont : Continuous
        (fun x : ℝ ↦ (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval (x / a)) :=
      (Polynomial.continuous (p := gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n)).comp
        (continuous_id.div_const a)
    have hval : (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval (e * a / a) =
        (gegenbauerPoly ℝ (A - (n : ℝ) + 1 / 2) n).eval e := by
      rw [mul_div_cancel_right₀ e ha.ne']
    simpa only [hval] using hcont.tendsto (e * a)
  simpa only [mul_zero, zero_mul] using (tendsto_const_nhds.mul hlim_pow).mul hlim_poly

/-- Right-endpoint vanishing `lim_{x → a⁻} ψ_n(x) = 0` when `(n : ℝ) < A - 1`. -/
theorem tendsto_confinedHarmonicWavefunction_right_zero {a A : ℝ} {n : ℕ}
    (ha : 0 < a) (hn : (n : ℝ) < A - 1) :
    Tendsto (confinedHarmonicWavefunction a A n) (𝓝[<] a) (𝓝 0) := by
  simpa using (tendsto_confinedHarmonicWavefunction_endpoint_zero
    ha (e := 1) (by norm_num) hn).mono_left nhdsWithin_le_nhds

/-- Left-endpoint vanishing `lim_{x → (-a)⁺} ψ_n(x) = 0` when `(n : ℝ) < A - 1`. -/
theorem tendsto_confinedHarmonicWavefunction_left_zero {a A : ℝ} {n : ℕ}
    (ha : 0 < a) (hn : (n : ℝ) < A - 1) :
    Tendsto (confinedHarmonicWavefunction a A n) (𝓝[>] (-a)) (𝓝 0) := by
  simpa using (tendsto_confinedHarmonicWavefunction_endpoint_zero
    ha (e := -1) (by norm_num) hn).mono_left nhdsWithin_le_nhds

/-- **Erratum 3 counterexample**: at `A = 2, ω₀ = 4, n = 1` (with `a = confinedRadius 4 2 = 1`),
`((1 : ℕ) : ℝ) < 2` holds while `¬ ((1 : ℕ) : ℝ) < 2 - 1`. The wavefunction `ψ₁` remains
`L²((-1, 1))` unit-normalized and solves the PDM Schrödinger equation on `(-1, 1)`, whereas the
Dirichlet condition `ψ₁(x) → 0` (`x → 1⁻`) and weighted `√M` integrability both fail. -/
theorem confinedHarmonic_normalizability_counterexample :
    confinedRadius 4 2 = 1 ∧
      ((1 : ℕ) : ℝ) < (2 : ℝ) ∧
      ¬ ((1 : ℕ) : ℝ) < (2 : ℝ) - 1 ∧
      IntegrableOn (fun x ↦ (confinedHarmonicWavefunction 1 2 1 x) ^ 2) (Ioo (-1 : ℝ) 1) ∧
      ∫ x in Ioo (-1 : ℝ) 1, (confinedHarmonicWavefunction 1 2 1 x) ^ 2 = 1 ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1,
        pdmSchrodingerOp (confinedMass 1) (confinedHarmonicPotential 4)
            (confinedHarmonicWavefunction 1 2 1) x =
          confinedHarmonicEnergy 4 1 1 * confinedHarmonicWavefunction 1 2 1 x) ∧
      ¬ Tendsto (confinedHarmonicWavefunction 1 2 1) (𝓝[<] 1) (𝓝 0) ∧
      ¬ IntegrableOn
          (fun x ↦ Real.sqrt (confinedMass 1 x) * (confinedHarmonicWavefunction 1 2 1 x) ^ 2)
          (Ioo (-1 : ℝ) 1) := by
  have hrad_pos : 0 < confinedRadius 4 2 := confinedRadius_pos (by norm_num) (by norm_num)
  have hrad4 : (confinedRadius 4 2) ^ 4 = (1 : ℝ) ^ 4 := by
    rw [confinedRadius_pow_four (by norm_num) (by norm_num)]; norm_num
  have hrad : confinedRadius 4 2 = 1 :=
    (pow_left_inj₀ hrad_pos.le (by norm_num) (by norm_num)).mp hrad4
  have hnorm := confinedHarmonicWavefunction_norm_sq (by norm_num : (0 : ℝ) < 1)
    (by norm_num : ((1 : ℕ) : ℝ) < 2)
  have hsch : ∀ x ∈ Ioo (-1 : ℝ) 1,
      pdmSchrodingerOp (confinedMass 1) (confinedHarmonicPotential 4)
          (confinedHarmonicWavefunction 1 2 1) x =
        confinedHarmonicEnergy 4 1 1 * confinedHarmonicWavefunction 1 2 1 x :=
    fun x hx ↦ confinedHarmonicWavefunction_schrodinger (by norm_num) (by norm_num) hrad.symm
      (by norm_num) hx
  have hnorm_val : confinedHarmonicNorm 1 2 1 = 1 / Real.sqrt 6 := by
    rw [confinedHarmonicNorm_apply,
      show 2 * (2 : ℝ) - 2 * ((1 : ℕ) : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
      show (2 : ℝ) - ((1 : ℕ) : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num,
      show 2 * (2 : ℝ) - ((1 : ℕ) : ℝ) + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hwf_eq : confinedHarmonicWavefunction 1 2 1 = fun x ↦ (3 / Real.sqrt 6) * x := by
    ext x
    rw [confinedHarmonicWavefunction_apply, hnorm_val,
      show ((2 : ℝ) - ((1 : ℕ) : ℝ) - 1) / 2 = 0 by norm_num, Real.rpow_zero, mul_one,
      show (2 : ℝ) - ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 by norm_num, gegenbauerPoly_one]
    simp only [eval_mul, eval_C, eval_X]
    ring
  have hnot_lim : ¬ Tendsto (confinedHarmonicWavefunction 1 2 1) (𝓝[<] 1) (𝓝 0) := by
    intro hlim
    rw [hwf_eq] at hlim
    have hlim' : Tendsto (fun x : ℝ ↦ (3 / Real.sqrt 6) * x) (𝓝[<] 1)
        (𝓝 ((3 / Real.sqrt 6) * 1)) :=
      ((continuous_const.mul continuous_id).tendsto 1).mono_left nhdsWithin_le_nhds
    have heq := tendsto_nhds_unique hlim hlim'
    have hpos : (0 : ℝ) < 3 / Real.sqrt 6 := by positivity
    linarith
  have hnot_wt : ¬ IntegrableOn
      (fun x ↦ Real.sqrt (confinedMass 1 x) * (confinedHarmonicWavefunction 1 2 1 x) ^ 2)
      (Ioo (-1 : ℝ) 1) := by
    intro hint
    have hsum : IntegrableOn
        (fun x ↦ (2 / 3 : ℝ) *
            (Real.sqrt (confinedMass 1 x) * (confinedHarmonicWavefunction 1 2 1 x) ^ 2) + 1)
        (Ioo (-1 : ℝ) 1) :=
      (hint.const_mul (2 / 3)).add (integrableOn_const (by simp))
    have hinv_int : IntegrableOn (fun x : ℝ ↦ (1 - x ^ 2) ^ (-(1 : ℝ))) (Ioo (-1 : ℝ) 1) := by
      refine hsum.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsqrt_M : Real.sqrt (confinedMass 1 x) = (1 - x ^ 2)⁻¹ := by
        rw [confinedMass_eq_inv_sq, one_pow, div_one, Real.sqrt_inv, Real.sqrt_sq h1x.le]
      dsimp only
      rw [hsqrt_M, hwf_eq, mul_pow, show (3 / Real.sqrt 6) ^ 2 = (3 / 2 : ℝ) by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.rpow_neg_one]
      field_simp [h1x.ne']
      ring
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hinv_int
    exact Polynomial.not_intervalIntegrable_one_sub_sq_inv hinv_int
  exact ⟨hrad, by norm_num, by norm_num, hnorm.1, hnorm.2, hsch, hnot_lim, hnot_wt⟩

/-! ### 6. Jafarov Specialization, Non-Equidistance, and Non-Vacuity Witness -/

/-- Explicit expression for `jafarovRadius ω₀ l`. -/
theorem jafarovRadius_eq (ω₀ : ℝ) (l : ℕ) :
    jafarovRadius ω₀ l = Real.sqrt (2 / ω₀) * ((l : ℝ) * ((l : ℝ) + 1) - 2) ^ (1 / 4 : ℝ) := by
  rw [jafarovRadius_apply, confinedRadius_apply]

/-- Positivity of `jafarovRadius ω₀ l` for `0 < ω₀` and `2 ≤ l`. -/
theorem jafarovRadius_pos {ω₀ : ℝ} {l : ℕ} (hω : 0 < ω₀) (hl : 2 ≤ l) :
    0 < jafarovRadius ω₀ l := by
  rw [jafarovRadius_apply]
  exact confinedRadius_pos hω (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hl)

/-- Equality between `jafarovNorm a l n` and `confinedHarmonicNorm a (l : ℝ) n` for `n < l`. -/
theorem jafarovNorm_eq {a : ℝ} {l n : ℕ} (hn : n < l) :
    jafarovNorm a l n = confinedHarmonicNorm a (l : ℝ) n := by
  rw [jafarovNorm_apply, confinedHarmonicNorm_apply]
  have h1 : 2 * (l : ℝ) - 2 * (n : ℝ) + 1 = ((2 * l - 2 * n : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : (l : ℝ) - (n : ℝ) = ((l - n : ℕ) : ℝ) := by rw [Nat.cast_sub hn.le]
  have h3 : (l : ℝ) - (n : ℝ) + 1 = ((l - n : ℕ) : ℝ) + 1 := by rw [h2]
  have h4 : 2 * (l : ℝ) - (n : ℝ) + 1 = ((2 * l - n : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h1, h3, h4, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, h2, Real.rpow_natCast]

/-- Equality between `jafarovWavefunction a l n` and `confinedHarmonicWavefunction a (l : ℝ) n`
for `n < l`. -/
theorem jafarovWavefunction_eq {a : ℝ} {l n : ℕ} (hn : n < l) (x : ℝ) :
    jafarovWavefunction a l n x = confinedHarmonicWavefunction a (l : ℝ) n x := by
  rw [jafarovWavefunction_apply, confinedHarmonicWavefunction_apply, jafarovNorm_eq hn]

/-- The Jafarov et al. wavefunction `jafarovWavefunction a l n` satisfies the PDM Schrödinger
equation on `(-a, a)` for `2 ≤ l`, `n < l`, and `a = jafarovRadius ω₀ l`. -/
theorem jafarovWavefunction_schrodinger {ω₀ a : ℝ} {l n : ℕ} {x : ℝ} (hω : 0 < ω₀)
    (hl : 2 ≤ l) (ha : a = jafarovRadius ω₀ l) (hn : n < l) (hx : x ∈ Ioo (-a) a) :
    pdmSchrodingerOp (confinedMass a) (confinedHarmonicPotential ω₀)
        (jafarovWavefunction a l n) x =
      confinedHarmonicEnergy ω₀ a n * jafarovWavefunction a l n x := by
  have heq : jafarovWavefunction a l n = confinedHarmonicWavefunction a (l : ℝ) n :=
    funext (jafarovWavefunction_eq hn)
  rw [heq]
  exact confinedHarmonicWavefunction_schrodinger hω
    (by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) hl)
    (by rwa [jafarovRadius_apply] at ha) (by exact_mod_cast hn) hx

/-- Exact `L²((-a, a))` integrability and unit normalization for `jafarovWavefunction a l n`
when `0 < a` and `n < l`. -/
theorem jafarovWavefunction_norm_sq {a : ℝ} {l n : ℕ} (ha : 0 < a) (hn : n < l) :
    IntegrableOn (fun x ↦ (jafarovWavefunction a l n x) ^ 2) (Ioo (-a) a) ∧
      ∫ x in Ioo (-a) a, (jafarovWavefunction a l n x) ^ 2 = 1 := by
  have heq : jafarovWavefunction a l n = confinedHarmonicWavefunction a (l : ℝ) n :=
    funext (jafarovWavefunction_eq hn)
  rw [heq]
  exact confinedHarmonicWavefunction_norm_sq ha (by exact_mod_cast hn)

/-- Constant negative second forward difference of `confinedHarmonicEnergy ω₀ a`, proving spectral
non-equidistance when `a ≠ 0`. -/
theorem confinedHarmonicEnergy_second_diff (ω₀ a : ℝ) (n : ℕ) :
    (confinedHarmonicEnergy ω₀ a (n + 2) - confinedHarmonicEnergy ω₀ a (n + 1)) -
        (confinedHarmonicEnergy ω₀ a (n + 1) - confinedHarmonicEnergy ω₀ a n) =
      -2 / a ^ 2 := by
  simp only [confinedHarmonicEnergy_apply]
  push_cast
  ring

/-- Non-vanishing of the energy second difference when `a ≠ 0`. -/
theorem confinedHarmonicEnergy_second_diff_ne_zero (ω₀ : ℝ) {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    (confinedHarmonicEnergy ω₀ a (n + 2) - confinedHarmonicEnergy ω₀ a (n + 1)) -
        (confinedHarmonicEnergy ω₀ a (n + 1) - confinedHarmonicEnergy ω₀ a n) ≠
      0 := by
  rw [confinedHarmonicEnergy_second_diff]
  exact div_ne_zero (by norm_num) (pow_ne_zero 2 ha)

/-- Non-vacuity witness at non-integer `A = 5 / 2`, `ω₀ = 2`, `n = 1`: verifies `1 < A`, `0 < a`,
`((1 : ℕ) : ℝ) < A - 1`, the PDM Schrödinger equation at `x = 0`, unit `L²((-a, a))` normalization,
and endpoint vanishing `ψ₁(x) → 0` as `x → a⁻`. -/
theorem confinedHarmonic_nonvacuity_witness :
    let a : ℝ := confinedRadius 2 (5 / 2)
    (1 : ℝ) < 5 / 2 ∧
      0 < a ∧
      ((1 : ℕ) : ℝ) < (5 / 2 : ℝ) - 1 ∧
      (0 : ℝ) ∈ Ioo (-a) a ∧
      pdmSchrodingerOp (confinedMass a) (confinedHarmonicPotential 2)
          (confinedHarmonicWavefunction a (5 / 2) 1) 0 =
        confinedHarmonicEnergy 2 a 1 * confinedHarmonicWavefunction a (5 / 2) 1 0 ∧
      ∫ x in Ioo (-a) a, (confinedHarmonicWavefunction a (5 / 2) 1 x) ^ 2 = 1 ∧
      Tendsto (confinedHarmonicWavefunction a (5 / 2) 1) (𝓝[<] a) (𝓝 0) := by
  intro a
  have hA : (1 : ℝ) < 5 / 2 := by norm_num
  have ha : 0 < a := confinedRadius_pos (by norm_num) hA
  have hn1 : ((1 : ℕ) : ℝ) < (5 / 2 : ℝ) - 1 := by norm_num
  have hn : ((1 : ℕ) : ℝ) < 5 / 2 := by norm_num
  have h0 : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha, ha⟩
  exact ⟨hA, ha, hn1, h0,
    confinedHarmonicWavefunction_schrodinger (by norm_num : (0 : ℝ) < 2) hA rfl hn h0,
    (confinedHarmonicWavefunction_norm_sq ha hn).2,
    tendsto_confinedHarmonicWavefunction_right_zero ha hn1⟩

end Papers.arxiv_2105_02707
