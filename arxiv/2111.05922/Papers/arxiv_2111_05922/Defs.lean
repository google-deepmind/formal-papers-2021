module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syo Kamata, Tatsuhiro Misumi, Naohisa
   Sueishi, Mithat Ünsal, "Exact-WKB analysis for SUSY and quantum deformed potentials: Quantum
   mechanics with Grassmann fields and Wess-Zumino terms", arXiv:2111.05922 (v4),
   https://arxiv.org/abs/2111.05922, DOI: https://doi.org/10.1103/PhysRevD.107.045019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shared Definitions and Canonical Potentials (arXiv:2111.05922v4)

Core mathematical definitions and foundational properties for the exact-WKB analysis of quantum
deformed double-well and triple-well potentials, proved under standard Lean axioms.

## Main declarations

- `classicalPotential`, `quantumDeformedPotential`, `schrodingerQ0`, `schrodingerQ1`: generic
  superpotential potentials and Schrödinger potential coefficients.
- `dwSuperpotential`, `dwSuperpotentialDeriv`, `dwSuperpotentialSecondDeriv`, `dwBionAction`:
  canonical double-well superpotential, derivatives, roots, parity, and classical bion action.
- `twSuperpotential`, `twSuperpotentialDeriv`, `twSuperpotentialSecondDeriv`, `twBionAction`,
  `twParamOfQ`, `twParamOfQReal`: canonical triple-well superpotential, derivatives, roots,
  parity, classical bion action, and deformation parameterization.
- `dwFredholmAiry`, `twFredholmAiry`, `dwCycleA`, `twCycleA`, `dwFredholmDW`, `twFredholmDW`,
  `dwFredholmEx`, `twFredholmEx`, `dwAbarLeading`, `dwBbarLeading`, `twBbarLeading`: Airy-type,
  degenerate-Weber, and median-resummed quantization functions and leading cycle formulas.
- `dwHarmonicEnergy`, `dwHarmonicEnergyReal`, `twInnerHarmonicEnergy`,
  `twInnerHarmonicEnergyReal`, `twOuterHarmonicEnergy`, `twOuterHarmonicEnergyReal`,
  `dwPolygammaPhi`, `twPolygammaPsi1`, `twPolygammaPsi2`: harmonic energy levels, all-orders
  alignment identities, and polygamma auxiliary functions.

## Source correspondence

* `SUSYexactWKB.tex` (`arXiv:2111.05922v4`):
  - `\eqref{cq}`: `classicalPotential`, `quantumDeformedPotential`.
  - `\eqref{Sch1}`: `schrodingerQ0`, `schrodingerQ1`.
  - `\eqref{eq:def_W_double}`: `dwSuperpotential`, `dwSuperpotentialDeriv`,
    `dwSuperpotentialSecondDeriv`, `dwBionAction`.
  - `\eqref{eq:def_W_triple}`: `twSuperpotential`, `twSuperpotentialDeriv`,
    `twSuperpotentialSecondDeriv`, `twBionAction`, `twParamOfQ`, `twParamOfQReal`.
  - `\eqref{eq:DpmDW_Ai}`, `\eqref{eq:DpmTW_Ai}`: `dwFredholmAiry`, `twFredholmAiry`.
  - `\eqref{harmonicDW}`, `\eqref{harmonicTW}`: `dwCycleA`, `twCycleA`, `dwAbarLeading`,
    `dwBbarLeading`, `twBbarLeading`.
  - `\eqref{eq:DpmDW2}`, `\eqref{eq:QcondTW2}`: `dwFredholmDW`, `twFredholmDW`.
  - `\eqref{MR_DW}`, `\eqref{MR_TW}`: `dwFredholmEx`, `twFredholmEx`.
  - `\eqref{harmonic}`: `dwHarmonicEnergy`, `dwHarmonicEnergyReal`, `twInnerHarmonicEnergy`,
    `twInnerHarmonicEnergyReal`, `twOuterHarmonicEnergy`, `twOuterHarmonicEnergyReal`.
  - `\eqref{eq:Phin}`, `\eqref{eq:Psin1}`, `\eqref{eq:Psin2}`: `dwPolygammaPhi`,
    `twPolygammaPsi1`, `twPolygammaPsi2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_05922

/-! ### Generic quantum-deformed potentials and Schrödinger coefficients -/

/-- The classical potential `(1 / 2) * (W' x) ^ 2` associated with a superpotential derivative
`W'`. -/
def classicalPotential (W' : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * (W' x) ^ 2

/-- Definitional unfolding of `classicalPotential`. -/
theorem classicalPotential_def :
    classicalPotential = fun W' x ↦ (1 / 2) * (W' x) ^ 2 :=
  (rfl)

@[simp, grind =]
theorem classicalPotential_apply (W' : ℝ → ℝ) (x : ℝ) :
    classicalPotential W' x = (1 / 2) * (W' x) ^ 2 :=
  (rfl)

/-- The classical potential `(1 / 2) * (W' x) ^ 2` is everywhere nonnegative. -/
theorem classicalPotential_nonneg (W' : ℝ → ℝ) (x : ℝ) :
    0 ≤ classicalPotential W' x := by
  rw [classicalPotential_apply]
  positivity

/-- The quantum-deformed potential `(1 / 2) * (W' x) ^ 2 + (ℏ * p / 2) * W'' x` with deformation
parameter `p` and Planck parameter `ℏ`. -/
def quantumDeformedPotential (W' W'' : ℝ → ℝ) (ℏ p x : ℝ) : ℝ :=
  (1 / 2) * (W' x) ^ 2 + (ℏ * p / 2) * W'' x

/-- Definitional unfolding of `quantumDeformedPotential`. -/
theorem quantumDeformedPotential_def :
    quantumDeformedPotential =
      fun W' W'' ℏ p x ↦ (1 / 2) * (W' x) ^ 2 + (ℏ * p / 2) * W'' x :=
  (rfl)

@[simp, grind =]
theorem quantumDeformedPotential_apply (W' W'' : ℝ → ℝ) (ℏ p x : ℝ) :
    quantumDeformedPotential W' W'' ℏ p x = (1 / 2) * (W' x) ^ 2 + (ℏ * p / 2) * W'' x :=
  (rfl)

/-- Decomposition of the quantum-deformed potential into classical and `O(ℏ)` parts. -/
theorem quantumDeformedPotential_eq_classical_add (W' W'' : ℝ → ℝ) (ℏ p x : ℝ) :
    quantumDeformedPotential W' W'' ℏ p x =
      classicalPotential W' x + (ℏ * p / 2) * W'' x := by
  simp

/-- Setting `ℏ = 0` recovers the classical potential. -/
theorem quantumDeformedPotential_zero_hbar (W' W'' : ℝ → ℝ) (p x : ℝ) :
    quantumDeformedPotential W' W'' 0 p x = classicalPotential W' x := by
  simp

/-- Setting `p = 0` recovers the classical potential. -/
theorem quantumDeformedPotential_zero_p (W' W'' : ℝ → ℝ) (ℏ x : ℝ) :
    quantumDeformedPotential W' W'' ℏ 0 x = classicalPotential W' x := by
  simp

/-- The classical Schrödinger potential coefficient `Q₀(x) = 2 * (V₀ x - E)`. -/
def schrodingerQ0 (V₀ : ℝ → ℝ) (E x : ℝ) : ℝ :=
  2 * (V₀ x - E)

/-- Definitional unfolding of `schrodingerQ0`. -/
theorem schrodingerQ0_def :
    schrodingerQ0 = fun V₀ E x ↦ 2 * (V₀ x - E) :=
  (rfl)

@[simp, grind =]
theorem schrodingerQ0_apply (V₀ : ℝ → ℝ) (E x : ℝ) :
    schrodingerQ0 V₀ E x = 2 * (V₀ x - E) :=
  (rfl)

/-- The `O(ℏ)` Schrödinger potential coefficient `Q₁(x) = 2 * p * V₁ x`. -/
def schrodingerQ1 (V₁ : ℝ → ℝ) (p x : ℝ) : ℝ :=
  2 * p * V₁ x

/-- Definitional unfolding of `schrodingerQ1`. -/
theorem schrodingerQ1_def :
    schrodingerQ1 = fun V₁ p x ↦ 2 * p * V₁ x :=
  (rfl)

@[simp, grind =]
theorem schrodingerQ1_apply (V₁ : ℝ → ℝ) (p x : ℝ) :
    schrodingerQ1 V₁ p x = 2 * p * V₁ x :=
  (rfl)

/-- Compatibility between `quantumDeformedPotential` and the WKB expansion
`Q(x, ℏ) = Q₀(x) + ℏ * Q₁(x)` for `V₁ = (1 / 2) * W''`. -/
theorem two_mul_quantumDeformedPotential_sub_eq (W' W'' : ℝ → ℝ) (ℏ p E x : ℝ) :
    2 * (quantumDeformedPotential W' W'' ℏ p x - E) =
      schrodingerQ0 (classicalPotential W') E x +
        ℏ * schrodingerQ1 (fun y ↦ (1 / 2) * W'' y) p x := by
  simp only [quantumDeformedPotential_apply, schrodingerQ0_apply, classicalPotential_apply,
    schrodingerQ1_apply]
  ring

/-! ### Canonical double-well superpotential -/

/-- The canonical double-well superpotential `W(x) = (1 / 3) * x ^ 3 - (1 / 4) * x`. -/
def dwSuperpotential (x : ℝ) : ℝ :=
  (1 / 3) * x ^ 3 - (1 / 4) * x

/-- Definitional unfolding of `dwSuperpotential`. -/
theorem dwSuperpotential_def :
    dwSuperpotential = fun x ↦ (1 / 3) * x ^ 3 - (1 / 4) * x :=
  (rfl)

@[simp, grind =]
theorem dwSuperpotential_apply (x : ℝ) :
    dwSuperpotential x = (1 / 3) * x ^ 3 - (1 / 4) * x :=
  (rfl)

/-- The derivative `W'(x) = x ^ 2 - 1 / 4` of the canonical double-well superpotential. -/
def dwSuperpotentialDeriv (x : ℝ) : ℝ :=
  x ^ 2 - 1 / 4

/-- Definitional unfolding of `dwSuperpotentialDeriv`. -/
theorem dwSuperpotentialDeriv_def :
    dwSuperpotentialDeriv = fun x ↦ x ^ 2 - 1 / 4 :=
  (rfl)

@[simp, grind =]
theorem dwSuperpotentialDeriv_apply (x : ℝ) :
    dwSuperpotentialDeriv x = x ^ 2 - 1 / 4 :=
  (rfl)

/-- The second derivative `W''(x) = 2 * x` of the canonical double-well superpotential. -/
def dwSuperpotentialSecondDeriv (x : ℝ) : ℝ :=
  2 * x

/-- Definitional unfolding of `dwSuperpotentialSecondDeriv`. -/
theorem dwSuperpotentialSecondDeriv_def :
    dwSuperpotentialSecondDeriv = fun x ↦ 2 * x :=
  (rfl)

@[simp, grind =]
theorem dwSuperpotentialSecondDeriv_apply (x : ℝ) :
    dwSuperpotentialSecondDeriv x = 2 * x :=
  (rfl)

/-- The derivative of `dwSuperpotential` at `x` is `dwSuperpotentialDeriv x`. -/
theorem hasDerivAt_dwSuperpotential (x : ℝ) :
    HasDerivAt dwSuperpotential (dwSuperpotentialDeriv x) x := by
  rw [dwSuperpotential_def, dwSuperpotentialDeriv_apply]
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 3 : ℝ) * y ^ 3) ((1 / 3 : ℝ) * (3 * x ^ 2)) x :=
    ((hasDerivAt_pow 3 x).const_mul (1 / 3 : ℝ))
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * y) (1 / 4 : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (1 / 4 : ℝ)
  convert h1.sub h2 using 1
  ring

/-- The derivative of `dwSuperpotentialDeriv` at `x` is `dwSuperpotentialSecondDeriv x`. -/
theorem hasDerivAt_dwSuperpotentialDeriv (x : ℝ) :
    HasDerivAt dwSuperpotentialDeriv (dwSuperpotentialSecondDeriv x) x := by
  rw [dwSuperpotentialDeriv_def, dwSuperpotentialSecondDeriv_apply]
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x :=
    hasDerivAt_pow 2 x
  convert h1.sub (hasDerivAt_const x (1 / 4 : ℝ)) using 1
  simp

/-- `1 / 2` is a vacuum (root of `dwSuperpotentialDeriv`) of the double-well potential. -/
theorem dwSuperpotentialDeriv_half : dwSuperpotentialDeriv (1 / 2) = 0 := by
  simp; norm_num

/-- `-(1 / 2)` is a vacuum (root of `dwSuperpotentialDeriv`) of the double-well potential. -/
theorem dwSuperpotentialDeriv_neg_half : dwSuperpotentialDeriv (-(1 / 2)) = 0 := by
  simp; norm_num

/-- Characterization of the vacua of `dwSuperpotentialDeriv`. -/
theorem dwSuperpotentialDeriv_eq_zero_iff (x : ℝ) :
    dwSuperpotentialDeriv x = 0 ↔ x = 1 / 2 ∨ x = -(1 / 2) := by
  simp only [dwSuperpotentialDeriv_apply]
  constructor
  · intro hx
    have hfac : (x - 1 / 2) * (x + 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Odd parity of `dwSuperpotential`. -/
theorem dwSuperpotential_neg (x : ℝ) : dwSuperpotential (-x) = -dwSuperpotential x := by
  simp only [dwSuperpotential_apply]
  ring

/-- Even parity of `dwSuperpotentialDeriv`. -/
theorem dwSuperpotentialDeriv_neg (x : ℝ) :
    dwSuperpotentialDeriv (-x) = dwSuperpotentialDeriv x := by
  simp only [dwSuperpotentialDeriv_apply]
  ring

/-- Odd parity of `dwSuperpotentialSecondDeriv`. -/
theorem dwSuperpotentialSecondDeriv_neg (x : ℝ) :
    dwSuperpotentialSecondDeriv (-x) = -dwSuperpotentialSecondDeriv x := by
  simp

/-- Simultaneous reflection of position and deformation parameter preserves the quantum-deformed
double-well potential. -/
theorem quantumDeformedPotential_dw_neg (ℏ p x : ℝ) :
    quantumDeformedPotential dwSuperpotentialDeriv dwSuperpotentialSecondDeriv ℏ (-p) (-x) =
      quantumDeformedPotential dwSuperpotentialDeriv dwSuperpotentialSecondDeriv ℏ p x := by
  simp only [quantumDeformedPotential_apply, dwSuperpotentialDeriv_neg,
    dwSuperpotentialSecondDeriv_neg]
  ring

/-- The classical bion action `1 / 3` of the canonical double-well potential. -/
def dwBionAction : ℝ :=
  1 / 3

/-- Definitional unfolding of `dwBionAction`. -/
theorem dwBionAction_def : dwBionAction = 1 / 3 :=
  (rfl)

@[simp, grind =]
theorem dwBionAction_eq : dwBionAction = 1 / 3 :=
  (rfl)

/-- The double-well classical bion action equals `2 * ∫ x in (-1 / 2)..(1 / 2), |W'(x)|`. -/
theorem dwBionAction_eq_integral :
    dwBionAction = 2 * ∫ x in (-1 / 2 : ℝ)..(1 / 2), |dwSuperpotentialDeriv x| := by
  have hcongr :
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), |dwSuperpotentialDeriv x| =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2), (-dwSuperpotentialDeriv x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), Set.mem_Icc] at hx
    have hsq : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have hle : dwSuperpotentialDeriv x ≤ 0 := by
      rw [dwSuperpotentialDeriv_apply]; linarith
    exact abs_of_nonpos hle
  have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun y ↦ -dwSuperpotential y) (-dwSuperpotentialDeriv x) x :=
    fun x _ ↦ (hasDerivAt_dwSuperpotential x).neg
  have hint : IntervalIntegrable (fun x ↦ -dwSuperpotentialDeriv x) MeasureTheory.volume
      (-1 / 2) (1 / 2) := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [dwSuperpotentialDeriv_def]
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hcongr, hftc, dwBionAction_def]
  simp only [dwSuperpotential_apply]
  norm_num

/-! ### Canonical triple-well superpotential and `q`-parameterization -/

/-- The canonical triple-well superpotential `W(x) = (1 / 8) * x ^ 4 - (1 / 4) * x ^ 2`. -/
def twSuperpotential (x : ℝ) : ℝ :=
  (1 / 8) * x ^ 4 - (1 / 4) * x ^ 2

/-- Definitional unfolding of `twSuperpotential`. -/
theorem twSuperpotential_def :
    twSuperpotential = fun x ↦ (1 / 8) * x ^ 4 - (1 / 4) * x ^ 2 :=
  (rfl)

@[simp, grind =]
theorem twSuperpotential_apply (x : ℝ) :
    twSuperpotential x = (1 / 8) * x ^ 4 - (1 / 4) * x ^ 2 :=
  (rfl)

/-- The derivative `W'(x) = (1 / 2) * x * (x ^ 2 - 1)` of the triple-well superpotential. -/
def twSuperpotentialDeriv (x : ℝ) : ℝ :=
  (1 / 2) * x * (x ^ 2 - 1)

/-- Definitional unfolding of `twSuperpotentialDeriv`. -/
theorem twSuperpotentialDeriv_def :
    twSuperpotentialDeriv = fun x ↦ (1 / 2) * x * (x ^ 2 - 1) :=
  (rfl)

@[simp, grind =]
theorem twSuperpotentialDeriv_apply (x : ℝ) :
    twSuperpotentialDeriv x = (1 / 2) * x * (x ^ 2 - 1) :=
  (rfl)

/-- The second derivative `W''(x) = (3 / 2) * x ^ 2 - 1 / 2` of the triple-well superpotential. -/
def twSuperpotentialSecondDeriv (x : ℝ) : ℝ :=
  (3 / 2) * x ^ 2 - 1 / 2

/-- Definitional unfolding of `twSuperpotentialSecondDeriv`. -/
theorem twSuperpotentialSecondDeriv_def :
    twSuperpotentialSecondDeriv = fun x ↦ (3 / 2) * x ^ 2 - 1 / 2 :=
  (rfl)

@[simp, grind =]
theorem twSuperpotentialSecondDeriv_apply (x : ℝ) :
    twSuperpotentialSecondDeriv x = (3 / 2) * x ^ 2 - 1 / 2 :=
  (rfl)

/-- The derivative of `twSuperpotential` at `x` is `twSuperpotentialDeriv x`. -/
theorem hasDerivAt_twSuperpotential (x : ℝ) :
    HasDerivAt twSuperpotential (twSuperpotentialDeriv x) x := by
  rw [twSuperpotential_def, twSuperpotentialDeriv_apply]
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 8 : ℝ) * y ^ 4)
      ((1 / 8 : ℝ) * ((4 : ℕ) * x ^ (4 - 1))) x :=
    (hasDerivAt_pow 4 x).const_mul (1 / 8 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * y ^ 2)
      ((1 / 4 : ℝ) * ((2 : ℕ) * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (1 / 4 : ℝ)
  convert h1.sub h2 using 1
  simp
  ring

/-- The derivative of `twSuperpotentialDeriv` at `x` is `twSuperpotentialSecondDeriv x`. -/
theorem hasDerivAt_twSuperpotentialDeriv (x : ℝ) :
    HasDerivAt twSuperpotentialDeriv (twSuperpotentialSecondDeriv x) x := by
  rw [twSuperpotentialDeriv_def, twSuperpotentialSecondDeriv_apply]
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y) ((1 / 2 : ℝ) * 1) x :=
    (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 1) ((2 : ℕ) * x ^ (2 - 1) - 0) x :=
    (hasDerivAt_pow 2 x).sub (hasDerivAt_const x (1 : ℝ))
  convert h1.mul h2 using 1
  simp
  ring

/-- `0` is the inner vacuum of the canonical triple-well potential. -/
theorem twSuperpotentialDeriv_zero : twSuperpotentialDeriv 0 = 0 := by
  simp

/-- `1` is the right outer vacuum of the canonical triple-well potential. -/
theorem twSuperpotentialDeriv_one : twSuperpotentialDeriv 1 = 0 := by
  simp

/-- `-1` is the left outer vacuum of the canonical triple-well potential. -/
theorem twSuperpotentialDeriv_neg_one : twSuperpotentialDeriv (-1) = 0 := by
  simp

/-- Characterization of the vacua of `twSuperpotentialDeriv`. -/
theorem twSuperpotentialDeriv_eq_zero_iff (x : ℝ) :
    twSuperpotentialDeriv x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  simp only [twSuperpotentialDeriv_apply]
  constructor
  · intro hx
    have hmul : x * ((x - 1) * (x + 1)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with rfl | h2
    · left; rfl
    · rcases mul_eq_zero.mp h2 with h | h
      · right; left; linarith
      · right; right; linarith
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- Even parity of `twSuperpotential`. -/
theorem twSuperpotential_neg (x : ℝ) : twSuperpotential (-x) = twSuperpotential x := by
  simp only [twSuperpotential_apply]
  ring

/-- Odd parity of `twSuperpotentialDeriv`. -/
theorem twSuperpotentialDeriv_neg (x : ℝ) :
    twSuperpotentialDeriv (-x) = -twSuperpotentialDeriv x := by
  simp only [twSuperpotentialDeriv_apply]
  ring

/-- Even parity of `twSuperpotentialSecondDeriv`. -/
theorem twSuperpotentialSecondDeriv_neg (x : ℝ) :
    twSuperpotentialSecondDeriv (-x) = twSuperpotentialSecondDeriv x := by
  simp only [twSuperpotentialSecondDeriv_apply]
  ring

/-- Parity invariance of the quantum-deformed triple-well potential for every `p`. -/
theorem quantumDeformedPotential_tw_neg (ℏ p x : ℝ) :
    quantumDeformedPotential twSuperpotentialDeriv twSuperpotentialSecondDeriv ℏ p (-x) =
      quantumDeformedPotential twSuperpotentialDeriv twSuperpotentialSecondDeriv ℏ p x := by
  simp only [quantumDeformedPotential_apply, twSuperpotentialDeriv_neg,
    twSuperpotentialSecondDeriv_neg]
  ring

/-- The classical bion action `1 / 4` of the canonical triple-well potential. -/
def twBionAction : ℝ :=
  1 / 4

/-- Definitional unfolding of `twBionAction`. -/
theorem twBionAction_def : twBionAction = 1 / 4 :=
  (rfl)

@[simp, grind =]
theorem twBionAction_eq : twBionAction = 1 / 4 :=
  (rfl)

/-- The triple-well classical bion action equals `2 * ∫ x in (0 : ℝ)..1, |W'(x)|`. -/
theorem twBionAction_eq_integral :
    twBionAction = 2 * ∫ x in (0 : ℝ)..1, |twSuperpotentialDeriv x| := by
  have hcongr :
      ∫ x in (0 : ℝ)..1, |twSuperpotentialDeriv x| =
        ∫ x in (0 : ℝ)..1, (-twSuperpotentialDeriv x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), Set.mem_Icc] at hx
    have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hle : twSuperpotentialDeriv x ≤ 0 := by
      rw [twSuperpotentialDeriv_apply]
      have h1 : 0 ≤ (1 / 2 : ℝ) * x := by linarith [hx.1]
      have h2 : x ^ 2 - 1 ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    exact abs_of_nonpos hle
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ -twSuperpotential y) (-twSuperpotentialDeriv x) x :=
    fun x _ ↦ (hasDerivAt_twSuperpotential x).neg
  have hint : IntervalIntegrable (fun x ↦ -twSuperpotentialDeriv x) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [twSuperpotentialDeriv_def]
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hcongr, hftc, twBionAction_def]
  simp only [twSuperpotential_apply]
  norm_num

/-- The complex triple-well `q`-parameterization `p = (2 * q + 1) / 3`. -/
def twParamOfQ (q : ℂ) : ℂ :=
  (2 * q + 1) / 3

/-- Definitional unfolding of `twParamOfQ`. -/
theorem twParamOfQ_def :
    twParamOfQ = fun q ↦ (2 * q + 1) / 3 :=
  (rfl)

@[simp, grind =]
theorem twParamOfQ_apply (q : ℂ) :
    twParamOfQ q = (2 * q + 1) / 3 :=
  (rfl)

/-- The real triple-well `q`-parameterization `p = (2 * q + 1) / 3`. -/
def twParamOfQReal (q : ℝ) : ℝ :=
  (2 * q + 1) / 3

/-- Definitional unfolding of `twParamOfQReal`. -/
theorem twParamOfQReal_def :
    twParamOfQReal = fun q ↦ (2 * q + 1) / 3 :=
  (rfl)

@[simp, grind =]
theorem twParamOfQReal_apply (q : ℝ) :
    twParamOfQReal q = (2 * q + 1) / 3 :=
  (rfl)

/-- Compatibility of `twParamOfQReal` and `twParamOfQ` under coercion `ℝ → ℂ`. -/
theorem ofReal_twParamOfQReal (q : ℝ) :
    (twParamOfQReal q : ℂ) = twParamOfQ q := by
  simp [Complex.ofReal_div]

/-! ### Airy-type and degenerate-Weber quantization functions -/

/-- The Airy-type double-well Fredholm determinant `𝔇^{±}(A₁, A₂, B)`, with `sign = true` for `+`
and `sign = false` for `-`. -/
def dwFredholmAiry (sign : Bool) (A₁ A₂ B : ℂ) : ℂ :=
  (1 + A₁) * (1 + A₂⁻¹) + (if sign then A₁ else A₂⁻¹) * B

/-- Definitional unfolding of `dwFredholmAiry`. -/
theorem dwFredholmAiry_def :
    dwFredholmAiry = fun (sign : Bool) A₁ A₂ B ↦
      (1 + A₁) * (1 + A₂⁻¹) + (if sign then A₁ else A₂⁻¹) * B :=
  (rfl)

@[simp, grind =]
theorem dwFredholmAiry_apply (sign : Bool) (A₁ A₂ B : ℂ) :
    dwFredholmAiry sign A₁ A₂ B =
      (1 + A₁) * (1 + A₂⁻¹) + (if sign then A₁ else A₂⁻¹) * B :=
  (rfl)

/-- The `+` branch of `dwFredholmAiry`. -/
theorem dwFredholmAiry_true (A₁ A₂ B : ℂ) :
    dwFredholmAiry true A₁ A₂ B = (1 + A₁) * (1 + A₂⁻¹) + A₁ * B := by
  simp

/-- The `-` branch of `dwFredholmAiry`. -/
theorem dwFredholmAiry_false (A₁ A₂ B : ℂ) :
    dwFredholmAiry false A₁ A₂ B = (1 + A₁) * (1 + A₂⁻¹) + A₂⁻¹ * B := by
  simp

/-- The Airy-type triple-well Fredholm determinant `𝔇^{±}(A₁, A₂, A₃, B₁, B₂)`, with `sign = true`
for `+` and `sign = false` for `-`. -/
def twFredholmAiry (sign : Bool) (A₁ A₂ A₃ B₁ B₂ : ℂ) : ℂ :=
  (1 + A₁) * (1 + A₂⁻¹) * (1 + A₃) +
    if sign then
      A₁ * (1 + A₃) * B₁ + (1 + A₁) * A₃ * B₂ + A₁ * A₃ * B₁ * B₂
    else
      A₂⁻¹ * (1 + A₃) * B₁ + (1 + A₁) * A₂⁻¹ * B₂ + A₂⁻¹ * B₁ * B₂

/-- Definitional unfolding of `twFredholmAiry`. -/
theorem twFredholmAiry_def :
    twFredholmAiry = fun (sign : Bool) A₁ A₂ A₃ B₁ B₂ ↦
      (1 + A₁) * (1 + A₂⁻¹) * (1 + A₃) +
        if sign then
          A₁ * (1 + A₃) * B₁ + (1 + A₁) * A₃ * B₂ + A₁ * A₃ * B₁ * B₂
        else
          A₂⁻¹ * (1 + A₃) * B₁ + (1 + A₁) * A₂⁻¹ * B₂ + A₂⁻¹ * B₁ * B₂ :=
  (rfl)

@[simp, grind =]
theorem twFredholmAiry_apply (sign : Bool) (A₁ A₂ A₃ B₁ B₂ : ℂ) :
    twFredholmAiry sign A₁ A₂ A₃ B₁ B₂ =
      (1 + A₁) * (1 + A₂⁻¹) * (1 + A₃) +
        if sign then
          A₁ * (1 + A₃) * B₁ + (1 + A₁) * A₃ * B₂ + A₁ * A₃ * B₁ * B₂
        else
          A₂⁻¹ * (1 + A₃) * B₁ + (1 + A₁) * A₂⁻¹ * B₂ + A₂⁻¹ * B₁ * B₂ :=
  (rfl)

/-- The `+` branch of `twFredholmAiry`. -/
theorem twFredholmAiry_true (A₁ A₂ A₃ B₁ B₂ : ℂ) :
    twFredholmAiry true A₁ A₂ A₃ B₁ B₂ =
      (1 + A₁) * (1 + A₂⁻¹) * (1 + A₃) +
        (A₁ * (1 + A₃) * B₁ + (1 + A₁) * A₃ * B₂ + A₁ * A₃ * B₁ * B₂) := by
  simp

/-- The `-` branch of `twFredholmAiry`. -/
theorem twFredholmAiry_false (A₁ A₂ A₃ B₁ B₂ : ℂ) :
    twFredholmAiry false A₁ A₂ A₃ B₁ B₂ =
      (1 + A₁) * (1 + A₂⁻¹) * (1 + A₃) +
        (A₂⁻¹ * (1 + A₃) * B₁ + (1 + A₁) * A₂⁻¹ * B₂ + A₂⁻¹ * B₁ * B₂) := by
  simp

/-- Double-well degenerate-Weber perturbative cycle `𝔄_{ℓ+1}` in terms of `Abar`, where `ℓ = 0`
yields `exp (-π * I * p) * Abar` and `ℓ = 1` yields `exp (π * I * p) * Abar`. -/
def dwCycleA (ℓ : Fin 2) (p Abar : ℂ) : ℂ :=
  if ℓ = 0 then
    Complex.exp (-Real.pi * Complex.I * p) * Abar
  else
    Complex.exp (Real.pi * Complex.I * p) * Abar

/-- Definitional unfolding of `dwCycleA`. -/
theorem dwCycleA_def :
    dwCycleA = fun (ℓ : Fin 2) p Abar ↦
      if ℓ = 0 then
        Complex.exp (-Real.pi * Complex.I * p) * Abar
      else
        Complex.exp (Real.pi * Complex.I * p) * Abar :=
  (rfl)

@[simp, grind =]
theorem dwCycleA_apply (ℓ : Fin 2) (p Abar : ℂ) :
    dwCycleA ℓ p Abar =
      if ℓ = 0 then
        Complex.exp (-Real.pi * Complex.I * p) * Abar
      else
        Complex.exp (Real.pi * Complex.I * p) * Abar :=
  (rfl)

/-- Evaluation of `dwCycleA` at `ℓ = 0` (first vacuum). -/
theorem dwCycleA_zero (p Abar : ℂ) :
    dwCycleA 0 p Abar = Complex.exp (-Real.pi * Complex.I * p) * Abar := by
  simp

/-- Evaluation of `dwCycleA` at `ℓ = 1` (second vacuum). -/
theorem dwCycleA_one (p Abar : ℂ) :
    dwCycleA 1 p Abar = Complex.exp (Real.pi * Complex.I * p) * Abar := by
  simp

/-- Triple-well degenerate-Weber perturbative cycle `𝔄_{ℓ+1}` in terms of `Abar`, where
`ℓ = 0, 2` yield `exp (π * I * p) * Abar` and `ℓ = 1` yields `exp (-π * I * p) * Abar ^ 2`. -/
def twCycleA (ℓ : Fin 3) (p Abar : ℂ) : ℂ :=
  if ℓ = 1 then
    Complex.exp (-Real.pi * Complex.I * p) * Abar ^ 2
  else
    Complex.exp (Real.pi * Complex.I * p) * Abar

/-- Definitional unfolding of `twCycleA`. -/
theorem twCycleA_def :
    twCycleA = fun (ℓ : Fin 3) p Abar ↦
      if ℓ = 1 then
        Complex.exp (-Real.pi * Complex.I * p) * Abar ^ 2
      else
        Complex.exp (Real.pi * Complex.I * p) * Abar :=
  (rfl)

@[simp, grind =]
theorem twCycleA_apply (ℓ : Fin 3) (p Abar : ℂ) :
    twCycleA ℓ p Abar =
      if ℓ = 1 then
        Complex.exp (-Real.pi * Complex.I * p) * Abar ^ 2
      else
        Complex.exp (Real.pi * Complex.I * p) * Abar :=
  (rfl)

/-- Evaluation of `twCycleA` at `ℓ = 0` (left outer vacuum). -/
theorem twCycleA_zero (p Abar : ℂ) :
    twCycleA 0 p Abar = Complex.exp (Real.pi * Complex.I * p) * Abar := by
  simp

/-- Evaluation of `twCycleA` at `ℓ = 1` (inner vacuum). -/
theorem twCycleA_one (p Abar : ℂ) :
    twCycleA 1 p Abar = Complex.exp (-Real.pi * Complex.I * p) * Abar ^ 2 := by
  simp

/-- Evaluation of `twCycleA` at `ℓ = 2` (right outer vacuum). -/
theorem twCycleA_two (p Abar : ℂ) :
    twCycleA 2 p Abar = Complex.exp (Real.pi * Complex.I * p) * Abar := by
  simp

/-- The degenerate-Weber double-well quantization function `𝔇^{±}(p, Abar, Bbar)`. -/
def dwFredholmDW (sign : Bool) (p Abar Bbar : ℂ) : ℂ :=
  (1 + Complex.exp (-Real.pi * Complex.I * p) * Abar) *
      (1 + Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹) +
    Complex.exp (-Real.pi * Complex.I * p) * (if sign then Abar else Abar⁻¹) * Bbar

/-- Definitional unfolding of `dwFredholmDW`. -/
theorem dwFredholmDW_def :
    dwFredholmDW = fun (sign : Bool) p Abar Bbar ↦
      (1 + Complex.exp (-Real.pi * Complex.I * p) * Abar) *
          (1 + Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹) +
        Complex.exp (-Real.pi * Complex.I * p) * (if sign then Abar else Abar⁻¹) * Bbar :=
  (rfl)

@[simp, grind =]
theorem dwFredholmDW_apply (sign : Bool) (p Abar Bbar : ℂ) :
    dwFredholmDW sign p Abar Bbar =
      (1 + Complex.exp (-Real.pi * Complex.I * p) * Abar) *
          (1 + Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹) +
        Complex.exp (-Real.pi * Complex.I * p) * (if sign then Abar else Abar⁻¹) * Bbar :=
  (rfl)

/-- Substituting `dwCycleA` into `dwFredholmAiry` yields `dwFredholmDW`. -/
theorem dwFredholmAiry_dwCycleA (sign : Bool) (p Abar Bbar : ℂ) :
    dwFredholmAiry sign (dwCycleA 0 p Abar) (dwCycleA 1 p Abar) Bbar =
      dwFredholmDW sign p Abar Bbar := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [dwFredholmAiry_apply, dwFredholmDW_apply, dwCycleA_apply, ↓reduceIte, h10]
  have hinv : (Complex.exp (Real.pi * Complex.I * p) * Abar)⁻¹ =
      Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹ := by
    rw [mul_inv, ← Complex.exp_neg,
      show -(Real.pi * Complex.I * p) = -Real.pi * Complex.I * p by ring]
  rw [hinv]
  cases sign <;> simp

/-- The degenerate-Weber triple-well quantization function `𝔇^{±}(p, Abar, Bbar)`. -/
def twFredholmDW (sign : Bool) (p Abar Bbar : ℂ) : ℂ :=
  (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) ^ 2 *
      (1 + Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹) +
    if sign then
      2 * Complex.exp (Real.pi * Complex.I * p) * Abar *
          (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) * Bbar +
        Complex.exp (2 * Real.pi * Complex.I * p) * Abar ^ 2 * Bbar ^ 2
    else
      2 * Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ *
          (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) * Bbar +
        Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ * Bbar ^ 2

/-- Definitional unfolding of `twFredholmDW`. -/
theorem twFredholmDW_def :
    twFredholmDW = fun (sign : Bool) p Abar Bbar ↦
      (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) ^ 2 *
          (1 + Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹) +
        if sign then
          2 * Complex.exp (Real.pi * Complex.I * p) * Abar *
              (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) * Bbar +
            Complex.exp (2 * Real.pi * Complex.I * p) * Abar ^ 2 * Bbar ^ 2
        else
          2 * Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ *
              (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) * Bbar +
            Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ * Bbar ^ 2 :=
  (rfl)

@[simp, grind =]
theorem twFredholmDW_apply (sign : Bool) (p Abar Bbar : ℂ) :
    twFredholmDW sign p Abar Bbar =
      (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) ^ 2 *
          (1 + Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹) +
        if sign then
          2 * Complex.exp (Real.pi * Complex.I * p) * Abar *
              (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) * Bbar +
            Complex.exp (2 * Real.pi * Complex.I * p) * Abar ^ 2 * Bbar ^ 2
        else
          2 * Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ *
              (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) * Bbar +
            Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ * Bbar ^ 2 :=
  (rfl)

/-- Substituting `twCycleA` into `twFredholmAiry` yields `twFredholmDW`. -/
theorem twFredholmAiry_twCycleA (sign : Bool) (p Abar Bbar : ℂ) :
    twFredholmAiry sign (twCycleA 0 p Abar) (twCycleA 1 p Abar) (twCycleA 2 p Abar)
      Bbar Bbar = twFredholmDW sign p Abar Bbar := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [twFredholmAiry_apply, twFredholmDW_apply, twCycleA_apply, h01, h21, ↓reduceIte]
  have hinv : (Complex.exp (-Real.pi * Complex.I * p) * Abar ^ 2)⁻¹ =
      Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ := by
    rw [mul_inv, show (-Real.pi : ℂ) * Complex.I * p = -(Real.pi * Complex.I * p) by ring,
      Complex.exp_neg, inv_inv]
  have hexp2 : Complex.exp (Real.pi * Complex.I * p) * Complex.exp (Real.pi * Complex.I * p) =
      Complex.exp (2 * Real.pi * Complex.I * p) := by
    rw [← Complex.exp_add]
    congr 1; ring
  rw [hinv]
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [↓reduceIte]
    linear_combination Abar ^ 2 * Bbar ^ 2 * hexp2

/-- Factorized proportionality identity for the `+` branch of `twFredholmDW` when `Abar ≠ 0`. -/
theorem twFredholmDW_true_eq_mul_prod (p Abar Bbar : ℂ) (hA : Abar ≠ 0) :
    twFredholmDW true p Abar Bbar =
      Complex.exp (2 * Real.pi * Complex.I * p) * Abar ^ 2 *
        (((1 + Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹) *
            (1 - Complex.I * Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹) + Bbar) *
          ((1 + Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹) *
            (1 + Complex.I * Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹) + Bbar)) := by
  have hneg : Complex.exp (-Real.pi * Complex.I * p) =
      (Complex.exp (Real.pi * Complex.I * p))⁻¹ := by
    rw [show (-Real.pi : ℂ) * Complex.I * p = -(Real.pi * Complex.I * p) by ring, Complex.exp_neg]
  have hhalf : Complex.exp (Real.pi * Complex.I * p / 2) ^ 2 =
      Complex.exp (Real.pi * Complex.I * p) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hexp2 : Complex.exp (2 * Real.pi * Complex.I * p) =
      Complex.exp (Real.pi * Complex.I * p) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hene : Complex.exp (Real.pi * Complex.I * p) ≠ 0 := Complex.exp_ne_zero _
  have hdiff :
      (1 - Complex.I * Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹) *
        (1 + Complex.I * Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹) =
      1 + Complex.exp (Real.pi * Complex.I * p) * Abar⁻¹ ^ 2 := by
    calc
      (1 - Complex.I * Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹) *
          (1 + Complex.I * Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹)
        = 1 - Complex.I ^ 2 * Complex.exp (Real.pi * Complex.I * p / 2) ^ 2 * Abar⁻¹ ^ 2 := by
            ring
      _ = 1 + Complex.exp (Real.pi * Complex.I * p) * Abar⁻¹ ^ 2 := by
            rw [Complex.I_sq, hhalf]; ring
  simp only [twFredholmDW_apply, ↓reduceIte]
  rw [hneg, hexp2]
  calc
    (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) ^ 2 *
        (1 + Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹) +
      (2 * Complex.exp (Real.pi * Complex.I * p) * Abar *
          (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) * Bbar +
        Complex.exp (Real.pi * Complex.I * p) ^ 2 * Abar ^ 2 * Bbar ^ 2)
      = Complex.exp (Real.pi * Complex.I * p) ^ 2 * Abar ^ 2 *
          ((1 + (Complex.exp (Real.pi * Complex.I * p))⁻¹ * Abar⁻¹) ^ 2 *
              (1 + Complex.exp (Real.pi * Complex.I * p) * Abar⁻¹ ^ 2) +
            2 * (1 + (Complex.exp (Real.pi * Complex.I * p))⁻¹ * Abar⁻¹) * Bbar + Bbar ^ 2) := by
        rw [inv_pow]
        field_simp [hA, hene]
        ring
    _ = _ := by
        rw [← hdiff]
        ring

/-- Factorized proportionality identity for the `-` branch of `twFredholmDW` when `Abar ≠ 0`. -/
theorem twFredholmDW_false_eq_mul_prod (p Abar Bbar : ℂ) (hA : Abar ≠ 0) :
    twFredholmDW false p Abar Bbar =
      Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ *
        (((1 + Complex.exp (Real.pi * Complex.I * p) * Abar) *
            (1 - Complex.I * Complex.exp (-Real.pi * Complex.I * p / 2) * Abar) + Bbar) *
          ((1 + Complex.exp (Real.pi * Complex.I * p) * Abar) *
            (1 + Complex.I * Complex.exp (-Real.pi * Complex.I * p / 2) * Abar) + Bbar)) := by
  have hneg : Complex.exp (-Real.pi * Complex.I * p / 2) ^ 2 =
      (Complex.exp (Real.pi * Complex.I * p))⁻¹ := by
    rw [sq, ← Complex.exp_add, ← Complex.exp_neg]; congr 1; ring
  have hene : Complex.exp (Real.pi * Complex.I * p) ≠ 0 := Complex.exp_ne_zero _
  simp only [twFredholmDW_apply, Bool.false_eq_true, ↓reduceIte]
  have hdiff :
      (1 - Complex.I * Complex.exp (-Real.pi * Complex.I * p / 2) * Abar) *
        (1 + Complex.I * Complex.exp (-Real.pi * Complex.I * p / 2) * Abar) =
      1 + (Complex.exp (Real.pi * Complex.I * p))⁻¹ * Abar ^ 2 := by
    calc
      (1 - Complex.I * Complex.exp (-Real.pi * Complex.I * p / 2) * Abar) *
          (1 + Complex.I * Complex.exp (-Real.pi * Complex.I * p / 2) * Abar)
        = 1 - Complex.I ^ 2 * Complex.exp (-Real.pi * Complex.I * p / 2) ^ 2 * Abar ^ 2 := by ring
      _ = 1 + (Complex.exp (Real.pi * Complex.I * p))⁻¹ * Abar ^ 2 := by
          rw [Complex.I_sq, hneg]; ring
  calc
    (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) ^ 2 *
        (1 + Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹) +
      (2 * Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ *
          (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) * Bbar +
        Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ * Bbar ^ 2)
      = Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ *
          ((1 + Complex.exp (Real.pi * Complex.I * p) * Abar) ^ 2 *
              (1 + (Complex.exp (Real.pi * Complex.I * p))⁻¹ * Abar ^ 2) +
            2 * (1 + Complex.exp (Real.pi * Complex.I * p) * Abar) * Bbar + Bbar ^ 2) := by
        field_simp [hA, hene]
        ring
    _ = _ := by
        rw [← hdiff]
        ring

/-- The median-resummed double-well quantization function `𝔇_{\mathrm{ex}}(p, Abar, Bbar)`. -/
def dwFredholmEx (p Abar Bbar : ℂ) : ℂ :=
  1 + Complex.exp (-2 * Real.pi * Complex.I * p) +
    (Complex.exp (-Real.pi * Complex.I * p) * Abar +
      Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹) *
      (1 + Bbar) ^ ((1 : ℂ) / 2)

/-- Definitional unfolding of `dwFredholmEx`. -/
theorem dwFredholmEx_def :
    dwFredholmEx = fun p Abar Bbar ↦
      1 + Complex.exp (-2 * Real.pi * Complex.I * p) +
        (Complex.exp (-Real.pi * Complex.I * p) * Abar +
          Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹) *
          (1 + Bbar) ^ ((1 : ℂ) / 2) :=
  (rfl)

@[simp, grind =]
theorem dwFredholmEx_apply (p Abar Bbar : ℂ) :
    dwFredholmEx p Abar Bbar =
      1 + Complex.exp (-2 * Real.pi * Complex.I * p) +
        (Complex.exp (-Real.pi * Complex.I * p) * Abar +
          Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹) *
          (1 + Bbar) ^ ((1 : ℂ) / 2) :=
  (rfl)

/-- Cycle-form identity for `dwFredholmEx` when `Abar ≠ 0`. -/
theorem dwFredholmEx_eq_cycle_form (p Abar Bbar : ℂ) (hA : Abar ≠ 0) :
    dwFredholmEx p Abar Bbar =
      1 + dwCycleA 0 p Abar / dwCycleA 1 p Abar +
        (dwCycleA 0 p Abar + (dwCycleA 1 p Abar)⁻¹) * (1 + Bbar) ^ ((1 : ℂ) / 2) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [dwFredholmEx_apply, dwCycleA_apply, ↓reduceIte, h10]
  have hratio : Complex.exp (-Real.pi * Complex.I * p) * Abar /
      (Complex.exp (Real.pi * Complex.I * p) * Abar) =
      Complex.exp (-2 * Real.pi * Complex.I * p) := by
    rw [mul_div_mul_right _ _ hA, ← Complex.exp_sub]
    congr 1; ring
  have hinv : (Complex.exp (Real.pi * Complex.I * p) * Abar)⁻¹ =
      Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹ := by
    rw [mul_inv, ← Complex.exp_neg,
      show -(Real.pi * Complex.I * p) = -Real.pi * Complex.I * p by ring]
  rw [hratio, hinv]

/-- At `Bbar = 0`, `dwFredholmEx` coincides with `dwFredholmDW` whenever `Abar ≠ 0`. -/
theorem dwFredholmEx_at_zero_Bbar (sign : Bool) (p Abar : ℂ) (hA : Abar ≠ 0) :
    dwFredholmEx p Abar 0 = dwFredholmDW sign p Abar 0 := by
  have hexp : Complex.exp (-Real.pi * Complex.I * p) *
      Complex.exp (-Real.pi * Complex.I * p) = Complex.exp (-2 * Real.pi * Complex.I * p) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [dwFredholmEx_apply, dwFredholmDW_apply, add_zero, Complex.one_cpow, mul_one,
    mul_zero]
  rw [← hexp]
  field_simp [hA]
  ring

/-- The median-resummed triple-well quantization function `𝔇_{\mathrm{ex}}(p, Abar, Bbar)`. -/
def twFredholmEx (p Abar Bbar : ℂ) : ℂ :=
  (Complex.exp (3 * Real.pi * Complex.I * p / 2) + Complex.I +
      (Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹ +
        Complex.I * Complex.exp (Real.pi * Complex.I * p) * Abar) *
        (1 + Bbar) ^ ((1 : ℂ) / 2)) *
    (Complex.exp (3 * Real.pi * Complex.I * p / 2) - Complex.I +
      (Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹ -
        Complex.I * Complex.exp (Real.pi * Complex.I * p) * Abar) *
        (1 + Bbar) ^ ((1 : ℂ) / 2))

/-- Definitional unfolding of `twFredholmEx`. -/
theorem twFredholmEx_def :
    twFredholmEx = fun p Abar Bbar ↦
      (Complex.exp (3 * Real.pi * Complex.I * p / 2) + Complex.I +
          (Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹ +
            Complex.I * Complex.exp (Real.pi * Complex.I * p) * Abar) *
            (1 + Bbar) ^ ((1 : ℂ) / 2)) *
        (Complex.exp (3 * Real.pi * Complex.I * p / 2) - Complex.I +
          (Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹ -
            Complex.I * Complex.exp (Real.pi * Complex.I * p) * Abar) *
            (1 + Bbar) ^ ((1 : ℂ) / 2)) :=
  (rfl)

@[simp, grind =]
theorem twFredholmEx_apply (p Abar Bbar : ℂ) :
    twFredholmEx p Abar Bbar =
      (Complex.exp (3 * Real.pi * Complex.I * p / 2) + Complex.I +
          (Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹ +
            Complex.I * Complex.exp (Real.pi * Complex.I * p) * Abar) *
            (1 + Bbar) ^ ((1 : ℂ) / 2)) *
        (Complex.exp (3 * Real.pi * Complex.I * p / 2) - Complex.I +
          (Complex.exp (Real.pi * Complex.I * p / 2) * Abar⁻¹ -
            Complex.I * Complex.exp (Real.pi * Complex.I * p) * Abar) *
            (1 + Bbar) ^ ((1 : ℂ) / 2)) :=
  (rfl)

/-- Cycle-form identity for `twFredholmEx` matching the sum-of-squares Voros expression when
`Abar ≠ 0`. -/
theorem twFredholmEx_eq_cycle_form (p Abar Bbar : ℂ) (hA : Abar ≠ 0) :
    twFredholmEx p Abar Bbar =
      (twCycleA 1 p Abar)⁻¹ * (twCycleA 0 p Abar + (1 + Bbar) ^ ((1 : ℂ) / 2)) ^ 2 +
        (1 + twCycleA 0 p Abar * (1 + Bbar) ^ ((1 : ℂ) / 2)) ^ 2 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hinv : (Complex.exp (-Real.pi * Complex.I * p) * Abar ^ 2)⁻¹ =
      Complex.exp (Real.pi * Complex.I * p) * Abar⁻¹ ^ 2 := by
    rw [mul_inv, show (-Real.pi : ℂ) * Complex.I * p = -(Real.pi * Complex.I * p) by ring,
      Complex.exp_neg, inv_inv, inv_pow]
  have hexp3 : Complex.exp (3 * Real.pi * Complex.I * p / 2) =
      Complex.exp (Real.pi * Complex.I * p / 2) * Complex.exp (Real.pi * Complex.I * p) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_half : Complex.exp (Real.pi * Complex.I * p / 2) ^ 2 =
      Complex.exp (Real.pi * Complex.I * p) := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  simp only [twFredholmEx_apply, twCycleA_apply, h01, ↓reduceIte]
  rw [hinv, hexp3]
  set s := (1 + Bbar) ^ ((1 : ℂ) / 2)
  set e₁ := Complex.exp (Real.pi * Complex.I * p / 2)
  set e₂ := Complex.exp (Real.pi * Complex.I * p)
  calc
    (e₁ * e₂ + Complex.I + (e₁ * Abar⁻¹ + Complex.I * e₂ * Abar) * s) *
        (e₁ * e₂ - Complex.I + (e₁ * Abar⁻¹ - Complex.I * e₂ * Abar) * s)
      = (e₁ * (e₂ + s * Abar⁻¹)) ^ 2 - Complex.I ^ 2 * (1 + e₂ * Abar * s) ^ 2 := by
          field_simp [hA]; ring
    _ = e₁ ^ 2 * (e₂ + s * Abar⁻¹) ^ 2 + (1 + e₂ * Abar * s) ^ 2 := by
        rw [Complex.I_sq]; ring
    _ = e₂ * (e₂ + s * Abar⁻¹) ^ 2 + (1 + e₂ * Abar * s) ^ 2 := by rw [hexp_half]
    _ = e₂ * Abar⁻¹ ^ 2 * (e₂ * Abar + s) ^ 2 + (1 + e₂ * Abar * s) ^ 2 := by
        field_simp [hA]

/-- At `Bbar = 0`, `twFredholmEx` agrees with `twFredholmDW` whenever `Abar ≠ 0`. -/
theorem twFredholmEx_at_zero_Bbar (sign : Bool) (p Abar : ℂ) (hA : Abar ≠ 0) :
    twFredholmEx p Abar 0 = twFredholmDW sign p Abar 0 := by
  rw [twFredholmEx_eq_cycle_form p Abar 0 hA]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  simp only [twCycleA_apply, h01, ↓reduceIte, add_zero, Complex.one_cpow, mul_one,
    twFredholmDW_apply]
  have hinv : (Complex.exp (-Real.pi * Complex.I * p) * Abar ^ 2)⁻¹ =
      Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ := by
    rw [mul_inv, show (-Real.pi : ℂ) * Complex.I * p = -(Real.pi * Complex.I * p) by ring,
      Complex.exp_neg, inv_inv]
  rw [hinv]
  cases sign <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero,
    zero_pow (by norm_num : 2 ≠ 0), add_zero] <;> ring

/-- Leading-order degenerate-Weber perturbative cycle `Abar(E) = exp (-2 * π * I * E)`. -/
def dwAbarLeading (E : ℂ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * E)

/-- Definitional unfolding of `dwAbarLeading`. -/
theorem dwAbarLeading_def :
    dwAbarLeading = fun E ↦ Complex.exp (-2 * Real.pi * Complex.I * E) :=
  (rfl)

@[simp, grind =]
theorem dwAbarLeading_apply (E : ℂ) :
    dwAbarLeading E = Complex.exp (-2 * Real.pi * Complex.I * E) :=
  (rfl)

/-- `dwAbarLeading E` is everywhere nonzero. -/
theorem dwAbarLeading_ne_zero (E : ℂ) : dwAbarLeading E ≠ 0 := by
  rw [dwAbarLeading_apply]
  exact Complex.exp_ne_zero _

/-- Leading-order double-well `A`-cycle expression for `ℓ = 0, 1`. -/
theorem dwCycleA_dwAbarLeading (ℓ : Fin 2) (E p : ℂ) :
    dwCycleA ℓ p (dwAbarLeading E) =
      Complex.exp (-2 * Real.pi * Complex.I * (E + (if ℓ = 0 then p else -p) / 2)) := by
  simp only [dwCycleA_apply, dwAbarLeading_apply]
  split_ifs <;> rw [← Complex.exp_add] <;> congr 1 <;> ring

/-- Leading-order triple-well outer `A`-cycle expression (`ℓ = 0, 2`). -/
theorem twCycleA_outer_dwAbarLeading {ℓ : Fin 3} (hℓ : ℓ ≠ 1) (E p : ℂ) :
    twCycleA ℓ p (dwAbarLeading E) =
      Complex.exp (-2 * Real.pi * Complex.I * (E - p / 2)) := by
  simp only [twCycleA_apply, hℓ, ↓reduceIte, dwAbarLeading_apply, ← Complex.exp_add]
  congr 1; ring

/-- Leading-order triple-well inner `A`-cycle expression (`ℓ = 1`). -/
theorem twCycleA_one_dwAbarLeading (E p : ℂ) :
    twCycleA 1 p (dwAbarLeading E) =
      Complex.exp (-2 * Real.pi * Complex.I * (2 * E + p / 2)) := by
  simp only [twCycleA_apply, ↓reduceIte, dwAbarLeading_apply, sq, ← Complex.exp_add]
  congr 1; ring

/-- Leading-order double-well nonperturbative cycle `Bbar(E, p, ℏ, B₀)`. -/
def dwBbarLeading (E p ℏ B₀ : ℂ) : ℂ :=
  (2 * Real.pi * B₀ /
      (Complex.Gamma (E + (1 + p) / 2) * Complex.Gamma (E + (1 - p) / 2))) *
    (ℏ / 2) ^ (-2 * E)

/-- Definitional unfolding of `dwBbarLeading`. -/
theorem dwBbarLeading_def :
    dwBbarLeading = fun E p ℏ B₀ ↦
      (2 * Real.pi * B₀ /
          (Complex.Gamma (E + (1 + p) / 2) * Complex.Gamma (E + (1 - p) / 2))) *
        (ℏ / 2) ^ (-2 * E) :=
  (rfl)

@[simp, grind =]
theorem dwBbarLeading_apply (E p ℏ B₀ : ℂ) :
    dwBbarLeading E p ℏ B₀ =
      (2 * Real.pi * B₀ /
          (Complex.Gamma (E + (1 + p) / 2) * Complex.Gamma (E + (1 - p) / 2))) *
        (ℏ / 2) ^ (-2 * E) :=
  (rfl)

/-- Leading-order triple-well nonperturbative cycle `Bbar(E, p, ℏ, B₀)`. -/
def twBbarLeading (E p ℏ B₀ : ℂ) : ℂ :=
  (2 * Real.pi * B₀ /
      (Complex.Gamma (E + (1 - p) / 2) * Complex.Gamma (2 * E + (1 + p) / 2))) *
    (ℏ ^ (-3 * E) / (2 : ℂ) ^ (E - p / 2))

/-- Definitional unfolding of `twBbarLeading`. -/
theorem twBbarLeading_def :
    twBbarLeading = fun E p ℏ B₀ ↦
      (2 * Real.pi * B₀ /
          (Complex.Gamma (E + (1 - p) / 2) * Complex.Gamma (2 * E + (1 + p) / 2))) *
        (ℏ ^ (-3 * E) / (2 : ℂ) ^ (E - p / 2)) :=
  (rfl)

@[simp, grind =]
theorem twBbarLeading_apply (E p ℏ B₀ : ℂ) :
    twBbarLeading E p ℏ B₀ =
      (2 * Real.pi * B₀ /
          (Complex.Gamma (E + (1 - p) / 2) * Complex.Gamma (2 * E + (1 + p) / 2))) *
        (ℏ ^ (-3 * E) / (2 : ℂ) ^ (E - p / 2)) :=
  (rfl)

/-! ### Harmonic spectra and polygamma auxiliary functions -/

/-- Complex double-well harmonic energy level `k + (1 ∓ p) / 2`, where `sign = true` selects
`-p` and `sign = false` selects `+p`. -/
def dwHarmonicEnergy (sign : Bool) (k : ℕ) (p : ℂ) : ℂ :=
  (k : ℂ) + (1 + if sign then -p else p) / 2

/-- Definitional unfolding of `dwHarmonicEnergy`. -/
theorem dwHarmonicEnergy_def :
    dwHarmonicEnergy = fun (sign : Bool) (k : ℕ) p ↦
      (k : ℂ) + (1 + if sign then -p else p) / 2 :=
  (rfl)

@[simp, grind =]
theorem dwHarmonicEnergy_apply (sign : Bool) (k : ℕ) (p : ℂ) :
    dwHarmonicEnergy sign k p = (k : ℂ) + (1 + if sign then -p else p) / 2 :=
  (rfl)

/-- Real double-well harmonic energy level `k + (1 ∓ p) / 2`. -/
def dwHarmonicEnergyReal (sign : Bool) (k : ℕ) (p : ℝ) : ℝ :=
  (k : ℝ) + (1 + if sign then -p else p) / 2

/-- Definitional unfolding of `dwHarmonicEnergyReal`. -/
theorem dwHarmonicEnergyReal_def :
    dwHarmonicEnergyReal = fun (sign : Bool) (k : ℕ) p ↦
      (k : ℝ) + (1 + if sign then -p else p) / 2 :=
  (rfl)

@[simp, grind =]
theorem dwHarmonicEnergyReal_apply (sign : Bool) (k : ℕ) (p : ℝ) :
    dwHarmonicEnergyReal sign k p = (k : ℝ) + (1 + if sign then -p else p) / 2 :=
  (rfl)

/-- Compatibility of `dwHarmonicEnergyReal` and `dwHarmonicEnergy` under coercion `ℝ → ℂ`. -/
theorem ofReal_dwHarmonicEnergyReal (sign : Bool) (k : ℕ) (p : ℝ) :
    (dwHarmonicEnergyReal sign k p : ℂ) = dwHarmonicEnergy sign k p := by
  cases sign <;> simp

/-- Complex triple-well inner-vacuum harmonic energy `(1 / 2) * (k + (1 - p) / 2)`. -/
def twInnerHarmonicEnergy (k : ℕ) (p : ℂ) : ℂ :=
  (1 / 2) * ((k : ℂ) + (1 - p) / 2)

/-- Definitional unfolding of `twInnerHarmonicEnergy`. -/
theorem twInnerHarmonicEnergy_def :
    twInnerHarmonicEnergy = fun (k : ℕ) p ↦ (1 / 2) * ((k : ℂ) + (1 - p) / 2) :=
  (rfl)

@[simp, grind =]
theorem twInnerHarmonicEnergy_apply (k : ℕ) (p : ℂ) :
    twInnerHarmonicEnergy k p = (1 / 2) * ((k : ℂ) + (1 - p) / 2) :=
  (rfl)

/-- Real triple-well inner-vacuum harmonic energy `(1 / 2) * (k + (1 - p) / 2)`. -/
def twInnerHarmonicEnergyReal (k : ℕ) (p : ℝ) : ℝ :=
  (1 / 2) * ((k : ℝ) + (1 - p) / 2)

/-- Definitional unfolding of `twInnerHarmonicEnergyReal`. -/
theorem twInnerHarmonicEnergyReal_def :
    twInnerHarmonicEnergyReal = fun (k : ℕ) p ↦ (1 / 2) * ((k : ℝ) + (1 - p) / 2) :=
  (rfl)

@[simp, grind =]
theorem twInnerHarmonicEnergyReal_apply (k : ℕ) (p : ℝ) :
    twInnerHarmonicEnergyReal k p = (1 / 2) * ((k : ℝ) + (1 - p) / 2) :=
  (rfl)

/-- Compatibility of `twInnerHarmonicEnergyReal` and `twInnerHarmonicEnergy`. -/
theorem ofReal_twInnerHarmonicEnergyReal (k : ℕ) (p : ℝ) :
    (twInnerHarmonicEnergyReal k p : ℂ) = twInnerHarmonicEnergy k p := by
  simp

/-- Complex triple-well outer-vacua harmonic energy `k + (1 + p) / 2`. -/
def twOuterHarmonicEnergy (k : ℕ) (p : ℂ) : ℂ :=
  (k : ℂ) + (1 + p) / 2

/-- Definitional unfolding of `twOuterHarmonicEnergy`. -/
theorem twOuterHarmonicEnergy_def :
    twOuterHarmonicEnergy = fun (k : ℕ) p ↦ (k : ℂ) + (1 + p) / 2 :=
  (rfl)

@[simp, grind =]
theorem twOuterHarmonicEnergy_apply (k : ℕ) (p : ℂ) :
    twOuterHarmonicEnergy k p = (k : ℂ) + (1 + p) / 2 :=
  (rfl)

/-- Real triple-well outer-vacua harmonic energy `k + (1 + p) / 2`. -/
def twOuterHarmonicEnergyReal (k : ℕ) (p : ℝ) : ℝ :=
  (k : ℝ) + (1 + p) / 2

/-- Definitional unfolding of `twOuterHarmonicEnergyReal`. -/
theorem twOuterHarmonicEnergyReal_def :
    twOuterHarmonicEnergyReal = fun (k : ℕ) p ↦ (k : ℝ) + (1 + p) / 2 :=
  (rfl)

@[simp, grind =]
theorem twOuterHarmonicEnergyReal_apply (k : ℕ) (p : ℝ) :
    twOuterHarmonicEnergyReal k p = (k : ℝ) + (1 + p) / 2 :=
  (rfl)

/-- Compatibility of `twOuterHarmonicEnergyReal` and `twOuterHarmonicEnergy`. -/
theorem ofReal_twOuterHarmonicEnergyReal (k : ℕ) (p : ℝ) :
    (twOuterHarmonicEnergyReal k p : ℂ) = twOuterHarmonicEnergy k p := by
  simp

/-- Harmonic alignment in the triple-well potential for `p = (2 * q + 1) / 3` with `q : ℤ`:
`E_in(2 * k + q + 1) = E_out(k)` whenever `0 ≤ 2 * k + q + 1`. -/
theorem twInnerHarmonicEnergy_align (k : ℕ) (q : ℤ) (hq : 0 ≤ 2 * (k : ℤ) + q + 1) :
    twInnerHarmonicEnergy (2 * (k : ℤ) + q + 1).toNat (twParamOfQ q) =
      twOuterHarmonicEnergy k (twParamOfQ q) := by
  simp only [twInnerHarmonicEnergy_apply, twOuterHarmonicEnergy_apply, twParamOfQ_apply]
  have hcast : ((2 * (k : ℤ) + q + 1).toNat : ℂ) = 2 * (k : ℂ) + q + 1 := by
    have hnat : ((2 * (k : ℤ) + q + 1).toNat : ℤ) = 2 * (k : ℤ) + q + 1 := Int.toNat_of_nonneg hq
    exact_mod_cast hnat
  rw [hcast]
  ring

/-- Real version of triple-well harmonic level alignment for `p = (2 * q + 1) / 3`. -/
theorem twInnerHarmonicEnergyReal_align (k : ℕ) (q : ℤ) (hq : 0 ≤ 2 * (k : ℤ) + q + 1) :
    twInnerHarmonicEnergyReal (2 * (k : ℤ) + q + 1).toNat (twParamOfQReal q) =
      twOuterHarmonicEnergyReal k (twParamOfQReal q) := by
  simp only [twInnerHarmonicEnergyReal_apply, twOuterHarmonicEnergyReal_apply,
    twParamOfQReal_apply]
  have hcast : ((2 * (k : ℤ) + q + 1).toNat : ℝ) = 2 * (k : ℝ) + q + 1 := by
    have hnat : ((2 * (k : ℤ) + q + 1).toNat : ℤ) = 2 * (k : ℤ) + q + 1 := Int.toNat_of_nonneg hq
    exact_mod_cast hnat
  rw [hcast]
  ring

private theorem exp_neg_two_pi_I_nat_sub_pi_I (k : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * k - Real.pi * Complex.I) = -1 := by
  rw [sub_eq_add_neg, Complex.exp_add]
  have h1 : Complex.exp (-2 * Real.pi * Complex.I * k) = 1 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * k = (k : ℕ) * (-(2 * Real.pi * Complex.I)) by ring,
      Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_pow]
  have h2 : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [h1, h2, one_mul]

private theorem exp_two_pi_I_nat_add_pi_I (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * k + Real.pi * Complex.I) = -1 := by
  rw [Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * k) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * k = (k : ℕ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [h1, Complex.exp_pi_mul_I, one_mul]

/-- The double-well leading perturbative quantization function (`Bbar = 0`) vanishes at every
harmonic energy `dwHarmonicEnergy sign k p`. -/
theorem dwFredholmDW_dwHarmonicEnergy_zero (sign sign' : Bool) (k : ℕ) (p : ℂ) :
    dwFredholmDW sign' p (dwAbarLeading (dwHarmonicEnergy sign k p)) 0 = 0 := by
  cases sign
  · simp only [dwFredholmDW_apply, dwAbarLeading_apply, dwHarmonicEnergy_apply,
      Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    have hfac : Complex.exp (-Real.pi * Complex.I * p) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) + (1 + p) / 2)))⁻¹ = -1 := by
      rw [← Complex.exp_neg, ← Complex.exp_add]
      convert exp_two_pi_I_nat_add_pi_I k using 2
      ring
    rw [hfac, add_neg_cancel, mul_zero]
  · simp only [dwFredholmDW_apply, dwAbarLeading_apply, dwHarmonicEnergy_apply,
      ↓reduceIte, mul_zero, add_zero]
    have hfac : Complex.exp (-Real.pi * Complex.I * p) *
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) + (1 + -p) / 2)) = -1 := by
      rw [← Complex.exp_add]
      convert exp_neg_two_pi_I_nat_sub_pi_I k using 2
      ring
    rw [hfac, add_neg_cancel, zero_mul]

/-- The triple-well leading perturbative quantization function (`Bbar = 0`) vanishes at every
inner harmonic energy `twInnerHarmonicEnergy k p`. -/
theorem twFredholmDW_twInnerHarmonicEnergy_zero (sign : Bool) (k : ℕ) (p : ℂ) :
    twFredholmDW sign p (dwAbarLeading (twInnerHarmonicEnergy k p)) 0 = 0 := by
  simp only [twFredholmDW_apply, dwAbarLeading_apply, twInnerHarmonicEnergy_apply, mul_zero,
    zero_pow (by norm_num : 2 ≠ 0), add_zero, ite_self]
  have hfac : Complex.exp (Real.pi * Complex.I * p) *
      ((Complex.exp (-2 * Real.pi * Complex.I * ((1 / 2) * ((k : ℂ) + (1 - p) / 2)))) ^ 2)⁻¹ =
      -1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
    convert exp_two_pi_I_nat_add_pi_I k using 2
    ring
  rw [hfac, add_neg_cancel, mul_zero]

/-- The triple-well leading perturbative quantization function (`Bbar = 0`) vanishes at every
outer harmonic energy `twOuterHarmonicEnergy k p`. -/
theorem twFredholmDW_twOuterHarmonicEnergy_zero (sign : Bool) (k : ℕ) (p : ℂ) :
    twFredholmDW sign p (dwAbarLeading (twOuterHarmonicEnergy k p)) 0 = 0 := by
  simp only [twFredholmDW_apply, dwAbarLeading_apply, twOuterHarmonicEnergy_apply, mul_zero,
    zero_pow (by norm_num : 2 ≠ 0), add_zero, ite_self]
  have hfac : Complex.exp (Real.pi * Complex.I * p) *
      Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) + (1 + p) / 2)) = -1 := by
    rw [← Complex.exp_add]
    convert exp_neg_two_pi_I_nat_sub_pi_I k using 2
    ring
  rw [hfac, add_neg_cancel, zero_pow (by norm_num : 2 ≠ 0), zero_mul]

/-- The double-well polygamma auxiliary function `Φ_n(k, p)` used in the `O(𝔅₀²)` energy shift.
-/
def dwPolygammaPhi (n : ℤ) (k : ℕ) (p ℏ : ℂ) : ℂ :=
  (Complex.polygamma 0 (1 + k) + Complex.polygamma 0 (1 + k - p)) / 2 +
    Complex.log (ℏ / 2) + Real.pi * n * Complex.I

/-- Definitional unfolding of `dwPolygammaPhi`. -/
theorem dwPolygammaPhi_def :
    dwPolygammaPhi = fun (n : ℤ) (k : ℕ) p ℏ ↦
      (Complex.polygamma 0 (1 + k) + Complex.polygamma 0 (1 + k - p)) / 2 +
        Complex.log (ℏ / 2) + Real.pi * n * Complex.I :=
  (rfl)

@[simp, grind =]
theorem dwPolygammaPhi_apply (n : ℤ) (k : ℕ) (p ℏ : ℂ) :
    dwPolygammaPhi n k p ℏ =
      (Complex.digamma (1 + k) + Complex.digamma (1 + k - p)) / 2 +
        Complex.log (ℏ / 2) + Real.pi * n * Complex.I := by
  rw [dwPolygammaPhi_def]
  simp only [Complex.polygamma_zero]

/-- Polygamma form of `dwPolygammaPhi`. -/
theorem dwPolygammaPhi_eq_polygamma (n : ℤ) (k : ℕ) (p ℏ : ℂ) :
    dwPolygammaPhi n k p ℏ =
      (Complex.polygamma 0 (1 + k) + Complex.polygamma 0 (1 + k - p)) / 2 +
        Complex.log (ℏ / 2) + Real.pi * n * Complex.I :=
  (rfl)

/-- The triple-well inner-vacuum polygamma auxiliary function `Ψ^{(1)}_n(k, p)`. -/
def twPolygammaPsi1 (n : ℤ) (k : ℕ) (p ℏ : ℂ) : ℂ :=
  2 * Complex.polygamma 0 (1 + k) +
    Complex.polygamma 0 (3 / 4 + (k : ℂ) / 2 - 3 * p / 4) +
    Complex.log 2 + 3 * Complex.log ℏ + Real.pi * n * Complex.I

/-- Definitional unfolding of `twPolygammaPsi1`. -/
theorem twPolygammaPsi1_def :
    twPolygammaPsi1 = fun (n : ℤ) (k : ℕ) p ℏ ↦
      2 * Complex.polygamma 0 (1 + k) +
        Complex.polygamma 0 (3 / 4 + (k : ℂ) / 2 - 3 * p / 4) +
        Complex.log 2 + 3 * Complex.log ℏ + Real.pi * n * Complex.I :=
  (rfl)

@[simp, grind =]
theorem twPolygammaPsi1_apply (n : ℤ) (k : ℕ) (p ℏ : ℂ) :
    twPolygammaPsi1 n k p ℏ =
      2 * Complex.digamma (1 + k) +
        Complex.digamma (3 / 4 + (k : ℂ) / 2 - 3 * p / 4) +
        Complex.log 2 + 3 * Complex.log ℏ + Real.pi * n * Complex.I := by
  rw [twPolygammaPsi1_def]
  simp only [Complex.polygamma_zero]

/-- Polygamma form of `twPolygammaPsi1`. -/
theorem twPolygammaPsi1_eq_polygamma (n : ℤ) (k : ℕ) (p ℏ : ℂ) :
    twPolygammaPsi1 n k p ℏ =
      2 * Complex.polygamma 0 (1 + k) +
        Complex.polygamma 0 (3 / 4 + (k : ℂ) / 2 - 3 * p / 4) +
        Complex.log 2 + 3 * Complex.log ℏ + Real.pi * n * Complex.I :=
  (rfl)

/-- Simplification of `twPolygammaPsi1` under the parameterization `p = (2 * q + 1) / 3`. -/
theorem twPolygammaPsi1_twParamOfQ (n : ℤ) (k : ℕ) (q ℏ : ℂ) :
    twPolygammaPsi1 n k (twParamOfQ q) ℏ =
      2 * Complex.polygamma 0 (1 + k) +
        Complex.polygamma 0 (1 / 2 + (k : ℂ) / 2 - q / 2) +
        Complex.log 2 + 3 * Complex.log ℏ + Real.pi * n * Complex.I := by
  rw [twPolygammaPsi1_eq_polygamma, twParamOfQ_apply]
  have harg : 3 / 4 + (k : ℂ) / 2 - 3 * ((2 * q + 1) / 3) / 4 = 1 / 2 + (k : ℂ) / 2 - q / 2 := by
    ring
  rw [harg]

/-- The triple-well outer-vacua polygamma auxiliary function `Ψ^{(2)}_n(k, p)`. -/
def twPolygammaPsi2 (n : ℤ) (k : ℕ) (p ℏ : ℂ) : ℂ :=
  Complex.polygamma 0 (1 + k) +
    2 * Complex.polygamma 0 (3 / 2 + 2 * (k : ℂ) + 3 * p / 2) +
    Complex.log 2 + 3 * Complex.log ℏ + Real.pi * n * Complex.I

/-- Definitional unfolding of `twPolygammaPsi2`. -/
theorem twPolygammaPsi2_def :
    twPolygammaPsi2 = fun (n : ℤ) (k : ℕ) p ℏ ↦
      Complex.polygamma 0 (1 + k) +
        2 * Complex.polygamma 0 (3 / 2 + 2 * (k : ℂ) + 3 * p / 2) +
        Complex.log 2 + 3 * Complex.log ℏ + Real.pi * n * Complex.I :=
  (rfl)

@[simp, grind =]
theorem twPolygammaPsi2_apply (n : ℤ) (k : ℕ) (p ℏ : ℂ) :
    twPolygammaPsi2 n k p ℏ =
      Complex.digamma (1 + k) +
        2 * Complex.digamma (3 / 2 + 2 * (k : ℂ) + 3 * p / 2) +
        Complex.log 2 + 3 * Complex.log ℏ + Real.pi * n * Complex.I := by
  rw [twPolygammaPsi2_def]
  simp only [Complex.polygamma_zero]

/-- Polygamma form of `twPolygammaPsi2`. -/
theorem twPolygammaPsi2_eq_polygamma (n : ℤ) (k : ℕ) (p ℏ : ℂ) :
    twPolygammaPsi2 n k p ℏ =
      Complex.polygamma 0 (1 + k) +
        2 * Complex.polygamma 0 (3 / 2 + 2 * (k : ℂ) + 3 * p / 2) +
        Complex.log 2 + 3 * Complex.log ℏ + Real.pi * n * Complex.I :=
  (rfl)

/-- Simplification of `twPolygammaPsi2` under the parameterization `p = (2 * q + 1) / 3`. -/
theorem twPolygammaPsi2_twParamOfQ (n : ℤ) (k : ℕ) (q ℏ : ℂ) :
    twPolygammaPsi2 n k (twParamOfQ q) ℏ =
      Complex.polygamma 0 (1 + k) +
        2 * Complex.polygamma 0 (2 + 2 * (k : ℂ) + q) +
        Complex.log 2 + 3 * Complex.log ℏ + Real.pi * n * Complex.I := by
  rw [twPolygammaPsi2_eq_polygamma, twParamOfQ_apply]
  have harg : 3 / 2 + 2 * (k : ℂ) + 3 * ((2 * q + 1) / 3) / 2 = 2 + 2 * (k : ℂ) + q := by
    ring
  rw [harg]

end Papers.arxiv_2111_05922
