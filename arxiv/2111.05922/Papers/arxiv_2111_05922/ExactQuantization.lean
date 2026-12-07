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

public import Papers.arxiv_2111_05922.Defs
public import PaperLib.Analysis.ODE.WkbRiccati
public import PaperLib.Analysis.ODE.StokesMonodromy
public import PaperLib.Analysis.SpecialFunctions.MellinLogPower
public import PaperLib.Analysis.SpecialFunctions.Racah
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.RingTheory.Derivation.Localization
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.RatFunc.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Exact-WKB Quantization Conditions, DDP Invariance, HTA, and QMI Integrals (arXiv:2111.05922v4)

Formalization of Sections IV, V.A, and V.E of `arXiv:2111.05922v4` under standard Lean axioms:

1. **§IV: WKB Riccati recursion, parity, Wronskian, and Airy Stokes monodromy (Eqs. (34)–(47))**:
   - Instantiation of `ODE.wkbRiccatiCoeff`, `ODE.wkbOdd`, `ODE.wkbEven` on quantum-deformed
     potentials `Q(x, ℏ) = Q₀(x) + ℏ Q₁(x)`, Quantum Hamilton–Jacobi and `S_odd/S_even`
     differential identities, parity laws under `x ↦ -x`, concrete `S_{-1}, S_0, S_1` formulas on
     `RatFunc ℝ` and `LaurentSeries ℝ`, and analytic Wronskian constancy `-2`.
   - Exact `N = 2` matrix evaluations of `ODE.stokesChainPlus` and `ODE.stokesChainMinus` at
     `Complex.I`, entry-by-entry match with Eqs. (44)–(45), exact vanishing equivalence with
     `dwFredholmAiry` (Eq. (46)), and `N = 3` Airy transfer matrices
     `twAiryStokesTransferPlus` / `twAiryStokesTransferMinus` matching `twFredholmAiry`
     (Eq. (47)).
2. **§V.A: Degenerate-Weber cycles, factorization, and DDP invariance (Eqs. (53)–(64))**:
   - Reduction from Airy to degenerate-Weber cycles, the factorized `∏ ε ∈ {-1, 1}` form of
     Eq. (63), and exact DDP resurgence invariance (Eq. (64)) for both Airy and DW determinants.
3. **§V.E: Saddle factorization, log series, HTA, and QMI integrals (Eqs. (132)–(149))**:
   - Perturbative–nonperturbative factorizations (Eqs. (134)–(135)), formal `PowerSeries` log
     expansions (Eqs. (138), (139), (144)) with Euler Gamma reflection bridges
     (Eqs. (142), (144)), hidden topological angle residue and circle contour evaluation
     (Eq. (141)), and exact full-line / half-line quasi-moduli Gamma integrals with
     `upperIncompleteGamma` remainder bounds (Eqs. (143), (145)).

## Formalization Notes

Discrepancies verified directly against `SUSYexactWKB.tex` (`arXiv:2111.05922v4`):
- **Eqs. (44)–(45) vs Eq. (46)**: Substituting `A₂⁻¹` at the second well in `stokesChainPlus` /
  `stokesChainMinus` yields Eqs. (44)–(45) (`A₁ A₂⁻¹ B` and `B`), whereas keeping `A₂` yields
  `A₂ * dwFredholmAiry` (Eq. (46)) and DDP invariance.
- **Eq. (139)**: Printed form omits the `Bbar²/(D₁² D₂)` term beyond linear order in `Bbar` and
  prints `(n)_{2ℓ₂}/(2ℓ₂)!` instead of `(n)_{ℓ₂}/ℓ₂!`.
- **Eq. (144)**: The `${}_3F_2 / Γ(3 - n - 2m)` formula hits nonpositive-integer poles for
  `n + 2m ≥ 3` and requires analytic regularization; the true unregularized coefficient of
  `u^n v^m` is `2/n` (`m = 0`) and `(1/m) * choose (2m + n - 1) n` (`m ≥ 1`).
- **Eq. (145)**: `QMI₁` evaluates to `(2ℏ)^((1+p)/2 - E) Γ((1+p)/2 - E)` (not
  `(2/ℏ)^(E-(1+p)/2)`), and `QMI₂`, `QMI₂_tilde` evaluate to `ℏ^((1-p)/2 - 2E) Γ((1-p)/2 - 2E)`
  (without the extra `2`); restricting to `(0, ∞)` produces the `upperIncompleteGamma` remainder
  `-c^α Γ(-α, c)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_05922

open Finset.HasAntidiagonal

/-! ### §IV: Quantum-Deformed WKB Riccati Recursion, Parity, and Wronskian -/

section WkbRiccatiQuantum

/-- Potential coefficient sequence `Q(x, ℏ) = Q₀ + ℏ Q₁` for a quantum-deformed Schrödinger
operator (`Q 0 = Q₀`, `Q 1 = Q₁`, and `Q (n + 2) = 0`). -/
def quantumDeformedQ {F : Type*} [Zero F] (Q₀ Q₁ : F) : ℕ → F
  | 0 => Q₀
  | 1 => Q₁
  | _ + 2 => 0

/-- Definitional unfolding of `quantumDeformedQ`. -/
theorem quantumDeformedQ_def {F : Type*} [Zero F] (Q₀ Q₁ : F) :
    quantumDeformedQ Q₀ Q₁ = fun n ↦ match n with
      | 0 => Q₀
      | 1 => Q₁
      | _ + 2 => 0 := (rfl)

@[simp, grind =]
theorem quantumDeformedQ_zero {F : Type*} [Zero F] (Q₀ Q₁ : F) :
    quantumDeformedQ Q₀ Q₁ 0 = Q₀ := (rfl)

@[simp, grind =]
theorem quantumDeformedQ_one {F : Type*} [Zero F] (Q₀ Q₁ : F) :
    quantumDeformedQ Q₀ Q₁ 1 = Q₁ := (rfl)

@[simp, grind =]
theorem quantumDeformedQ_succ_succ {F : Type*} [Zero F] (Q₀ Q₁ : F) (n : ℕ) :
    quantumDeformedQ Q₀ Q₁ (n + 2) = 0 := (rfl)

section GenericRiccati

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {F : Type*} [CommRing F] [Algebra 𝕜 F]

/-- Differential identity `2 S_odd S_even + D(S_odd) = 0` specialized to `quantumDeformedQ`. -/
theorem wkbOdd_even_diff_quantumDeformed (D : Derivation 𝕜 F F) (Q₀ Q₁ : F) {s₀ s₀Inv : F}
    (hs₀Inv : s₀ * s₀Inv = 1) (n : ℕ) :
    2 * (∑ q ∈ antidiagonal (n + 1),
      ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv q.1 *
        ODE.wkbEven D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv q.2) +
        D (ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv n) = 0 :=
  ODE.wkbOdd_even_diff_identity D (quantumDeformedQ Q₀ Q₁) hs₀Inv n

/-- Quantum Hamilton–Jacobi identity at order `ℏ^0` (`j = 0`) for `quantumDeformedQ`. -/
theorem quantumHamiltonJacobi_quantumDeformed_zero (D : Derivation 𝕜 F F) (Q₀ Q₁ : F)
    {s₀ s₀Inv : F} (hs₀Inv : s₀ * s₀Inv = 1) :
    (∑ q ∈ antidiagonal 1,
      (ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv q.1 *
          ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv q.2 +
        ODE.wkbEven D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv q.1 *
          ODE.wkbEven D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv q.2)) +
      D (ODE.wkbEven D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 0) = Q₁ := by
  simpa using ODE.quantumHamiltonJacobi_succ D (quantumDeformedQ Q₀ Q₁) hs₀Inv 0

/-- Quantum Hamilton–Jacobi identity at order `ℏ^(j + 1)` (`j ≥ 0`) for `quantumDeformedQ`. -/
theorem quantumHamiltonJacobi_quantumDeformed_succ (D : Derivation 𝕜 F F) (Q₀ Q₁ : F)
    {s₀ s₀Inv : F} (hs₀Inv : s₀ * s₀Inv = 1) (j : ℕ) :
    (∑ q ∈ antidiagonal (j + 2),
      (ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv q.1 *
          ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv q.2 +
        ODE.wkbEven D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv q.1 *
          ODE.wkbEven D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv q.2)) +
      D (ODE.wkbEven D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv (j + 1)) = 0 := by
  simpa using ODE.quantumHamiltonJacobi_succ D (quantumDeformedQ Q₀ Q₁) hs₀Inv (j + 1)

/-- Explicit `ℏ^1` odd coefficient `S_{odd, 1}` (index `2` of `ODE.wkbOdd`) for
`quantumDeformedQ`. -/
theorem wkbOdd_quantumDeformed_two (D : Derivation 𝕜 F F) (Q₀ Q₁ : F) {s₀ s₀Inv : F}
    (hs₀Inv : s₀ * s₀Inv = 1) :
    ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 2 =
      -(2 : 𝕜)⁻¹ • (s₀Inv * (D (ODE.wkbEven D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 1) +
        ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 1 ^ 2 +
        ODE.wkbEven D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 1 ^ 2)) := by
  have hqh := quantumHamiltonJacobi_quantumDeformed_succ D Q₀ Q₁ hs₀Inv 0
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hqh
  simp only [ODE.wkbOdd_zero, ODE.wkbEven_zero, mul_zero, zero_mul, add_zero, zero_add] at hqh
  have h2 : 2 * s₀ * ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 2 =
      -(D (ODE.wkbEven D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 1) +
        ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 1 ^ 2 +
        ODE.wkbEven D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 1 ^ 2) := by
    linear_combination hqh
  have hmul : s₀Inv * (2 * s₀ * ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 2) =
      (2 : 𝕜) • ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 2 := by
    calc s₀Inv * (2 * s₀ * ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 2)
        = 2 * ((s₀ * s₀Inv) * ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 2) := by ring
      _ = (2 : 𝕜) • ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv 2 := by
          rw [hs₀Inv, one_mul, Algebra.smul_def, map_ofNat]
  have hact := congrArg (fun y ↦ (2 : 𝕜)⁻¹ • (s₀Inv * y)) h2
  rw [hmul, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0), one_smul] at hact
  exact hact.trans (by rw [mul_neg, smul_neg, ← neg_smul])

/-- Reflection law for `ODE.wkbRiccatiCoeff`: if `σ : F →ₐ[𝕜] F` anticommutes with `D`, then
`-σ (S⁺ n)` solves the Riccati recurrence for `σ ∘ Q` starting at `-σ s₀`. -/
theorem neg_map_wkbRiccatiCoeff_of_anticomm (D : Derivation 𝕜 F F) (σ : F →ₐ[𝕜] F)
    (hD : ∀ f : F, D (σ f) = -σ (D f)) (Q : ℕ → F) {s₀ s₀Inv : F}
    (hs₀Inv : s₀ * s₀Inv = 1) (n : ℕ) :
    -σ (ODE.wkbRiccatiCoeff D Q s₀ s₀Inv n) =
      ODE.wkbRiccatiCoeff D (fun m ↦ σ (Q m)) (-σ s₀) (-σ s₀Inv) n := by
  have hsNeg : (-σ s₀) * (-σ s₀Inv) = 1 := by
    rw [neg_mul_neg, ← map_mul, hs₀Inv, map_one]
  refine ODE.eq_wkbRiccatiCoeff_of_recurrence D (fun m ↦ σ (Q m)) hsNeg
    (T := fun m ↦ -σ (ODE.wkbRiccatiCoeff D Q s₀ s₀Inv m)) (by simp) (fun m ↦ ?_) n
  have hrec := congrArg σ (ODE.wkbRiccatiCoeff_recurrence D Q hs₀Inv m)
  rw [map_add, map_sum] at hrec
  simp only [map_mul] at hrec
  simpa [map_neg, hD, neg_neg, neg_mul_neg] using hrec

/-- Odd parity of `wkbOdd` and `wkbEven` under `x ↦ -x` when `Q` is even (`σ (Q n) = Q n`) and
`s₀` is odd (`σ s₀ = -s₀`), as in the triple-well superpotential. -/
theorem wkbOdd_even_parity_of_even_Q_odd_s0 (D : Derivation 𝕜 F F) (σ : F →ₐ[𝕜] F)
    (hD : ∀ f : F, D (σ f) = -σ (D f)) (Q : ℕ → F) (hQ : ∀ m, σ (Q m) = Q m)
    {s₀ s₀Inv : F} (hs₀Inv : s₀ * s₀Inv = 1) (hs₀ : σ s₀ = -s₀) (hs₀Inv' : σ s₀Inv = -s₀Inv)
    (n : ℕ) :
    σ (ODE.wkbOdd D Q s₀ s₀Inv n) = -ODE.wkbOdd D Q s₀ s₀Inv n ∧
      σ (ODE.wkbEven D Q s₀ s₀Inv n) = -ODE.wkbEven D Q s₀ s₀Inv n := by
  have hP := neg_map_wkbRiccatiCoeff_of_anticomm D σ hD Q hs₀Inv n
  have hM := neg_map_wkbRiccatiCoeff_of_anticomm D σ hD Q (s₀ := -s₀) (s₀Inv := -s₀Inv)
    (by simpa [neg_mul_neg] using hs₀Inv) n
  have hQeq : (fun m ↦ σ (Q m)) = Q := funext hQ
  rw [hQeq] at hP hM
  rw [hs₀, hs₀Inv', neg_neg, neg_neg] at hP
  rw [map_neg, map_neg, hs₀, hs₀Inv', neg_neg, neg_neg] at hM
  have hp : σ (ODE.wkbRiccatiCoeff D Q s₀ s₀Inv n) = -ODE.wkbRiccatiCoeff D Q s₀ s₀Inv n :=
    neg_eq_iff_eq_neg.mp hP
  have hm : σ (ODE.wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n) =
      -ODE.wkbRiccatiCoeff D Q (-s₀) (-s₀Inv) n := neg_eq_iff_eq_neg.mp hM
  constructor
  · rw [ODE.wkbOdd_apply, map_smul, map_sub, hp, hm, ← smul_neg]; congr 1; ring
  · rw [ODE.wkbEven_apply, map_smul, map_add, hp, hm, ← smul_neg]; congr 1; ring

/-- Double-well-type parity under `x ↦ -x` when `Q₀` is even, `Q₁` is odd, and `s₀` is even:
reflecting `x ↦ -x` maps `S_odd(Q₁) ↦ S_odd(-Q₁)` and `S_even(Q₁) ↦ -S_even(-Q₁)`. -/
theorem wkbOdd_even_parity_of_even_Q0_odd_Q1 (D : Derivation 𝕜 F F) (σ : F →ₐ[𝕜] F)
    (hD : ∀ f : F, D (σ f) = -σ (D f)) (Q₀ Q₁ : F)
    (hQ₀ : σ Q₀ = Q₀) (hQ₁ : σ Q₁ = -Q₁)
    {s₀ s₀Inv : F} (hs₀Inv : s₀ * s₀Inv = 1) (hs₀ : σ s₀ = s₀) (hs₀Inv' : σ s₀Inv = s₀Inv)
    (n : ℕ) :
    σ (ODE.wkbOdd D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv n) =
        ODE.wkbOdd D (quantumDeformedQ Q₀ (-Q₁)) s₀ s₀Inv n ∧
      σ (ODE.wkbEven D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv n) =
        -ODE.wkbEven D (quantumDeformedQ Q₀ (-Q₁)) s₀ s₀Inv n := by
  have hQeq : (fun m ↦ σ (quantumDeformedQ Q₀ Q₁ m)) = quantumDeformedQ Q₀ (-Q₁) := by
    funext m; rcases m with _ | _ | k <;> simp [hQ₀, hQ₁]
  have hP := neg_map_wkbRiccatiCoeff_of_anticomm D σ hD (quantumDeformedQ Q₀ Q₁) hs₀Inv n
  have hM := neg_map_wkbRiccatiCoeff_of_anticomm D σ hD (quantumDeformedQ Q₀ Q₁)
    (s₀ := -s₀) (s₀Inv := -s₀Inv) (by simpa [neg_mul_neg] using hs₀Inv) n
  rw [hQeq] at hP hM
  rw [hs₀, hs₀Inv'] at hP
  rw [map_neg, map_neg, hs₀, hs₀Inv', neg_neg, neg_neg] at hM
  have hp : σ (ODE.wkbRiccatiCoeff D (quantumDeformedQ Q₀ Q₁) s₀ s₀Inv n) =
      -ODE.wkbRiccatiCoeff D (quantumDeformedQ Q₀ (-Q₁)) (-s₀) (-s₀Inv) n :=
    neg_eq_iff_eq_neg.mp hP
  have hm : σ (ODE.wkbRiccatiCoeff D (quantumDeformedQ Q₀ Q₁) (-s₀) (-s₀Inv) n) =
      -ODE.wkbRiccatiCoeff D (quantumDeformedQ Q₀ (-Q₁)) s₀ s₀Inv n :=
    neg_eq_iff_eq_neg.mp hM
  constructor
  · rw [ODE.wkbOdd_apply, ODE.wkbOdd_apply, map_smul, map_sub, hp, hm]; congr 1; ring
  · rw [ODE.wkbEven_apply, ODE.wkbEven_apply, map_smul, map_add, hp, hm, ← smul_neg]
    congr 1; ring

end GenericRiccati

/-! #### Concrete `RatFunc ℝ` and `LaurentSeries ℝ` computations for DW and TW at `E = 0` -/

open scoped Polynomial nonZeroDivisors

/-- Canonical `ℝ`-derivation `d/dX` on `RatFunc ℝ`, obtained by extending `Polynomial.derivative'`
to the localization `RatFunc ℝ` via `Derivation.extendOfIsLocalization`. -/
def ratFuncDeriv : Derivation ℝ (RatFunc ℝ) (RatFunc ℝ) :=
  ((Algebra.linearMap ℝ[X] (RatFunc ℝ)).compDer Polynomial.derivative').extendOfIsLocalization
    (nonZeroDivisors ℝ[X])

/-- Definitional unfolding of `ratFuncDeriv`. -/
theorem ratFuncDeriv_def :
    ratFuncDeriv =
      ((Algebra.linearMap ℝ[X] (RatFunc ℝ)).compDer Polynomial.derivative').extendOfIsLocalization
        (nonZeroDivisors ℝ[X]) :=
  (rfl)

@[simp]
theorem ratFuncDeriv_X : ratFuncDeriv (RatFunc.X : RatFunc ℝ) = 1 := by
  have hX : (RatFunc.X : RatFunc ℝ) = algebraMap ℝ[X] (RatFunc ℝ) Polynomial.X := rfl
  rw [hX, ratFuncDeriv_def, Derivation.extendOfIsLocalization_algebraMap]
  simp

@[simp]
theorem ratFuncDeriv_C (c : ℝ) : ratFuncDeriv (RatFunc.C c) = 0 := by
  have hC : (RatFunc.C c : RatFunc ℝ) = algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C c) := rfl
  rw [hC, ratFuncDeriv_def, Derivation.extendOfIsLocalization_algebraMap]
  simp

private lemma ratFunc_X_sq :
    ratFuncDeriv (RatFunc.X ^ 2 : RatFunc ℝ) = 2 * RatFunc.X := by
  rw [ratFuncDeriv.leibniz_pow, ratFuncDeriv_X]
  simp [nsmul_eq_mul]

private lemma ratFunc_X_cube :
    ratFuncDeriv (RatFunc.X ^ 3 : RatFunc ℝ) = 3 * RatFunc.X ^ 2 := by
  rw [ratFuncDeriv.leibniz_pow, ratFuncDeriv_X]
  simp [nsmul_eq_mul]

private lemma ratFuncDeriv_ofNat_mul (n : ℕ) (f : RatFunc ℝ) :
    ratFuncDeriv ((n : RatFunc ℝ) * f) = (n : RatFunc ℝ) * ratFuncDeriv f := by
  rw [ratFuncDeriv.leibniz, Derivation.map_natCast, smul_zero, add_zero, smul_eq_mul]

private lemma ratFuncDeriv_C_mul (c : ℝ) (f : RatFunc ℝ) :
    ratFuncDeriv (RatFunc.C c * f) = RatFunc.C c * ratFuncDeriv f := by
  rw [ratFuncDeriv.leibniz, ratFuncDeriv_C, smul_zero, add_zero, smul_eq_mul]

private lemma dwRatS0_ne_zero : (RatFunc.X ^ 2 - RatFunc.C (1 / 4 : ℝ) : RatFunc ℝ) ≠ 0 := by
  intro h
  have hd := congrArg ratFuncDeriv h
  rw [map_sub, ratFuncDeriv_C, sub_zero, ratFunc_X_sq, map_zero] at hd
  have hd2 := congrArg ratFuncDeriv hd
  rw [show (2 : RatFunc ℝ) = ((2 : ℕ) : RatFunc ℝ) by norm_num, ratFuncDeriv_ofNat_mul,
    ratFuncDeriv_X, mul_one, map_zero] at hd2
  exact (by norm_num : (2 : RatFunc ℝ) ≠ 0) hd2

private lemma twRatS0_ne_zero :
    (RatFunc.C (1 / 2 : ℝ) * RatFunc.X * (RatFunc.X ^ 2 - 1) : RatFunc ℝ) ≠ 0 := by
  intro h
  have h2 : (RatFunc.C (2 : ℝ) : RatFunc ℝ) * RatFunc.C (1 / 2 : ℝ) = 1 := by
    rw [← map_mul]; norm_num
  have hx : (RatFunc.X ^ 3 - RatFunc.X : RatFunc ℝ) = 0 := by
    have hmul : (RatFunc.C (2 : ℝ) : RatFunc ℝ) *
        (RatFunc.C (1 / 2 : ℝ) * RatFunc.X * (RatFunc.X ^ 2 - 1)) = 0 := by
      rw [h, mul_zero]
    linear_combination hmul - (RatFunc.X ^ 3 - RatFunc.X) * h2
  have d1 := congrArg ratFuncDeriv hx
  rw [map_sub, ratFunc_X_cube, ratFuncDeriv_X, map_zero] at d1
  have d2 := congrArg ratFuncDeriv d1
  rw [map_sub, show (3 : RatFunc ℝ) = ((3 : ℕ) : RatFunc ℝ) by norm_num, ratFuncDeriv_ofNat_mul,
    ratFunc_X_sq, Derivation.map_one_eq_zero, sub_zero, map_zero] at d2
  have d3 := congrArg ratFuncDeriv d2
  rw [ratFuncDeriv_ofNat_mul,
    show (2 : RatFunc ℝ) = ((2 : ℕ) : RatFunc ℝ) by norm_num, ratFuncDeriv_ofNat_mul,
    ratFuncDeriv_X, mul_one, map_zero] at d3
  exact (by norm_num : (3 : RatFunc ℝ) * 2 ≠ 0) d3

/-- Explicit `S_{-1}, S_{\mathrm{odd},0}, S_{\mathrm{even},0}, S_{\mathrm{odd},1}` formulas on
`RatFunc ℝ` for the canonical double-well potential at `E = 0` (`s₀ = X² - 1/4`, `Q₁ = 2 p X`). -/
theorem dwRatFunc_wkb_coeffs (p : ℝ) :
    let s₀ : RatFunc ℝ := RatFunc.X ^ 2 - RatFunc.C (1 / 4 : ℝ)
    let Q := quantumDeformedQ (s₀ ^ 2) (RatFunc.C (2 * p) * RatFunc.X)
    ODE.wkbOdd ratFuncDeriv Q s₀ s₀⁻¹ 0 = s₀ ∧
      ODE.wkbOdd ratFuncDeriv Q s₀ s₀⁻¹ 1 = RatFunc.C p * RatFunc.X / s₀ ∧
      ODE.wkbEven ratFuncDeriv Q s₀ s₀⁻¹ 1 = -RatFunc.X / s₀ ∧
      ODE.wkbOdd ratFuncDeriv Q s₀ s₀⁻¹ 2 =
        -(RatFunc.C (p ^ 2 + 2) * RatFunc.X ^ 2 + RatFunc.C (1 / 4 : ℝ)) / (2 * s₀ ^ 3) := by
  intro s₀ Q
  have hs0 : s₀ ≠ 0 := dwRatS0_ne_zero
  have hsInv : s₀ * s₀⁻¹ = 1 := mul_inv_cancel₀ hs0
  have hDs0 : ratFuncDeriv s₀ = 2 * RatFunc.X := by
    change ratFuncDeriv (RatFunc.X ^ 2 - RatFunc.C (1 / 4 : ℝ)) = 2 * RatFunc.X
    rw [map_sub, ratFuncDeriv_C, sub_zero, ratFunc_X_sq]
  have h2C : (2 : RatFunc ℝ) = RatFunc.C 2 := (map_ofNat RatFunc.C 2).symm
  have hhalf : (algebraMap ℝ (RatFunc ℝ)) (2 : ℝ)⁻¹ = (2 : RatFunc ℝ)⁻¹ := by
    change RatFunc.C (2 : ℝ)⁻¹ = (2 : RatFunc ℝ)⁻¹; rw [map_inv₀, ← h2C]
  have hodd1 : ODE.wkbOdd ratFuncDeriv Q s₀ s₀⁻¹ 1 = RatFunc.C p * RatFunc.X / s₀ := by
    rw [ODE.wkbOdd_one]
    dsimp only [Q]
    rw [quantumDeformedQ_one, Algebra.smul_def, hhalf,
      show RatFunc.C (2 * p) = 2 * RatFunc.C p by rw [h2C, ← map_mul]]
    field_simp [hs0]
  have heven1 : ODE.wkbEven ratFuncDeriv Q s₀ s₀⁻¹ 1 = -RatFunc.X / s₀ := by
    rw [ODE.wkbEven_one, hDs0, neg_smul, Algebra.smul_def, hhalf]
    field_simp [hs0]
  have hDeven1 : ratFuncDeriv (-RatFunc.X / s₀) =
      (RatFunc.X ^ 2 + RatFunc.C (1 / 4 : ℝ)) / s₀ ^ 2 := by
    have hq := ratFuncDeriv.leibniz_div (-RatFunc.X) s₀
    simp only [smul_eq_mul, map_neg, ratFuncDeriv_X, hDs0] at hq
    rw [hq]; field_simp [hs0]
    have hd : s₀ = RatFunc.X ^ 2 - RatFunc.C (1 / 4 : ℝ) := rfl
    rw [hd]; ring
  refine ⟨ODE.wkbOdd_zero _ _ _ _, hodd1, heven1, ?_⟩
  rw [wkbOdd_quantumDeformed_two ratFuncDeriv _ _ hsInv, hodd1, heven1, hDeven1, neg_smul,
    Algebra.smul_def, hhalf, show RatFunc.C (p ^ 2 + 2) = RatFunc.C p ^ 2 + 2 by
      rw [map_add, map_pow, map_ofNat]]
  field_simp [hs0]
  ring

/-- Explicit `S_{-1}, S_{\mathrm{odd},0}, S_{\mathrm{even},0}` formulas on `RatFunc ℝ` for the
canonical triple-well potential at `E = 0` (`s₀ = (1/2) X (X² - 1)`). -/
theorem twRatFunc_wkb_coeffs (p : ℝ) :
    let s₀ : RatFunc ℝ := RatFunc.C (1 / 2 : ℝ) * RatFunc.X * (RatFunc.X ^ 2 - 1)
    let W'' : RatFunc ℝ := RatFunc.C (3 / 2 : ℝ) * RatFunc.X ^ 2 - RatFunc.C (1 / 2 : ℝ)
    let Q := quantumDeformedQ (s₀ ^ 2) (RatFunc.C p * W'')
    ODE.wkbOdd ratFuncDeriv Q s₀ s₀⁻¹ 0 = s₀ ∧
      ODE.wkbOdd ratFuncDeriv Q s₀ s₀⁻¹ 1 = RatFunc.C p * W'' / (2 * s₀) ∧
      ODE.wkbEven ratFuncDeriv Q s₀ s₀⁻¹ 1 = -W'' / (2 * s₀) := by
  intro s₀ W'' Q
  have hs0 : s₀ ≠ 0 := twRatS0_ne_zero
  have hDs0 : ratFuncDeriv s₀ = W'' := by
    change ratFuncDeriv (RatFunc.C (1 / 2 : ℝ) * RatFunc.X * (RatFunc.X ^ 2 - 1)) =
      RatFunc.C (3 / 2 : ℝ) * RatFunc.X ^ 2 - RatFunc.C (1 / 2 : ℝ)
    rw [mul_assoc, ratFuncDeriv_C_mul, ratFuncDeriv.leibniz, ratFuncDeriv_X,
      map_sub, ratFunc_X_sq, Derivation.map_one_eq_zero, sub_zero, smul_eq_mul, smul_eq_mul,
      show RatFunc.C (3 / 2 : ℝ) = RatFunc.C (1 / 2 : ℝ) * 3 by
        rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num, map_mul, map_ofNat]]
    ring
  have h2C : (2 : RatFunc ℝ) = RatFunc.C 2 := (map_ofNat RatFunc.C 2).symm
  have hhalf : (algebraMap ℝ (RatFunc ℝ)) (2 : ℝ)⁻¹ = (2 : RatFunc ℝ)⁻¹ := by
    change RatFunc.C (2 : ℝ)⁻¹ = (2 : RatFunc ℝ)⁻¹; rw [map_inv₀, ← h2C]
  refine ⟨ODE.wkbOdd_zero _ _ _ _, ?_, ?_⟩
  · rw [ODE.wkbOdd_one]; dsimp only [Q]
    rw [quantumDeformedQ_one, Algebra.smul_def, hhalf]; field_simp [hs0]
  · rw [ODE.wkbEven_one, hDs0, neg_smul, Algebra.smul_def, hhalf]; field_simp [hs0]

private noncomputable def laurentDerivReal :
    @Derivation ℝ (LaurentSeries ℝ) (LaurentSeries ℝ) _ _ _ _ _ Algebra.toModule :=
  @Derivation.mk ℝ (LaurentSeries ℝ) (LaurentSeries ℝ) _ _ _ _ _ Algebra.toModule
    (@LinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) (LaurentSeries ℝ) (LaurentSeries ℝ) _ _
      Algebra.toModule Algebra.toModule
      ⟨fun f ↦ LaurentSeries.derivative ℝ f,
       fun f g ↦ (LaurentSeries.derivative ℝ).map_add f g⟩
      (fun c f ↦ by
        simp only [RingHom.id_apply]
        rw [@Algebra.smul_def ℝ (LaurentSeries ℝ) _ _ _,
          @Algebra.smul_def ℝ (LaurentSeries ℝ) _ _ _,
          TauCeti.laurentSeries_algebraMap_mul_eq_smul,
          TauCeti.laurentSeries_algebraMap_mul_eq_smul]
        exact map_smul (LaurentSeries.derivative ℝ) c f))
    (by
      change LaurentSeries.derivative ℝ 1 = 0
      rw [← TauCeti.laurentSeriesDerivation_apply]
      exact (TauCeti.laurentSeriesDerivation ℝ).map_one_eq_zero)
    (fun f g ↦ by
      change LaurentSeries.derivative ℝ (f * g) =
        f • LaurentSeries.derivative ℝ g + g • LaurentSeries.derivative ℝ f
      rw [smul_eq_mul, smul_eq_mul, LaurentSeries.derivative_mul]
      ring)

private theorem laurentDerivReal_apply (f : LaurentSeries ℝ) :
    laurentDerivReal f = LaurentSeries.derivative ℝ f := rfl

/-- Local formal Laurent series residue of `S_{odd, 0}` at any simple zero of `W'` (`W'(x₀ + u) =
u * u_unit` with `constantCoeff u_unit ≠ 0`): the `u⁻¹` coefficient of `ODE.wkbOdd` at index `1`
equals `p / 2`, giving `Res = p / 2` in Eq. (51) and Eq. (141). -/
theorem laurent_wkbOdd_one_coeff_neg_one (p : ℝ) (u : PowerSeries ℝ)
    (hu : PowerSeries.constantCoeff u ≠ 0)
    (D : @Derivation ℝ (LaurentSeries ℝ) (LaurentSeries ℝ) _ _ _ _ _ Algebra.toModule)
    (hD : ∀ f : LaurentSeries ℝ, D f = LaurentSeries.derivative ℝ f) :
    let s₀ : LaurentSeries ℝ := HahnSeries.ofPowerSeries ℤ ℝ (PowerSeries.X * u)
    let Q₁ : LaurentSeries ℝ := HahnSeries.C p * D s₀
    (ODE.wkbOdd D (quantumDeformedQ (s₀ ^ 2) Q₁) s₀ s₀⁻¹ 1).coeff (-1) = p / 2 := by
  intro s₀ Q₁
  obtain ⟨uUnit, huEq⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu)
  have hs0_eq : s₀ = HahnSeries.single (1 : ℤ) (1 : ℝ) * (u : LaurentSeries ℝ) := by
    change ((PowerSeries.X * u : PowerSeries ℝ) : LaurentSeries ℝ) =
      HahnSeries.single (1 : ℤ) (1 : ℝ) * (u : LaurentSeries ℝ)
    rw [PowerSeries.coe_mul, PowerSeries.coe_X]
  let uInv : LaurentSeries ℝ := ((↑uUnit⁻¹ : PowerSeries ℝ) : LaurentSeries ℝ)
  let s₀InvCandidate : LaurentSeries ℝ := HahnSeries.single (-1 : ℤ) (1 : ℝ) * uInv
  have hu_mul : (u : LaurentSeries ℝ) * uInv = 1 := by
    rw [← huEq, ← PowerSeries.coe_mul, Units.mul_inv, PowerSeries.coe_one]
  have hs0Inv_eq : s₀ * s₀InvCandidate = 1 := by
    rw [hs0_eq, show HahnSeries.single (1 : ℤ) (1 : ℝ) * (u : LaurentSeries ℝ) *
      (HahnSeries.single (-1 : ℤ) (1 : ℝ) * uInv) =
      (HahnSeries.single (1 : ℤ) (1 : ℝ) * HahnSeries.single (-1 : ℤ) (1 : ℝ)) *
      ((u : LaurentSeries ℝ) * uInv) by ring,
      HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one, hu_mul,
      one_mul]
  have hs0_inv : s₀⁻¹ = s₀InvCandidate := inv_eq_of_mul_eq_one_right hs0Inv_eq
  have hDs0_ps : D s₀ =
      ((PowerSeries.derivative (PowerSeries.X * u) : PowerSeries ℝ) : LaurentSeries ℝ) := by
    rw [hD s₀]; exact (PowerSeries.coe_derivative (PowerSeries.X * u)).symm
  have hderiv_ps : PowerSeries.derivative (PowerSeries.X * u) =
      u + PowerSeries.X * PowerSeries.derivative u := by
    rw [PowerSeries.derivative.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul,
      mul_one, add_comm]
  have hprod : s₀⁻¹ * D s₀ = HahnSeries.single (-1 : ℤ) (1 : ℝ) +
      ((↑uUnit⁻¹ * PowerSeries.derivative u : PowerSeries ℝ) : LaurentSeries ℝ) := by
    rw [hs0_inv, hDs0_ps, hderiv_ps, PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_X]
    calc s₀InvCandidate * ((u : LaurentSeries ℝ) + HahnSeries.single (1 : ℤ) (1 : ℝ) *
            ((PowerSeries.derivative u : PowerSeries ℝ) : LaurentSeries ℝ))
        = HahnSeries.single (-1 : ℤ) (1 : ℝ) * ((u : LaurentSeries ℝ) * uInv) +
            (HahnSeries.single (-1 : ℤ) (1 : ℝ) * HahnSeries.single (1 : ℤ) (1 : ℝ)) *
              (uInv * ((PowerSeries.derivative u : PowerSeries ℝ) : LaurentSeries ℝ)) := by
          simp only [s₀InvCandidate]; ring
      _ = HahnSeries.single (-1 : ℤ) (1 : ℝ) +
            ((↑uUnit⁻¹ * PowerSeries.derivative u : PowerSeries ℝ) : LaurentSeries ℝ) := by
          rw [hu_mul, mul_one, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
            HahnSeries.single_zero_one, one_mul, PowerSeries.coe_mul]
  have hcoeff1 : (s₀⁻¹ * D s₀).coeff (-1) = 1 := by
    rw [hprod, HahnSeries.coeff_add, HahnSeries.coeff_single_same, PowerSeries.coeff_coe]
    simp
  rw [ODE.wkbOdd_one]; dsimp only [Q₁]; rw [quantumDeformedQ_one]
  rw [@Algebra.smul_def ℝ (LaurentSeries ℝ) _ _ _,
    show HahnSeries.C p = algebraMap ℝ (LaurentSeries ℝ) p by
      rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C],
    show algebraMap ℝ (LaurentSeries ℝ) (2 : ℝ)⁻¹ *
        (s₀⁻¹ * (algebraMap ℝ (LaurentSeries ℝ) p * D s₀)) =
      algebraMap ℝ (LaurentSeries ℝ) ((2 : ℝ)⁻¹ * p) * (s₀⁻¹ * D s₀) by
      rw [map_mul]; ring,
    TauCeti.LaurentSeries.coeff_algebraMap_mul, hcoeff1]
  ring

/-- Non-vacuity existence witness for `laurent_wkbOdd_one_coeff_neg_one`. -/
theorem laurent_wkbOdd_one_coeff_neg_one_exists (p : ℝ) (u : PowerSeries ℝ)
    (hu : PowerSeries.constantCoeff u ≠ 0) :
    ∃ D : @Derivation ℝ (LaurentSeries ℝ) (LaurentSeries ℝ) _ _ _ _ _ Algebra.toModule,
      (∀ f : LaurentSeries ℝ, D f = LaurentSeries.derivative ℝ f) ∧
        let s₀ : LaurentSeries ℝ := HahnSeries.ofPowerSeries ℤ ℝ (PowerSeries.X * u)
        let Q₁ : LaurentSeries ℝ := HahnSeries.C p * D s₀
        (ODE.wkbOdd D (quantumDeformedQ (s₀ ^ 2) Q₁) s₀ s₀⁻¹ 1).coeff (-1) = p / 2 :=
  ⟨laurentDerivReal, laurentDerivReal_apply,
    laurent_wkbOdd_one_coeff_neg_one p u hu laurentDerivReal laurentDerivReal_apply⟩

/-- Global real-line **Analytic WKB Wronskian Theorem** (Eq. (41)): normalized WKB wavefunctions
`ODE.wkbWavePlus φ A` and `ODE.wkbWaveMinus φ A` have constant `TauCeti.scalarWronskian = -2`. -/
theorem wkbWave_wronskian_eq_neg_two_on {s_odd s_odd' φ A : ℝ → ℂ} {x₀ : ℝ}
    (hs : ∀ x : ℝ, s_odd x ≠ 0) (hsd : ∀ x : ℝ, HasDerivAt s_odd (s_odd' x) x)
    (hφ : ∀ x : ℝ, HasDerivAt φ (-s_odd' x / (2 * s_odd x)) x)
    (hA : ∀ x : ℝ, HasDerivAt A (s_odd x) x)
    (hnorm₀ : Complex.exp (2 * φ x₀) * s_odd x₀ = 1) (x : ℝ) :
    Complex.exp (2 * φ x) * s_odd x = 1 ∧
      TauCeti.scalarWronskian (ODE.wkbWavePlus φ A) (deriv (ODE.wkbWavePlus φ A))
        (ODE.wkbWaveMinus φ A) (deriv (ODE.wkbWaveMinus φ A)) x = -2 :=
  ODE.scalarWronskian_wkbWave_eq_neg_two_on hs hsd hφ hA hnorm₀ x

end WkbRiccatiQuantum

/-! ### §IV (continued): Airy-Type Stokes Monodromy for Double-Well and Triple-Well -/

section AiryStokesMonodromy

/-- Exact entry-by-entry match of `ODE.stokesChainPlus Complex.I 2` with Eq. (44)
`\eqref{minustoplus}` when `d = ![a₁, b, a₂⁻¹, (a₁ * b * a₂⁻¹)⁻¹]` (`a₁² = A₁`, `b² = B`,
`a₂² = A₂`). -/
theorem dwStokesChainPlus_eq_matrix {a₁ b a₂ : ℂ}
    (ha₁ : a₁ ≠ 0) (hb : b ≠ 0) (ha₂ : a₂ ≠ 0) :
    let d : Fin (2 * 2) → ℂ := ![a₁, b, a₂⁻¹, (a₁ * b * a₂⁻¹)⁻¹]
    let A₁ := a₁ ^ 2
    let B := b ^ 2
    let A₂ := a₂ ^ 2
    ODE.stokesChainPlus Complex.I 2 (ODE.stokesInvPairs d) =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 then
          (if c = 0 then 1 + B⁻¹ + A₁⁻¹ * B⁻¹
           else Complex.I * ((1 + A₁) * (1 + A₂⁻¹) + A₁ * A₂⁻¹ * B))
        else
          (if c = 0 then -Complex.I * A₁⁻¹ * B⁻¹ else 1 + A₂⁻¹) := by
  intro d A₁ B A₂
  rw [ODE.stokesChainPlus_two_eq_of Complex.I_sq]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.of_apply, Fin.isValue, ODE.stokesInvPairs_apply, d,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, A₁, B, A₂] <;>
    field_simp [ha₁, hb, ha₂] <;> ring

/-- Exact entry-by-entry match of `ODE.stokesChainMinus Complex.I 2` with Eq. (45)
`\eqref{minustoplus}` when `d = ![a₁, b, a₂⁻¹, (a₁ * b * a₂⁻¹)⁻¹]` (`a₁² = A₁`, `b² = B`,
`a₂² = A₂`). -/
theorem dwStokesChainMinus_eq_matrix {a₁ b a₂ : ℂ}
    (ha₁ : a₁ ≠ 0) (hb : b ≠ 0) (ha₂ : a₂ ≠ 0) :
    let d : Fin (2 * 2) → ℂ := ![a₁, b, a₂⁻¹, (a₁ * b * a₂⁻¹)⁻¹]
    let A₁ := a₁ ^ 2
    let B := b ^ 2
    let A₂ := a₂ ^ 2
    ODE.stokesChainMinus Complex.I 2 (ODE.stokesInvPairs d) =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 then
          (if c = 0 then B⁻¹ * (1 + A₁⁻¹)
           else Complex.I * ((1 + A₁) * (1 + A₂⁻¹) + B))
        else
          (if c = 0 then -Complex.I * A₁⁻¹ * B⁻¹ else 1 + A₂⁻¹ + B) := by
  intro d A₁ B A₂
  rw [ODE.stokesChainMinus_two_eq_of Complex.I_sq]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.of_apply, Fin.isValue, ODE.stokesInvPairs_apply, d,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, A₁, B, A₂] <;>
    field_simp [ha₁, hb, ha₂] <;> ring

/-- Double-well (`N = 2`) `(0, 1)` entry vanishing equivalence with `dwFredholmAiry sign A₁ A₂ B`
`= 0` (Eq. (46) `\eqref{eq:DpmDW_Ai}`) when `d = ![a₁, b, a₂, d₃]` (`a₁² = A₁, b² = B, a₂² = A₂`).
-/
theorem dwStokesChain_zero_one_eq_zero_iff (sign : Bool) {a₁ b a₂ d₃ : ℂ}
    (ha₁ : a₁ ≠ 0) (hb : b ≠ 0) (ha₂ : a₂ ≠ 0) (hd₃ : d₃ ≠ 0) :
    let d : Fin (2 * 2) → ℂ := ![a₁, b, a₂, d₃]
    (if sign then ODE.stokesChainPlus Complex.I 2 (ODE.stokesInvPairs d) 0 1
     else ODE.stokesChainMinus Complex.I 2 (ODE.stokesInvPairs d) 0 1) = 0 ↔
      dwFredholmAiry sign (a₁ ^ 2) (a₂ ^ 2) (b ^ 2) = 0 := by
  intro d
  have hd : ∀ j : Fin (2 * 2), d j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp [d, ha₁, hb, ha₂, hd₃]
  have ha₂_sq : a₂ ^ 2 ≠ 0 := pow_ne_zero 2 ha₂
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte,
      ODE.stokesChainMinus_two_zero_one_eq_zero_iff Complex.I_sq hd, dwFredholmAiry_false, d,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor <;> intro h
    · have hm : (a₂ ^ 2)⁻¹ * ((a₁ ^ 2 + 1) * (a₂ ^ 2 + 1) + b ^ 2) = 0 := by rw [h, mul_zero]
      convert hm using 1; field_simp [ha₂_sq]; ring
    · have hm : a₂ ^ 2 * ((1 + a₁ ^ 2) * (1 + (a₂ ^ 2)⁻¹) + (a₂ ^ 2)⁻¹ * b ^ 2) = 0 := by
        rw [h, mul_zero]
      convert hm using 1; field_simp [ha₂_sq]; ring
  · simp only [↓reduceIte,
      ODE.stokesChainPlus_two_zero_one_eq_zero_iff Complex.I_sq hd, dwFredholmAiry_true, d,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor <;> intro h
    · have hm : (a₂ ^ 2)⁻¹ * ((a₁ ^ 2 + 1) * (a₂ ^ 2 + 1) + a₁ ^ 2 * b ^ 2 * a₂ ^ 2) = 0 := by
        rw [h, mul_zero]
      convert hm using 1; field_simp [ha₂_sq]; ring
    · have hm : a₂ ^ 2 * ((1 + a₁ ^ 2) * (1 + (a₂ ^ 2)⁻¹) + a₁ ^ 2 * b ^ 2) = 0 := by
        rw [h, mul_zero]
      convert hm using 1; field_simp [ha₂_sq]; ring

/-- Explicit `N = 3` (triple-well) `+`-resolution Airy Stokes monodromy matrix built directly from
`ODE.airyStokesPlus`, `ODE.stokesNormMat`, `ODE.stokesBarrierStepPlus`, and
`ODE.stokesStepPlus`. -/
def twAiryStokesTransferPlus {R : Type*} [CommRing R] (i : R) (d : Fin (2 * 3) → R × R) :
    Matrix (Fin 2) (Fin 2) R :=
  ODE.airyStokesPlus i * ODE.stokesNormMat (d 0).1 (d 0).2 *
    ODE.stokesBarrierStepPlus i (d 1).1 (d 1).2 (d 2).1 (d 2).2 *
    ODE.stokesStepPlus i (d 3).1 (d 3).2 (d 4).1 (d 4).2 *
    ODE.stokesNormMat (d 5).1 (d 5).2

/-- Definitional unfolding of `twAiryStokesTransferPlus`. -/
theorem twAiryStokesTransferPlus_def {R : Type*} [CommRing R] (i : R) (d : Fin (2 * 3) → R × R) :
    twAiryStokesTransferPlus i d =
      ODE.airyStokesPlus i * ODE.stokesNormMat (d 0).1 (d 0).2 *
        ODE.stokesBarrierStepPlus i (d 1).1 (d 1).2 (d 2).1 (d 2).2 *
        ODE.stokesStepPlus i (d 3).1 (d 3).2 (d 4).1 (d 4).2 *
        ODE.stokesNormMat (d 5).1 (d 5).2 :=
  (rfl)

/-- Explicit `N = 3` (triple-well) `-`-resolution Airy Stokes monodromy matrix built directly from
`ODE.airyStokesPlus`, `ODE.stokesNormMat`, `ODE.stokesBarrierStepMinus`, and
`ODE.stokesStepMinus`. -/
def twAiryStokesTransferMinus {R : Type*} [CommRing R] (i : R) (d : Fin (2 * 3) → R × R) :
    Matrix (Fin 2) (Fin 2) R :=
  ODE.airyStokesPlus i * ODE.stokesNormMat (d 0).1 (d 0).2 *
    ODE.stokesBarrierStepMinus i (d 1).1 (d 1).2 (d 2).1 (d 2).2 *
    ODE.stokesStepMinus i (d 3).1 (d 3).2 (d 4).1 (d 4).2 *
    ODE.stokesNormMat (d 5).1 (d 5).2

/-- Definitional unfolding of `twAiryStokesTransferMinus`. -/
theorem twAiryStokesTransferMinus_def {R : Type*} [CommRing R] (i : R) (d : Fin (2 * 3) → R × R) :
    twAiryStokesTransferMinus i d =
      ODE.airyStokesPlus i * ODE.stokesNormMat (d 0).1 (d 0).2 *
        ODE.stokesBarrierStepMinus i (d 1).1 (d 1).2 (d 2).1 (d 2).2 *
        ODE.stokesStepMinus i (d 3).1 (d 3).2 (d 4).1 (d 4).2 *
        ODE.stokesNormMat (d 5).1 (d 5).2 :=
  (rfl)

/-- Unit determinant of `twAiryStokesTransferPlus` and `twAiryStokesTransferMinus` when
`i ^ 2 = -1` and `(d j).1 * (d j).2 = 1`. -/
theorem det_twAiryStokesTransfer {R : Type*} [CommRing R] {i : R} (hi : i ^ 2 = -1)
    (d : Fin (2 * 3) → R × R) (hd : ∀ j, (d j).1 * (d j).2 = 1) :
    (twAiryStokesTransferPlus i d).det = 1 ∧ (twAiryStokesTransferMinus i d).det = 1 := by
  constructor
  · rw [twAiryStokesTransferPlus_def]
    simp only [Matrix.det_mul, ODE.det_airyStokesPlus, ODE.det_stokesNormMat_of_mul_eq_one (hd _),
      ODE.det_stokesBarrierStepPlus hi, ODE.det_stokesStepPlus hi, hd _, mul_one]
  · rw [twAiryStokesTransferMinus_def]
    simp only [Matrix.det_mul, ODE.det_airyStokesPlus, ODE.det_stokesNormMat_of_mul_eq_one (hd _),
      ODE.det_stokesBarrierStepMinus hi, ODE.det_stokesStepMinus hi, hd _, mul_one]

private lemma stokesStepPlus_eq_airy_neg_mul {R : Type*} [CommRing R] (i dB dBInv dA dAInv : R) :
    ODE.stokesStepPlus i dB dBInv dA dAInv =
      ODE.airyStokesPlus (-i) * ODE.stokesBarrierStepPlus i dB dBInv dA dAInv := by
  rw [ODE.stokesBarrierStepPlus_eq_mul, ← mul_assoc, ODE.airyStokesPlus_neg_mul, one_mul]

private lemma stokesStepMinus_eq_airy_neg_mul {R : Type*} [CommRing R] (i dB dBInv dA dAInv : R) :
    ODE.stokesStepMinus i dB dBInv dA dAInv =
      ODE.airyStokesPlus (-i) * ODE.stokesBarrierStepMinus i dB dBInv dA dAInv := by
  rw [ODE.stokesBarrierStepMinus_eq_mul, ← mul_assoc, ODE.airyStokesPlus_neg_mul, one_mul]

/-- Exact `(0, 1)` entry formula for `twAiryStokesTransferPlus Complex.I (ODE.stokesInvPairs d)`
and exact vanishing equivalence with `twFredholmAiry true (a₁²) (a₂²) (a₃²) (b₁²) (b₂²) = 0`
(Eq. (47) `\eqref{eq:DpmTW_Ai}`). -/
theorem twStokesChainPlus_zero_one_eq {a₁ b₁ a₂ b₂ a₃ d₅ : ℂ}
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hd₅ : d₅ ≠ 0) :
    let d : Fin (2 * 3) → ℂ := ![a₁, b₁, a₂, b₂, a₃, d₅]
    twAiryStokesTransferPlus Complex.I (ODE.stokesInvPairs d) 0 1 =
      Complex.I * a₂ / (a₁ * b₁ * b₂ * a₃ * d₅) *
        twFredholmAiry true (a₁ ^ 2) (a₂ ^ 2) (a₃ ^ 2) (b₁ ^ 2) (b₂ ^ 2) ∧
      (twAiryStokesTransferPlus Complex.I (ODE.stokesInvPairs d) 0 1 = 0 ↔
        twFredholmAiry true (a₁ ^ 2) (a₂ ^ 2) (a₃ ^ 2) (b₁ ^ 2) (b₂ ^ 2) = 0) := by
  intro d
  have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have h01 : twAiryStokesTransferPlus Complex.I (ODE.stokesInvPairs d) 0 1 =
      Complex.I * a₂ / (a₁ * b₁ * b₂ * a₃ * d₅) *
        twFredholmAiry true (a₁ ^ 2) (a₂ ^ 2) (a₃ ^ 2) (b₁ ^ 2) (b₂ ^ 2) := by
    rw [twAiryStokesTransferPlus_def, stokesStepPlus_eq_airy_neg_mul]
    simp_rw [ODE.stokesBarrierStepPlus_eq_of Complex.I_sq]
    simp only [ODE.airyStokesPlus_apply, ODE.stokesNormMat_apply, ODE.stokesInvPairs_apply,
      Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte,
      d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, twFredholmAiry_true]
    ring_nf; simp only [hi3]; field_simp [ha₁, hb₁, ha₂, hb₂, ha₃, hd₅]; ring
  have hpre : Complex.I * a₂ / (a₁ * b₁ * b₂ * a₃ * d₅) ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.I_ne_zero ha₂)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha₁ hb₁) hb₂) ha₃) hd₅)
  refine ⟨h01, by rw [h01, mul_eq_zero]; simp [hpre]⟩

/-- Exact `(0, 1)` entry formula for `twAiryStokesTransferMinus Complex.I (ODE.stokesInvPairs d)`
and exact vanishing equivalence with `twFredholmAiry false (a₁²) (a₂²) (a₃²) (b₁²) (b₂²) = 0`
(Eq. (47) `\eqref{eq:DpmTW_Ai}`). -/
theorem twStokesChainMinus_zero_one_eq {a₁ b₁ a₂ b₂ a₃ d₅ : ℂ}
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hd₅ : d₅ ≠ 0) :
    let d : Fin (2 * 3) → ℂ := ![a₁, b₁, a₂, b₂, a₃, d₅]
    twAiryStokesTransferMinus Complex.I (ODE.stokesInvPairs d) 0 1 =
      Complex.I * a₂ / (a₁ * b₁ * b₂ * a₃ * d₅) *
        twFredholmAiry false (a₁ ^ 2) (a₂ ^ 2) (a₃ ^ 2) (b₁ ^ 2) (b₂ ^ 2) ∧
      (twAiryStokesTransferMinus Complex.I (ODE.stokesInvPairs d) 0 1 = 0 ↔
        twFredholmAiry false (a₁ ^ 2) (a₂ ^ 2) (a₃ ^ 2) (b₁ ^ 2) (b₂ ^ 2) = 0) := by
  intro d
  have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have h01 : twAiryStokesTransferMinus Complex.I (ODE.stokesInvPairs d) 0 1 =
      Complex.I * a₂ / (a₁ * b₁ * b₂ * a₃ * d₅) *
        twFredholmAiry false (a₁ ^ 2) (a₂ ^ 2) (a₃ ^ 2) (b₁ ^ 2) (b₂ ^ 2) := by
    rw [twAiryStokesTransferMinus_def, stokesStepMinus_eq_airy_neg_mul]
    simp_rw [ODE.stokesBarrierStepMinus_eq_of Complex.I_sq]
    simp only [ODE.airyStokesPlus_apply, ODE.stokesNormMat_apply, ODE.stokesInvPairs_apply,
      Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ↓reduceIte,
      d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, twFredholmAiry_false]
    ring_nf; simp only [hi3]; field_simp [ha₁, hb₁, ha₂, hb₂, ha₃, hd₅]; ring
  have hpre : Complex.I * a₂ / (a₁ * b₁ * b₂ * a₃ * d₅) ≠ 0 :=
    div_ne_zero (mul_ne_zero Complex.I_ne_zero ha₂)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha₁ hb₁) hb₂) ha₃) hd₅)
  refine ⟨h01, by rw [h01, mul_eq_zero]; simp [hpre]⟩

end AiryStokesMonodromy

/-! ### §V.A: Degenerate-Weber Factorization and DDP Resurgence Invariance (Eqs. (61)–(64)) -/

section DegenerateWeberAndDDP

/-- Factorized `Finset` product representation of the triple-well quantization condition
(Eq. (63) `\eqref{eq:QcondTW2}`), unifying both `sign = true` (`+`) and `sign = false` (`-`). -/
theorem twFredholmDW_eq_mul_finset_prod (sign : Bool) (p Abar Bbar : ℂ) (hA : Abar ≠ 0) :
    twFredholmDW sign p Abar Bbar =
      (if sign then Complex.exp (2 * Real.pi * Complex.I * p) * Abar ^ 2
       else Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹) *
        ∏ ε ∈ ({(-1 : ℂ), 1} : Finset ℂ),
          ((1 + Complex.exp (if sign then -Real.pi * Complex.I * p
              else Real.pi * Complex.I * p) *
            (if sign then Abar⁻¹ else Abar)) *
           (1 + Complex.I * ε *
            Complex.exp (if sign then Real.pi * Complex.I * p / 2
              else -Real.pi * Complex.I * p / 2) *
            (if sign then Abar⁻¹ else Abar)) + Bbar) := by
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.prod_pair hne]
    rw [twFredholmDW_false_eq_mul_prod p Abar Bbar hA]; ring_nf
  · simp only [↓reduceIte, Finset.prod_pair hne]
    rw [twFredholmDW_true_eq_mul_prod p Abar Bbar hA]; ring_nf

/-- Airy-level DDP resurgence invariance for the double-well Fredholm determinant (Eqs. (46),
(64)): `dwFredholmAiry true (A₁ / (1 + B)) (A₂ / (1 + B)) B = dwFredholmAiry false A₁ A₂ B`. -/
theorem dwFredholmAiry_ddp (A₁ A₂ B : ℂ) (hA₂ : A₂ ≠ 0) (hB : 1 + B ≠ 0) :
    dwFredholmAiry true (A₁ * (1 + B)⁻¹) (A₂ * (1 + B)⁻¹) B =
      dwFredholmAiry false A₁ A₂ B := by
  simp only [dwFredholmAiry_apply, ↓reduceIte, Bool.false_eq_true]
  field_simp [hA₂, hB]; ring

/-- Airy-level DDP resurgence invariance for the triple-well Fredholm determinant (Eqs. (47),
(64)): replacing `(A₁, A₂, A₃)` by `(A₁(1+B₁)⁻¹, A₂(1+B₁)⁻¹(1+B₂)⁻¹, A₃(1+B₂)⁻¹)`
flips `+` to `-`. -/
theorem twFredholmAiry_ddp (A₁ A₂ A₃ B₁ B₂ : ℂ)
    (hA₂ : A₂ ≠ 0) (hB₁ : 1 + B₁ ≠ 0) (hB₂ : 1 + B₂ ≠ 0) :
    twFredholmAiry true (A₁ * (1 + B₁)⁻¹) (A₂ * (1 + B₁)⁻¹ * (1 + B₂)⁻¹)
        (A₃ * (1 + B₂)⁻¹) B₁ B₂ =
      twFredholmAiry false A₁ A₂ A₃ B₁ B₂ := by
  simp only [twFredholmAiry_apply, ↓reduceIte, Bool.false_eq_true]
  field_simp [hA₂, hB₁, hB₂]; ring

/-- **Double-Well DDP Resurgence Invariance** (Eq. (64) `\eqref{eq:bar_DDP}`):
`dwFredholmDW true p (Aminus * (1 + Bbar)⁻¹) Bbar = dwFredholmDW false p Aminus Bbar`. -/
theorem dwFredholmDW_ddp (p Aminus Bbar : ℂ) (hA : Aminus ≠ 0) (hB : 1 + Bbar ≠ 0) :
    dwFredholmDW true p (Aminus * (1 + Bbar)⁻¹) Bbar =
      dwFredholmDW false p Aminus Bbar := by
  have h1 : dwCycleA 0 p (Aminus * (1 + Bbar)⁻¹) = dwCycleA 0 p Aminus * (1 + Bbar)⁻¹ := by
    simp [dwCycleA_apply]; ring
  have h2 : dwCycleA 1 p (Aminus * (1 + Bbar)⁻¹) = dwCycleA 1 p Aminus * (1 + Bbar)⁻¹ := by
    simp [dwCycleA_apply]; ring
  rw [← dwFredholmAiry_dwCycleA true, h1, h2,
    dwFredholmAiry_ddp _ _ _ (by simp [dwCycleA_apply, Complex.exp_ne_zero, hA]) hB,
    dwFredholmAiry_dwCycleA false]

/-- **Triple-Well DDP Resurgence Invariance** (Eq. (64) `\eqref{eq:bar_DDP}`):
`twFredholmDW true p (Aminus * (1 + Bbar)⁻¹) Bbar = twFredholmDW false p Aminus Bbar`. -/
theorem twFredholmDW_ddp (p Aminus Bbar : ℂ) (hA : Aminus ≠ 0) (hB : 1 + Bbar ≠ 0) :
    twFredholmDW true p (Aminus * (1 + Bbar)⁻¹) Bbar =
      twFredholmDW false p Aminus Bbar := by
  simp only [twFredholmDW_apply, ↓reduceIte, Bool.false_eq_true]
  have hexp2 : Complex.exp (2 * Real.pi * Complex.I * p) =
      Complex.exp (Real.pi * Complex.I * p) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  rw [hexp2]; field_simp [hA, hB]; ring

end DegenerateWeberAndDDP

/-! ### §V.E: Saddle Decomposition, Formal Log Expansions, HTA, and QMI Integrals -/

section SaddleFactorizationAndLog

/-- Perturbative single-well factor `𝔇^{±}_{X, q} = 1 + exp (π * I * q) * X^{± 1}` appearing in
Eqs. (134)–(136). -/
def dwSubFactor (sign : Bool) (X q : ℂ) : ℂ :=
  1 + Complex.exp (Real.pi * Complex.I * q) * (if sign then X else X⁻¹)

/-- Definitional unfolding of `dwSubFactor`. -/
theorem dwSubFactor_def :
    dwSubFactor = fun (sign : Bool) X q ↦
      1 + Complex.exp (Real.pi * Complex.I * q) * (if sign then X else X⁻¹) :=
  (rfl)

@[simp, grind =]
theorem dwSubFactor_apply (sign : Bool) (X q : ℂ) :
    dwSubFactor sign X q =
      1 + Complex.exp (Real.pi * Complex.I * q) * (if sign then X else X⁻¹) :=
  (rfl)

/-- **Double-Well Saddle Factorization** (Eq. (134) `\eqref{DTFactor1}`):
`dwFredholmDW sign p Abar Bbar` splits into perturbative `𝔇^+_{A,-p} 𝔇^-_{A,-p}` and
nonperturbative `[1 + Bbar / (𝔇^∓_{A,-p} 𝔇^∓_{A,+p})]`. -/
theorem dwFredholmDW_eq_saddle_factor (sign : Bool) (p Abar Bbar : ℂ) (hA : Abar ≠ 0)
    (hd₁ : dwSubFactor (!sign) Abar (-p) ≠ 0) (hd₂ : dwSubFactor (!sign) Abar p ≠ 0) :
    dwFredholmDW sign p Abar Bbar =
      dwSubFactor true Abar (-p) * dwSubFactor false Abar (-p) *
        (1 + Bbar / (dwSubFactor (!sign) Abar (-p) * dwSubFactor (!sign) Abar p)) := by
  have hexp : Complex.exp (Real.pi * Complex.I * (-p)) =
      Complex.exp (-Real.pi * Complex.I * p) := by congr 1; ring
  have hinv : Complex.exp (Real.pi * Complex.I * p) =
      (Complex.exp (-Real.pi * Complex.I * p))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hene : Complex.exp (-Real.pi * Complex.I * p) ≠ 0 := Complex.exp_ne_zero _
  cases sign
  · simp only [Bool.not_false] at hd₁ hd₂ ⊢
    have hfac : dwSubFactor false Abar (-p) =
        Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹ * dwSubFactor true Abar p := by
      simp only [dwSubFactor_apply, Bool.false_eq_true, ↓reduceIte, hexp, hinv]
      field_simp [hA, hene]; ring
    have hmain : dwFredholmDW false p Abar Bbar =
        dwSubFactor true Abar (-p) * dwSubFactor false Abar (-p) +
          Complex.exp (-Real.pi * Complex.I * p) * Abar⁻¹ * Bbar := by
      simp only [dwFredholmDW_apply, dwSubFactor_apply, Bool.false_eq_true, ↓reduceIte, hexp]
    rw [hmain, mul_add, mul_one]; congr 1; rw [hfac]; field_simp [hd₁, hd₂]
  · simp only [Bool.not_true] at hd₁ hd₂ ⊢
    have hfac : dwSubFactor true Abar (-p) =
        Complex.exp (-Real.pi * Complex.I * p) * Abar * dwSubFactor false Abar p := by
      simp only [dwSubFactor_apply, Bool.false_eq_true, ↓reduceIte, hexp, hinv]
      field_simp [hA, hene]; ring
    have hmain : dwFredholmDW true p Abar Bbar =
        dwSubFactor true Abar (-p) * dwSubFactor false Abar (-p) +
          Complex.exp (-Real.pi * Complex.I * p) * Abar * Bbar := by
      simp only [dwFredholmDW_apply, dwSubFactor_apply, Bool.false_eq_true, ↓reduceIte, hexp]
    rw [hmain, mul_add, mul_one]; congr 1; rw [hfac]; field_simp [hd₁, hd₂]

/-- **Triple-Well Saddle Factorization** (Eq. (135) `\eqref{DTFactor2}`):
`twFredholmDW sign p Abar Bbar` splits into perturbative `(𝔇^+_{A,+p})^2 𝔇^-_{A^2,+p}` and
nonperturbative `[1 + 2 Bbar / (D₁ D₂) + Bbar² / (D₁² D₂)]`. -/
theorem twFredholmDW_eq_saddle_factor (sign : Bool) (p Abar Bbar : ℂ) (hA : Abar ≠ 0)
    (hd₁ : dwSubFactor (!sign) Abar (if sign then -p else p) ≠ 0)
    (hd₂ : dwSubFactor (!sign) (Abar ^ 2) (if sign then p else -p) ≠ 0) :
    twFredholmDW sign p Abar Bbar =
      dwSubFactor true Abar p ^ 2 * dwSubFactor false (Abar ^ 2) p *
        (1 + 2 * Bbar / (dwSubFactor (!sign) Abar (if sign then -p else p) *
            dwSubFactor (!sign) (Abar ^ 2) (if sign then p else -p)) +
          Bbar ^ 2 / (dwSubFactor (!sign) Abar (if sign then -p else p) ^ 2 *
            dwSubFactor (!sign) (Abar ^ 2) (if sign then p else -p))) := by
  have hneg : Complex.exp (Real.pi * Complex.I * (-p)) =
      (Complex.exp (Real.pi * Complex.I * p))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hexp2 : Complex.exp (2 * Real.pi * Complex.I * p) =
      Complex.exp (Real.pi * Complex.I * p) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have hene : Complex.exp (Real.pi * Complex.I * p) ≠ 0 := Complex.exp_ne_zero _
  have hA2 : Abar ^ 2 ≠ 0 := pow_ne_zero 2 hA
  cases sign
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hd₁ hd₂ ⊢
    have hD2 : dwSubFactor false (Abar ^ 2) p =
        Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ *
          dwSubFactor true (Abar ^ 2) (-p) := by
      simp only [dwSubFactor_apply, Bool.false_eq_true, ↓reduceIte, hneg]
      field_simp [hA2, hene]; ring
    have hterm1 : dwSubFactor true Abar p ^ 2 * dwSubFactor false (Abar ^ 2) p *
        (2 * Bbar / (dwSubFactor true Abar p * dwSubFactor true (Abar ^ 2) (-p))) =
        2 * Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ *
          dwSubFactor true Abar p * Bbar := by
      rw [hD2]; field_simp [hd₁, hd₂]
    have hterm2 : dwSubFactor true Abar p ^ 2 * dwSubFactor false (Abar ^ 2) p *
        (Bbar ^ 2 / (dwSubFactor true Abar p ^ 2 * dwSubFactor true (Abar ^ 2) (-p))) =
        Complex.exp (Real.pi * Complex.I * p) * (Abar ^ 2)⁻¹ * Bbar ^ 2 := by
      rw [hD2]; field_simp [hd₁, hd₂]
    rw [mul_add, mul_add, mul_one, hterm1, hterm2]
    simp only [twFredholmDW_apply, dwSubFactor_apply, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp only [Bool.not_true, ↓reduceIte] at hd₁ hd₂ ⊢
    have hD1 : dwSubFactor true Abar p =
        Complex.exp (Real.pi * Complex.I * p) * Abar * dwSubFactor false Abar (-p) := by
      simp only [dwSubFactor_apply, Bool.false_eq_true, ↓reduceIte, hneg]
      field_simp [hA, hene]; ring
    have hterm1 : dwSubFactor true Abar p ^ 2 * dwSubFactor false (Abar ^ 2) p *
        (2 * Bbar / (dwSubFactor false Abar (-p) * dwSubFactor false (Abar ^ 2) p)) =
        2 * Complex.exp (Real.pi * Complex.I * p) * Abar * dwSubFactor true Abar p * Bbar := by
      rw [hD1]; field_simp [hd₁, hd₂]
    have hterm2 : dwSubFactor true Abar p ^ 2 * dwSubFactor false (Abar ^ 2) p *
        (Bbar ^ 2 / (dwSubFactor false Abar (-p) ^ 2 * dwSubFactor false (Abar ^ 2) p)) =
        Complex.exp (2 * Real.pi * Complex.I * p) * Abar ^ 2 * Bbar ^ 2 := by
      rw [hD1, hexp2]; field_simp [hd₁, hd₂]
    rw [mul_add, mul_add, mul_one, hterm1, hterm2]
    simp only [twFredholmDW_apply, dwSubFactor_apply, Bool.false_eq_true, ↓reduceIte]
    ring

/-- Formal `PowerSeries ℂ` logarithm coefficient (Eq. (138) perturbative part):
`coeff n (PowerSeries.logOf (1 + C c * X)) = -((-c)^n / n)` for `n ≥ 1`. -/
theorem powerSeries_log_one_add_mul_X_coeff (c : ℂ) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (PowerSeries.logOf (1 + PowerSeries.C c * PowerSeries.X)) =
      -((-c) ^ n / (n : ℂ)) := by
  rw [PowerSeries.logOf_eq, add_sub_cancel_left]
  have hsub : PowerSeries.HasSubst (PowerSeries.C c * PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.coeff_subst' hsub]
  have hsingle : ∀ d : ℕ, d ≠ n →
      PowerSeries.coeff d (PowerSeries.log ℂ) •
        PowerSeries.coeff n ((PowerSeries.C c * PowerSeries.X) ^ d) = 0 := fun d hd ↦ by
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hd), smul_zero]
  have hn0 : n ≠ 0 := by omega
  rw [finsum_eq_single _ n hsingle, mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow]
  simp only [↓reduceIte, PowerSeries.coeff_log, hn0, smul_eq_mul, eq_ratCast, Rat.cast_div,
    Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
  have hsign : (-1 : ℂ) ^ n * c ^ n = (-c) ^ n := by rw [← mul_pow]; simp
  rw [pow_succ, mul_neg_one, neg_div, neg_mul, div_mul_eq_mul_div, hsign]

/-- Formal `PowerSeries ℂ` double-well nonperturbative kernel expansion (Eq. (138)):
`((1 + e^{-iπp} X)⁻¹ * (1 + e^{+iπp} X)⁻¹)` has `ℓ`-th coefficient
`∑ m ∈ Finset.range (ℓ + 1), (-1)^ℓ * exp (-π * I * p * (ℓ - 2 * m))`. -/
theorem dwNonpertKernel_powerSeries_coeff (p : ℂ) (ℓ : ℕ) :
    let u := Complex.exp (-Real.pi * Complex.I * p)
    let v := Complex.exp (Real.pi * Complex.I * p)
    PowerSeries.coeff ℓ
      ((PowerSeries.mk fun a : ℕ ↦ (-u) ^ a) * (PowerSeries.mk fun m : ℕ ↦ (-v) ^ m)) =
      ∑ m ∈ Finset.range (ℓ + 1),
        (-1 : ℂ) ^ ℓ * Complex.exp (-Real.pi * Complex.I * p * ((ℓ : ℂ) - 2 * m)) := by
  intro u v
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmℓ : m ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hsub : ℓ.succ - 1 - m = ℓ - m := by omega
  simp only [PowerSeries.coeff_mk, neg_mul]
  rw [hsub, Nat.sub_sub_self hmℓ,
    show (-u) ^ (ℓ - m) = (-1 : ℂ) ^ (ℓ - m) * u ^ (ℓ - m) by rw [← mul_pow]; simp,
    show (-v) ^ m = (-1 : ℂ) ^ m * v ^ m by rw [← mul_pow]; simp, mul_mul_mul_comm,
    ← pow_add, Nat.sub_add_cancel hmℓ]
  congr 1
  simp only [u, v, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; rw [Nat.cast_sub hmℓ]; ring

/-- True formal trinomial logarithm expansion (Eq. (139) corrected): for any `ℚ`-algebra `R`
and elements `a, c : R`, the `b^n` (`n ≥ 1`) coefficient of `log(1 + 2 a b + c b²)` equals
`- ∑ k ∈ range (n/2 + 1), (-1)^(n+k) 2^(n-2k) binom(n-k, k)/(n-k) a^(n-2k) c^k`. -/
theorem powerSeries_log_trinomial_coeff {R : Type*} [CommRing R] [Algebra ℚ R] (a c : R)
    (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n ((PowerSeries.log R).subst
        (PowerSeries.C (2 * a) * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2)) =
      -∑ k ∈ Finset.range (n / 2 + 1),
        algebraMap ℚ R ((-1 : ℚ) ^ (n + k) * (2 : ℚ) ^ (n - 2 * k) *
          (Nat.choose (n - k) k : ℚ) / ((n - k : ℕ) : ℚ)) *
          a ^ (n - 2 * k) * c ^ k := by
  let f : PowerSeries R :=
    PowerSeries.C (2 * a) * PowerSeries.X + PowerSeries.C c * PowerSeries.X ^ 2
  have hf_fac :
      f = PowerSeries.X * (PowerSeries.C (2 * a) + PowerSeries.C c * PowerSeries.X) := by
    simp only [f]; ring
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))]
  have hsupp : Function.support (fun d : ℕ ↦
      PowerSeries.coeff d (PowerSeries.log R) • PowerSeries.coeff n (f ^ d)) ⊆
      Finset.Icc 1 n := by
    intro d hd
    rw [Function.mem_support] at hd
    refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h ↦ hd (by simp [h]), ?_⟩
    by_contra hdn
    apply hd
    rw [hf_fac, mul_pow, PowerSeries.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun h ↦ by omega), smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hterm : ∀ d ∈ Finset.Icc 1 n,
      PowerSeries.coeff d (PowerSeries.log R) • PowerSeries.coeff n (f ^ d) =
        if n - d ≤ d then
          algebraMap ℚ R ((-1 : ℚ) ^ (d + 1) / (d : ℚ)) *
            (c ^ (n - d) * (2 * a) ^ (d - (n - d)) * (d.choose (n - d) : R))
        else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd0 : d ≠ 0 := by omega
    have hdn : d ≤ n := (Finset.mem_Icc.mp hd).2
    rw [hf_fac, mul_pow, PowerSeries.coeff_X_pow_mul']
    simp only [hdn, ↓reduceIte, PowerSeries.coeff_log, hd0, smul_eq_mul]
    rw [add_comm (PowerSeries.C (2 * a)), add_pow, map_sum]
    have hsum : ∑ m ∈ Finset.range (d + 1), PowerSeries.coeff (n - d)
          ((PowerSeries.C c * PowerSeries.X) ^ m * PowerSeries.C (2 * a) ^ (d - m) *
            (d.choose m : PowerSeries R)) =
        ∑ m ∈ Finset.range (d + 1), if m = n - d then
          c ^ m * (2 * a) ^ (d - m) * (d.choose m : R) else 0 := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow, ← map_pow, ← map_pow,
        show (d.choose m : PowerSeries R) = PowerSeries.C (d.choose m : R) by simp,
        show PowerSeries.C (c ^ m) * PowerSeries.X ^ m * PowerSeries.C ((2 * a) ^ (d - m)) *
              PowerSeries.C (d.choose m : R) =
            PowerSeries.C (c ^ m * (2 * a) ^ (d - m) * (d.choose m : R)) * PowerSeries.X ^ m by
          simp only [map_mul]; ring,
        PowerSeries.coeff_C_mul_X_pow]
      simp only [eq_comm (a := m) (b := n - d)]
    rw [hsum, Finset.sum_ite_eq']
    by_cases hkn : n - d ≤ d <;> simp [Finset.mem_range, hkn]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun d _ ↦ n - d) ?_ ?_ ?_ ?_
  · intro d hd; simp only [Finset.mem_filter, Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega
  · intro d₁ hd₁ d₂ hd₂ heq; simp only [Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨n - k, by simp only [Finset.mem_filter, Finset.mem_Icc]; omega, by omega⟩
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    have hkn : n - d ≤ d := hd.2
    have hdn : d ≤ n := hd.1.2
    have hd_sub : n - (n - d) = d := by omega
    have hsign : (-1 : ℚ) ^ (d + 1) = -((-1 : ℚ) ^ (n + (n - d))) := by
      rw [pow_succ, show (-1 : ℚ) ^ d = (-1 : ℚ) ^ (n + (n - d)) by
        rw [show n + (n - d) = d + 2 * (n - d) by omega, pow_add, pow_mul, neg_one_sq, one_pow,
          mul_one]]
      ring
    rw [show d - (n - d) = n - 2 * (n - d) by omega, hsign, hd_sub, mul_pow]
    simp only [div_eq_mul_inv, map_neg, map_mul, map_pow, map_natCast, map_ofNat, map_one]
    ring

/-- Exact inverse power expansion `(1 + u X)⁻ⁿ = ∑ ℓ, (-u)^ℓ * ((n)_ℓ / ℓ!) X^ℓ` via
`PowerSeries.invOneSubPow` and `ascPochhammer` (used in the corrected Eq. (139)). -/
theorem coeff_invOneAddPow_eq_ascPochhammer (u : ℂ) {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    PowerSeries.coeff ℓ (PowerSeries.rescale (-u) (PowerSeries.invOneSubPow ℂ n).val) =
      (-u) ^ ℓ * ((ascPochhammer ℂ ℓ).eval (n : ℂ) / (ℓ.factorial : ℂ)) := by
  rw [PowerSeries.coeff_rescale, PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℂ n
    hn, PowerSeries.coeff_mk]
  congr 1
  have hring := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (n : ℂ) ℓ
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hring
  have hfac : (ℓ.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  have hsymm : (n - 1 + ℓ).choose (n - 1) = (n - 1 + ℓ).choose ℓ := by
    rw [← Nat.choose_symm (by omega : ℓ ≤ n - 1 + ℓ), Nat.add_sub_cancel]
  have hm : Ring.multichoose (n : ℂ) ℓ = ((Nat.choose (n - 1 + ℓ) ℓ : ℕ) : ℂ) := by
    rw [Ring.multichoose_eq, show (n : ℂ) + (ℓ : ℕ) - 1 = ((n - 1 + ℓ : ℕ) : ℂ) by
      rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]; ring,
      Ring.choose_natCast]
  have hdiv : Ring.multichoose (n : ℂ) ℓ =
      (ascPochhammer ℂ ℓ).eval (n : ℂ) / (ℓ.factorial : ℂ) :=
    eq_div_of_mul_eq hfac (by rwa [mul_comm])
  rw [hsymm, ← hm, hdiv]

/-- **Eq. (139) Discrepancy Theorem**:
1. The `Bbar²` coefficient in `log(1 + 2 Bbar / (D₁ D₂) + Bbar² / (D₁² D₂))` is
   `(D₂ - 2) / (D₁² D₂²)` rather than `-1 / (D₁² D₂²)` (as printed via `2 log(1 + Bbar/(D₁D₂))`).
2. The `x²` coefficient of `(1 + x²)⁻²` is `(2)₁ / 1! = 2`, not `(2)₂ / 2! = 3` as printed in
   Eq. (139). -/
theorem eq139_discrepancy_witness :
    ((2 : ℂ) - 2) / (1 ^ 2 * 2 ^ 2) ≠ -1 / (1 ^ 2 * 2 ^ 2) ∧
      (ascPochhammer ℂ 1).eval (2 : ℂ) / (Nat.factorial 1 : ℂ) ≠
        (ascPochhammer ℂ 2).eval (2 : ℂ) / (Nat.factorial 2 : ℂ) := by
  constructor
  · norm_num
  · simp [ascPochhammer_succ_eval]

/-- **Eq. (144) Bivariate Generating Series**:
In the formal bivariate series `S := (PowerSeries ℂ)⟦X⟧` representing
`-2 log(1 - u) - log(1 - v (1 - u)⁻²)`, the coefficient of `u^n v^m` (`n + m ≥ 1`) equals
`2 / n` when `m = 0` and `(1 / m) * choose (2 * m + n - 1) n` when `m ≥ 1`. -/
theorem eq144_bivariate_log_coeff (n m : ℕ) (hnm : 1 ≤ n + m) :
    let invOneSubSq : PowerSeries ℂ := (PowerSeries.invOneSubPow ℂ 2).val
    let ser : PowerSeries (PowerSeries ℂ) :=
      PowerSeries.C (-2 * (PowerSeries.log ℂ).subst (-PowerSeries.X)) -
        (PowerSeries.log (PowerSeries ℂ)).subst (-PowerSeries.C invOneSubSq * PowerSeries.X)
    PowerSeries.coeff n (PowerSeries.coeff m ser) =
      if m = 0 then 2 / (n : ℂ)
      else (1 / (m : ℂ)) * (Nat.choose (2 * m + n - 1) n : ℂ) := by
  intro invOneSubSq ser
  have hsub1 : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℂ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hsub2 : PowerSeries.HasSubst (-PowerSeries.C invOneSubSq * PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hpowX : ∀ k : ℕ, (-PowerSeries.X : PowerSeries ℂ) ^ k =
      PowerSeries.C ((-1 : ℂ) ^ k) * PowerSeries.X ^ k := fun k ↦ by
    rw [← neg_one_mul, mul_pow, ← map_one PowerSeries.C, ← map_neg, ← map_pow]
  have hpowNeg : ∀ k : ℕ, (-PowerSeries.C invOneSubSq * PowerSeries.X) ^ k =
      PowerSeries.C ((-invOneSubSq) ^ k) * PowerSeries.X ^ k := fun k ↦ by
    rw [show -PowerSeries.C invOneSubSq * PowerSeries.X =
      PowerSeries.C (-invOneSubSq) * PowerSeries.X by simp, mul_pow, ← map_pow]
  have hpowInv : ∀ k : ℕ, invOneSubSq ^ k = (PowerSeries.invOneSubPow ℂ (2 * k)).val := fun k ↦ by
    induction k with
    | zero => simp [PowerSeries.invOneSubPow_zero]
    | succ j ih => rw [pow_succ, ih, Nat.mul_succ, PowerSeries.invOneSubPow_add, Units.val_mul]
  rcases eq_or_ne m 0 with rfl | hm0
  · have hm0' : PowerSeries.coeff 0 ser = -2 * (PowerSeries.log ℂ).subst (-PowerSeries.X) := by
      simp only [ser, map_sub, PowerSeries.coeff_C, ↓reduceIte, PowerSeries.coeff_subst' hsub2]
      have h0 : finsum (fun d : ℕ ↦ PowerSeries.coeff d (PowerSeries.log (PowerSeries ℂ)) •
          PowerSeries.coeff 0 ((-PowerSeries.C invOneSubSq * PowerSeries.X) ^ d)) = 0 := by
        refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
        rcases eq_or_ne d 0 with rfl | hd0
        · simp
        · rw [hpowNeg d, PowerSeries.coeff_C_mul_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hd0), smul_zero]
      rw [h0, sub_zero]
    rw [hm0', show (-2 : PowerSeries ℂ) * (PowerSeries.log ℂ).subst (-PowerSeries.X) =
        PowerSeries.C (-2 : ℂ) * (PowerSeries.log ℂ).subst (-PowerSeries.X) by
          simp only [map_neg, map_ofNat],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_subst' hsub1]
    have hsingle : ∀ d : ℕ, d ≠ n →
        PowerSeries.coeff d (PowerSeries.log ℂ) •
          PowerSeries.coeff n ((-PowerSeries.X : PowerSeries ℂ) ^ d) = 0 := fun d hd ↦ by
      rw [hpowX d, PowerSeries.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hd), smul_zero]
    have hn0 : n ≠ 0 := by omega
    rw [finsum_eq_single _ n hsingle, hpowX n, PowerSeries.coeff_C_mul_X_pow]
    simp only [↓reduceIte, PowerSeries.coeff_log, hn0, smul_eq_mul, eq_ratCast, Rat.cast_div,
      Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc -2 * (((-1 : ℂ) ^ n * -1 / (n : ℂ)) * (-1 : ℂ) ^ n)
        = 2 * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) / (n : ℂ) := by ring
      _ = 2 / (n : ℂ) := by rw [hsq, mul_one]
  · have hcoeff_m : PowerSeries.coeff m ser =
        (1 / (m : ℂ)) • (PowerSeries.invOneSubPow ℂ (2 * m)).val := by
      simp only [ser, map_sub, PowerSeries.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hm0),
        zero_sub, PowerSeries.coeff_subst' hsub2]
      have hsingle : ∀ d : ℕ, d ≠ m →
          PowerSeries.coeff d (PowerSeries.log (PowerSeries ℂ)) •
            PowerSeries.coeff m ((-PowerSeries.C invOneSubSq * PowerSeries.X) ^ d) = 0 :=
        fun d hd ↦ by
          rw [hpowNeg d, PowerSeries.coeff_C_mul_X_pow,
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hd), smul_zero]
      rw [finsum_eq_single _ m hsingle, hpowNeg m, PowerSeries.coeff_C_mul_X_pow]
      simp only [↓reduceIte, PowerSeries.coeff_log, hm0, smul_eq_mul]
      rw [show (-invOneSubSq) ^ m = (-1 : PowerSeries ℂ) ^ m * invOneSubSq ^ m by
          rw [← neg_one_mul, mul_pow], hpowInv m]
      have hrat : algebraMap ℚ (PowerSeries ℂ) ((-1 : ℚ) ^ (m + 1) / (m : ℚ)) =
          PowerSeries.C (((-1 : ℂ) ^ (m + 1) / (m : ℂ))) := by
        rw [IsScalarTower.algebraMap_eq ℚ ℂ (PowerSeries ℂ), RingHom.comp_apply,
          PowerSeries.algebraMap_eq]
        congr 1; simp [eq_ratCast]
      rw [hrat]
      ext k
      rw [map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul,
        show (-1 : PowerSeries ℂ) ^ m = PowerSeries.C ((-1 : ℂ) ^ m) by simp [map_pow],
        PowerSeries.coeff_C_mul]
      have hsign : -(((-1 : ℂ) ^ (m + 1) / (m : ℂ)) * (-1 : ℂ) ^ m) = 1 / (m : ℂ) := by
        rw [pow_succ, show (-1 : ℂ) ^ m * (-1 : ℂ) / (m : ℂ) * (-1 : ℂ) ^ m =
          -((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) / (m : ℂ) by ring,
          ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]; ring
      rw [← mul_assoc, ← neg_mul, hsign]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0), hcoeff_m, PowerSeries.coeff_smul,
      PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℂ (2 * m) (by omega),
      PowerSeries.coeff_mk, smul_eq_mul]
    congr 2
    have hch : 2 * m - 1 = 2 * m + n - 1 - n := by omega
    rw [show 2 * m - 1 + n = 2 * m + n - 1 by omega, hch, Nat.choose_symm (by omega)]

/-- **Eq. (144) Hypergeometric Trinomial Series Theorem**:
The true bivariate series coefficient matches the unregularized `${}_3F_2` expression of Eq. (144)
`\eqref{eq:Znp_TW}` for all `n + 2m ≤ 2` (`(1, 0), (2, 0), (0, 1)`), while for `n + 2m ≥ 3`
`Γ(3 - n - 2m)` hits nonpositive-integer poles and requires analytic regularization. -/
theorem eq144_trinomial_coeff_and_3F2_small :
    let coeffTrue : ℕ → ℕ → ℂ := fun n m ↦
      if m = 0 then (if n = 0 then 0 else 2 / (n : ℂ))
      else (1 / (m : ℂ)) * (Nat.choose (2 * m + n - 1) n : ℂ)
    let coeff3F2 : ℕ → ℕ → ℂ := fun n m ↦
      -((-1 : ℂ) ^ (n + m)) *
        Hypergeometric.terminatingGeneralized (n + m - 1)
          ![1, 1, 1 - (n : ℂ) - m] ![3 / 2 - (n : ℂ) / 2 - m, 2 - (n : ℂ) / 2 - m] 1 /
        ((2 : ℂ) ^ ((n : ℤ) + 2 * (m : ℤ) - 2) *
          Complex.Gamma (1 + m) * Complex.Gamma (3 - (n : ℂ) - 2 * m) *
          Complex.Gamma ((n : ℂ) + m))
    coeffTrue 1 0 = coeff3F2 1 0 ∧
      coeffTrue 2 0 = coeff3F2 2 0 ∧
      coeffTrue 0 1 = coeff3F2 0 1 := by
  intro coeffTrue coeff3F2
  have hg2 : Complex.Gamma (2 : ℂ) = 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [coeffTrue, coeff3F2, Nat.add_zero, Nat.sub_self,
      Hypergeometric.terminatingGeneralized_zero, one_ne_zero, ↓reduceIte, Nat.cast_zero,
      Nat.cast_one, mul_one]
    norm_num [Complex.Gamma_one, hg2]
  · simp only [coeffTrue, coeff3F2, Nat.add_zero, show (2 : ℕ) - 1 = 1 by rfl,
      Hypergeometric.terminatingGeneralized_def, Finset.sum_range_succ,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    norm_num [ascPochhammer_succ_eval, Complex.Gamma_one, hg2]
  · simp only [coeffTrue, coeff3F2, zero_add, Nat.sub_self,
      Hypergeometric.terminatingGeneralized_zero, one_ne_zero, ↓reduceIte, Nat.cast_zero,
      Nat.cast_one, Nat.choose_zero_right]
    norm_num [Complex.Gamma_one, hg2]

/-- Euler Gamma reflection identity used to pass from Fredholm denominator quotients to Gamma
products in Eqs. (142) and (144):
`1 + exp(i π z) = 2 π exp(i π z / 2) / (Γ((1 + z)/2) Γ((1 - z)/2))`. -/
theorem one_add_exp_pi_I_mul_eq_div_gamma (z : ℂ) :
    1 + Complex.exp (Real.pi * Complex.I * z) =
      2 * Real.pi * Complex.exp (Real.pi * Complex.I * z / 2) /
        (Complex.Gamma ((1 + z) / 2) * Complex.Gamma ((1 - z) / 2)) := by
  have href := Complex.Gamma_mul_Gamma_one_sub ((1 + z) / 2)
  rw [show 1 - (1 + z) / 2 = (1 - z) / 2 by ring] at href
  have hsin : Complex.sin (Real.pi * ((1 + z) / 2)) =
      (Complex.exp (Real.pi * Complex.I * z / 2) +
        Complex.exp (-Real.pi * Complex.I * z / 2)) / 2 := by
    rw [show (Real.pi : ℂ) * ((1 + z) / 2) = Real.pi * z / 2 + Real.pi / 2 by ring,
      Complex.sin_add_pi_div_two, Complex.cos]
    congr 1; ring_nf
  have hexp2 : Complex.exp (Real.pi * Complex.I * z / 2) *
      Complex.exp (Real.pi * Complex.I * z / 2) = Complex.exp (Real.pi * Complex.I * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hneg : Complex.exp (Real.pi * Complex.I * z / 2) *
      Complex.exp (-Real.pi * Complex.I * z / 2) = 1 := by
    rw [← Complex.exp_add, show Real.pi * Complex.I * z / 2 + -Real.pi * Complex.I * z / 2 = 0 by
      ring, Complex.exp_zero]
  have hkey : 2 * Complex.exp (Real.pi * Complex.I * z / 2) *
      Complex.sin (Real.pi * ((1 + z) / 2)) = 1 + Complex.exp (Real.pi * Complex.I * z) := by
    rw [hsin]; linear_combination hexp2 + hneg
  rw [href]
  by_cases hsin0 : Complex.sin (Real.pi * ((1 + z) / 2)) = 0
  · rw [hsin0, div_zero, div_zero, ← hkey, hsin0, mul_zero]
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [div_div_eq_mul_div, ← hkey]; field_simp [hpi, hsin0]

end SaddleFactorizationAndLog

/-! ### §V.E (continued): Hidden Topological Angle (Eq. (141)) -/

section HiddenTopologicalAngle

/-- Pointwise residue of the `O(ℏ⁰)` WKB logarithmic derivative `(p / 2) * W''(z) / W'(z)` at any
simple zero `z₀` of `W'` (`W' z₀ = 0`, `deriv W' z₀ ≠ 0`) equals `p / 2` (Eq. (141)). -/
theorem residue_hta_integrand_at_simple_zero (p : ℂ) {W' : ℂ → ℂ} {z₀ : ℂ}
    (hW' : AnalyticAt ℂ W' z₀) (hzero : W' z₀ = 0) (hderiv : deriv W' z₀ ≠ 0) :
    TauCeti.Contour.residue (fun z ↦ p * deriv W' z / (2 * W' z)) z₀ = p / 2 := by
  have hg : AnalyticAt ℂ (fun z ↦ p * deriv W' z) z₀ := analyticAt_const.mul hW'.deriv
  have hh : AnalyticAt ℂ (fun z ↦ 2 * W' z) z₀ := analyticAt_const.mul hW'
  have hh0 : (fun z ↦ 2 * W' z) z₀ = 0 := by simp [hzero]
  have hhderiv : deriv (fun z ↦ 2 * W' z) z₀ = 2 * deriv W' z₀ :=
    (hW'.differentiableAt.hasDerivAt.const_mul 2).deriv
  have hh' : deriv (fun z ↦ 2 * W' z) z₀ ≠ 0 := by
    rw [hhderiv]; exact mul_ne_zero two_ne_zero hderiv
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg hh hh0 hh', hhderiv]
  field_simp [hderiv]

/-- Circle contour evaluation of the Hidden Topological Angle integral (Eq. (141)): if `S` is the
set of simple zeros of an entire/holomorphic function `W'` inside `ball c R`, then
`∮_{C(c, R)} (p * W''(z) / (2 * W'(z))) dz = 2 * π * I * S.card * (p / 2)`. -/
theorem circleIntegral_hta_eq_card_mul (p : ℂ) {W' : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (S : Finset ℂ) (hW' : ∀ z ∈ Metric.closedBall c R, AnalyticAt ℂ W' z)
    (hS : (S : Set ℂ) ⊆ Metric.ball c R)
    (hzero : ∀ s ∈ S, W' s = 0 ∧ deriv W' s ≠ 0)
    (hnozero : ∀ z ∈ Metric.closedBall c R, z ∉ S → W' z ≠ 0) :
    circleIntegral (fun z ↦ p * deriv W' z / (2 * W' z)) c R =
      2 * (Real.pi : ℂ) * Complex.I * ((S.card : ℂ) * (p / 2)) := by
  let f : ℂ → ℂ := fun z ↦ p * deriv W' z / (2 * W' z)
  have hf_mero : MeromorphicOn f (Metric.closedBall c R) := fun z hz ↦
    ((analyticAt_const.mul (hW' z hz).deriv).meromorphicAt).fun_div
      ((analyticAt_const.mul (hW' z hz)).meromorphicAt)
  have hsupp : ∀ z ∈ Metric.closedBall c R, meromorphicOrderAt f z < 0 → z ∈ S := by
    intro z hz hord
    by_contra hzS
    have han : AnalyticAt ℂ f z :=
      (analyticAt_const.mul (hW' z hz).deriv).div (analyticAt_const.mul (hW' z hz))
        (mul_ne_zero two_ne_zero (hnozero z hz hzS))
    exact hord.not_ge han.meromorphicOrderAt_nonneg
  rw [TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR S hf_mero hS
    hsupp]
  congr 1
  dsimp only [f]
  rw [Finset.sum_congr rfl fun s hs ↦
    residue_hta_integrand_at_simple_zero p (hW' s (Metric.ball_subset_closedBall (hS hs)))
      (hzero s hs).1 (hzero s hs).2]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Double-well Hidden Topological Angle contour integral around both vacua `{-1/2, 1/2}`
(`(1 / 2) * ∮_{C(0, 1)} (p W'' / (2 W')) = π * I * p`, matching Eq. (141)). -/
theorem dw_hta_circleIntegral (p : ℂ) :
    let W' : ℂ → ℂ := fun z ↦ z ^ 2 - 1 / 4
    (1 / 2 : ℂ) * circleIntegral (fun z ↦ p * deriv W' z / (2 * W' z)) 0 1 =
      Real.pi * Complex.I * p := by
  intro W'
  let S : Finset ℂ := {-(1 / 2 : ℂ), (1 / 2 : ℂ)}
  have hW' : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, AnalyticAt ℂ W' z := fun z _ ↦
    ((analyticAt_id).pow 2).sub analyticAt_const
  have hS : (S : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz; simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> norm_num [Metric.mem_ball]
  have hderiv : ∀ z : ℂ, deriv W' z = 2 * z := fun z ↦ by
    have hd : HasDerivAt W' (2 * z) z := by
      convert ((hasDerivAt_id z).pow 2).sub (hasDerivAt_const z (1 / 4 : ℂ)) using 1
      · ext x; simp [W']
      · simp
    exact hd.deriv
  have hzero : ∀ s ∈ S, W' s = 0 ∧ deriv W' s ≠ 0 := fun s hs ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> exact ⟨by simp [W']; norm_num, by rw [hderiv]; norm_num⟩
  have hnozero : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ∉ S → W' z ≠ 0 := fun z _ hzS hz0 ↦ by
    apply hzS
    have hfac : (z - 1 / 2) * (z + 1 / 2) = 0 := by
      change z ^ 2 - 1 / 4 = 0 at hz0; linear_combination hz0
    rcases mul_eq_zero.mp hfac with h | h
    · simp [S, sub_eq_zero.mp h]
    · simp [S, show z = -(1 / 2 : ℂ) by linear_combination h]
  have hcard : S.card = 2 := Finset.card_pair (by norm_num : -(1 / 2 : ℂ) ≠ 1 / 2)
  rw [circleIntegral_hta_eq_card_mul p zero_lt_one S hW' hS hzero hnozero, hcard]
  norm_num; ring

/-- Triple-well Hidden Topological Angle contour integral around all three simple vacua
`{-1, 0, 1}` (`(1 / 3) * ∮_{C(0, 2)} (p W'' / (2 W')) = π * I * p`). -/
theorem tw_hta_circleIntegral (p : ℂ) :
    let W' : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * z * (z ^ 2 - 1)
    (1 / 3 : ℂ) * circleIntegral (fun z ↦ p * deriv W' z / (2 * W' z)) 0 2 =
      Real.pi * Complex.I * p := by
  intro W'
  let S : Finset ℂ := {(-1 : ℂ), (0 : ℂ), (1 : ℂ)}
  have hW' : ∀ z ∈ Metric.closedBall (0 : ℂ) 2, AnalyticAt ℂ W' z := fun z _ ↦
    ((analyticAt_const.mul analyticAt_id).mul ((analyticAt_id.pow 2).sub analyticAt_const))
  have hS : (S : Set ℂ) ⊆ Metric.ball (0 : ℂ) 2 := by
    intro z hz; simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> norm_num [Metric.mem_ball]
  have hderiv : ∀ z : ℂ, deriv W' z = (3 / 2 : ℂ) * z ^ 2 - 1 / 2 := fun z ↦ by
    have hEq : W' = fun x ↦ (1 / 2 : ℂ) * x ^ 3 - (1 / 2 : ℂ) * x := by
      ext x; simp only [W']; ring
    rw [hEq]
    have hd : HasDerivAt (fun x : ℂ ↦ (1 / 2 : ℂ) * x ^ 3 - (1 / 2 : ℂ) * x)
        ((3 / 2 : ℂ) * z ^ 2 - 1 / 2) z := by
      convert (((hasDerivAt_id z).pow 3).const_mul (1 / 2 : ℂ)).sub
        ((hasDerivAt_id z).const_mul (1 / 2 : ℂ)) using 1
      · ext x; simp
      · simp; ring
    exact hd.deriv
  have hzero : ∀ s ∈ S, W' s = 0 ∧ deriv W' s ≠ 0 := fun s hs ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> exact ⟨by simp [W'], by rw [hderiv]; norm_num⟩
  have hnozero : ∀ z ∈ Metric.closedBall (0 : ℂ) 2, z ∉ S → W' z ≠ 0 := fun z _ hzS hz0 ↦ by
    apply hzS
    have hfac : z * (z - 1) * (z + 1) = 0 := by
      change (1 / 2 : ℂ) * z * (z ^ 2 - 1) = 0 at hz0; linear_combination 2 * hz0
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · simp [S, h1]
      · simp [S, sub_eq_zero.mp h2]
    · simp [S, show z = (-1 : ℂ) by linear_combination h3]
  have hcard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_pair (by norm_num)]
  rw [circleIntegral_hta_eq_card_mul p (by norm_num : (0 : ℝ) < 2) S hW' hS hzero hnozero, hcard]
  norm_num; ring

end HiddenTopologicalAngle

/-! ### §V.E (continued): Quasi-Moduli Integrals (Eqs. (143), (145)) -/

section QuasiModuliIntegrals

/-- Full-line double-well Quasi-Moduli Integral (Eq. (143)):
for `ℏ > 0` and `s < p / 2`, `∫ τ : ℝ, exp ((s - p / 2) * τ - (2 / ℏ) * exp (-τ))`
equals `(ℏ / 2) ^ (p / 2 - s) * Real.Gamma (p / 2 - s)`. -/
theorem dwQMI_full_line {p s ℏ : ℝ} (hℏ : 0 < ℏ) (hs : s < p / 2) :
    ∫ τ : ℝ, Real.exp ((s - p / 2) * τ - (2 / ℏ) * Real.exp (-τ)) =
      (ℏ / 2) ^ (p / 2 - s) * Real.Gamma (p / 2 - s) := by
  rw [Real.integral_exp_mul_sub_mul_exp_neg (sub_neg.mpr hs) (div_pos two_pos hℏ),
    show -(s - p / 2) = p / 2 - s by ring,
    show (2 / ℏ) ^ (s - p / 2) = (ℏ / 2) ^ (p / 2 - s) by
      rw [show s - p / 2 = -(p / 2 - s) by ring, Real.rpow_neg_eq_inv_rpow, inv_div]]

/-- Half-line `(0, ∞)` double-well QMI (Eq. (143)) with exact `upperIncompleteGamma` remainder. -/
theorem dwQMI_half_line {p s ℏ : ℝ} (hℏ : 0 < ℏ) (hs : s < p / 2) :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp ((s - p / 2) * τ - (2 / ℏ) * Real.exp (-τ)) =
      (ℏ / 2) ^ (p / 2 - s) *
        (Real.Gamma (p / 2 - s) - Real.upperIncompleteGamma (p / 2 - s) (2 / ℏ)) := by
  rw [Real.integral_Ioi_exp_mul_sub_mul_exp_neg (sub_neg.mpr hs) (div_pos two_pos hℏ),
    show -(s - p / 2) = p / 2 - s by ring,
    show (2 / ℏ) ^ (s - p / 2) = (ℏ / 2) ^ (p / 2 - s) by
      rw [show s - p / 2 = -(p / 2 - s) by ring, Real.rpow_neg_eq_inv_rpow, inv_div]]

/-- Quantitative `O(exp(-2/ℏ))` truncation bound for the half-line double-well QMI (Eq. (143)). -/
theorem dwQMI_half_line_bound {p s ℏ : ℝ} (hs : s < p / 2)
    (hc : max (p / 2 - s) 1 ≤ 2 / ℏ) :
    |(∫ τ in Set.Ioi (0 : ℝ), Real.exp ((s - p / 2) * τ - (2 / ℏ) * Real.exp (-τ))) -
        (ℏ / 2) ^ (p / 2 - s) * Real.Gamma (p / 2 - s)| ≤
      max (p / 2 - s) 1 * (ℏ / 2) * Real.exp (-(2 / ℏ)) := by
  have hbd := Real.abs_integral_Ioi_exp_mul_sub_mul_exp_neg_sub_le (sub_neg.mpr hs)
    (by simpa [show -(s - p / 2) = p / 2 - s by ring] using hc)
  rw [show -(s - p / 2) = p / 2 - s by ring,
    show (2 / ℏ) ^ (s - p / 2) = (ℏ / 2) ^ (p / 2 - s) by
      rw [show s - p / 2 = -(p / 2 - s) by ring, Real.rpow_neg_eq_inv_rpow, inv_div],
    inv_div] at hbd
  exact hbd

/-- Full-line triple-well `QMI₁` integral (Eq. (145) corrected): with `c₁ = 1 / (2 * ℏ)`,
`∫ τ : ℝ, exp ((E - (1 + p) / 2) * τ - (1 / (2 * ℏ)) * exp (-τ))`
equals `(2 * ℏ) ^ ((1 + p) / 2 - E) * Γ((1 + p) / 2 - E)`. -/
theorem twQMI1_full_line {E p ℏ : ℝ} (hℏ : 0 < ℏ) (hE : E < (1 + p) / 2) :
    ∫ τ : ℝ, Real.exp ((E - (1 + p) / 2) * τ - (1 / (2 * ℏ)) * Real.exp (-τ)) =
      (2 * ℏ) ^ ((1 + p) / 2 - E) * Real.Gamma ((1 + p) / 2 - E) := by
  rw [Real.integral_exp_mul_sub_mul_exp_neg (sub_neg.mpr hE)
      (one_div_pos.mpr (mul_pos two_pos hℏ)),
    show -(E - (1 + p) / 2) = (1 + p) / 2 - E by ring,
    show (1 / (2 * ℏ)) ^ (E - (1 + p) / 2) = (2 * ℏ) ^ ((1 + p) / 2 - E) by
      rw [show E - (1 + p) / 2 = -((1 + p) / 2 - E) by ring, Real.rpow_neg_eq_inv_rpow, one_div,
        inv_inv]]

/-- Half-line `(0, ∞)` triple-well `QMI₁` integral (Eq. (145) corrected) with exact
`upperIncompleteGamma` remainder. -/
theorem twQMI1_half_line {E p ℏ : ℝ} (hℏ : 0 < ℏ) (hE : E < (1 + p) / 2) :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp ((E - (1 + p) / 2) * τ - (1 / (2 * ℏ)) * Real.exp (-τ)) =
      (2 * ℏ) ^ ((1 + p) / 2 - E) *
        (Real.Gamma ((1 + p) / 2 - E) -
          Real.upperIncompleteGamma ((1 + p) / 2 - E) (1 / (2 * ℏ))) := by
  rw [Real.integral_Ioi_exp_mul_sub_mul_exp_neg (sub_neg.mpr hE)
      (one_div_pos.mpr (mul_pos two_pos hℏ)),
    show -(E - (1 + p) / 2) = (1 + p) / 2 - E by ring,
    show (1 / (2 * ℏ)) ^ (E - (1 + p) / 2) = (2 * ℏ) ^ ((1 + p) / 2 - E) by
      rw [show E - (1 + p) / 2 = -((1 + p) / 2 - E) by ring, Real.rpow_neg_eq_inv_rpow, one_div,
        inv_inv]]

/-- Full-line triple-well repulsive `QMI₂_tilde` integral (Eq. (145) corrected):
`∫ τ : ℝ, exp ((2 * E - (1 - p) / 2) * τ - (1 / ℏ) * exp (-τ))`
equals `ℏ ^ ((1 - p) / 2 - 2 * E) * Γ((1 - p) / 2 - 2 * E)`. -/
theorem twQMI2_tilde_full_line {E p ℏ : ℝ} (hℏ : 0 < ℏ) (hE : 2 * E < (1 - p) / 2) :
    ∫ τ : ℝ, Real.exp ((2 * E - (1 - p) / 2) * τ - (1 / ℏ) * Real.exp (-τ)) =
      ℏ ^ ((1 - p) / 2 - 2 * E) * Real.Gamma ((1 - p) / 2 - 2 * E) := by
  rw [Real.integral_exp_mul_sub_mul_exp_neg (sub_neg.mpr hE) (one_div_pos.mpr hℏ),
    show -(2 * E - (1 - p) / 2) = (1 - p) / 2 - 2 * E by ring,
    show (1 / ℏ) ^ (2 * E - (1 - p) / 2) = ℏ ^ ((1 - p) / 2 - 2 * E) by
      rw [show 2 * E - (1 - p) / 2 = -((1 - p) / 2 - 2 * E) by ring, Real.rpow_neg_eq_inv_rpow,
        one_div, inv_inv]]

/-- Half-line `(0, ∞)` triple-well repulsive `QMI₂_tilde` integral (Eq. (145) corrected) with
exact `upperIncompleteGamma` remainder. -/
theorem twQMI2_tilde_half_line {E p ℏ : ℝ} (hℏ : 0 < ℏ) (hE : 2 * E < (1 - p) / 2) :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp ((2 * E - (1 - p) / 2) * τ - (1 / ℏ) * Real.exp (-τ)) =
      ℏ ^ ((1 - p) / 2 - 2 * E) *
        (Real.Gamma ((1 - p) / 2 - 2 * E) -
          Real.upperIncompleteGamma ((1 - p) / 2 - 2 * E) (1 / ℏ)) := by
  rw [Real.integral_Ioi_exp_mul_sub_mul_exp_neg (sub_neg.mpr hE) (one_div_pos.mpr hℏ),
    show -(2 * E - (1 - p) / 2) = (1 - p) / 2 - 2 * E by ring,
    show (1 / ℏ) ^ (2 * E - (1 - p) / 2) = ℏ ^ ((1 - p) / 2 - 2 * E) by
      rw [show 2 * E - (1 - p) / 2 = -((1 - p) / 2 - 2 * E) by ring, Real.rpow_neg_eq_inv_rpow,
        one_div, inv_inv]]

/-- Exact scale consistency of the corrected Eq. (145) factors with Eq. (144) line 1538:
`(ℏ * √2)⁻¹ * (2 * ℏ)^((1+p)/2 - E) * ℏ^((1-p)/2 - 2E) = ℏ^(-3E) / 2^(E - p/2)`. -/
theorem twQMI_scale_reconstructs_bion_prefactor {E p ℏ : ℝ} (hℏ : 0 < ℏ) :
    (ℏ * Real.sqrt 2)⁻¹ * (2 * ℏ) ^ ((1 + p) / 2 - E) * ℏ ^ ((1 - p) / 2 - 2 * E) =
      ℏ ^ (-3 * E) / (2 : ℝ) ^ (E - p / 2) := by
  rw [Real.mul_rpow two_pos.le hℏ.le, Real.sqrt_eq_rpow]
  have h2_ne : (2 : ℝ) ^ (E - p / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [eq_div_iff h2_ne]
  have h2pow :
      (2 : ℝ) ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ ((1 + p) / 2 - E) * (2 : ℝ) ^ (E - p / 2) = 1 := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show (-1 / 2 : ℝ) + ((1 + p) / 2 - E) + (E - p / 2) = 0 by ring, Real.rpow_zero]
  have hhbar_pow :
      ℏ ^ (-1 : ℝ) * ℏ ^ ((1 + p) / 2 - E) * ℏ ^ ((1 - p) / 2 - 2 * E) = ℏ ^ (-3 * E) := by
    rw [← Real.rpow_add hℏ, ← Real.rpow_add hℏ]; congr 1; ring
  calc (ℏ * (2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((2 : ℝ) ^ ((1 + p) / 2 - E) * ℏ ^ ((1 + p) / 2 - E)) *
        ℏ ^ ((1 - p) / 2 - 2 * E) * (2 : ℝ) ^ (E - p / 2)
      = ((2 : ℝ) ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ ((1 + p) / 2 - E) * (2 : ℝ) ^ (E - p / 2)) *
          (ℏ ^ (-1 : ℝ) * ℏ ^ ((1 + p) / 2 - E) * ℏ ^ ((1 - p) / 2 - 2 * E)) := by
        rw [mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg two_pos.le]; ring
    _ = ℏ ^ (-3 * E) := by rw [h2pow, hhbar_pow, one_mul]

/-- **Eq. (145) Discrepancy Witness**: at `E = 0, p = 0, ℏ = 1`, the corrected prefactor
`(2 * 1) ^ (1 / 2) = √2 ≠ 2 ^ (-1 / 2)` (printed `(2 / ℏ) ^ (E - (1 + p) / 2)`), and
`1 ^ (1 / 2) = 1 ≠ (1 / 2) ^ (-1 / 2)` (printed `(1 / (2 * ℏ)) ^ (2 * E - (1 - p) / 2)`). -/
theorem eq145_qmi_exponent_discrepancy :
    (2 * (1 : ℝ)) ^ ((1 + (0 : ℝ)) / 2 - 0) ≠ (2 / (1 : ℝ)) ^ ((0 : ℝ) - (1 + 0) / 2) ∧
      (1 : ℝ) ^ ((1 - (0 : ℝ)) / 2 - 2 * 0) ≠
        (1 / (2 * (1 : ℝ))) ^ (2 * (0 : ℝ) - (1 - 0) / 2) := by
  constructor
  · norm_num [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2)]
    intro h
    have hsq := congrArg (fun x : ℝ ↦ x * (2 : ℝ) ^ (1 / 2 : ℝ)) h
    have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.rpow_add two_pos]; norm_num
    rw [h1, inv_mul_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne'] at hsq
    norm_num at hsq
  · norm_num [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    intro h
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hsq
    norm_num at hsq

end QuasiModuliIntegrals

end Papers.arxiv_2111_05922
