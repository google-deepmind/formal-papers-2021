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

public import Papers.arxiv_2111_05922.DoubleWellTransseries
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Triple-Well Spectral Transseries, Spectral Flow, and Tunneling Matrix (arXiv:2111.05922v4)

Formalization of the nonperturbative energy-shift transseries for the quantum-deformed triple-well
potential across all six inner/outer regimes, exact `Asymptotics.IsBigO` quantization residuals for
lateral Borel and median-resummed Fredholm determinants, triple-well spectral flow (`Flow.pdf`),
and the 3-by-3 tunneling transfer matrix `δM` with its eigensystem and unified eigenstate `δψ_#`.

## Source correspondence

* `SUSYexactWKB.tex` (`arXiv:2111.05922v4`):
  - §V.B Eqs. (80)–(85): triple-well Borel transseries across all six inner/outer regimes.
  - §VI.A Eqs. (154)–(160): median-resummed triple-well transseries.
  - §VI.B Fig. 5 (`Flow.pdf`): triple-well spectral flow and QES/fading level counts
    (`twOuterFading_iff_lt_half_toNat`).
  - §VI.B Eqs. (161)–(164): 3-by-3 tunneling transfer matrix `δM`, eigensystem, and `δψ_#`.

## Formalization Notes

Formally witnessed in this module:
1. Eq. (84): printed NLO denominator `π Γ Γ` omits the factor `2` present in Eq. (158).
2. Eq. (82): printed bracket `Ψ^{(1)}_{±2}` omits `- π * tan (π * (k - q) / 2)`.
3. Eq. (156): printed bracket `Ψ^{(1)}_0 - 3π cot (π(k - q)/2)` omits `- π tan (π(k - q)/2)`.
4. Eq. (85): printed bracket `Ψ^{(2)}_{±2}` omits `-π tan (πq/2)` (`ε = 1`) / `+π cot (πq/2)`
   (`ε = -1`).
5. Eq. (160): omits the square on `Γ (-1 - 2k - q)` and omits `- π ε (tan (πq/2)) ^ ε` inside
   the bracket (exact trig coefficient `- 2π (cos (πq) + 2ε) / sin (πq)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_05922

open scoped Topology
open Filter Asymptotics


/-! ### Triple-well spectral transseries (all six regimes) -/

section TripleWellTransseries
open Complex (sin cos exp I Gamma digamma log cot tan I_sq exp_add exp_neg exp_zero sin_add
  cos_add sin_neg cos_neg sin_add_pi_div_two cos_add_pi_div_two sin_sub_pi_div_two
  cos_sub_pi_div_two cpow_add cpow_neg cpow_neg_one cpow_def_of_ne_zero)

private lemma twBbarLeading_mul (E p ℏ B : ℂ) :
    twBbarLeading E p ℏ B = B * twBbarLeading E p ℏ 1 := by simp; ring
private lemma tw_beta_isBigO_sq {E p ℏ a b e2 eℏ Ψ : ℂ} (hℏ : ℏ ≠ 0) (ha : ∀ m : ℕ, a ≠ -(m : ℂ))
    (hb : ∀ m : ℕ, b ≠ -(m : ℂ)) (ha_eq : ∀ δ : ℂ, E + δ + (1 - p) / 2 = a + 1 * δ)
    (hb_eq : ∀ δ : ℂ, 2 * (E + δ) + (1 + p) / 2 = b + 2 * δ) (he2 : -1 - (E - p / 2) = e2)
    (heℏ : -3 * E = eℏ) (hL : digamma a + 2 * digamma b + 3 * log ℏ + log 2 = Ψ) :
    (fun δ ↦ twBbarLeading (E + δ) p ℏ 1 - 4 * Real.pi * ((2 : ℂ) ^ e2 * ℏ ^ eℏ /
      (Gamma a * Gamma b)) * (1 - Ψ * δ)) =O[𝓝 0] (· ^ 2) := by
  have h2 : 2 * ((2 : ℂ) ^ (E - p / 2))⁻¹ = 4 * (2 : ℂ) ^ e2 := by
    rw [← he2, sub_eq_add_neg (-1 : ℂ), cpow_add _ _ two_ne_zero, cpow_neg_one, cpow_neg]; ring
  have hpow (δ : ℂ) : ℏ ^ (-3 * (E + δ)) / (2 : ℂ) ^ (E + δ - p / 2) = (ℏ ^ (-3 * E) / (2 : ℂ) ^
      (E - p / 2)) * exp (-(3 * log ℏ + log 2) * δ) := by
    rw [show -3 * (E + δ) = -3 * E + (-3) * δ by ring, show E + δ - p / 2 = (E - p / 2) + 1 * δ by
        ring, cpow_shift_exp hℏ, cpow_shift_exp two_ne_zero, mul_div_mul_comm,
      div_eq_mul_inv (a := exp _), ← exp_neg, ← exp_add]; congr 2; ring
  have hC : 2 * Real.pi * (ℏ ^ (-3 * E) / (2 : ℂ) ^ (E - p / 2)) * (Gamma a)⁻¹ * (Gamma b)⁻¹ =
      4 * Real.pi * ((2 : ℂ) ^ e2 * ℏ ^ eℏ / (Gamma a * Gamma b)) := by
    rw [div_eq_mul_inv (ℏ ^ _), div_eq_mul_inv (_ * _), mul_inv, heℏ]
    linear_combination Real.pi * ℏ ^ eℏ * (Gamma a)⁻¹ * (Gamma b)⁻¹ * h2
  refine bigO_eq (beta_product_isBigO_sq (C := 2 * Real.pi * (ℏ ^ (-3 * E) / (2 : ℂ) ^
    (E - p / 2))) (a := a) (b := b) (c₁ := 1) (c₂ := 2) (r := -(3 * log ℏ + log 2)) ha hb)
    fun δ ↦ ?_
  rw [hC, show 1 * digamma a + 2 * digamma b - -(3 * log ℏ + log 2) = Ψ by linear_combination hL,
    twBbarLeading_apply, hpow δ, ha_eq δ, hb_eq δ]; ring
private abbrev twIB (k : ℕ) (q ℏ : ℂ) : ℂ := (2 : ℂ) ^ (-(2 + (k : ℂ) - q) / 2) *
  ℏ ^ (-(1 + 3 * (k : ℂ) - q) / 2) / (Gamma (1 + k) * Gamma (1 / 2 + ((k : ℂ) - q) / 2))
private abbrev twIA (k : ℕ) (q ℏ : ℂ) : ℂ := (2 : ℂ) ^ (-(2 + (k : ℂ) - q) / 2) *
  ℏ ^ (-(1 + 3 * (k : ℂ) - q) / 2) * Gamma (1 / 2 - ((k : ℂ) - q) / 2) / (Real.pi * Gamma (1 + k))
private abbrev twOB (k : ℕ) (q ℏ : ℂ) : ℂ := (2 : ℂ) ^ (-(3 + 2 * (k : ℂ)) / 2) *
  ℏ ^ (-(2 + 3 * (k : ℂ) + q)) / (Gamma (1 + k) * Gamma (2 + 2 * (k : ℂ) + q))
private abbrev twOA (k : ℕ) (q ℏ : ℂ) : ℂ := (2 : ℂ) ^ (-(3 + 2 * (k : ℂ)) / 2) *
  ℏ ^ (-(2 + 3 * (k : ℂ) + q)) * Gamma (-1 - 2 * (k : ℂ) - q) / (Real.pi * Gamma (1 + k))
private lemma tw_inner_beta_isBigO_sq {k : ℕ} {q ℏ : ℂ} (hℏ : ℏ ≠ 0)
    (hq : ∀ m : ℕ, 1 / 2 + ((k : ℂ) - q) / 2 ≠ -(m : ℂ)) :
    (fun δ ↦ twBbarLeading (twInnerHarmonicEnergy k (twParamOfQ q) + δ) (twParamOfQ q) ℏ 1 -
      4 * Real.pi * twIB k q ℏ * (1 - twPolygammaPsi1 0 k (twParamOfQ q) ℏ * δ)) =O[𝓝 0]
      (· ^ 2) := by
  simpa only [twIB, mul_comm (Gamma (1 + (k : ℂ))) _] using tw_beta_isBigO_sq hℏ hq
    (one_add_nat_ne_neg_nat k) (fun δ ↦ by simp; ring) (fun δ ↦ by simp; ring)
    (by simp; ring) (by simp; ring) (by rw [twPolygammaPsi1_twParamOfQ]; simp; ring_nf)
private lemma tw_outer_beta_isBigO_sq {k : ℕ} {q ℏ : ℂ} (hℏ : ℏ ≠ 0)
    (hq : ∀ m : ℕ, 2 + 2 * (k : ℂ) + q ≠ -(m : ℂ)) :
    (fun δ ↦ twBbarLeading (twOuterHarmonicEnergy k (twParamOfQ q) + δ) (twParamOfQ q) ℏ 1 -
      4 * Real.pi * twOB k q ℏ * (1 - twPolygammaPsi2 0 k (twParamOfQ q) ℏ * δ)) =O[𝓝 0]
      (· ^ 2) :=
  tw_beta_isBigO_sq hℏ (one_add_nat_ne_neg_nat k) hq (fun δ ↦ by simp; ring)
    (fun δ ↦ by simp; ring) (by simp; ring) (by simp; ring)
    (by rw [twPolygammaPsi2_twParamOfQ]; simp; ring)


private lemma tw_inner_theta2_same (k : ℕ) :
    ∃ m : ℤ, (k : ℂ) / 2 + (1 + (-1 : ℂ) ^ k) / 4 = (m : ℂ) + 1 / 2 := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩ <;>
    [exact ⟨r, by simp [pow_mul]; ring⟩; exact ⟨r, by simp [pow_add, pow_mul]; ring⟩]
private lemma tw_inner_theta2_opp (k : ℕ) :
    ∃ m : ℤ, (k : ℂ) / 2 + (1 + -((-1 : ℂ) ^ k)) / 4 = (m : ℂ) := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩ <;>
    [exact ⟨r, by simp [pow_mul]⟩; exact ⟨r + 1, by simp [pow_add, pow_mul]; ring⟩]
private lemma tw_outer_theta2_cancel (q : ℤ) :
    ∃ m : ℤ, (3 * twParamOfQ q + (-1 : ℂ) ^ q) / 4 = (m : ℂ) + 1 / 2 := by
  rcases Int.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
    [exact ⟨r, by rw [Even.neg_one_zpow ⟨r, rfl⟩]; simp; ring⟩;
     exact ⟨r, by rw [Odd.neg_one_zpow ⟨r, rfl⟩]; simp; ring⟩]
private lemma tw_outer_theta2_aligned (q : ℤ) :
    ∃ m : ℤ, (3 * twParamOfQ q + (-1 : ℂ) ^ (q + 1)) / 4 = (m : ℂ) := by
  rcases Int.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
    [exact ⟨r, by rw [Odd.neg_one_zpow ⟨r, by ring⟩]; simp; ring⟩;
     exact ⟨r + 1, by rw [Even.neg_one_zpow ⟨r + 1, by ring⟩]; simp; ring⟩]
private lemma tw_inner_m1 {k : ℕ} {q : ℤ} (h : Odd ((k : ℤ) + q)) :
    ∃ m₁ : ℤ, ((k : ℂ) - q) / 2 = (m₁ : ℂ) + 1 / 2 := by
  obtain ⟨r, _⟩ := h; refine ⟨(k : ℤ) - r - 1, ?_⟩
  have h1 : (k : ℂ) - q = 2 * (((k : ℤ) - r - 1 : ℤ) : ℂ) + 1 := by
    exact_mod_cast (by omega : (k : ℤ) - q = 2 * ((k : ℤ) - r - 1) + 1)
  linear_combination h1 / 2
private lemma tw_inner_nonpole_of_odd_le {k : ℕ} {q : ℤ} (_ : Odd ((k : ℤ) + q)) (hq : q ≤ k) :
    ∀ m : ℕ, 1 / 2 + ((k : ℂ) - q) / 2 ≠ -(m : ℂ) := fun m hm ↦ by
  have := congrArg Complex.re hm; simp at this
  linarith [show (q : ℝ) ≤ k by exact_mod_cast hq, Nat.cast_nonneg (α := ℝ) m]
private lemma tw_outer_nonpole_of_le {k : ℕ} {q : ℤ} (hkq : -1 ≤ 2 * (k : ℤ) + q) :
    ∀ m : ℕ, 2 + 2 * (k : ℂ) + q ≠ -(m : ℂ) := fun m hm ↦ by
  have := congrArg Complex.re hm; simp at this
  linarith [show (-1 : ℝ) ≤ 2 * (k : ℝ) + q by exact_mod_cast hkq, Nat.cast_nonneg (α := ℝ) m]
private lemma tw_inner_refl_beta {k : ℕ} {q ℏ : ℂ} (hq : ∀ n : ℤ, (k : ℂ) + q ≠ 2 * n + 1) :
    4 * Real.pi * twIB k q ℏ = 4 * Real.pi * cos (Real.pi * ((k : ℂ) - q) / 2) * twIA k q ℏ := by
  have href := inv_Gamma_eq_Gamma_one_sub_mul_sin (z := 1 / 2 + ((k : ℂ) - q) / 2) fun j hj ↦
    hq ((k : ℤ) - j - 1) (by push_cast at hj ⊢; linear_combination -2 * hj)
  rw [show 1 - (1 / 2 + ((k : ℂ) - q) / 2) = 1 / 2 - ((k : ℂ) - q) / 2 by ring,
    show Real.pi * (1 / 2 + ((k : ℂ) - q) / 2) = Real.pi * ((k : ℂ) - q) / 2 + Real.pi / 2 by
      ring, sin_add_pi_div_two] at href
  dsimp only [twIB, twIA]; rw [div_mul_eq_div_mul_one_div, one_div, href]; field_simp [pi_ne_zero_c]
private lemma tw_outer_refl_beta {k : ℕ} {q ℏ : ℂ} (hq : ∀ n : ℤ, q ≠ n) :
    4 * Real.pi * twOB k q ℏ = 4 * Real.pi * sin (Real.pi * q) * twOA k q ℏ := by
  have href := inv_Gamma_eq_Gamma_one_sub_mul_sin (z := 2 + 2 * (k : ℂ) + q) fun j hj ↦
    hq ((j : ℤ) - 1 - 2 * k) (by push_cast at hj ⊢; linear_combination hj)
  rw [show 1 - (2 + 2 * (k : ℂ) + q) = -1 - 2 * (k : ℂ) - q by ring,
    show sin (Real.pi * (2 + 2 * (k : ℂ) + q)) = sin (Real.pi * q) by
      rw [show Real.pi * (2 + 2 * (k : ℂ) + q) = Real.pi * q + (((2 * (k + 1) : ℕ) : ℤ) : ℂ) *
        Real.pi by push_cast; ring, csin_add_int_pi, zpow_natCast, pow_mul]; norm_num] at href
  dsimp only [twOB, twOA]; rw [div_mul_eq_div_mul_one_div, one_div, href]; field_simp [pi_ne_zero_c]
private lemma twPolygammaPsi1_shift (sign : Bool) (k : ℕ) (p ℏ : ℂ) :
    twPolygammaPsi1 0 k p ℏ + 2 * (if sign then 1 else -1) * Real.pi * I =
      twPolygammaPsi1 (if sign then 2 else -2) k p ℏ := by
  cases sign <;> simp [twPolygammaPsi1_apply] <;> ring
private lemma twPolygammaPsi2_shift (sign : Bool) (k : ℕ) (p ℏ : ℂ) :
    twPolygammaPsi2 0 k p ℏ + 2 * (if sign then 1 else -1) * Real.pi * I =
      twPolygammaPsi2 (if sign then 2 else -2) k p ℏ := by
  cases sign <;> simp [twPolygammaPsi2_apply] <;> ring
private lemma cexp_neg_s_half_add (sign : Bool) (δ : ℂ) :
    exp ((if sign then (-1 : ℂ) else 1) * Real.pi * I * (1 / 2 + 2 * δ)) =
      (-(if sign then (1 : ℂ) else -1) * I) *
        exp (-2 * (if sign then (1 : ℂ) else -1) * Real.pi * I * δ) := by
  rw [show (if sign then (-1 : ℂ) else 1) * Real.pi * I * (1 / 2 + 2 * δ) =
      -(if sign then (1 : ℂ) else -1) * Real.pi * I / 2 + (-2 * (if sign then (1 : ℂ) else -1) *
      Real.pi * I * δ) by cases sign <;> simp <;> ring,
    exp_add, cexp_neg_s_pi_I_half (by cases sign <;> simp)]
private lemma neg_one_pow_mul_zpow_sub (k : ℕ) (n : ℤ) :
    (-1 : ℂ) ^ k * (-1 : ℂ) ^ (n - (k : ℤ)) = (-1 : ℂ) ^ n := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
private lemma neg_one_zpow_succ_of_odd {k : ℕ} {q : ℤ} (h : Odd ((k : ℤ) + q)) :
    (-1 : ℂ) ^ (q + 1) = (-1 : ℂ) ^ k := by
  obtain ⟨r, _⟩ := h; rw [show q + 1 = 2 * (r + 1) + (-k : ℤ) by omega, zpow_add₀ (by norm_num),
    zpow_mul, zpow_neg, zpow_natCast, ← inv_pow]; norm_num
private lemma tw_inner_cos1 (k : ℕ) (q δ : ℂ) {m₁ : ℤ}
    (hm₁ : ((k : ℂ) - q) / 2 = (m₁ : ℂ) + 1 / 2) : cos (Real.pi * ((k : ℂ) / 2 +
    (1 - 3 * twParamOfQ q) / 4 + δ)) = -((-1 : ℂ) ^ m₁) * sin (Real.pi * δ) := by
  rw [show (k : ℂ) / 2 + (1 - 3 * twParamOfQ q) / 4 + δ = ((k : ℂ) - q) / 2 + δ by
    simp [twParamOfQ_apply]; ring, hm₁, ccos_pi_half_add_int]
private lemma tw_inner_same_trig (sign : Bool) (k : ℕ) (q δ : ℂ) {m₂ : ℤ}
    (hm₂ : (k : ℂ) / 2 + (1 + (-1 : ℂ) ^ k) / 4 = (m₂ : ℂ) + 1 / 2) :
    let s : ℂ := if sign then 1 else -1
    cos (Real.pi * ((k : ℂ) / 2 + (1 + (-1 : ℂ) ^ k) / 4 + δ)) =
      -((-1 : ℂ) ^ m₂) * sin (Real.pi * δ) ∧
    (-1 : ℂ) ^ k * exp ((if sign then (-1 : ℂ) else 1) * Real.pi * I *
        (1 / 2 - (3 * twParamOfQ q - (-1 : ℂ) ^ k) / 4 + 2 * δ)) = (-1 : ℂ) ^ m₂ * (-s * I) *
      exp (-s * I * (Real.pi * ((k : ℂ) - q) / 2)) * exp (-2 * s * Real.pi * I * δ) := by
  intro s; refine ⟨by rw [add_comm _ δ, add_comm δ, hm₂, ccos_pi_half_add_int], ?_⟩
  rw [show 1 / 2 - (3 * twParamOfQ q - (-1 : ℂ) ^ k) / 4 + 2 * δ = ((m₂ - (k : ℤ) : ℤ) : ℂ) +
      (1 / 2 + ((k : ℂ) - q) / 2 + 2 * δ) by
        simp only [twParamOfQ_apply]; push_cast; linear_combination hm₂,
    cexp_s_pi_I_add_int (by cases sign <;> simp), ← mul_assoc, neg_one_pow_mul_zpow_sub,
    show (if sign then (-1 : ℂ) else 1) * Real.pi * I * (1 / 2 + ((k : ℂ) - q) / 2 + 2 * δ) =
      (-(if sign then (1 : ℂ) else -1) * Real.pi * I / 2) + (-s * I * (Real.pi * ((k : ℂ) - q) /
      2)) + (-2 * s * Real.pi * I * δ) by cases sign <;> simp [s] <;> ring,
    exp_add, exp_add, cexp_neg_s_pi_I_half (by cases sign <;> simp)]; dsimp only [s]; ring
private lemma tw_inner_dw_linear (sign : Bool) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    {k : ℕ} {q ℏ θ u c₀ : ℂ} (δ₁ δ₂ : ℂ)
    (hnp : ∀ m : ℕ, 1 / 2 + ((k : ℂ) - q) / 2 ≠ -(m : ℂ)) (hℏ : ℏ ≠ 0)
    (hprod : ∀ δ, 4 * cos (Real.pi * ((k : ℂ) / 2 + (1 - 3 * twParamOfQ q) / 4 + δ)) *
        cos (Real.pi * ((k : ℂ) / 2 + (1 + ε) / 4 + δ)) =
      c₀ * (4 * sin (Real.pi * δ) * sin (θ + Real.pi * δ)))
    (hexp : ∀ δ, (-1 : ℂ) ^ k * exp ((if sign then (-1 : ℂ) else 1) * Real.pi * I *
        (1 / 2 - (3 * twParamOfQ q - ε) / 4 + 2 * δ)) =
      -c₀ * u * exp (-2 * (if sign then 1 else -1) * Real.pi * I * δ))
    (hδ₁ : 4 * Real.pi * sin θ * δ₁ = 4 * Real.pi * twIB k q ℏ * u)
    (hδ₂ : 4 * Real.pi * sin θ * δ₂ + 4 * (Real.pi : ℂ) ^ 2 * cos θ * δ₁ ^ 2 =
      -(4 * Real.pi * twIB k q ℏ) * u * (twPolygammaPsi1 0 k (twParamOfQ q) ℏ +
        2 * (if sign then 1 else -1) * Real.pi * I) * δ₁) :
    (fun B₀ : ℂ ↦ let p := twParamOfQ q; let E := twInnerHarmonicEnergy k p +
      (δ₁ * B₀ + δ₂ * B₀ ^ 2)
      twFredholmDWFactor sign ε p (dwAbarLeading E) (twBbarLeading E p ℏ B₀)) =O[𝓝 0] (· ^ 3) := by
  refine bigO_mul_congr (fun B₀ : ℂ ↦ let δ := δ₁ * B₀ + δ₂ * B₀ ^ 2; (-1 : ℂ) ^ k * exp
    ((if sign then (1 : ℂ) else -1) * Real.pi * I * (1 / 2 - (3 * twParamOfQ q - ε) / 4 + 2 * δ))
    * c₀) (linear_DW_residual_isBigO (tw_inner_beta_isBigO_sq hℏ hnp) hδ₁ hδ₂) fun B₀ ↦ ?_
  dsimp only; set δ := δ₁ * B₀ + δ₂ * B₀ ^ 2
  rw [twFredholmDWFactor_inner_trig_eq sign k hε, twBbarLeading_mul (B := B₀), hprod δ,
    mul_right_comm ((-1 : ℂ) ^ k) (B₀ * _), hexp δ]; ring

/-- Triple-well inner-vacuum lateral Borel shift in the cancelling branch `ε = (-1)^q`,
`k + q` odd, through `O(B₀ ^ 2)`. -/
def twInnerShiftBorelCancel (sign : Bool) (k : ℕ) (q : ℤ) (ℏ B₀ : ℂ) : ℂ :=
  let s : ℂ := if sign then 1 else -1;
  let b := (2 : ℂ) ^ (-(2 + (k : ℂ) - q) / 2) * ℏ ^ (-(1 + 3 * (k : ℂ) - q) / 2) /
    (Complex.Gamma (1 + k) * Complex.Gamma (1 / 2 + ((k : ℂ) - q) / 2));
  -s * Complex.I * b * B₀ +
    b ^ 2 * twPolygammaPsi1 (if sign then 2 else -2) k (twParamOfQ q) ℏ * B₀ ^ 2

/-- Triple-well inner-vacuum `ε = (-1)^q` (`k + q` odd) lateral Borel residual is `O(B₀ ^ 3)`. -/
theorem twFredholmDWFactor_inner_cancel_isBigO (sign : Bool) (k : ℕ) (q : ℤ)
    (hodd : Odd ((k : ℤ) + q)) (hq : q ≤ k) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℂ ↦
      let p := twParamOfQ q
      let E := twInnerHarmonicEnergy k p + twInnerShiftBorelCancel sign k q ℏ B₀
      twFredholmDWFactor sign ((-1 : ℂ) ^ q) p (dwAbarLeading E) (twBbarLeading E p ℏ B₀))
      =O[𝓝 (0 : ℂ)] fun B₀ : ℂ ↦ B₀ ^ 3 := by
  obtain ⟨m₁, hm₁⟩ := tw_inner_m1 hodd; obtain ⟨m₂, hm₂⟩ := tw_inner_theta2_opp k
  have hεq : (-1 : ℂ) ^ q = -((-1 : ℂ) ^ k) := by
    linear_combination -((neg_one_zpow_add_one q).symm.trans (neg_one_zpow_succ_of_odd hodd))
  set s : ℂ := if sign then 1 else -1; set δ₁ := -s * I * twIB k q ℏ
  set δ₂ := twIB k q ℏ ^ 2 * twPolygammaPsi1 (if sign then 2 else -2) k (twParamOfQ q) ℏ
  refine tw_inner_dw_linear sign (neg_one_zpow_or q) (θ := Real.pi / 2) (u := -s * I)
    (c₀ := -((-1 : ℂ) ^ m₁ * (-1 : ℂ) ^ m₂)) δ₁ δ₂ (tw_inner_nonpole_of_odd_le hodd hq) hℏ
    (fun δ ↦ by
      rw [tw_inner_cos1 k q δ hm₁, show Real.pi * ((k : ℂ) / 2 + (1 + (-1 : ℂ) ^ q) / 4 + δ) =
        Real.pi * δ + (m₂ : ℂ) * Real.pi by rw [hεq]; linear_combination Real.pi * hm₂,
        ccos_add_int_pi, add_comm ((Real.pi : ℂ) / 2), sin_add_pi_div_two]; ring)
    (fun δ ↦ by
      rw [show 1 / 2 - (3 * twParamOfQ q - (-1 : ℂ) ^ q) / 4 + 2 * δ =
        ((m₁ + m₂ - (k : ℤ) : ℤ) : ℂ) + (1 / 2 + 2 * δ) by
          simp only [twParamOfQ_apply, hεq]; push_cast; linear_combination hm₁ + hm₂,
        cexp_s_pi_I_add_int (by cases sign <;> simp),
        cexp_neg_s_half_add, ← mul_assoc, neg_one_pow_mul_zpow_sub, zpow_add₀ (by norm_num)]
      simp only [s]; ring)
    (by rw [Complex.sin_pi_div_two]; dsimp only [δ₁]; ring) (by
      have hs2 : s ^ 2 = 1 := by cases sign <;> simp [s]
      rw [Complex.sin_pi_div_two, Complex.cos_pi_div_two, twPolygammaPsi1_shift sign]
      dsimp only [δ₁, δ₂, twIB]; ring_nf; rw [hs2, I_sq]; ring)

/-- Leading `O(√B₀)` triple-well inner-vacuum aligned instanton shift (`ε = (-1)^(q+1)`). -/
def twInnerShiftSqrtLO (P : ℂ) (k : ℕ) (q : ℤ) (ℏ t : ℂ) : ℂ :=
  P * (1 / (Real.pi * Complex.Gamma (1 + k) * Complex.Gamma (1 / 2 + ((k : ℂ) - q) / 2))) ^
    ((1 : ℂ) / 2) * (2 : ℂ) ^ (-(2 + (k : ℂ) - q) / 4) * ℏ ^ (-(1 + 3 * (k : ℂ) - q) / 4) * t

/-- Triple-well inner-vacuum aligned (`ε = (-1)^(q+1)`, `k + q` odd) lateral Borel shift. -/
def twInnerShiftBorelAligned (sign : Bool) (P : ℂ) (k : ℕ) (q : ℤ) (ℏ t : ℂ) : ℂ :=
  twInnerShiftSqrtLO P k q ℏ t -
    t ^ 2 * (2 : ℂ) ^ (-(2 + (k : ℂ) - q) / 2) * ℏ ^ (-(1 + 3 * (k : ℂ) - q) / 2) /
      (2 * Real.pi * Complex.Gamma (1 + k) * Complex.Gamma (1 / 2 + ((k : ℂ) - q) / 2)) *
      twPolygammaPsi1 (if sign then 2 else -2) k (twParamOfQ q) ℏ

/-- Triple-well inner-vacuum aligned (`ε = (-1)^(q+1)`, `k + q` odd) median-resummed shift. -/
def twInnerShiftExAligned (P : ℂ) (k : ℕ) (q : ℤ) (ℏ t : ℂ) : ℂ :=
  twInnerShiftSqrtLO P k q ℏ t -
    t ^ 2 * (2 : ℂ) ^ (-(2 + (k : ℂ) - q) / 2) * ℏ ^ (-(1 + 3 * (k : ℂ) - q) / 2) /
      (2 * Real.pi * Complex.Gamma (1 + k) * Complex.Gamma (1 / 2 + ((k : ℂ) - q) / 2)) *
      twPolygammaPsi1 0 k (twParamOfQ q) ℏ

private lemma tw_inner_hc1 {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ) (q : ℤ) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    4 * (Real.pi : ℂ) ^ 2 * (twInnerShiftSqrtLO P k q ℏ 1) ^ 2 = 4 * Real.pi * twIB k q ℏ := by
  rw [show twInnerShiftSqrtLO P k q ℏ 1 = P * (1 / (Real.pi * (Gamma (1 + k) * Gamma (1 / 2 +
    ((k : ℂ) - q) / 2)))) ^ ((1 : ℂ) / 2) * (2 : ℂ) ^ (-(2 + (k : ℂ) - q) / 4) *
    ℏ ^ (-(1 + 3 * (k : ℂ) - q) / 4) by simp [twInnerShiftSqrtLO, mul_assoc]]
  refine hc1_of_sqrt hP ?_; rw [cpow_two_mul_sq two_ne_zero, cpow_two_mul_sq hℏ,
    show 2 * (-(2 + (k : ℂ) - q) / 4) = -(2 + (k : ℂ) - q) / 2 by ring,
    show 2 * (-(1 + 3 * (k : ℂ) - q) / 4) = -(1 + 3 * (k : ℂ) - q) / 2 by ring]
  dsimp only [twIB]; ring

/-- Triple-well inner-vacuum aligned lateral Borel residual at `B₀ = t ^ 2` is `O(t ^ 4)`. -/
theorem twFredholmDWFactor_inner_aligned_isBigO (sign : Bool) {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ)
    (q : ℤ) (hodd : Odd ((k : ℤ) + q)) (hq : q ≤ k) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun t : ℂ ↦
      let p := twParamOfQ q
      let E := twInnerHarmonicEnergy k p + twInnerShiftBorelAligned sign P k q ℏ t
      twFredholmDWFactor sign ((-1 : ℂ) ^ (q + 1)) p (dwAbarLeading E)
        (twBbarLeading E p ℏ (t ^ 2))) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ t ^ 4 := by
  obtain ⟨m₁, hm₁⟩ := tw_inner_m1 hodd; obtain ⟨m₂, hm₂⟩ := tw_inner_theta2_same k
  have hεk := neg_one_zpow_succ_of_odd hodd; set s : ℂ := if sign then 1 else -1
  set c₁ := twInnerShiftSqrtLO P k q ℏ 1
  set c₂ := -(twIB k q ℏ / (2 * Real.pi) * twPolygammaPsi1 (if sign then 2 else -2) k
    (twParamOfQ q) ℏ)
  refine bigO_mul_congr (fun t : ℂ ↦ let δ := c₁ * t + c₂ * t ^ 2; (-1 : ℂ) ^ k * exp ((if sign
    then 1 else -1) * Real.pi * I * (1 / 2 - (3 * twParamOfQ q - (-1 : ℂ) ^ (q + 1)) / 4 + 2 * δ))
    * ((-1 : ℂ) ^ m₁ * (-1 : ℂ) ^ m₂)) (aligned_DW_residual_isBigO (tw_inner_beta_isBigO_sq hℏ
    (tw_inner_nonpole_of_odd_le hodd hq)) (tw_inner_hc1 hP k q hℏ)
    (by rw [twPolygammaPsi1_shift sign]; exact aligned_hc2 _ _ _)) fun t ↦ ?_
  dsimp only; set δ := c₁ * t + c₂ * t ^ 2
  obtain ⟨hcos2, hexp2⟩ := tw_inner_same_trig sign k q δ hm₂
  have hs2 : s ^ 2 = 1 := by cases sign <;> simp [s]
  have hα : (-s * I) * exp (-s * I * (Real.pi * ((k : ℂ) - q) / 2)) = -((-1 : ℂ) ^ m₁) := by
    rw [show Real.pi * ((k : ℂ) - q) / 2 = Real.pi * (((k : ℂ) - q) / 2) by ring, hm₁,
      show -s * I * (Real.pi * ((m₁ : ℂ) + 1 / 2)) = (-s) * Real.pi * I * ((m₁ : ℂ) + 1 / 2) by
      ring, cexp_s_pi_I_add_int (by cases sign <;> simp [s]), show (-s) * Real.pi * I * (1 / 2 : ℂ)
      = -s * Real.pi * I / 2 by ring, cexp_neg_s_pi_I_half (by cases sign <;> simp [s]),
      ← mul_assoc,
      mul_comm (-s * I) ((-1 : ℂ) ^ m₁), mul_assoc, show (-s * I) * (-s * I) = -(s ^ 2) by
      linear_combination s ^ 2 * I_sq, hs2]; ring
  rw [show twInnerShiftBorelAligned sign P k q ℏ t = δ by
      simp [twInnerShiftBorelAligned, twInnerShiftSqrtLO, δ, c₁, c₂, twIB]; ring,
    twFredholmDWFactor_inner_trig_eq sign k (neg_one_zpow_or (q + 1)), twBbarLeading_mul (B :=
    t ^ 2), tw_inner_cos1 k q δ hm₁, hεk, hcos2, mul_right_comm ((-1 : ℂ) ^ k) (t ^ 2 * _), hexp2,
    mul_assoc ((-1 : ℂ) ^ m₂) _ _, hα]; ring

/-- Real `O(B₀ ^ (3 / 2))` specialization of `twFredholmDWFactor_inner_aligned_isBigO`. -/
theorem twFredholmDWFactor_inner_aligned_real_isBigO (sign : Bool) {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ)
    (q : ℤ) (hodd : Odd ((k : ℤ) + q)) (hq : q ≤ k) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℝ ↦
      let p := twParamOfQ q
      let E := twInnerHarmonicEnergy k p + twInnerShiftBorelAligned sign P k q ℏ (Real.sqrt B₀)
      twFredholmDWFactor sign ((-1 : ℂ) ^ (q + 1)) p (dwAbarLeading E) (twBbarLeading E p ℏ B₀))
      =O[𝓝[>] (0 : ℝ)] fun B₀ : ℝ ↦ B₀ ^ (3 / 2 : ℝ) :=
  real_rpow_shift (fun E B ↦ twFredholmDWFactor sign ((-1 : ℂ) ^ (q + 1)) (twParamOfQ q)
    (dwAbarLeading E) (twBbarLeading E (twParamOfQ q) ℏ B))
    (twFredholmDWFactor_inner_aligned_isBigO sign hP k q hodd hq hℏ)

/-- Triple-well inner-vacuum aligned median-resummed residual at `B₀ = t ^ 2` is `O(t ^ 4)`. -/
theorem twFredholmExFactor_inner_aligned_isBigO {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ) (q : ℤ)
    (hodd : Odd ((k : ℤ) + q)) (hq : q ≤ k) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun t : ℂ ↦
      let p := twParamOfQ q
      let E := twInnerHarmonicEnergy k p + twInnerShiftExAligned P k q ℏ t
      twFredholmExFactor ((-1 : ℂ) ^ (q + 1)) p (dwAbarLeading E) (twBbarLeading E p ℏ (t ^ 2)))
      =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ t ^ 4 := by
  have hεk := neg_one_zpow_succ_of_odd hodd; set c₁ := twInnerShiftSqrtLO P k q ℏ 1
  set c₂ := -(twIB k q ℏ / (2 * Real.pi) * twPolygammaPsi1 0 k (twParamOfQ q) ℏ)
  refine bigO_const_congr (2 * I * (-1 : ℂ) ^ q) (aligned_Ex_residual_isBigO
    (tw_inner_beta_isBigO_sq hℏ (tw_inner_nonpole_of_odd_le hodd hq)) (tw_inner_hc1 hP k q hℏ)
    (aligned_hc2 _ _ _)) fun t ↦ ?_
  set δ := c₁ * t + c₂ * t ^ 2
  have hqsq : (-1 : ℂ) ^ (q + 1) * (-1 : ℂ) ^ q = -1 := by
    rw [neg_one_zpow_add_one, neg_mul, ← zpow_add₀ (by norm_num), show q + q = 2 * q by ring,
      zpow_mul]; norm_num
  have hsum : exp (2 * Real.pi * I * δ) - (-1 : ℂ) ^ (q + 1) * exp (Real.pi * I * q - 2 * Real.pi
      * I * δ) = 2 * cos (2 * Real.pi * δ) := by
    rw [sub_eq_add_neg (Real.pi * I * q), exp_add, cexp_pi_I_int, ← mul_assoc, hqsq, neg_one_mul,
      sub_neg_eq_add, show -(2 * Real.pi * I * δ) = -2 * Real.pi * I * δ by ring,
      cexp_two_pi_add_neg]
  rw [show twInnerShiftExAligned P k q ℏ t = δ by
      simp [twInnerShiftExAligned, twInnerShiftSqrtLO, δ, c₁, c₂, twIB]; ring,
    twFredholmExFactor_inner_trig_eq, twBbarLeading_mul (B := t ^ 2), cexp_pi_I_int, hsum, ← hεk,
    neg_one_zpow_add_one]; ring

/-- Real `O(B₀ ^ (3 / 2))` specialization of `twFredholmExFactor_inner_aligned_isBigO`. -/
theorem twFredholmExFactor_inner_aligned_real_isBigO {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ) (q : ℤ)
    (hodd : Odd ((k : ℤ) + q)) (hq : q ≤ k) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℝ ↦
      let p := twParamOfQ q
      let E := twInnerHarmonicEnergy k p + twInnerShiftExAligned P k q ℏ (Real.sqrt B₀)
      twFredholmExFactor ((-1 : ℂ) ^ (q + 1)) p (dwAbarLeading E) (twBbarLeading E p ℏ B₀))
      =O[𝓝[>] (0 : ℝ)] fun B₀ : ℝ ↦ B₀ ^ (3 / 2 : ℝ) :=
  real_rpow_shift (fun E B ↦ twFredholmExFactor ((-1 : ℂ) ^ (q + 1)) (twParamOfQ q)
    (dwAbarLeading E) (twBbarLeading E (twParamOfQ q) ℏ B))
    (twFredholmExFactor_inner_aligned_isBigO hP k q hodd hq hℏ)

/-- Corrected triple-well inner-vacuum unaligned (`k + q ∉ 2ℤ + 1`) lateral Borel shift through
`O(B₀ ^ 2)`. -/
def twInnerShiftBorelUnaligned (sign : Bool) (k : ℕ) (q ℏ B₀ : ℂ) : ℂ :=
  let s : ℂ := if sign then 1 else -1;
  let α := Real.pi * ((k : ℂ) - q) / 2;
  let A := (2 : ℂ) ^ (-(2 + (k : ℂ) - q) / 2) * ℏ ^ (-(1 + 3 * (k : ℂ) - q) / 2) *
    Complex.Gamma (1 / 2 - ((k : ℂ) - q) / 2) / (Real.pi * Complex.Gamma (1 + k));
  -s * Complex.I * Complex.exp (-s * Complex.I * α) * A * B₀ +
    Complex.exp (-2 * s * Complex.I * α) * A ^ 2 *
      (twPolygammaPsi1 (if sign then 2 else -2) k (twParamOfQ q) ℏ - Real.pi * Complex.tan α) *
      B₀ ^ 2

/-- Corrected triple-well inner-vacuum unaligned (`k + q ∉ 2ℤ + 1`) median-resummed shift through
`O(B₀ ^ 2)`. -/
def twInnerShiftExUnaligned (k : ℕ) (q ℏ B₀ : ℂ) : ℂ :=
  let α := Real.pi * ((k : ℂ) - q) / 2;
  let A := (2 : ℂ) ^ (-(2 + (k : ℂ) - q) / 2) * ℏ ^ (-(1 + 3 * (k : ℂ) - q) / 2) *
    Complex.Gamma (1 / 2 - ((k : ℂ) - q) / 2) / (Real.pi * Complex.Gamma (1 + k));
  let δ₁ := -A * Complex.sin α;
  δ₁ * B₀ - δ₁ ^ 2 * (twPolygammaPsi1 0 k (twParamOfQ q) ℏ -
    3 * Real.pi * Complex.cot α - Real.pi * Complex.tan α) * B₀ ^ 2

private lemma tw_inner_unaligned_np (k : ℕ) {q : ℂ} (hq : ∀ n : ℤ, (k : ℂ) + q ≠ 2 * n + 1) :
    (∀ m : ℕ, 1 / 2 + ((k : ℂ) - q) / 2 ≠ -(m : ℂ)) ∧ cos (Real.pi * ((k : ℂ) - q) / 2) ≠ 0 :=
  ⟨fun m hm ↦ hq ((k : ℤ) + m) (by push_cast; linear_combination -2 * hm),
   cos_half_pi_ne_zero_of_not_odd_int fun n hn ↦ hq ((k : ℤ) - n - 1) (by
     push_cast; linear_combination -hn)⟩
private lemma tw_inner_ex_trig (k : ℕ) (q δ B : ℂ) : let α := Real.pi * ((k : ℂ) - q) / 2
    twFredholmExFactor ((-1 : ℂ) ^ k) (twParamOfQ q) (dwAbarLeading (twInnerHarmonicEnergy k
      (twParamOfQ q) + δ)) B = -2 * exp (Real.pi * I * ((k : ℂ) + q) / 2) *
      (cos (α - Real.pi / 2 + 2 * Real.pi * δ) * (1 + B) ^ ((1 : ℂ) / 2) - cos (α - Real.pi / 2))
    := by
  have hk : (-1 : ℂ) ^ k = exp (Real.pi * I * (k : ℂ)) := by
    simpa only [Int.cast_natCast, zpow_natCast] using (cexp_pi_I_int (k : ℤ)).symm
  have hterm (z : ℂ) : exp (Real.pi * I * (q + z)) - (-1 : ℂ) ^ k * exp (-Real.pi * I * z) = 2 * I *
      exp (Real.pi * I * ((k : ℂ) + q) / 2) * sin (Real.pi * z - Real.pi * ((k : ℂ) - q) / 2) := by
    rw [show exp (Real.pi * I * (q + z)) = exp (Real.pi * I * ((k : ℂ) + q) / 2) * exp (I *
        (Real.pi * z - Real.pi * ((k : ℂ) - q) / 2)) by rw [← exp_add]; congr 1; ring,
      show (-1 : ℂ) ^ k * exp (-Real.pi * I * z) = exp (Real.pi * I * ((k : ℂ) + q) / 2) *
        exp (-(I * (Real.pi * z - Real.pi * ((k : ℂ) - q) / 2))) by
        rw [hk, ← exp_add, ← exp_add]; congr 1; ring, ← mul_sub, exp_sub_exp_neg_eq_sin]; ring
  have ht1 := hterm 0; have ht2 := hterm (-2 * δ)
  simp only [add_zero, mul_zero, exp_zero, mul_one, zero_sub, sin_neg] at ht1
  rw [show Real.pi * I * (q + -2 * δ) = Real.pi * I * q - 2 * Real.pi * I * δ by ring,
    show -Real.pi * I * (-2 * δ) = 2 * Real.pi * I * δ by ring, show Real.pi * (-2 * δ) -
    Real.pi * ((k : ℂ) - q) / 2 = -(Real.pi * ((k : ℂ) - q) / 2 - Real.pi / 2 + 2 * Real.pi * δ)
    - Real.pi / 2 by ring, sin_sub_pi_div_two, cos_neg] at ht2
  have hksq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [twFredholmExFactor_inner_trig_eq, ht1, show (-1 : ℂ) ^ k * (exp (2 * Real.pi * I * δ) -
      (-1 : ℂ) ^ k * exp (Real.pi * I * q - 2 * Real.pi * I * δ)) = -(exp (Real.pi * I * q - 2 *
      Real.pi * I * δ) - (-1 : ℂ) ^ k * exp (2 * Real.pi * I * δ)) by
      rw [mul_sub, ← mul_assoc, hksq, one_mul]; ring, ht2, ← cos_sub_pi_div_two]
  ring_nf; simp only [I_sq]; ring

/-- Triple-well inner-vacuum unaligned lateral Borel residual on branch `ε = (-1)^k` is
`O(B₀ ^ 3)`. -/
theorem twFredholmDWFactor_inner_unaligned_isBigO (sign : Bool) (k : ℕ) {q ℏ : ℂ}
    (hq : ∀ n : ℤ, (k : ℂ) + q ≠ 2 * n + 1) (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℂ ↦
      let p := twParamOfQ q
      let E := twInnerHarmonicEnergy k p + twInnerShiftBorelUnaligned sign k q ℏ B₀
      twFredholmDWFactor sign ((-1 : ℂ) ^ k) p (dwAbarLeading E) (twBbarLeading E p ℏ B₀))
      =O[𝓝 (0 : ℂ)] fun B₀ : ℂ ↦ B₀ ^ 3 := by
  obtain ⟨hnp, hcosα⟩ := tw_inner_unaligned_np k hq; obtain ⟨m₂, hm₂⟩ := tw_inner_theta2_same k
  set s : ℂ := if sign then 1 else -1; set α := Real.pi * ((k : ℂ) - q) / 2
  set u := -s * I * exp (-s * I * α); set δ₁ := u * twIA k q ℏ
  set δ₂ := exp (-2 * s * I * α) * twIA k q ℏ ^ 2 *
    (twPolygammaPsi1 (if sign then 2 else -2) k (twParamOfQ q) ℏ - Real.pi * tan α)
  have hβA := tw_inner_refl_beta (ℏ := ℏ) hq
  have hsinθ := by simpa only [add_comm] using sin_add_pi_div_two α
  have hcosθ := by simpa only [add_comm] using cos_add_pi_div_two α
  refine tw_inner_dw_linear sign (by simpa only [zpow_natCast] using neg_one_zpow_or k)
    (θ := Real.pi / 2 + α) (u := u) (c₀ := -((-1 : ℂ) ^ m₂)) δ₁ δ₂ hnp hℏ
    (fun δ ↦ by rw [(tw_inner_same_trig sign k q δ hm₂).1, show Real.pi * ((k : ℂ) / 2 +
      (1 - 3 * twParamOfQ q) / 4 + δ) = (Real.pi / 2 + α + Real.pi * δ) - Real.pi / 2 by
      simp [α, twParamOfQ_apply]; ring, cos_sub_pi_div_two]; ring)
    (fun δ ↦ by rw [(tw_inner_same_trig sign k q δ hm₂).2]; dsimp only [u, s]; ring)
    (by rw [hsinθ, hβA]; dsimp only [δ₁]; ring) (by
      have hu2 : u ^ 2 = -exp (-2 * s * I * α) := by
        have hs2 : s ^ 2 = 1 := by cases sign <;> simp [s]
        dsimp only [u]; rw [mul_pow, mul_pow, neg_sq, hs2, one_mul, I_sq, sq, ← exp_add,
          show -s * I * α + -s * I * α = -2 * s * I * α by ring]; ring
      rw [hβA, twPolygammaPsi1_shift sign]
      refine dw_unaligned_cancel_coeff (by rw [hsinθ]; exact hcosα)
        (by rw [hsinθ]; dsimp only [δ₁]; ring) ?_
      dsimp only [δ₁, δ₂]; rw [mul_pow, hu2, hsinθ, hcosθ, Complex.tan]; field_simp [hcosα]; ring)

/-- Triple-well inner-vacuum unaligned median-resummed residual on branch `ε = (-1)^k` is
`O(B₀ ^ 3)`. -/
theorem twFredholmExFactor_inner_unaligned_isBigO (k : ℕ) {q ℏ : ℂ}
    (hq : ∀ n : ℤ, (k : ℂ) + q ≠ 2 * n + 1) (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℂ ↦
      let p := twParamOfQ q
      let E := twInnerHarmonicEnergy k p + twInnerShiftExUnaligned k q ℏ B₀
      twFredholmExFactor ((-1 : ℂ) ^ k) p (dwAbarLeading E) (twBbarLeading E p ℏ B₀))
      =O[𝓝 (0 : ℂ)] fun B₀ : ℂ ↦ B₀ ^ 3 := by
  obtain ⟨hnp, hcosα⟩ := tw_inner_unaligned_np k hq
  set α := Real.pi * ((k : ℂ) - q) / 2; set δ₁ := -twIA k q ℏ * sin α
  set δ₂ := -δ₁ ^ 2 * (twPolygammaPsi1 0 k (twParamOfQ q) ℏ - 3 * Real.pi * cot α - Real.pi * tan α)
  have hsinθ := sin_sub_pi_div_two α; have hcosθ := cos_sub_pi_div_two α
  refine ex_unaligned_residual_isBigO (-2 * exp (Real.pi * I * ((k : ℂ) + q) / 2)) (-twIA k q ℏ)
    δ₁ δ₂ (tw_inner_beta_isBigO_sq hℏ hnp) (by rw [hsinθ]; exact neg_ne_zero.mpr hcosα)
    (by rw [hsinθ, tw_inner_refl_beta hq]; ring) (by rw [hcosθ]) (fun hc ↦ by
      rw [hcosθ] at hc; dsimp only [δ₂]; rw [hsinθ, hcosθ, Complex.tan, Complex.cot]
      field_simp [hcosα, hc]; ring)
    (fun hc ↦ by rw [hcosθ] at hc; dsimp only [δ₂, δ₁]; rw [hc]; ring) fun B₀ ↦ ?_
  set δ := δ₁ * B₀ + δ₂ * B₀ ^ 2
  rw [show twInnerShiftExUnaligned k q ℏ B₀ = δ by
      simp [twInnerShiftExUnaligned, δ, δ₁, δ₂, α, twIA]; ring,
    tw_inner_ex_trig, twBbarLeading_mul (B := B₀)]

/-- Erratum witness for triple-well inner unaligned Borel and median NLO brackets: both omit
`-π * tan (π * (k - q) / 2)` inside the polygamma bracket, nonzero at `k = 0, q = 1 / 2`. -/
theorem twInnerShiftUnaligned_erratum_witness (sign : Bool) (k : ℕ) (q ℏ B₀ : ℂ) :
    let s : ℂ := if sign then 1 else -1
    let α := Real.pi * ((k : ℂ) - q) / 2
    let A := (2 : ℂ) ^ (-(2 + (k : ℂ) - q) / 2) * ℏ ^ (-(1 + 3 * (k : ℂ) - q) / 2) *
      Complex.Gamma (1 / 2 - ((k : ℂ) - q) / 2) / (Real.pi * Complex.Gamma (1 + k))
    twInnerShiftBorelUnaligned sign k q ℏ B₀ -
        (-s * Complex.I * Complex.exp (-s * Complex.I * α) * A * B₀ +
          Complex.exp (-2 * s * Complex.I * α) * A ^ 2 *
            twPolygammaPsi1 (if sign then 2 else -2) k (twParamOfQ q) ℏ * B₀ ^ 2) =
      -(Real.pi * Complex.tan α) * Complex.exp (-2 * s * Complex.I * α) * A ^ 2 * B₀ ^ 2 ∧
    twInnerShiftExUnaligned k q ℏ B₀ -
        (-A * Complex.sin α * B₀ - (A * Complex.sin α) ^ 2 *
          (twPolygammaPsi1 0 k (twParamOfQ q) ℏ - 3 * Real.pi * Complex.cot α) * B₀ ^ 2) =
      Real.pi * Complex.tan α * (A * Complex.sin α) ^ 2 * B₀ ^ 2 ∧
    Real.pi * Complex.tan (Real.pi * ((0 : ℕ) - (1 / 2 : ℂ)) / 2) ≠ 0 := by
  refine ⟨by simp only [twInnerShiftBorelUnaligned]; ring,
    by simp only [twInnerShiftExUnaligned]; ring, ?_⟩
  rw [show Real.pi * ((0 : ℕ) - (1 / 2 : ℂ)) / 2 = -((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
    Complex.tan_neg, ← Complex.ofReal_tan, Real.tan_pi_div_four]; simp [Real.pi_ne_zero]

/-- Triple-well outer-vacua lateral Borel shift in the cancelling branch `ε = (-1)^q`, `q : ℤ`. -/
def twOuterShiftBorelCancel (sign : Bool) (k : ℕ) (q : ℤ) (ℏ B₀ : ℂ) : ℂ :=
  let s : ℂ := if sign then 1 else -1;
  let b := (2 : ℂ) ^ (-(3 + 2 * (k : ℂ)) / 2) * ℏ ^ (-(2 + 3 * (k : ℂ) + q)) /
    (Complex.Gamma (1 + k) * Complex.Gamma (2 + 2 * (k : ℂ) + q));
  -s * Complex.I * b * B₀ +
    b ^ 2 * twPolygammaPsi2 (if sign then 2 else -2) k (twParamOfQ q) ℏ * B₀ ^ 2

private lemma tw_outer_dw_linear (sign : Bool) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    {k : ℕ} {q ℏ θ u c₀ : ℂ} (δ₁ δ₂ : ℂ)
    (hnp : ∀ m : ℕ, 2 + 2 * (k : ℂ) + q ≠ -(m : ℂ)) (hℏ : ℏ ≠ 0)
    (hsin : ∀ δ, sin (Real.pi * ((3 * twParamOfQ q + ε) / 4 + δ)) = c₀ * sin (θ + Real.pi * δ))
    (hexp : ∀ δ, exp ((if sign then (-1 : ℂ) else 1) * Real.pi * I * ((3 * twParamOfQ q + ε) / 4 +
      2 * δ)) = c₀ * u * exp (-2 * (if sign then 1 else -1) * Real.pi * I * δ))
    (hδ₁ : 4 * Real.pi * sin θ * δ₁ = 4 * Real.pi * twOB k q ℏ * u)
    (hδ₂ : 4 * Real.pi * sin θ * δ₂ + 4 * (Real.pi : ℂ) ^ 2 * cos θ * δ₁ ^ 2 =
      -(4 * Real.pi * twOB k q ℏ) * u * (twPolygammaPsi2 0 k (twParamOfQ q) ℏ +
        2 * (if sign then 1 else -1) * Real.pi * I) * δ₁) :
    (fun B₀ : ℂ ↦ let p := twParamOfQ q; let E := twOuterHarmonicEnergy k p +
      (δ₁ * B₀ + δ₂ * B₀ ^ 2)
      twFredholmDWFactor sign ε p (dwAbarLeading E) (twBbarLeading E p ℏ B₀)) =O[𝓝 0] (· ^ 3) := by
  refine bigO_mul_congr (fun B₀ : ℂ ↦ let δ := δ₁ * B₀ + δ₂ * B₀ ^ 2; -exp ((if sign then (1 : ℂ)
    else -1) * Real.pi * I * ((3 * twParamOfQ q + ε) / 4 + 2 * δ)) * c₀)
    (linear_DW_residual_isBigO (tw_outer_beta_isBigO_sq hℏ hnp) hδ₁ hδ₂) fun B₀ ↦ ?_
  dsimp only; set δ := δ₁ * B₀ + δ₂ * B₀ ^ 2
  rw [twFredholmDWFactor_outer_trig_eq sign k hε, twBbarLeading_mul (B := B₀), hsin δ, hexp δ]; ring

/-- Triple-well outer-vacua `ε = (-1)^q` (`q : ℤ`) lateral Borel residual is `O(B₀ ^ 3)`. -/
theorem twFredholmDWFactor_outer_cancel_isBigO (sign : Bool) (k : ℕ) (q : ℤ)
    (hkq : -1 ≤ 2 * (k : ℤ) + q) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℂ ↦
      let p := twParamOfQ q
      let E := twOuterHarmonicEnergy k p + twOuterShiftBorelCancel sign k q ℏ B₀
      twFredholmDWFactor sign ((-1 : ℂ) ^ q) p (dwAbarLeading E) (twBbarLeading E p ℏ B₀))
      =O[𝓝 (0 : ℂ)] fun B₀ : ℂ ↦ B₀ ^ 3 := by
  obtain ⟨m, hm⟩ := tw_outer_theta2_cancel q
  set s : ℂ := if sign then 1 else -1; set δ₁ := -s * I * twOB k q ℏ
  set δ₂ := twOB k q ℏ ^ 2 * twPolygammaPsi2 (if sign then 2 else -2) k (twParamOfQ q) ℏ
  refine tw_outer_dw_linear sign (neg_one_zpow_or q) (θ := Real.pi / 2) (u := -s * I)
    (c₀ := (-1 : ℂ) ^ m) δ₁ δ₂ (tw_outer_nonpole_of_le hkq) hℏ
    (fun δ ↦ by rw [show Real.pi * ((3 * twParamOfQ q + (-1 : ℂ) ^ q) / 4 + δ) =
      (Real.pi / 2 + Real.pi * δ) + (m : ℂ) * Real.pi by rw [hm]; ring, csin_add_int_pi])
    (fun δ ↦ by
      rw [show (3 * twParamOfQ q + (-1 : ℂ) ^ q) / 4 + 2 * δ = (m : ℂ) + (1 / 2 + 2 * δ) by
          linear_combination hm, cexp_s_pi_I_add_int (by cases sign <;> simp),
        cexp_neg_s_half_add]; simp only [s]; ring)
    (by rw [Complex.sin_pi_div_two]; dsimp only [δ₁]; ring) (by
      have hs2 : s ^ 2 = 1 := by cases sign <;> simp [s]
      rw [Complex.sin_pi_div_two, Complex.cos_pi_div_two, twPolygammaPsi2_shift]
      dsimp only [δ₁, δ₂, twOB]; ring_nf; rw [hs2, I_sq]; ring)

/-- Leading `O(√B₀)` triple-well outer-vacua aligned instanton shift (`ε = (-1)^(q+1)`). -/
def twOuterShiftSqrtLO (P : ℂ) (k : ℕ) (q : ℤ) (ℏ t : ℂ) : ℂ :=
  P * (1 / (Real.pi * Complex.Gamma (1 + k) * Complex.Gamma (2 + 2 * (k : ℂ) + q))) ^
    ((1 : ℂ) / 2) * (2 : ℂ) ^ (-(3 + 2 * (k : ℂ)) / 4) * ℏ ^ (-(2 + 3 * (k : ℂ) + q) / 2) * t

/-- Corrected triple-well outer-vacua aligned (`ε = (-1)^(q+1)`, `q : ℤ`) lateral Borel shift
(including the `1 / 2` factor in the NLO denominator). -/
def twOuterShiftBorelAligned (sign : Bool) (P : ℂ) (k : ℕ) (q : ℤ) (ℏ t : ℂ) : ℂ :=
  twOuterShiftSqrtLO P k q ℏ t -
    t ^ 2 * (2 : ℂ) ^ (-(3 + 2 * (k : ℂ)) / 2) * ℏ ^ (-(2 + 3 * (k : ℂ) + q)) /
      (2 * Real.pi * Complex.Gamma (1 + k) * Complex.Gamma (2 + 2 * (k : ℂ) + q)) *
      twPolygammaPsi2 (if sign then 2 else -2) k (twParamOfQ q) ℏ

/-- Triple-well outer-vacua aligned (`ε = (-1)^(q+1)`, `q : ℤ`) median-resummed shift. -/
def twOuterShiftExAligned (P : ℂ) (k : ℕ) (q : ℤ) (ℏ t : ℂ) : ℂ :=
  twOuterShiftSqrtLO P k q ℏ t -
    t ^ 2 * (2 : ℂ) ^ (-(3 + 2 * (k : ℂ)) / 2) * ℏ ^ (-(2 + 3 * (k : ℂ) + q)) /
      (2 * Real.pi * Complex.Gamma (1 + k) * Complex.Gamma (2 + 2 * (k : ℂ) + q)) *
      twPolygammaPsi2 0 k (twParamOfQ q) ℏ

private lemma tw_outer_hc1 {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ) (q : ℤ) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    4 * (Real.pi : ℂ) ^ 2 * (twOuterShiftSqrtLO P k q ℏ 1) ^ 2 = 4 * Real.pi * twOB k q ℏ := by
  rw [show twOuterShiftSqrtLO P k q ℏ 1 = P * (1 / (Real.pi * (Gamma (1 + k) * Gamma (2 + 2 *
    (k : ℂ) + q)))) ^ ((1 : ℂ) / 2) * (2 : ℂ) ^ (-(3 + 2 * (k : ℂ)) / 4) *
    ℏ ^ (-(2 + 3 * (k : ℂ) + q) / 2) by simp [twOuterShiftSqrtLO, mul_assoc]]
  refine hc1_of_sqrt hP ?_; rw [cpow_two_mul_sq two_ne_zero, cpow_two_mul_sq hℏ,
    show 2 * (-(3 + 2 * (k : ℂ)) / 4) = -(3 + 2 * (k : ℂ)) / 2 by ring,
    show 2 * (-(2 + 3 * (k : ℂ) + q) / 2) = -(2 + 3 * (k : ℂ) + q) by ring]
  dsimp [twOB]; ring

/-- Triple-well outer-vacua aligned lateral Borel residual at `B₀ = t ^ 2` is `O(t ^ 4)`. -/
theorem twFredholmDWFactor_outer_aligned_isBigO (sign : Bool) {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ)
    (q : ℤ) (hkq : -1 ≤ 2 * (k : ℤ) + q) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun t : ℂ ↦
      let p := twParamOfQ q
      let E := twOuterHarmonicEnergy k p + twOuterShiftBorelAligned sign P k q ℏ t
      twFredholmDWFactor sign ((-1 : ℂ) ^ (q + 1)) p (dwAbarLeading E)
        (twBbarLeading E p ℏ (t ^ 2))) =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ t ^ 4 := by
  obtain ⟨m, hm⟩ := tw_outer_theta2_aligned q; set s : ℂ := if sign then 1 else -1
  set c₁ := twOuterShiftSqrtLO P k q ℏ 1
  set c₂ := -(twOB k q ℏ / (2 * Real.pi) * twPolygammaPsi2 (if sign then 2 else -2) k
    (twParamOfQ q) ℏ); set φ₀ := (3 * twParamOfQ q + (-1 : ℂ) ^ (q + 1)) / 4
  refine bigO_mul_congr (fun t : ℂ ↦ let δ := c₁ * t + c₂ * t ^ 2; -exp ((if sign then 1 else -1) *
    Real.pi * I * (φ₀ + 2 * δ)) * (-1 : ℂ) ^ m) (aligned_DW_residual_isBigO
    (tw_outer_beta_isBigO_sq hℏ (tw_outer_nonpole_of_le hkq)) (tw_outer_hc1 hP k q hℏ)
    (by rw [twPolygammaPsi2_shift sign]; exact aligned_hc2 _ _ _)) fun t ↦ ?_
  dsimp only; set δ := c₁ * t + c₂ * t ^ 2
  rw [show twOuterShiftBorelAligned sign P k q ℏ t = δ by
      simp [twOuterShiftBorelAligned, twOuterShiftSqrtLO, δ, c₁, c₂, twOB]; ring,
    twFredholmDWFactor_outer_trig_eq sign k (neg_one_zpow_or (q + 1)), twBbarLeading_mul (B :=
    t ^ 2), show Real.pi * (φ₀ + δ) = Real.pi * ((m : ℂ) + δ) by rw [hm], csin_pi_add_int,
    show φ₀ + 2 * δ = (m : ℂ) + 2 * δ by rw [hm], cexp_s_pi_I_add_int (by cases sign <;> simp),
    cexp_s_pi_I_add_int (s := if sign then (-1 : ℂ) else 1) (by cases sign <;> simp),
    show (if sign then (-1 : ℂ) else 1) * Real.pi * I * (2 * δ) = (-2 * s) * Real.pi * I * δ by
      cases sign <;> simp [s] <;> ring]; ring

/-- Real `O(B₀ ^ (3 / 2))` specialization of `twFredholmDWFactor_outer_aligned_isBigO`. -/
theorem twFredholmDWFactor_outer_aligned_real_isBigO (sign : Bool) {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ)
    (q : ℤ) (hkq : -1 ≤ 2 * (k : ℤ) + q) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℝ ↦
      let p := twParamOfQ q
      let E := twOuterHarmonicEnergy k p + twOuterShiftBorelAligned sign P k q ℏ (Real.sqrt B₀)
      twFredholmDWFactor sign ((-1 : ℂ) ^ (q + 1)) p (dwAbarLeading E) (twBbarLeading E p ℏ B₀))
      =O[𝓝[>] (0 : ℝ)] fun B₀ : ℝ ↦ B₀ ^ (3 / 2 : ℝ) :=
  real_rpow_shift (fun E B ↦ twFredholmDWFactor sign ((-1 : ℂ) ^ (q + 1)) (twParamOfQ q)
    (dwAbarLeading E) (twBbarLeading E (twParamOfQ q) ℏ B))
    (twFredholmDWFactor_outer_aligned_isBigO sign hP k q hkq hℏ)

/-- Erratum witness for the outer aligned Borel NLO term: omitting the factor of `2` in the
denominator shifts the `O(B₀)` coefficient by half its value, nonzero at `k = 0, q = 0, ℏ = 1`. -/
theorem twOuterShiftBorelAligned_erratum_witness (sign : Bool) (P : ℂ) (k : ℕ) (q : ℤ) (ℏ t : ℂ) :
    let printed := twOuterShiftSqrtLO P k q ℏ t -
      t ^ 2 * (2 : ℂ) ^ (-(3 + 2 * (k : ℂ)) / 2) * ℏ ^ (-(2 + 3 * (k : ℂ) + q)) /
        (Real.pi * Complex.Gamma (1 + k) * Complex.Gamma (2 + 2 * (k : ℂ) + q)) *
        twPolygammaPsi2 (if sign then 2 else -2) k (twParamOfQ q) ℏ
    twOuterShiftBorelAligned sign P k q ℏ t - printed =
      t ^ 2 * (2 : ℂ) ^ (-(3 + 2 * (k : ℂ)) / 2) * ℏ ^ (-(2 + 3 * (k : ℂ) + q)) /
        (2 * Real.pi * Complex.Gamma (1 + k) * Complex.Gamma (2 + 2 * (k : ℂ) + q)) *
        twPolygammaPsi2 (if sign then 2 else -2) k (twParamOfQ q) ℏ ∧
    twPolygammaPsi2 (if sign then 2 else -2) 0 (twParamOfQ 0) 1 ≠ 0 := by
  refine ⟨by simp only [twOuterShiftBorelAligned]; ring, fun h0 ↦ ?_⟩
  have him := congrArg Complex.im h0
  have h2 : (digamma 2).im = 0 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.digamma_ofReal]; simp
  have hl : (log 2).im = 0 := by
    simpa using (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2) ▸
      (Complex.ofReal_im (Real.log 2)))
  rw [twPolygammaPsi2_twParamOfQ] at him; simp [Complex.digamma_one, h2, hl] at him
  cases sign <;> norm_num [Complex.mul_re] at him

/-- Triple-well outer-vacua aligned median-resummed residual at `B₀ = t ^ 2` is `O(t ^ 4)`. -/
theorem twFredholmExFactor_outer_aligned_isBigO {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ) (q : ℤ)
    (hkq : -1 ≤ 2 * (k : ℤ) + q) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun t : ℂ ↦
      let p := twParamOfQ q
      let E := twOuterHarmonicEnergy k p + twOuterShiftExAligned P k q ℏ t
      twFredholmExFactor ((-1 : ℂ) ^ (q + 1)) p (dwAbarLeading E) (twBbarLeading E p ℏ (t ^ 2)))
      =O[𝓝 (0 : ℂ)] fun t : ℂ ↦ t ^ 4 := by
  set c₁ := twOuterShiftSqrtLO P k q ℏ 1
  set c₂ := -(twOB k q ℏ / (2 * Real.pi) * twPolygammaPsi2 0 k (twParamOfQ q) ℏ)
  refine bigO_const_congr (2 * I * (-1 : ℂ) ^ q) (aligned_Ex_residual_isBigO
    (tw_outer_beta_isBigO_sq hℏ (tw_outer_nonpole_of_le hkq)) (tw_outer_hc1 hP k q hℏ)
    (aligned_hc2 _ _ _)) fun t ↦ ?_
  set δ := c₁ * t + c₂ * t ^ 2
  have hexp2 : exp (Real.pi * I * (q + 2 * δ)) - (-1 : ℂ) ^ (q + 1) * exp (-2 * Real.pi * I * δ)
      = (-1 : ℂ) ^ q * (2 * cos (2 * Real.pi * δ)) := by
    rw [show Real.pi * I * ((q : ℂ) + 2 * δ) = Real.pi * I * q + 2 * Real.pi * I * δ by ring,
      exp_add, cexp_pi_I_int, neg_one_zpow_add_one]
    linear_combination (-1 : ℂ) ^ q * cexp_two_pi_add_neg δ
  rw [show twOuterShiftExAligned P k q ℏ t = δ by
      simp [twOuterShiftExAligned, twOuterShiftSqrtLO, δ, c₁, c₂, twOB]; ring,
    twFredholmExFactor_outer_trig_eq, twBbarLeading_mul (B := t ^ 2), cexp_pi_I_int, hexp2,
    neg_one_zpow_add_one]; ring

/-- Real `O(B₀ ^ (3 / 2))` specialization of `twFredholmExFactor_outer_aligned_isBigO`. -/
theorem twFredholmExFactor_outer_aligned_real_isBigO {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ) (q : ℤ)
    (hkq : -1 ≤ 2 * (k : ℤ) + q) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℝ ↦
      let p := twParamOfQ q
      let E := twOuterHarmonicEnergy k p + twOuterShiftExAligned P k q ℏ (Real.sqrt B₀)
      twFredholmExFactor ((-1 : ℂ) ^ (q + 1)) p (dwAbarLeading E) (twBbarLeading E p ℏ B₀))
      =O[𝓝[>] (0 : ℝ)] fun B₀ : ℝ ↦ B₀ ^ (3 / 2 : ℝ) :=
  real_rpow_shift (fun E B ↦ twFredholmExFactor ((-1 : ℂ) ^ (q + 1)) (twParamOfQ q)
    (dwAbarLeading E) (twBbarLeading E (twParamOfQ q) ℏ B))
    (twFredholmExFactor_outer_aligned_isBigO hP k q hkq hℏ)

/-- Corrected triple-well outer-vacua unaligned (`q ∉ ℤ`) lateral Borel shift through
`O(B₀ ^ 2)`. -/
def twOuterShiftBorelUnaligned (sign : Bool) (ε : ℂ) (k : ℕ) (q ℏ B₀ : ℂ) : ℂ :=
  let s : ℂ := if sign then 1 else -1;
  let A := (2 : ℂ) ^ (-(3 + 2 * (k : ℂ)) / 2) * ℏ ^ (-(2 + 3 * (k : ℂ) + q)) *
    Complex.Gamma (-1 - 2 * (k : ℂ) - q) / (Real.pi * Complex.Gamma (1 + k));
  let δ₁ := -A * (ε - Complex.exp (-s * Real.pi * Complex.I * q));
  let ctrig := if ε = 1 then -Real.pi * Complex.tan (Real.pi * q / 2)
    else Real.pi * Complex.cot (Real.pi * q / 2);
  δ₁ * B₀ - δ₁ ^ 2 *
    (twPolygammaPsi2 (if sign then 2 else -2) k (twParamOfQ q) ℏ + ctrig) * B₀ ^ 2

/-- Corrected triple-well outer-vacua unaligned (`q ∉ ℤ`) median-resummed shift through
`O(B₀ ^ 2)`. -/
def twOuterShiftExUnaligned (ε : ℂ) (k : ℕ) (q ℏ B₀ : ℂ) : ℂ :=
  let A := (2 : ℂ) ^ (-(3 + 2 * (k : ℂ)) / 2) * ℏ ^ (-(2 + 3 * (k : ℂ) + q)) *
    Complex.Gamma (-1 - 2 * (k : ℂ) - q) / (Real.pi * Complex.Gamma (1 + k));
  let tq := if ε = 1 then Complex.tan (Real.pi * q / 2) else Complex.cot (Real.pi * q / 2);
  let δ₁ := -ε * A * tq * Complex.sin (Real.pi * q);
  δ₁ * B₀ - δ₁ ^ 2 * (twPolygammaPsi2 0 k (twParamOfQ q) ℏ -
    2 * Real.pi * (Complex.cos (Real.pi * q) + 2 * ε) / Complex.sin (Real.pi * q)) * B₀ ^ 2

private lemma tw_outer_half_trig {q : ℂ} (hq : ∀ n : ℤ, q ≠ n) : sin (Real.pi * q) ≠ 0 ∧
    sin (Real.pi * q) = 2 * sin (Real.pi * q / 2) * cos (Real.pi * q / 2) ∧ cos (Real.pi * q) =
    cos (Real.pi * q / 2) ^ 2 - sin (Real.pi * q / 2) ^ 2 ∧ sin (Real.pi * q / 2) ≠ 0 ∧
    cos (Real.pi * q / 2) ≠ 0 := by
  have hs := sin_pi_ne_zero_of_not_int hq
  have hs2 : sin (Real.pi * q) = 2 * sin (Real.pi * q / 2) * cos (Real.pi * q / 2) := by
    nth_rw 1 [show Real.pi * q = 2 * (Real.pi * q / 2) by ring]; exact Complex.sin_two_mul _
  have hc2 : cos (Real.pi * q) = cos (Real.pi * q / 2) ^ 2 - sin (Real.pi * q / 2) ^ 2 := by
    nth_rw 1 [show Real.pi * q = 2 * (Real.pi * q / 2) by ring]; exact Complex.cos_two_mul' _
  exact ⟨hs, hs2, hc2, fun h ↦ hs (by simp [hs2, h]), fun h ↦ hs (by simp [hs2, h])⟩
private lemma tw_outer_trig_erratum {ε : ℂ} (hε : ε = 1 ∨ ε = -1) {q : ℂ} (hq : ∀ n : ℤ, q ≠ n) :
    2 * Real.pi * (cos (Real.pi * q) + 2 * ε) / sin (Real.pi * q) - 3 * Real.pi * ε * (if ε = 1
      then cot (Real.pi * q / 2) else tan (Real.pi * q / 2)) =
      Real.pi * ε * (if ε = 1 then tan (Real.pi * q / 2) else cot (Real.pi * q / 2)) := by
  obtain ⟨_, hs2, hc2, hsh, hch⟩ := tw_outer_half_trig hq
  have hsc := Complex.sin_sq_add_cos_sq (Real.pi * q / 2)
  rcases hε with rfl | rfl <;> [simp only [↓reduceIte, Complex.tan, Complex.cot];
    simp only [show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte, Complex.tan, Complex.cot]] <;>
    rw [hs2, hc2] <;> field_simp [hsh, hch] <;> [linear_combination -2 * hsc;
      linear_combination 2 * hsc]
private lemma tw_outer_sin_cos_shift {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (q z : ℂ) :
    let θ := Real.pi * (q / 2 + (1 + ε) / 4); sin (θ + z) = (if ε = 1 then cos (Real.pi * q / 2
      + z) else sin (Real.pi * q / 2 + z)) ∧ cos (θ + z) = (if ε = 1 then -sin (Real.pi * q / 2 +
      z) else cos (Real.pi * q / 2 + z)) := by
  rcases hε with rfl | rfl <;> [simp only [↓reduceIte];
    simp only [show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte]]
  · rw [show Real.pi * (q / 2 + (1 + 1) / 4) + z = (Real.pi * q / 2 + z) + Real.pi / 2 by ring,
      sin_add_pi_div_two, cos_add_pi_div_two]; exact ⟨rfl, rfl⟩
  · rw [show Real.pi * (q / 2 + (1 + -1) / 4) + z = Real.pi * q / 2 + z by ring]; exact ⟨rfl, rfl⟩
private lemma tw_outer_unaligned_setup {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (k : ℕ) {q : ℂ}
    (hq : ∀ n : ℤ, q ≠ n) : let θ := Real.pi * (q / 2 + (1 + ε) / 4); (∀ m : ℕ, 2 + 2 * (k : ℂ) +
    q ≠ -(m : ℂ)) ∧ sin θ ≠ 0 ∧ cos θ ≠ 0 ∧ cos θ / sin θ = -ε * (if ε = 1 then tan (Real.pi * q
    / 2) else cot (Real.pi * q / 2)) ∧ sin θ / cos θ = -ε * (if ε = 1 then cot (Real.pi * q / 2)
    else tan (Real.pi * q / 2)) := by
  have hnp : ∀ m : ℕ, 2 + 2 * (k : ℂ) + q ≠ -(m : ℂ) := fun m hm ↦ hq (-(2 + 2 * (k : ℤ) + m))
    (by push_cast; linear_combination hm)
  obtain ⟨_, _, _, hsh, hch⟩ := tw_outer_half_trig hq
  obtain ⟨hsin, hcos⟩ := by simpa only [add_zero] using tw_outer_sin_cos_shift hε q 0
  rcases hε with rfl | rfl
  · simp only [↓reduceIte] at hsin hcos ⊢; rw [hsin, hcos]
    exact ⟨hnp, hch, neg_ne_zero.mpr hsh, by simp [Complex.tan]; field_simp [hsh, hch],
      by simp [Complex.cot]; field_simp [hsh, hch]⟩
  · simp only [show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte] at hsin hcos ⊢; rw [hsin, hcos]
    exact ⟨hnp, hsh, hch, by simp [Complex.cot], by simp [Complex.tan]⟩
private lemma tw_outer_ex_trig {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (k : ℕ) (q δ B : ℂ) :
    let θ := Real.pi * (q / 2 + (1 + ε) / 4)
    twFredholmExFactor ε (twParamOfQ q) (dwAbarLeading (twOuterHarmonicEnergy k (twParamOfQ q) +
      δ)) B = (if ε = 1 then -2 else -2 * I) * exp (Real.pi * I * q / 2) *
      (cos (θ + 2 * Real.pi * δ) * (1 + B) ^ ((1 : ℂ) / 2) - cos θ) := by
  obtain ⟨_, hcosθ⟩ := by simpa only [add_zero] using tw_outer_sin_cos_shift hε q 0
  have he1 := by simpa using cexp_sub_eps_exp hε q 0
  have he2 := cexp_sub_eps_exp hε q (2 * δ)
  rw [show Real.pi * q / 2 + Real.pi * (2 * δ) = Real.pi * q / 2 + 2 * Real.pi * δ by ring] at he2
  rw [twFredholmExFactor_outer_trig_eq, he1, show -2 * Real.pi * I * δ = -Real.pi * I * (2 * δ) by
    ring, he2]
  have hcs := (tw_outer_sin_cos_shift hε q (2 * Real.pi * δ)).2
  rcases hε with rfl | rfl
  · simp only [↓reduceIte, hcosθ] at hcs ⊢; rw [hcs]; ring_nf; simp only [I_sq]; ring
  · simp only [show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte, hcosθ] at hcs ⊢; rw [hcs]; ring

/-- Triple-well outer-vacua unaligned (`q ∉ ℤ`) lateral Borel residual is `O(B₀ ^ 3)`. -/
theorem twFredholmDWFactor_outer_unaligned_isBigO (sign : Bool) {ε : ℂ} (hε : ε = 1 ∨ ε = -1)
    (k : ℕ) {q ℏ : ℂ} (hq : ∀ n : ℤ, q ≠ n) (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℂ ↦
      let p := twParamOfQ q
      let E := twOuterHarmonicEnergy k p + twOuterShiftBorelUnaligned sign ε k q ℏ B₀
      twFredholmDWFactor sign ε p (dwAbarLeading E) (twBbarLeading E p ℏ B₀))
      =O[𝓝 (0 : ℂ)] fun B₀ : ℂ ↦ B₀ ^ 3 := by
  obtain ⟨hnp, hsinθ_ne, _, hcot_eq, _⟩ := tw_outer_unaligned_setup hε k hq
  obtain ⟨_, hs2, _, _, _⟩ := tw_outer_half_trig hq
  obtain ⟨hsinθ, _⟩ := by simpa only [add_zero] using tw_outer_sin_cos_shift hε q 0
  set s : ℂ := if sign then 1 else -1; set θ := Real.pi * (q / 2 + (1 + ε) / 4)
  have hs : s = 1 ∨ s = -1 := by cases sign <;> simp [s]
  set u := exp (-s * I * θ); set δ₁ := -twOA k q ℏ * (ε - exp (-s * Real.pi * I * q))
  set ctrig := if ε = 1 then -Real.pi * tan (Real.pi * q / 2) else Real.pi * cot (Real.pi * q / 2)
  set δ₂ := -δ₁ ^ 2 * (twPolygammaPsi2 (if sign then 2 else -2) k (twParamOfQ q) ℏ + ctrig)
  have hδ₁ : 4 * Real.pi * sin θ * δ₁ = 4 * Real.pi * twOB k q ℏ * u := by
    have hdiff := cexp_eps_sub_exp_neg_two hs hε (Real.pi * q / 2)
    rw [show -2 * s * I * (Real.pi * q / 2) = -s * Real.pi * I * q by ring] at hdiff
    rw [tw_outer_refl_beta hq, hs2]; dsimp only [δ₁]; rw [hdiff, hsinθ]
    rcases hε with rfl | rfl
    · have hu : u = (-s * I) * exp (-s * I * (Real.pi * q / 2)) := by
        dsimp only [u]; rw [show -s * I * (Real.pi * (q / 2 + (1 + 1) / 4)) = (-s * Real.pi * I / 2)
          + -s * I * (Real.pi * q / 2) by ring, exp_add, cexp_neg_s_pi_I_half hs]
      simp only [↓reduceIte]; rw [hu]; ring
    · simp only [show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte]
      rw [show u = exp (-s * I * (Real.pi * q / 2)) by dsimp only [u, θ]; congr 2; ring]; ring
  have hφ₀ : Real.pi * ((3 * twParamOfQ q + ε) / 4) = θ := by simp only [θ, twParamOfQ_apply]; ring
  refine (tw_outer_dw_linear sign hε (θ := θ) (u := u) (c₀ := 1) δ₁ δ₂ hnp hℏ
    (fun δ ↦ by rw [show Real.pi * ((3 * twParamOfQ q + ε) / 4 + δ) = θ + Real.pi * δ by
      linear_combination hφ₀, one_mul])
    (fun δ ↦ by
      have hsn : (if sign then (-1 : ℂ) else 1) = -s := by cases sign <;> simp [s]
      rw [hsn, show -s * Real.pi * I * ((3 * twParamOfQ q + ε) / 4 + 2 * δ) = -s * I * θ + -2 * s
        * Real.pi * I * δ by linear_combination -s * I * hφ₀, exp_add]; simp only [u, s]; ring)
    hδ₁ (by
      rw [twPolygammaPsi2_shift]
      refine dw_unaligned_cancel_coeff hsinθ_ne hδ₁ ?_
      rw [mul_div_assoc, hcot_eq]; dsimp only [δ₂, ctrig]; rcases hε with rfl | rfl <;>
        [simp only [↓reduceIte]; simp only [show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte]] <;> ring)
    ).congr' (Eventually.of_forall fun _ ↦ by
      simp only [twOuterShiftBorelUnaligned]; dsimp only [δ₁, δ₂, ctrig, twOA, s]; ring_nf)
    EventuallyEq.rfl

/-- Triple-well outer-vacua unaligned (`q ∉ ℤ`) median-resummed residual is `O(B₀ ^ 3)`. -/
theorem twFredholmExFactor_outer_unaligned_isBigO {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (k : ℕ)
    {q ℏ : ℂ} (hq : ∀ n : ℤ, q ≠ n) (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℂ ↦
      let p := twParamOfQ q
      let E := twOuterHarmonicEnergy k p + twOuterShiftExUnaligned ε k q ℏ B₀
      twFredholmExFactor ε p (dwAbarLeading E) (twBbarLeading E p ℏ B₀))
      =O[𝓝 (0 : ℂ)] fun B₀ : ℂ ↦ B₀ ^ 3 := by
  obtain ⟨hnp, hsinθ_ne, hcosθ_ne, hcot_eq, htan_eq⟩ := tw_outer_unaligned_setup hε k hq
  set θ := Real.pi * (q / 2 + (1 + ε) / 4)
  set tq := if ε = 1 then tan (Real.pi * q / 2) else cot (Real.pi * q / 2)
  set δ₁ := -ε * twOA k q ℏ * tq * sin (Real.pi * q)
  set δ₂ := -δ₁ ^ 2 * (twPolygammaPsi2 0 k (twParamOfQ q) ℏ - 2 * Real.pi * (cos (Real.pi * q) +
    2 * ε) / sin (Real.pi * q)); set Aθ := twOA k q ℏ * sin (Real.pi * q) / sin θ
  refine ex_unaligned_residual_isBigO ((if ε = 1 then -2 else -2 * I) * exp (Real.pi * I * q / 2))
    Aθ δ₁ δ₂ (tw_outer_beta_isBigO_sq hℏ hnp) hsinθ_ne
    (by dsimp only [Aθ]; rw [tw_outer_refl_beta hq]; field_simp [hsinθ_ne])
    (by dsimp only [δ₁, Aθ]; rw [div_eq_mul_inv, mul_assoc _ (sin θ)⁻¹, mul_comm (sin θ)⁻¹,
      ← div_eq_mul_inv, hcot_eq]; dsimp only [tq]; ring) (fun _ ↦ by
      rw [mul_div_assoc _ _ (cos θ), htan_eq, mul_div_assoc _ _ (sin θ), hcot_eq]
      linear_combination δ₁ ^ 2 * tw_outer_trig_erratum hε hq)
    (fun hc ↦ (hcosθ_ne hc).elim) fun B₀ ↦ ?_
  set δ := δ₁ * B₀ + δ₂ * B₀ ^ 2
  rw [show twOuterShiftExUnaligned ε k q ℏ B₀ = δ by
      simp [twOuterShiftExUnaligned, δ, δ₁, δ₂, tq, twOA]; ring_nf,
    tw_outer_ex_trig hε, twBbarLeading_mul (B := B₀)]

/-- Erratum witness for triple-well outer unaligned Borel and median NLO formulas: the Borel
bracket omits `-π * tan(πq/2)` (`ε = 1`) / `+π * cot(πq/2)` (`ε = -1`), and the median NLO omits
both the square on `Γ(-1 - 2k - q)` and the extra `-π * ε * (tan(πq/2))^ε` trig term. -/
theorem twOuterShiftUnaligned_erratum_witness (sign : Bool) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (k : ℕ)
    {q : ℂ} (hq : ∀ n : ℤ, q ≠ n) (ℏ B₀ : ℂ) :
    let s : ℂ := if sign then 1 else -1
    let A := (2 : ℂ) ^ (-(3 + 2 * (k : ℂ)) / 2) * ℏ ^ (-(2 + 3 * (k : ℂ) + q)) *
      Complex.Gamma (-1 - 2 * (k : ℂ) - q) / (Real.pi * Complex.Gamma (1 + k))
    let δ₁B := -A * (ε - Complex.exp (-s * Real.pi * Complex.I * q))
    let ctrig := if ε = 1 then -Real.pi * Complex.tan (Real.pi * q / 2)
      else Real.pi * Complex.cot (Real.pi * q / 2)
    let cot_eps := if ε = 1 then Complex.cot (Real.pi * q / 2) else Complex.tan (Real.pi * q / 2)
    let tan_eps := if ε = 1 then Complex.tan (Real.pi * q / 2) else Complex.cot (Real.pi * q / 2)
    twOuterShiftBorelUnaligned sign ε k q ℏ B₀ -
        (δ₁B * B₀ - δ₁B ^ 2 * twPolygammaPsi2 (if sign then 2 else -2) k (twParamOfQ q) ℏ *
          B₀ ^ 2) = -δ₁B ^ 2 * ctrig * B₀ ^ 2 ∧
    2 * Real.pi * (Complex.cos (Real.pi * q) + 2 * ε) / Complex.sin (Real.pi * q) -
        3 * Real.pi * ε * cot_eps = Real.pi * ε * tan_eps ∧
    Complex.Gamma (-1 - 2 * (0 : ℕ) - (1 / 2 : ℂ)) ^ 2 ≠
      Complex.Gamma (-1 - 2 * (0 : ℕ) - (1 / 2 : ℂ)) := by
  refine ⟨by simp only [twOuterShiftBorelUnaligned]; ring, tw_outer_trig_erratum hε hq, ?_⟩
  have h1 := Real.Gamma_add_one (show (-3 / 2 : ℝ) ≠ 0 by norm_num)
  have h2 := Real.Gamma_add_one (show (-1 / 2 : ℝ) ≠ 0 by norm_num)
  norm_num [Real.Gamma_one_half_eq] at h1 h2
  have hG : Gamma (-1 - 2 * (0 : ℕ) - (1 / 2 : ℂ)) = ((4 / 3 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [show -1 - 2 * ((0 : ℕ) : ℂ) - (1 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]; congr 1; linarith
  rw [hG, ← Complex.ofReal_pow]; intro heq
  have := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three] : (1 : ℝ) ^ 2 < Real.pi)
  have hre := congrArg Complex.re heq; simp only [Complex.ofReal_re] at hre; nlinarith

end TripleWellTransseries

/-! ### Triple-well spectral flow -/

section SpectralFlow

/-- For even `q ≤ 0`, the outer QES condition holds iff `k < q.natAbs / 2`. -/
theorem twOuterQES_iff_lt_half_natAbs {k : ℕ} {q : ℤ} (hq : q ≤ 0) (heven : Even q) :
    twOuterQESCond k q ↔ k < q.natAbs / 2 := by
  obtain ⟨r, rfl⟩ := heven; rw [twOuterQESCond_iff]
  exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun hk ↦ ⟨by omega, by omega, ⟨(k : ℤ) + r, by ring⟩⟩⟩

/-- Exact characterization of outer Gamma-pole instanton fading for all integer `q`. -/
theorem twOuter_inv_Gamma_eq_zero_of_le_iff {k : ℕ} {q : ℤ} :
    2 * (k : ℤ) + q ≤ -2 ↔ (Complex.Gamma (2 + 2 * (k : ℂ) + q))⁻¹ = 0 := by
  refine ⟨twOuter_inv_Gamma_eq_zero_of_le, fun h0 ↦ ?_⟩; by_contra! hgt
  exact inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by
    simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.intCast_re]
    exact_mod_cast (by omega : (0 : ℤ) < 2 + 2 * k + q))) h0

/-- For any integer `q ≤ 0` (including odd `q = -5`), the outer fading levels are precisely
`k < (-q).toNat / 2` (yielding `k ∈ {0, 1}` at `q = -5` and `k ∈ {0, 1, 2}` at `q = -6`). -/
theorem twOuterFading_iff_lt_half_toNat {k : ℕ} {q : ℤ} (hq : q ≤ 0) :
    2 * (k : ℤ) + q ≤ -2 ↔ k < (-q).toNat / 2 := by omega

/-- Triple-well spectral flow under `q = q₀ - ε`: inner levels shift by `+ε / 6`, outer levels
shift by `-ε / 3`, and an aligned triplet splits with inner-minus-outer gap `ε / 2`. -/
theorem twFlow_splitting (k_in k_out : ℕ) (q₀ ε : ℝ) :
    twInnerHarmonicEnergyReal k_in (twParamOfQReal (q₀ - ε)) =
      twInnerHarmonicEnergyReal k_in (twParamOfQReal q₀) + ε / 6 ∧
    twOuterHarmonicEnergyReal k_out (twParamOfQReal (q₀ - ε)) =
      twOuterHarmonicEnergyReal k_out (twParamOfQReal q₀) - ε / 3 ∧
    (twInnerHarmonicEnergyReal k_in (twParamOfQReal q₀) =
        twOuterHarmonicEnergyReal k_out (twParamOfQReal q₀) →
      twInnerHarmonicEnergyReal k_in (twParamOfQReal (q₀ - ε)) -
        twOuterHarmonicEnergyReal k_out (twParamOfQReal (q₀ - ε)) = ε / 2) :=
  ⟨by simp; ring, by simp; ring, fun h ↦ by
    simp only [twInnerHarmonicEnergyReal_apply, twOuterHarmonicEnergyReal_apply,
      twParamOfQReal_apply] at h ⊢; linarith⟩

/-- At `ε = 1` (`q = q₀ - 1`), exact triple-well harmonic alignment is restored with
`k_in' = k_in - 1` matching `k_out` and `k_in' = k_in + 1` matching `k_out + 1`. -/
theorem twFlow_restoration_at_one (k_out : ℕ) (q₀ : ℤ) (h : 0 ≤ 2 * (k_out : ℤ) + q₀) :
    twInnerHarmonicEnergyReal (2 * (k_out : ℤ) + (q₀ - 1) + 1).toNat (twParamOfQReal (q₀ - 1)) =
      twOuterHarmonicEnergyReal k_out (twParamOfQReal (q₀ - 1)) ∧
    twInnerHarmonicEnergyReal (2 * (k_out : ℤ) + q₀ + 2).toNat (twParamOfQReal (q₀ - 1)) =
      twOuterHarmonicEnergyReal (k_out + 1) (twParamOfQReal (q₀ - 1)) := by
  have h1 := twInnerHarmonicEnergyReal_align k_out (q₀ - 1) (by omega)
  have h2 := twInnerHarmonicEnergyReal_align (k_out + 1) (q₀ - 1) (by omega)
  rw [show 2 * ((k_out + 1 : ℕ) : ℤ) + (q₀ - 1) + 1 = 2 * (k_out : ℤ) + q₀ + 2 by
    push_cast; ring] at h2; exact ⟨by simpa using h1, by simpa using h2⟩

end SpectralFlow

/-! ### Triple-well tunneling transfer matrix and unified eigenstate -/

section TunnelingMatrix

/-- The 3-by-3 leading-order triple-well instanton tunneling transfer matrix `δM`. -/
def twTunnelingMatrix (δI : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then δI else 0

/-- Characteristic polynomial of `twTunnelingMatrix δI`: `X ^ 3 - C (2 * δI ^ 2) * X`. -/
theorem twTunnelingMatrix_charpoly (δI : ℝ) :
    (twTunnelingMatrix δI).charpoly =
      Polynomial.X ^ 3 - Polynomial.C (2 * δI ^ 2) * Polynomial.X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    twTunnelingMatrix, Polynomial.C_mul, Polynomial.C_pow]
  norm_num [Fin.isValue]; rw [map_ofNat Polynomial.C 2]; ring

/-- Symmetric bonding eigenvector `(1, √2, 1)` of `twTunnelingMatrix`. -/
def twEigenVecPlus : Fin 3 → ℝ | 0 => 1 | 1 => Real.sqrt 2 | 2 => 1

/-- Symmetric antibonding eigenvector `(1, -√2, 1)` of `twTunnelingMatrix`. -/
def twEigenVecMinus : Fin 3 → ℝ | 0 => 1 | 1 => -Real.sqrt 2 | 2 => 1

/-- Antisymmetric zero-mode eigenvector `(1, 0, -1)` of `twTunnelingMatrix`. -/
def twEigenVecZero : Fin 3 → ℝ | 0 => 1 | 1 => 0 | 2 => -1

/-- `twEigenVecPlus` has eigenvalue `+√2 * δI` under `twTunnelingMatrix δI`. -/
theorem twTunnelingMatrix_mulVec_plus (δI : ℝ) :
    Matrix.mulVec (twTunnelingMatrix δI) twEigenVecPlus = (Real.sqrt 2 * δI) • twEigenVecPlus := by
  have h2 : Real.sqrt 2 * δI * Real.sqrt 2 = 2 * δI := by
    linear_combination δI * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, twTunnelingMatrix,
    twEigenVecPlus] <;> linarith

/-- `twEigenVecMinus` has eigenvalue `-√2 * δI` under `twTunnelingMatrix δI`. -/
theorem twTunnelingMatrix_mulVec_minus (δI : ℝ) :
    Matrix.mulVec (twTunnelingMatrix δI) twEigenVecMinus =
      (-Real.sqrt 2 * δI) • twEigenVecMinus := by
  have h2 : Real.sqrt 2 * δI * Real.sqrt 2 = 2 * δI := by
    linear_combination δI * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, twTunnelingMatrix,
    twEigenVecMinus] <;> linarith

/-- `twEigenVecZero` is in the kernel of `twTunnelingMatrix δI` (eigenvalue `0`). -/
theorem twTunnelingMatrix_mulVec_zero (δI : ℝ) :
    Matrix.mulVec (twTunnelingMatrix δI) twEigenVecZero = 0 := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, twTunnelingMatrix, twEigenVecZero]

/-- Pairwise orthogonality of the three tunneling eigenvectors. -/
theorem twEigenVec_orthogonal :
    dotProduct twEigenVecPlus twEigenVecMinus = 0 ∧
    dotProduct twEigenVecPlus twEigenVecZero = 0 ∧
    dotProduct twEigenVecMinus twEigenVecZero = 0 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [dotProduct, Fin.sum_univ_three, twEigenVecPlus, twEigenVecMinus, twEigenVecZero]; linarith

/-- Linear independence of `![twEigenVecPlus, twEigenVecMinus, twEigenVecZero]` over `ℝ`. -/
theorem twEigenVec_linearIndependent :
    LinearIndependent ℝ ![twEigenVecPlus, twEigenVecMinus, twEigenVecZero] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hc' (j : Fin 3) : c 0 * twEigenVecPlus j + c 1 * twEigenVecMinus j +
      c 2 * twEigenVecZero j = 0 := by
    simpa [Pi.zero_apply, Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      using congrFun hc j
  have h0 := hc' 0; have h1 := hc' 1; have h2 := hc' 2
  simp only [twEigenVecPlus, twEigenVecMinus, twEigenVecZero] at h0 h1 h2
  have hc01 : c 0 = c 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    (c 0 - c 1) * Real.sqrt 2 = 0)).resolve_right (by positivity))
  fin_cases i <;> dsimp <;> linarith

/-- Unified triple-well tunneling eigenstate parameterized by `q : ℤ`, parity `P`, and `ε`. -/
def twUnifiedEigenstate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : ℤ) (P ε : ℝ) (ψL ψC ψR : V) : V :=
  ((1 + (-1 : ℝ) ^ (q + 1) * ε) / Real.sqrt 2 * P) • ψC + ψL + ((-1 : ℝ) ^ (q + 1) * ε) • ψR

/-- Specializations of `twUnifiedEigenstate` to the `+`, `-`, and `0` eigenstates. -/
theorem twUnifiedEigenstate_cases {V : Type*} [AddCommGroup V] [Module ℝ V]
    (q : ℤ) (P : ℝ) (ψL ψC ψR : V) :
    twUnifiedEigenstate q 1 ((-1 : ℝ) ^ (q + 1)) ψL ψC ψR = ψL + Real.sqrt 2 • ψC + ψR ∧
    twUnifiedEigenstate q (-1) ((-1 : ℝ) ^ (q + 1)) ψL ψC ψR = ψL + (-Real.sqrt 2) • ψC + ψR ∧
    twUnifiedEigenstate q P ((-1 : ℝ) ^ q) ψL ψC ψR = ψL - ψR := by
  have hsq : (-1 : ℝ) ^ (q + 1) * (-1 : ℝ) ^ (q + 1) = 1 := by
    rw [← zpow_add₀ (by norm_num), show q + 1 + (q + 1) = 2 * (q + 1) by ring, zpow_mul]; norm_num
  have hopp : (-1 : ℝ) ^ (q + 1) * (-1 : ℝ) ^ q = -1 := by
    rw [← zpow_add₀ (by norm_num), show q + 1 + q = 2 * q + 1 by ring, zpow_add₀ (by norm_num),
      zpow_mul]; norm_num
  have h2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 :=
    (div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr (Real.mul_self_sqrt (by norm_num)).symm
  refine ⟨?_, ?_, ?_⟩ <;> simp only [twUnifiedEigenstate, hsq, hopp]
  · rw [show (1 + 1 : ℝ) / Real.sqrt 2 * 1 = Real.sqrt 2 by linarith, one_smul]; abel
  · rw [show (1 + 1 : ℝ) / Real.sqrt 2 * -1 = -Real.sqrt 2 by linarith, one_smul]; abel
  · simp [sub_eq_add_neg]

end TunnelingMatrix

end Papers.arxiv_2111_05922
