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

public import Papers.arxiv_2111_05922.MedianSpectrum
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic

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
import Mathlib.Tactic.LinearCombination

/-!
# Double-Well Spectral Transseries and Analytic Residual Engine (arXiv:2111.05922v4)

Formalization of the analytic `Asymptotics.IsBigO` Taylor residual infrastructure and the
nonperturbative energy-shift transseries for the quantum-deformed double-well potential, including
lateral Borel and median-resummed quantization residuals and the double-well bion shift `ΔE_{p,k}`
with its factor-of-2 quadratic-root analysis.

## Source correspondence

* `SUSYexactWKB.tex` (`arXiv:2111.05922v4`):
  - §V.B Eqs. (73)–(78): double-well Borel transseries and bion shift `ΔE_{p,k}`.
  - §VI.A Eqs. (152)–(153): median-resummed double-well transseries.

## Formalization Notes

Formally witnessed in this module:
1. Eqs. (73) and (152) (`0 ≤ k < p`): the `p' → p` limit of NLO gives `(1 / 2) * dwBionShift`,
   whereas the true nonzero quadratic root is `dwBionShift` (Eq. (78)).
2. Eqs. (74) and (153) (`p ∉ ℤ`): printed NLO omits `+ π * cot (π * p) * δ₁²`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_05922

open scoped Topology
open Filter Asymptotics


/-! ### Private analytic Taylor and Big-O residual engine -/

section AnalyticResiduals
open Complex (sin cos exp I Gamma digamma log cot tan I_sq exp_add exp_neg exp_zero sin_add
  cos_add sin_neg cos_neg sin_add_pi_div_two cos_add_pi_div_two cpow_add cpow_neg cpow_neg_one
  cpow_def_of_ne_zero)

/-- `π : ℂ` is nonzero. -/
lemma pi_ne_zero_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
private lemma ccos_int_pi (n : ℤ) : cos ((n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
  simpa using congrArg ((↑) : ℝ → ℂ) (Real.cos_int_mul_pi n)
/-- Shifting complex `sin` by an integer multiple of `π`. -/
lemma csin_add_int_pi (z : ℂ) (n : ℤ) : sin (z + n * Real.pi) = (-1 : ℂ) ^ n * sin z :=
  by rw [sin_add, Complex.sin_int_mul_pi, ccos_int_pi]; ring
/-- Shifting complex `cos` by an integer multiple of `π`. -/
lemma ccos_add_int_pi (z : ℂ) (n : ℤ) : cos (z + n * Real.pi) = (-1 : ℂ) ^ n * cos z :=
  by rw [cos_add, Complex.sin_int_mul_pi, ccos_int_pi]; ring
/-- Shifting `sin (π * (m + z))` by an integer `m`. -/
lemma csin_pi_add_int (m : ℤ) (z : ℂ) :
    sin (Real.pi * (m + z)) = (-1 : ℂ) ^ m * sin (Real.pi * z) := by
  rw [show Real.pi * ((m : ℂ) + z) = Real.pi * z + m * Real.pi by ring, csin_add_int_pi]
/-- Shifting `cos (π * (m + 1 / 2 + z))` by an integer `m`. -/
lemma ccos_pi_half_add_int (m : ℤ) (z : ℂ) :
    cos (Real.pi * (m + 1 / 2 + z)) = -((-1 : ℂ) ^ m) * sin (Real.pi * z) := by
  rw [show Real.pi * ((m : ℂ) + 1 / 2 + z) = Real.pi * z + Real.pi / 2 + m * Real.pi by ring,
    ccos_add_int_pi, cos_add_pi_div_two]; ring
/-- `(-1 : ℂ) ^ (q + 1) = -((-1 : ℂ) ^ q)`. -/
lemma neg_one_zpow_add_one (q : ℤ) : (-1 : ℂ) ^ (q + 1) = -((-1 : ℂ) ^ q) := by
  rw [zpow_add₀ (by norm_num), zpow_one]; ring
/-- `(-1 : ℂ) ^ q` is `1` or `-1`. -/
lemma neg_one_zpow_or (q : ℤ) : (-1 : ℂ) ^ q = 1 ∨ (-1 : ℂ) ^ q = -1 := by
  rcases Int.even_or_odd q with h | h <;> [left; right] <;> exact h.neg_one_zpow
/-- Extracting an integer phase from `exp (s * π * I * (m + z))`. -/
lemma cexp_s_pi_I_add_int {s : ℂ} (hs : s = 1 ∨ s = -1) (m : ℤ) (z : ℂ) :
    exp (s * Real.pi * I * (m + z)) = (-1 : ℂ) ^ m * exp (s * Real.pi * I * z) := by
  rw [mul_add, exp_add, mul_comm _ (m : ℂ), Complex.exp_int_mul]; congr 2
  rcases hs with rfl | rfl <;> [simp [Complex.exp_pi_mul_I];
    (rw [show (-1 : ℂ) * Real.pi * I = -(Real.pi * I) by ring, exp_neg, Complex.exp_pi_mul_I];
      norm_num)]
/-- Evaluation of `exp (-s * π * I / 2)` for `s = ±1`. -/
lemma cexp_neg_s_pi_I_half {s : ℂ} (hs : s = 1 ∨ s = -1) :
    exp (-s * Real.pi * I / 2) = -s * I := by
  rcases hs with rfl | rfl <;>
    [rw [show -(1 : ℂ) * Real.pi * I / 2 = -(Real.pi / 2 * I) by ring, exp_neg,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I];
     rw [show -(-1 : ℂ) * Real.pi * I / 2 = Real.pi / 2 * I by ring,
      Complex.exp_pi_div_two_mul_I]] <;> ring
/-- `exp (π * I * n) = (-1) ^ n` for integers `n`. -/
lemma cexp_pi_I_int (n : ℤ) : exp (Real.pi * I * n) = (-1 : ℂ) ^ n := by
  simpa using cexp_s_pi_I_add_int (Or.inl rfl) n 0
/-- `sin (π * z) ≠ 0` when `z ∉ ℤ`. -/
lemma sin_pi_ne_zero_of_not_int {z : ℂ} (hz : ∀ n : ℤ, z ≠ n) : sin (Real.pi * z) ≠ 0 :=
  fun h ↦ let ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp h
  hz n (mul_left_cancel₀ pi_ne_zero_c (by linear_combination hn))
/-- `cos (π * z / 2) ≠ 0` when `z` is not an odd integer. -/
lemma cos_half_pi_ne_zero_of_not_odd_int {z : ℂ} (hz : ∀ n : ℤ, z ≠ 2 * n + 1) :
    cos (Real.pi * z / 2) ≠ 0 := fun h ↦ let ⟨n, hn⟩ := Complex.cos_eq_zero_iff.mp h
  hz n (mul_left_cancel₀ pi_ne_zero_c (by linear_combination 2 * hn))
/-- Euler identity `exp (I * z) - exp (-(I * z)) = 2 * I * sin z`. -/
lemma exp_sub_exp_neg_eq_sin (z : ℂ) : exp (I * z) - exp (-(I * z)) = 2 * I * sin z := by
  rw [Complex.sin, show -z * I = -(I * z) by ring, show z * I = I * z by ring]
  linear_combination (exp (I * z) - exp (-(I * z))) * I_sq
private lemma exp_add_exp_neg_eq_cos (z : ℂ) : exp (I * z) + exp (-(I * z)) = 2 * cos z := by
  rw [Complex.cos, show -z * I = -(I * z) by ring, show z * I = I * z by ring]; ring
/-- `exp (2πi δ) + exp (-2πi δ) = 2 cos (2π δ)`. -/
lemma cexp_two_pi_add_neg (δ : ℂ) :
    exp (2 * Real.pi * I * δ) + exp (-2 * Real.pi * I * δ) = 2 * cos (2 * Real.pi * δ) := by
  rw [← exp_add_exp_neg_eq_cos]; congr 2 <;> ring
/-- Factoring `ε - exp (-2 s i θ)` for `s, ε ∈ {-1, 1}`. -/
lemma cexp_eps_sub_exp_neg_two {s ε : ℂ} (hs : s = 1 ∨ s = -1) (hε : ε = 1 ∨ ε = -1)
    (θ : ℂ) : ε - exp (-2 * s * I * θ) =
      (if ε = 1 then 2 * s * I * sin θ else -2 * cos θ) * exp (-s * I * θ) := by
  have h1 : (1 : ℂ) = exp (-s * I * θ) * exp (I * (s * θ)) := by
    rw [← exp_add, show -s * I * θ + I * (s * θ) = 0 by ring, exp_zero]
  have h2 : exp (-2 * s * I * θ) = exp (-s * I * θ) * exp (-(I * (s * θ))) := by
    rw [← exp_add]; congr 1; ring
  rcases hε with rfl | rfl <;> [simp only [↓reduceIte];
    simp only [show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte]]
  · rw [h1, h2, ← mul_sub, exp_sub_exp_neg_eq_sin]
    rcases hs with rfl | rfl <;> simp [sin_neg] <;> ring
  · rw [show (-1 : ℂ) - _ = -(1 + exp (-2 * s * I * θ)) by ring, h1, h2, ← mul_add,
      exp_add_exp_neg_eq_cos]; rcases hs with rfl | rfl <;> simp [cos_neg] <;> ring
/-- Factoring `exp (π i (q + z)) - ε exp (-π i z)` for `ε ∈ {-1, 1}`. -/
lemma cexp_sub_eps_exp {ε : ℂ} (hε : ε = 1 ∨ ε = -1) (q z : ℂ) :
    exp (Real.pi * I * (q + z)) - ε * exp (-Real.pi * I * z) = (if ε = 1 then 2 * I * sin
      (Real.pi * q / 2 + Real.pi * z) else 2 * cos (Real.pi * q / 2 + Real.pi * z)) *
      exp (Real.pi * I * q / 2) := by
  set w := Real.pi * q / 2 + Real.pi * z
  have ha : exp (Real.pi * I * (q + z)) = exp (Real.pi * I * q / 2) * exp (I * w) := by
    rw [← exp_add]; congr 1; simp only [w]; ring
  have hb : exp (-Real.pi * I * z) = exp (Real.pi * I * q / 2) * exp (-(I * w)) := by
    rw [← exp_add]; congr 1; simp only [w]; ring
  rw [ha, hb]; rcases hε with rfl | rfl
  · simp only [↓reduceIte, one_mul, ← mul_sub, exp_sub_exp_neg_eq_sin]; ring
  · simp only [show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte, neg_one_mul, sub_neg_eq_add, ← mul_add,
      exp_add_exp_neg_eq_cos]; ring
/-- Congruence of `=O` under pointwise equality of the left function. -/
lemma bigO_eq {f f' g : ℂ → ℂ} {l : Filter ℂ} (h : f =O[l] g) (he : ∀ t, f t = f' t) :
    f' =O[l] g := h.congr' (Eventually.of_forall he) EventuallyEq.rfl
/-- Scaling and congruence helper for `=O[𝓝 0] (· ^ n)`. -/
lemma bigO_const_congr {g f : ℂ → ℂ} {n : ℕ} (c : ℂ) (hg : g =O[𝓝 0] (· ^ n))
    (he : ∀ t, c * g t = f t) : f =O[𝓝 (0 : ℂ)] (· ^ n) := bigO_eq (hg.const_mul_left c) he
private lemma bigO_mul_pow {f g : ℂ → ℂ} {m n : ℕ} (hf : f =O[𝓝 (0 : ℂ)] (· ^ m))
    (hg : g =O[𝓝 (0 : ℂ)] (· ^ n)) : (fun t ↦ f t * g t) =O[𝓝 (0 : ℂ)] (· ^ (m + n)) :=
  (hf.mul hg).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ (pow_add _ _ _).symm)
private lemma bigO_pow_mul {g : ℂ → ℂ} {m n : ℕ} (hg : g =O[𝓝 (0 : ℂ)] (· ^ n)) :
    (fun t ↦ t ^ m * g t) =O[𝓝 (0 : ℂ)] (· ^ (m + n)) := bigO_mul_pow (isBigO_refl _ _) hg
private lemma pow_isBigO_pow {m n : ℕ} (h : n ≤ m) : (fun t : ℂ ↦ t ^ m) =O[𝓝 0] (· ^ n) :=
  IsBigO.of_bound 1 <| by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with t ht
    simpa [norm_pow] using pow_le_pow_of_le_one (norm_nonneg t) (by simpa using ht) h
private lemma isBigO_mul_cont {u g : ℂ → ℂ} {n : ℕ} (hu : ContinuousAt u 0)
    (hg : g =O[𝓝 (0 : ℂ)] (· ^ n)) : (fun t ↦ u t * g t) =O[𝓝 0] (· ^ n) := by
  simpa [one_mul] using (hu.norm.isBoundedUnder_le.isBigO_const (c := (1 : ℂ)) one_ne_zero).mul hg
/-- Continuous-factor multiplication helper for `=O[𝓝 0] (· ^ n)`. -/
lemma bigO_mul_congr {g f : ℂ → ℂ} {n : ℕ} (F : ℂ → ℂ) (hg : g =O[𝓝 0] (· ^ n))
    (he : ∀ t, F t * g t = f t) (hF : ContinuousAt F 0 := by fun_prop) :
    f =O[𝓝 (0 : ℂ)] (· ^ n) := bigO_eq (isBigO_mul_cont hF hg) he
private lemma isBigO_of_sub_mul {f : ℂ → ℂ} (u : ℂ → ℂ) {m n : ℕ} (hmn : m ≤ n)
    (hu : ContinuousAt u 0) (hf : (fun t ↦ f t - u t * t ^ m) =O[𝓝 0] (· ^ n)) :
    f =O[𝓝 (0 : ℂ)] (· ^ m) :=
  bigO_eq ((hf.trans (pow_isBigO_pow hmn)).add (isBigO_mul_cont hu (isBigO_refl _ _)))
    fun _ ↦ by ring
private lemma isBigO_approx_mul {f g P Q : ℂ → ℂ} {n : ℕ} (hf : (fun t ↦ f t - P t) =O[𝓝 0] (· ^ n))
    (hg : (fun t ↦ g t - Q t) =O[𝓝 0] (· ^ n)) (hgC : ContinuousAt g 0) (hPC : ContinuousAt P 0) :
    (fun t ↦ f t * g t - P t * Q t) =O[𝓝 (0 : ℂ)] (· ^ n) :=
  bigO_eq ((isBigO_mul_cont hgC hf).add (isBigO_mul_cont hPC hg)) fun _ ↦ by ring
private lemma quad_isBigO_one (c₁ c₂ : ℂ) : (fun t : ℂ ↦ c₁ * t + c₂ * t ^ 2) =O[𝓝 0] (· ^ 1) :=
  bigO_mul_congr (fun t ↦ c₁ + c₂ * t) (isBigO_refl _ _) fun _ ↦ by ring
private lemma comp_quad_isBigO_pow {f : ℂ → ℂ} {c₁ c₂ : ℂ} {n : ℕ} (hf : f =O[𝓝 0] (· ^ n)) :
    (fun t : ℂ ↦ f (c₁ * t + c₂ * t ^ 2)) =O[𝓝 (0 : ℂ)] (· ^ n) :=
  (hf.comp_tendsto (by simpa using (by fun_prop : ContinuousAt (fun t : ℂ ↦ c₁ * t + c₂ * t ^ 2)
    0).tendsto)).trans (((quad_isBigO_one c₁ c₂).pow n).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ by simp))
private lemma comp_mul_isBigO_pow {f : ℂ → ℂ} {c : ℂ} {n : ℕ} (hf : f =O[𝓝 (0 : ℂ)] (· ^ n)) :
    (fun z : ℂ ↦ f (c * z)) =O[𝓝 (0 : ℂ)] (· ^ n) := by
  simpa using comp_quad_isBigO_pow (c₁ := c) (c₂ := 0) hf
private lemma exp_isBigO_cube :
    (fun z : ℂ ↦ exp z - (1 + z + z ^ 2 / 2)) =O[𝓝 (0 : ℂ)] (· ^ 3) := IsBigO.of_bound 1 <| by
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  have hb := Complex.exp_bound (by simpa using hz) (n := 3) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at hb; rw [Complex.norm_pow]
  nlinarith [pow_nonneg (norm_nonneg z) 3]
private lemma exp_sub_lin_isBigO_sq : (fun z : ℂ ↦ exp z - (1 + z)) =O[𝓝 (0 : ℂ)] (· ^ 2) :=
  bigO_eq ((exp_isBigO_cube.trans (pow_isBigO_pow (by norm_num))).add
    ((isBigO_refl (· ^ 2) (𝓝 0)).const_mul_left (1 / 2))) fun _ ↦ by ring
private lemma sin_isBigO_cube : (fun z : ℂ ↦ sin z - z) =O[𝓝 (0 : ℂ)] (· ^ 3) :=
  bigO_eq (((comp_mul_isBigO_pow (c := -I) exp_isBigO_cube).sub (comp_mul_isBigO_pow (c := I)
    exp_isBigO_cube)).const_mul_left (I / 2)) fun z ↦ by
    rw [Complex.sin, show -z * I = -I * z by ring, show z * I = I * z by ring]
    linear_combination z * I_sq
private lemma cos_two_mul_isBigO_pow_four :
    (fun w : ℂ ↦ cos (2 * w) - (1 - 2 * w ^ 2)) =O[𝓝 (0 : ℂ)] (· ^ 4) :=
  ((bigO_mul_pow sin_isBigO_cube (isBigO_of_sub_mul (f := fun w ↦ sin w + w) (fun _ ↦ 2)
    (by norm_num : 1 ≤ 3) continuousAt_const (bigO_eq sin_isBigO_cube fun _ ↦ by ring))
    ).const_mul_left (-2 : ℂ)).congr' (Eventually.of_forall fun w ↦ by
    dsimp only; rw [Complex.cos_two_mul, Complex.cos_sq']; ring) EventuallyEq.rfl
private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  by_cases hz : z = 0; · simp [hz]
  rw [cpow_def_of_ne_zero hz, sq, ← exp_add, show log z * (1 / 2) + log z * (1 / 2) = log z by
    ring, Complex.exp_log hz]
/-- `(a ^ b) ^ 2 = a ^ (2 * b)` for nonzero `a : ℂ`. -/
lemma cpow_two_mul_sq {a b : ℂ} (ha : a ≠ 0) : (a ^ b) ^ 2 = a ^ (2 * b) := by
  rw [sq, ← cpow_add _ _ ha]; congr 1; ring
/-- Shifting an exponent of `b ^ (e + k * δ)` into an exponential factor. -/
lemma cpow_shift_exp {b : ℂ} (hb : b ≠ 0) (e k δ : ℂ) :
    b ^ (e + k * δ) = b ^ e * exp (k * log b * δ) := by
  rw [cpow_add _ _ hb, cpow_def_of_ne_zero hb (k * δ)]; ring_nf
/-- Squaring the leading `√B₀` instanton shift coefficient. -/
lemma hc1_of_sqrt {P D a b β₀ : ℂ} (hP : P ^ 2 = 1)
    (h : 4 * Real.pi / D * (a ^ 2 * b ^ 2) = β₀) :
    4 * (Real.pi : ℂ) ^ 2 * (P * (1 / (Real.pi * D)) ^ ((1 : ℂ) / 2) * a * b) ^ 2 = β₀ := by
  rw [mul_pow, mul_pow, mul_pow, ← mul_assoc (4 * (Real.pi : ℂ) ^ 2), ← mul_assoc
    (4 * (Real.pi : ℂ) ^ 2), ← mul_pow, mul_pow, hP, one_mul, cpow_half_sq, one_div, mul_inv, ← h,
    div_eq_mul_inv]; linear_combination 4 * Real.pi * D⁻¹ * a ^ 2 * b ^ 2 *
    mul_inv_cancel₀ pi_ne_zero_c
/-- NLO cancellation identity for aligned instanton shifts. -/
lemma aligned_hc2 (b c₁ Ψ : ℂ) :
    8 * (Real.pi : ℂ) ^ 2 * c₁ * (-(b / (2 * Real.pi) * Ψ)) = -(4 * Real.pi * b) * Ψ * c₁ := by
  field_simp [pi_ne_zero_c]; ring
private lemma cpow_half_one_add_isBigO {w w₀ w₁ : ℂ → ℂ} {m n : ℕ} (hm : 1 ≤ m) (hmn : n ≤ 3 * m)
    (hw : w =O[𝓝 0] (· ^ m)) (hw₀ : (fun t ↦ w t - w₀ t) =O[𝓝 0] (· ^ n))
    (hw₁ : (fun t ↦ w t ^ 2 - w₁ t ^ 2) =O[𝓝 0] (· ^ n)) :
    (fun t ↦ (1 + w t) ^ ((1 : ℂ) / 2) - (1 + w₀ t / 2 - w₁ t ^ 2 / 8)) =O[𝓝 0] (· ^ n) := by
  let P : ℂ → ℂ := fun z ↦ 1 + z / 2 - z ^ 2 / 8
  have ht : Tendsto (fun z : ℂ ↦ ‖(1 + z) ^ ((1 : ℂ) / 2) + P z‖) (𝓝 0) (𝓝 2) := by
    have h1c : ContinuousAt (fun z : ℂ ↦ (1 + z) ^ ((1 : ℂ) / 2)) 0 :=
      (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).cpow_const
        (by simp [Complex.mem_slitPlane_iff])).continuousAt
    convert (h1c.add (by fun_prop : ContinuousAt P 0)).norm.tendsto; simp [P]; norm_num
  have hc : (fun z : ℂ ↦ (1 + z) ^ ((1 : ℂ) / 2) - P z) =O[𝓝 (0 : ℂ)] (· ^ 3) := IsBigO.of_bound
    1 <| by
      filter_upwards [ht.eventually (le_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz hb
      have hlt : ‖z‖ < 1 / 2 := by simpa using hb
      have hp : ‖(1 + z) ^ ((1 : ℂ) / 2) - P z‖ * ‖(1 + z) ^ ((1 : ℂ) / 2) + P z‖ ≤ ‖z ^ 3‖ := by
        rw [← norm_mul, show ((1 + z) ^ ((1 : ℂ) / 2) - P z) * ((1 + z) ^ ((1 : ℂ) / 2) + P z) =
          z ^ 3 / 8 - z ^ 4 / 64 by linear_combination cpow_half_sq (1 + z)]
        exact (norm_sub_le _ _).trans (by simp [norm_pow]; nlinarith [pow_nonneg (norm_nonneg z) 3])
      nlinarith [norm_nonneg ((1 + z) ^ ((1 : ℂ) / 2) - P z)]
  have h1 := (hc.comp_tendsto (hw.trans_tendsto (by simpa [show m ≠ 0 by omega] using
    (by fun_prop : ContinuousAt (· ^ m) (0 : ℂ)).tendsto))).trans ((hw.pow 3).trans (by
    simpa [← pow_mul, mul_comm 3 m] using pow_isBigO_pow hmn))
  exact bigO_eq ((h1.add (hw₀.const_mul_left (1 / 2 : ℂ))).sub (hw₁.const_mul_left (1 / 8 : ℂ)))
    fun _ ↦ by simp only [P, Function.comp_apply]; ring
private lemma analyticAt_isBigO_sq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (a₀ a₁ : ℂ) (h0 : f 0 = a₀)
    (h1 : HasDerivAt f a₁ 0) : (fun z : ℂ ↦ f z - (a₀ + a₁ * z)) =O[𝓝 (0 : ℂ)] (· ^ 2) := by
  obtain ⟨F, hFa, hF⟩ := hf.exists_eventuallyEq_sum_add_pow_mul 2
  refine (isBigO_mul_cont hFa.continuousAt (isBigO_refl (· ^ 2) _)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hF] with z hz; simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
    smul_eq_mul, iteratedDeriv_zero, iteratedDeriv_one, h0, h1.deriv] at hz; linear_combination -hz
private lemma inv_Gamma_analytic_deriv {a : ℂ} (c : ℂ) (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) :
    AnalyticAt ℂ (fun δ : ℂ ↦ (Gamma (a + c * δ))⁻¹) 0 ∧
    HasDerivAt (fun δ : ℂ ↦ (Gamma (a + c * δ))⁻¹) (-c * digamma a * (Gamma a)⁻¹) 0 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (‖a‖ + 1); have hΓ := Complex.Gamma_ne_zero ha
  have hU : ∀ z ∈ Metric.ball a 1 ∩ ⋂ n ∈ Finset.range m, ({-(n : ℂ)} : Set ℂ)ᶜ,
      ∀ n : ℕ, z ≠ -(n : ℂ) := fun z hz n hzn ↦ by
    by_cases hn : n < m; · exact Set.mem_iInter₂.mp hz.2 n (Finset.mem_range.mpr hn) hzn
    have h2 : ‖z - a‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
    have h3 := norm_sub_norm_le (-(n : ℂ)) a; rw [norm_neg, Complex.norm_natCast, ← hzn] at h3
    linarith [show (m : ℝ) ≤ n by exact_mod_cast Nat.le_of_not_lt hn]
  refine ⟨(DifferentiableOn.analyticOnNhd (fun z hz ↦ ((Complex.differentiableAt_Gamma z
      (hU z hz)).inv (Complex.Gamma_ne_zero (hU z hz))).differentiableWithinAt)
      (Metric.isOpen_ball.inter (isOpen_biInter_finset fun _ _ ↦ isOpen_compl_singleton)) a
      ⟨Metric.mem_ball_self zero_lt_one, Set.mem_iInter₂.mpr fun n _ h ↦ ha n h⟩).comp_of_eq
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (by simp),
    (((Complex.differentiableAt_Gamma a ha).hasDerivAt.inv hΓ).comp_of_eq 0
      (((hasDerivAt_id 0).const_mul c).const_add a) (by simp)).congr_deriv
      (by rw [Complex.digamma_def, logDeriv_apply]; field_simp [hΓ])⟩
private lemma inv_Gamma_neg_natCast_analytic_deriv (m : ℕ) :
    AnalyticAt ℂ (fun δ : ℂ ↦ (Gamma (-(m : ℂ) + δ))⁻¹) 0 ∧
    HasDerivAt (fun δ : ℂ ↦ (Gamma (-(m : ℂ) + δ))⁻¹) ((-1 : ℂ) ^ m * (m.factorial : ℂ)) 0 := by
  have hre : ∀ z ∈ Metric.ball (-(m : ℂ)) (1 / 2), ∀ j : ℕ, 1 - z ≠ -(j : ℂ) := fun z hz j h ↦ by
    have h1 := Complex.re_le_norm (z - -(m : ℂ)); have h2 : (z - -(m : ℂ)).re = z.re + m := by simp
    have hr := congrArg Complex.re h; simp at hr; rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
  have hev : (fun z : ℂ ↦ Gamma (1 - z) * sin (Real.pi * z) / Real.pi) =ᶠ[𝓝 (-(m : ℂ))]
      fun z ↦ (Gamma z)⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds (-(m : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
    exact (inv_Gamma_eq_Gamma_one_sub_mul_sin fun j hj ↦ hre z hz j
      (by rw [hj]; push_cast; ring)).symm
  exact ⟨((DifferentiableOn.analyticOnNhd (fun z hz ↦ ((Complex.differentiableAt_Gamma (1 - z)
      (hre z hz)).comp z (by fun_prop) |>.mul ((Complex.differentiable_sin _).comp z
      (by fun_prop)) |>.div_const _).differentiableWithinAt) Metric.isOpen_ball _
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))).congr hev).comp_of_eq
      (analyticAt_const.add analyticAt_id) (by simp), ((hasDerivAt_inv_Gamma_neg_natCast
      m).comp_of_eq 0 ((hasDerivAt_id 0).const_add _) (by simp)).congr_deriv (by simp)⟩
private lemma mul_inv_Gamma_pole_isBigO_sq {g : ℂ → ℂ} (m : ℕ) (hg : AnalyticAt ℂ g 0) {a : ℂ}
    (ha : g 0 * ((-1 : ℂ) ^ m * (m.factorial : ℂ)) = a) :
    (fun δ : ℂ ↦ g δ * (Gamma (-(m : ℂ) + δ))⁻¹ - a * δ) =O[𝓝 (0 : ℂ)] (· ^ 2) := by
  obtain ⟨hAi, hdi⟩ := inv_Gamma_neg_natCast_analytic_deriv m
  refine bigO_eq (analyticAt_isBigO_sq (hg.mul hAi) 0 a (by simp [Complex.Gamma_neg_nat_eq_zero])
    (by simpa [Complex.Gamma_neg_nat_eq_zero, ha] using hg.differentiableAt.hasDerivAt.mul hdi))
    fun _ ↦ by simp only [Pi.mul_apply]; ring
/-- First-order Taylor expansion of `C * Γ(a + c₁δ)⁻¹ Γ(b + c₂δ)⁻¹ exp(r δ)`. -/
lemma beta_product_isBigO_sq {C a b c₁ c₂ r : ℂ} (ha : ∀ n : ℕ, a ≠ -(n : ℂ))
    (hb : ∀ n : ℕ, b ≠ -(n : ℂ)) : let β₀ := C * (Gamma a)⁻¹ * (Gamma b)⁻¹
    let L := c₁ * digamma a + c₂ * digamma b - r; (fun δ : ℂ ↦ C * (Gamma (a + c₁ * δ))⁻¹ *
      (Gamma (b + c₂ * δ))⁻¹ * exp (r * δ) - β₀ * (1 - L * δ)) =O[𝓝 (0 : ℂ)] (· ^ 2) := by
  intro β₀ L; obtain ⟨hAa, hda⟩ := inv_Gamma_analytic_deriv c₁ ha
  obtain ⟨hAb, hdb⟩ := inv_Gamma_analytic_deriv c₂ hb
  have hde : HasDerivAt (fun δ : ℂ ↦ exp (r * δ)) r 0 := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_exp (r * 0)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_mul r)
  refine bigO_eq (analyticAt_isBigO_sq (((analyticAt_const.mul hAa).mul hAb).mul (by fun_prop))
    β₀ (-β₀ * L) (by simp [β₀]) ((((hda.const_mul C).mul hdb).mul hde).congr_deriv (by
      simp only [Pi.mul_apply, add_zero, mul_zero, exp_zero, β₀, L]; ring)))
    fun _ ↦ by simp only [Pi.mul_apply, β₀, L]; ring
private lemma beta_exp_isBigO_sq {β : ℂ → ℂ} {β₀ L : ℂ} (s c₁ c₂ : ℂ)
    (hβ : (fun δ ↦ β δ - β₀ * (1 - L * δ)) =O[𝓝 0] (· ^ 2)) : let δ := fun t ↦ c₁ * t + c₂ * t ^ 2
    (fun t ↦ β (δ t) * exp (-2 * s * Real.pi * I * δ t) -
      β₀ * (1 - (L + 2 * s * Real.pi * I) * δ t)) =O[𝓝 0] (· ^ 2) := by
  intro δ
  have he : (fun t ↦ exp (-2 * s * Real.pi * I * δ t) - (1 - 2 * s * Real.pi * I * δ t)) =O[𝓝 0]
      (· ^ 2) := bigO_eq (comp_quad_isBigO_pow (c₁ := c₁) (c₂ := c₂)
    (comp_mul_isBigO_pow (c := -2 * s * Real.pi * I) exp_sub_lin_isBigO_sq)) fun _ ↦ by
    dsimp only [δ]; ring
  exact bigO_eq ((isBigO_approx_mul (comp_quad_isBigO_pow (c₁ := c₁) (c₂ := c₂) (f := fun z ↦ β z
    - β₀ * (1 - L * z)) hβ) he (by fun_prop) (by fun_prop)).add ((bigO_mul_pow
    (quad_isBigO_one c₁ c₂) (quad_isBigO_one c₁ c₂)).const_mul_left
    (β₀ * (L * (2 * s * Real.pi * I))))) fun _ ↦ by dsimp only [δ]; ring
private lemma sin_quad_isBigO_cube (a c₁ c₂ : ℂ) : (fun t : ℂ ↦
    sin (a * (c₁ * t + c₂ * t ^ 2)) - a * (c₁ * t + c₂ * t ^ 2)) =O[𝓝 0] (· ^ 3) :=
  comp_quad_isBigO_pow (c₁ := c₁) (c₂ := c₂) (comp_mul_isBigO_pow (c := a) sin_isBigO_cube)
private lemma cos_two_pi_quad_isBigO_pow_four (c₁ c₂ : ℂ) : (fun t : ℂ ↦ cos (2 * Real.pi *
    (c₁ * t + c₂ * t ^ 2)) - (1 - 2 * (Real.pi : ℂ) ^ 2 * (c₁ * t + c₂ * t ^ 2) ^ 2)) =O[𝓝 0]
    (· ^ 4) := bigO_eq (comp_quad_isBigO_pow (c₁ := c₁) (c₂ := c₂)
  (comp_mul_isBigO_pow (c := Real.pi) cos_two_mul_isBigO_pow_four)) fun _ ↦ by congr 2 <;> ring
/-- `O(t ^ 4)` residual bound for aligned lateral Borel quantization. -/
lemma aligned_DW_residual_isBigO {β : ℂ → ℂ} {β₀ L s c₁ c₂ : ℂ}
    (hβ : (fun δ ↦ β δ - β₀ * (1 - L * δ)) =O[𝓝 0] (· ^ 2))
    (hc₁ : 4 * (Real.pi : ℂ) ^ 2 * c₁ ^ 2 = β₀)
    (hc₂ : 8 * (Real.pi : ℂ) ^ 2 * c₁ * c₂ = -β₀ * (L + 2 * s * Real.pi * I) * c₁) :
    (fun t : ℂ ↦ let δ := c₁ * t + c₂ * t ^ 2; 4 * sin (Real.pi * δ) ^ 2 -
      t ^ 2 * β δ * exp (-2 * s * Real.pi * I * δ)) =O[𝓝 (0 : ℂ)] (· ^ 4) := by
  set δ := fun t ↦ c₁ * t + c₂ * t ^ 2
  have hsum : (fun t ↦ sin (Real.pi * δ t) + Real.pi * δ t) =O[𝓝 0] (· ^ 1) := by simpa [δ] using
    (by fun_prop : DifferentiableAt ℂ (fun t ↦ sin (Real.pi * (c₁ * t + c₂ * t ^ 2)) + Real.pi *
      (c₁ * t + c₂ * t ^ 2)) 0).isBigO_sub
  refine bigO_eq ((((bigO_mul_pow (sin_quad_isBigO_cube Real.pi c₁ c₂) hsum).const_mul_left 4).sub
    (bigO_pow_mul (m := 2) (beta_exp_isBigO_sq s c₁ c₂ hβ))).add ((isBigO_refl (· ^ 4)
    (𝓝 0)).const_mul_left (4 * (Real.pi : ℂ) ^ 2 * c₂ ^ 2 + β₀ * (L + 2 * s * Real.pi * I) * c₂)))
    fun t ↦ by dsimp only [δ]; linear_combination -t ^ 2 * hc₁ - t ^ 3 * hc₂
/-- `O(t ^ 4)` residual bound for aligned median-resummed quantization. -/
lemma aligned_Ex_residual_isBigO {β : ℂ → ℂ} {β₀ L c₁ c₂ : ℂ}
    (hβ : (fun δ ↦ β δ - β₀ * (1 - L * δ)) =O[𝓝 0] (· ^ 2)) (hc₁ : 4 * (Real.pi : ℂ) ^ 2 *
    c₁ ^ 2 = β₀) (hc₂ : 8 * (Real.pi : ℂ) ^ 2 * c₁ * c₂ = -β₀ * L * c₁) : (fun t : ℂ ↦ let δ :=
    c₁ * t + c₂ * t ^ 2; 1 - cos (2 * Real.pi * δ) * (1 + t ^ 2 * β δ) ^ ((1 : ℂ) / 2)) =O[𝓝 0]
    (· ^ 4) := by
  set δ := fun t ↦ c₁ * t + c₂ * t ^ 2; set w := fun t ↦ t ^ 2 * β (δ t)
  have hw_lin : (fun t ↦ w t - β₀ * t ^ 2 * (1 - L * δ t)) =O[𝓝 0] (· ^ 4) := bigO_eq
    (bigO_pow_mul (m := 2) (comp_quad_isBigO_pow (c₁ := c₁) (c₂ := c₂) hβ)) fun _ ↦ by
    dsimp only [w]; ring
  have hw2 : w =O[𝓝 0] (· ^ 2) := isBigO_of_sub_mul (fun t ↦ β₀ * (1 - L * δ t)) (by norm_num)
    (by fun_prop) (bigO_eq hw_lin fun _ ↦ by ring)
  have hsq := cpow_half_one_add_isBigO (m := 2) (n := 4) (by norm_num) (by norm_num)
    (w₀ := fun t ↦ β₀ * t ^ 2 * (1 - L * δ t)) (w₁ := fun _ ↦ 0) hw2 hw_lin ((hw2.pow 2).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) (Eventually.of_forall fun _ ↦ by
      dsimp only; ring))
  refine bigO_eq ((isBigO_approx_mul hsq (cos_two_pi_quad_isBigO_pow_four c₁ c₂) (by fun_prop)
    (by fun_prop)).neg_left.add (bigO_mul_congr (fun t ↦ (2 * (Real.pi : ℂ) ^ 2 * c₂ ^ 2 +
      β₀ * L * c₂ / 2) + (Real.pi : ℂ) ^ 2 * (c₁ + c₂ * t) ^ 2 * β₀ * (1 - L * δ t))
    (isBigO_refl _ _) fun _ ↦ rfl)) fun t ↦ by
    dsimp only [w, δ]; linear_combination -(t ^ 2 / 2) * hc₁ - (t ^ 3 / 2) * hc₂
/-- `O(B₀ ^ 3)` residual bound for linear-in-`B₀` lateral Borel quantization. -/
lemma linear_DW_residual_isBigO {β : ℂ → ℂ} {β₀ L θ u s δ₁ δ₂ : ℂ}
    (hβ : (fun δ ↦ β δ - β₀ * (1 - L * δ)) =O[𝓝 0] (· ^ 2)) (hδ₁ : 4 * Real.pi * sin θ * δ₁ =
    β₀ * u) (hδ₂ : 4 * Real.pi * sin θ * δ₂ + 4 * (Real.pi : ℂ) ^ 2 * cos θ * δ₁ ^ 2 = -β₀ * u *
    (L + 2 * s * Real.pi * I) * δ₁) : (fun B₀ : ℂ ↦ let δ := δ₁ * B₀ + δ₂ * B₀ ^ 2
      4 * sin (Real.pi * δ) * sin (θ + Real.pi * δ) - B₀ * β δ * u * exp (-2 * s * Real.pi * I *
      δ)) =O[𝓝 (0 : ℂ)] (· ^ 3) := by
  set δ := fun B₀ ↦ δ₁ * B₀ + δ₂ * B₀ ^ 2
  have hcos : (fun z : ℂ ↦ cos z - 1) =O[𝓝 (0 : ℂ)] (· ^ 2) := bigO_eq (((comp_mul_isBigO_pow
    (c := 1 / 2) cos_two_mul_isBigO_pow_four).trans (pow_isBigO_pow (by norm_num : 2 ≤ 4))).add
    ((isBigO_refl (· ^ 2) (𝓝 0)).const_mul_left (-(1 / 2 : ℂ)))) fun z ↦ by
    rw [show 2 * (1 / 2 * z) = z by ring]; ring
  have hsin_s : (fun B₀ ↦ sin (θ + Real.pi * δ B₀) - (sin θ + Real.pi * cos θ * δ B₀)) =O[𝓝 0]
      (· ^ 2) := bigO_eq (((comp_quad_isBigO_pow (c₁ := δ₁) (c₂ := δ₂) (comp_mul_isBigO_pow
    (c := Real.pi) hcos)).const_mul_left (sin θ)).add (((sin_quad_isBigO_cube Real.pi δ₁ δ₂).trans
    (pow_isBigO_pow (by norm_num : 2 ≤ 3))).const_mul_left (cos θ))) fun _ ↦ by
    dsimp only [δ]; rw [sin_add]; ring
  refine bigO_eq (((bigO_mul_congr (fun B₀ ↦ sin (θ + Real.pi * δ B₀)) (sin_quad_isBigO_cube
    Real.pi δ₁ δ₂) (fun _ ↦ rfl)).const_mul_left 4).add ((bigO_mul_pow (quad_isBigO_one δ₁ δ₂)
    hsin_s).const_mul_left (4 * Real.pi)) |>.sub ((bigO_pow_mul (m := 1) (beta_exp_isBigO_sq s δ₁
    δ₂ hβ)).const_mul_left u) |>.add (bigO_mul_congr (fun B₀ ↦ (8 * (Real.pi : ℂ) ^ 2 * cos θ *
    δ₁ * δ₂ + β₀ * u * (L + 2 * s * Real.pi * I) * δ₂) + (4 * (Real.pi : ℂ) ^ 2 * cos θ * δ₂ ^ 2)
    * B₀) (isBigO_refl _ _) fun _ ↦ rfl)) fun B₀ ↦ by
    dsimp only [δ]; linear_combination -B₀ * hδ₁ - B₀ ^ 2 * hδ₂
private lemma linear_Ex_residual_isBigO {β : ℂ → ℂ} {β₀ L θ δ₁ δ₂ : ℂ}
    (hβ : (fun δ ↦ β δ - β₀ * (1 - L * δ)) =O[𝓝 0] (· ^ 2)) (hδ₁ : -2 * Real.pi * sin θ * δ₁ +
    β₀ * cos θ / 2 = 0) (hδ₂ : -2 * Real.pi * sin θ * δ₂ - 2 * (Real.pi : ℂ) ^ 2 * cos θ * δ₁ ^ 2
    - Real.pi * sin θ * β₀ * δ₁ - cos θ * (β₀ * L * δ₁ / 2 + β₀ ^ 2 / 8) = 0) :
    (fun B₀ : ℂ ↦ let δ := δ₁ * B₀ + δ₂ * B₀ ^ 2; cos (θ + 2 * Real.pi * δ) * (1 + B₀ * β δ) ^
      ((1 : ℂ) / 2) - cos θ) =O[𝓝 (0 : ℂ)] (· ^ 3) := by
  set δ := fun B₀ ↦ δ₁ * B₀ + δ₂ * B₀ ^ 2; set w := fun B₀ ↦ B₀ * β (δ B₀)
  have hcos_s : (fun B₀ ↦ cos (θ + 2 * Real.pi * δ B₀) - (cos θ * (1 - 2 * (Real.pi : ℂ) ^ 2 *
      δ₁ ^ 2 * B₀ ^ 2) - sin θ * (2 * Real.pi * δ B₀))) =O[𝓝 0] (· ^ 3) := bigO_eq
    ((((cos_two_pi_quad_isBigO_pow_four δ₁ δ₂).trans (pow_isBigO_pow (by norm_num))).const_mul_left
      (cos θ)).sub ((sin_quad_isBigO_cube (2 * Real.pi) δ₁ δ₂).const_mul_left (sin θ)) |>.add
      (bigO_mul_congr (fun B₀ ↦ -2 * (Real.pi : ℂ) ^ 2 * cos θ * (2 * δ₁ * δ₂ + δ₂ ^ 2 * B₀))
        (isBigO_refl _ _) fun _ ↦ rfl)) fun _ ↦ by dsimp only [δ]; rw [cos_add]; ring
  have hw_lin : (fun B₀ ↦ w B₀ - B₀ * β₀ * (1 - L * δ B₀)) =O[𝓝 0] (· ^ 3) := bigO_eq
    (bigO_pow_mul (m := 1) (comp_quad_isBigO_pow (c₁ := δ₁) (c₂ := δ₂) hβ)) fun _ ↦ by
    dsimp only [w]; ring
  have hw1 : w =O[𝓝 0] (· ^ 1) := isBigO_of_sub_mul (fun t ↦ β₀ * (1 - L * δ t)) (by norm_num)
    (by fun_prop) (bigO_eq hw_lin fun _ ↦ by ring)
  have hwsq : (fun B₀ ↦ w B₀ ^ 2 - (β₀ * B₀) ^ 2) =O[𝓝 0] (· ^ 3) := bigO_eq (bigO_mul_pow
    (isBigO_of_sub_mul (f := fun B₀ ↦ w B₀ - β₀ * B₀) (fun B₀ ↦ -β₀ * L * (δ₁ + δ₂ * B₀))
      (by norm_num) (by fun_prop) (bigO_eq hw_lin fun _ ↦ by dsimp only [δ]; ring))
    (hw1.add ((isBigO_refl (· ^ 1) (𝓝 0)).const_mul_left β₀))) fun _ ↦ by simp only [pow_one]; ring
  have hsq : (fun B₀ ↦ (1 + w B₀) ^ ((1 : ℂ) / 2) - (1 + β₀ / 2 * B₀ - (β₀ * L * δ₁ / 2 +
      β₀ ^ 2 / 8) * B₀ ^ 2)) =O[𝓝 0] (· ^ 3) := bigO_eq ((cpow_half_one_add_isBigO (m := 1)
    (n := 3) (by norm_num) (by norm_num) (w₀ := fun B₀ ↦ B₀ * β₀ * (1 - L * δ B₀))
    (w₁ := fun B₀ ↦ β₀ * B₀) hw1 hw_lin hwsq).add ((isBigO_refl (· ^ 3) (𝓝 0)).const_mul_left
    (-(β₀ * L * δ₂ / 2)))) fun _ ↦ by dsimp only [δ]; ring
  refine bigO_eq ((isBigO_approx_mul hsq hcos_s (by fun_prop) (by fun_prop)).add (bigO_mul_congr
    (fun B₀ ↦ ((-2 * Real.pi * sin θ * δ₁) * (-(β₀ * L * δ₁ / 2 + β₀ ^ 2 / 8)) + (-2 * Real.pi *
      sin θ * δ₂ - 2 * (Real.pi : ℂ) ^ 2 * cos θ * δ₁ ^ 2) * (β₀ / 2)) + (-2 * Real.pi * sin θ *
      δ₂ - 2 * (Real.pi : ℂ) ^ 2 * cos θ * δ₁ ^ 2) * (-(β₀ * L * δ₁ / 2 + β₀ ^ 2 / 8)) * B₀)
    (isBigO_refl _ _) fun _ ↦ rfl)) fun B₀ ↦ by
    dsimp only [w, δ]; linear_combination -B₀ * hδ₁ - B₀ ^ 2 * hδ₂
/-- Converting a complex `O(t ^ 4)` bound at `t = √B₀` to real `O(B₀ ^ (3 / 2))`. -/
lemma real_rpow_shift (G : ℂ → ℂ → ℂ) {E₀ : ℂ} {δ : ℂ → ℂ}
    (h : (fun t : ℂ ↦ G (E₀ + δ t) (t ^ 2)) =O[𝓝 (0 : ℂ)] (· ^ 4)) :
    (fun B₀ : ℝ ↦ G (E₀ + δ (Real.sqrt B₀)) B₀) =O[𝓝[>] (0 : ℝ)] fun B₀ : ℝ ↦ B₀ ^ (3 / 2 : ℝ) :=
  (((h.comp_tendsto (by simpa [Function.comp_def] using ((Complex.continuous_ofReal.comp
    Real.continuous_sqrt).tendsto 0).mono_left nhdsWithin_le_nhds)).trans (IsBigO.of_bound 1 <| by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
        zero_lt_one)] with B₀ (hB : 0 < B₀) hlt
      simp only [Function.comp_apply, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.rpow_pos_of_pos hB _), one_mul]
      rw [show Real.sqrt B₀ ^ 4 = B₀ ^ (2 : ℝ) by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hB.le, Real.rpow_two]]
      exact Real.rpow_le_rpow_of_exponent_ge hB
        (abs_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hlt)).2.le (by norm_num))
    ).congr' (by
      filter_upwards [self_mem_nhdsWithin] with B₀ (hB : 0 < B₀); simp only [Function.comp_apply]
      rw [show ((Real.sqrt B₀ : ℂ)) ^ 2 = B₀ by exact_mod_cast Real.sq_sqrt hB.le])
    EventuallyEq.rfl)
private lemma ne_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := fun hm ↦ by
  have hr := congrArg Complex.re hm; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) m]
/-- `1 + (k : ℂ)` is never a negative integer pole of `Gamma`. -/
lemma one_add_nat_ne_neg_nat (k m : ℕ) : 1 + (k : ℂ) ≠ -(m : ℂ) := ne_neg_nat_of_re_pos
  (by simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]; positivity) m
private lemma dwBbarLeading_mul (E p ℏ B : ℂ) :
    dwBbarLeading E p ℏ B = B * dwBbarLeading E p ℏ 1 := by simp; ring
private lemma dw_beta_isBigO_sq {k : ℕ} {p ℏ : ℂ} (hℏ : ℏ ≠ 0)
    (hp : ∀ m : ℕ, 1 + (k : ℂ) - p ≠ -(m : ℂ)) :
    let β₀ := 4 * Real.pi / (ℏ * Gamma (1 + k) * Gamma (1 + k - p)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p)
    (fun δ ↦ dwBbarLeading (dwHarmonicEnergy true k p + δ) p ℏ 1 -
      β₀ * (1 - 2 * dwPolygammaPhi 0 k p ℏ * δ)) =O[𝓝 0] (· ^ 2) := by
  intro β₀; have hℏ2 : ℏ / 2 ≠ 0 := div_ne_zero hℏ two_ne_zero
  refine bigO_eq (beta_product_isBigO_sq (C := 2 * Real.pi * (ℏ / 2) ^ (-2 * dwHarmonicEnergy true
    k p)) (a := 1 + k) (b := 1 + k - p) (c₁ := 1) (c₂ := 1) (r := -2 * log (ℏ / 2))
    (one_add_nat_ne_neg_nat k) hp) fun δ ↦ ?_
  have hC : 2 * Real.pi * (ℏ / 2) ^ (-2 * dwHarmonicEnergy true k p) * (Gamma (1 + k))⁻¹ *
      (Gamma (1 + k - p))⁻¹ = β₀ := by
    simp only [dwHarmonicEnergy_apply, ↓reduceIte, β₀]
    rw [show -2 * ((k : ℂ) + (1 + -p) / 2) = (-1 : ℂ) + (-2 * (k : ℂ) + p) by ring,
      cpow_add _ _ hℏ2, cpow_neg_one, inv_div]; ring
  rw [hC, show 1 * digamma (1 + k) + 1 * digamma (1 + k - p) - -2 * log (ℏ / 2) =
      2 * dwPolygammaPhi 0 k p ℏ by simp [dwPolygammaPhi_apply]; ring, dwBbarLeading_apply,
    dwHarmonicEnergy_apply, mul_one]; simp only [↓reduceIte]
  rw [show -2 * ((k : ℂ) + (1 + -p) / 2 + δ) = -2 * ((k : ℂ) + (1 + -p) / 2) + (-2) * δ by ring,
    cpow_shift_exp hℏ2, show (k : ℂ) + (1 + -p) / 2 + δ + (1 + p) / 2 = 1 + k + 1 * δ by ring,
    show (k : ℂ) + (1 + -p) / 2 + δ + (1 - p) / 2 = 1 + k - p + 1 * δ by ring]; ring
/-- Algebraic NLO cancellation identity for unaligned lateral Borel shifts. -/
lemma dw_unaligned_cancel_coeff {β₀ u θ Ψ δ₁ δ₂ : ℂ} (hsin : sin θ ≠ 0)
    (hδ₁ : 4 * Real.pi * sin θ * δ₁ = β₀ * u) (hδ₂ : δ₂ = -δ₁ ^ 2 * (Ψ + Real.pi * cos θ / sin θ)) :
    4 * Real.pi * sin θ * δ₂ + 4 * (Real.pi : ℂ) ^ 2 * cos θ * δ₁ ^ 2 = -β₀ * u * Ψ * δ₁ := by
  rw [show -β₀ * u = -(4 * Real.pi * sin θ * δ₁) by linear_combination hδ₁, hδ₂]
  field_simp [hsin]; ring
/-- `O(B₀ ^ 3)` residual bound for unaligned median-resummed quantization. -/
lemma ex_unaligned_residual_isBigO {β : ℂ → ℂ} {β₀ L θ : ℂ} (c_f A δ₁ δ₂ : ℂ)
    {f : ℂ → ℂ} (hβ : (fun δ ↦ β δ - β₀ * (1 - L * δ)) =O[𝓝 0] (· ^ 2)) (hsin : sin θ ≠ 0)
    (hβA : β₀ = 4 * Real.pi * sin θ * A) (hδ₁eq : δ₁ = A * cos θ)
    (hδ₂eq : cos θ ≠ 0 → δ₂ = -δ₁ ^ 2 * (L + 3 * Real.pi * sin θ / cos θ + Real.pi * cos θ / sin θ))
    (hδ₂0 : cos θ = 0 → δ₂ = 0)
    (he : ∀ B₀ : ℂ, c_f * (cos (θ + 2 * Real.pi * (δ₁ * B₀ + δ₂ * B₀ ^ 2)) *
      (1 + B₀ * β (δ₁ * B₀ + δ₂ * B₀ ^ 2)) ^ ((1 : ℂ) / 2) - cos θ) = f B₀) :
    f =O[𝓝 (0 : ℂ)] (· ^ 3) := by
  have hδ₁ : -2 * Real.pi * sin θ * δ₁ + β₀ * cos θ / 2 = 0 := by rw [hβA, hδ₁eq]; ring
  have hδ₂ : -2 * Real.pi * sin θ * δ₂ - 2 * (Real.pi : ℂ) ^ 2 * cos θ * δ₁ ^ 2 -
      Real.pi * sin θ * β₀ * δ₁ - cos θ * (β₀ * L * δ₁ / 2 + β₀ ^ 2 / 8) = 0 := by
    by_cases hcos : cos θ = 0
    · rw [hδ₁eq, hδ₂0 hcos, hcos]; ring
    · have hβ' : β₀ = 4 * Real.pi * (sin θ / cos θ) * δ₁ := by
        field_simp [hcos]; linear_combination 2 * hδ₁
      rw [hβ', hδ₂eq hcos]; field_simp [hsin, hcos]; ring
  exact bigO_const_congr c_f (linear_Ex_residual_isBigO hβ hδ₁ hδ₂) he

end AnalyticResiduals


/-! ### Double-well spectral transseries and bion contribution -/

section DoubleWellTransseries
open Complex (sin cos exp I Gamma digamma log cot tan cpow_add cpow_neg_one cpow_intCast)

/-- Leading-order double-well instanton shift in terms of `t = √B₀` and parity `P ∈ {-1, 1}`. -/
def dwShiftSqrtLO (P : ℂ) (k : ℕ) (p ℏ t : ℂ) : ℂ :=
  P * t * (1 / (Real.pi * ℏ * Complex.Gamma (1 + k) * Complex.Gamma (1 + k - p))) ^
    ((1 : ℂ) / 2) * (ℏ / 2) ^ (-(k : ℂ) + p / 2)

/-- Double-well quantized (`p ∈ ℤ`) lateral Borel shift expansion through NLO in `t = √B₀`. -/
def dwShiftBorelInt (sign : Bool) (P : ℂ) (k : ℕ) (p ℏ t : ℂ) : ℂ :=
  dwShiftSqrtLO P k p ℏ t -
    t ^ 2 / (Real.pi * ℏ * Complex.Gamma (1 + k) * Complex.Gamma (1 + k - p)) *
      (ℏ / 2) ^ (-2 * (k : ℂ) + p) * dwPolygammaPhi (if sign then 1 else -1) k p ℏ

/-- Double-well quantized (`p ∈ ℤ`) median-resummed shift expansion through NLO in `t = √B₀`. -/
def dwShiftExInt (P : ℂ) (k : ℕ) (p ℏ t : ℂ) : ℂ :=
  dwShiftSqrtLO P k p ℏ t -
    t ^ 2 / (Real.pi * ℏ * Complex.Gamma (1 + k) * Complex.Gamma (1 + k - p)) *
      (ℏ / 2) ^ (-2 * (k : ℂ) + p) * dwPolygammaPhi 0 k p ℏ

private lemma dw_nonpole {k : ℕ} {p : ℤ} (hkp : p ≤ k) (m : ℕ) : 1 + (k : ℂ) - p ≠ -(m : ℂ) :=
  ne_neg_nat_of_re_pos (by simp; linarith [show (p : ℝ) ≤ k by exact_mod_cast hkp]) m
private lemma dw_shiftInt_hc1 {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ) (p : ℤ) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    4 * (Real.pi : ℂ) ^ 2 * (dwShiftSqrtLO P k p ℏ 1) ^ 2 = 4 * Real.pi /
      (ℏ * Gamma (1 + k) * Gamma (1 + k - p)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p) := by
  rw [show dwShiftSqrtLO P k p ℏ 1 = P * (1 / (Real.pi * (ℏ * Gamma (1 + k) * Gamma (1 + k - p)))) ^
    ((1 : ℂ) / 2) * (ℏ / 2) ^ (-(k : ℂ) + p / 2) * 1 by simp [dwShiftSqrtLO, mul_assoc]]
  exact hc1_of_sqrt hP (by rw [one_pow, mul_one, cpow_two_mul_sq (div_ne_zero hℏ two_ne_zero),
    show 2 * (-(k : ℂ) + p / 2) = -2 * (k : ℂ) + p by ring])
private lemma dw_dw_trig_int (sign : Bool) (k : ℕ) (p : ℤ) (δ B : ℂ) : let s : ℂ := if sign then 1
    else -1; dwFredholmDW sign p (dwAbarLeading (dwHarmonicEnergy true k p + δ)) B = exp
    (-Real.pi * I * p) * (-1 : ℂ) ^ p * (4 * sin (Real.pi * δ) ^ 2 - B * exp (-2 * s * Real.pi *
    I * δ)) := by
  have hsin : sin (Real.pi * (δ - p)) = (-1 : ℂ) ^ p * sin (Real.pi * δ) := by
    rw [show Real.pi * (δ - p) = Real.pi * ((-p : ℤ) + δ) by push_cast; ring, csin_pi_add_int,
      zpow_neg, ← inv_zpow]; norm_num
  have hexp : exp ((if sign then (1 : ℂ) else -1) * Real.pi * I * (p - 2 * δ)) = (-1 : ℂ) ^ p *
      exp (-2 * (if sign then (1 : ℂ) else -1) * Real.pi * I * δ) := by
    rw [show p - 2 * δ = (p : ℂ) + -2 * δ by ring, cexp_s_pi_I_add_int (by cases sign <;> simp)]
    ring_nf
  rw [dwFredholmDW_trig_eq, hsin, hexp]; ring

/-- Double-well quantized lateral Borel quantization residual at `B₀ = t ^ 2` is `O(t ^ 4)`. -/
theorem dwFredholmDW_shiftInt_isBigO (sign : Bool) {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ) (p : ℤ)
    (hkp : p ≤ k) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun t : ℂ ↦
      let E := dwHarmonicEnergy true k p + dwShiftBorelInt sign P k p ℏ t
      dwFredholmDW sign p (dwAbarLeading E) (dwBbarLeading E p ℏ (t ^ 2))) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ t ^ 4 := by
  set s : ℂ := if sign then 1 else -1; set c₁ := dwShiftSqrtLO P k p ℏ 1
  set b := 1 / (ℏ * Gamma (1 + k) * Gamma (1 + k - p)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p)
  set c₂ := -(b / (2 * Real.pi) * (2 * dwPolygammaPhi (if sign then 1 else -1) k p ℏ))
  refine bigO_const_congr (exp (-Real.pi * I * p) * (-1 : ℂ) ^ p) (aligned_DW_residual_isBigO
    (dw_beta_isBigO_sq hℏ (dw_nonpole hkp)) (by simpa [b] using dw_shiftInt_hc1 hP k p hℏ) (by
      rw [show 2 * dwPolygammaPhi 0 k p ℏ + 2 * s * Real.pi * I = 2 * dwPolygammaPhi (if sign
        then 1 else -1) k p ℏ by cases sign <;> simp [s, dwPolygammaPhi_apply] <;> ring,
        show 4 * Real.pi / (ℏ * Gamma (1 + k) * Gamma (1 + k - p)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p) =
        4 * Real.pi * b by dsimp only [b]; ring]; exact aligned_hc2 b c₁ _)) fun t ↦ ?_
  rw [show dwShiftBorelInt sign P k p ℏ t = c₁ * t + c₂ * t ^ 2 by
      simp [dwShiftBorelInt, dwShiftSqrtLO, c₁, c₂, b]; field_simp [pi_ne_zero_c]; ring,
    dw_dw_trig_int, dwBbarLeading_mul (B := t ^ 2)]

/-- Real `O(B₀ ^ (3 / 2))` specialization of `dwFredholmDW_shiftInt_isBigO` for `B₀ → 0⁺`. -/
theorem dwFredholmDW_shiftInt_real_isBigO (sign : Bool) {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ) (p : ℤ)
    (hkp : p ≤ k) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℝ ↦
      let E := dwHarmonicEnergy true k p + dwShiftBorelInt sign P k p ℏ (Real.sqrt B₀)
      dwFredholmDW sign p (dwAbarLeading E) (dwBbarLeading E p ℏ B₀)) =O[𝓝[>] (0 : ℝ)]
      fun B₀ : ℝ ↦ B₀ ^ (3 / 2 : ℝ) :=
  real_rpow_shift (fun E B ↦ dwFredholmDW sign p (dwAbarLeading E) (dwBbarLeading E p ℏ B))
    (dwFredholmDW_shiftInt_isBigO sign hP k p hkp hℏ)

/-- Double-well quantized median-resummed quantization residual at `B₀ = t ^ 2` is `O(t ^ 4)`. -/
theorem dwFredholmEx_shiftInt_isBigO {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ) (p : ℤ) (hkp : p ≤ k)
    {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun t : ℂ ↦
      let E := dwHarmonicEnergy true k p + dwShiftExInt P k p ℏ t
      dwFredholmEx p (dwAbarLeading E) (dwBbarLeading E p ℏ (t ^ 2))) =O[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ t ^ 4 := by
  set c₁ := dwShiftSqrtLO P k p ℏ 1; set c₂ := -(1 / (ℏ * Gamma (1 + k) * Gamma (1 + k - p)) *
    (ℏ / 2) ^ (-2 * (k : ℂ) + p) / (2 * Real.pi) * (2 * dwPolygammaPhi 0 k p ℏ))
  refine bigO_const_congr (2 * exp (-Real.pi * I * p) * (-1 : ℂ) ^ p) (aligned_Ex_residual_isBigO
    (dw_beta_isBigO_sq hℏ (dw_nonpole hkp)) (by simpa using dw_shiftInt_hc1 hP k p hℏ) (by
      rw [show 4 * Real.pi / (ℏ * Gamma (1 + k) * Gamma (1 + k - p)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p)
        = 4 * Real.pi * (1 / (ℏ * Gamma (1 + k) * Gamma (1 + k - p)) * (ℏ / 2) ^ (-2 * (k : ℂ) +
        p)) by ring]; exact aligned_hc2 _ c₁ _)) fun t ↦ ?_
  set δ := c₁ * t + c₂ * t ^ 2
  have hcos2 : cos (Real.pi * (2 * δ - p)) = (-1 : ℂ) ^ p * cos (2 * Real.pi * δ) := by
    rw [show Real.pi * (2 * δ - p) = 2 * Real.pi * δ + ((-p : ℤ) : ℂ) * Real.pi by push_cast; ring,
      ccos_add_int_pi, zpow_neg, ← inv_zpow]; norm_num
  rw [show dwShiftExInt P k p ℏ t = δ by
      simp [dwShiftExInt, dwShiftSqrtLO, δ, c₁, c₂]; field_simp [pi_ne_zero_c]; ring,
    dwFredholmEx_trig_eq, dwBbarLeading_mul (B := t ^ 2),
    show cos (Real.pi * (p : ℂ)) = (-1 : ℂ) ^ p by rw [mul_comm]; exact ccos_int_pi p, hcos2]; ring

/-- Real `O(B₀ ^ (3 / 2))` specialization of `dwFredholmEx_shiftInt_isBigO` for `B₀ → 0⁺`. -/
theorem dwFredholmEx_shiftInt_real_isBigO {P : ℂ} (hP : P ^ 2 = 1) (k : ℕ) (p : ℤ) (hkp : p ≤ k)
    {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℝ ↦
      let E := dwHarmonicEnergy true k p + dwShiftExInt P k p ℏ (Real.sqrt B₀)
      dwFredholmEx p (dwAbarLeading E) (dwBbarLeading E p ℏ B₀)) =O[𝓝[>] (0 : ℝ)]
      fun B₀ : ℝ ↦ B₀ ^ (3 / 2 : ℝ) :=
  real_rpow_shift (fun E B ↦ dwFredholmEx p (dwAbarLeading E) (dwBbarLeading E p ℏ B))
    (dwFredholmEx_shiftInt_isBigO hP k p hkp hℏ)

/-- Double-well bion energy shift `ΔE_{p, k}` for `0 ≤ k < p` with bion factor `B₀`. -/
def dwBionShift (k : ℕ) (p : ℤ) (ℏ B₀ : ℂ) : ℂ :=
  -(1 / (2 * Real.pi * Complex.Gamma (1 + k))) * (ℏ / 2) ^ ((p : ℂ) - 2 * k - 1) *
    Complex.Gamma ((p : ℂ) - k) * Complex.exp (Complex.I * Real.pi * ((p : ℂ) - k)) * B₀

/-- For `k < p`, the `p' → p` limit of the quantized NLO polygamma term equals
`(1 / 2) * dwBionShift`, exhibiting the exact factor-of-2 relation to the bion shift. -/
theorem dwBionShift_eq_of_tendsto_nlo {k : ℕ} {p : ℤ} (hkp : (k : ℤ) < p) {ℏ : ℂ} (hℏ : ℏ ≠ 0)
    (B₀ : ℂ) :
    Tendsto
      (fun p' : ℂ ↦
        -(B₀ / (Real.pi * ℏ * Complex.Gamma (1 + k) * Complex.Gamma (1 + k - p'))) *
          (ℏ / 2) ^ (-2 * (k : ℂ) + p') * dwPolygammaPhi 0 k p' ℏ)
      (𝓝[≠] (p : ℂ)) (𝓝 ((1 / 2 : ℂ) * dwBionShift k p ℏ B₀)) := by
  obtain ⟨m, _⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p - 1 - k)
  have hm : 1 + (k : ℂ) - p = -(m : ℂ) := by exact_mod_cast (by omega : 1 + (k : ℤ) - p = -m)
  have hpk : (p : ℂ) - k = (m + 1 : ℕ) := by exact_mod_cast (by omega : p - (k : ℤ) = ↑(m + 1))
  have hshift : Tendsto (fun p' : ℂ ↦ 1 + (k : ℂ) - p') (𝓝[≠] (p : ℂ)) (𝓝[≠] (-(m : ℂ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [hm] using (by fun_prop : ContinuousAt
      (fun p' : ℂ ↦ 1 + (k : ℂ) - p') p).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun p' hp' h ↦ hp' <| by
        rw [Set.mem_singleton_iff] at h ⊢; linear_combination hm - h⟩
  have hinv := (hasDerivAt_inv_Gamma_neg_natCast m).continuousAt.tendsto.comp
    (hshift.mono_right nhdsWithin_le_nhds); rw [Complex.Gamma_neg_nat_eq_zero, inv_zero] at hinv
  have hpow : Tendsto (fun p' : ℂ ↦ (ℏ / 2) ^ (-2 * (k : ℂ) + p')) (𝓝[≠] (p : ℂ))
      (𝓝 ((ℏ / 2) ^ (-2 * (k : ℂ) + p))) := ((by fun_prop : ContinuousAt (fun p' : ℂ ↦
    -2 * (k : ℂ) + p') p).const_cpow (Or.inl (div_ne_zero hℏ two_ne_zero))).tendsto.mono_left
    nhdsWithin_le_nhds
  have hΦ : Tendsto (fun p' ↦ dwPolygammaPhi 0 k p' ℏ / Gamma (1 + (k : ℂ) - p')) (𝓝[≠] (p : ℂ))
      (𝓝 (((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ)) / 2)) := by
    simpa using ((((tendsto_digamma_div_Gamma_neg_natCast m).comp hshift).div_const 2).add
      ((tendsto_const_nhds (x := digamma (1 + k) / 2 + log (ℏ / 2))).mul hinv)).congr
      fun _ ↦ by simp only [Function.comp_apply]; ring
  have hlim := ((tendsto_const_nhds (x := -(B₀ / (Real.pi * ℏ * Gamma (1 + k))))).mul hpow).mul hΦ
  rw [show -(B₀ / (Real.pi * ℏ * Gamma (1 + k))) * (ℏ / 2) ^ (-2 * (k : ℂ) + p) *
      (((-1 : ℂ) ^ (m + 1) * (m.factorial : ℂ)) / 2) = (1 / 2 : ℂ) * dwBionShift k p ℏ B₀ by
    rw [dwBionShift, hpk, Nat.cast_add, Nat.cast_one, Complex.Gamma_nat_eq_factorial,
      show I * Real.pi * ((m : ℂ) + 1) = Real.pi * I * ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      cexp_pi_I_int, zpow_natCast, (show (ℏ / 2) ^ ((p : ℂ) - 2 * k - 1) = (ℏ / 2) ^ (-2 * (k : ℂ)
        + p) / (ℏ / 2) by rw [show (p : ℂ) - 2 * k - 1 = (-1 : ℂ) + (-2 * (k : ℂ) + p) by ring,
        cpow_add _ _ (div_ne_zero hℏ two_ne_zero), cpow_neg_one]; ring)]
    field_simp [hℏ]] at hlim; exact hlim.congr fun _ ↦ by ring

/-- For `k < p`, `dwBionShift` is the exact nonzero `O(B₀)` quadratic root of `dwFredholmDW`,
leaving an `O(B₀ ^ 3)` residual. -/
theorem dwBionShift_quadratic_root_isBigO (sign : Bool) {k : ℕ} {p : ℤ} (hkp : (k : ℤ) < p)
    {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℂ ↦
      let E := dwHarmonicEnergy true k p + dwBionShift k p ℏ B₀
      dwFredholmDW sign p (dwAbarLeading E) (dwBbarLeading E p ℏ B₀)) =O[𝓝 (0 : ℂ)]
      fun B₀ : ℂ ↦ B₀ ^ 3 := by
  obtain ⟨m, _⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p - 1 - k)
  have hm : 1 + (k : ℂ) - p = -(m : ℂ) := by exact_mod_cast (by omega : 1 + (k : ℤ) - p = -m)
  have hpk : (p : ℂ) - k = (m + 1 : ℕ) := by exact_mod_cast (by omega : p - (k : ℤ) = ↑(m + 1))
  set δ₁ := dwBionShift k p ℏ 1; set s : ℂ := if sign then 1 else -1
  set β : ℂ → ℂ := fun δ ↦ dwBbarLeading (dwHarmonicEnergy true k p + δ) p ℏ 1
  have hβ_deriv : (fun δ ↦ β δ - (4 * (Real.pi : ℂ) ^ 2 * δ₁) * δ) =O[𝓝 0] (· ^ 2) := by
    have hℏ2 : ℏ / 2 ≠ 0 := div_ne_zero hℏ two_ne_zero
    set g : ℂ → ℂ := fun δ ↦ 2 * Real.pi * (Gamma (1 + k + δ))⁻¹ *
      ((ℏ / 2) ^ (-2 * dwHarmonicEnergy true k p) * exp (-2 * log (ℏ / 2) * δ))
    have hg : AnalyticAt ℂ g 0 := (analyticAt_const.mul (by simpa only [one_mul] using
      (inv_Gamma_analytic_deriv 1 (one_add_nat_ne_neg_nat k)).1)).mul (by fun_prop)
    have hge (δ : ℂ) : g δ * (Gamma (-(m : ℂ) + δ))⁻¹ = β δ := by
      simp only [g, β, dwBbarLeading_apply, mul_one]
      rw [show -2 * (dwHarmonicEnergy true k p + δ) = -2 * dwHarmonicEnergy true k p + (-2) * δ by
        ring, cpow_shift_exp hℏ2, show dwHarmonicEnergy true k p + δ + (1 + p) / 2 = 1 + k + δ by
        simp; ring, show dwHarmonicEnergy true k p + δ + (1 - p) / 2 = -(m : ℂ) + δ by
        simp; linear_combination hm]; ring
    refine bigO_eq (mul_inv_Gamma_pole_isBigO_sq m hg (a := 4 * (Real.pi : ℂ) ^ 2 * δ₁) ?_)
      fun δ ↦ by simp only [hge]
    simp only [g, add_zero, mul_zero, Complex.exp_zero, mul_one, δ₁, dwBionShift, hpk, Nat.cast_add,
      Nat.cast_one, Complex.Gamma_nat_eq_factorial, show -2 * dwHarmonicEnergy true k p = (p : ℂ) -
      2 * k - 1 by simp; ring]
    rw [show I * Real.pi * ((m : ℂ) + 1) = Real.pi * I * ((m + 1 : ℤ) : ℂ) by push_cast; ring,
      cexp_pi_I_int, zpow_add₀ (by norm_num), zpow_one, zpow_natCast]
    field_simp [pi_ne_zero_c]; ring
  have hβt : (fun B₀ : ℂ ↦ β (δ₁ * B₀) - 4 * (Real.pi : ℂ) ^ 2 * δ₁ ^ 2 * B₀) =O[𝓝 0] (· ^ 2) :=
    bigO_eq (comp_mul_isBigO_pow (c := δ₁) hβ_deriv) fun _ ↦ by ring
  have hexp1 : (fun B₀ : ℂ ↦ exp (-2 * s * Real.pi * I * (δ₁ * B₀)) - 1) =O[𝓝 0] (· ^ 1) := by
    simpa using (by fun_prop : DifferentiableAt ℂ (fun B₀ : ℂ ↦ exp (-2 * s * Real.pi * I *
      (δ₁ * B₀))) 0).isBigO_sub
  have hβ1 : (fun B₀ : ℂ ↦ β (δ₁ * B₀)) =O[𝓝 0] (· ^ 1) := isBigO_of_sub_mul
    (fun _ ↦ 4 * (Real.pi : ℂ) ^ 2 * δ₁ ^ 2) (by norm_num : 1 ≤ 2) continuousAt_const (by simpa
      using hβt)
  have hB : (fun B₀ : ℂ ↦ B₀ * β (δ₁ * B₀) * exp (-2 * s * Real.pi * I * (δ₁ * B₀)) - 4 *
      (Real.pi : ℂ) ^ 2 * δ₁ ^ 2 * B₀ ^ 2) =O[𝓝 0] (· ^ 3) := bigO_eq ((bigO_pow_mul (m := 1)
    hβt).add (bigO_pow_mul (m := 1) ((hβ1.mul hexp1).congr' EventuallyEq.rfl (Eventually.of_forall
    fun _ ↦ by ring)))) fun _ ↦ by ring
  have hsin : (fun B₀ : ℂ ↦ 4 * sin (Real.pi * (δ₁ * B₀)) ^ 2 - 4 * (Real.pi : ℂ) ^ 2 * δ₁ ^ 2 *
      B₀ ^ 2) =O[𝓝 0] (· ^ 3) := ((bigO_mul_congr (fun B₀ ↦ sin (Real.pi * (δ₁ * B₀)) + Real.pi *
    (δ₁ * B₀)) (bigO_eq (f' := fun B₀ ↦ sin (Real.pi * (δ₁ * B₀)) - Real.pi * (δ₁ * B₀))
      (comp_mul_isBigO_pow (c := Real.pi * δ₁) sin_isBigO_cube)
    fun _ ↦ by simp only [mul_assoc]) fun _ ↦ rfl).const_mul_left 4).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  refine bigO_const_congr (exp (-Real.pi * I * p) * (-1 : ℂ) ^ p) (hsin.sub hB) fun B₀ ↦ ?_
  rw [show dwBionShift k p ℏ B₀ = δ₁ * B₀ by simp [δ₁, dwBionShift], dw_dw_trig_int,
    dwBbarLeading_mul (B := B₀)]; dsimp only [β, s]; ring

/-- Positivity of the double-well bion ground-state shift at the SUSY point `p = 1, k = 0`. -/
theorem dwBionShift_susy_pos {ℏ B₀ : ℝ} (hB₀ : 0 < B₀) :
    dwBionShift 0 1 ℏ B₀ = ((B₀ / (2 * Real.pi) : ℝ) : ℂ) ∧ 0 < B₀ / (2 * Real.pi) :=
  ⟨by simp [dwBionShift, mul_comm Complex.I (Real.pi : ℂ)]; ring, by positivity⟩

/-- Sign alternation of the double-well bion shift with both `p` and `k`. -/
theorem dwBionShift_sign_alternation {k : ℕ} {p : ℤ} (hkp : (k : ℤ) < p) (ℏ B₀ : ℝ) :
    dwBionShift k p ℏ B₀ =
      ((-((-1 : ℝ) ^ (p - k)) * ((p - 1 - k).toNat.factorial : ℝ) /
        (2 * Real.pi * (k.factorial : ℝ)) * (ℏ / 2) ^ (p - 2 * (k : ℤ) - 1) * B₀ : ℝ) : ℂ) := by
  obtain ⟨m, _⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p - 1 - k)
  rw [dwBionShift, (show exp (I * Real.pi * ((p : ℂ) - k)) = (-1 : ℂ) ^ (p - k) by rw [show I *
      Real.pi * ((p : ℂ) - k) = Real.pi * I * ((p - k : ℤ) : ℂ) by push_cast; ring, cexp_pi_I_int]),
    show (p : ℂ) - k = (m + 1 : ℕ) by exact_mod_cast (by omega : p - (k : ℤ) = ↑(m + 1)),
    Nat.cast_add, Nat.cast_one, Complex.Gamma_nat_eq_factorial, show Gamma (1 + (k : ℂ)) =
      (k.factorial : ℂ) by rw [add_comm, Complex.Gamma_nat_eq_factorial],
    (show ((ℏ : ℂ) / 2) ^ ((p : ℂ) - 2 * k - 1) = (((ℏ / 2 : ℝ) ^ (p - 2 * (k : ℤ) - 1) : ℝ) : ℂ)
      by rw [show (p : ℂ) - 2 * k - 1 = ((p - 2 * (k : ℤ) - 1 : ℤ) : ℂ) by push_cast; ring,
        cpow_intCast]; push_cast; rfl),
    show (p - 1 - k).toNat = m by omega]; push_cast; ring

/-- Corrected double-well unquantized (`p ∉ ℤ`) lateral Borel shift through `O(B₀ ^ 2)`. -/
def dwShiftBorelNonInt (sign : Bool) (k : ℕ) (p ℏ B₀ : ℂ) : ℂ :=
  let s : ℂ := if sign then 1 else -1
  let δ₁ := (-1 : ℂ) ^ (1 + k) * Complex.exp (s * Real.pi * Complex.I * p) *
    Complex.Gamma (p - k) / (Real.pi * ℏ * Complex.Gamma (1 + k)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p)
  δ₁ * B₀ + (-2 * dwPolygammaPhi (if sign then 1 else -1) k p ℏ +
    Real.pi * Complex.cot (Real.pi * p)) * δ₁ ^ 2 * B₀ ^ 2

/-- Corrected double-well unquantized (`p ∉ ℤ`) median-resummed shift through `O(B₀ ^ 2)`. -/
def dwShiftExNonInt (k : ℕ) (p ℏ B₀ : ℂ) : ℂ :=
  let δ₁ := (-1 : ℂ) ^ (1 + k) * Complex.Gamma (p - k) * Complex.cos (Real.pi * p) /
    (Real.pi * ℏ * Complex.Gamma (1 + k)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p)
  δ₁ * B₀ + (-2 * (dwPolygammaPhi 0 k p ℏ - 3 * Real.pi / 2 * Complex.tan (Real.pi * p)) +
    Real.pi * Complex.cot (Real.pi * p)) * δ₁ ^ 2 * B₀ ^ 2

private lemma dw_refl_beta {k : ℕ} {p ℏ : ℂ} (hp : ∀ n : ℤ, p ≠ n) :
    4 * Real.pi / (ℏ * Gamma (1 + k) * Gamma (1 + k - p)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p) =
      4 * Real.pi * sin (Real.pi * p) * ((-1 : ℂ) ^ k * Gamma (p - k) / (Real.pi * ℏ *
        Gamma (1 + k)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p)) := by
  have href := inv_Gamma_eq_Gamma_one_sub_mul_sin (z := 1 + (k : ℂ) - p) fun j hj ↦ hp
    (1 + (k : ℤ) - (j : ℤ) - 1) (by push_cast at hj ⊢; linear_combination -hj)
  rw [show 1 - (1 + (k : ℂ) - p) = p - k by ring, (show sin (Real.pi * (1 + (k : ℂ) - p)) =
      (-1 : ℂ) ^ k * sin (Real.pi * p) by
    rw [show Real.pi * (1 + (k : ℂ) - p) = -(Real.pi * p) + (((k + 1 : ℕ) : ℤ) : ℂ) * Real.pi by
      push_cast; ring, csin_add_int_pi, Complex.sin_neg, zpow_natCast, pow_succ]; ring)] at href
  rw [div_mul_eq_div_mul_one_div, ← mul_assoc, div_eq_mul_inv (1 : ℂ), one_mul, href]
  field_simp [pi_ne_zero_c]

/-- Double-well unquantized lateral Borel quantization residual is `O(B₀ ^ 3)`. -/
theorem dwFredholmDW_shiftNonInt_isBigO (sign : Bool) (k : ℕ) {p ℏ : ℂ}
    (hp : ∀ n : ℤ, p ≠ n) (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℂ ↦
      let E := dwHarmonicEnergy true k p + dwShiftBorelNonInt sign k p ℏ B₀
      dwFredholmDW sign p (dwAbarLeading E) (dwBbarLeading E p ℏ B₀)) =O[𝓝 (0 : ℂ)]
      fun B₀ : ℂ ↦ B₀ ^ 3 := by
  have hp' : ∀ m : ℕ, 1 + (k : ℂ) - p ≠ -(m : ℂ) := fun m hm ↦ hp (1 + k + m) (by
    push_cast; linear_combination -hm)
  set s : ℂ := if sign then 1 else -1
  set δ₁ := (-1 : ℂ) ^ (1 + k) * exp (s * Real.pi * I * p) * Gamma (p - k) /
    (Real.pi * ℏ * Gamma (1 + k)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p)
  set δ₂ := (-2 * dwPolygammaPhi (if sign then 1 else -1) k p ℏ + Real.pi * cot (Real.pi * p)) *
    δ₁ ^ 2
  have hδ₁ : 4 * Real.pi * sin (-(Real.pi * p)) * δ₁ = (4 * Real.pi / (ℏ * Gamma (1 + k) *
      Gamma (1 + k - p)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p)) * exp (s * Real.pi * I * p) := by
    dsimp only [δ₁]; rw [Complex.sin_neg, dw_refl_beta hp, pow_add, pow_one]; ring
  have hδ₂ := dw_unaligned_cancel_coeff (θ := -(Real.pi * p)) (δ₂ := δ₂)
    (by rw [Complex.sin_neg]; exact neg_ne_zero.mpr (sin_pi_ne_zero_of_not_int hp)) hδ₁
    (Ψ := 2 * dwPolygammaPhi (if sign then 1 else -1) k p ℏ) (by
      dsimp only [δ₂]; rw [Complex.sin_neg, Complex.cos_neg, Complex.cot]
      field_simp [sin_pi_ne_zero_of_not_int hp]; ring)
  rw [show 2 * dwPolygammaPhi (if sign then 1 else -1) k p ℏ = 2 * dwPolygammaPhi 0 k p ℏ +
    2 * s * Real.pi * I by cases sign <;> simp [s, dwPolygammaPhi_apply] <;> ring] at hδ₂
  refine bigO_const_congr (exp (-Real.pi * I * p)) (linear_DW_residual_isBigO
    (dw_beta_isBigO_sq hℏ hp') hδ₁ hδ₂) fun B₀ ↦ ?_
  set δ := δ₁ * B₀ + δ₂ * B₀ ^ 2
  rw [show dwShiftBorelNonInt sign k p ℏ B₀ = δ by simp only [dwShiftBorelNonInt]; ring,
    dwFredholmDW_trig_eq, dwBbarLeading_mul (B := B₀), (show exp ((if sign then (1 : ℂ) else -1) *
      Real.pi * I * (p - 2 * δ)) = exp (s * Real.pi * I * p) * exp (-2 * s * Real.pi * I * δ) by
      rw [← Complex.exp_add]; congr 1; cases sign <;> simp [s] <;> ring),
    show Real.pi * (δ - p) = -(Real.pi * p) + Real.pi * δ by ring]; ring

/-- Double-well unquantized median-resummed quantization residual is `O(B₀ ^ 3)`. -/
theorem dwFredholmEx_shiftNonInt_isBigO (k : ℕ) {p ℏ : ℂ} (hp : ∀ n : ℤ, p ≠ n) (hℏ : ℏ ≠ 0) :
    (fun B₀ : ℂ ↦
      let E := dwHarmonicEnergy true k p + dwShiftExNonInt k p ℏ B₀
      dwFredholmEx p (dwAbarLeading E) (dwBbarLeading E p ℏ B₀)) =O[𝓝 (0 : ℂ)]
      fun B₀ : ℂ ↦ B₀ ^ 3 := by
  have hp' : ∀ m : ℕ, 1 + (k : ℂ) - p ≠ -(m : ℂ) := fun m hm ↦ hp (1 + k + m) (by
    push_cast; linear_combination -hm)
  set c := (-1 : ℂ) ^ (1 + k) * Gamma (p - k) / (Real.pi * ℏ * Gamma (1 + k)) *
    (ℏ / 2) ^ (-2 * (k : ℂ) + p); set δ₁ := c * cos (Real.pi * p)
  set δ₂ := (-2 * (dwPolygammaPhi 0 k p ℏ - 3 * Real.pi / 2 * tan (Real.pi * p)) +
    Real.pi * cot (Real.pi * p)) * δ₁ ^ 2
  refine ex_unaligned_residual_isBigO (-2 * exp (-Real.pi * I * p)) c δ₁ δ₂
    (dw_beta_isBigO_sq hℏ hp')
    (by rw [Complex.sin_neg]; exact neg_ne_zero.mpr (sin_pi_ne_zero_of_not_int hp))
    (by dsimp only [c]; rw [Complex.sin_neg, dw_refl_beta hp, pow_add, pow_one]; ring)
    (by rw [Complex.cos_neg]) (fun hc ↦ by
      rw [Complex.cos_neg] at hc; dsimp only [δ₂]
      rw [Complex.sin_neg, Complex.cos_neg, Complex.tan, Complex.cot]
      field_simp [sin_pi_ne_zero_of_not_int hp, hc]; ring)
    (fun hc ↦ by rw [Complex.cos_neg] at hc; dsimp only [δ₂, δ₁]; rw [hc]; ring) fun B₀ ↦ ?_
  set δ := δ₁ * B₀ + δ₂ * B₀ ^ 2
  rw [show dwShiftExNonInt k p ℏ B₀ = δ by simp only [dwShiftExNonInt, δ, δ₁, δ₂, c]; ring,
    dwFredholmEx_trig_eq, dwBbarLeading_mul (B := B₀),
    show Real.pi * (2 * δ - p) = -(Real.pi * p) + 2 * Real.pi * δ by ring, Complex.cos_neg]; ring

/-- Erratum witness for unquantized double-well Borel and median NLO brackets: both omit
`+ π * cot (π * p) * δ₁ ^ 2`, which is nonzero at `p = 1 / 3`. -/
theorem dwShiftNonInt_erratum_witness (sign : Bool) (k : ℕ) (p ℏ B₀ : ℂ) :
    let s : ℂ := if sign then 1 else -1
    let δ₁B := (-1 : ℂ) ^ (1 + k) * Complex.exp (s * Real.pi * Complex.I * p) *
      Complex.Gamma (p - k) / (Real.pi * ℏ * Complex.Gamma (1 + k)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p)
    let δ₁E := (-1 : ℂ) ^ (1 + k) * Complex.Gamma (p - k) * Complex.cos (Real.pi * p) /
      (Real.pi * ℏ * Complex.Gamma (1 + k)) * (ℏ / 2) ^ (-2 * (k : ℂ) + p)
    dwShiftBorelNonInt sign k p ℏ B₀ -
        (δ₁B * B₀ - 2 * dwPolygammaPhi (if sign then 1 else -1) k p ℏ * δ₁B ^ 2 * B₀ ^ 2) =
      Real.pi * Complex.cot (Real.pi * p) * δ₁B ^ 2 * B₀ ^ 2 ∧
    dwShiftExNonInt k p ℏ B₀ -
        (δ₁E * B₀ - 2 * (dwPolygammaPhi 0 k p ℏ - 3 * Real.pi / 2 * Complex.tan (Real.pi * p)) *
          δ₁E ^ 2 * B₀ ^ 2) =
      Real.pi * Complex.cot (Real.pi * p) * δ₁E ^ 2 * B₀ ^ 2 ∧
    Real.pi * Complex.cot (Real.pi * (1 / 3 : ℂ)) ≠ 0 := by
  refine ⟨by simp only [dwShiftBorelNonInt]; ring, by simp only [dwShiftExNonInt]; ring, ?_⟩
  rw [show (Real.pi : ℂ) * (1 / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring, Complex.cot,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  exact mul_ne_zero pi_ne_zero_c (div_ne_zero (by norm_num) (by norm_num [Real.sqrt_ne_zero']))

end DoubleWellTransseries

end Papers.arxiv_2111_05922
