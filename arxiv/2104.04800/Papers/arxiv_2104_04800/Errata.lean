module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muriel, M. C. Nucci, "Generalized
   symmetries, first integrals, and exact solutions of chains of differential equations",
   arXiv:2104.04800 (v2), https://arxiv.org/abs/2104.04800, DOI:
   https://doi.org/10.46298/ocnmp.7360. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04800.AbelAndFractionalChains

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancies: Counterexamples and Repaired Statements

Formalizes compiling counterexamples on genuine paper carriers and the corresponding sharp
repaired statements for the typographical and algebraic discrepancies documented under
`## Formalization Notes` in `Papers/arxiv_2104_04800/README.md` for C. Muriel and M. C. Nucci,
*Generalized symmetries, first integrals, and exact solutions of chains of differential equations*
(`arXiv:2104.04800v2`):

1. **Table 2 (rows `n = 3, 4`, `main.tex` lines 684, 688)**:
   Row `n = 3` prints leading denominator `t^3` instead of `2 t^3`, and row `n = 4` prints
   numerator `4! = 24` and leading denominator `t^4` instead of numerator `12` and leading
   denominator `3 t^4`.
2. **Table 3 (rows `n = 1, 3`, `main.tex` lines 720, 722)**:
   Row `n = 1` prints `u_1 + k u^2` instead of `A_1 = u_1 + k u^3`, and row `n = 3` repeats `R_3`
   instead of `A_3 = u_3 + 5 k u^2 u_2 + 8 k u u_1^2 + 9 k^2 u^4 u_1 + k^3 u^7`.
3. **Table 4 (row `n = 3`, `main.tex` line 752)**:
   Printed denominator prints `(30 C_3 C_2) t^3` instead of `30 C_2 C_3 t^2`.
4. **Section 7, Eq. (59) (line 784) & `I_{(3;1)}` display (line 792)**:
   Eq. (59) prints `-P_0 / P_2` instead of `+P_0 / P_2` in `I_{(3;3)}`, and line 792 prints
   `√u` instead of `1 / √u` and `(t - I_{(3,2)}) / J` instead of `(t - I_{(3,2)}) / (√2 J)` in
   `I_{(3;1)}`.
5. **Section 6, Eq. (55) (`main.tex` line 736)**:
   Omits the factor `m = 2` in front of `k ∫ (T_{n-1}(t))^2 dt` in the denominator.
6. **Section 4, Cramer sign and `C_1` scaling (`main.tex` lines 505, 528)**:
   Line 505 omits `σ_n = (-1)^{(n-2)(n-1)/2}` in `P_{n-1}|_Δ = σ_n P_0 / S_{n-1}(t)`, and line
   528 writes `C_1 := σ_n (n-1)! c_{(n;1)}` missing the exponent `m` for `m ≠ 1`.
-/

public section

namespace Papers.arxiv_2104_04800

open Real

/-! ### Helper Derivatives of `t ↦ c / t^n` Away from `0` -/

private lemma deriv_const_div_pow_at (c : ℝ) (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    deriv (fun x : ℝ ↦ c / x ^ n) t = -((n : ℝ) * c) / t ^ (n + 1) := by
  have hpow_ne : t ^ n ≠ 0 := pow_ne_zero n ht
  have hd : HasDerivAt (fun x : ℝ ↦ c / x ^ n)
      ((0 * t ^ n - c * ((n : ℝ) * t ^ (n - 1))) / (t ^ n) ^ 2) t :=
    (hasDerivAt_const t c).div (hasDerivAt_pow n t) hpow_ne
  rw [hd.deriv]
  have hexp : (t ^ n) ^ 2 = t ^ (n - 1) * t ^ (n + 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hexp]
  have hne1 : t ^ (n - 1) ≠ 0 := pow_ne_zero _ ht
  have hne2 : t ^ (n + 1) ≠ 0 := pow_ne_zero _ ht
  field_simp [hne1, hne2]
  ring

private lemma deriv_const_div_pow_eventuallyEq (c : ℝ) (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    deriv (fun x : ℝ ↦ c / x ^ n) =ᶠ[nhds t] fun x : ℝ ↦ -((n : ℝ) * c) / x ^ (n + 1) := by
  filter_upwards [eventually_ne_nhds ht] with x hx
  exact deriv_const_div_pow_at c n hn hx

/-! ### 1. Table 2 (Rows `n = 3, 4`) -/

/-- **Counterexample for Table 2 (row `n = 3`, `main.tex` line 684)**:
For `k = 1` and `C₁ = C₂ = C₃ = 0` on `{t | 0 < t}`, the printed Table 2 formula
`u_printed(t) = 6 (t^2 + C_2 t + C_3) / (k (t^3 + 3 C_2 t^2 + 6 C_3 t) + 6 C_1)`
simplifies to `6 / t` and fails `R_3(u_printed)(1) = 0` (evaluating to `360 ≠ 0`), whereas
the repaired formula gives `u(t) = 3 / t` and solves `R_3(u)(t) = 0` for all `t > 0`. -/
theorem erratum1_table2_riccati_n3_counterexample :
    let uPrinted : ℝ → ℝ := fun t ↦
      6 * (t ^ 2 + 0 * t + 0) / (1 * (t ^ 3 + 3 * 0 * t ^ 2 + 6 * 0 * t) + 6 * 0)
    riccatiPoly 1 3 (jetOf uPrinted 1) ≠ 0 := by
  dsimp only
  have hev : (fun t : ℝ ↦
      6 * (t ^ 2 + 0 * t + 0) / (1 * (t ^ 3 + 3 * 0 * t ^ 2 + 6 * 0 * t) + 6 * 0)) =ᶠ[nhds (1 : ℝ)]
      fun t : ℝ ↦ 6 / t ^ 1 := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp [ht, ht2]
    ring
  have hjet : jetOf (fun t : ℝ ↦
      6 * (t ^ 2 + 0 * t + 0) / (1 * (t ^ 3 + 3 * 0 * t ^ 2 + 6 * 0 * t) + 6 * 0)) 1 =
      jetOf (fun t : ℝ ↦ 6 / t ^ 1) 1 := by
    ext
    · rfl
    · simp only [jetOf_def]
      exact hev.iteratedDeriv_eq _
  rw [hjet, (table1_riccati_equations 1 _).2.2.1]
  have hd0 : iteratedDeriv 0 (fun t : ℝ ↦ (6 : ℝ) / t ^ 1) 1 = 6 := by simp
  have hd1 : iteratedDeriv 1 (fun t : ℝ ↦ (6 : ℝ) / t ^ 1) 1 = -6 := by
    rw [iteratedDeriv_one, deriv_const_div_pow_at 6 1 (by omega) one_ne_zero]
    norm_num
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ (6 : ℝ) / t ^ 1) 1 = 12 := by
    rw [iteratedDeriv_succ',
      (deriv_const_div_pow_eventuallyEq 6 1 (by omega) one_ne_zero).iteratedDeriv_eq 1,
      iteratedDeriv_one, deriv_const_div_pow_at _ 2 (by omega) one_ne_zero]
    norm_num
  have hd3 : iteratedDeriv 3 (fun t : ℝ ↦ (6 : ℝ) / t ^ 1) 1 = -36 := by
    rw [iteratedDeriv_succ',
      (deriv_const_div_pow_eventuallyEq 6 1 (by omega) one_ne_zero).iteratedDeriv_eq 2,
      iteratedDeriv_succ',
      (deriv_const_div_pow_eventuallyEq _ 2 (by omega) one_ne_zero).iteratedDeriv_eq 1,
      iteratedDeriv_one, deriv_const_div_pow_at _ 3 (by omega) one_ne_zero]
    norm_num
  simp only [jetU_def, jetOf_def, hd0, hd1, hd2, hd3]
  norm_num

/-- **Repaired Table 2 (row `n = 3`)**:
With leading denominator `2 t^3`, `u(t)` solves `R_3 = 0` on any open set `s` where the
denominator is nonzero, for all parameters `k, C₁, C₂, C₃ ∈ ℝ` (no positivity needed). -/
theorem erratum1_table2_riccati_n3_repaired (k C₁ C₂ C₃ : ℝ) {s : Set ℝ}
    (hs_open : IsOpen s) {t : ℝ} (ht : t ∈ s)
    (hD_ne : ∀ τ ∈ s,
      k * (2 * τ ^ 3 + 3 * C₂ * τ ^ 2 + 6 * C₃ * τ) + 6 * C₁ ≠ 0) :
    riccatiPoly k 3 (jetOf
      (fun τ ↦ 6 * (τ ^ 2 + C₂ * τ + C₃) /
        (k * (2 * τ ^ 3 + 3 * C₂ * τ ^ 2 + 6 * C₃ * τ) + 6 * C₁)) t) = 0 :=
  (table2_riccati_general_solutions k C₁ C₂ C₃ 0).2.2.1 hs_open ht hD_ne

/-- **Counterexample for Table 2 (row `n = 4`, `main.tex` line 688)**:
For `k = 1` and `C₁ = C₂ = C₃ = C₄ = 0` on `{t | 0 < t}`, the printed Table 2 formula
`u_printed(t) = 24 (t^3 + C_2 t^2 + C_3 t + C_4) /
  (k (t^4 + 4 C_2 t^3 + 6 C_3 t^2 + 12 C_4 t) + 12 C_1)`
simplifies to `24 / t` and fails `R_4(u_printed)(1) = 0` (evaluating to `5100480 ≠ 0`), whereas
the repaired formula gives `u(t) = 4 / t` and solves `R_4(u)(t) = 0` for all `t > 0`. -/
theorem erratum1_table2_riccati_n4_counterexample :
    let uPrinted : ℝ → ℝ := fun t ↦
      24 * (t ^ 3 + 0 * t ^ 2 + 0 * t + 0) /
        (1 * (t ^ 4 + 4 * 0 * t ^ 3 + 6 * 0 * t ^ 2 + 12 * 0 * t) + 12 * 0)
    riccatiPoly 1 4 (jetOf uPrinted 1) ≠ 0 := by
  dsimp only
  have hev : (fun t : ℝ ↦
      24 * (t ^ 3 + 0 * t ^ 2 + 0 * t + 0) /
        (1 * (t ^ 4 + 4 * 0 * t ^ 3 + 6 * 0 * t ^ 2 + 12 * 0 * t) + 12 * 0)) =ᶠ[nhds (1 : ℝ)]
      fun t : ℝ ↦ 24 / t ^ 1 := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
    have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht
    field_simp [ht, ht3]
    ring
  have hjet : jetOf (fun t : ℝ ↦
      24 * (t ^ 3 + 0 * t ^ 2 + 0 * t + 0) /
        (1 * (t ^ 4 + 4 * 0 * t ^ 3 + 6 * 0 * t ^ 2 + 12 * 0 * t) + 12 * 0)) 1 =
      jetOf (fun t : ℝ ↦ 24 / t ^ 1) 1 := by
    ext
    · rfl
    · simp only [jetOf_def]
      exact hev.iteratedDeriv_eq _
  rw [hjet, (table1_riccati_equations 1 _).2.2.2]
  have hd0 : iteratedDeriv 0 (fun t : ℝ ↦ (24 : ℝ) / t ^ 1) 1 = 24 := by simp
  have hd1 : iteratedDeriv 1 (fun t : ℝ ↦ (24 : ℝ) / t ^ 1) 1 = -24 := by
    rw [iteratedDeriv_one, deriv_const_div_pow_at 24 1 (by omega) one_ne_zero]
    norm_num
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ (24 : ℝ) / t ^ 1) 1 = 48 := by
    rw [iteratedDeriv_succ',
      (deriv_const_div_pow_eventuallyEq 24 1 (by omega) one_ne_zero).iteratedDeriv_eq 1,
      iteratedDeriv_one, deriv_const_div_pow_at _ 2 (by omega) one_ne_zero]
    norm_num
  have hd3 : iteratedDeriv 3 (fun t : ℝ ↦ (24 : ℝ) / t ^ 1) 1 = -144 := by
    rw [iteratedDeriv_succ',
      (deriv_const_div_pow_eventuallyEq 24 1 (by omega) one_ne_zero).iteratedDeriv_eq 2,
      iteratedDeriv_succ',
      (deriv_const_div_pow_eventuallyEq _ 2 (by omega) one_ne_zero).iteratedDeriv_eq 1,
      iteratedDeriv_one, deriv_const_div_pow_at _ 3 (by omega) one_ne_zero]
    norm_num
  have hd4 : iteratedDeriv 4 (fun t : ℝ ↦ (24 : ℝ) / t ^ 1) 1 = 576 := by
    rw [iteratedDeriv_succ',
      (deriv_const_div_pow_eventuallyEq 24 1 (by omega) one_ne_zero).iteratedDeriv_eq 3,
      iteratedDeriv_succ',
      (deriv_const_div_pow_eventuallyEq _ 2 (by omega) one_ne_zero).iteratedDeriv_eq 2,
      iteratedDeriv_succ',
      (deriv_const_div_pow_eventuallyEq _ 3 (by omega) one_ne_zero).iteratedDeriv_eq 1,
      iteratedDeriv_one, deriv_const_div_pow_at _ 4 (by omega) one_ne_zero]
    norm_num
  simp only [jetU_def, jetOf_def, hd0, hd1, hd2, hd3, hd4]
  norm_num

/-- **Repaired Table 2 (row `n = 4`)**:
With numerator `12` and leading denominator `3 t^4`, `u(t)` solves `R_4 = 0` on any open set `s`
where the denominator is nonzero, for all parameters `k, C₁, C₂, C₃, C₄ ∈ ℝ`. -/
theorem erratum1_table2_riccati_n4_repaired (k C₁ C₂ C₃ C₄ : ℝ) {s : Set ℝ}
    (hs_open : IsOpen s) {t : ℝ} (ht : t ∈ s)
    (hD_ne : ∀ τ ∈ s,
      k * (3 * τ ^ 4 + 4 * C₂ * τ ^ 3 + 6 * C₃ * τ ^ 2 + 12 * C₄ * τ) + 12 * C₁ ≠ 0) :
    riccatiPoly k 4 (jetOf
      (fun τ ↦ 12 * (τ ^ 3 + C₂ * τ ^ 2 + C₃ * τ + C₄) /
        (k * (3 * τ ^ 4 + 4 * C₂ * τ ^ 3 + 6 * C₃ * τ ^ 2 + 12 * C₄ * τ) + 12 * C₁)) t) = 0 :=
  (table2_riccati_general_solutions k C₁ C₂ C₃ C₄).2.2.2 hs_open ht hD_ne

/-! ### 2. Table 3 (Rows `n = 1, 3`) -/

/-- **Counterexample for Table 3 (rows `n = 1, 3`, `main.tex` lines 720, 722)**:
At `k = 1`, `u_0 = 2 > 0`, `u_1 = -8`, `u_2 = 0`, `u_3 = 0`, the true first-order Abel polynomial
`A_1(p)` vanishes (`0`) whereas the printed `u_1 + k u_0^2` equals `-4 ≠ 0`; and at `k = 1`,
`u_0 = 2 > 0`, `u_1 = u_2 = u_3 = 0`, `A_3(p) = 128 ≠ 16` (the printed `R_3` formula). -/
theorem erratum2_table3_abel_n1_n3_counterexample :
    let p1 : JetPoint := (0, fun j ↦ if j = 0 then 2 else if j = 1 then -8 else 0)
    let p3 : JetPoint := (0, fun j ↦ if j = 0 then 2 else 0)
    (abelPoly 1 1 p1 = 0 ∧ jetU 1 p1 + 1 * (jetU 0 p1) ^ 2 ≠ 0) ∧
    abelPoly 1 3 p3 ≠
      jetU 3 p3 + 1 * (1 ^ 2 * (jetU 0 p3) ^ 4 + 6 * 1 * (jetU 0 p3) ^ 2 * jetU 1 p3 +
        4 * jetU 0 p3 * jetU 2 p3 + 3 * (jetU 1 p3) ^ 2) := by
  dsimp only
  rw [(table3_abel_equations 1 _).1, (table3_abel_equations 1 _).2.2]
  simp only [jetU_def]
  norm_num

/-- **Repaired Table 3 (rows `n = 1, 3`)**:
Exact jet polynomials `A_1` and `A_3` for the Abel chain (`m = 2`). -/
theorem erratum2_table3_abel_n1_n3_repaired (k : ℝ) (p : JetPoint) :
    abelPoly k 1 p = jetU 1 p + k * (jetU 0 p) ^ 3 ∧
    abelPoly k 3 p =
      jetU 3 p + 5 * k * (jetU 0 p) ^ 2 * jetU 2 p + 8 * k * jetU 0 p * (jetU 1 p) ^ 2 +
        9 * k ^ 2 * (jetU 0 p) ^ 4 * jetU 1 p + k ^ 3 * (jetU 0 p) ^ 7 :=
  ⟨(table3_abel_equations k p).1, (table3_abel_equations k p).2.2⟩

/-! ### 3. Table 4 (Row `n = 3`) -/

/-- **Counterexample for Table 4 (row `n = 3`, `main.tex` line 752)**:
For `k = 1`, `C₁ = 0`, `C₂ = 1`, `C₃ = 1` at `t = 2`, the printed denominator term
`(30 C_3 C_2) t^3` evaluates to `972` instead of the true denominator `852`
(with `30 C_2 C_3 t^2`), giving a distinct function value `245 / 324 ≠ 245 / 284`. -/
theorem erratum3_table4_abel_n3_counterexample :
    let t : ℝ := 2
    let k : ℝ := 1
    let C₁ : ℝ := 0
    let C₂ : ℝ := 1
    let C₃ : ℝ := 1
    let denomPrinted := k * (6 * t ^ 5 + 15 * C₂ * t ^ 4 + 10 * (C₂ ^ 2 + 2 * C₃) * t ^ 3 +
      (30 * C₃ * C₂) * t ^ 3 + 30 * C₃ ^ 2 * t) + 15 * C₁
    let denomRepaired := k * (6 * t ^ 5 + 15 * C₂ * t ^ 4 + 10 * (C₂ ^ 2 + 2 * C₃) * t ^ 3 +
      30 * C₂ * C₃ * t ^ 2 + 30 * C₃ ^ 2 * t) + 15 * C₁
    15 * (t ^ 2 + C₂ * t + C₃) ^ 2 / denomPrinted ≠
      15 * (t ^ 2 + C₂ * t + C₃) ^ 2 / denomRepaired := by
  norm_num

/-- **Repaired Table 4 (row `n = 3`)**:
Replacing `(30 C_3 C_2) t^3` with `30 C_2 C_3 t^2` yields an exact solution of `A_3 = 0` on any
open set `s` with positive denominator (without requiring `0 < t^2 + C_2 t + C_3`). -/
theorem erratum3_table4_abel_n3_repaired (k C₁ C₂ C₃ : ℝ) {s : Set ℝ}
    (hs_open : IsOpen s) {t : ℝ} (ht : t ∈ s)
    (hD_pos : ∀ τ ∈ s, 0 < k * (6 * τ ^ 5 + 15 * C₂ * τ ^ 4 + 10 * (C₂ ^ 2 + 2 * C₃) * τ ^ 3 +
      30 * C₂ * C₃ * τ ^ 2 + 30 * C₃ ^ 2 * τ) + 15 * C₁) :
    let D₃ := fun τ ↦ k * (6 * τ ^ 5 + 15 * C₂ * τ ^ 4 + 10 * (C₂ ^ 2 + 2 * C₃) * τ ^ 3 +
      30 * C₂ * C₃ * τ ^ 2 + 30 * C₃ ^ 2 * τ) + 15 * C₁
    let u := fun τ ↦ (τ ^ 2 + C₂ * τ + C₃) * (D₃ τ / 15) ^ (-1 / (2 : ℝ))
    (u t) ^ 2 = 15 * (t ^ 2 + C₂ * t + C₃) ^ 2 / D₃ t ∧ abelPoly k 3 (jetOf u t) = 0 :=
  (table4_abel_general_solutions k C₁ C₂ C₃).2.2 hs_open ht hD_pos

/-! ### 4. Section 7, Eq. (59) and `I_{(3;1)}` Display -/

/-- **Counterexample for Section 7, Eq. (59) (line 784) & `I_{(3;1)}`
(line 792)**:
At the non-degenerate jet point `p` with `t = 0`, `u_0 = 4 > 0`, `u_1 = u_2 = u_3 = 0`
(`P_0 = 4`, `P_1 = 32`, `P_2 = 256 ≠ 0`), Eq. (59)'s printed `t^2 / 2 - (P_1 / P_2) t - P_0 / P_2`
equals `-1 / 64` whereas the true first integral `I_{(3;3)}(p)` equals `+1 / 64`; and the printed
`I_{(3,1)}` formula with `√u_0` and `arctan((t - I_{(3,2)}) / J)` differs from the repaired
quadrature first integral with `1 / √u_0` and `arctan((t - I_{(3,2)}) / (√2 J))`. -/
theorem erratum4_section7_I33_and_I31_counterexample :
    let p : JetPoint := (0, fun j ↦ if j = 0 then 4 else 0)
    let I32 := firstIntegral 4 (1 / 2) 3 2 p
    let I33 := firstIntegral 4 (1 / 2) 3 3 p
    let J := Real.sqrt |-((jetT p) ^ 2 / 2) + jetT p * I32 - I33|
    ((jetT p) ^ 2 / 2 - (exampleHalfPoly 1 p / exampleHalfPoly 2 p) * jetT p -
        exampleHalfPoly 0 p / exampleHalfPoly 2 p ≠ I33) ∧
    ((Real.sqrt (jetU 0 p) - jetT p + I32) * J +
        Real.sqrt 2 * (I33 - I32 ^ 2 / 2) * Real.arctan ((jetT p - I32) / J) ≠
      (1 / Real.sqrt (jetU 0 p) - jetT p + I32) * J +
        Real.sqrt 2 * (I33 - I32 ^ 2 / 2) * Real.arctan ((jetT p - I32) / (Real.sqrt 2 * J))) := by
  dsimp only
  let p : JetPoint := (0, fun j ↦ if j = 0 then 4 else 0)
  have hu0 : 0 < jetU 0 p := by simp [p, jetU_def]
  have hP := exampleHalf_ode_eq hu0
  have hrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hP0 : exampleHalfPoly 0 p = 4 := by simp [p, jetU_def, exampleHalfPoly_def, chainPoly_def]
  have hP1 : exampleHalfPoly 1 p = 32 := by
    rw [hP.2.1]; simp only [p, jetU_def]; norm_num; rw [hrt4]; norm_num
  have hP2 : exampleHalfPoly 2 p = 256 := by
    rw [hP.2.2.1]; simp only [p, jetU_def]; norm_num
  have hP2_ne : exampleHalfPoly 2 p ≠ 0 := by rw [hP2]; norm_num
  have hI := exampleHalf_firstIntegrals_2_3 hP2_ne (fun _ ↦ 0)
  have hI32 : firstIntegral 4 (1 / 2) 3 2 p = -1 / 8 := by
    rw [hI.2.1, hP1, hP2]; simp only [p, jetT_def]; norm_num
  have hI33 : firstIntegral 4 (1 / 2) 3 3 p = 1 / 64 := by
    rw [hI.1, hP0, hP1, hP2]; simp only [p, jetT_def]; norm_num
  refine ⟨?_, ?_⟩
  · rw [hI33, hP0, hP1, hP2]
    simp only [jetT_def]
    norm_num
  · rw [hI32, hI33]
    simp only [jetT_def, jetU_def]
    norm_num
    rw [hrt4, hrt64]
    norm_num
    intro heq
    have harg : (1 : ℝ) / 8 / (Real.sqrt 2 * (1 / 8)) = 1 / Real.sqrt 2 := by field_simp
    rw [← Real.arctan_one, harg] at heq
    have hlt : Real.arctan (1 / Real.sqrt 2) < Real.arctan 1 := by
      refine Real.arctan_strictMono ?_
      rw [div_lt_one (by norm_num)]
      have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      rw [h1]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hscaled :
        Real.sqrt 2 * (1 / 128) * Real.arctan (1 / Real.sqrt 2) <
          Real.sqrt 2 * (1 / 128) * Real.arctan 1 :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    linarith

/-- **Repaired Section 7 `I_{(3;3)}` and `I_{(3;1)}`**:
`I_{(3;3)} = t^2 / 2 - (P_1 / P_2) t + P_0 / P_2` and the quadrature function with `1 / √u` and
`arctan((t - c_2) / (√2 J))` satisfies `F'(t) = -4 (1/2) (S_2(t))^{1/2}`. -/
theorem erratum4_section7_I33_and_I31_repaired {p : JetPoint} (hP2 : exampleHalfPoly 2 p ≠ 0)
    (c₂ c₃ t : ℝ) (hS : 0 < -t ^ 2 / 2 + c₂ * t - c₃) :
    firstIntegral 4 (1 / 2) 3 3 p =
      (jetT p) ^ 2 / 2 - (exampleHalfPoly 1 p / exampleHalfPoly 2 p) * jetT p +
        exampleHalfPoly 0 p / exampleHalfPoly 2 p ∧
    let S₂ := fun τ : ℝ ↦ -τ ^ 2 / 2 + c₂ * τ - c₃
    let J := fun τ : ℝ ↦ Real.sqrt (S₂ τ)
    let F := fun τ : ℝ ↦
      -(τ - c₂) * J τ +
        Real.sqrt 2 * (c₃ - c₂ ^ 2 / 2) * Real.arctan ((τ - c₂) / (Real.sqrt 2 * J τ))
    HasDerivAt F (-4 * (1 / 2 : ℝ) * (S₂ t) ^ (1 / 2 : ℝ)) t :=
  ⟨(exampleHalf_firstIntegrals_2_3 hP2 (fun _ ↦ 0)).1,
    exampleHalf_firstIntegral_1_quadrature c₂ c₃ t hS⟩

/-! ### 5. Section 6, Eq. (55) -/

/-- **Counterexample for Section 6, Eq. (55) (`main.tex` line 736)**:
Eq. (55) omits the factor `m = 2` in front of `k ∫ (T_{n-1}(t))^2 dt` in the denominator.
For `n = 1` (`T_0 = 1`), `k = 1`, `C₁ = 0`, the printed formula gives `u(t)^2 = 1 / t`, i.e.,
`u(t) = t^{-1/2}`, which fails `A_1(u)(1) = 0` (evaluating to `1 / 2 ≠ 0`). -/
theorem erratum5_section6_chachiA_counterexample :
    let uPrinted : ℝ → ℝ := fun t ↦ t ^ (-1 / (2 : ℝ))
    (uPrinted 1) ^ 2 = 1 ^ 2 / (1 * 1 + 0) ∧
      abelPoly 1 1 (jetOf uPrinted 1) = 1 / 2 ∧
      abelPoly 1 1 (jetOf uPrinted 1) ≠ 0 := by
  dsimp only
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ (-1 / (2 : ℝ)))
      ((-1 / (2 : ℝ)) * (1 : ℝ) ^ (-1 / (2 : ℝ) - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hderiv : deriv (fun t : ℝ ↦ t ^ (-1 / (2 : ℝ))) 1 = -1 / 2 := by
    rw [hd.deriv, Real.one_rpow]
    ring
  have heq : abelPoly 1 1 (jetOf (fun t : ℝ ↦ t ^ (-1 / (2 : ℝ))) 1) = 1 / 2 := by
    rw [(table3_abel_equations 1 _).1, jetU_jetOf, jetU_jetOf, iteratedDeriv_zero,
      iteratedDeriv_one, hderiv, Real.one_rpow]
    norm_num
  exact ⟨by norm_num, heq, by rw [heq]; norm_num⟩

/-- **Repaired Section 6, Eq. (55)**:
Restoring the factor `m = 2` gives `2 k ∫ (T_{n-1}(t))^2 dt + C_1` in the denominator: for
`n = 1`, `u(t) = (2 k t + C₁)^{-1/2}` solves `A_1 = 0` on any open set `s` with
`∀ τ ∈ s, 0 < 2 * k * τ + C₁` (and likewise for `n = 1, 2, 3` via
`table4_abel_general_solutions`, and for all `n ≥ 1` via `theorem3_generalSolution_nat`). -/
theorem erratum5_section6_chachiA_repaired (k C₁ : ℝ) {s : Set ℝ} (hs_open : IsOpen s)
    {t : ℝ} (ht : t ∈ s) (hD_pos : ∀ τ ∈ s, 0 < 2 * k * τ + C₁) :
    let u := fun τ ↦ (2 * k * τ + C₁) ^ (-1 / (2 : ℝ))
    (u t) ^ 2 = 1 / (2 * k * t + C₁) ∧ abelPoly k 1 (jetOf u t) = 0 :=
  (table4_abel_general_solutions k C₁ 0 0).1 hs_open ht hD_pos

/-! ### 6. Section 4, Cramer Sign and `C₁` Scaling (`main.tex` lines 505, 528) -/

/-- **Counterexample for Section 4 (`main.tex` lines 505 and 528)**:
1. (`main.tex` line 505): At `n = 3, k = 1, m = 1`, `p = (0, fun j ↦ if j = 0 then 1 else 0)`
   (`t = 0, u_0 = 1, u_1 = u_2 = 0`), we have `P_2(p) = 1 ≠ 0` and `S_2(0) = -1 ≠ 0`, so the
   printed ratio `P_0(p) / S_2(0) = -1` differs from `P_2(p) = 1` (missing `σ_3 = -1`).
2. (`main.tex` line 528): For `n = 3, m = 2, k = 1, c_{(3;1)} = 1, c_{(3;2)} = c_{(3;3)} = 0`
   (`S_2(t) = -t^2 / 2`, `T_2(t) = t^2`), at `t = 1` Eq. (39) gives `u(1)^2 = 5 / 22`, whereas
   Eq. (40) with the printed `C_1 = σ_3 (3 - 1)! c_{(3;1)} = -2` (missing the exponent `m = 2`)
   evaluates to `-5 / 8 ≠ 5 / 22`. -/
theorem erratum6_section4_cramer_sign_counterexample :
    let p : JetPoint := (0, fun j ↦ if j = 0 then 1 else 0)
    let c : ℕ → ℝ := fun r ↦ firstIntegral 1 1 3 r p
    (chainPoly 1 1 2 p ≠ 0 ∧ polyS 3 c (jetT p) ≠ 0 ∧
      chainPoly 1 1 0 p / polyS 3 c (jetT p) ≠ chainPoly 1 1 2 p) ∧
    (let S₂ : ℝ → ℝ := polyS 3 (fun _ ↦ 0)
     let T₂ : ℝ → ℝ := genPolyT 3 (fun _ ↦ 0)
     let C₁Printed : ℝ := sigmaSign 3 * (((3 - 1).factorial : ℕ) : ℝ) * 1
     (S₂ 1) ^ 2 / (1 * 2 * (1 / 20 : ℝ) + 1) ≠
       (T₂ 1) ^ 2 / (1 * 2 * (1 / 5 : ℝ) + C₁Printed)) := by
  dsimp only
  let p : JetPoint := (0, fun j ↦ if j = 0 then 1 else 0)
  have hP0 : chainPoly 1 1 0 p = 1 := by simp [p, chainPoly_def, jetU_def]
  have hP1 : chainPoly 1 1 1 p = 1 := by
    have h := (table1_riccati_equations 1 p).1
    rw [riccatiPoly_def] at h
    rw [h]
    simp [p, jetU_def]
  have hP2 : chainPoly 1 1 2 p = 1 := by
    have h := (table1_riccati_equations 1 p).2.1
    rw [riccatiPoly_def] at h
    rw [h]
    simp [p, jetU_def]
  have hP2_ne : chainPoly 1 1 2 p ≠ 0 := by rw [hP2]; norm_num
  have hc2 : firstIntegral 1 1 3 2 p = -1 := by
    rw [firstIntegral_eq_div_chainPoly, show (3 - 1 : ℕ) = 2 by rfl, symPolyH_def,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp [p, jetT_def, hP1, hP2]
    norm_num
  have hc3 : firstIntegral 1 1 3 3 p = 1 := by
    rw [firstIntegral_eq_div_chainPoly, show (3 - 1 : ℕ) = 2 by rfl, symPolyH_def,
      show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    simp [p, jetT_def, hP0, hP2]
    norm_num
  have hS3 : polyS 3 (fun r ↦ firstIntegral 1 1 3 r p) (jetT p) = -1 := by
    rw [polyS_def, sigmaSign_three, show Finset.Icc 2 3 = {2, 3} by decide,
      Finset.sum_pair (by decide), hc2, hc3]
    simp [p, jetT_def]
    norm_num
  refine ⟨⟨hP2_ne, by rw [hS3]; norm_num, ?_⟩, ?_⟩
  · rw [hP0, hP2, hS3]; norm_num
  · rw [polyS_def, genPolyT_def, sigmaSign_three, show Finset.Icc 2 3 = {2, 3} by decide]
    norm_num [Nat.factorial]

/-- **Repaired Section 4 Cramer sign (`main.tex` line 505) and `C₁` scaling (`main.tex` line 528)**:
1. On `I_{(n;r)}(p) = c r` (`2 ≤ r ≤ n`) with `P_{n-1}(p) ≠ 0` and `S_{n-1}(t) ≠ 0`,
   Cramer's rule gives `P_{n-1}(p) = σ_n P_0(p) / S_{n-1}(t)` (with `σ_n = (-1)^{(n-2)(n-1)/2}`).
2. For `m : ℤ`, setting `C_1 = (σ_n (n - 1)!)^m c_{(n;1)}` (and `Q_T = (σ_n (n - 1)!)^m Q_S`)
   identifies Eq. (39) with Eq. (40). -/
theorem erratum6_section4_cramer_sign_repaired :
    (∀ (k m : ℝ) {n : ℕ}, 2 ≤ n → ∀ (c : ℕ → ℝ) {p : JetPoint},
      chainPoly k m (n - 1) p ≠ 0 → polyS n c (jetT p) ≠ 0 →
      (∀ r ∈ Finset.Icc 2 n, firstIntegral k m n r p = c r) →
      chainPoly k m (n - 1) p = sigmaSign n * chainPoly k m 0 p / polyS n c (jetT p)) ∧
    (∀ (k : ℝ) (m : ℤ) {n : ℕ}, 2 ≤ n → ∀ (c₁ : ℝ) (c : ℕ → ℝ) (Q_S : ℝ → ℝ) (t₀ t : ℝ),
      k * (m : ℝ) * (Q_S t - Q_S t₀) + c₁ ≠ 0 →
      let fac : ℝ := (((n - 1).factorial : ℕ) : ℝ)
      let α : ℝ := (sigmaSign n * fac) ^ m
      let C : ℕ → ℝ := fun r ↦ if r = 1 then α * c₁
        else (-1 : ℝ) ^ (r + 1) * fac / (((n - r).factorial : ℕ) : ℝ) * c r
      let Q_T : ℝ → ℝ := fun τ ↦ α * Q_S τ
      (genPolyT n C t) ^ (m : ℝ) / (k * (m : ℝ) * (Q_T t - Q_T t₀) + C 1) =
        (polyS n c t) ^ (m : ℝ) / (k * (m : ℝ) * (Q_S t - Q_S t₀) + c₁)) := by
  refine ⟨?_, ?_⟩
  · intro k m n hn c p hPn1 hS hlevel
    exact (eq_div_iff hS).mpr
      (by rw [mul_comm]; exact polyS_mul_chainPoly_pred k m hn c hPn1 hlevel)
  · intro k m n hn c₁ c Q_S t₀ t hd
    dsimp only
    let fac : ℝ := (((n - 1).factorial : ℕ) : ℝ)
    let α : ℝ := (sigmaSign n * fac) ^ m
    let C : ℕ → ℝ := fun r ↦ if r = 1 then α * c₁
      else (-1 : ℝ) ^ (r + 1) * fac / (((n - r).factorial : ℕ) : ℝ) * c r
    have hfac_ne : fac ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
    have hα_ne : α ≠ 0 := zpow_ne_zero m (mul_ne_zero (sigmaSign_ne_zero n) hfac_ne)
    have hT_eq : genPolyT n C t = sigmaSign n * fac * polyS n c t := by
      rw [genPolyT_def, polyS_def]
      symm
      rw [mul_assoc, mul_left_comm fac (sigmaSign n), ← mul_assoc (sigmaSign n) (sigmaSign n),
        sigmaSign_mul_self, one_mul, mul_add, Finset.mul_sum]
      congr 1
      · change fac * (t ^ (n - 1) / fac) = t ^ (n - 1)
        field_simp [hfac_ne]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr1 : r ≠ 1 := by simp only [Finset.mem_Icc] at hr; omega
        simp only [C, hr1, ↓reduceIte]
        ring
    have hT_pow : (genPolyT n C t) ^ (m : ℝ) = α * (polyS n c t) ^ (m : ℝ) := by
      rw [hT_eq, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]
    have hden_eq : k * (m : ℝ) * (α * Q_S t - α * Q_S t₀) + α * c₁ =
        α * (k * (m : ℝ) * (Q_S t - Q_S t₀) + c₁) := by ring
    change (genPolyT n C t) ^ (m : ℝ) / (k * (m : ℝ) * (α * Q_S t - α * Q_S t₀) + α * c₁) =
      (polyS n c t) ^ (m : ℝ) / (k * (m : ℝ) * (Q_S t - Q_S t₀) + c₁)
    rw [hT_pow, hden_eq]
    field_simp [hα_ne]

end Papers.arxiv_2104_04800
