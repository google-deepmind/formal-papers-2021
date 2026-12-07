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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2104_04800.RiccatiIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Abel Chain and Fractional-Exponent Chain Example

Formalizes Sections 6 and 7 of C. Muriel and M. C. Nucci, *Generalized symmetries, first
integrals, and exact solutions of chains of differential equations* (`arXiv:2104.04800v2`):

1. **Abel chain (`m = 2`, Section 6)**:
   - Chain polynomials `abelPoly k n = chainPoly k 2 n` (Eq. (54)), corrected Table 3 expansions
     `A_1, A_2, A_3`, and Eq. (55) /
     corrected Table 4 general solutions for `n = 1, 2, 3` (without any
     positivity requirement on `T_{n-1}(t)`).
2. **Fractional-exponent example (`k = 4, m = 1/2, n = 3`, Section 7)**:
   - Explicit Eq. (56) expansion of `P_0, P_1, P_2, P_3`, Eq. (58) symmetries, corrected Eq.
     (59) first integrals
     `I_{(3;2)}, I_{(3;3)}`, corrected quadrature first integral `I_{(3;1)}` with trajectory
     constancy (`exampleHalf_firstIntegral_1_const_on_solution`,
     `exampleHalfFirstIntegral1_const_on_solution`), Eq. (57) general
     solution, and non-vacuity witnesses (`section7_witness`,
     `exampleHalf_firstIntegral_1_witness`).
-/

public section

namespace Papers.arxiv_2104_04800

open Finset Real

/-! ### 1. The Abel Chain (`m = 2`, Section 6) -/

/-- `n`-th polynomial `A_n = (D_t + k u^2)^n(u)` of the Abel chain (`m = 2`, Eq. (54)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def abelPoly (k : ℝ) (n : ℕ) (p : JetPoint) : ℝ :=
  chainPoly k 2 n p

@[simp] theorem abelPoly_zero (k : ℝ) (p : JetPoint) :
    abelPoly k 0 p = jetU 0 p := rfl

/-- Recursive step `A_{n+1} = D_t(A_n) + k u_0^2 A_n` for the Abel chain. -/
theorem abelPoly_succ (k : ℝ) (n : ℕ) (p : JetPoint) :
    abelPoly k (n + 1) p =
      totalDeriv n (abelPoly k n) p + k * (jetU 0 p) ^ 2 * abelPoly k n p := by
  unfold abelPoly
  rw [chainPoly_succ, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **Corrected Table 3**:
Explicit jet-polynomial formulas for the first three Abel chain equations `A_1, A_2, A_3`
(correcting `A_1 = u_1 + k u^3` and `A_3` in Table 3 of `arXiv:2104.04800v2`). -/
theorem table3_abel_equations (k : ℝ) (p : JetPoint) :
    abelPoly k 1 p = jetU 1 p + k * (jetU 0 p) ^ 3 ∧
    abelPoly k 2 p = jetU 2 p + k ^ 2 * (jetU 0 p) ^ 5 + 4 * k * (jetU 0 p) ^ 2 * jetU 1 p ∧
    abelPoly k 3 p =
      jetU 3 p + 5 * k * (jetU 0 p) ^ 2 * jetU 2 p + 8 * k * jetU 0 p * (jetU 1 p) ^ 2 +
        9 * k ^ 2 * (jetU 0 p) ^ 4 * jetU 1 p + k ^ 3 * (jetU 0 p) ^ 7 := by
  have hA1 : abelPoly k 1 = fun q ↦ jetU 1 q + k * (jetU 0 q) ^ 3 := by
    ext q
    rw [abelPoly_succ, abelPoly_zero]
    change totalDeriv 0 (jetU 0) q + k * (jetU 0 q) ^ 2 * jetU 0 q = _
    rw [totalDeriv_jetU (le_refl 0)]
    ring
  have hA2 : abelPoly k 2 =
      fun q ↦ jetU 2 q + k ^ 2 * (jetU 0 q) ^ 5 + 4 * k * (jetU 0 q) ^ 2 * jetU 1 q := by
    ext q
    rw [abelPoly_succ, hA1]
    have hd1 := diffAt_jetU_coords 1 q
    have hd0_3 := diffAt_pow_jetU_coords 0 3 q
    rw [totalDeriv_add 1 hd1.1 (hd0_3.1.const_mul k) (fun l _ ↦ hd1.2 l)
      (fun l _ ↦ (hd0_3.2 l).const_mul k)]
    rw [totalDeriv_jetU (by omega : 1 ≤ 1), totalDeriv_const_mul' 1 k,
      totalDeriv_pow_jetU (by omega : 0 ≤ 1) 3]
    norm_num
    ring
  have hA3 : abelPoly k 3 =
      fun q ↦ jetU 3 q + 5 * k * (jetU 0 q) ^ 2 * jetU 2 q + 8 * k * jetU 0 q * (jetU 1 q) ^ 2 +
        9 * k ^ 2 * (jetU 0 q) ^ 4 * jetU 1 q + k ^ 3 * (jetU 0 q) ^ 7 := by
    ext q
    rw [abelPoly_succ, hA2]
    have hd2 := diffAt_jetU_coords 2 q
    have hd0_5 := diffAt_pow_jetU_coords 0 5 q
    have hd0_2 := diffAt_pow_jetU_coords 0 2 q
    have hd1 := diffAt_jetU_coords 1 q
    have ha1 : DifferentiableAt ℝ (fun s ↦ jetU 2 (s, q.2) + k ^ 2 * (jetU 0 (s, q.2)) ^ 5) q.1 ∧
        ∀ l : ℕ, DifferentiableAt ℝ
          (fun x ↦ jetU 2 (q.1, Function.update q.2 l x) +
            k ^ 2 * (jetU 0 (q.1, Function.update q.2 l x)) ^ 5) (q.2 l) :=
      ⟨hd2.1.add (hd0_5.1.const_mul (k ^ 2)), fun l ↦ (hd2.2 l).add ((hd0_5.2 l).const_mul (k ^ 2))⟩
    have ht2 :
        DifferentiableAt ℝ (fun s ↦ (4 * k) * ((jetU 0 (s, q.2)) ^ 2 * jetU 1 (s, q.2))) q.1 ∧
        ∀ l : ℕ, DifferentiableAt ℝ
          (fun x ↦ (4 * k) * ((jetU 0 (q.1, Function.update q.2 l x)) ^ 2 *
            jetU 1 (q.1, Function.update q.2 l x))) (q.2 l) :=
      ⟨(hd0_2.1.mul hd1.1).const_mul (4 * k),
        fun l ↦ ((hd0_2.2 l).mul (hd1.2 l)).const_mul (4 * k)⟩
    have hrewrite :
        (fun r ↦ jetU 2 r + k ^ 2 * (jetU 0 r) ^ 5 + 4 * k * (jetU 0 r) ^ 2 * jetU 1 r) =
        fun r ↦ (jetU 2 r + k ^ 2 * (jetU 0 r) ^ 5) + (4 * k) * ((jetU 0 r) ^ 2 * jetU 1 r) := by
      ext r; ring
    rw [hrewrite, totalDeriv_add 2 ha1.1 ht2.1 (fun l _ ↦ ha1.2 l) (fun l _ ↦ ht2.2 l),
      totalDeriv_add 2 hd2.1 (hd0_5.1.const_mul (k ^ 2)) (fun l _ ↦ hd2.2 l)
        (fun l _ ↦ (hd0_5.2 l).const_mul (k ^ 2))]
    rw [totalDeriv_jetU (by omega : 2 ≤ 2), totalDeriv_const_mul' 2 (k ^ 2),
      totalDeriv_pow_jetU (by omega : 0 ≤ 2) 5, totalDeriv_const_mul' 2 (4 * k),
      totalDeriv_mul 2 hd0_2.1 hd1.1 (fun l _ ↦ hd0_2.2 l) (fun l _ ↦ hd1.2 l),
      totalDeriv_pow_jetU (by omega : 0 ≤ 2) 2, totalDeriv_jetU (by omega : 1 ≤ 2)]
    norm_num
    ring
  exact ⟨congrFun hA1 p, congrFun hA2 p, congrFun hA3 p⟩

/-- **Eq. (55) and Corrected Table 4**:
Explicit general solutions of the first three Abel chain equations `A_1 = 0, A_2 = 0, A_3 = 0`
(with the corrected `30 C_2 C_3 t^2` coefficient in the `n = 3` denominator). Each formula holds
on any open set `s` where the denominator is positive, without requiring `0 < T_{n-1}(t)`. -/
theorem table4_abel_general_solutions (k C₁ C₂ C₃ : ℝ) :
    (∀ {s : Set ℝ}, IsOpen s → ∀ {t : ℝ}, t ∈ s →
      (∀ τ ∈ s, 0 < 2 * k * τ + C₁) →
      let u := fun τ ↦ (2 * k * τ + C₁) ^ (-1 / (2 : ℝ))
      (u t) ^ 2 = 1 / (2 * k * t + C₁) ∧ abelPoly k 1 (jetOf u t) = 0) ∧
    (∀ {s : Set ℝ}, IsOpen s → ∀ {t : ℝ}, t ∈ s →
      (∀ τ ∈ s, 0 < 2 * k * (τ + C₂) ^ 3 + 3 * C₁) →
      let u := fun τ ↦ (τ + C₂) * ((2 * k * (τ + C₂) ^ 3 + 3 * C₁) / 3) ^ (-1 / (2 : ℝ))
      (u t) ^ 2 = 3 * (t + C₂) ^ 2 / (2 * k * (t + C₂) ^ 3 + 3 * C₁) ∧
        abelPoly k 2 (jetOf u t) = 0) ∧
    (∀ {s : Set ℝ}, IsOpen s → ∀ {t : ℝ}, t ∈ s →
      (∀ τ ∈ s, 0 < k * (6 * τ ^ 5 + 15 * C₂ * τ ^ 4 + 10 * (C₂ ^ 2 + 2 * C₃) * τ ^ 3 +
        30 * C₂ * C₃ * τ ^ 2 + 30 * C₃ ^ 2 * τ) + 15 * C₁) →
      let D₃ := fun τ ↦ k * (6 * τ ^ 5 + 15 * C₂ * τ ^ 4 + 10 * (C₂ ^ 2 + 2 * C₃) * τ ^ 3 +
        30 * C₂ * C₃ * τ ^ 2 + 30 * C₃ ^ 2 * τ) + 15 * C₁
      let u := fun τ ↦ (τ ^ 2 + C₂ * τ + C₃) * (D₃ τ / 15) ^ (-1 / (2 : ℝ))
      (u t) ^ 2 = 15 * (t ^ 2 + C₂ * t + C₃) ^ 2 / D₃ t ∧ abelPoly k 3 (jetOf u t) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- n = 1
    intro s hs_open t ht hD_pos
    let D : ℝ → ℝ := fun τ ↦ 2 * k * τ + C₁
    have hT_eq : genPolyT 1 (fun _ ↦ 0) = fun _ ↦ (1 : ℝ) := by ext τ; simp [genPolyT_def]
    have hD_cd : ContDiffOn ℝ 2 D s :=
      ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
    have hD_d : ∀ τ ∈ s,
        HasDerivAt D (k * ((2 : ℕ) : ℝ) * (genPolyT 1 (fun _ ↦ 0) τ) ^ ((2 : ℕ) : ℝ)) τ := by
      intro τ _
      rw [hT_eq]
      convert ((hasDerivAt_id' τ).const_mul (2 * k)).add_const C₁ using 1
      norm_num
      ring
    have hgen := theorem3_generalSolution_nat k 2 (by norm_num) (le_refl 1) (fun _ ↦ 0) hs_open
      hD_cd hD_pos hD_d ht
    have hfun : (fun τ ↦ (2 * k * τ + C₁) ^ (-1 / (2 : ℝ))) =
        fun τ ↦ genPolyT 1 (fun _ ↦ 0) τ * (D τ) ^ (-1 / ((2 : ℕ) : ℝ)) := by
      ext τ; rw [hT_eq, one_mul, Nat.cast_ofNat]
    have h2 : abelPoly k 1 (jetOf (fun τ ↦ (2 * k * τ + C₁) ^ (-1 / (2 : ℝ))) t) = 0 := by
      simpa only [abelPoly, hfun, Nat.cast_ofNat] using hgen.2
    have h1 := hgen.1
    rw [congrFun hfun.symm t, hT_eq, Nat.cast_ofNat, Real.rpow_two, Real.rpow_two] at h1
    dsimp only [D] at h1
    simp only [one_pow] at h1
    exact ⟨h1, h2⟩
  · -- n = 2
    intro s hs_open t ht hD_pos
    let C : ℕ → ℝ := fun r ↦ if r = 2 then C₂ else 0
    let D : ℝ → ℝ := fun τ ↦ (2 * k * (τ + C₂) ^ 3 + 3 * C₁) / 3
    have hT_eq : genPolyT 2 C = fun τ ↦ τ + C₂ := by
      ext τ; simp [genPolyT_def, C]
    have hD_cd : ContDiffOn ℝ 3 D s :=
      ((((contDiff_const.mul (((contDiff_id (𝕜 := ℝ)).add contDiff_const).pow 3)).add
        contDiff_const).div_const 3)).contDiffOn
    have hD_d : ∀ τ ∈ s,
        HasDerivAt D (k * ((2 : ℕ) : ℝ) * (genPolyT 2 C τ) ^ ((2 : ℕ) : ℝ)) τ := by
      intro τ _
      rw [hT_eq]
      have hd1 : HasDerivAt (fun τ : ℝ ↦ (τ + C₂) ^ 3) (3 * (τ + C₂) ^ 2) τ := by
        convert ((hasDerivAt_id' τ).add_const C₂).pow 3 using 1
        norm_num
      convert ((hd1.const_mul (2 * k)).add_const (3 * C₁)).div_const 3 using 1
      rw [Nat.cast_ofNat, Real.rpow_two]
      ring
    have hgen := theorem3_generalSolution_nat k 2 (by norm_num) (by omega : 1 ≤ 2) C hs_open
      hD_cd (fun τ hτ ↦ by dsimp only [D]; linarith [hD_pos τ hτ]) hD_d ht
    have hfun :
        (fun τ ↦ (τ + C₂) * ((2 * k * (τ + C₂) ^ 3 + 3 * C₁) / 3) ^ (-1 / (2 : ℝ))) =
        fun τ ↦ genPolyT 2 C τ * (D τ) ^ (-1 / ((2 : ℕ) : ℝ)) := by
      ext τ; rw [hT_eq, Nat.cast_ofNat]
    have h2 : abelPoly k 2
        (jetOf (fun τ ↦ (τ + C₂) * ((2 * k * (τ + C₂) ^ 3 + 3 * C₁) / 3) ^ (-1 / (2 : ℝ))) t) =
        0 := by
      simpa only [abelPoly, hfun, Nat.cast_ofNat] using hgen.2
    have h1 := hgen.1
    rw [congrFun hfun.symm t, hT_eq, Nat.cast_ofNat, Real.rpow_two, Real.rpow_two] at h1
    dsimp only [D] at h1
    refine ⟨?_, h2⟩
    rw [h1]
    have h3 : (3 : ℝ) ≠ 0 := by norm_num
    field_simp [h3]
  · -- n = 3 (corrected denominator)
    intro s hs_open t ht hD_pos
    let C : ℕ → ℝ := fun r ↦ if r = 2 then C₂ else C₃
    let D₃ : ℝ → ℝ := fun τ ↦ k * (6 * τ ^ 5 + 15 * C₂ * τ ^ 4 + 10 * (C₂ ^ 2 + 2 * C₃) * τ ^ 3 +
      30 * C₂ * C₃ * τ ^ 2 + 30 * C₃ ^ 2 * τ) + 15 * C₁
    let D : ℝ → ℝ := fun τ ↦ D₃ τ / 15
    have hT_eq : genPolyT 3 C = fun τ ↦ τ ^ 2 + C₂ * τ + C₃ := by
      ext τ; simp [genPolyT_def, C, show Icc 2 3 = {2, 3} by decide]; ring
    have hD_cd : ContDiffOn ℝ 4 D s := by
      have hp : ContDiff ℝ 4
          (fun τ : ℝ ↦ 6 * τ ^ 5 + 15 * C₂ * τ ^ 4 + 10 * (C₂ ^ 2 + 2 * C₃) * τ ^ 3 +
            30 * C₂ * C₃ * τ ^ 2 + 30 * C₃ ^ 2 * τ) :=
        (((((contDiff_const.mul ((contDiff_id (𝕜 := ℝ)).pow 5)).add
          (contDiff_const.mul ((contDiff_id (𝕜 := ℝ)).pow 4))).add
          (contDiff_const.mul ((contDiff_id (𝕜 := ℝ)).pow 3))).add
          (contDiff_const.mul ((contDiff_id (𝕜 := ℝ)).pow 2))).add
          (contDiff_const.mul contDiff_id))
      exact (((contDiff_const.mul hp).add contDiff_const).div_const 15).contDiffOn
    have hD_d : ∀ τ ∈ s,
        HasDerivAt D (k * ((2 : ℕ) : ℝ) * (genPolyT 3 C τ) ^ ((2 : ℕ) : ℝ)) τ := by
      intro τ _
      rw [hT_eq]
      have hd1 := (((((hasDerivAt_poly_term 6 5 τ).add (hasDerivAt_poly_term (15 * C₂) 4 τ)).add
        (hasDerivAt_poly_term (10 * (C₂ ^ 2 + 2 * C₃)) 3 τ)).add
        (hasDerivAt_poly_term (30 * C₂ * C₃) 2 τ)).add
        ((hasDerivAt_id' τ).const_mul (30 * C₃ ^ 2))).const_mul k
      convert ((hd1.add_const (15 * C₁)).div_const 15) using 1
      rw [Nat.cast_ofNat, Real.rpow_two]
      norm_num
      ring
    have hgen := theorem3_generalSolution_nat k 2 (by norm_num) (by omega : 1 ≤ 3) C hs_open
      hD_cd (fun τ hτ ↦ by dsimp only [D]; linarith [hD_pos τ hτ]) hD_d ht
    have hfun :
        (fun τ ↦ (τ ^ 2 + C₂ * τ + C₃) * (D₃ τ / 15) ^ (-1 / (2 : ℝ))) =
        fun τ ↦ genPolyT 3 C τ * (D τ) ^ (-1 / ((2 : ℕ) : ℝ)) := by
      ext τ; rw [hT_eq, Nat.cast_ofNat]
    have h2 : abelPoly k 3
        (jetOf (fun τ ↦ (τ ^ 2 + C₂ * τ + C₃) * (D₃ τ / 15) ^ (-1 / (2 : ℝ))) t) = 0 := by
      simpa only [abelPoly, hfun, Nat.cast_ofNat] using hgen.2
    have h1 := hgen.1
    rw [congrFun hfun.symm t, hT_eq, Nat.cast_ofNat, Real.rpow_two, Real.rpow_two] at h1
    dsimp only [D, D₃] at h1
    refine ⟨?_, h2⟩
    rw [h1]
    have h15 : (15 : ℝ) ≠ 0 := by norm_num
    field_simp [h15]

/-! ### 2. Fractional-Exponent Example `k = 4, m = 1/2, n = 3` (Section 7) -/

/-- Chain polynomials `P_n = (D_t + 4 u^{1/2})^n(u)` for the Section 7 example
(`k = 4, m = 1/2`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def exampleHalfPoly (n : ℕ) (p : JetPoint) : ℝ :=
  chainPoly 4 (1 / 2) n p

theorem exampleHalfPoly_def (n : ℕ) (p : JetPoint) :
    exampleHalfPoly n p = chainPoly 4 (1 / 2) n p := rfl

/-- **Eq. (56)**: Explicit expansion of `P_0, P_1, P_2` and
`√u_0 * P_3 = √u_0 u_3 + 14 u_0 u_2 + 5 u_1^2 + 72 u_0 √u_0 u_1 + 64 u_0^3` for `u_0 > 0`. -/
theorem exampleHalf_ode_eq {p : JetPoint} (hu0 : 0 < jetU 0 p) :
    exampleHalfPoly 0 p = jetU 0 p ∧
    exampleHalfPoly 1 p = jetU 1 p + 4 * jetU 0 p * Real.sqrt (jetU 0 p) ∧
    exampleHalfPoly 2 p = jetU 2 p + 10 * jetU 1 p * Real.sqrt (jetU 0 p) + 16 * (jetU 0 p) ^ 2 ∧
    Real.sqrt (jetU 0 p) * exampleHalfPoly 3 p =
      Real.sqrt (jetU 0 p) * jetU 3 p + 14 * jetU 0 p * jetU 2 p + 5 * (jetU 1 p) ^ 2 +
        72 * jetU 0 p * Real.sqrt (jetU 0 p) * jetU 1 p + 64 * (jetU 0 p) ^ 3 := by
  have hP1 : ∀ {q : JetPoint}, 0 < jetU 0 q →
      exampleHalfPoly 1 q = jetU 1 q + 4 * jetU 0 q * Real.sqrt (jetU 0 q) := by
    intro q hq0
    unfold exampleHalfPoly
    rw [chainPoly_succ, chainPoly_zero, totalDeriv_jetU (le_refl 0),
      ← Real.sqrt_eq_rpow]
    ring
  have hP2 : ∀ {q : JetPoint}, 0 < jetU 0 q →
      exampleHalfPoly 2 q =
        jetU 2 q + 10 * jetU 1 q * Real.sqrt (jetU 0 q) + 16 * (jetU 0 q) ^ 2 := by
    intro q hq0
    unfold exampleHalfPoly
    rw [chainPoly_succ]
    change totalDeriv 1 (exampleHalfPoly 1) q +
      4 * (jetU 0 q) ^ (1 / 2 : ℝ) * exampleHalfPoly 1 q = _
    rw [hP1 hq0, ← Real.sqrt_eq_rpow]
    simp only [totalDeriv_def, partialT_def, partialU_def]
    have hpt : deriv (fun s ↦ exampleHalfPoly 1 (s, q.2)) q.1 = 0 := by
      have hc : (fun s ↦ exampleHalfPoly 1 (s, q.2)) = fun _ ↦ exampleHalfPoly 1 q := by
        ext s; exact chainPoly_indep_t 4 (1 / 2) 1 s q.1 q.2
      rw [hc, deriv_const]
    have hpu0 : deriv (fun x ↦ exampleHalfPoly 1 (q.1, Function.update q.2 0 x)) (q.2 0) =
        6 * Real.sqrt (q.2 0) := by
      have hev : (fun x ↦ exampleHalfPoly 1 (q.1, Function.update q.2 0 x)) =ᶠ[nhds (q.2 0)]
          fun x ↦ q.2 1 + 4 * x * Real.sqrt x := by
        filter_upwards [eventually_gt_nhds hq0] with x hx
        have hx0 : 0 < jetU 0 (q.1, Function.update q.2 0 x) := by simpa [jetU_def] using hx
        rw [hP1 hx0]
        simp [jetU_def]
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun x : ℝ ↦ q.2 1 + 4 * x * Real.sqrt x)
          (0 + (4 * 1 * Real.sqrt (q.2 0) +
            4 * (q.2 0) * (1 / (2 * Real.sqrt (q.2 0))))) (q.2 0) :=
        (hasDerivAt_const (q.2 0) (q.2 1)).add
          (((hasDerivAt_id' (q.2 0)).const_mul 4).mul (Real.hasDerivAt_sqrt (ne_of_gt hq0)))
      rw [hd.deriv]
      have hsq_ne : Real.sqrt (q.2 0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq0)
      have hsq_mul : Real.sqrt (q.2 0) * Real.sqrt (q.2 0) = q.2 0 :=
        Real.mul_self_sqrt (le_of_lt hq0)
      field_simp [hsq_ne]
      linarith [hsq_mul]
    have hpu1 : deriv (fun x ↦ exampleHalfPoly 1 (q.1, Function.update q.2 1 x)) (q.2 1) = 1 := by
      have hfn : (fun x ↦ exampleHalfPoly 1 (q.1, Function.update q.2 1 x)) =
          fun x ↦ x + 4 * q.2 0 * Real.sqrt (q.2 0) := by
        ext x
        rw [hP1 (by simpa [jetU_def] using hq0)]
        simp [jetU_def]
      rw [hfn]
      simp
    rw [hpt, zero_add, Finset.sum_range_succ, Finset.sum_range_one, hpu0, hpu1]
    have hsq_mul : Real.sqrt (q.2 0) * Real.sqrt (q.2 0) = q.2 0 :=
      Real.mul_self_sqrt (le_of_lt hq0)
    change q.2 1 * (6 * Real.sqrt (q.2 0)) + q.2 2 * 1 +
      4 * Real.sqrt (q.2 0) * (q.2 1 + 4 * q.2 0 * Real.sqrt (q.2 0)) =
      q.2 2 + 10 * q.2 1 * Real.sqrt (q.2 0) + 16 * (q.2 0) ^ 2
    calc
      q.2 1 * (6 * Real.sqrt (q.2 0)) + q.2 2 * 1 +
          4 * Real.sqrt (q.2 0) * (q.2 1 + 4 * q.2 0 * Real.sqrt (q.2 0))
        = q.2 2 + 10 * q.2 1 * Real.sqrt (q.2 0) +
            16 * q.2 0 * (Real.sqrt (q.2 0) * Real.sqrt (q.2 0)) := by ring
      _ = q.2 2 + 10 * q.2 1 * Real.sqrt (q.2 0) + 16 * (q.2 0) ^ 2 := by rw [hsq_mul]; ring
  refine ⟨rfl, hP1 hu0, hP2 hu0, ?_⟩
  unfold exampleHalfPoly
  rw [chainPoly_succ]
  change Real.sqrt (jetU 0 p) *
    (totalDeriv 2 (exampleHalfPoly 2) p + 4 * (jetU 0 p) ^ (1 / 2 : ℝ) * exampleHalfPoly 2 p) = _
  rw [hP2 hu0, ← Real.sqrt_eq_rpow]
  simp only [totalDeriv_def, partialT_def, partialU_def]
  have hpt : deriv (fun s ↦ exampleHalfPoly 2 (s, p.2)) p.1 = 0 := by
    have hc : (fun s ↦ exampleHalfPoly 2 (s, p.2)) = fun _ ↦ exampleHalfPoly 2 p := by
      ext s; exact chainPoly_indep_t 4 (1 / 2) 2 s p.1 p.2
    rw [hc, deriv_const]
  have hpu0 : deriv (fun x ↦ exampleHalfPoly 2 (p.1, Function.update p.2 0 x)) (p.2 0) =
      5 * p.2 1 / Real.sqrt (p.2 0) + 32 * p.2 0 := by
    have hev : (fun x ↦ exampleHalfPoly 2 (p.1, Function.update p.2 0 x)) =ᶠ[nhds (p.2 0)]
        fun x ↦ p.2 2 + 10 * p.2 1 * Real.sqrt x + 16 * x ^ 2 := by
      filter_upwards [eventually_gt_nhds hu0] with x hx
      rw [hP2 (by simpa [jetU_def] using hx)]
      simp [jetU_def]
    rw [hev.deriv_eq]
    have hsqrt_p : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (p.2 0))) (p.2 0) :=
      Real.hasDerivAt_sqrt (ne_of_gt hu0)
    have hd1 : HasDerivAt (fun x : ℝ ↦ p.2 2 + 10 * p.2 1 * Real.sqrt x)
        (0 + (10 * p.2 1) * (1 / (2 * Real.sqrt (p.2 0)))) (p.2 0) :=
      (hasDerivAt_const (p.2 0) (p.2 2)).add (hsqrt_p.const_mul (10 * p.2 1))
    have hd2 : HasDerivAt (fun x : ℝ ↦ 16 * x ^ 2) (16 * (2 * p.2 0)) (p.2 0) := by
      convert (hasDerivAt_pow 2 (p.2 0)).const_mul 16 using 1
      norm_num
    have hd12 : HasDerivAt (fun x : ℝ ↦ p.2 2 + 10 * p.2 1 * Real.sqrt x + 16 * x ^ 2)
        ((0 + (10 * p.2 1) * (1 / (2 * Real.sqrt (p.2 0)))) + 16 * (2 * p.2 0)) (p.2 0) :=
      hd1.add hd2
    rw [hd12.deriv]
    have hsq_ne : Real.sqrt (p.2 0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu0)
    field_simp [hsq_ne]
    ring
  have hpu1 : deriv (fun x ↦ exampleHalfPoly 2 (p.1, Function.update p.2 1 x)) (p.2 1) =
      10 * Real.sqrt (p.2 0) := by
    have hfn : (fun x ↦ exampleHalfPoly 2 (p.1, Function.update p.2 1 x)) =
        fun x ↦ p.2 2 + 10 * x * Real.sqrt (p.2 0) + 16 * (p.2 0) ^ 2 := by
      ext x; rw [hP2 (by simpa [jetU_def] using hu0)]; simp [jetU_def]
    rw [hfn]
    have hd1 : HasDerivAt (fun x : ℝ ↦ p.2 2 + 10 * x * Real.sqrt (p.2 0))
        (0 + (10 * 1) * Real.sqrt (p.2 0)) (p.2 1) :=
      (hasDerivAt_const (p.2 1) (p.2 2)).add
        (((hasDerivAt_id' (p.2 1)).const_mul 10).mul_const (Real.sqrt (p.2 0)))
    rw [(hd1.add_const _).deriv]
    ring
  have hpu2 : deriv (fun x ↦ exampleHalfPoly 2 (p.1, Function.update p.2 2 x)) (p.2 2) = 1 := by
    have hfn : (fun x ↦ exampleHalfPoly 2 (p.1, Function.update p.2 2 x)) =
        fun x ↦ x + 10 * p.2 1 * Real.sqrt (p.2 0) + 16 * (p.2 0) ^ 2 := by
      ext x; rw [hP2 (by simpa [jetU_def] using hu0)]; simp [jetU_def]
    rw [hfn]
    simp
  rw [hpt, zero_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hpu0, hpu1, hpu2]
  have hsq_ne : Real.sqrt (p.2 0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu0)
  have hsq2 : Real.sqrt (p.2 0) ^ 2 = p.2 0 := Real.sq_sqrt (le_of_lt hu0)
  change Real.sqrt (p.2 0) *
      (p.2 1 * (5 * p.2 1 / Real.sqrt (p.2 0) + 32 * p.2 0) +
        p.2 2 * (10 * Real.sqrt (p.2 0)) + p.2 3 * 1 +
        4 * Real.sqrt (p.2 0) * (p.2 2 + 10 * p.2 1 * Real.sqrt (p.2 0) + 16 * (p.2 0) ^ 2)) =
    Real.sqrt (p.2 0) * p.2 3 + 14 * p.2 0 * p.2 2 + 5 * (p.2 1) ^ 2 +
      72 * p.2 0 * Real.sqrt (p.2 0) * p.2 1 + 64 * (p.2 0) ^ 3
  field_simp [hsq_ne]
  linear_combination (14 * p.2 2 + 40 * Real.sqrt (p.2 0) * p.2 1 + 64 * p.2 0 ^ 2) * hsq2

/-- **Eq. (58)**:
Explicit formulas and `A_3(ρ_{3,i}) / ρ_{3,i} = u_1 / u_0 - 2 √u_0` identity for the three
generalized symmetry characteristics of the Section 7 equation `P_3 = 0`. -/
theorem exampleHalf_symmetries {p : JetPoint} (hu0 : 0 < jetU 0 p)
    (hP2 : 0 < exampleHalfPoly 2 p) (hP3 : exampleHalfPoly 3 p = 0) :
    let t := jetT p
    let u := jetU 0 p
    let P0 := exampleHalfPoly 0 p
    let P1 := exampleHalfPoly 1 p
    let P2 := exampleHalfPoly 2 p
    symCharacteristic 4 (1 / 2) 3 3 p =
      u * (P2) ^ (-1 / 2 : ℝ) * (P2 * t ^ 2 / 2 - P1 * t + P0) ∧
    symCharacteristic 4 (1 / 2) 3 2 p =
      u * (P2) ^ (-1 / 2 : ℝ) * (P2 * t - P1) ∧
    symCharacteristic 4 (1 / 2) 3 1 p =
      u * (P2) ^ (1 / 2 : ℝ) ∧
    ∀ i ∈ Icc 1 3, symPolyH 4 (1 / 2) 3 i p ≠ 0 →
      restrictedTotalDeriv 4 (1 / 2) 3 (symCharacteristic 4 (1 / 2) 3 i) p /
        symCharacteristic 4 (1 / 2) 3 i p =
      jetU 1 p / jetU 0 p - 2 * Real.sqrt (jetU 0 p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [symCharacteristic_def, symPolyH_def, exampleHalfPoly,
      show Icc 1 3 = {1, 2, 3} by decide]
    norm_num [Nat.factorial]
    left
    ring
  · simp only [symCharacteristic_def, symPolyH_def, exampleHalfPoly,
      show Icc 1 2 = {1, 2} by decide]
    norm_num [Nat.factorial]
    left
    ring
  · rw [symCharacteristic_one 4 (1 / 2) 3 (ne_of_gt hP2)]
    rfl
  · intro i hi hHi
    simp only [mem_Icc] at hi
    rw [restrictedTotalDeriv_symCharacteristic_div 4 (1 / 2) hi.1 hi.2 hu0 hP2 hP3 hHi,
      ← Real.sqrt_eq_rpow]
    ring

/-- **Corrected Eq. (59) and `S_2(t)`**:
Explicit formulas for `I_{(3;3)} = t^2 / 2 - (P_1 / P_2) t + P_0 / P_2`,
`I_{(3;2)} = t - P_1 / P_2`, and `S_2(t) = -t^2 / 2 + t c_{(3;2)} - c_{(3;3)}`. -/
theorem exampleHalf_firstIntegrals_2_3 {p : JetPoint} (hP2 : exampleHalfPoly 2 p ≠ 0)
    (c : ℕ → ℝ) :
    firstIntegral 4 (1 / 2) 3 3 p =
      (jetT p) ^ 2 / 2 - (exampleHalfPoly 1 p / exampleHalfPoly 2 p) * jetT p +
        exampleHalfPoly 0 p / exampleHalfPoly 2 p ∧
    firstIntegral 4 (1 / 2) 3 2 p =
      jetT p - exampleHalfPoly 1 p / exampleHalfPoly 2 p ∧
    polyS 3 c (jetT p) = -(jetT p) ^ 2 / 2 + jetT p * c 2 - c 3 := by
  have hP2' : chainPoly 4 (1 / 2) 2 p ≠ 0 := hP2
  refine ⟨?_, ?_, ?_⟩
  · rw [firstIntegral_eq_sum 4 (1 / 2) 3 3 p]
    simp only [exampleHalfPoly, show Icc 1 3 = {1, 2, 3} by decide]
    norm_num [Nat.factorial]
    field_simp [hP2']
    ring
  · rw [firstIntegral_eq_sum 4 (1 / 2) 3 2 p]
    simp only [exampleHalfPoly, show Icc 1 2 = {1, 2} by decide]
    norm_num [Nat.factorial]
    field_simp [hP2']
    ring
  · rw [polyS_def]
    simp only [show Icc 2 3 = {2, 3} by decide]
    norm_num [Nat.factorial]
    ring

/-- **Corrected Section 7 Quadrature First Integral `I_{(3;1)}`**:
On `{t | -t^2 / 2 + c_2 t - c_3 > 0}`, the corrected quadrature function
`F(t) = -(t - c_2) J(t) + √2 (c_3 - c_2^2 / 2) arctan((t - c_2) / (√2 J(t)))`
(with `J(t) = √(-t^2 / 2 + c_2 t - c_3)`) satisfies `F'(t) = -2 √S_2(t) = -4 (1/2) (S_2(t))^{1/2}`,
so `I_{(3;1)} = (1 / √u - t + I_{(3;2)}) J +
  √2 (I_{(3;3)} - I_{(3;2)}^2 / 2) arctan((t - I_{(3;2)}) / (√2 J))`
is the exact remaining first integral of `P_3 = 0`. -/
theorem exampleHalf_firstIntegral_1_quadrature (c₂ c₃ t : ℝ)
    (hS : 0 < -t ^ 2 / 2 + c₂ * t - c₃) :
    let S₂ := fun τ : ℝ ↦ -τ ^ 2 / 2 + c₂ * τ - c₃
    let J := fun τ : ℝ ↦ Real.sqrt (S₂ τ)
    let F := fun τ : ℝ ↦
      -(τ - c₂) * J τ +
        Real.sqrt 2 * (c₃ - c₂ ^ 2 / 2) * Real.arctan ((τ - c₂) / (Real.sqrt 2 * J τ))
    HasDerivAt F (-4 * (1 / 2 : ℝ) * (S₂ t) ^ (1 / 2 : ℝ)) t := by
  dsimp only
  let S₂ := fun τ : ℝ ↦ -τ ^ 2 / 2 + c₂ * τ - c₃
  let J := fun τ : ℝ ↦ Real.sqrt (S₂ τ)
  have hS_d : ∀ τ : ℝ, HasDerivAt S₂ (-τ + c₂) τ := by
    intro τ
    have hd1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-τ) τ := by
      convert ((hasDerivAt_pow 2 τ).neg).div_const 2 using 1
      ring
    convert (hd1.add ((hasDerivAt_id' τ).const_mul c₂)).sub_const c₃ using 1
    ring
  have hJ_pos : 0 < J t := Real.sqrt_pos.mpr hS
  have hJ_ne : J t ≠ 0 := ne_of_gt hJ_pos
  have hJ_sq : J t * J t = S₂ t := Real.mul_self_sqrt (le_of_lt hS)
  have hJ_d : HasDerivAt J ((-t + c₂) * (2 * J t)⁻¹) t :=
    (hS_d t).sqrt (ne_of_gt hS)
  have hterm1 : HasDerivAt (fun τ : ℝ ↦ -(τ - c₂) * J τ)
      (-1 * J t + -(t - c₂) * ((-t + c₂) * (2 * J t)⁻¹)) t :=
    (((hasDerivAt_id' t).sub_const c₂).neg).mul hJ_d
  let w := fun τ : ℝ ↦ (τ - c₂) / (Real.sqrt 2 * J τ)
  have hrt2_ne : Real.sqrt 2 ≠ 0 := by norm_num
  have hden_ne : Real.sqrt 2 * J t ≠ 0 := mul_ne_zero hrt2_ne hJ_ne
  have hw_d : HasDerivAt w
      ((1 * (Real.sqrt 2 * J t) - (t - c₂) * (Real.sqrt 2 * ((-t + c₂) * (2 * J t)⁻¹))) /
        (Real.sqrt 2 * J t) ^ 2) t :=
    ((hasDerivAt_id' t).sub_const c₂).div (hJ_d.const_mul (Real.sqrt 2)) hden_ne
  have hterm2 :
      HasDerivAt (fun τ : ℝ ↦ Real.sqrt 2 * (c₃ - c₂ ^ 2 / 2) * Real.arctan (w τ))
        ((Real.sqrt 2 * (c₃ - c₂ ^ 2 / 2)) *
          ((1 + (w t) ^ 2)⁻¹ *
            ((1 * (Real.sqrt 2 * J t) - (t - c₂) * (Real.sqrt 2 * ((-t + c₂) * (2 * J t)⁻¹))) /
              (Real.sqrt 2 * J t) ^ 2))) t := by
    convert (hw_d.arctan).const_mul (Real.sqrt 2 * (c₃ - c₂ ^ 2 / 2)) using 1
    ring
  convert hterm1.add hterm2 using 1
  rw [← Real.sqrt_eq_rpow]
  dsimp only [w]
  change -4 * (1 / 2) * J t =
    -1 * J t + -(t - c₂) * ((-t + c₂) * (2 * J t)⁻¹) +
      Real.sqrt 2 * (c₃ - c₂ ^ 2 / 2) *
        ((1 + ((t - c₂) / (Real.sqrt 2 * J t)) ^ 2)⁻¹ *
          ((1 * (Real.sqrt 2 * J t) - (t - c₂) * (Real.sqrt 2 * ((-t + c₂) * (2 * J t)⁻¹))) /
            (Real.sqrt 2 * J t) ^ 2))
  have h1w_ne : 1 + ((t - c₂) / (Real.sqrt 2 * J t)) ^ 2 ≠ 0 := by positivity
  have hnum_ne : (Real.sqrt 2 * J t) ^ 2 + (t - c₂) ^ 2 ≠ 0 := by positivity
  have hJ2 : J t ^ 2 = S₂ t := Real.sq_sqrt (le_of_lt hS)
  have hrt2_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hJ_ne, hrt2_ne, h1w_ne, hnum_ne]
  rw [hJ2, hrt2_2]
  dsimp only [S₂]
  ring

/-- Repaired remaining first integral `I_{(3;1)}` of the Section 7 equation `P_3 = 0`
(`k = 4, m = 1/2`), with `1 / √u_0` and `(t - I_{(3;2)}) / (√2 J)` in place of the printed
`√u_0` and `(t - I_{(3;2)}) / J`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def exampleHalfFirstIntegral1 (p : JetPoint) : ℝ :=
  let I32 := firstIntegral 4 (1 / 2) 3 2 p
  let I33 := firstIntegral 4 (1 / 2) 3 3 p
  let J := Real.sqrt |-((jetT p) ^ 2 / 2) + jetT p * I32 - I33|
  (1 / Real.sqrt (jetU 0 p) - jetT p + I32) * J +
    Real.sqrt 2 * (I33 - I32 ^ 2 / 2) * Real.arctan ((jetT p - I32) / (Real.sqrt 2 * J))

theorem exampleHalfFirstIntegral1_def (p : JetPoint) :
    exampleHalfFirstIntegral1 p =
      let I32 := firstIntegral 4 (1 / 2) 3 2 p
      let I33 := firstIntegral 4 (1 / 2) 3 3 p
      let J := Real.sqrt |-((jetT p) ^ 2 / 2) + jetT p * I32 - I33|
      (1 / Real.sqrt (jetU 0 p) - jetT p + I32) * J +
        Real.sqrt 2 * (I33 - I32 ^ 2 / 2) * Real.arctan ((jetT p - I32) / (Real.sqrt 2 * J)) :=
  rfl

/-- **Constancy of the repaired Section 7 first integral `I_{(3;1)}` along solutions of `P_3 = 0`**:
along any `C^3` positive solution `u` of `exampleHalfPoly 3 (jetOf u t) = 0` (`k = 4, m = 1/2`)
on an open preconnected set `s` containing `t₀` with `exampleHalfPoly 2 (jetOf u t) ≠ 0` and
`-t^2 / 2 + c₂ t - c₃ > 0` (where `c₂ = I_{(3;2)}(jetOf u t₀)` and
`c₃ = I_{(3;3)}(jetOf u t₀)`), the explicit repaired first integral
`(1 / √u(t) - t + c₂) J(t) + √2 (c₃ - c₂^2 / 2) arctan((t - c₂) / (√2 J(t)))` is constant on `s`
(directly connecting `exampleHalf_firstIntegral_1_quadrature` and
`theorem3_solution_representation`). -/
theorem exampleHalf_firstIntegral_1_const_on_solution {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conn : IsPreconnected s) {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ 3 u s)
    (hu_pos : ∀ t ∈ s, 0 < u t)
    (hP2 : ∀ t ∈ s, exampleHalfPoly 2 (jetOf u t) ≠ 0)
    (hP3 : ∀ t ∈ s, exampleHalfPoly 3 (jetOf u t) = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hS : ∀ t ∈ s,
      0 < -t ^ 2 / 2 +
        firstIntegral 4 (1 / 2) 3 2 (jetOf u t₀) * t -
        firstIntegral 4 (1 / 2) 3 3 (jetOf u t₀))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    let c₂ := firstIntegral 4 (1 / 2) 3 2 (jetOf u t₀)
    let c₃ := firstIntegral 4 (1 / 2) 3 3 (jetOf u t₀)
    let J := fun τ : ℝ ↦ Real.sqrt (-τ ^ 2 / 2 + c₂ * τ - c₃)
    let I₁ := fun τ : ℝ ↦
      (1 / Real.sqrt (u τ) - τ + c₂) * J τ +
        Real.sqrt 2 * (c₃ - c₂ ^ 2 / 2) * Real.arctan ((τ - c₂) / (Real.sqrt 2 * J τ))
    I₁ t₁ = I₁ t₂ := by
  dsimp only
  let c₂ : ℝ := firstIntegral 4 (1 / 2) 3 2 (jetOf u t₀)
  let c₃ : ℝ := firstIntegral 4 (1 / 2) 3 3 (jetOf u t₀)
  let S₂ := fun τ : ℝ ↦ -τ ^ 2 / 2 + c₂ * τ - c₃
  let J := fun τ : ℝ ↦ Real.sqrt (S₂ τ)
  let F := fun τ : ℝ ↦
    -(τ - c₂) * J τ +
      Real.sqrt 2 * (c₃ - c₂ ^ 2 / 2) * Real.arctan ((τ - c₂) / (Real.sqrt 2 * J τ))
  let Q := fun τ : ℝ ↦ -F τ / 2
  obtain ⟨c, hlevel, hrep⟩ := theorem3_solution_representation 4 (1 / 2) (by omega : 1 ≤ 3)
    hs_open hs_conn hu_cd hu_pos hP2 hP3 ht₀
  have hc₂ : c 2 = c₂ := (hlevel 2 (by simp) t₀ ht₀).symm
  have hc₃ : c 3 = c₃ := (hlevel 3 (by simp) t₀ ht₀).symm
  have hpolyS : ∀ τ : ℝ, polyS 3 c τ = S₂ τ := fun τ ↦ by
    rw [polyS_def, sigmaSign_three, show Icc 2 3 = {2, 3} by decide, sum_pair (by decide),
      hc₂, hc₃]
    dsimp only [S₂]; norm_num; ring
  have hS_pos : ∀ τ ∈ s, 0 < polyS 3 c τ := fun τ hτ ↦ by rw [hpolyS τ]; exact hS τ hτ
  have hQ : ∀ τ ∈ s, HasDerivAt Q ((polyS 3 c τ) ^ (1 / 2 : ℝ)) τ := fun τ hτ ↦ by
    have hF := exampleHalf_firstIntegral_1_quadrature c₂ c₃ τ (hS τ hτ)
    convert (hF.neg).div_const 2 using 1
    rw [hpolyS τ]; ring
  have hval : ∀ {τ : ℝ}, τ ∈ s →
      (1 / Real.sqrt (u τ) - τ + c₂) * J τ +
        Real.sqrt 2 * (c₃ - c₂ ^ 2 / 2) * Real.arctan ((τ - c₂) / (Real.sqrt 2 * J τ)) =
      F t₀ + c 1 := by
    intro τ hτ
    obtain ⟨hden, hpow⟩ := hrep Q hS_pos hQ τ hτ
    rw [hpolyS τ, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hpow
    have hJ_pos : 0 < J τ := Real.sqrt_pos.mpr (hS τ hτ)
    have hJ_div : J τ / Real.sqrt (u τ) = 4 * (1 / 2 : ℝ) * (Q τ - Q t₀) + c 1 := by
      dsimp only [J] at hJ_pos ⊢; rw [hpow]; field_simp [hJ_pos.ne', hden]
    have hcalc : (1 / Real.sqrt (u τ) - τ + c₂) * J τ +
        Real.sqrt 2 * (c₃ - c₂ ^ 2 / 2) * Real.arctan ((τ - c₂) / (Real.sqrt 2 * J τ)) =
        J τ / Real.sqrt (u τ) + F τ := by
      dsimp only [F]; ring
    rw [hcalc, hJ_div]; dsimp only [Q]; ring
  rw [hval ht₁, hval ht₂]

/-- Trajectory constancy of `exampleHalfFirstIntegral1` (`I_{(3;1)}`) along any `C^3` positive
solution `u` of `P_3 = 0` (`k = 4, m = 1/2`) on an open preconnected set `s` where `P_2 ≠ 0` and
`-t^2 / 2 + t I_{(3;2)} - I_{(3;3)} > 0` (deriving the level constants `c₂, c₃` directly via
`firstIntegral_const_on_solution` and `exampleHalf_firstIntegral_1_const_on_solution`). -/
theorem exampleHalfFirstIntegral1_const_on_solution {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conn : IsPreconnected s) {u : ℝ → ℝ} (hu_cd : ContDiffOn ℝ 3 u s)
    (hu_pos : ∀ t ∈ s, 0 < u t)
    (hP2 : ∀ t ∈ s, exampleHalfPoly 2 (jetOf u t) ≠ 0)
    (hP3 : ∀ t ∈ s, exampleHalfPoly 3 (jetOf u t) = 0)
    (hS : ∀ t ∈ s,
      0 < -(t ^ 2 / 2) + t * firstIntegral 4 (1 / 2) 3 2 (jetOf u t) -
        firstIntegral 4 (1 / 2) 3 3 (jetOf u t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    exampleHalfFirstIntegral1 (jetOf u t₁) = exampleHalfFirstIntegral1 (jetOf u t₂) := by
  let c₂ : ℝ := firstIntegral 4 (1 / 2) 3 2 (jetOf u t₁)
  let c₃ : ℝ := firstIntegral 4 (1 / 2) 3 3 (jetOf u t₁)
  have hc₂ : ∀ t ∈ s, firstIntegral 4 (1 / 2) 3 2 (jetOf u t) = c₂ := fun t ht ↦
    firstIntegral_const_on_solution 4 (1 / 2) (n := 3) (by omega) (by omega) hs_open hs_conn
      hu_cd hu_pos hP2 hP3 ht ht₁
  have hc₃ : ∀ t ∈ s, firstIntegral 4 (1 / 2) 3 3 (jetOf u t) = c₃ := fun t ht ↦
    firstIntegral_const_on_solution 4 (1 / 2) (n := 3) (by omega) (by omega) hs_open hs_conn
      hu_cd hu_pos hP2 hP3 ht ht₁
  have hS' : ∀ t ∈ s, 0 < -t ^ 2 / 2 + c₂ * t - c₃ := fun t ht ↦ by
    have h := hS t ht; rw [hc₂ t ht, hc₃ t ht] at h; linarith
  have heval : ∀ {τ : ℝ}, τ ∈ s →
      exampleHalfFirstIntegral1 (jetOf u τ) =
        (1 / Real.sqrt (u τ) - τ + c₂) * Real.sqrt (-τ ^ 2 / 2 + c₂ * τ - c₃) +
          Real.sqrt 2 * (c₃ - c₂ ^ 2 / 2) *
            Real.arctan ((τ - c₂) / (Real.sqrt 2 * Real.sqrt (-τ ^ 2 / 2 + c₂ * τ - c₃))) := by
    intro τ hτ
    rw [exampleHalfFirstIntegral1_def]
    dsimp only
    rw [jetT_jetOf, jetU_jetOf, iteratedDeriv_zero, hc₂ τ hτ, hc₃ τ hτ]
    have habs : |-(τ ^ 2 / 2) + τ * c₂ - c₃| = -τ ^ 2 / 2 + c₂ * τ - c₃ := by
      rw [abs_of_pos (by linarith [hS' τ hτ])]; ring
    rw [habs]
  rw [heval ht₁, heval ht₂]
  exact exampleHalf_firstIntegral_1_const_on_solution hs_open hs_conn hu_cd hu_pos hP2 hP3
    ht₁ hS' ht₁ ht₂

private lemma exampleHalf_general_solution_data (C₁ C₂ C₃ : ℝ) {s : Set ℝ} (hs_open : IsOpen s)
    (hT_pos : ∀ t ∈ s, 0 < t ^ 2 + 2 * C₂ * t + C₃)
    (hw_ne : ∀ t ∈ s, C₂ + t + Real.sqrt (t ^ 2 + 2 * C₂ * t + C₃) ≠ 0)
    (hE_pos : ∀ t ∈ s,
      0 < (C₃ - C₂ ^ 2) * Real.log |C₂ + t + Real.sqrt (t ^ 2 + 2 * C₂ * t + C₃)| +
        (t + C₂) * Real.sqrt (t ^ 2 + 2 * C₂ * t + C₃) + C₁) :
    let T₂ := fun τ : ℝ ↦ τ ^ 2 + 2 * C₂ * τ + C₃
    let E := fun τ : ℝ ↦
      (C₃ - C₂ ^ 2) * Real.log |C₂ + τ + Real.sqrt (T₂ τ)| +
        (τ + C₂) * Real.sqrt (T₂ τ) + C₁
    let u := fun τ : ℝ ↦ T₂ τ / (E τ) ^ 2
    ContDiffOn ℝ 4 u s ∧
      ∀ {j : ℕ}, j ≤ 3 → ∀ {t : ℝ}, t ∈ s →
        exampleHalfPoly j (jetOf u t) = iteratedDeriv j T₂ t / (E t) ^ 2 := by
  dsimp only
  let C : ℕ → ℝ := fun r ↦ if r = 2 then 2 * C₂ else C₃
  let T₂ := fun τ : ℝ ↦ τ ^ 2 + 2 * C₂ * τ + C₃
  let w := fun τ : ℝ ↦ C₂ + τ + Real.sqrt (T₂ τ)
  let E := fun τ : ℝ ↦
    (C₃ - C₂ ^ 2) * Real.log |w τ| + (τ + C₂) * Real.sqrt (T₂ τ) + C₁
  let u := fun τ : ℝ ↦ T₂ τ / (E τ) ^ 2
  have hT_eq : genPolyT 3 C = T₂ := by
    ext τ; simp [genPolyT_def, C, T₂, show Icc 2 3 = {2, 3} by decide]; ring
  have hT_cd : ContDiff ℝ ⊤ T₂ :=
    (((contDiff_id (𝕜 := ℝ)).pow 2).add (contDiff_const.mul contDiff_id)).add contDiff_const
  have hT_d : ∀ τ : ℝ, HasDerivAt T₂ (2 * τ + 2 * C₂) τ := fun τ ↦ by
    convert ((hasDerivAt_pow 2 τ).add ((hasDerivAt_id' τ).const_mul (2 * C₂))).add_const C₃ using 1
    ring
  have hsqrt_cd : ContDiffOn ℝ 4 (fun τ ↦ Real.sqrt (T₂ τ)) s :=
    (hT_cd.of_le le_top).contDiffOn.sqrt fun τ hτ ↦ ne_of_gt (hT_pos τ hτ)
  have hw_cd : ContDiffOn ℝ 4 w s :=
    ((contDiff_const.add contDiff_id).contDiffOn).add hsqrt_cd
  have hlog_cd : ContDiffOn ℝ 4 (fun τ ↦ Real.log |w τ|) s := by
    intro τ hτ
    have hw_cont : ContinuousAt w τ := (hw_cd.continuousOn.continuousAt (hs_open.mem_nhds hτ))
    rcases lt_trichotomy (w τ) 0 with hlt | heq | hgt
    · have hev : (fun x ↦ Real.log |w x|) =ᶠ[nhds τ] fun x ↦ Real.log (-w x) := by
        filter_upwards [hw_cont.eventually (gt_mem_nhds hlt)] with x hx; rw [abs_of_neg hx]
      exact (ContDiffWithinAt.congr_of_eventuallyEq
        ((hw_cd τ hτ).neg.log (by linarith)) (hev.filter_mono nhdsWithin_le_nhds)
        (by rw [abs_of_neg hlt]))
    · exact absurd heq (hw_ne τ hτ)
    · have hev : (fun x ↦ Real.log |w x|) =ᶠ[nhds τ] fun x ↦ Real.log (w x) := by
        filter_upwards [hw_cont.eventually (lt_mem_nhds hgt)] with x hx; rw [abs_of_pos hx]
      exact (ContDiffWithinAt.congr_of_eventuallyEq
        ((hw_cd τ hτ).log (ne_of_gt hgt)) (hev.filter_mono nhdsWithin_le_nhds)
        (by rw [abs_of_pos hgt]))
  have hE_cd : ContDiffOn ℝ 4 E s :=
    ((contDiffOn_const.mul hlog_cd).add
      (((contDiff_id (𝕜 := ℝ)).add contDiff_const).contDiffOn.mul hsqrt_cd)).add contDiffOn_const
  have hE_d : ∀ τ ∈ s, HasDerivAt E (4 * (1 / 2 : ℝ) * (genPolyT 3 C τ) ^ (1 / 2 : ℝ)) τ := by
    intro τ hτ
    have hTτ := hT_pos τ hτ
    have hsq_pos : 0 < Real.sqrt (T₂ τ) := Real.sqrt_pos.mpr hTτ
    have hsq_ne : Real.sqrt (T₂ τ) ≠ 0 := ne_of_gt hsq_pos
    have hsq2 : Real.sqrt (T₂ τ) ^ 2 = T₂ τ := Real.sq_sqrt (le_of_lt hTτ)
    have hsq_d : HasDerivAt (fun x ↦ Real.sqrt (T₂ x))
        ((2 * τ + 2 * C₂) * (2 * Real.sqrt (T₂ τ))⁻¹) τ := (hT_d τ).sqrt (ne_of_gt hTτ)
    have hw_d : HasDerivAt w (0 + 1 + (2 * τ + 2 * C₂) * (2 * Real.sqrt (T₂ τ))⁻¹) τ :=
      ((hasDerivAt_const τ C₂).add (hasDerivAt_id' τ)).add hsq_d
    have hlog_d : HasDerivAt (fun x ↦ Real.log |w x|)
        ((0 + 1 + (2 * τ + 2 * C₂) * (2 * Real.sqrt (T₂ τ))⁻¹) / w τ) τ := by
      have hw_cont : ContinuousAt w τ := hw_cd.continuousOn.continuousAt (hs_open.mem_nhds hτ)
      rcases lt_or_gt_of_ne (hw_ne τ hτ) with hlt | hgt
      · have hev : (fun x ↦ Real.log |w x|) =ᶠ[nhds τ] fun x ↦ Real.log (-w x) := by
          filter_upwards [hw_cont.eventually (gt_mem_nhds hlt)] with x hx; rw [abs_of_neg hx]
        have hneg_ne : (-w) τ ≠ 0 := by simp only [Pi.neg_apply]; linarith
        refine ((hw_d.neg.log hneg_ne).congr_of_eventuallyEq hev).congr_deriv ?_
        simp only [Pi.neg_apply]; field_simp [hw_ne τ hτ]
      · have hev : (fun x ↦ Real.log |w x|) =ᶠ[nhds τ] fun x ↦ Real.log (w x) := by
          filter_upwards [hw_cont.eventually (lt_mem_nhds hgt)] with x hx; rw [abs_of_pos hx]
        exact (hw_d.log (ne_of_gt hgt)).congr_of_eventuallyEq hev
    have hp_d : HasDerivAt (fun x ↦ (x + C₂) * Real.sqrt (T₂ x))
        (1 * Real.sqrt (T₂ τ) + (τ + C₂) * ((2 * τ + 2 * C₂) * (2 * Real.sqrt (T₂ τ))⁻¹)) τ :=
      ((hasDerivAt_id' τ).add_const C₂).mul hsq_d
    convert ((hlog_d.const_mul (C₃ - C₂ ^ 2)).add hp_d).add_const C₁ using 1
    rw [hT_eq, ← Real.sqrt_eq_rpow]
    have hw_ne' : w τ ≠ 0 := hw_ne τ hτ
    field_simp [hsq_ne, hw_ne']; rw [hsq2]; dsimp only [T₂, w]; ring
  have hu_cd : ContDiffOn ℝ 4 u s :=
    (hT_cd.of_le le_top).contDiffOn.div (hE_cd.pow 2) fun τ hτ ↦ pow_ne_zero 2 (hE_pos τ hτ).ne'
  refine ⟨hu_cd, fun {j} hj {t} ht ↦ ?_⟩
  have hstep := chainPoly_genSolution_step 4 (1 / 2) (by norm_num) (by omega : 1 ≤ 3) C hs_open
    hE_cd hE_pos (fun τ hτ ↦ by rw [hT_eq]; exact hT_pos τ hτ) hE_d hj ht
  have hfun : u = fun τ ↦ genPolyT 3 C τ * (E τ) ^ (-1 / (1 / 2 : ℝ)) := by
    ext x
    dsimp only [u]
    rw [hT_eq, show (-1 / (1 / 2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
      zpow_neg, show (E x) ^ (2 : ℤ) = (E x) ^ (2 : ℕ) from rfl, div_eq_mul_inv]
  dsimp only [exampleHalfPoly]
  rw [← hfun] at hstep
  rw [hstep, hT_eq, show (-1 / (1 / 2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
    zpow_neg, show (E t) ^ (2 : ℤ) = (E t) ^ (2 : ℕ) from rfl, ← div_eq_mul_inv]

/-- **Eq. (57)**:
For any constants `C₁, C₂, C₃ ∈ ℝ` and any open set `s : Set ℝ` on which
`T_2(t) = t^2 + 2 C_2 t + C_3 > 0` and
`E(t) = (C_3 - C_2^2) ln|C_2 + t + √T_2(t)| + (t + C_2) √T_2(t) + C_1 > 0` with
`C_2 + t + √T_2(t) ≠ 0`, the function `u(t) = T_2(t) / (E(t))^2` solves the third-order
fractional-exponent chain equation `P_3 = 0` (`k = 4, m = 1/2`). -/
theorem exampleHalf_general_solution (C₁ C₂ C₃ : ℝ) {s : Set ℝ} (hs_open : IsOpen s)
    (hT_pos : ∀ t ∈ s, 0 < t ^ 2 + 2 * C₂ * t + C₃)
    (hw_ne : ∀ t ∈ s, C₂ + t + Real.sqrt (t ^ 2 + 2 * C₂ * t + C₃) ≠ 0)
    (hE_pos : ∀ t ∈ s,
      0 < (C₃ - C₂ ^ 2) * Real.log |C₂ + t + Real.sqrt (t ^ 2 + 2 * C₂ * t + C₃)| +
        (t + C₂) * Real.sqrt (t ^ 2 + 2 * C₂ * t + C₃) + C₁)
    {t : ℝ} (ht : t ∈ s) :
    let T₂ := fun τ : ℝ ↦ τ ^ 2 + 2 * C₂ * τ + C₃
    let E := fun τ : ℝ ↦
      (C₃ - C₂ ^ 2) * Real.log |C₂ + τ + Real.sqrt (T₂ τ)| +
        (τ + C₂) * Real.sqrt (T₂ τ) + C₁
    exampleHalfPoly 3 (jetOf (fun τ ↦ T₂ τ / (E τ) ^ 2) t) = 0 := by
  dsimp only
  let C : ℕ → ℝ := fun r ↦ if r = 2 then 2 * C₂ else C₃
  let T₂ := fun τ : ℝ ↦ τ ^ 2 + 2 * C₂ * τ + C₃
  have hT_eq : genPolyT 3 C = T₂ := by
    ext τ; simp [genPolyT_def, C, T₂, show Icc 2 3 = {2, 3} by decide]; ring
  have hdata := (exampleHalf_general_solution_data C₁ C₂ C₃ hs_open hT_pos hw_ne hE_pos).2
    (le_refl 3) ht
  rw [hdata]
  change iteratedDeriv 3 T₂ t / _ = 0
  rw [← hT_eq, iteratedDeriv_genPolyT_top (by omega : 1 ≤ 3) C t, zero_div]

/-- **Section 7 non-vacuity witness**:
exhibits the explicit smooth positive solution `u(t) = T₂(t) / E(t)^2` on `Set.Ioo 0 1` with
`C₁ = 1, C₂ = 1, C₃ = 2` (`T₂(t) = t^2 + 2t + 2 > 0`, `C₃ - C₂^2 = 1 ≠ 0`,
`E(t) = ln(1 + t + √T₂(t)) + (t + 1) √T₂(t) + 1 > 0`), simultaneously witnessing
`u > 0`, `P_2 > 0`, `P_3 = 0` (`exampleHalf_general_solution`), the expanded Eq. (56) ODE
(`exampleHalf_ode_eq`, including at `t = 1/2`), all three nonzero generalized symmetries
`ρ_{3,1}, ρ_{3,2}, ρ_{3,3}` (`exampleHalf_symmetries`), and the nonzero constant first integrals
`I_{(3;2)} = -1`, `I_{(3;3)} = 1` (`exampleHalf_firstIntegrals_2_3`). -/
theorem section7_witness :
    ∃ u : ℝ → ℝ, ContDiffOn ℝ 3 u (Set.Ioo 0 1) ∧
      (∀ t ∈ Set.Ioo 0 1, 0 < u t) ∧
      (∀ t ∈ Set.Ioo 0 1, 0 < exampleHalfPoly 2 (jetOf u t)) ∧
      (∀ t ∈ Set.Ioo 0 1, exampleHalfPoly 3 (jetOf u t) = 0) ∧
      (∀ t ∈ Set.Ioo 0 1,
        Real.sqrt (u t) * iteratedDeriv 3 u t + 14 * u t * iteratedDeriv 2 u t +
          5 * (iteratedDeriv 1 u t) ^ 2 + 72 * u t * Real.sqrt (u t) * iteratedDeriv 1 u t +
          64 * (u t) ^ 3 = 0) ∧
      (∀ t ∈ Set.Ioo 0 1, ∀ i ∈ Icc 1 3,
        symPolyH 4 (1 / 2) 3 i (jetOf u t) ≠ 0 ∧
        symCharacteristic 4 (1 / 2) 3 i (jetOf u t) ≠ 0 ∧
        restrictedTotalDeriv 4 (1 / 2) 3 (symCharacteristic 4 (1 / 2) 3 i) (jetOf u t) /
          symCharacteristic 4 (1 / 2) 3 i (jetOf u t) =
          iteratedDeriv 1 u t / u t - 2 * Real.sqrt (u t)) ∧
      (∀ t ∈ Set.Ioo 0 1,
        firstIntegral 4 (1 / 2) 3 2 (jetOf u t) = -1 ∧
        firstIntegral 4 (1 / 2) 3 3 (jetOf u t) = 1) := by
  let T₂ := fun τ : ℝ ↦ τ ^ 2 + 2 * 1 * τ + 2
  let E := fun τ : ℝ ↦
    (2 - 1 ^ 2) * Real.log |1 + τ + Real.sqrt (T₂ τ)| + (τ + 1) * Real.sqrt (T₂ τ) + 1
  let u := fun τ : ℝ ↦ T₂ τ / (E τ) ^ 2
  have hT_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < t ^ 2 + 2 * 1 * t + 2 := fun t _ ↦ by
    nlinarith [sq_nonneg (t + 1)]
  have hw_gt1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 < 1 + t + Real.sqrt (t ^ 2 + 2 * 1 * t + 2) :=
    fun t ht ↦ by linarith [ht.1, Real.sqrt_nonneg (t ^ 2 + 2 * 1 * t + 2)]
  have hw_ne : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 + t + Real.sqrt (t ^ 2 + 2 * 1 * t + 2) ≠ 0 :=
    fun t ht ↦ ne_of_gt (lt_trans zero_lt_one (hw_gt1 t ht))
  have hE_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < (2 - 1 ^ 2) * Real.log |1 + t + Real.sqrt (t ^ 2 + 2 * 1 * t + 2)| +
        (t + 1) * Real.sqrt (t ^ 2 + 2 * 1 * t + 2) + 1 := by
    intro t ht
    have hgt1 := hw_gt1 t ht
    have hlog : 0 < Real.log |1 + t + Real.sqrt (t ^ 2 + 2 * 1 * t + 2)| := by
      rw [abs_of_pos (lt_trans zero_lt_one hgt1)]; exact Real.log_pos hgt1
    have hmul : 0 ≤ (t + 1) * Real.sqrt (t ^ 2 + 2 * 1 * t + 2) :=
      mul_nonneg (by linarith [ht.1]) (Real.sqrt_nonneg _)
    linarith
  obtain ⟨hu_cd4, hstep⟩ := exampleHalf_general_solution_data 1 1 2 isOpen_Ioo hT_pos hw_ne hE_pos
  have hu_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < u t := fun t ht ↦
    div_pos (hT_pos t ht) (pow_pos (hE_pos t ht) 2)
  have hT_d1 : ∀ τ : ℝ, HasDerivAt T₂ (2 * τ + 2) τ := fun τ ↦ by
    convert ((hasDerivAt_pow 2 τ).add ((hasDerivAt_id' τ).const_mul (2 * 1))).add_const 2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hT_i1 : ∀ t : ℝ, iteratedDeriv 1 T₂ t = 2 * t + 2 := fun t ↦ by
    rw [iteratedDeriv_one]; exact (hT_d1 t).deriv
  have hT_i2 : ∀ t : ℝ, iteratedDeriv 2 T₂ t = 2 := fun t ↦ by
    have hderiv_fn : deriv T₂ = fun τ ↦ 2 * τ + 2 := funext fun τ ↦ (hT_d1 τ).deriv
    have hd2 : HasDerivAt (fun τ : ℝ ↦ 2 * τ + 2) 2 t := by
      convert ((hasDerivAt_id' t).const_mul 2).add_const 2 using 1; ring
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one, hderiv_fn]
    exact hd2.deriv
  have hP2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < exampleHalfPoly 2 (jetOf u t) := fun t ht ↦ by
    rw [hstep (by omega) ht, hT_i2 t]; exact div_pos two_pos (pow_pos (hE_pos t ht) 2)
  have hP3 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, exampleHalfPoly 3 (jetOf u t) = 0 := fun t ht ↦
    exampleHalf_general_solution 1 1 2 isOpen_Ioo hT_pos hw_ne hE_pos ht
  have hode : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Real.sqrt (u t) * iteratedDeriv 3 u t + 14 * u t * iteratedDeriv 2 u t +
        5 * (iteratedDeriv 1 u t) ^ 2 + 72 * u t * Real.sqrt (u t) * iteratedDeriv 1 u t +
        64 * (u t) ^ 3 = 0 := by
    intro t ht
    have h53 := (exampleHalf_ode_eq (p := jetOf u t)
      (by simpa [jetU_jetOf] using hu_pos t ht)).2.2.2
    rw [hP3 t ht, mul_zero] at h53; simpa [jetU_jetOf] using h53.symm
  have hI : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      firstIntegral 4 (1 / 2) 3 2 (jetOf u t) = -1 ∧
      firstIntegral 4 (1 / 2) 3 3 (jetOf u t) = 1 := by
    intro t ht
    have hfi := exampleHalf_firstIntegrals_2_3 (hP2 t ht).ne' (fun _ ↦ 0)
    have hP0_eq : exampleHalfPoly 0 (jetOf u t) = T₂ t / (E t) ^ 2 := by
      rw [hstep (by omega) ht, iteratedDeriv_zero]
    have hP1_eq : exampleHalfPoly 1 (jetOf u t) = (2 * t + 2) / (E t) ^ 2 := by
      rw [hstep (by omega) ht, hT_i1 t]
    have hP2_eq : exampleHalfPoly 2 (jetOf u t) = 2 / (E t) ^ 2 := by
      rw [hstep (by omega) ht, hT_i2 t]
    have hEt : E t ≠ 0 := (hE_pos t ht).ne'
    refine ⟨?_, ?_⟩
    · rw [hfi.2.1, jetT_jetOf, hP1_eq, hP2_eq]; field_simp [hEt]; ring
    · rw [hfi.1, jetT_jetOf, hP0_eq, hP1_eq, hP2_eq]; dsimp only [T₂]; field_simp [hEt]; ring
  refine ⟨u, hu_cd4.of_le (by norm_num), hu_pos, hP2, hP3, hode, fun t ht i hi ↦ ?_, hI⟩
  have hHi : symPolyH 4 (1 / 2) 3 i (jetOf u t) ≠ 0 := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by simp only [mem_Icc] at hi; omega) with
        rfl | rfl | rfl
    · rw [symPolyH_one]; exact (hP2 t ht).ne'
    · have h := (hI t ht).1; rw [firstIntegral_eq_div_chainPoly] at h
      intro h0; rw [h0, zero_div] at h; norm_num at h
    · have h := (hI t ht).2; rw [firstIntegral_eq_div_chainPoly] at h
      intro h0; rw [h0, zero_div] at h; norm_num at h
  have hrho_ne : symCharacteristic 4 (1 / 2) 3 i (jetOf u t) ≠ 0 := by
    rw [symCharacteristic_def]
    exact mul_ne_zero (mul_ne_zero (by simpa [jetU_jetOf] using (hu_pos t ht).ne')
      (Real.rpow_pos_of_pos (hP2 t ht) _).ne') hHi
  have hsym := (exampleHalf_symmetries (by simpa [jetU_jetOf] using hu_pos t ht)
    (hP2 t ht) (hP3 t ht)).2.2.2 i hi hHi
  exact ⟨hHi, hrho_ne, by simpa [jetU_jetOf] using hsym⟩

/-- **Non-vacuity witness for `exampleHalf_firstIntegral_1_const_on_solution`**:
exhibits the smooth positive solution `v(t) = S₂(t) / D(t)^2` of `P_3 = 0` (`k = 4, m = 1/2`)
on `Set.Ioo (-1) 1` with `c₂ = 0`, `c₃ = -1/2`, `S₂(t) = (1 - t^2)/2 > 0`, `P_2 < 0`,
`I_{(3;2)} = 0`, `I_{(3;3)} = -1/2`, and constant `I_{(3;1)}` (`exampleHalfFirstIntegral1`). -/
theorem exampleHalf_firstIntegral_1_witness :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ 3 v (Set.Ioo (-1) 1) ∧
      (∀ t ∈ Set.Ioo (-1) 1, 0 < v t) ∧
      (∀ t ∈ Set.Ioo (-1) 1, exampleHalfPoly 2 (jetOf v t) ≠ 0) ∧
      (∀ t ∈ Set.Ioo (-1) 1, exampleHalfPoly 3 (jetOf v t) = 0) ∧
      (∀ t ∈ Set.Ioo (-1) 1,
        firstIntegral 4 (1 / 2) 3 2 (jetOf v t) = 0 ∧
        firstIntegral 4 (1 / 2) 3 3 (jetOf v t) = -1 / 2) ∧
      (∀ t ∈ Set.Ioo (-1) 1,
        0 < -(t ^ 2 / 2) + t * firstIntegral 4 (1 / 2) 3 2 (jetOf v t) -
          firstIntegral 4 (1 / 2) 3 3 (jetOf v t)) ∧
      (∀ t₁ ∈ Set.Ioo (-1) 1, ∀ t₂ ∈ Set.Ioo (-1) 1,
        exampleHalfFirstIntegral1 (jetOf v t₁) = exampleHalfFirstIntegral1 (jetOf v t₂)) := by
  let S₂ := fun τ : ℝ ↦ -τ ^ 2 / 2 + 0 * τ - (-1 / 2 : ℝ)
  let J := fun τ : ℝ ↦ Real.sqrt (S₂ τ)
  let F := fun τ : ℝ ↦
    -(τ - 0) * J τ +
      Real.sqrt 2 * (-1 / 2 - 0 ^ 2 / 2 : ℝ) * Real.arctan ((τ - 0) / (Real.sqrt 2 * J τ))
  let D := fun τ : ℝ ↦ 10 - F τ
  let v := fun τ : ℝ ↦ S₂ τ / (D τ) ^ 2
  have hS : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < S₂ t := fun t ht ↦ by
    dsimp only [S₂]; nlinarith [ht.1, ht.2]
  have hJ_pos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < J t := fun t ht ↦ Real.sqrt_pos.mpr (hS t ht)
  have hD_pos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < D t := by
    intro t ht
    have hJ_lt1 : J t < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      refine Real.sqrt_lt_sqrt (hS t ht).le ?_; dsimp only [S₂]; nlinarith [sq_nonneg t]
    have hterm1 : -(t - 0) * J t < 1 := by nlinarith [ht.1, ht.2, hJ_pos t ht, hJ_lt1]
    have harctan_gt : -2 < Real.arctan ((t - 0) / (Real.sqrt 2 * J t)) := by
      linarith [Real.neg_pi_div_two_lt_arctan ((t - 0) / (Real.sqrt 2 * J t)), Real.pi_lt_four]
    have harctan_lt : Real.arctan ((t - 0) / (Real.sqrt 2 * J t)) < 2 := by
      linarith [Real.arctan_lt_pi_div_two ((t - 0) / (Real.sqrt 2 * J t)), Real.pi_lt_four]
    have hrt2_pos : 0 < Real.sqrt 2 := by positivity
    have hrt2_lt2 : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq
        (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hterm2 :
        Real.sqrt 2 * (-1 / 2 - 0 ^ 2 / 2 : ℝ) * Real.arctan ((t - 0) / (Real.sqrt 2 * J t)) <
          2 := by nlinarith
    dsimp only [D, F]; linarith
  have hS_cd : ContDiff ℝ ⊤ S₂ :=
    ((((contDiff_id (𝕜 := ℝ)).pow 2).neg.div_const 2).add
      (contDiff_const.mul contDiff_id)).sub contDiff_const
  have hJ_cd : ContDiffOn ℝ 4 J (Set.Ioo (-1) 1) :=
    (hS_cd.of_le le_top).contDiffOn.sqrt fun t ht ↦ (hS t ht).ne'
  have harg_cd : ContDiffOn ℝ 4 (fun τ ↦ (τ - 0) / (Real.sqrt 2 * J τ)) (Set.Ioo (-1) 1) :=
    ((contDiff_id.sub contDiff_const).contDiffOn).div (contDiffOn_const.mul hJ_cd)
      fun t ht ↦ mul_ne_zero (by positivity) (hJ_pos t ht).ne'
  have harctan_cd :
      ContDiffOn ℝ 4 (fun τ ↦ Real.arctan ((τ - 0) / (Real.sqrt 2 * J τ))) (Set.Ioo (-1) 1) :=
    (Real.contDiff_arctan (n := 4)).comp_contDiffOn harg_cd
  have hD_cd : ContDiffOn ℝ 4 D (Set.Ioo (-1) 1) :=
    contDiffOn_const.sub ((((contDiff_id.sub contDiff_const).neg.contDiffOn).mul hJ_cd).add
      (contDiffOn_const.mul harctan_cd))
  have hv_cd4 : ContDiffOn ℝ 4 v (Set.Ioo (-1) 1) :=
    (hS_cd.of_le le_top).contDiffOn.div (hD_cd.pow 2) fun t ht ↦ pow_ne_zero 2 (hD_pos t ht).ne'
  have hv_pos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < v t := fun t ht ↦
    div_pos (hS t ht) (pow_pos (hD_pos t ht) 2)
  have hD_d : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt D (2 * J t) t := fun t ht ↦ by
    have hF := exampleHalf_firstIntegral_1_quadrature 0 (-1 / 2) t (hS t ht)
    convert (hasDerivAt_const t 10).sub hF using 1; rw [← Real.sqrt_eq_rpow]; ring
  have hv_step : ∀ {j : ℕ}, j ≤ 3 → ∀ {t : ℝ}, t ∈ Set.Ioo (-1 : ℝ) 1 →
      exampleHalfPoly j (jetOf v t) = iteratedDeriv j S₂ t / (D t) ^ 2 := by
    intro j
    induction j with
    | zero =>
      intro _ t _
      simp [exampleHalfPoly_def, chainPoly_zero, jetU_jetOf, iteratedDeriv_zero, v]
    | succ j ih =>
      intro hj t ht
      have hj3 : j ≤ 3 := by omega
      have hsucc := chainPoly_succ_jetOf 4 (1 / 2) j isOpen_Ioo
        (hv_cd4.of_le (Nat.cast_le.mpr (by omega : j + 1 ≤ 4))) hv_pos ht
      have hS_d : HasDerivAt (iteratedDeriv j S₂) (iteratedDeriv (j + 1) S₂ t) t := by
        rw [iteratedDeriv_succ]
        exact ((hS_cd.differentiable_iteratedDeriv j (by simp)) t).hasDerivAt
      have hq_d : HasDerivAt (fun τ ↦ iteratedDeriv j S₂ τ / (D τ) ^ 2)
          ((iteratedDeriv (j + 1) S₂ t * (D t) ^ 2 -
              iteratedDeriv j S₂ t * (2 * (D t) ^ 1 * (2 * J t))) /
            ((D t) ^ 2) ^ 2) t :=
        hS_d.div ((hD_d t ht).pow 2) (pow_ne_zero 2 (hD_pos t ht).ne')
      have hev : (fun τ ↦ chainPoly 4 (1 / 2) j (jetOf v τ)) =ᶠ[nhds t]
          fun τ ↦ iteratedDeriv j S₂ τ / (D τ) ^ 2 := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ; exact ih hj3 hτ
      have huniq := (hsucc.congr_of_eventuallyEq hev.symm).unique hq_d
      have hsq_v : (v t) ^ (1 / 2 : ℝ) = J t / D t := by
        rw [← Real.sqrt_eq_rpow]; dsimp only [v, J]
        rw [Real.sqrt_div (hS t ht).le, Real.sqrt_sq (hD_pos t ht).le]
      have hDt : D t ≠ 0 := (hD_pos t ht).ne'
      have hih : chainPoly 4 (1 / 2) j (jetOf v t) = iteratedDeriv j S₂ t / (D t) ^ 2 := ih hj3 ht
      dsimp only [exampleHalfPoly]
      rw [hih, hsq_v] at huniq
      have hstep1 : chainPoly 4 (1 / 2) (j + 1) (jetOf v t) =
          (iteratedDeriv (j + 1) S₂ t * (D t) ^ 2 -
            iteratedDeriv j S₂ t * (2 * (D t) ^ 1 * (2 * J t))) / ((D t) ^ 2) ^ 2 +
            4 * (J t / D t) * (iteratedDeriv j S₂ t / (D t) ^ 2) := by linarith
      rw [hstep1]; field_simp [hDt]; ring
  have hS_d1 : ∀ τ : ℝ, HasDerivAt S₂ (-τ) τ := fun τ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-τ) τ := by
      convert ((hasDerivAt_pow 2 τ).neg).div_const 2 using 1; ring
    convert (hd1.add ((hasDerivAt_id' τ).const_mul 0)).sub_const (-1 / 2 : ℝ) using 1; ring
  have hS_i1 : ∀ t : ℝ, iteratedDeriv 1 S₂ t = -t := fun t ↦ by
    rw [iteratedDeriv_one]; exact (hS_d1 t).deriv
  have hS_i2 : ∀ t : ℝ, iteratedDeriv 2 S₂ t = -1 := fun t ↦ by
    have hderiv_fn : deriv S₂ = fun τ ↦ -τ := funext fun τ ↦ (hS_d1 τ).deriv
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one, hderiv_fn]
    exact (hasDerivAt_id' t).neg.deriv
  have hS_i3 : ∀ t : ℝ, iteratedDeriv 3 S₂ t = 0 := fun t ↦ by
    have hderiv_fn : deriv (iteratedDeriv 2 S₂) = fun _ ↦ (0 : ℝ) := funext fun τ ↦ by
      rw [show iteratedDeriv 2 S₂ = fun _ ↦ (-1 : ℝ) from funext hS_i2, deriv_const]
    rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, hderiv_fn]
  have hP2 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, exampleHalfPoly 2 (jetOf v t) ≠ 0 := fun t ht ↦ by
    rw [hv_step (by omega) ht, hS_i2 t]
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 (hD_pos t ht).ne')
  have hP3 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, exampleHalfPoly 3 (jetOf v t) = 0 := fun t ht ↦ by
    rw [hv_step (by omega) ht, hS_i3 t, zero_div]
  have hI : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      firstIntegral 4 (1 / 2) 3 2 (jetOf v t) = 0 ∧
      firstIntegral 4 (1 / 2) 3 3 (jetOf v t) = -1 / 2 := by
    intro t ht
    have hfi := exampleHalf_firstIntegrals_2_3 (hP2 t ht) (fun _ ↦ 0)
    have hP0_eq : exampleHalfPoly 0 (jetOf v t) = S₂ t / (D t) ^ 2 := by
      rw [hv_step (by omega) ht, iteratedDeriv_zero]
    have hP1_eq : exampleHalfPoly 1 (jetOf v t) = -t / (D t) ^ 2 := by
      rw [hv_step (by omega) ht, hS_i1 t]
    have hP2_eq : exampleHalfPoly 2 (jetOf v t) = -1 / (D t) ^ 2 := by
      rw [hv_step (by omega) ht, hS_i2 t]
    have hDt : D t ≠ 0 := (hD_pos t ht).ne'
    refine ⟨?_, ?_⟩
    · rw [hfi.2.1, jetT_jetOf, hP1_eq, hP2_eq]; field_simp [hDt]; ring
    · rw [hfi.1, jetT_jetOf, hP0_eq, hP1_eq, hP2_eq]; dsimp only [S₂]; field_simp [hDt]; ring
  have hS_int : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      0 < -(t ^ 2 / 2) + t * firstIntegral 4 (1 / 2) 3 2 (jetOf v t) -
        firstIntegral 4 (1 / 2) 3 3 (jetOf v t) := by
    intro t ht; rw [(hI t ht).1, (hI t ht).2]; have := hS t ht; dsimp only [S₂] at this; linarith
  refine ⟨v, hv_cd4.of_le (by norm_num), hv_pos, hP2, hP3, hI, hS_int, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  exact exampleHalfFirstIntegral1_const_on_solution isOpen_Ioo isPreconnected_Ioo
    (hv_cd4.of_le (by norm_num)) hv_pos hP2 hP3 hS_int ht₁ ht₂

end Papers.arxiv_2104_04800
