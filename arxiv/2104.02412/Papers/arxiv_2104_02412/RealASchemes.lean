module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Blanes, F. Casas, A. Escorihuela-Tomàs,
   "Applying splitting methods with complex coefficients to the numerical integration of unitary
   problems", arXiv:2104.02412 (v2), https://arxiv.org/abs/2104.02412. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ComplexSplitting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real-`A` Fourth-Order Splitting Schemes and Dual Compositions

Formalization of Section 4 (`\Psi_{P,r}^{[4]}`, `\Psi_{SC,r}^{[4]}`, `\Xi_{SC,r}^{[4]}`) of
Blanes–Casas–Escorihuela-Tomàs (`Schro-RC-R1tex.tex:697-735`) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_02412

open NumericalAnalysis

/-! ### Private Helpers -/

private lemma pair_isOrder4_of_eq {m n : ℕ} (hmn : m = n)
    {P : PairSplittingScheme m} {Q : PairSplittingScheme n}
    (ha : ∀ j : Fin n, P.a ⟨j.val, hmn ▸ j.isLt⟩ = Q.a j)
    (hb : ∀ j : Fin n, P.b ⟨j.val, hmn ▸ j.isLt⟩ = Q.b j)
    (hQ : Q.IsOrder4) : P.IsOrder4 := by
  subst hmn; exact (PairSplittingScheme.ext (funext ha) (funext hb)) ▸ hQ

private def prefA {m : ℕ} (P : PairSplittingScheme m) (i : Fin m) : ℂ :=
  ∑ j : Fin m, if j.val ≤ i.val then P.a j else 0

private def prefALt {m : ℕ} (P : PairSplittingScheme m) (i : Fin m) : ℂ :=
  ∑ j : Fin m, if j.val < i.val then P.a j else 0

private def suffB {m : ℕ} (P : PairSplittingScheme m) (i : Fin m) : ℂ :=
  ∑ j : Fin m, if i.val ≤ j.val then P.b j else 0

private lemma isOrder3_of_aux {m : ℕ} (P : PairSplittingScheme m)
    (ha : ∑ i : Fin m, P.a i = 1) (hb : ∑ i : Fin m, P.b i = 1)
    (h2 : ∑ i : Fin m, P.b i * prefA P i = 1 / 2)
    (h3a : ∑ i : Fin m, P.b i * prefA P i ^ 2 = 1 / 3)
    (h3b : ∑ i : Fin m, P.a i * suffB P i ^ 2 = 1 / 3) : P.IsOrder3 := by
  simp only [prefA, suffB, ← Finset.sum_filter, ← Fin.le_def] at h2 h3a h3b
  exact ⟨⟨⟨ha, hb⟩, h2⟩, h3a, h3b⟩

private lemma isOrder4_of_aux {m : ℕ} (P : PairSplittingScheme m) (h3 : P.IsOrder3)
    (h4a : ∑ i : Fin m, P.b i * prefA P i ^ 3 = 1 / 4)
    (h4b : ∑ i : Fin m, P.a i * suffB P i ^ 3 = 1 / 4)
    (h4c : (∑ i : Fin m, P.a i ^ 2 * suffB P i ^ 2) +
      2 * ∑ i : Fin m, P.a i * prefALt P i * suffB P i ^ 2 = 1 / 6) : P.IsOrder4 := by
  simp only [prefA, prefALt, suffB, ← Finset.sum_filter, ← Fin.le_def, ← Fin.lt_def] at h4a h4b h4c
  exact ⟨h3, h4a, h4b, h4c⟩

/-! ### Four-Stage Palindromic Scheme `\Psi_{P,r}^{[4]}` -/

/-- Four-stage palindromic 4th-order scheme `\Psi_{P,r}^{[4]}` (`Schro-RC-R1tex.tex:697-701`,
Eq. `(4.4)`). -/
@[expose, nolint defsWithUnderscore]
def psiPr4Scheme : ComplexSplittingScheme 4 where
  a := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  b :=
    let b₁ : ℂ := 1 / 10 - Complex.I / 30
    let b₂ : ℂ := 4 / 15 + 2 * Complex.I / 15
    let b₃ : ℂ := 4 / 15 - Complex.I / 5
    ![b₁, b₂, b₃, b₂, b₁]

theorem psiPr4Scheme_def : psiPr4Scheme =
    ⟨![1 / 4, 1 / 4, 1 / 4, 1 / 4],
      let b₁ : ℂ := 1 / 10 - Complex.I / 30
      let b₂ : ℂ := 4 / 15 + 2 * Complex.I / 15
      let b₃ : ℂ := 4 / 15 - Complex.I / 5
      ![b₁, b₂, b₃, b₂, b₁]⟩ := rfl

@[simp] theorem psiPr4Scheme_a : psiPr4Scheme.a = ![1 / 4, 1 / 4, 1 / 4, 1 / 4] := rfl

@[simp] theorem psiPr4Scheme_b : psiPr4Scheme.b =
    (let b₁ : ℂ := 1 / 10 - Complex.I / 30
    let b₂ : ℂ := 4 / 15 + 2 * Complex.I / 15
    let b₃ : ℂ := 4 / 15 - Complex.I / 5
    ![b₁, b₂, b₃, b₂, b₁]) := rfl

theorem psiPr4Scheme_isPalindromic : psiPr4Scheme.IsPalindromic :=
  ⟨fun j ↦ by fin_cases j <;> rfl, fun j ↦ by fin_cases j <;> rfl⟩

theorem psiPr4Scheme_isRealA : psiPr4Scheme.IsRealA := fun j ↦ by fin_cases j <;> simp

theorem psiPr4Scheme_isPositiveRealPart : psiPr4Scheme.IsPositiveRealPart :=
  ⟨fun j ↦ by fin_cases j <;> simp, fun j ↦ by fin_cases j <;> simp⟩

theorem psiPr4Scheme_isConsistent : psiPr4Scheme.IsConsistent :=
  ⟨by simp [Fin.sum_univ_four]; norm_num, by simp [Fin.sum_univ_five]; ring⟩

theorem psiPr4Scheme_toPair_isOrder4 : psiPr4Scheme.toPair.IsOrder4 := by
  let b₁ : ℂ := 1 / 10 - Complex.I / 30
  let b₂ : ℂ := 4 / 15 + 2 * Complex.I / 15
  let b₃ : ℂ := 4 / 15 - Complex.I / 5
  let P : PairSplittingScheme 5 := ⟨![0, 1 / 4, 1 / 4, 1 / 4, 1 / 4], ![b₁, b₂, b₃, b₂, b₁]⟩
  rw [ComplexSplittingScheme.toPair_def]
  refine pair_isOrder4_of_eq rfl (Q := P)
    (fun j ↦ by fin_cases j <;> rfl) (fun j ↦ by fin_cases j <;> rfl)
    (isOrder4_of_aux P (isOrder3_of_aux P ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_)
  · simp [P, Fin.sum_univ_five]; norm_num
  · simp [P, Fin.sum_univ_five, b₁, b₂, b₃]; ring
  · simp [P, prefA, Fin.sum_univ_five, b₁, b₂, b₃]; ring
  · simp [P, prefA, Fin.sum_univ_five, b₁, b₂, b₃]; ring
  · apply Complex.ext <;>
      (simp [P, suffB, Fin.sum_univ_five, b₁, b₂, b₃, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, sq]; norm_num)
  · simp [P, prefA, Fin.sum_univ_five, b₁, b₂, b₃]; ring
  · apply Complex.ext <;>
      (simp [P, suffB, Fin.sum_univ_five, b₁, b₂, b₃, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, pow_three]; norm_num)
  · apply Complex.ext <;>
      (simp [P, prefALt, suffB, Fin.sum_univ_five, b₁, b₂, b₃, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, sq]; norm_num)

theorem psiPr4Scheme_eval_mul_eval_neg {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (A B : R) (h : ℂ) :
    psiPr4Scheme.eval A B h * psiPr4Scheme.eval A B (-h) = 1 ∧
      psiPr4Scheme.eval A B (-h) * psiPr4Scheme.eval A B h = 1 :=
  ComplexSplittingScheme.eval_mul_eval_neg_of_isPalindromic psiPr4Scheme_isPalindromic A B h

/-! ### Five-Stage Approximate Scheme `\Psi_{SC,r}^{[4]}` (20-Digit Coefficients) -/

/-- Five-stage symmetric-conjugate 4th-order scheme `\Psi_{SC,r}^{[4]}` with the 20-digit
coefficients from Eq. `(4.6)` (`Schro-RC-R1tex.tex:715-725`). -/
@[expose, nolint defsWithUnderscore]
def psiSCr4ApproxScheme : ComplexSplittingScheme 5 where
  a := ![1 / 8, 23670501659941197298 / 10 ^ 20, 27658996680117605403 / 10 ^ 20,
    23670501659941197298 / 10 ^ 20, 1 / 8]
  b :=
    let b₁ : ℂ := ((3881396214419327198 / 10 ^ 20 : ℝ) : ℂ) -
      ((45572109263923104872 / 10 ^ 21 : ℝ) : ℂ) * Complex.I
    let b₂ : ℂ := ((19047619047619047619 / 10 ^ 20 : ℝ) : ℂ) +
      ((115462072300408741306 / 10 ^ 21 : ℝ) : ℂ) * Complex.I
    let b₃ : ℂ := ((27070984737961625182 / 10 ^ 20 : ℝ) : ℂ) -
      ((148322245509626403888 / 10 ^ 21 : ℝ) : ℂ) * Complex.I
    ![b₁, b₂, b₃, star b₃, star b₂, star b₁]

theorem psiSCr4ApproxScheme_def : psiSCr4ApproxScheme =
    ⟨![1 / 8, 23670501659941197298 / 10 ^ 20, 27658996680117605403 / 10 ^ 20,
      23670501659941197298 / 10 ^ 20, 1 / 8],
     let b₁ : ℂ := ((3881396214419327198 / 10 ^ 20 : ℝ) : ℂ) -
       ((45572109263923104872 / 10 ^ 21 : ℝ) : ℂ) * Complex.I
     let b₂ : ℂ := ((19047619047619047619 / 10 ^ 20 : ℝ) : ℂ) +
       ((115462072300408741306 / 10 ^ 21 : ℝ) : ℂ) * Complex.I
     let b₃ : ℂ := ((27070984737961625182 / 10 ^ 20 : ℝ) : ℂ) -
       ((148322245509626403888 / 10 ^ 21 : ℝ) : ℂ) * Complex.I
     ![b₁, b₂, b₃, star b₃, star b₂, star b₁]⟩ := rfl

theorem psiSCr4ApproxScheme_isSymmetricConjugate : psiSCr4ApproxScheme.IsSymmetricConjugate := by
  refine ⟨fun j ↦ by fin_cases j <;> simp [psiSCr4ApproxScheme], fun j ↦ ?_⟩
  fin_cases j <;> dsimp [psiSCr4ApproxScheme] <;> apply Complex.ext <;> simp <;> norm_num

theorem psiSCr4ApproxScheme_isRealA : psiSCr4ApproxScheme.IsRealA := fun j ↦ by
  fin_cases j <;> simp [psiSCr4ApproxScheme, Complex.div_im] <;> norm_num

theorem psiSCr4ApproxScheme_isPositiveRealPart : psiSCr4ApproxScheme.IsPositiveRealPart :=
  ⟨fun j ↦ by fin_cases j <;> simp [psiSCr4ApproxScheme] <;> norm_num,
   fun j ↦ by fin_cases j <;> simp [psiSCr4ApproxScheme] <;> norm_num⟩

private lemma rat_add_mul_I_norm_lt {x y : ℚ} (h : x ^ 2 + y ^ 2 < 1 / 10 ^ 32) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ < (10 : ℝ) ^ (-16 : ℤ) := by
  have hnorm : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = ((x ^ 2 + y ^ 2 : ℚ) : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; push_cast; simp; ring
  have hlt : ((x ^ 2 + y ^ 2 : ℚ) : ℝ) < ((10 : ℝ) ^ (-16 : ℤ)) ^ 2 := by
    have hR : ((x ^ 2 + y ^ 2 : ℚ) : ℝ) < ((1 / 10 ^ 32 : ℚ) : ℝ) := by exact_mod_cast h
    norm_num at hR ⊢; linarith
  nlinarith [norm_nonneg ((x : ℂ) + (y : ℂ) * Complex.I),
    show (0 : ℝ) ≤ (10 : ℝ) ^ (-16 : ℤ) by positivity]

@[reducible] private def approxAQ : Fin 6 → ℚ :=
  ![0, 1 / 8, 23670501659941197298 / 10 ^ 20, 27658996680117605403 / 10 ^ 20,
    23670501659941197298 / 10 ^ 20, 1 / 8]

@[reducible] private def approxBReQ : Fin 6 → ℚ :=
  ![3881396214419327198 / 10 ^ 20, 19047619047619047619 / 10 ^ 20,
    27070984737961625182 / 10 ^ 20, 27070984737961625182 / 10 ^ 20,
    19047619047619047619 / 10 ^ 20, 3881396214419327198 / 10 ^ 20]

@[reducible] private def approxBImQ : Fin 6 → ℚ :=
  ![-(45572109263923104872 / 10 ^ 21), 115462072300408741306 / 10 ^ 21,
    -(148322245509626403888 / 10 ^ 21), 148322245509626403888 / 10 ^ 21,
    -(115462072300408741306 / 10 ^ 21), 45572109263923104872 / 10 ^ 21]

private lemma psiSCr4Approx_toPair_a (i : Fin 6) :
    psiSCr4ApproxScheme.toPair.a i = (approxAQ i : ℂ) := by
  cases i using Fin.cases with
  | zero => rw [ComplexSplittingScheme.toPair_a_zero]; simp [approxAQ]
  | succ k =>
    rw [ComplexSplittingScheme.toPair_a_succ]
    fin_cases k <;> simp [psiSCr4ApproxScheme, approxAQ]

private lemma psiSCr4Approx_toPair_b (i : Fin 6) :
    psiSCr4ApproxScheme.toPair.b i = (approxBReQ i : ℂ) + (approxBImQ i : ℂ) * Complex.I := by
  rw [ComplexSplittingScheme.toPair_b]
  fin_cases i <;> simp [psiSCr4ApproxScheme, approxBReQ, approxBImQ] <;> ring

@[reducible] private def prefAQ (i : Fin 6) : ℚ :=
  ∑ j : Fin 6, if j.val ≤ i.val then approxAQ j else 0

@[reducible] private def prefALtQ (i : Fin 6) : ℚ :=
  ∑ j : Fin 6, if j.val < i.val then approxAQ j else 0

@[reducible] private def suffBReQ (i : Fin 6) : ℚ :=
  ∑ j : Fin 6, if i.val ≤ j.val then approxBReQ j else 0

@[reducible] private def suffBImQ (i : Fin 6) : ℚ :=
  ∑ j : Fin 6, if i.val ≤ j.val then approxBImQ j else 0

private lemma approx_prefA (i : Fin 6) :
    (∑ j ∈ Finset.univ.filter (· ≤ i), psiSCr4ApproxScheme.toPair.a j) = (prefAQ i : ℂ) := by
  simp only [Finset.sum_filter, psiSCr4Approx_toPair_a, Fin.le_def, prefAQ,
    apply_ite Rat.cast, Rat.cast_zero, Rat.cast_sum]

private lemma approx_prefALt (i : Fin 6) :
    (∑ j ∈ Finset.univ.filter (· < i), psiSCr4ApproxScheme.toPair.a j) = (prefALtQ i : ℂ) := by
  simp only [Finset.sum_filter, psiSCr4Approx_toPair_a, Fin.lt_def, prefALtQ,
    apply_ite Rat.cast, Rat.cast_zero, Rat.cast_sum]

private lemma approx_suffB (i : Fin 6) :
    (∑ j ∈ Finset.univ.filter (i ≤ ·), psiSCr4ApproxScheme.toPair.b j) =
      (suffBReQ i : ℂ) + (suffBImQ i : ℂ) * Complex.I := by
  simp only [Finset.sum_filter, psiSCr4Approx_toPair_b, Fin.le_def, suffBReQ, suffBImQ,
    Finset.sum_add_distrib, ← Finset.sum_mul, apply_ite Rat.cast, Rat.cast_zero, Rat.cast_sum]

private lemma sum_rat_add_mul_I_sub_norm_lt (reQ imQ : Fin 6 → ℚ) (t : ℚ) (x : ℂ)
    (ht : ((t : ℚ) : ℂ) = x) {f : Fin 6 → ℂ}
    (hf : ∀ i, f i = (reQ i : ℂ) + (imQ i : ℂ) * Complex.I)
    (h : ((∑ i : Fin 6, reQ i) - t) ^ 2 + (∑ i : Fin 6, imQ i) ^ 2 < 1 / 10 ^ 32) :
    ‖(∑ i : Fin 6, f i) - x‖ < (10 : ℝ) ^ (-16 : ℤ) := by
  rw [← ht, show (∑ i : Fin 6, f i) - ((t : ℚ) : ℂ) =
      (((∑ i : Fin 6, reQ i) - t : ℚ) : ℂ) + ((∑ i : Fin 6, imQ i : ℚ) : ℂ) * Complex.I by
    simp only [hf, Finset.sum_add_distrib, ← Finset.sum_mul, ← Rat.cast_sum]; push_cast; ring]
  exact rat_add_mul_I_norm_lt h

/-- Order-1 `A`-sum residual bound `< 10^{-16}` for `psiSCr4ApproxScheme`. -/
theorem psiSCr4ApproxScheme_order1_a_residual :
    ‖(∑ i : Fin 6, psiSCr4ApproxScheme.toPair.a i) - 1‖ < (10 : ℝ) ^ (-16 : ℤ) :=
  sum_rat_add_mul_I_sub_norm_lt approxAQ (fun _ ↦ 0) 1 1 (by norm_num)
    (fun i ↦ by rw [psiSCr4Approx_toPair_a]; simp)
    (by simp [Fin.sum_univ_six]; norm_num)

/-- Order-1 `B`-sum residual bound `< 10^{-16}` for `psiSCr4ApproxScheme`. -/
theorem psiSCr4ApproxScheme_order1_b_residual :
    ‖(∑ i : Fin 6, psiSCr4ApproxScheme.toPair.b i) - 1‖ < (10 : ℝ) ^ (-16 : ℤ) :=
  sum_rat_add_mul_I_sub_norm_lt approxBReQ approxBImQ 1 1 (by norm_num) psiSCr4Approx_toPair_b
    (by simp [Fin.sum_univ_six]; norm_num)

/-- Order-2 residual bound `< 10^{-16}` for `psiSCr4ApproxScheme`. -/
theorem psiSCr4ApproxScheme_order2_residual :
    ‖(∑ i : Fin 6, psiSCr4ApproxScheme.toPair.b i *
      (∑ j ∈ Finset.univ.filter (· ≤ i), psiSCr4ApproxScheme.toPair.a j)) - 1 / 2‖ <
      (10 : ℝ) ^ (-16 : ℤ) :=
  sum_rat_add_mul_I_sub_norm_lt (fun i ↦ approxBReQ i * prefAQ i)
    (fun i ↦ approxBImQ i * prefAQ i) (1 / 2) (1 / 2) (by norm_num)
    (fun i ↦ by rw [psiSCr4Approx_toPair_b, approx_prefA]; push_cast; ring)
    (by simp [Fin.sum_univ_six]; norm_num)

/-- Order-3 first residual bound `< 10^{-16}` for `psiSCr4ApproxScheme`. -/
theorem psiSCr4ApproxScheme_order3_a_residual :
    ‖(∑ i : Fin 6, psiSCr4ApproxScheme.toPair.b i *
      (∑ j ∈ Finset.univ.filter (· ≤ i), psiSCr4ApproxScheme.toPair.a j) ^ 2) - 1 / 3‖ <
      (10 : ℝ) ^ (-16 : ℤ) :=
  sum_rat_add_mul_I_sub_norm_lt (fun i ↦ approxBReQ i * prefAQ i ^ 2)
    (fun i ↦ approxBImQ i * prefAQ i ^ 2) (1 / 3) (1 / 3) (by norm_num)
    (fun i ↦ by rw [psiSCr4Approx_toPair_b, approx_prefA]; push_cast; ring)
    (by simp [Fin.sum_univ_six]; norm_num)

/-- Order-3 second residual bound `< 10^{-16}` for `psiSCr4ApproxScheme`. -/
theorem psiSCr4ApproxScheme_order3_b_residual :
    ‖(∑ i : Fin 6, psiSCr4ApproxScheme.toPair.a i *
      (∑ j ∈ Finset.univ.filter (i ≤ ·), psiSCr4ApproxScheme.toPair.b j) ^ 2) - 1 / 3‖ <
      (10 : ℝ) ^ (-16 : ℤ) :=
  sum_rat_add_mul_I_sub_norm_lt (fun i ↦ approxAQ i * (suffBReQ i ^ 2 - suffBImQ i ^ 2))
    (fun i ↦ 2 * approxAQ i * suffBReQ i * suffBImQ i) (1 / 3) (1 / 3) (by norm_num)
    (fun i ↦ by
      rw [psiSCr4Approx_toPair_a, approx_suffB]
      calc (approxAQ i : ℂ) * ((suffBReQ i : ℂ) + (suffBImQ i : ℂ) * Complex.I) ^ 2
          = (approxAQ i : ℂ) * ((suffBReQ i : ℂ) ^ 2 +
              2 * (suffBReQ i : ℂ) * (suffBImQ i : ℂ) * Complex.I +
              (suffBImQ i : ℂ) ^ 2 * Complex.I ^ 2) := by ring
        _ = ((approxAQ i * (suffBReQ i ^ 2 - suffBImQ i ^ 2) : ℚ) : ℂ) +
              ((2 * approxAQ i * suffBReQ i * suffBImQ i : ℚ) : ℂ) * Complex.I := by
            rw [Complex.I_sq]; push_cast; ring)
    (by simp [Fin.sum_univ_six]; norm_num)

/-- Order-4 first residual bound `< 10^{-16}` for `psiSCr4ApproxScheme`. -/
theorem psiSCr4ApproxScheme_order4_a_residual :
    ‖(∑ i : Fin 6, psiSCr4ApproxScheme.toPair.b i *
      (∑ j ∈ Finset.univ.filter (· ≤ i), psiSCr4ApproxScheme.toPair.a j) ^ 3) - 1 / 4‖ <
      (10 : ℝ) ^ (-16 : ℤ) :=
  sum_rat_add_mul_I_sub_norm_lt (fun i ↦ approxBReQ i * prefAQ i ^ 3)
    (fun i ↦ approxBImQ i * prefAQ i ^ 3) (1 / 4) (1 / 4) (by norm_num)
    (fun i ↦ by rw [psiSCr4Approx_toPair_b, approx_prefA]; push_cast; ring)
    (by simp [Fin.sum_univ_six]; norm_num)

/-- Order-4 second residual bound `< 10^{-16}` for `psiSCr4ApproxScheme`. -/
theorem psiSCr4ApproxScheme_order4_b_residual :
    ‖(∑ i : Fin 6, psiSCr4ApproxScheme.toPair.a i *
      (∑ j ∈ Finset.univ.filter (i ≤ ·), psiSCr4ApproxScheme.toPair.b j) ^ 3) - 1 / 4‖ <
      (10 : ℝ) ^ (-16 : ℤ) :=
  sum_rat_add_mul_I_sub_norm_lt
    (fun i ↦ approxAQ i * (suffBReQ i ^ 3 - 3 * suffBReQ i * suffBImQ i ^ 2))
    (fun i ↦ approxAQ i * (3 * suffBReQ i ^ 2 * suffBImQ i - suffBImQ i ^ 3)) (1 / 4) (1 / 4)
    (by norm_num)
    (fun i ↦ by
      rw [psiSCr4Approx_toPair_a, approx_suffB]
      calc (approxAQ i : ℂ) * ((suffBReQ i : ℂ) + (suffBImQ i : ℂ) * Complex.I) ^ 3
          = (approxAQ i : ℂ) * ((suffBReQ i : ℂ) ^ 3 +
              3 * (suffBReQ i : ℂ) ^ 2 * (suffBImQ i : ℂ) * Complex.I +
              3 * (suffBReQ i : ℂ) * (suffBImQ i : ℂ) ^ 2 * Complex.I ^ 2 +
              (suffBImQ i : ℂ) ^ 3 * Complex.I ^ 2 * Complex.I) := by ring
        _ = ((approxAQ i * (suffBReQ i ^ 3 - 3 * suffBReQ i * suffBImQ i ^ 2) : ℚ) : ℂ) +
              ((approxAQ i * (3 * suffBReQ i ^ 2 * suffBImQ i - suffBImQ i ^ 3) : ℚ) : ℂ) *
                Complex.I := by
            rw [Complex.I_sq]; push_cast; ring)
    (by simp [Fin.sum_univ_six]; norm_num)

/-- Order-4 third residual bound `< 10^{-16}` for `psiSCr4ApproxScheme`. -/
theorem psiSCr4ApproxScheme_order4_c_residual :
    ‖((∑ i : Fin 6, psiSCr4ApproxScheme.toPair.a i ^ 2 *
        (∑ j ∈ Finset.univ.filter (i ≤ ·), psiSCr4ApproxScheme.toPair.b j) ^ 2) +
      2 * ∑ i : Fin 6, psiSCr4ApproxScheme.toPair.a i *
        (∑ j ∈ Finset.univ.filter (· < i), psiSCr4ApproxScheme.toPair.a j) *
        (∑ k ∈ Finset.univ.filter (i ≤ ·), psiSCr4ApproxScheme.toPair.b k) ^ 2) - 1 / 6‖ <
      (10 : ℝ) ^ (-16 : ℤ) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_rat_add_mul_I_sub_norm_lt
    (fun i ↦ (approxAQ i ^ 2 + 2 * approxAQ i * prefALtQ i) * (suffBReQ i ^ 2 - suffBImQ i ^ 2))
    (fun i ↦ 2 * (approxAQ i ^ 2 + 2 * approxAQ i * prefALtQ i) * suffBReQ i * suffBImQ i)
    (1 / 6) (1 / 6) (by norm_num) (fun i ↦ by
      rw [psiSCr4Approx_toPair_a, approx_prefALt, approx_suffB]
      calc (approxAQ i : ℂ) ^ 2 * ((suffBReQ i : ℂ) + (suffBImQ i : ℂ) * Complex.I) ^ 2 +
            2 * ((approxAQ i : ℂ) * (prefALtQ i : ℂ) *
              ((suffBReQ i : ℂ) + (suffBImQ i : ℂ) * Complex.I) ^ 2)
          = ((approxAQ i : ℂ) ^ 2 + 2 * (approxAQ i : ℂ) * (prefALtQ i : ℂ)) *
              ((suffBReQ i : ℂ) ^ 2 + 2 * (suffBReQ i : ℂ) * (suffBImQ i : ℂ) * Complex.I +
                (suffBImQ i : ℂ) ^ 2 * Complex.I ^ 2) := by ring
        _ = (((approxAQ i ^ 2 + 2 * approxAQ i * prefALtQ i) *
                (suffBReQ i ^ 2 - suffBImQ i ^ 2) : ℚ) : ℂ) +
              ((2 * (approxAQ i ^ 2 + 2 * approxAQ i * prefALtQ i) *
                suffBReQ i * suffBImQ i : ℚ) : ℂ) * Complex.I := by
            rw [Complex.I_sq]; push_cast; ring)
    (by simp [Fin.sum_univ_six]; norm_num)

/-! ### Exact Algebraic Five-Stage Scheme `\Psi_{SC,r}^{[4]}` -/

/-- Degree-8 defining polynomial for the exact stage weight `a₂` of `\Psi_{SC,r}^{[4]}` with
`a₁ = 1 / 8`. -/
@[expose, nolint defsWithUnderscore]
def psiSCr4Poly (x : ℝ) : ℝ :=
  60817408 * x ^ 8 - 235667456 * x ^ 7 + 362446848 * x ^ 6 - 284872704 * x ^ 5 +
    125411328 * x ^ 4 - 33848064 * x ^ 3 + 6712496 * x ^ 2 - 1165612 * x + 112161

theorem psiSCr4Poly_def (x : ℝ) :
    psiSCr4Poly x =
      60817408 * x ^ 8 - 235667456 * x ^ 7 + 362446848 * x ^ 6 - 284872704 * x ^ 5 +
        125411328 * x ^ 4 - 33848064 * x ^ 3 + 6712496 * x ^ 2 - 1165612 * x + 112161 := rfl

theorem exists_psiSCr4Root :
    ∃ r : ℝ, r ∈ Set.Icc (236 / 1000 : ℝ) (237 / 1000 : ℝ) ∧ psiSCr4Poly r = 0 := by
  have hcont : ContinuousOn psiSCr4Poly (Set.Icc (236 / 1000 : ℝ) (237 / 1000 : ℝ)) := by
    unfold psiSCr4Poly; fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (psiSCr4Poly (237 / 1000 : ℝ)) (psiSCr4Poly (236 / 1000 : ℝ)) := by
    simp only [Set.mem_Icc, psiSCr4Poly]; constructor <;> norm_num
  exact intermediate_value_Icc' (by norm_num) hcont hmem

/-- Canonical real root `r ∈ [0.236, 0.237]` of `psiSCr4Poly r = 0` giving stage coefficient `a₂`
for `\Psi_{SC,r}^{[4]}` (`Schro-RC-R1tex.tex:715-725`, Eq. `(4.6)`). -/
@[expose, nolint defsWithUnderscore]
def psiSCr4Root : ℝ := Classical.choose exists_psiSCr4Root

private lemma psiSCr4Root_mem : psiSCr4Root ∈ Set.Icc (236 / 1000 : ℝ) (237 / 1000 : ℝ) :=
  (Classical.choose_spec exists_psiSCr4Root).1

private lemma psiSCr4Root_eq : psiSCr4Poly psiSCr4Root = 0 :=
  (Classical.choose_spec exists_psiSCr4Root).2

/-- Rational expression giving `re (b₁)` as a function of the stage parameter `r = a₂`
for `\Psi_{SC,r}^{[4]}`. -/
@[expose, nolint defsWithUnderscore]
def psiSCr4B1r (r : ℝ) : ℝ :=
  (832 * r ^ 2 - 624 * r + 77) / (42 * (8 * r - 7) * (8 * r + 1))

/-- Rational expression for `u^2`, where `u` scales the imaginary parts of `b₁, b₂, b₃`
in `\Psi_{SC,r}^{[4]}`. -/
@[expose, nolint defsWithUnderscore]
def psiSCr4USq (r : ℝ) : ℝ :=
  -2 * r * (8 * r - 3) * (67072 * r ^ 3 - 108992 * r ^ 2 + 42056 * r - 5341) /
    (147 * (8 * r - 7) ^ 2 * (8 * r + 1) ^ 2 * (128 * r ^ 3 - 256 * r ^ 2 + 176 * r - 49))

/-- Exact algebraic 5-stage symmetric-conjugate 4th-order scheme `\Psi_{SC,r}^{[4]}` with
`a₁ = 1 / 8` (`Schro-RC-R1tex.tex:712-715`, Eq. `(4.6)`). -/
@[expose, nolint defsWithUnderscore]
def psiSCr4ExactScheme : ComplexSplittingScheme 5 :=
  let r : ℝ := psiSCr4Root; let u : ℝ := Real.sqrt (psiSCr4USq r)
  let b1r : ℝ := psiSCr4B1r r; let b3r : ℝ := 1 / 2 - b1r - 4 / 21
  let b₁ : ℂ := (b1r : ℂ) + (((4 * r - 3) * u : ℝ) : ℂ) * Complex.I
  let b₂ : ℂ := ((4 / 21 : ℝ) : ℂ) +
    ((-((8 * r - 7) * (8 * r + 1)) / (12 * r) * u : ℝ) : ℂ) * Complex.I
  let b₃ : ℂ := (b3r : ℂ) + ((7 / (4 * r * (8 * r - 3)) * u : ℝ) : ℂ) * Complex.I
  ⟨![1 / 8, (r : ℂ), ((3 / 4 - 2 * r : ℝ) : ℂ), (r : ℂ), 1 / 8],
    ![b₁, b₂, b₃, star b₃, star b₂, star b₁]⟩

theorem psiSCr4ExactScheme_a_zero : psiSCr4ExactScheme.a 0 = 1 / 8 := rfl

theorem psiSCr4ExactScheme_isSymmetricConjugate : psiSCr4ExactScheme.IsSymmetricConjugate :=
  ⟨fun j ↦ by fin_cases j <;> simp [psiSCr4ExactScheme],
   fun j ↦ by fin_cases j <;> dsimp [psiSCr4ExactScheme] <;> apply Complex.ext <;> simp⟩

theorem psiSCr4ExactScheme_isRealA : psiSCr4ExactScheme.IsRealA :=
  fun j ↦ by fin_cases j <;> simp [psiSCr4ExactScheme]

private lemma psiSCr4_den_neg : 42 * (8 * psiSCr4Root - 7) * (8 * psiSCr4Root + 1) < 0 := by
  obtain ⟨hlb, hub⟩ := psiSCr4Root_mem
  have h1 : 8 * psiSCr4Root - 7 < 0 := by linarith
  have h2 : 0 < 8 * psiSCr4Root + 1 := by linarith
  nlinarith

private lemma psiSCr4_uSq_nonneg : 0 ≤ psiSCr4USq psiSCr4Root := by
  obtain ⟨hlb, hub⟩ := psiSCr4Root_mem
  have hsq : psiSCr4Root ^ 2 ≤ (237 / 1000 : ℝ) ^ 2 := by nlinarith
  have hsq_lb : (236 / 1000 : ℝ) ^ 2 ≤ psiSCr4Root ^ 2 := by nlinarith
  have hcube : psiSCr4Root ^ 3 ≤ (237 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hub 3
  have h2 : 8 * psiSCr4Root - 3 < 0 := by linarith
  have h3 : 67072 * psiSCr4Root ^ 3 - 108992 * psiSCr4Root ^ 2 +
      42056 * psiSCr4Root - 5341 < 0 := by linarith
  have hnum : -2 * psiSCr4Root * (8 * psiSCr4Root - 3) *
      (67072 * psiSCr4Root ^ 3 - 108992 * psiSCr4Root ^ 2 + 42056 * psiSCr4Root - 5341) ≤ 0 := by
    have hp := mul_pos_of_neg_of_neg h2 h3; nlinarith
  have hd1 : 0 < 147 * (8 * psiSCr4Root - 7) ^ 2 * (8 * psiSCr4Root + 1) ^ 2 := by
    have h7 : 8 * psiSCr4Root - 7 ≠ 0 := by linarith
    have h8 : 8 * psiSCr4Root + 1 ≠ 0 := by linarith
    positivity
  exact div_nonneg_of_nonpos hnum (mul_neg_of_pos_of_neg hd1 (by linarith)).le

theorem psiSCr4ExactScheme_isPositiveRealPart : psiSCr4ExactScheme.IsPositiveRealPart := by
  obtain ⟨hlb, hub⟩ := psiSCr4Root_mem
  let r := psiSCr4Root
  let b1r := psiSCr4B1r r
  have hb1 : 0 < b1r := by
    have hsq : r ^ 2 ≤ (237 / 1000 : ℝ) ^ 2 := by nlinarith
    exact div_pos_of_neg_of_neg (by linarith) psiSCr4_den_neg
  have hb3 : 0 < 1 / 2 - b1r - 4 / 21 := by
    have h1 : r * 8 - 7 ≠ 0 := by linarith
    have h2 : r * 8 + 1 ≠ 0 := by linarith
    rw [show 1 / 2 - b1r - 4 / 21 = (-168 : ℝ) / (42 * (8 * r - 7) * (8 * r + 1)) by
      dsimp [b1r, psiSCr4B1r]; field]
    exact div_pos_of_neg_of_neg (by norm_num) psiSCr4_den_neg
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> simp [psiSCr4ExactScheme] <;> linarith
  · have hre₁ : ((b1r : ℂ) + (((4 * r - 3) * Real.sqrt (psiSCr4USq r) : ℝ) : ℂ) *
        Complex.I).re = b1r := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have hre₂ : (((4 / 21 : ℝ) : ℂ) +
        ((-((8 * r - 7) * (8 * r + 1)) / (12 * r) * Real.sqrt (psiSCr4USq r) : ℝ) : ℂ) *
          Complex.I).re = 4 / 21 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have hre₃ : (((1 / 2 - b1r - 4 / 21 : ℝ) : ℂ) +
        ((7 / (4 * r * (8 * r - 3)) * Real.sqrt (psiSCr4USq r) : ℝ) : ℂ) *
          Complex.I).re = 1 / 2 - b1r - 4 / 21 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    fin_cases j <;> simp only [psiSCr4ExactScheme, RCLike.star_def]
    · exact hre₁.symm ▸ hb1
    · exact hre₂.symm ▸ (by norm_num)
    · exact hre₃.symm ▸ hb3
    · exact hre₃.symm ▸ hb3
    · exact hre₂.symm ▸ (by norm_num)
    · exact hre₁.symm ▸ hb1

theorem psiSCr4ExactScheme_isConsistent : psiSCr4ExactScheme.IsConsistent :=
  ⟨by simp [psiSCr4ExactScheme, Fin.sum_univ_five]; ring,
   by simp [psiSCr4ExactScheme, Fin.sum_univ_six]; ring⟩

private lemma fin6_eq_of_vals {α : Type*} {f g : Fin 6 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) : f = g := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma suffB_six_vals (P : PairSplittingScheme 6) :
    suffB P 0 = P.b 0 + P.b 1 + P.b 2 + P.b 3 + P.b 4 + P.b 5 ∧
      suffB P 1 = P.b 1 + P.b 2 + P.b 3 + P.b 4 + P.b 5 ∧
      suffB P 2 = P.b 2 + P.b 3 + P.b 4 + P.b 5 ∧
      suffB P 3 = P.b 3 + P.b 4 + P.b 5 ∧
      suffB P 4 = P.b 4 + P.b 5 ∧
      suffB P 5 = P.b 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [suffB, Fin.sum_univ_six, add_assoc]

private def psiSCr4B1 (r b1r u : ℝ) : ℂ := ⟨b1r, (4 * r - 3) * u⟩
private def psiSCr4B2 (r u : ℝ) : ℂ := ⟨4 / 21, -((8 * r - 7) * (8 * r + 1)) / (12 * r) * u⟩
private def psiSCr4B3 (r b1r u : ℝ) : ℂ := ⟨1 / 2 - b1r - 4 / 21, 7 / (4 * r * (8 * r - 3)) * u⟩

private def psiSCr4Pair (r b1r u : ℝ) : PairSplittingScheme 6 :=
  ⟨![0, 1 / 8, (r : ℂ), ((3 / 4 - 2 * r : ℝ) : ℂ), (r : ℂ), 1 / 8],
    ![psiSCr4B1 r b1r u, psiSCr4B2 r u, psiSCr4B3 r b1r u,
      star (psiSCr4B3 r b1r u), star (psiSCr4B2 r u), star (psiSCr4B1 r b1r u)]⟩

private lemma psiSCr4Pair_b_re (r b1r u : ℝ) :
    ((psiSCr4Pair r b1r u).b 0).re = b1r ∧
      ((psiSCr4Pair r b1r u).b 1).re = 4 / 21 ∧
      ((psiSCr4Pair r b1r u).b 2).re = 1 / 2 - b1r - 4 / 21 ∧
      ((psiSCr4Pair r b1r u).b 3).re = 1 / 2 - b1r - 4 / 21 ∧
      ((psiSCr4Pair r b1r u).b 4).re = 4 / 21 ∧
      ((psiSCr4Pair r b1r u).b 5).re = b1r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [psiSCr4Pair, psiSCr4B1, psiSCr4B2, psiSCr4B3]

private lemma psiSCr4Pair_b_im (r b1r u : ℝ) :
    ((psiSCr4Pair r b1r u).b 0).im = (4 * r - 3) * u ∧
      ((psiSCr4Pair r b1r u).b 1).im = -((8 * r - 7) * (8 * r + 1)) / (12 * r) * u ∧
      ((psiSCr4Pair r b1r u).b 2).im = 7 / (4 * r * (8 * r - 3)) * u ∧
      ((psiSCr4Pair r b1r u).b 3).im = -(7 / (4 * r * (8 * r - 3)) * u) ∧
      ((psiSCr4Pair r b1r u).b 4).im = -(-((8 * r - 7) * (8 * r + 1)) / (12 * r) * u) ∧
      ((psiSCr4Pair r b1r u).b 5).im = -((4 * r - 3) * u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [psiSCr4Pair, psiSCr4B1, psiSCr4B2, psiSCr4B3]

private lemma psiSCr4_suffB_eq (r b1r u : ℝ)
    (hr1 : r ≠ 0) (hr3 : 8 * r - 3 ≠ 0) (hr4 : 8 * r - 7 ≠ 0) (hr5 : 8 * r + 1 ≠ 0)
    (hb1r : b1r = (832 * r ^ 2 - 624 * r + 77) / (42 * (8 * r - 7) * (8 * r + 1))) :
    let d : ℝ := (8 * r - 7) * (8 * r + 1)
    let P : PairSplittingScheme 6 := psiSCr4Pair r b1r u
    let R₁ : ℝ := (1856 * r ^ 2 - 1392 * r - 371) / (42 * d)
    let R₂ : ℝ := (64 * r ^ 2 - 48 * r - 15) / (2 * d)
    let R₄ : ℝ := (64 * r ^ 2 - 48 * r + 1) / (2 * d)
    let R₅ : ℝ := (832 * r ^ 2 - 624 * r + 77) / (42 * d)
    let I₁ : ℝ := -(4 * r - 3) * u
    let I₂ : ℝ := (16 * r ^ 2 - 12 * r - 7) / (12 * r) * u
    let I₃ : ℝ := (4 * r - 5) * (8 * r + 1) / (3 * (8 * r - 3)) * u
    suffB P = ![1, (R₁ : ℂ) + (I₁ : ℂ) * Complex.I, (R₂ : ℂ) + (I₂ : ℂ) * Complex.I,
      ((1 / 2 : ℝ) : ℂ) + (I₃ : ℂ) * Complex.I, (R₄ : ℂ) + (I₂ : ℂ) * Complex.I,
      (R₅ : ℂ) + (I₁ : ℂ) * Complex.I] := by
  intro d P R₁ R₂ R₄ R₅ I₁ I₂ I₃
  have hr3' : r * 8 - 3 ≠ 0 := by convert hr3 using 1; ring
  have hr4' : r * 8 - 7 ≠ 0 := by convert hr4 using 1; ring
  have hr5' : r * 8 + 1 ≠ 0 := by convert hr5 using 1; ring
  have hd : d ≠ 0 := mul_ne_zero hr4 hr5
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := suffB_six_vals P
  obtain ⟨hre0, hre1, hre2, hre3, hre4, hre5⟩ := psiSCr4Pair_b_re r b1r u
  obtain ⟨him0, him1, him2, him3, him4, him5⟩ := psiSCr4Pair_b_im r b1r u
  refine fin6_eq_of_vals ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hs0]; apply Complex.ext
    · simp only [Complex.add_re]; rw [hre0, hre1, hre2, hre3, hre4, hre5]; change _ = (1 : ℂ).re
      simp only [Complex.one_re]; ring
    · simp only [Complex.add_im]; rw [him0, him1, him2, him3, him4, him5]; change _ = (1 : ℂ).im
      simp only [Complex.one_im]; ring
  · rw [hs1]; apply Complex.ext
    · simp only [Complex.add_re]; rw [hre1, hre2, hre3, hre4, hre5]
      change _ = ((R₁ : ℂ) + (I₁ : ℂ) * Complex.I).re
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      rw [hb1r]; dsimp [R₁, d]; field
    · simp only [Complex.add_im]; rw [him1, him2, him3, him4, him5]
      change _ = ((R₁ : ℂ) + (I₁ : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      dsimp [I₁]; field
  · rw [hs2]; apply Complex.ext
    · simp only [Complex.add_re]; rw [hre2, hre3, hre4, hre5]
      change _ = ((R₂ : ℂ) + (I₂ : ℂ) * Complex.I).re
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      rw [hb1r]; dsimp [R₂, d]; field
    · simp only [Complex.add_im]; rw [him2, him3, him4, him5]
      change _ = ((R₂ : ℂ) + (I₂ : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      dsimp [I₂]; field
  · rw [hs3]; apply Complex.ext
    · simp only [Complex.add_re]; rw [hre3, hre4, hre5]
      change _ = (((1 / 2 : ℝ) : ℂ) + (I₃ : ℂ) * Complex.I).re
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      rw [hb1r]; field
    · simp only [Complex.add_im]; rw [him3, him4, him5]
      change _ = (((1 / 2 : ℝ) : ℂ) + (I₃ : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      dsimp [I₃]; field
  · rw [hs4]; apply Complex.ext
    · simp only [Complex.add_re]; rw [hre4, hre5]
      change _ = ((R₄ : ℂ) + (I₂ : ℂ) * Complex.I).re
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      rw [hb1r]; dsimp [R₄, d]; field
    · simp only [Complex.add_im]; rw [him4, him5]
      change _ = ((R₄ : ℂ) + (I₂ : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      dsimp [I₂]; field
  · rw [hs5]; apply Complex.ext
    · rw [hre5]
      change _ = ((R₅ : ℂ) + (I₁ : ℂ) * Complex.I).re
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      rw [hb1r]; dsimp [R₅, d]; field
    · rw [him5]
      change _ = ((R₅ : ℂ) + (I₁ : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      dsimp [I₁]; ring

private lemma psiSCr4_prefA_eq (r : ℝ) (b₁ b₂ b₃ : ℂ) :
    let P : PairSplittingScheme 6 :=
      ⟨![0, 1 / 8, (r : ℂ), ((3 / 4 - 2 * r : ℝ) : ℂ), (r : ℂ), 1 / 8],
        ![b₁, b₂, b₃, star b₃, star b₂, star b₁]⟩
    prefA P = ![((0 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ), ((1 / 8 + r : ℝ) : ℂ),
        ((7 / 8 - r : ℝ) : ℂ), ((7 / 8 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] ∧
      prefALt P = ![((0 : ℝ) : ℂ), ((0 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ),
        ((1 / 8 + r : ℝ) : ℂ), ((7 / 8 - r : ℝ) : ℂ), ((7 / 8 : ℝ) : ℂ)] := by
  intro P
  refine ⟨?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [P, prefA, prefALt, Fin.sum_univ_six] <;> ring)

private lemma psiSCr4_prefA_sums (r b1r u : ℝ)
    (hr1 : r ≠ 0) (hr3 : 8 * r - 3 ≠ 0) (hr4 : 8 * r - 7 ≠ 0) (hr5 : 8 * r + 1 ≠ 0)
    (hb1r : b1r = (832 * r ^ 2 - 624 * r + 77) / (42 * (8 * r - 7) * (8 * r + 1))) :
    let P : PairSplittingScheme 6 := psiSCr4Pair r b1r u
    (∑ i : Fin 6, P.b i * prefA P i = 1 / 2) ∧
      (∑ i : Fin 6, P.b i * prefA P i ^ 2 = 1 / 3) ∧
      (∑ i : Fin 6, P.b i * prefA P i ^ 3 = 1 / 4) := by
  intro P
  have hr3' : r * 8 - 3 ≠ 0 := by convert hr3 using 1; ring
  have hr4' : r * 8 - 7 ≠ 0 := by convert hr4 using 1; ring
  have hr5' : r * 8 + 1 ≠ 0 := by convert hr5 using 1; ring
  have hpref := (psiSCr4_prefA_eq r (psiSCr4B1 r b1r u) (psiSCr4B2 r u) (psiSCr4B3 r b1r u)).1
  obtain ⟨hre0, hre1, hre2, hre3, hre4, hre5⟩ := psiSCr4Pair_b_re r b1r u
  obtain ⟨him0, him1, him2, him3, him4, him5⟩ := psiSCr4Pair_b_im r b1r u
  have hre : ∀ (p : Fin 6 → ℝ) (k : ℕ) (t : ℝ),
      p 0 ^ k * b1r + p 1 ^ k * (4 / 21) + p 2 ^ k * (1 / 2 - b1r - 4 / 21) +
        p 3 ^ k * (1 / 2 - b1r - 4 / 21) + p 4 ^ k * (4 / 21) + p 5 ^ k * b1r = t →
      p 0 ^ k * ((4 * r - 3) * u) + p 1 ^ k * (-((8 * r - 7) * (8 * r + 1)) / (12 * r) * u) +
        p 2 ^ k * (7 / (4 * r * (8 * r - 3)) * u) +
        p 3 ^ k * -(7 / (4 * r * (8 * r - 3)) * u) +
        p 4 ^ k * -(-((8 * r - 7) * (8 * r + 1)) / (12 * r) * u) +
        p 5 ^ k * -((4 * r - 3) * u) = 0 →
      (∑ i : Fin 6, P.b i * ((p i : ℂ) ^ k)) = (t : ℂ) := by
    intro p k t hpRe hpIm
    simp only [← Complex.ofReal_pow]
    apply Complex.ext
    · simp only [Fin.sum_univ_six, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
      rw [hre0, hre1, hre2, hre3, hre4, hre5]
      linear_combination hpRe
    · simp only [Fin.sum_univ_six, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]
      rw [him0, him1, him2, him3, him4, him5]
      linear_combination hpIm
  change prefA P = _ at hpref
  have hp_eq : ∀ i : Fin 6,
      (![((0 : ℝ) : ℂ), ((1 / 8 : ℝ) : ℂ), ((1 / 8 + r : ℝ) : ℂ),
          ((7 / 8 - r : ℝ) : ℂ), ((7 / 8 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] i) =
        ((![0, 1 / 8, 1 / 8 + r, 7 / 8 - r, 7 / 8, 1] i : ℝ) : ℂ) := by
    intro i; fin_cases i <;> rfl
  rw [hpref]
  simp_rw [hp_eq]
  refine ⟨?_, ?_, ?_⟩
  · have hres := hre ![0, 1 / 8, 1 / 8 + r, 7 / 8 - r, 7 / 8, 1] 1 (1 / 2)
      (by simp only [pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.isValue]; rw [hb1r]; field)
      (by simp only [pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.isValue]; field)
    simpa only [pow_one, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hres
  · have hres := hre ![0, 1 / 8, 1 / 8 + r, 7 / 8 - r, 7 / 8, 1] 2 (1 / 3)
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
          rw [hb1r]; field)
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]; field)
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hres
  · have hres := hre ![0, 1 / 8, 1 / 8 + r, 7 / 8 - r, 7 / 8, 1] 3 (1 / 4)
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
          rw [hb1r]; field)
      (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue]; field)
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hres

private lemma psiSCr4_suffB_sums (r b1r u : ℝ)
    (hr1 : r ≠ 0) (hr3 : 8 * r - 3 ≠ 0) (hr4 : 8 * r - 7 ≠ 0) (hr5 : 8 * r + 1 ≠ 0)
    (hr6 : 128 * r ^ 3 - 256 * r ^ 2 + 176 * r - 49 ≠ 0)
    (hb1r : b1r = (832 * r ^ 2 - 624 * r + 77) / (42 * (8 * r - 7) * (8 * r + 1)))
    (hu : u ^ 2 = -2 * r * (8 * r - 3) * (67072 * r ^ 3 - 108992 * r ^ 2 + 42056 * r - 5341) /
      (147 * (8 * r - 7) ^ 2 * (8 * r + 1) ^ 2 * (128 * r ^ 3 - 256 * r ^ 2 + 176 * r - 49)))
    (hpoly : psiSCr4Poly r = 0) :
    let P : PairSplittingScheme 6 := psiSCr4Pair r b1r u
    (∑ i : Fin 6, P.a i * suffB P i ^ 2 = 1 / 3) ∧
      (∑ i : Fin 6, P.a i * suffB P i ^ 3 = 1 / 4) ∧
      ((∑ i : Fin 6, P.a i ^ 2 * suffB P i ^ 2) +
        2 * ∑ i : Fin 6, P.a i * prefALt P i * suffB P i ^ 2 = 1 / 6) := by
  intro P
  let d : ℝ := (8 * r - 7) * (8 * r + 1)
  have hr3' : r * 8 - 3 ≠ 0 := by convert hr3 using 1; ring
  have hr4' : r * 8 - 7 ≠ 0 := by convert hr4 using 1; ring
  have hr5' : r * 8 + 1 ≠ 0 := by convert hr5 using 1; ring
  have hr6' : r * (r * (r * 128 - 256) + 176) - 49 ≠ 0 := by convert hr6 using 1; ring
  have hd : d ≠ 0 := mul_ne_zero hr4 hr5
  let R₁ : ℝ := (1856 * r ^ 2 - 1392 * r - 371) / (42 * d)
  let R₂ : ℝ := (64 * r ^ 2 - 48 * r - 15) / (2 * d)
  let R₄ : ℝ := (64 * r ^ 2 - 48 * r + 1) / (2 * d)
  let R₅ : ℝ := (832 * r ^ 2 - 624 * r + 77) / (42 * d)
  let I₁ : ℝ := -(4 * r - 3) * u
  let I₂ : ℝ := (16 * r ^ 2 - 12 * r - 7) / (12 * r) * u
  let I₃ : ℝ := (4 * r - 5) * (8 * r + 1) / (3 * (8 * r - 3)) * u
  let SI : ℝ := u ^ 2 * (8 * r + 1) * (128 * r ^ 3 - 256 * r ^ 2 + 176 * r - 49) /
    (24 * r * (8 * r - 3))
  have hSI : SI = -(67072 * r ^ 3 - 108992 * r ^ 2 + 42056 * r - 5341) /
      (1764 * (8 * r - 7) ^ 2 * (8 * r + 1)) := by dsimp [SI]; rw [hu]; field
  have hsuff := psiSCr4_suffB_eq r b1r u hr1 hr3 hr4 hr5 hb1r
  have hprefLt := (psiSCr4_prefA_eq r (psiSCr4B1 r b1r u) (psiSCr4B2 r u) (psiSCr4B3 r b1r u)).2
  have hs_mk : ∀ i : Fin 6, suffB P i =
      ⟨![1, R₁, R₂, 1 / 2, R₄, R₅] i, ![0, I₁, I₂, I₃, I₂, I₁] i⟩ := by
    change suffB P = _ at hsuff
    intro i; rw [hsuff]; fin_cases i
    · exact Complex.ext rfl rfl
    · exact (Complex.mk_eq_add_mul_I R₁ I₁).symm
    · exact (Complex.mk_eq_add_mul_I R₂ I₂).symm
    · exact (Complex.mk_eq_add_mul_I (1 / 2) I₃).symm
    · exact (Complex.mk_eq_add_mul_I R₄ I₂).symm
    · exact (Complex.mk_eq_add_mul_I R₅ I₁).symm
  have ha_mk : ∀ i : Fin 6, P.a i = ⟨![0, 1 / 8, r, 3 / 4 - 2 * r, r, 1 / 8] i, 0⟩ := by
    intro i; fin_cases i <;>
      simp only [P, psiSCr4Pair] <;>
      apply Complex.ext <;> simp
  have hpl_mk : ∀ i : Fin 6, prefALt P i = ⟨![0, 0, 1 / 8, 1 / 8 + r, 7 / 8 - r, 7 / 8] i, 0⟩ := by
    change prefALt P = _ at hprefLt
    rw [hprefLt]
    intro i; fin_cases i <;>
      apply Complex.ext <;> simp
  have hsum2 : ∀ (a x y : Fin 6 → ℝ) (t : ℝ),
      (∑ i : Fin 6, a i * (x i ^ 2 - y i ^ 2)) = t →
      (∑ i : Fin 6, (2 : ℝ) * a i * x i * y i) = 0 →
      (∑ i : Fin 6, (⟨a i, 0⟩ : ℂ) * (⟨x i, y i⟩ : ℂ) ^ 2) = ⟨t, 0⟩ := by
    intro a x y t hRe hIm
    rw [Fin.sum_univ_six] at hRe hIm
    apply Complex.ext
    · simp only [Fin.sum_univ_six, sq, Complex.add_re, Complex.mul_re]
      linear_combination hRe
    · simp only [Fin.sum_univ_six, sq, Complex.add_im, Complex.mul_im]
      linear_combination hIm
  have hsum3 : ∀ (a x y : Fin 6 → ℝ) (t : ℝ),
      (∑ i : Fin 6, a i * (x i ^ 3 - 3 * x i * y i ^ 2)) = t →
      (∑ i : Fin 6, a i * (3 * x i ^ 2 * y i - y i ^ 3)) = 0 →
      (∑ i : Fin 6, (⟨a i, 0⟩ : ℂ) * (⟨x i, y i⟩ : ℂ) ^ 3) = ⟨t, 0⟩ := by
    intro a x y t hRe hIm
    rw [Fin.sum_univ_six] at hRe hIm
    apply Complex.ext
    · simp only [Fin.sum_univ_six, pow_three, Complex.add_re, Complex.mul_re, Complex.mul_im]
      linear_combination hRe
    · simp only [Fin.sum_univ_six, pow_three, Complex.add_im, Complex.mul_im, Complex.mul_re]
      linear_combination hIm
  refine ⟨?_, ?_, ?_⟩
  · have hR : 1 / 8 * (R₁ ^ 2 + R₅ ^ 2) + r * (R₂ ^ 2 + R₄ ^ 2) + (3 / 4 - 2 * r) * (1 / 2) ^ 2 =
        (233984 * r ^ 3 - 380224 * r ^ 2 + 122584 * r + 34153) /
          (1764 * (8 * r - 7) ^ 2 * (8 * r + 1)) := by
      dsimp [R₁, R₂, R₄, R₅]
      rw [show 1764 * (8 * r - 7) ^ 2 * (8 * r + 1) = 1764 * d * (r * 8 - 7) by dsimp [d]; ring]
      field_simp; dsimp [d]; ring
    have hI : 1 / 4 * I₁ ^ 2 + 2 * r * I₂ ^ 2 + (3 / 4 - 2 * r) * I₃ ^ 2 = SI := by
      dsimp [I₁, I₂, I₃, SI]; field
    have h3b : 1 / 8 * (R₁ ^ 2 + R₅ ^ 2) + r * (R₂ ^ 2 + R₄ ^ 2) + (3 / 4 - 2 * r) * (1 / 2) ^ 2 -
        (1 / 4 * I₁ ^ 2 + 2 * r * I₂ ^ 2 + (3 / 4 - 2 * r) * I₃ ^ 2) = 1 / 3 := by
      rw [hR, hI, hSI]; field
    simp only [ha_mk, hs_mk]
    have hres := hsum2 ![0, 1 / 8, r, 3 / 4 - 2 * r, r, 1 / 8] ![1, R₁, R₂, 1 / 2, R₄, R₅]
      ![0, I₁, I₂, I₃, I₂, I₁] (1 / 3)
      (by simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.isValue]
          linear_combination h3b)
      (by simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.isValue]
          dsimp [R₁, R₂, R₄, R₅, I₁, I₂, I₃]; field)
    convert hres using 1; apply Complex.ext <;> simp
  · have hR : 1 / 8 * (R₁ ^ 3 + R₅ ^ 3) + r * (R₂ ^ 3 + R₄ ^ 3) + (3 / 4 - 2 * r) * (1 / 2) ^ 3 =
        (83456 * r ^ 3 - 135616 * r ^ 2 + 40264 * r + 19747) /
          (1176 * (8 * r - 7) ^ 2 * (8 * r + 1)) := by
      dsimp [R₁, R₂, R₄, R₅]
      rw [show 1176 * (8 * r - 7) ^ 2 * (8 * r + 1) = 1176 * d * (r * 8 - 7) by dsimp [d]; ring]
      field_simp; dsimp [d]; ring
    have hI : 3 / 8 * (R₁ + R₅) * I₁ ^ 2 + 3 * r * (R₂ + R₄) * I₂ ^ 2 +
        3 * (3 / 4 - 2 * r) * (1 / 2) * I₃ ^ 2 = 3 / 2 * SI := by
      dsimp [R₁, R₂, R₄, R₅, I₁, I₂, I₃, SI]; field
    have h4b : 1 / 8 * (R₁ ^ 3 + R₅ ^ 3) + r * (R₂ ^ 3 + R₄ ^ 3) + (3 / 4 - 2 * r) * (1 / 2) ^ 3 -
        (3 / 8 * (R₁ + R₅) * I₁ ^ 2 + 3 * r * (R₂ + R₄) * I₂ ^ 2 +
          3 * (3 / 4 - 2 * r) * (1 / 2) * I₃ ^ 2) = 1 / 4 := by
      rw [hR, hI, hSI]; field
    have hJ1 : 3 / 8 * (R₁ ^ 2 + R₅ ^ 2) * I₁ + 3 * r * (R₂ ^ 2 + R₄ ^ 2) * I₂ +
        3 * (3 / 4 - 2 * r) * (1 / 2) ^ 2 * I₃ =
        u * (-8 * (16 * r ^ 2 - 12 * r - 7) * (64 * r ^ 2 - 104 * r + 21) /
          (147 * (8 * r - 7) ^ 2 * (8 * r + 1))) := by
      dsimp [R₁, R₂, R₄, R₅, I₁, I₂, I₃]
      rw [show 147 * (8 * r - 7) ^ 2 * (8 * r + 1) = 147 * d * (r * 8 - 7) by dsimp [d]; ring]
      field_simp; dsimp [d]; ring
    have hJ3 : 1 / 4 * I₁ ^ 3 + 2 * r * I₂ ^ 3 + (3 / 4 - 2 * r) * I₃ ^ 3 =
        u * (u ^ 2 * (-(8 * r + 1) * (32768 * r ^ 6 - 102400 * r ^ 5 + 128000 * r ^ 4 -
          81664 * r ^ 3 + 30704 * r ^ 2 - 8428 * r + 1029) /
            (288 * r ^ 2 * (8 * r - 3) ^ 2))) := by
      dsimp [I₁, I₂, I₃]; field
    have hdiff : (-8 * (16 * r ^ 2 - 12 * r - 7) * (64 * r ^ 2 - 104 * r + 21) /
          (147 * (8 * r - 7) ^ 2 * (8 * r + 1))) -
        u ^ 2 * (-(8 * r + 1) * (32768 * r ^ 6 - 102400 * r ^ 5 + 128000 * r ^ 4 -
          81664 * r ^ 3 + 30704 * r ^ 2 - 8428 * r + 1029) /
            (288 * r ^ 2 * (8 * r - 3) ^ 2)) =
        -(psiSCr4Poly r) / (3024 * r * (8 * r - 7) * (8 * r - 3) * (8 * r + 1) *
          (128 * r ^ 3 - 256 * r ^ 2 + 176 * r - 49)) := by
      rw [hu]; dsimp [psiSCr4Poly]; field
    have h4bim : (3 / 8 * (R₁ ^ 2 + R₅ ^ 2) * I₁ + 3 * r * (R₂ ^ 2 + R₄ ^ 2) * I₂ +
        3 * (3 / 4 - 2 * r) * (1 / 2) ^ 2 * I₃) -
        (1 / 4 * I₁ ^ 3 + 2 * r * I₂ ^ 3 + (3 / 4 - 2 * r) * I₃ ^ 3) = 0 := by
      rw [hJ1, hJ3, ← mul_sub, hdiff, hpoly]; ring
    simp only [ha_mk, hs_mk]
    have hres := hsum3 ![0, 1 / 8, r, 3 / 4 - 2 * r, r, 1 / 8] ![1, R₁, R₂, 1 / 2, R₄, R₅]
      ![0, I₁, I₂, I₃, I₂, I₁] (1 / 4)
      (by simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.isValue]
          linear_combination h4b)
      (by simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.isValue]
          linear_combination h4bim)
    convert hres using 1; apply Complex.ext <;> simp
  · have hR : 1 / 64 * R₁ ^ 2 + r * (r + 1 / 4) * R₂ ^ 2 + (3 / 4 - 2 * r) * (1 / 2) ^ 2 +
        r * (7 / 4 - r) * R₄ ^ 2 + 15 / 64 * R₅ ^ 2 =
        (83456 * r ^ 3 - 135616 * r ^ 2 + 40264 * r + 19747) /
          (1764 * (8 * r - 7) ^ 2 * (8 * r + 1)) := by
      dsimp [R₁, R₂, R₄, R₅]
      rw [show 1764 * (8 * r - 7) ^ 2 * (8 * r + 1) = 1764 * d * (r * 8 - 7) by dsimp [d]; ring]
      field_simp; dsimp [d]; ring
    have hI : (1 / 64 + 15 / 64) * I₁ ^ 2 + (r * (r + 1 / 4) + r * (7 / 4 - r)) * I₂ ^ 2 +
        (3 / 4 - 2 * r) * I₃ ^ 2 = SI := by dsimp [I₁, I₂, I₃, SI]; field
    have h4c : (1 / 64 * R₁ ^ 2 + r * (r + 1 / 4) * R₂ ^ 2 + (3 / 4 - 2 * r) * (1 / 2) ^ 2 +
          r * (7 / 4 - r) * R₄ ^ 2 + 15 / 64 * R₅ ^ 2) -
        ((1 / 64 + 15 / 64) * I₁ ^ 2 + (r * (r + 1 / 4) + r * (7 / 4 - r)) * I₂ ^ 2 +
          (3 / 4 - 2 * r) * I₃ ^ 2) = 1 / 6 := by rw [hR, hI, hSI]; field
    have ha_comb : ∀ i : Fin 6, P.a i ^ 2 + 2 * P.a i * prefALt P i =
        (⟨(![0, 1 / 8, r, 3 / 4 - 2 * r, r, 1 / 8] i) ^ 2 +
            2 * ![0, 1 / 8, r, 3 / 4 - 2 * r, r, 1 / 8] i *
              ![0, 0, 1 / 8, 1 / 8 + r, 7 / 8 - r, 7 / 8] i, 0⟩ : ℂ) := by
      intro i
      rw [ha_mk, hpl_mk]
      have htwo : (2 : ℂ) = ⟨2, 0⟩ := rfl
      rw [htwo]
      apply Complex.ext
      · simp only [sq, Complex.add_re, Complex.mul_re]
        ring
      · simp only [sq, Complex.add_im, Complex.mul_im]
        ring
    have hcomb : (∑ i : Fin 6, P.a i ^ 2 * suffB P i ^ 2) +
          2 * ∑ i : Fin 6, P.a i * prefALt P i * suffB P i ^ 2 =
        ∑ i : Fin 6,
          (⟨(![0, 1 / 8, r, 3 / 4 - 2 * r, r, 1 / 8] i) ^ 2 +
              2 * ![0, 1 / 8, r, 3 / 4 - 2 * r, r, 1 / 8] i *
                ![0, 0, 1 / 8, 1 / 8 + r, 7 / 8 - r, 7 / 8] i, 0⟩ : ℂ) *
            (⟨![1, R₁, R₂, 1 / 2, R₄, R₅] i, ![0, I₁, I₂, I₃, I₂, I₁] i⟩ : ℂ) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ha_comb, ← hs_mk]
      ring
    rw [hcomb]
    have hres := hsum2
      (fun i ↦ (![0, 1 / 8, r, 3 / 4 - 2 * r, r, 1 / 8] i) ^ 2 +
        2 * ![0, 1 / 8, r, 3 / 4 - 2 * r, r, 1 / 8] i *
          ![0, 0, 1 / 8, 1 / 8 + r, 7 / 8 - r, 7 / 8] i)
      ![1, R₁, R₂, 1 / 2, R₄, R₅] ![0, I₁, I₂, I₃, I₂, I₁] (1 / 6)
      (by simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.isValue]
          linear_combination h4c)
      (by simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.isValue]
          dsimp [R₁, R₂, R₄, R₅, I₁, I₂, I₃]; field)
    convert hres using 1; apply Complex.ext <;> simp

private lemma psiSCr4_order_algebra (r b1r u : ℝ)
    (hr1 : r ≠ 0) (hr3 : 8 * r - 3 ≠ 0) (hr4 : 8 * r - 7 ≠ 0) (hr5 : 8 * r + 1 ≠ 0)
    (hr6 : 128 * r ^ 3 - 256 * r ^ 2 + 176 * r - 49 ≠ 0)
    (hb1r : b1r = (832 * r ^ 2 - 624 * r + 77) / (42 * (8 * r - 7) * (8 * r + 1)))
    (hu : u ^ 2 = -2 * r * (8 * r - 3) * (67072 * r ^ 3 - 108992 * r ^ 2 + 42056 * r - 5341) /
      (147 * (8 * r - 7) ^ 2 * (8 * r + 1) ^ 2 * (128 * r ^ 3 - 256 * r ^ 2 + 176 * r - 49)))
    (hpoly : psiSCr4Poly r = 0) :
    let b3r : ℝ := 1 / 2 - b1r - 4 / 21
    let b₁ : ℂ := (b1r : ℂ) + (((4 * r - 3) * u : ℝ) : ℂ) * Complex.I
    let b₂ : ℂ := ((4 / 21 : ℝ) : ℂ) +
      ((-((8 * r - 7) * (8 * r + 1)) / (12 * r) * u : ℝ) : ℂ) * Complex.I
    let b₃ : ℂ := (b3r : ℂ) + ((7 / (4 * r * (8 * r - 3)) * u : ℝ) : ℂ) * Complex.I
    (⟨![1 / 8, (r : ℂ), ((3 / 4 - 2 * r : ℝ) : ℂ), (r : ℂ), 1 / 8],
      ![b₁, b₂, b₃, star b₃, star b₂, star b₁]⟩ : ComplexSplittingScheme 5).toPair.IsOrder4 := by
  intro b3r b₁ b₂ b₃
  let P : PairSplittingScheme 6 := psiSCr4Pair r b1r u
  have ha_eq : ∀ j : Fin 6,
      (⟨![1 / 8, (r : ℂ), ((3 / 4 - 2 * r : ℝ) : ℂ), (r : ℂ), 1 / 8],
        ![b₁, b₂, b₃, star b₃, star b₂, star b₁]⟩ : ComplexSplittingScheme 5).toPair.a j =
      P.a j := by
    intro j
    cases j using Fin.cases with
    | zero => rw [ComplexSplittingScheme.toPair_a_zero]; rfl
    | succ k => rw [ComplexSplittingScheme.toPair_a_succ]; fin_cases k <;> rfl
  have hb_eq : ∀ j : Fin 6,
      (⟨![1 / 8, (r : ℂ), ((3 / 4 - 2 * r : ℝ) : ℂ), (r : ℂ), 1 / 8],
        ![b₁, b₂, b₃, star b₃, star b₂, star b₁]⟩ : ComplexSplittingScheme 5).toPair.b j =
      P.b j := by
    have hb1' : b₁ = psiSCr4B1 r b1r u := by simp [b₁, psiSCr4B1, ← Complex.mk_eq_add_mul_I]
    have hb2' : b₂ = psiSCr4B2 r u := by simp [b₂, psiSCr4B2, ← Complex.mk_eq_add_mul_I]
    have hb3' : b₃ = psiSCr4B3 r b1r u := by simp [b₃, psiSCr4B3, b3r, ← Complex.mk_eq_add_mul_I]
    intro j
    rw [ComplexSplittingScheme.toPair_b]
    fin_cases j <;> simp [P, psiSCr4Pair, hb1', hb2', hb3']
  obtain ⟨h2, h3a, h4a⟩ := psiSCr4_prefA_sums r b1r u hr1 hr3 hr4 hr5 hb1r
  obtain ⟨h3b, h4b, h4c⟩ := psiSCr4_suffB_sums r b1r u hr1 hr3 hr4 hr5 hr6 hb1r hu hpoly
  refine pair_isOrder4_of_eq rfl (Q := P) ha_eq hb_eq
    (isOrder4_of_aux P (isOrder3_of_aux P ?_ ?_ h2 h3a h3b) h4a h4b h4c)
  · simp [P, psiSCr4Pair, Fin.sum_univ_six]; ring
  · obtain ⟨hre0, hre1, hre2, hre3, hre4, hre5⟩ := psiSCr4Pair_b_re r b1r u
    obtain ⟨him0, him1, him2, him3, him4, him5⟩ := psiSCr4Pair_b_im r b1r u
    apply Complex.ext
    · simp only [Fin.sum_univ_six, Complex.add_re, Complex.one_re]
      rw [hre0, hre1, hre2, hre3, hre4, hre5]
      ring
    · simp only [Fin.sum_univ_six, Complex.add_im, Complex.one_im]
      rw [him0, him1, him2, him3, him4, him5]
      ring

theorem psiSCr4ExactScheme_toPair_isOrder4 : psiSCr4ExactScheme.toPair.IsOrder4 := by
  obtain ⟨hlb, hub⟩ := psiSCr4Root_mem
  have hr6 : 128 * psiSCr4Root ^ 3 - 256 * psiSCr4Root ^ 2 +
      176 * psiSCr4Root - 49 ≠ 0 := by
    have hcube : psiSCr4Root ^ 3 ≤ (237 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hub 3
    have hsq : (236 / 1000 : ℝ) ^ 2 ≤ psiSCr4Root ^ 2 := by nlinarith
    linarith
  exact psiSCr4_order_algebra psiSCr4Root (psiSCr4B1r psiSCr4Root)
    (Real.sqrt (psiSCr4USq psiSCr4Root)) (by linarith) (by linarith) (by linarith) (by linarith)
    hr6 rfl (Real.sq_sqrt psiSCr4_uSq_nonneg) psiSCr4Root_eq

theorem exists_psiSCr4ExactScheme :
    ∃ S : ComplexSplittingScheme 5, S.a 0 = 1 / 8 ∧ S.IsSymmetricConjugate ∧ S.IsRealA ∧
      S.IsPositiveRealPart ∧ S.toPair.IsOrder4 :=
  ⟨psiSCr4ExactScheme, psiSCr4ExactScheme_a_zero, psiSCr4ExactScheme_isSymmetricConjugate,
    psiSCr4ExactScheme_isRealA, psiSCr4ExactScheme_isPositiveRealPart,
    psiSCr4ExactScheme_toPair_isOrder4⟩

/-! ### Eight-Stage Dual Composition `\Xi_{SC,r}^{[4]}` -/

private lemma compose_conj_isRealA {s : ℕ} {S : ComplexSplittingScheme s} (hS : S.IsRealA) :
    ((S.scale (1 / 2 : ℂ)).compose (S.conj.scale (1 / 2 : ℂ))).IsRealA := by
  intro j; by_cases hj : j.val < s
  · rw [ComplexSplittingScheme.compose_a_lt _ _ _ hj]
    simp [ComplexSplittingScheme.scale_a, ComplexSplittingScheme.conj_a, hS ⟨j.val, hj⟩]
  · rw [ComplexSplittingScheme.compose_a_ge _ _ _ (not_lt.mp hj)]
    simp [ComplexSplittingScheme.scale_a, hS ⟨j.val - s, by omega⟩]

private lemma compose_conj_isPositiveRealPart {s : ℕ} {S : ComplexSplittingScheme s}
    (hS : S.IsPositiveRealPart) :
    ((S.scale (1 / 2 : ℂ)).compose (S.conj.scale (1 / 2 : ℂ))).IsPositiveRealPart := by
  obtain ⟨ha, hb⟩ := hS
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hhalf]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j.val < s
    · rw [ComplexSplittingScheme.compose_a_lt _ _ _ hj,
        ComplexSplittingScheme.scale_a, ComplexSplittingScheme.conj_a]
      simpa [Complex.mul_re, Complex.conj_re] using ha ⟨j.val, hj⟩
    · rw [ComplexSplittingScheme.compose_a_ge _ _ _ (not_lt.mp hj),
        ComplexSplittingScheme.scale_a]
      simpa [Complex.mul_re] using ha ⟨j.val - s, by omega⟩
  · by_cases hlt : j.val < s
    · rw [ComplexSplittingScheme.compose_b_lt _ _ _ hlt,
        ComplexSplittingScheme.scale_b, ComplexSplittingScheme.conj_b]
      simpa [Complex.mul_re, Complex.conj_re] using hb ⟨j.val, by omega⟩
    · by_cases heq : j.val = s
      · rw [ComplexSplittingScheme.compose_b_eq _ _ _ heq,
          ComplexSplittingScheme.scale_b, ComplexSplittingScheme.scale_b,
          ComplexSplittingScheme.conj_b]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, RCLike.star_def, Complex.conj_re]
        exact add_pos (mul_pos (by norm_num) (hb (Fin.last s))) (mul_pos (by norm_num) (hb 0))
      · rw [ComplexSplittingScheme.compose_b_gt _ _ _ (by omega),
          ComplexSplittingScheme.scale_b]
        simpa [Complex.mul_re] using hb ⟨j.val - s, by omega⟩

/-- Eight-stage symmetric-conjugate 4th-order dual composition `\Xi_{SC,r}^{[4]}`
(`Schro-RC-R1tex.tex:731`, Eq. `(4.7)`). -/
@[expose, nolint defsWithUnderscore]
def xiSCr4Scheme : ComplexSplittingScheme 8 :=
  (psiPr4Scheme.scale (1 / 2 : ℂ)).compose (psiPr4Scheme.conj.scale (1 / 2 : ℂ))

theorem xiSCr4Scheme_def :
    xiSCr4Scheme = (psiPr4Scheme.scale (1 / 2 : ℂ)).compose (psiPr4Scheme.conj.scale (1 / 2 : ℂ)) :=
  rfl

theorem xiSCr4Scheme_isSymmetricConjugate : xiSCr4Scheme.IsSymmetricConjugate :=
  ComplexSplittingScheme.isSymmetricConjugate_compose_conj psiPr4Scheme_isPalindromic

theorem xiSCr4Scheme_isRealA : xiSCr4Scheme.IsRealA := compose_conj_isRealA psiPr4Scheme_isRealA

theorem xiSCr4Scheme_isPositiveRealPart : xiSCr4Scheme.IsPositiveRealPart :=
  compose_conj_isPositiveRealPart psiPr4Scheme_isPositiveRealPart

private lemma xiSCr4Scheme_a (j : Fin 8) : xiSCr4Scheme.a j = 1 / 8 := by
  rw [xiSCr4Scheme_def]
  fin_cases j <;>
    first
    | (rw [ComplexSplittingScheme.compose_a_lt _ _ _ (by decide),
        ComplexSplittingScheme.scale_a, ComplexSplittingScheme.conj_a, psiPr4Scheme_a]; norm_num)
    | (rw [ComplexSplittingScheme.compose_a_ge _ _ _ (by decide),
        ComplexSplittingScheme.scale_a, psiPr4Scheme_a]; norm_num)

private lemma xiSCr4Scheme_b (j : Fin 9) :
    xiSCr4Scheme.b j =
      (let b₁ : ℂ := 1 / 10 - Complex.I / 30
      let b₂ : ℂ := 4 / 15 + 2 * Complex.I / 15
      let b₃ : ℂ := 4 / 15 - Complex.I / 5
      ![star b₁ / 2, star b₂ / 2, star b₃ / 2, star b₂ / 2,
        star b₁ / 2 + b₁ / 2, b₂ / 2, b₃ / 2, b₂ / 2, b₁ / 2] : Fin 9 → ℂ) j := by
  rw [xiSCr4Scheme_def]
  fin_cases j <;>
    first
    | (rw [ComplexSplittingScheme.compose_b_lt _ _ _ (by decide),
        ComplexSplittingScheme.scale_b, ComplexSplittingScheme.conj_b, psiPr4Scheme_b]
       simp; ring)
    | (rw [ComplexSplittingScheme.compose_b_eq _ _ _ (by decide),
        ComplexSplittingScheme.scale_b, ComplexSplittingScheme.scale_b,
        ComplexSplittingScheme.conj_b, psiPr4Scheme_b]
       simp; ring)
    | (rw [ComplexSplittingScheme.compose_b_gt _ _ _ (by decide),
        ComplexSplittingScheme.scale_b, psiPr4Scheme_b]
       simp; ring)

theorem xiSCr4Scheme_isConsistent : xiSCr4Scheme.IsConsistent := by
  rw [ComplexSplittingScheme.isConsistent_iff]
  refine ⟨?_, ?_⟩
  · simp [xiSCr4Scheme_a]
  · rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
    simp [xiSCr4Scheme_b]; ring

private lemma xiSCr4_toPair_a (j : Fin 9) :
    xiSCr4Scheme.toPair.a j = (![0, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8] :
      Fin 9 → ℂ) j := by
  cases j using Fin.cases with
  | zero => rw [ComplexSplittingScheme.toPair_a_zero]; rfl
  | succ k =>
    rw [ComplexSplittingScheme.toPair_a_succ, xiSCr4Scheme_a]
    fin_cases k <;> rfl

private lemma xiSCr4_toPair_b (j : Fin 9) :
    xiSCr4Scheme.toPair.b j =
      (let b₁ : ℂ := 1 / 10 - Complex.I / 30; let b₂ : ℂ := 4 / 15 + 2 * Complex.I / 15
      let b₃ : ℂ := 4 / 15 - Complex.I / 5
      ![star b₁ / 2, star b₂ / 2, star b₃ / 2, star b₂ / 2,
        star b₁ / 2 + b₁ / 2, b₂ / 2, b₃ / 2, b₂ / 2, b₁ / 2] : Fin 9 → ℂ) j := by
  rw [ComplexSplittingScheme.toPair_b, xiSCr4Scheme_b]

theorem xiSCr4Scheme_toPair_isOrder4 : xiSCr4Scheme.toPair.IsOrder4 := by
  let b₁ : ℂ := 1 / 10 - Complex.I / 30
  let b₂ : ℂ := 4 / 15 + 2 * Complex.I / 15
  let b₃ : ℂ := 4 / 15 - Complex.I / 5
  let P : PairSplittingScheme 9 :=
    ⟨![0, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8],
      ![star b₁ / 2, star b₂ / 2, star b₃ / 2, star b₂ / 2,
        star b₁ / 2 + b₁ / 2, b₂ / 2, b₃ / 2, b₂ / 2, b₁ / 2]⟩
  have hpref : prefA P = ![0, 1 / 8, 1 / 4, 3 / 8, 1 / 2, 5 / 8, 3 / 4, 7 / 8, 1] := by
    ext i; fin_cases i <;> simp [P, prefA, Fin.sum_univ_succ] <;> norm_num
  have hprefLt : prefALt P = ![0, 0, 1 / 8, 1 / 4, 3 / 8, 1 / 2, 5 / 8, 3 / 4, 7 / 8] := by
    ext i; fin_cases i <;> simp [P, prefALt, Fin.sum_univ_succ] <;> norm_num
  refine pair_isOrder4_of_eq rfl (Q := P) xiSCr4_toPair_a xiSCr4_toPair_b
    (isOrder4_of_aux P (isOrder3_of_aux P ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_)
  · simp [P, Fin.sum_univ_succ]; norm_num
  · simp [P, Fin.sum_univ_succ, b₁, b₂, b₃]; ring
  · rw [hpref]; simp [P, Fin.sum_univ_succ, b₁, b₂, b₃]; ring
  · rw [hpref]; simp [P, Fin.sum_univ_succ, b₁, b₂, b₃]; ring
  · apply Complex.ext <;>
      (simp [P, suffB, Fin.sum_univ_succ, b₁, b₂, b₃, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, sq]; norm_num)
  · rw [hpref]; simp [P, Fin.sum_univ_succ, b₁, b₂, b₃]; ring
  · apply Complex.ext <;>
      (simp [P, suffB, Fin.sum_univ_succ, b₁, b₂, b₃, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, pow_three]; norm_num)
  · apply Complex.ext <;>
      (rw [hprefLt]; simp [P, suffB, Fin.sum_univ_succ, b₁, b₂, b₃,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq]; norm_num)

/-! ### Non-Vacuity Witness -/

theorem exists_pairSplittingScheme_isOrder4 :
    ∃ P : PairSplittingScheme 5, P.IsOrder4 ∧ ∀ i, 0 < (P.b i).re :=
  ⟨psiPr4Scheme.toPair, psiPr4Scheme_toPair_isOrder4, psiPr4Scheme_isPositiveRealPart.2⟩

end Papers.arxiv_2104_02412
