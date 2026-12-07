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
public import Papers.arxiv_2104_02412.ComplexSchemes
public import Papers.arxiv_2104_02412.RealASchemes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dual Compositions and Classification Remarks for Complex Splitting Schemes

Formalization of the dual composition `\Xi_{P,r}^{[4]}` (`Schro-RC-R1tex.tex:733-741`,
Eq. `(4.8)`), the adjoint identities for `\Psi_{SC,r}^{[3]}`, and the Section 1 / Section 4
classification results:
1. Complete classification of the 5 solutions of the triple-composition 4th-order conditions
   Eq. `(1.6)` (`Schro-RC-R1tex.tex:226-245`).
2. Completeness of the equal-`a` 4-stage palindromic solution pair `\Psi_{P,r}^{[4]}`
   (`Schro-RC-R1tex.tex:692-702`, Eq. `(4.4)`).
3. Non-existence of non-real 4-stage symmetric-conjugate 4th-order schemes with real `a_j`
   (and non-existence of any 4-stage SC 4th-order scheme with positive `a_j`), explaining why
   `\Psi_{SC,r}^{[4]}` requires `s ≥ 5` stages (`Schro-RC-R1tex.tex:712`).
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
  ∑ j : Fin m, if j ≤ i then P.a j else 0

private def prefALt {m : ℕ} (P : PairSplittingScheme m) (i : Fin m) : ℂ :=
  ∑ j : Fin m, if j < i then P.a j else 0

private def suffB {m : ℕ} (P : PairSplittingScheme m) (i : Fin m) : ℂ :=
  ∑ j : Fin m, if i ≤ j then P.b j else 0

private lemma isOrder3_of_aux {m : ℕ} (P : PairSplittingScheme m)
    (ha : ∑ i : Fin m, P.a i = 1) (hb : ∑ i : Fin m, P.b i = 1)
    (h2 : ∑ i : Fin m, P.b i * prefA P i = 1 / 2)
    (h3a : ∑ i : Fin m, P.b i * prefA P i ^ 2 = 1 / 3)
    (h3b : ∑ i : Fin m, P.a i * suffB P i ^ 2 = 1 / 3) : P.IsOrder3 := by
  simp only [prefA, suffB, ← Finset.sum_filter] at h2 h3a h3b
  exact ⟨⟨⟨ha, hb⟩, h2⟩, h3a, h3b⟩

private lemma isOrder4_of_aux {m : ℕ} (P : PairSplittingScheme m) (h3 : P.IsOrder3)
    (h4a : ∑ i : Fin m, P.b i * prefA P i ^ 3 = 1 / 4)
    (h4b : ∑ i : Fin m, P.a i * suffB P i ^ 3 = 1 / 4)
    (h4c : (∑ i : Fin m, P.a i ^ 2 * suffB P i ^ 2) +
      2 * ∑ i : Fin m, P.a i * prefALt P i * suffB P i ^ 2 = 1 / 6) : P.IsOrder4 := by
  simp only [prefA, prefALt, suffB, ← Finset.sum_filter] at h4a h4b h4c
  exact ⟨h3, h4a, h4b, h4c⟩

/-! ### 1. Dual Six-Stage Palindromic Composition `\Xi_{P,r}^{[4]}` -/

/-- Six-stage palindromic 4th-order dual composition `\Xi_{P,r}^{[4]}`
(`Schro-RC-R1tex.tex:736`, Eq. `(4.8)`). -/
@[expose, nolint defsWithUnderscore]
def xiPr4Scheme : ComplexSplittingScheme 6 :=
  (psiSCr3Scheme.scale (1 / 2 : ℂ)).compose (psiSCr3Scheme.conj.scale (1 / 2 : ℂ))

theorem xiPr4Scheme_def :
    xiPr4Scheme =
      (psiSCr3Scheme.scale (1 / 2 : ℂ)).compose (psiSCr3Scheme.conj.scale (1 / 2 : ℂ)) := rfl

theorem xiPr4Scheme_isPalindromic : xiPr4Scheme.IsPalindromic :=
  ComplexSplittingScheme.isPalindromic_compose_conj psiSCr3Scheme_isSymmetricConjugate

theorem xiPr4Scheme_isRealA : xiPr4Scheme.IsRealA := by
  intro j; rw [xiPr4Scheme_def]; by_cases hj : j.val < 3
  · have him : (psiSCr3Scheme.a ⟨j.val, hj⟩).im = 0 := psiSCr3Scheme_isRealA ⟨j.val, hj⟩
    rw [ComplexSplittingScheme.compose_a_lt _ _ _ hj, ComplexSplittingScheme.scale_a,
      ComplexSplittingScheme.conj_a, RCLike.star_def, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, him]
    norm_num
  · rw [ComplexSplittingScheme.compose_a_ge _ _ _ (not_lt.mp hj),
      ComplexSplittingScheme.scale_a, Complex.mul_im, psiSCr3Scheme_isRealA ⟨j.val - 3, by omega⟩]
    norm_num

theorem xiPr4Scheme_isPositiveRealPart : xiPr4Scheme.IsPositiveRealPart := by
  obtain ⟨ha, hb⟩ := psiSCr3Scheme_isPositiveRealPart
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [xiPr4Scheme_def, hhalf]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j.val < 3
    · rw [ComplexSplittingScheme.compose_a_lt _ _ _ hj, ComplexSplittingScheme.scale_a,
        ComplexSplittingScheme.conj_a]
      simpa [Complex.mul_re, Complex.conj_re] using ha ⟨j.val, hj⟩
    · rw [ComplexSplittingScheme.compose_a_ge _ _ _ (not_lt.mp hj),
        ComplexSplittingScheme.scale_a]
      simpa [Complex.mul_re] using ha ⟨j.val - 3, by omega⟩
  · by_cases hlt : j.val < 3
    · rw [ComplexSplittingScheme.compose_b_lt _ _ _ hlt, ComplexSplittingScheme.scale_b,
        ComplexSplittingScheme.conj_b]
      simpa [Complex.mul_re, Complex.conj_re] using hb ⟨j.val, by omega⟩
    · by_cases heq : j.val = 3
      · rw [ComplexSplittingScheme.compose_b_eq _ _ _ heq, ComplexSplittingScheme.scale_b,
          ComplexSplittingScheme.scale_b, ComplexSplittingScheme.conj_b]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, RCLike.star_def, Complex.conj_re]
        exact add_pos (mul_pos (by norm_num) (hb (Fin.last 3))) (mul_pos (by norm_num) (hb 0))
      · rw [ComplexSplittingScheme.compose_b_gt _ _ _ (by omega),
          ComplexSplittingScheme.scale_b]
        simpa [Complex.mul_re] using hb ⟨j.val - 3, by omega⟩

private lemma xiPr4Scheme_a (j : Fin 6) :
    xiPr4Scheme.a j = (![3 / 20, 1 / 5, 3 / 20, 3 / 20, 1 / 5, 3 / 20] : Fin 6 → ℂ) j := by
  rw [xiPr4Scheme_def]
  fin_cases j <;>
    first
    | (rw [ComplexSplittingScheme.compose_a_lt _ _ _ (by decide), ComplexSplittingScheme.scale_a,
        ComplexSplittingScheme.conj_a, psiSCr3Scheme_a]; simp; norm_num)
    | (rw [ComplexSplittingScheme.compose_a_ge _ _ _ (by decide), ComplexSplittingScheme.scale_a,
        psiSCr3Scheme_a]; simp; norm_num)

private lemma xiPr4Scheme_b (j : Fin 7) :
    xiPr4Scheme.b j =
      (let s : ℝ := Real.sqrt (59 / 2)
      let b₁ : ℂ := ((13 / 126 : ℝ) : ℂ) - ((s / 63 : ℝ) : ℂ) * Complex.I
      let b₂ : ℂ := ((25 / 63 : ℝ) : ℂ) + ((5 * s / 126 : ℝ) : ℂ) * Complex.I
      ![star b₁ / 2, star b₂ / 2, b₂ / 2, b₁, b₂ / 2, star b₂ / 2, star b₁ / 2] :
        Fin 7 → ℂ) j := by
  rw [xiPr4Scheme_def]
  fin_cases j <;>
    first
    | (rw [ComplexSplittingScheme.compose_b_lt _ _ _ (by decide), ComplexSplittingScheme.scale_b,
        ComplexSplittingScheme.conj_b, psiSCr3Scheme_b]; simp; ring)
    | (rw [ComplexSplittingScheme.compose_b_eq _ _ _ (by decide), ComplexSplittingScheme.scale_b,
        ComplexSplittingScheme.scale_b, ComplexSplittingScheme.conj_b, psiSCr3Scheme_b];
        apply Complex.ext <;> simp <;> ring)
    | (rw [ComplexSplittingScheme.compose_b_gt _ _ _ (by decide), ComplexSplittingScheme.scale_b,
        psiSCr3Scheme_b]; simp; ring)

theorem xiPr4Scheme_isConsistent : xiPr4Scheme.IsConsistent := by
  rw [ComplexSplittingScheme.isConsistent_iff]
  refine ⟨?_, ?_⟩
  · simp [Fin.sum_univ_six, xiPr4Scheme_a]; norm_num
  · rw [Fin.sum_univ_succ, Fin.sum_univ_six]
    simp [xiPr4Scheme_b]; ring

private lemma xiPr4_toPair_a (j : Fin 7) :
    xiPr4Scheme.toPair.a j =
      (![0, 3 / 20, 1 / 5, 3 / 20, 3 / 20, 1 / 5, 3 / 20] : Fin 7 → ℂ) j := by
  cases j using Fin.cases with
  | zero => rw [ComplexSplittingScheme.toPair_a_zero]; rfl
  | succ k => rw [ComplexSplittingScheme.toPair_a_succ, xiPr4Scheme_a]; fin_cases k <;> rfl

private lemma xiPr4_toPair_b (j : Fin 7) :
    xiPr4Scheme.toPair.b j =
      (let s : ℝ := Real.sqrt (59 / 2)
      let b₁ : ℂ := ((13 / 126 : ℝ) : ℂ) - ((s / 63 : ℝ) : ℂ) * Complex.I
      let b₂ : ℂ := ((25 / 63 : ℝ) : ℂ) + ((5 * s / 126 : ℝ) : ℂ) * Complex.I
      ![star b₁ / 2, star b₂ / 2, b₂ / 2, b₁, b₂ / 2, star b₂ / 2, star b₁ / 2] :
        Fin 7 → ℂ) j := by
  rw [ComplexSplittingScheme.toPair_b, xiPr4Scheme_b]

theorem xiPr4Scheme_toPair_isOrder4 : xiPr4Scheme.toPair.IsOrder4 := by
  let s : ℝ := Real.sqrt (59 / 2); have hsq : s ^ 2 = 59 / 2 := Real.sq_sqrt (by norm_num)
  let b₁ : ℂ := ((13 / 126 : ℝ) : ℂ) - ((s / 63 : ℝ) : ℂ) * Complex.I
  let b₂ : ℂ := ((25 / 63 : ℝ) : ℂ) + ((5 * s / 126 : ℝ) : ℂ) * Complex.I
  let P : PairSplittingScheme 7 :=
    ⟨![0, 3 / 20, 1 / 5, 3 / 20, 3 / 20, 1 / 5, 3 / 20],
      ![star b₁ / 2, star b₂ / 2, b₂ / 2, b₁, b₂ / 2, star b₂ / 2, star b₁ / 2]⟩
  have hpref : prefA P = ![0, 3 / 20, 7 / 20, 1 / 2, 13 / 20, 17 / 20, 1] := by
    ext i; fin_cases i <;> simp [P, prefA, Fin.sum_univ_succ] <;> norm_num
  have hprefLt : prefALt P = ![0, 0, 3 / 20, 7 / 20, 1 / 2, 13 / 20, 17 / 20] := by
    ext i; fin_cases i <;> simp [P, prefALt, Fin.sum_univ_succ] <;> norm_num
  refine pair_isOrder4_of_eq rfl (Q := P) xiPr4_toPair_a xiPr4_toPair_b
    (isOrder4_of_aux P (isOrder3_of_aux P ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_)
  · simp [P, Fin.sum_univ_succ]; norm_num
  · simp [P, Fin.sum_univ_succ, b₁, b₂]; ring
  · rw [hpref]; simp [P, Fin.sum_univ_succ, b₁, b₂]; ring
  · rw [hpref]; simp [P, Fin.sum_univ_succ, b₁, b₂]; ring
  · apply Complex.ext
    · simp [P, suffB, Fin.sum_univ_succ, b₁, b₂, Complex.add_re,
        Complex.mul_re, sq]; ring_nf; rw [hsq]; norm_num
    · simp [P, suffB, Fin.sum_univ_succ, b₁, b₂, Complex.add_im,
        Complex.mul_im, sq]; ring
  · rw [hpref]; simp [P, Fin.sum_univ_succ, b₁, b₂]; ring
  · apply Complex.ext
    · simp [P, suffB, Fin.sum_univ_succ, b₁, b₂, Complex.add_re,
        Complex.mul_re, pow_three]; ring_nf; rw [hsq]; norm_num
    · simp [P, suffB, Fin.sum_univ_succ, b₁, b₂, Complex.add_im,
        Complex.mul_im, pow_three]; ring_nf
  · apply Complex.ext
    · rw [hprefLt]; simp [P, suffB, Fin.sum_univ_succ, b₁, b₂, Complex.add_re,
        Complex.mul_re, sq]; ring_nf; rw [hsq]; norm_num
    · rw [hprefLt]; simp [P, suffB, Fin.sum_univ_succ, b₁, b₂, Complex.add_im,
        Complex.mul_im, sq]; ring

/-- Numerical adjoint identity (`Schro-RC-R1tex.tex:740`):
`\overline{\Psi}_{SC,r}^{[3]}(\tau) \Psi_{SC,r}^{[3]}(-\tau) = 1`. -/
theorem psiSCr3Scheme_conj_eval_mul_eval_neg {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (A B : R) (τ : ℂ) :
    psiSCr3Scheme.conj.eval A B τ * psiSCr3Scheme.eval A B (-τ) = 1 :=
  ComplexSplittingScheme.conj_eval_mul_eval_neg_of_isSymmetricConjugate
    psiSCr3Scheme_isSymmetricConjugate A B τ

/-- Reverse numerical adjoint identity (`Schro-RC-R1tex.tex:740`):
`\Psi_{SC,r}^{[3]}(-\tau) \overline{\Psi}_{SC,r}^{[3]}(\tau) = 1`. -/
theorem psiSCr3Scheme_eval_neg_mul_conj_eval {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (A B : R) (τ : ℂ) :
    psiSCr3Scheme.eval A B (-τ) * psiSCr3Scheme.conj.eval A B τ = 1 := by
  have hrev : psiSCr3Scheme.rev = psiSCr3Scheme.conj :=
    ComplexSplittingScheme.rev_eq_conj_of_isSymmetricConjugate psiSCr3Scheme_isSymmetricConjugate
  simpa [hrev] using ComplexSplittingScheme.eval_mul_rev_eval_neg psiSCr3Scheme A B (-τ)

/-! ### 2. Classification of Triple-Composition 4th-Order Solutions (`Eq. (1.6)`) -/

private lemma omega3_val_zero :
    Complex.exp (2 * Complex.I * Real.pi / 3) =
      -1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show 2 * Complex.I * Real.pi / 3 =
      ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; simp; ring

private lemma omega3_val_one :
    Complex.exp (2 * Complex.I * Real.pi * 2 / 3) =
      -1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show 2 * Complex.I * Real.pi * 2 / 3 =
      ((2 * Real.pi - (Real.pi - Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_pi_sub,
    Real.sin_two_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]; simp; ring

private lemma eq_psiPc4Gamma_of_cube_eq {g : ℂ} (hpoly : 6 * g ^ 3 - 12 * g ^ 2 + 6 * g - 1 = 0) :
    (fun j : Fin 3 ↦ ![g, 1 - 2 * g, g] j) = yoshida4Gamma ∨
      (fun j : Fin 3 ↦ ![g, 1 - 2 * g, g] j) = psiPc4Gamma 0 ∨
      (fun j : Fin 3 ↦ ![g, 1 - 2 * g, g] j) = psiPc4Gamma 1 := by
  have hg_ne : g ≠ 0 := fun h ↦ by simp [h] at hpoly
  let c : ℂ := 2 - 1 / g
  have hgc : (2 - c) * g = 1 := by dsimp [c]; field_simp; ring
  have hc3 : c ^ 3 = 2 := by
    have heq : (c ^ 3 - 2) * g ^ 3 = 6 * g ^ 3 - 12 * g ^ 2 + 6 * g - 1 := by
      dsimp [c]; field_simp; ring
    rw [hpoly] at heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (pow_ne_zero 3 hg_ne))
  let c₂ : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₂3 : (c₂ : ℂ) ^ 3 = 2 := by
    exact_mod_cast (show c₂ ^ 3 = 2 by
      dsimp [c₂]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
  let ω : ℂ := c / (c₂ : ℂ)
  have hc₂_ne : (c₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₂_pos.ne'
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]; rw [div_pow, hc3, hc₂3, div_self (by norm_num)]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let ω₀ : ℂ := -1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  let ω₁ : ℂ := -1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  have hω_sum : ω₀ + ω₁ = -1 := by dsimp [ω₀, ω₁]; ring
  have hω_mul : ω₀ * ω₁ = 1 := by
    dsimp [ω₀, ω₁]
    rw [show (-1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
        (-1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) =
        1 / 4 - (((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ 2) * Complex.I ^ 2 by ring,
      Complex.I_sq, ← Complex.ofReal_pow]
    norm_num [div_pow, hsq]
  have hprod : (ω - 1) * ((ω - ω₀) * (ω - ω₁)) = 0 := by
    have hq : (ω - ω₀) * (ω - ω₁) = ω ^ 2 + ω + 1 := by
      calc (ω - ω₀) * (ω - ω₁) = ω ^ 2 - (ω₀ + ω₁) * ω + ω₀ * ω₁ := by ring
        _ = ω ^ 2 + ω + 1 := by rw [hω_sum, hω_mul]; ring
    rw [hq]; linear_combination hω3
  have hω_cases : ω = 1 ∨ ω = ω₀ ∨ ω = ω₁ := by
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · rcases mul_eq_zero.mp h2 with h0 | h1
      · exact Or.inr (Or.inl (sub_eq_zero.mp h0))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h1))
  have hg_eq : ∀ w : ℂ, c = (c₂ : ℂ) * w → g = 1 / (2 - (c₂ : ℂ) * w) := by
    intro w hcw; rw [hcw] at hgc; exact eq_one_div_of_mul_eq_one_right hgc
  rcases hω_cases with h1 | h0 | h1
  · have hc_eq : c = (c₂ : ℂ) := by simpa [ω] using (div_eq_iff hc₂_ne).mp h1
    have hg1 : g = 1 / (2 - (c₂ : ℂ)) := by simpa using hg_eq 1 (by simpa using hc_eq)
    left; ext j; fin_cases j <;> simp [yoshida4Gamma_apply, hg1, c₂]
  · have hc_eq : c = (c₂ : ℂ) * ω₀ := ((div_eq_iff hc₂_ne).mp h0).trans (mul_comm ω₀ _)
    have hω0' : ω₀ = Complex.exp (2 * Complex.I * Real.pi / 3) := omega3_val_zero.symm
    have hg1 : g = 1 / (2 - (c₂ : ℂ) * Complex.exp (2 * Complex.I * Real.pi / 3)) := by
      simpa [hω0'] using hg_eq ω₀ hc_eq
    right; left; ext j; fin_cases j <;> simp [psiPc4Gamma_apply, hg1, c₂]
  · have hc_eq : c = (c₂ : ℂ) * ω₁ := ((div_eq_iff hc₂_ne).mp h1).trans (mul_comm ω₁ _)
    have hω1' : ω₁ = Complex.exp (2 * Complex.I * Real.pi * 2 / 3) := omega3_val_one.symm
    have hg1 : g = 1 / (2 - (c₂ : ℂ) * Complex.exp (2 * Complex.I * Real.pi * 2 / 3)) := by
      simpa [hω1'] using hg_eq ω₁ hc_eq
    right; right; ext j; fin_cases j <;> simp [psiPc4Gamma_apply, hg1, c₂]

/-- Exact 5-element classification of all solutions to Eq. `(1.6)`
(`Schro-RC-R1tex.tex:226-245`): Yoshida (`yoshida4Gamma`), `\Psi_{P,c}^{[4]}` (`psiPc4Gamma`),
and `\Psi_{SC,c}^{[4]}` (`psiSCc4Gamma`). -/
theorem isTripleCompOrder4_iff_mem (γ : Fin 3 → ℂ) :
    IsTripleCompOrder4 γ ↔
      γ = yoshida4Gamma ∨ γ = psiPc4Gamma 0 ∨ γ = psiPc4Gamma 1 ∨
        γ = psiSCc4Gamma 1 ∨ γ = psiSCc4Gamma (-1) := by
  constructor
  · intro h
    rw [isTripleCompOrder4_iff] at h
    rcases h with ⟨h1, h2, h3⟩
    simp only [Fin.sum_univ_three, Finset.sum_filter, Fin.lt_def, Fin.val_zero, Fin.val_one,
      Fin.val_two] at h1 h2 h3
    norm_num at h3
    have hg1 : γ 1 = 1 - γ 0 - γ 2 := by linear_combination h1
    have h2' : -3 * γ 0 ^ 2 * γ 2 + 3 * γ 0 ^ 2 - 3 * γ 0 * γ 2 ^ 2 + 6 * γ 0 * γ 2 -
        3 * γ 0 + 3 * γ 2 ^ 2 - 3 * γ 2 + 1 = 0 := by
      rw [hg1] at h2; linear_combination h2
    have h3' : (γ 0 - 1) * (γ 0 - γ 2) * (γ 2 - 1) * (2 * γ 0 + 2 * γ 2 - 1) = 0 := by
      rw [hg1] at h3; linear_combination h3
    rcases mul_eq_zero.mp h3' with hlin | hsum
    · rcases mul_eq_zero.mp hlin with hpair | hg2_one
      · rcases mul_eq_zero.mp hpair with hg0_one | hg0_eq_g2
        · exfalso; have h0 : γ 0 = 1 := sub_eq_zero.mp hg0_one
          rw [h0] at h2'; ring_nf at h2'; norm_num at h2'
        · have h02 : γ 2 = γ 0 := (sub_eq_zero.mp hg0_eq_g2).symm
          have hg_eq : γ = fun j : Fin 3 ↦ ![γ 0, 1 - 2 * γ 0, γ 0] j := by
            ext j; fin_cases j <;> simp [hg1, h02]; ring
          have hpoly : 6 * γ 0 ^ 3 - 12 * γ 0 ^ 2 + 6 * γ 0 - 1 = 0 := by
            rw [h02] at h2'; linear_combination -h2'
          rw [hg_eq]
          rcases eq_psiPc4Gamma_of_cube_eq hpoly with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
      · exfalso; have h2_1 : γ 2 = 1 := sub_eq_zero.mp hg2_one
        rw [h2_1] at h2'; ring_nf at h2'; norm_num at h2'
    · have h02 : γ 2 = 1 / 2 - γ 0 := by linear_combination hsum / 2
      have hg1_half : γ 1 = 1 / 2 := by rw [hg1, h02]; ring
      have hquad : 6 * γ 0 ^ 2 - 3 * γ 0 + 1 = 0 := by
        rw [h02] at h2'; linear_combination 4 * h2'
      let s : ℂ := ((Real.sqrt (5 / 3) : ℝ) : ℂ)
      have hs2 : s ^ 2 = 5 / 3 := by
        dsimp [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
      let a₁ : ℂ := 1 / 4 + s / 4 * Complex.I
      let a₂ : ℂ := 1 / 4 - s / 4 * Complex.I
      have hprod : 6 * (γ 0 - a₁) * (γ 0 - a₂) = 0 := by
        have hid : 6 * (γ 0 - a₁) * (γ 0 - a₂) =
            6 * γ 0 ^ 2 - 3 * γ 0 + (3 / 8 + 3 / 8 * s ^ 2) := by
          dsimp [a₁, a₂]; linear_combination (-3 / 8 * s ^ 2) * Complex.I_sq
        rw [hid, hs2]; linear_combination hquad
      rcases mul_eq_zero.mp hprod with h6 | ha
      · have h0 : γ 0 = a₁ := sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left (by norm_num))
        right; right; right; left; ext j; fin_cases j <;>
          simp [psiSCc4Gamma_apply, s, h0, h02, hg1_half, a₁] <;> ring
      · have h0 : γ 0 = a₂ := sub_eq_zero.mp ha
        right; right; right; right; ext j; fin_cases j <;>
          simp [psiSCc4Gamma_apply, s, h0, h02, hg1_half, a₂] <;> ring
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact yoshida4Gamma_isTripleCompOrder4
    · exact psiPc4Gamma_isTripleCompOrder4 0
    · exact psiPc4Gamma_isTripleCompOrder4 1
    · exact psiSCc4Gamma_isTripleCompOrder4 (Or.inl rfl)
    · exact psiSCc4Gamma_isTripleCompOrder4 (Or.inr rfl)

/-! ### 3. Section 4 Equal-`a` 4-Stage Palindromic Uniqueness (`\Psi_{P,r}^{[4]}`) -/

/-- For equal `a_j = 1 / 4` and `s = 4`, the only palindromic 4th-order schemes are
`\Psi_{P,r}^{[4]}` (`psiPr4Scheme`) and its complex conjugate (`Schro-RC-R1tex.tex:692-702`). -/
theorem equal_a_palindromic_s4_unique (S : ComplexSplittingScheme 4)
    (hPal : S.IsPalindromic) (ha : ∀ j : Fin 4, S.a j = 1 / 4) (hOrd : S.toPair.IsOrder4) :
    S = psiPr4Scheme ∨ S = psiPr4Scheme.conj := by
  have hb3' : S.b 3 = S.b 1 := by simpa [Fin.rev] using hPal.2 1
  have hb4' : S.b 4 = S.b 0 := by simpa [Fin.rev] using hPal.2 0
  let P : PairSplittingScheme 5 := ⟨Fin.cases 0 S.a, S.b⟩
  have hP : P.IsOrder4 :=
    pair_isOrder4_of_eq rfl (P := P) (Q := S.toPair) (fun _ ↦ rfl) (fun _ ↦ rfl) hOrd
  have ha_eq : P.a = ![0, 1 / 4, 1 / 4, 1 / 4, 1 / 4] := by
    ext j; fin_cases j
    · rfl
    · exact ha 0
    · exact ha 1
    · exact ha 2
    · exact ha 3
  have hb_eq : P.b = ![S.b 0, S.b 1, S.b 2, S.b 1, S.b 0] := by
    ext j; fin_cases j <;> simp [P, hb3', hb4']
  rw [PairSplittingScheme.isOrder4_iff, PairSplittingScheme.isOrder3_iff,
    PairSplittingScheme.isOrder2_iff, PairSplittingScheme.isOrder1_iff, ha_eq, hb_eq] at hP
  have h1 : S.b 0 + S.b 1 + S.b 2 + S.b 1 + S.b 0 = 1 := by
    simpa [Fin.sum_univ_five] using hP.1.1.1.2
  have h3a : S.b 1 * (1 / 4 : ℂ) ^ 2 + S.b 2 * (1 / 2 : ℂ) ^ 2 + S.b 1 * (3 / 4 : ℂ) ^ 2 +
      S.b 0 * (1 : ℂ) ^ 2 = 1 / 3 := by
    have h := hP.1.2.1
    simp only [Fin.sum_univ_five, Finset.sum_filter, Fin.le_def, Fin.isValue] at h
    norm_num at h
    linear_combination h
  have h3b : (1 / 4 : ℂ) * (S.b 1 + S.b 2 + S.b 1 + S.b 0) ^ 2 +
      (1 / 4 : ℂ) * (S.b 2 + S.b 1 + S.b 0) ^ 2 +
      (1 / 4 : ℂ) * (S.b 1 + S.b 0) ^ 2 + (1 / 4 : ℂ) * S.b 0 ^ 2 = 1 / 3 := by
    have h := hP.1.2.2
    simp only [Fin.sum_univ_five, Finset.sum_filter, Fin.le_def, Fin.isValue] at h
    norm_num at h
    linear_combination h
  have hb2 : S.b 2 = 1 - 2 * S.b 0 - 2 * S.b 1 := by linear_combination h1
  have hb1 : S.b 1 = 2 / 3 - 4 * S.b 0 := by rw [hb2] at h3a; linear_combination 8 * h3a
  have hquad : (S.b 0 - (1 / 10 - Complex.I / 30)) *
      (S.b 0 - (1 / 10 + Complex.I / 30)) = 0 := by
    have hpoly : 90 * S.b 0 ^ 2 - 18 * S.b 0 + 1 = 0 := by
      rw [hb2, hb1] at h3b; linear_combination 18 * h3b
    linear_combination hpoly / 90 - (1 / 900 : ℂ) * Complex.I_sq
  rcases mul_eq_zero.mp hquad with h | h
  · have h0 : S.b 0 = 1 / 10 - Complex.I / 30 := sub_eq_zero.mp h
    have h1' : S.b 1 = 4 / 15 + 2 * Complex.I / 15 := by rw [hb1, h0]; ring
    have h2' : S.b 2 = 4 / 15 - Complex.I / 5 := by rw [hb2, h0, h1']; ring
    left; ext j
    · rw [ha j, psiPr4Scheme_a]; fin_cases j <;> rfl
    · rw [psiPr4Scheme_b]; fin_cases j <;> simp [hb3', hb4', h0, h1', h2']
  · have h0 : S.b 0 = 1 / 10 + Complex.I / 30 := sub_eq_zero.mp h
    have h1' : S.b 1 = 4 / 15 - 2 * Complex.I / 15 := by rw [hb1, h0]; ring
    have h2' : S.b 2 = 4 / 15 + Complex.I / 5 := by rw [hb2, h0, h1']; ring
    right; ext j
    · rw [ComplexSplittingScheme.conj_a, ha j, psiPr4Scheme_a]; fin_cases j <;> simp
    · rw [ComplexSplittingScheme.conj_b, psiPr4Scheme_b]; fin_cases j <;>
        simp [hb3', hb4', h0, h1', h2'] <;> ring

/-! ### 4. Minimal Stage Count `s ≥ 5` for Non-Real `s`-Stage SC Schemes with Real `a_j` -/

/-- No non-real 4-stage symmetric-conjugate splitting scheme with real `a_j` achieves order 4:
every `s = 4` SC 4th-order scheme with real `a_j` must have all `b_j` real
(`Schro-RC-R1tex.tex:712`). -/
theorem isRealCoeffs_of_isSymmetricConjugate_realA_s4 (S : ComplexSplittingScheme 4)
    (hSym : S.IsSymmetricConjugate) (hRealA : S.IsRealA) (hCons : S.IsConsistent)
    (hOrd : S.toPair.IsOrder4) : S.IsRealCoeffs := by
  have ha0i : (S.a 0).im = 0 := hRealA 0
  have ha1i : (S.a 1).im = 0 := hRealA 1
  have ha2r : S.a 2 = star (S.a 1) := by simpa [Fin.rev] using hSym.1 1
  have ha3r : S.a 3 = star (S.a 0) := by simpa [Fin.rev] using hSym.1 0
  have ha2_eq : S.a 2 = S.a 1 := by rw [ha2r]; apply Complex.ext <;> simp [ha1i]
  have ha3_eq : S.a 3 = S.a 0 := by rw [ha3r]; apply Complex.ext <;> simp [ha0i]
  have hb3_eq : S.b 3 = star (S.b 1) := by simpa [Fin.rev] using hSym.2 1
  have hb4_eq : S.b 4 = star (S.b 0) := by simpa [Fin.rev] using hSym.2 0
  have hb2i : (S.b 2).im = 0 := by
    have h2 : (S.b 2).im = -(S.b 2).im := by
      simpa [Fin.rev] using congrArg Complex.im (hSym.2 2)
    linarith
  let A₁ : ℝ := (S.a 0).re
  let A₂ : ℝ := (S.a 1).re
  let b1r : ℝ := (S.b 0).re; let b1i : ℝ := (S.b 0).im
  let b2r : ℝ := (S.b 1).re; let b2i : ℝ := (S.b 1).im
  let b3r : ℝ := (S.b 2).re
  have hca : A₂ = 1 / 2 - A₁ := by
    have h := congrArg Complex.re hCons.1
    rw [Fin.sum_univ_four, ha2_eq, ha3_eq] at h
    simp only [Complex.add_re, Complex.one_re] at h
    change A₁ + A₂ + A₂ + A₁ = 1 at h
    linarith
  have hcb : b3r = 1 - 2 * b1r - 2 * b2r := by
    have h := congrArg Complex.re hCons.2
    rw [Fin.sum_univ_five, hb3_eq, hb4_eq] at h
    simp only [Complex.add_re, Complex.one_re, RCLike.star_def, Complex.conj_re] at h
    change b1r + b2r + b3r + b2r + b1r = 1 at h
    linarith
  let a₁ : ℂ := (A₁ : ℂ)
  let a₂ : ℂ := ((1 / 2 - A₁ : ℝ) : ℂ)
  let B₁ : ℂ := (b1r : ℂ) + (b1i : ℂ) * Complex.I
  let B₂ : ℂ := (b2r : ℂ) + (b2i : ℂ) * Complex.I
  let B₃ : ℂ := ((1 - 2 * b1r - 2 * b2r : ℝ) : ℂ)
  let B₂' : ℂ := (b2r : ℂ) - (b2i : ℂ) * Complex.I
  let B₁' : ℂ := (b1r : ℂ) - (b1i : ℂ) * Complex.I
  have ha0 : S.a 0 = a₁ := Complex.ext rfl ha0i
  have ha1 : S.a 1 = a₂ := Complex.ext (by dsimp [A₂] at hca; exact hca) ha1i
  have ha2 : S.a 2 = a₂ := ha2_eq.trans ha1
  have ha3 : S.a 3 = a₁ := ha3_eq.trans ha0
  have hb0 : S.b 0 = B₁ := by apply Complex.ext <;> simp [B₁, b1r, b1i]
  have hb1 : S.b 1 = B₂ := by apply Complex.ext <;> simp [B₂, b2r, b2i]
  have hb2 : S.b 2 = B₃ := Complex.ext (by dsimp [b3r] at hcb; exact hcb) hb2i
  have hb3 : S.b 3 = B₂' := by rw [hb3_eq]; apply Complex.ext <;> simp [B₂', b2r, b2i]
  have hb4 : S.b 4 = B₁' := by rw [hb4_eq]; apply Complex.ext <;> simp [B₁', b1r, b1i]
  let P : PairSplittingScheme 5 := ⟨Fin.cases 0 S.a, S.b⟩
  have hP : P.IsOrder4 :=
    pair_isOrder4_of_eq rfl (P := P) (Q := S.toPair) (fun _ ↦ rfl) (fun _ ↦ rfl) hOrd
  have Pa0 : P.a 0 = 0 := rfl
  have Pa1 : P.a 1 = a₁ := ha0
  have Pa2 : P.a 2 = a₂ := ha1
  have Pa3 : P.a 3 = a₂ := ha2
  have Pa4 : P.a 4 = a₁ := ha3
  have Pb0 : P.b 0 = B₁ := hb0
  have Pb1 : P.b 1 = B₂ := hb1
  have Pb2 : P.b 2 = B₃ := hb2
  have Pb3 : P.b 3 = B₂' := hb3
  have Pb4 : P.b 4 = B₁' := hb4
  have ha12 : a₁ + a₂ = 1 / 2 := by dsimp [a₁, a₂]; push_cast; ring
  have hpA0 : prefA P 0 = 0 := by simp [prefA, Pa0]
  have hpA1 : prefA P 1 = a₁ := by simp [prefA, Fin.sum_univ_five, Pa0, Pa1]
  have hpA2 : prefA P 2 = 1 / 2 := by
    simp only [prefA, Fin.sum_univ_five, Fin.le_def, Fin.isValue]; norm_num
    rw [Pa0, Pa1, Pa2, zero_add]; exact ha12
  have hpA3 : prefA P 3 = 1 - a₁ := by
    simp only [prefA, Fin.sum_univ_five, Fin.le_def, Fin.isValue]; norm_num
    rw [Pa0, Pa1, Pa2, Pa3]; linear_combination 2 * ha12
  have hpA4 : prefA P 4 = 1 := by
    simp only [prefA, Fin.sum_univ_five, Fin.le_def, Fin.isValue]; norm_num
    rw [Pa0, Pa1, Pa2, Pa3, Pa4]; linear_combination 2 * ha12
  have hpAL1 : prefALt P 1 = 0 := by simp [prefALt, Pa0]
  have hpAL2 : prefALt P 2 = a₁ := by simp [prefALt, Fin.sum_univ_five, Pa0, Pa1]
  have hpAL3 : prefALt P 3 = 1 / 2 := by
    simp only [prefALt, Fin.sum_univ_five, Fin.lt_def, Fin.isValue]; norm_num
    rw [Pa0, Pa1, Pa2, zero_add]; exact ha12
  have hpAL4 : prefALt P 4 = 1 - a₁ := by
    simp only [prefALt, Fin.sum_univ_five, Fin.lt_def, Fin.isValue]; norm_num
    rw [Pa0, Pa1, Pa2, Pa3]; linear_combination 2 * ha12
  have hsB1 : suffB P 1 = B₂ + B₃ + B₂' + B₁' := by
    simp [suffB, Fin.sum_univ_five, Pb1, Pb2, Pb3, Pb4]
  have hsB2 : suffB P 2 = B₃ + B₂' + B₁' := by
    simp [suffB, Fin.sum_univ_five, Pb2, Pb3, Pb4]
  have hsB3 : suffB P 3 = B₂' + B₁' := by simp [suffB, Fin.sum_univ_five, Pb3, Pb4]
  have hsB4 : suffB P 4 = B₁' := by simp [suffB, Fin.sum_univ_five, Pb4]
  have h2 : B₂ * a₁ + B₃ * (1 / 2) + B₂' * (1 - a₁) + B₁' = 1 / 2 := by
    have h := hP.1.1.2
    simp only [Finset.sum_filter] at h
    change ∑ i : Fin 5, P.b i * prefA P i = 1 / 2 at h
    rw [Fin.sum_univ_five, hpA0, hpA1, hpA2, hpA3, hpA4, Pb1, Pb2, Pb3, Pb4,
      mul_zero, zero_add, mul_one] at h
    exact h
  have h3a : B₂ * a₁ ^ 2 + B₃ * (1 / 4) + B₂' * (1 - a₁) ^ 2 + B₁' = 1 / 3 := by
    have h := hP.1.2.1
    simp only [Finset.sum_filter] at h
    change ∑ i : Fin 5, P.b i * prefA P i ^ 2 = 1 / 3 at h
    rw [Fin.sum_univ_five, hpA0, hpA1, hpA2, hpA3, hpA4, Pb1, Pb2, Pb3, Pb4] at h
    linear_combination h
  have h3b : a₁ * (B₂ + B₃ + B₂' + B₁') ^ 2 + a₂ * (B₃ + B₂' + B₁') ^ 2 +
      a₂ * (B₂' + B₁') ^ 2 + a₁ * B₁' ^ 2 = 1 / 3 := by
    have h := hP.1.2.2
    simp only [Finset.sum_filter] at h
    change ∑ i : Fin 5, P.a i * suffB P i ^ 2 = 1 / 3 at h
    rw [Fin.sum_univ_five, hsB1, hsB2, hsB3, hsB4, Pa0, Pa1, Pa2, Pa3, Pa4,
      zero_mul, zero_add] at h
    exact h
  have h4a : B₂ * a₁ ^ 3 + B₃ * (1 / 8) + B₂' * (1 - a₁) ^ 3 + B₁' = 1 / 4 := by
    have h := hP.2.1
    simp only [Finset.sum_filter] at h
    change ∑ i : Fin 5, P.b i * prefA P i ^ 3 = 1 / 4 at h
    rw [Fin.sum_univ_five, hpA0, hpA1, hpA2, hpA3, hpA4, Pb1, Pb2, Pb3, Pb4] at h
    linear_combination h
  have h4c : a₁ ^ 2 * (B₂ + B₃ + B₂' + B₁') ^ 2 + a₂ ^ 2 * (B₃ + B₂' + B₁') ^ 2 +
      a₂ ^ 2 * (B₂' + B₁') ^ 2 + a₁ ^ 2 * B₁' ^ 2 +
      2 * (a₂ * a₁ * (B₃ + B₂' + B₁') ^ 2 + a₂ * (1 / 2) * (B₂' + B₁') ^ 2 +
        a₁ * (1 - a₁) * B₁' ^ 2) = 1 / 6 := by
    have h := hP.2.2.2
    simp only [Finset.sum_filter] at h
    change (∑ i : Fin 5, P.a i ^ 2 * suffB P i ^ 2) +
      2 * ∑ i : Fin 5, P.a i * prefALt P i * suffB P i ^ 2 = 1 / 6 at h
    rw [Fin.sum_univ_five, Fin.sum_univ_five, hpAL1, hpAL2, hpAL3, hpAL4,
      hsB1, hsB2, hsB3, hsB4, Pa0, Pa1, Pa2, Pa3, Pa4] at h
    linear_combination h
  have im_part (x y : ℝ) : (((x : ℂ) + (y : ℂ) * Complex.I).im) = y := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have re_part (x y : ℝ) : (((x : ℂ) + (y : ℂ) * Complex.I).re) = x := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have half_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have third_re : ((1 / 3 : ℂ)).re = 1 / 3 := by norm_num
  have half_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
  have fourth_im : ((1 / 4 : ℂ)).im = 0 := by norm_num
  have sixth_im : ((1 / 6 : ℂ)).im = 0 := by norm_num
  have him2 : 2 * A₁ * b2i - b1i - b2i = 0 := by
    have h : (((1 / 2 : ℝ) : ℂ) + ((2 * A₁ * b2i - b1i - b2i : ℝ) : ℂ) * Complex.I) = 1 / 2 := by
      calc (((1 / 2 : ℝ) : ℂ) + ((2 * A₁ * b2i - b1i - b2i : ℝ) : ℂ) * Complex.I)
          = B₂ * a₁ + B₃ * (1 / 2) + B₂' * (1 - a₁) + B₁' := by
            dsimp [a₁, B₁, B₂, B₃, B₂', B₁']; push_cast; ring
        _ = 1 / 2 := h2
    have him := congrArg Complex.im h
    rw [im_part, half_im] at him
    exact him
  have hb1i_eq : b1i = (2 * A₁ - 1) * b2i := by linarith
  have hre3a : 2 * A₁ ^ 2 * b2r - 2 * A₁ * b2r + b1r / 2 + b2r / 2 - 1 / 12 = 0 := by
    have h : (((2 * A₁ ^ 2 * b2r - 2 * A₁ * b2r + b1r / 2 + b2r / 2 + 1 / 4 : ℝ) : ℂ) +
        (((2 * A₁ - 1) * b2i - b1i : ℝ) : ℂ) * Complex.I) = 1 / 3 := by
      calc (((2 * A₁ ^ 2 * b2r - 2 * A₁ * b2r + b1r / 2 + b2r / 2 + 1 / 4 : ℝ) : ℂ) +
            (((2 * A₁ - 1) * b2i - b1i : ℝ) : ℂ) * Complex.I)
          = B₂ * a₁ ^ 2 + B₃ * (1 / 4) + B₂' * (1 - a₁) ^ 2 + B₁' := by
            dsimp [a₁, B₁, B₂, B₃, B₂', B₁']; push_cast; ring
        _ = 1 / 3 := h3a
    have hre := congrArg Complex.re h
    rw [re_part, third_re] at hre
    linarith
  have him4a : 2 * A₁ ^ 3 * b2i - 3 * A₁ ^ 2 * b2i + 3 * A₁ * b2i - b1i - b2i = 0 := by
    have h : (((1 / 8 + 3 / 4 * b1r + 3 / 4 * b2r - 3 * A₁ * b2r + 3 * A₁ ^ 2 * b2r :
        ℝ) : ℂ) + ((2 * A₁ ^ 3 * b2i - 3 * A₁ ^ 2 * b2i + 3 * A₁ * b2i - b1i - b2i : ℝ) : ℂ) *
        Complex.I) = 1 / 4 := by
      calc (((1 / 8 + 3 / 4 * b1r + 3 / 4 * b2r - 3 * A₁ * b2r + 3 * A₁ ^ 2 * b2r :
            ℝ) : ℂ) + ((2 * A₁ ^ 3 * b2i - 3 * A₁ ^ 2 * b2i + 3 * A₁ * b2i - b1i - b2i : ℝ) : ℂ) *
            Complex.I)
          = B₂ * a₁ ^ 3 + B₃ * (1 / 8) + B₂' * (1 - a₁) ^ 3 + B₁' := by
            dsimp [a₁, B₁, B₂, B₃, B₂', B₁']; push_cast; ring
        _ = 1 / 4 := h4a
    have him := congrArg Complex.im h
    rw [im_part, fourth_im] at him
    exact him
  have hfac : A₁ * b2i * (A₁ - 1) * (2 * A₁ - 1) = 0 := by
    rw [hb1i_eq] at him4a; linear_combination him4a
  have hb2i_zero : b2i = 0 := by
    by_contra hb2i_ne
    have hcases : A₁ = 0 ∨ A₁ = 1 ∨ A₁ = 1 / 2 := by
      rcases mul_eq_zero.mp hfac with h0 | hhalf
      · rcases mul_eq_zero.mp h0 with h1 | h1
        · exact Or.inl ((mul_eq_zero.mp h1).resolve_right hb2i_ne)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
      · exact Or.inr (Or.inr (by linear_combination hhalf / 2))
    rcases hcases with h0 | h1 | hh
    · have ha1_0 : a₁ = 0 := by simp [a₁, h0]
      have ha2_0 : a₂ = 1 / 2 := by simp [a₂, h0]
      have hb1i0 : b1i = -b2i := by rw [hb1i_eq, h0]; ring
      have hsum : b1r + b2r = 1 / 6 := by rw [h0] at hre3a; linarith
      have h3b_0 : (1 / 2 : ℝ) * (1 - (b1r + b2r)) ^ 2 + (1 / 2 : ℝ) * (b1r + b2r) ^ 2 = 1 / 3 := by
        have hc : (((1 / 2 : ℝ) * (1 - (b1r + b2r)) ^ 2 + (1 / 2 : ℝ) * (b1r + b2r) ^ 2 : ℝ) :
            ℂ) = ((1 / 3 : ℝ) : ℂ) := by
          calc (((1 / 2 : ℝ) * (1 - (b1r + b2r)) ^ 2 + (1 / 2 : ℝ) * (b1r + b2r) ^ 2 : ℝ) : ℂ)
              = a₁ * (B₂ + B₃ + B₂' + B₁') ^ 2 + a₂ * (B₃ + B₂' + B₁') ^ 2 +
                  a₂ * (B₂' + B₁') ^ 2 + a₁ * B₁' ^ 2 := by
                rw [ha1_0, ha2_0]; dsimp [B₁, B₂, B₃, B₂', B₁']; push_cast [hb1i0]; ring
            _ = ((1 / 3 : ℝ) : ℂ) := by push_cast; exact h3b
        exact_mod_cast hc
      rw [hsum] at h3b_0; norm_num at h3b_0
    · have ha1_1 : a₁ = 1 := by simp [a₁, h1]
      have ha2_1 : a₂ = -1 / 2 := by simp [a₂, h1]; norm_num
      have hb1i1 : b1i = b2i := by rw [hb1i_eq, h1]; ring
      have hsum : b1r + b2r = 1 / 6 := by rw [h1] at hre3a; linarith
      have sq_im (x y : ℝ) : (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2).im = 2 * x * y := by
        have h : (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) =
            ((x ^ 2 - y ^ 2 : ℝ) : ℂ) + ((2 * x * y : ℝ) : ℂ) * Complex.I := by
          push_cast; linear_combination (y : ℂ) ^ 2 * Complex.I_sq
        rw [h, im_part]
      have hs1 : B₂ + B₃ + B₂' + B₁' = ((1 - b1r : ℝ) : ℂ) + ((-b2i : ℝ) : ℂ) * Complex.I := by
        dsimp [B₁, B₂, B₃, B₂', B₁']; push_cast [hb1i1]; ring
      have hs2 : B₃ + B₂' + B₁' =
          ((1 - b1r - b2r : ℝ) : ℂ) + ((-2 * b2i : ℝ) : ℂ) * Complex.I := by
        dsimp [B₁, B₂, B₃, B₂', B₁']; push_cast [hb1i1]; ring
      have hs3 : B₂' + B₁' = ((b1r + b2r : ℝ) : ℂ) + ((-2 * b2i : ℝ) : ℂ) * Complex.I := by
        dsimp [B₁, B₂, B₃, B₂', B₁']; push_cast [hb1i1]; ring
      have hs4 : B₁' = ((b1r : ℝ) : ℂ) + ((-b2i : ℝ) : ℂ) * Complex.I := by
        dsimp [B₁, B₂, B₃, B₂', B₁']; push_cast [hb1i1]; ring
      have h4c' : (B₂ + B₃ + B₂' + B₁') ^ 2 - (3 / 4 : ℂ) * (B₃ + B₂' + B₁') ^ 2 -
          (1 / 4 : ℂ) * (B₂' + B₁') ^ 2 + B₁' ^ 2 = 1 / 6 := by
        rw [ha1_1, ha2_1] at h4c; linear_combination h4c
      rw [hs1, hs2, hs3, hs4] at h4c'
      have him := congrArg Complex.im h4c'
      rw [Complex.add_im, Complex.sub_im, Complex.sub_im, Complex.mul_im, Complex.mul_im,
        show ((3 / 4 : ℂ)).im = 0 by norm_num, show ((3 / 4 : ℂ)).re = 3 / 4 by norm_num,
        show ((1 / 4 : ℂ)).im = 0 by norm_num, show ((1 / 4 : ℂ)).re = 1 / 4 by norm_num,
        sq_im, sq_im, sq_im, sq_im, sixth_im] at him
      have him' : (1 - 2 * (b1r + b2r)) * b2i = 0 := by linarith
      rw [hsum] at him'; norm_num at him'
      exact hb2i_ne him'
    · have ha1_h : a₁ = 1 / 2 := by simp [a₁, hh]
      have ha2_h : a₂ = 0 := by simp [a₂, hh]
      have hb1ih : b1i = 0 := by rw [hb1i_eq, hh]; ring
      have hb1r : b1r = 1 / 6 := by rw [hh] at hre3a; linarith
      have h3b_h : (1 / 2 : ℝ) * (1 - b1r) ^ 2 + (1 / 2 : ℝ) * b1r ^ 2 = 1 / 3 := by
        have hc : (((1 / 2 : ℝ) * (1 - b1r) ^ 2 + (1 / 2 : ℝ) * b1r ^ 2 : ℝ) : ℂ) =
            ((1 / 3 : ℝ) : ℂ) := by
          calc (((1 / 2 : ℝ) * (1 - b1r) ^ 2 + (1 / 2 : ℝ) * b1r ^ 2 : ℝ) : ℂ)
              = a₁ * (B₂ + B₃ + B₂' + B₁') ^ 2 + a₂ * (B₃ + B₂' + B₁') ^ 2 +
                  a₂ * (B₂' + B₁') ^ 2 + a₁ * B₁' ^ 2 := by
                rw [ha1_h, ha2_h]; dsimp [B₁, B₂, B₃, B₂', B₁']; push_cast [hb1ih]; ring
            _ = ((1 / 3 : ℝ) : ℂ) := by push_cast; exact h3b
        exact_mod_cast hc
      rw [hb1r] at h3b_h; norm_num at h3b_h
  have hb1i_zero : b1i = 0 := by rw [hb1i_eq, hb2i_zero, mul_zero]
  rw [ComplexSplittingScheme.isRealCoeffs_iff]
  refine ⟨hRealA, fun j ↦ ?_⟩
  fin_cases j
  · exact hb1i_zero
  · exact hb2i_zero
  · exact hb2i
  · change (S.b 3).im = 0; rw [hb3]; simp [B₂', hb2i_zero]
  · change (S.b 4).im = 0; rw [hb4]; simp [B₁', hb1i_zero]

end Papers.arxiv_2104_02412
