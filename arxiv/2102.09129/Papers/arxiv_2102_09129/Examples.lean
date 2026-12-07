module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Minimally Intersective
   Polynomials with Arbitrarily Many Quadratic Factors", arXiv:2102.09129,
   https://arxiv.org/abs/2102.09129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09129.MainTheorem

import Mathlib.Tactic.NormNum.Prime

/-!
# Explicit Examples of Minimally Intersective Polynomials with 4 and 5 Quadratic Factors

This module formalizes Section 6 of Bhawesh Mishra, *Minimally Intersective Polynomials with
Arbitrarily Many Quadratic Factors* (`arXiv:2102.09129`):

* **Section 6.1** (`exampleFourPoly`, `isMinimallyIntersective_exampleFourPoly`): verifies that
  $f_4(X) = (X^2 - 15)(X^2 - 17)(X^2 - 255)(X^2 - 2161)$ satisfies the Section 3 admissibility
  conditions for $n = 4$ and is minimally intersective in $\mathbb{Z}[X]$.
* **Section 6.2** (`exampleFivePoly`, `not_isMinimallyIntersective_exampleFivePoly`,
  `repairedExampleFivePoly`, `isMinimallyIntersective_repairedExampleFivePoly`): proves that the
  printed quintic-factor candidate
  $f_5(X) = (X^2 - 15)(X^2 - 17)(X^2 - 557)(X^2 - 255)(X^2 - 871711)$ is intersective but
  fails minimal intersectivity because $a_3 = 557 \equiv 2 \pmod 3$ and $a_5 = 871711 \equiv 1
  \pmod 3$ use the even-$n$ residues modulo $p_1 = 3$ (and $a_5 \equiv 7 \pmod 8$), making the
  proper divisor $(X^2 - 15)(X^2 - 17)(X^2 - 255)(X^2 - 871711)$ already intersective; and proves
  minimal intersectivity for the corrected Section 3 quintic-factor polynomial
  $(X^2 - 15)(X^2 - 17)(X^2 - 277)(X^2 - 255)(X^2 - 1739561)$.

## Formalization notes

* In Section 6.2 (`main.tex` lines 437–449, `arXiv:2102.09129v2`), the printed sequence
  $(15, 17, 557, 255, 871711)$ has $a_3 = 557 \equiv 2 \pmod 3$, $a_5 = 871711 \equiv 1 \pmod 3$,
  and $a_5 \equiv 7 \pmod 8$, so its proper divisor
  $(X^2 - 15)(X^2 - 17)(X^2 - 255)(X^2 - 871711)$ is already intersective.
-/

@[expose] public section

namespace Papers.arxiv_2102_09129

open PaperLib

private lemma even_four : Even (4 : ℕ) := by decide

private lemma not_even_five : ¬ Even (5 : ℕ) := by decide

private lemma legendreSym_three_two : @legendreSym 3 ⟨by decide⟩ 2 ≠ 1 := by decide

private lemma legendreSym_five_two : @legendreSym 5 ⟨by decide⟩ 2 ≠ 1 := by decide

private lemma legendreSym_17_2161 : @legendreSym 17 ⟨by decide⟩ 2161 = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hnz : ((2161 : ℤ) : ZMod 17) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
  exact (legendreSym.eq_one_iff 17 hnz).mpr ⟨(6 : ZMod 17), rfl⟩

private lemma legendreSym_17_871711 : @legendreSym 17 ⟨by decide⟩ 871711 = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hnz : ((871711 : ℤ) : ZMod 17) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
  exact (legendreSym.eq_one_iff 17 hnz).mpr ⟨(6 : ZMod 17), rfl⟩

private lemma legendreSym_17_1739561 : @legendreSym 17 ⟨by decide⟩ 1739561 = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hnz : ((1739561 : ℤ) : ZMod 17) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
  exact (legendreSym.eq_one_iff 17 hnz).mpr ⟨(6 : ZMod 17), rfl⟩

private lemma admissibleBaseParams_three_five : AdmissibleBaseParams 3 5 2 1 2 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by norm_num, fun _ ↦ legendreSym_three_two, fun hp₁ ↦ ?_,
    by norm_num, fun _ ↦ legendreSym_five_two, fun hp₂ ↦ ?_⟩
  · have : Fact (Nat.Prime 3) := ⟨hp₁⟩
    exact legendreSym.at_one 3
  · have : Fact (Nat.Prime 5) := ⟨hp₂⟩
    exact legendreSym.at_one 5

private lemma sqfreeCore_dvd_self (m : ℕ) : Nat.sqfreeCore m ∣ m :=
  ⟨Nat.sqfreeRoot m ^ 2, by rw [mul_comm, Nat.sqfreeRoot_sq_mul_sqfreeCore]⟩

private lemma sqfreeCore_le_of_prime_dvd {m M : ℕ} (hM : 0 < M)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Nat.sqfreeCore m → p ∣ M) :
    Nat.sqfreeCore m ≤ M := by
  apply Nat.le_of_dvd hM
  have hsq : Squarefree (Nat.sqfreeCore m) := Nat.squarefree_sqfreeCore m
  rw [← Nat.factorization_le_iff_dvd hsq.ne_zero hM.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ Nat.sqfreeCore m
    · have h1 := hsq.natFactorization_le_one p
      have h2 := (Nat.Prime.dvd_iff_one_le_factorization hp hM.ne').mp (hprimes p hp hpd)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

private lemma squarefree_15 : Squarefree 15 := by
  rw [show (15 : ℕ) = 3 * 5 by norm_num]
  exact (Nat.squarefree_mul (by norm_num)).mpr
    ⟨(by decide : Nat.Prime 3).squarefree, (by decide : Nat.Prime 5).squarefree⟩

private lemma squarefree_255 : Squarefree 255 := by
  rw [show (255 : ℕ) = 15 * 17 by norm_num]
  exact (Nat.squarefree_mul (by norm_num)).mpr
    ⟨squarefree_15, (by decide : Nat.Prime 17).squarefree⟩

/-! ### Section 6.1: An Example of Minimally Intersective $f_4(x)$ -/

/-- Sequence $a_1 = 15, a_2 = 17, a_3 = 255, a_4 = 2161$ from Section 6.1. -/
def exampleFourSeq : ℕ → ℕ
  | 1 => 15
  | 2 => 17
  | 3 => 255
  | 4 => 2161
  | _ => 0

/-- Explicit polynomial $f_4(X) = (X^2 - 15)(X^2 - 17)(X^2 - 255)(X^2 - 2161)$ of Section 6.1. -/
noncomputable def exampleFourPoly : Polynomial ℤ :=
  (Polynomial.X ^ 2 - Polynomial.C 15) * (Polynomial.X ^ 2 - Polynomial.C 17) *
    (Polynomial.X ^ 2 - Polynomial.C 255) * (Polynomial.X ^ 2 - Polynomial.C 2161)

/-- Equality of `quadFactorNatPoly 4 exampleFourSeq` with `exampleFourPoly`. -/
theorem quadFactorNatPoly_exampleFourSeq :
    quadFactorNatPoly 4 exampleFourSeq = exampleFourPoly := by
  rw [quadFactorNatPoly_def, quadFactorPoly_def]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp [exampleFourSeq, exampleFourPoly, mul_assoc]

/-- Verification that `exampleFourSeq` satisfies all Section 3 admissibility conditions for $n = 4$
with parameters $(p_1, p_2, b_1, c_1, b_2, c_2) = (3, 5, 2, 1, 2, 1)$. -/
theorem exampleFourSeq_admissible :
    AdmissibleSequence 4 3 5 2 1 2 1 exampleFourSeq := by
  refine ⟨⟨le_rfl, admissibleBaseParams_three_five, rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    simp at hi
  · change Squarefree 17 ∧ ((3 : ℤ) ∣ 17 - (if Even (4 : ℕ) then 2 else 1)) ∧
      ((5 : ℤ) ∣ 17 - 2) ∧
      ∀ T ⊆ Finset.Icc 1 2, Nat.sqfreeCore (∏ j ∈ T.erase 2, exampleFourSeq j) < 17
    simp only [even_four, ↓reduceIte]
    refine ⟨(by norm_num : Nat.Prime 17).squarefree, by omega, by omega, fun T hT ↦ ?_⟩
    have hsub : T.erase 2 ⊆ {1} := by
      intro x hx
      have hx_mem := Finset.mem_erase.mp hx
      have hx_le := Finset.mem_Icc.mp (hT hx_mem.2)
      simp only [Finset.mem_singleton]
      omega
    rcases Finset.subset_singleton_iff.mp hsub with h0 | h1
    · rw [h0, Finset.prod_empty, Nat.sqfreeCore_one]
      omega
    · rw [h1, Finset.prod_singleton]
      simp only [exampleFourSeq]
      rw [Nat.sqfreeCore_of_squarefree squarefree_15]
      omega
  · change (255 : ℕ) =
      if Even (4 : ℕ) then Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 2, exampleFourSeq j)
      else Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 1, exampleFourSeq j)
    simp only [even_four, ↓reduceIte]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [exampleFourSeq]
    exact (Nat.sqfreeCore_of_squarefree squarefree_255).symm
  · change Squarefree 2161 ∧ ((8 : ℤ) ∣ 2161 - 1) ∧
      ((3 : ℤ) ∣ 2161 - (if Even (4 : ℕ) then 1 else 2)) ∧ ((5 : ℤ) ∣ 2161 - 1) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 →
        (∃ i ∈ Finset.Icc 1 3, q ∣ exampleFourSeq i) →
        ∀ hq : q.Prime, @legendreSym q ⟨hq⟩ 2161 = 1) ∧
      ∀ S ⊆ Finset.Icc 1 3, Nat.sqfreeCore (∏ j ∈ S, exampleFourSeq j) < 2161
    simp only [even_four, ↓reduceIte]
    refine ⟨(by norm_num : Nat.Prime 2161).squarefree, by omega, by omega, by omega,
      fun q hq hq2 hq3 hq5 ⟨i, hi, hqi⟩ _ ↦ ?_, fun S hS ↦ ?_⟩
    · have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 := by
        have := Finset.mem_Icc.mp hi
        omega
      have hq17 : q = 17 := by
        rcases hi_cases with rfl | rfl | rfl
        · have h15 : q ∣ 3 * 5 := hqi
          rcases hq.dvd_mul.mp h15 with h3 | h5
          · exact absurd ((Nat.dvd_prime (by decide)).mp h3 |>.resolve_left hq.ne_one) hq3
          · exact absurd ((Nat.dvd_prime (by decide)).mp h5 |>.resolve_left hq.ne_one) hq5
        · exact (Nat.dvd_prime (by decide)).mp hqi |>.resolve_left hq.ne_one
        · have h255 : q ∣ 3 * (5 * 17) := hqi
          rcases hq.dvd_mul.mp h255 with h3 | h85
          · exact absurd ((Nat.dvd_prime (by decide)).mp h3 |>.resolve_left hq.ne_one) hq3
          · rcases hq.dvd_mul.mp h85 with h5 | h17
            · exact absurd ((Nat.dvd_prime (by decide)).mp h5 |>.resolve_left hq.ne_one) hq5
            · exact (Nat.dvd_prime (by decide)).mp h17 |>.resolve_left hq.ne_one
      subst hq17
      exact legendreSym_17_2161
    · have hle : Nat.sqfreeCore (∏ j ∈ S, exampleFourSeq j) ≤ 255 := by
        refine sqfreeCore_le_of_prime_dvd (by decide) fun p hp hpd ↦ ?_
        have hpd_prod : p ∣ ∏ j ∈ S, exampleFourSeq j :=
          hpd.trans (sqfreeCore_dvd_self _)
        obtain ⟨j, hjS, hpj⟩ := Prime.exists_mem_finset_dvd hp.prime hpd_prod
        have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by
          have := Finset.mem_Icc.mp (hS hjS)
          omega
        rcases hj_cases with rfl | rfl | rfl
        · exact dvd_trans hpj (by omega : 15 ∣ 255)
        · exact dvd_trans hpj (by omega : 17 ∣ 255)
        · exact hpj
      omega

/-- **Section 6.1**: $f_4(X) = (X^2 - 15)(X^2 - 17)(X^2 - 255)(X^2 - 2161)$ is minimally
intersective in $\mathbb{Z}[X]$. -/
theorem isMinimallyIntersective_exampleFourPoly : exampleFourPoly.IsMinimallyIntersective := by
  rw [← quadFactorNatPoly_exampleFourSeq]
  exact isMinimallyIntersective_quadFactorNatPoly_of_admissible exampleFourSeq_admissible

/-! ### Section 6.2: Printed Quintic-Factor Candidate and Corrected Example -/

/-- Sequence $a_1 = 15, a_2 = 17, a_3 = 557, a_4 = 255, a_5 = 871711$ printed in Section 6.2. -/
def exampleFiveSeq : ℕ → ℕ
  | 1 => 15
  | 2 => 17
  | 3 => 557
  | 4 => 255
  | 5 => 871711
  | _ => 0

/-- Polynomial $f_5(X) = (X^2 - 15)(X^2 - 17)(X^2 - 557)(X^2 - 255)(X^2 - 871711)$ printed in
Section 6.2. -/
noncomputable def exampleFivePoly : Polynomial ℤ :=
  (Polynomial.X ^ 2 - Polynomial.C 15) * (Polynomial.X ^ 2 - Polynomial.C 17) *
    (Polynomial.X ^ 2 - Polynomial.C 557) * (Polynomial.X ^ 2 - Polynomial.C 255) *
    (Polynomial.X ^ 2 - Polynomial.C 871711)

/-- Proper divisor $(X^2 - 15)(X^2 - 17)(X^2 - 255)(X^2 - 871711)$ of `exampleFivePoly` obtained
by removing $(X^2 - 557)$. -/
noncomputable def exampleFiveProperDivisor : Polynomial ℤ :=
  (Polynomial.X ^ 2 - Polynomial.C 15) * (Polynomial.X ^ 2 - Polynomial.C 17) *
    (Polynomial.X ^ 2 - Polynomial.C 255) * (Polynomial.X ^ 2 - Polynomial.C 871711)

private lemma squarefree_871711 : Squarefree 871711 := by
  rw [show (871711 : ℕ) = 29 * 30059 by norm_num]
  exact (Nat.squarefree_mul (by norm_num)).mpr
    ⟨(by norm_num : Nat.Prime 29).squarefree, (by norm_num : Nat.Prime 30059).squarefree⟩

/-- Because $a_1 a_2 a_3 = 15 \cdot 17 \cdot 255 = 255^2$, $a_2 = 17 = 8 \cdot 2 + 1$, and
$a_4 = 871711$ is a quadratic residue modulo $3$, $5$, and $17$, the proper divisor
`exampleFiveProperDivisor` already satisfies Proposition 1 and is therefore intersective. -/
theorem exampleFiveProperDivisor_isIntersective :
    exampleFiveProperDivisor.IsIntersective := by
  let seq4 : ℕ → ℤ := fun i ↦ match i with | 1 => 15 | 2 => 17 | 3 => 255 | 4 => 871711 | _ => 0
  have heq : (∏ i ∈ Finset.Icc 1 4, (Polynomial.X ^ 2 - Polynomial.C (seq4 i))) =
      exampleFiveProperDivisor := by
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp [seq4, exampleFiveProperDivisor, mul_assoc]
  rw [← heq, isIntersective_prod_X_sq_sub_iff (Finset.Icc 1 4)
    (by decide : (Finset.Icc 1 4).Nonempty) seq4]
  · refine ⟨⟨{1, 2, 3}, by decide, by decide, ⟨255, ?_⟩, fun j hj p hp hp2 hpj ↦ ?_⟩,
      ⟨2, by decide, 2, by norm_num, by simp [seq4]⟩⟩
    · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      simp [seq4]
    · have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        exact hj
      have hp_cases : p = 3 ∨ p = 5 ∨ p = 17 := by
        rcases hj_cases with rfl | rfl | rfl
        · simp only [seq4] at hpj
          have h15 : p ∣ 3 * 5 := Int.ofNat_dvd.mp hpj
          rcases hp.dvd_mul.mp h15 with h3 | h5
          · exact Or.inl ((Nat.dvd_prime (by decide)).mp h3 |>.resolve_left hp.ne_one)
          · exact Or.inr (Or.inl ((Nat.dvd_prime (by decide)).mp h5 |>.resolve_left hp.ne_one))
        · simp only [seq4] at hpj
          have h17 : p ∣ 17 := Int.ofNat_dvd.mp hpj
          exact Or.inr (Or.inr ((Nat.dvd_prime (by decide)).mp h17 |>.resolve_left hp.ne_one))
        · simp only [seq4] at hpj
          have h255 : p ∣ 3 * (5 * 17) := Int.ofNat_dvd.mp hpj
          rcases hp.dvd_mul.mp h255 with h3 | h85
          · exact Or.inl ((Nat.dvd_prime (by decide)).mp h3 |>.resolve_left hp.ne_one)
          · rcases hp.dvd_mul.mp h85 with h5 | h17
            · exact Or.inr (Or.inl ((Nat.dvd_prime (by decide)).mp h5 |>.resolve_left hp.ne_one))
            · exact Or.inr (Or.inr ((Nat.dvd_prime (by decide)).mp h17 |>.resolve_left hp.ne_one))
      refine ⟨4, by decide, by omega, ?_⟩
      simp only [seq4]
      rcases hp_cases with rfl | rfl | rfl
      · have : Fact (Nat.Prime 3) := ⟨hp⟩
        have hnz : ((871711 : ℤ) : ZMod 3) ≠ 0 := by
          rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
        exact (legendreSym.eq_one_iff 3 hnz).mpr ⟨(1 : ZMod 3), rfl⟩
      · have : Fact (Nat.Prime 5) := ⟨hp⟩
        have hnz : ((871711 : ℤ) : ZMod 5) ≠ 0 := by
          rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
        exact (legendreSym.eq_one_iff 5 hnz).mpr ⟨(1 : ZMod 5), rfl⟩
      · exact legendreSym_17_871711
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    interval_cases i <;> simp only [seq4]
    · exact Int.squarefree_natCast.mpr squarefree_15
    · exact Int.squarefree_natCast.mpr (by norm_num : Nat.Prime 17).squarefree
    · exact Int.squarefree_natCast.mpr squarefree_255
    · exact Int.squarefree_natCast.mpr squarefree_871711
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    interval_cases i <;> simp [seq4]

/-- Disproof of minimal intersectivity for the printed Section 6.2 polynomial `exampleFivePoly`:
`exampleFivePoly` is intersective, yet its proper divisor `exampleFiveProperDivisor` is already
intersective. -/
theorem not_isMinimallyIntersective_exampleFivePoly :
    exampleFivePoly.IsIntersective ∧ ¬ exampleFivePoly.IsMinimallyIntersective := by
  have hdvd : exampleFiveProperDivisor ∣ exampleFivePoly := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 557, ?_⟩
    simp only [exampleFivePoly, exampleFiveProperDivisor]
    ring
  have hdiv_int : exampleFiveProperDivisor.IsIntersective :=
    exampleFiveProperDivisor_isIntersective
  have hne : exampleFivePoly ≠ 0 := by
    have hmon : exampleFivePoly.Monic := by
      simp only [exampleFivePoly]
      monicity!
    exact hmon.ne_zero
  refine ⟨hdiv_int.of_dvd hdvd hne, fun hmin ↦ ?_⟩
  have hdeg_lt : exampleFiveProperDivisor.natDegree < exampleFivePoly.natDegree := by
    have hd1 : exampleFiveProperDivisor.natDegree = 8 := by
      simp only [exampleFiveProperDivisor]; compute_degree!
    have hd2 : exampleFivePoly.natDegree = 10 := by
      simp only [exampleFivePoly]; compute_degree!
    omega
  exact hmin.2.2 exampleFiveProperDivisor hdvd
    (Polynomial.not_dvd_of_natDegree_lt hdiv_int.ne_zero hdeg_lt) hdiv_int

/-- Corrected Section 6.2 sequence $(15, 17, 277, 255, 1739561)$ satisfying $a_3 \equiv c_1 = 1
\pmod 3$ and $a_5 \equiv b_1 = 2 \pmod 3$. -/
def repairedExampleFiveSeq : ℕ → ℕ
  | 1 => 15
  | 2 => 17
  | 3 => 277
  | 4 => 255
  | 5 => 1739561
  | _ => 0

/-- Corrected Section 6.2 quintic-factor polynomial
$(X^2 - 15)(X^2 - 17)(X^2 - 277)(X^2 - 255)(X^2 - 1739561)$. -/
noncomputable def repairedExampleFivePoly : Polynomial ℤ :=
  (Polynomial.X ^ 2 - Polynomial.C 15) * (Polynomial.X ^ 2 - Polynomial.C 17) *
    (Polynomial.X ^ 2 - Polynomial.C 277) * (Polynomial.X ^ 2 - Polynomial.C 255) *
    (Polynomial.X ^ 2 - Polynomial.C 1739561)

/-- Equality of `quadFactorNatPoly 5 repairedExampleFiveSeq` with `repairedExampleFivePoly`. -/
theorem quadFactorNatPoly_repairedExampleFiveSeq :
    quadFactorNatPoly 5 repairedExampleFiveSeq = repairedExampleFivePoly := by
  rw [quadFactorNatPoly_def, quadFactorPoly_def]
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  simp [repairedExampleFiveSeq, repairedExampleFivePoly, mul_assoc]

/-- Verification that `repairedExampleFiveSeq` satisfies all Section 3 admissibility conditions for
$n = 5$ with parameters $(p_1, p_2, b_1, c_1, b_2, c_2) = (3, 5, 2, 1, 2, 1)$. -/
theorem repairedExampleFiveSeq_admissible :
    AdmissibleSequence 5 3 5 2 1 2 1 repairedExampleFiveSeq := by
  refine ⟨⟨by decide, admissibleBaseParams_three_five, rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    have hi2 : i = 2 := by
      have := Finset.mem_Icc.mp hi
      omega
    subst hi2
    change Squarefree 17 ∧ ((3 : ℤ) ∣ 17 - 2) ∧ ((5 : ℤ) ∣ 17 - 2) ∧
      ∀ T ⊆ Finset.Icc 1 2, Nat.sqfreeCore (∏ j ∈ T.erase 2, repairedExampleFiveSeq j) < 17
    refine ⟨(by norm_num : Nat.Prime 17).squarefree, by omega, by omega, fun T hT ↦ ?_⟩
    have hsub : T.erase 2 ⊆ {1} := by
      intro x hx
      have hx_mem := Finset.mem_erase.mp hx
      have hx_le := Finset.mem_Icc.mp (hT hx_mem.2)
      simp only [Finset.mem_singleton]
      omega
    rcases Finset.subset_singleton_iff.mp hsub with h0 | h1
    · rw [h0, Finset.prod_empty, Nat.sqfreeCore_one]
      omega
    · rw [h1, Finset.prod_singleton]
      simp only [repairedExampleFiveSeq]
      rw [Nat.sqfreeCore_of_squarefree squarefree_15]
      omega
  · change Squarefree 277 ∧ ((3 : ℤ) ∣ 277 - (if Even (5 : ℕ) then 2 else 1)) ∧
      ((5 : ℤ) ∣ 277 - 2) ∧
      ∀ T ⊆ Finset.Icc 1 3, Nat.sqfreeCore (∏ j ∈ T.erase 3, repairedExampleFiveSeq j) < 277
    simp only [not_even_five, ↓reduceIte]
    refine ⟨(by norm_num : Nat.Prime 277).squarefree, by omega, by omega, fun T hT ↦ ?_⟩
    have hle : Nat.sqfreeCore (∏ j ∈ T.erase 3, repairedExampleFiveSeq j) ≤ 255 := by
      refine sqfreeCore_le_of_prime_dvd (by decide) fun p hp hpd ↦ ?_
      have hpd_prod : p ∣ ∏ j ∈ T.erase 3, repairedExampleFiveSeq j :=
        hpd.trans (sqfreeCore_dvd_self _)
      obtain ⟨j, hjS, hpj⟩ := Prime.exists_mem_finset_dvd hp.prime hpd_prod
      have hj_mem := Finset.mem_erase.mp hjS
      have hj_le := Finset.mem_Icc.mp (hT hj_mem.2)
      have hj_cases : j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl
      · simp only [repairedExampleFiveSeq] at hpj
        exact dvd_trans hpj (by omega : 15 ∣ 255)
      · simp only [repairedExampleFiveSeq] at hpj
        exact dvd_trans hpj (by omega : 17 ∣ 255)
    have h277 : repairedExampleFiveSeq 3 = 277 := rfl
    omega
  · change (255 : ℕ) =
      if Even (5 : ℕ) then Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 3, repairedExampleFiveSeq j)
      else Nat.sqfreeCore (∏ j ∈ Finset.Icc 1 2, repairedExampleFiveSeq j)
    simp only [not_even_five, ↓reduceIte]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [repairedExampleFiveSeq]
    exact (Nat.sqfreeCore_of_squarefree squarefree_255).symm
  · change Squarefree 1739561 ∧ ((8 : ℤ) ∣ 1739561 - 1) ∧
      ((3 : ℤ) ∣ 1739561 - (if Even (5 : ℕ) then 1 else 2)) ∧ ((5 : ℤ) ∣ 1739561 - 1) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 5 →
        (∃ i ∈ Finset.Icc 1 4, q ∣ repairedExampleFiveSeq i) →
        ∀ hq : q.Prime, @legendreSym q ⟨hq⟩ 1739561 = 1) ∧
      ∀ S ⊆ Finset.Icc 1 4, Nat.sqfreeCore (∏ j ∈ S, repairedExampleFiveSeq j) < 1739561
    simp only [not_even_five, ↓reduceIte]
    refine ⟨(by norm_num : Nat.Prime 1739561).squarefree,
      ⟨217445, by norm_num⟩, ⟨579853, by norm_num⟩, ⟨347912, by norm_num⟩,
      fun q hq hq2 hq3 hq5 ⟨i, hi, hqi⟩ hq' ↦ ?_, fun S hS ↦ ?_⟩
    · have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
        have := Finset.mem_Icc.mp hi
        omega
      have hq_cases : q = 17 ∨ q = 277 := by
        rcases hi_cases with rfl | rfl | rfl | rfl
        · simp only [repairedExampleFiveSeq] at hqi
          rw [show (15 : ℕ) = 3 * 5 by norm_num] at hqi
          rcases hq.dvd_mul.mp hqi with h3 | h5
          · exact absurd ((Nat.dvd_prime (by decide)).mp h3 |>.resolve_left hq.ne_one) hq3
          · exact absurd ((Nat.dvd_prime (by decide)).mp h5 |>.resolve_left hq.ne_one) hq5
        · simp only [repairedExampleFiveSeq] at hqi
          exact Or.inl ((Nat.dvd_prime (by decide)).mp hqi |>.resolve_left hq.ne_one)
        · simp only [repairedExampleFiveSeq] at hqi
          exact Or.inr ((Nat.dvd_prime (by norm_num)).mp hqi |>.resolve_left hq.ne_one)
        · simp only [repairedExampleFiveSeq] at hqi
          rw [show (255 : ℕ) = 3 * (5 * 17) by norm_num] at hqi
          rcases hq.dvd_mul.mp hqi with h3 | h85
          · exact absurd ((Nat.dvd_prime (by decide)).mp h3 |>.resolve_left hq.ne_one) hq3
          · rcases hq.dvd_mul.mp h85 with h5 | h17
            · exact absurd ((Nat.dvd_prime (by decide)).mp h5 |>.resolve_left hq.ne_one) hq5
            · exact Or.inl ((Nat.dvd_prime (by decide)).mp h17 |>.resolve_left hq.ne_one)
      rcases hq_cases with rfl | rfl
      · exact legendreSym_17_1739561
      · have : Fact (Nat.Prime 277) := ⟨hq'⟩
        have hnz : ((1739561 : ℤ) : ZMod 277) ≠ 0 := by
          rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
        exact (legendreSym.eq_one_iff 277 hnz).mpr ⟨(1 : ZMod 277), rfl⟩
    · have hle : Nat.sqfreeCore (∏ j ∈ S, repairedExampleFiveSeq j) ≤ 70635 := by
        refine sqfreeCore_le_of_prime_dvd (by decide) fun p hp hpd ↦ ?_
        have hpd_prod : p ∣ ∏ j ∈ S, repairedExampleFiveSeq j :=
          hpd.trans (sqfreeCore_dvd_self _)
        obtain ⟨j, hjS, hpj⟩ := Prime.exists_mem_finset_dvd hp.prime hpd_prod
        have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
          have := Finset.mem_Icc.mp (hS hjS)
          omega
        rcases hj_cases with rfl | rfl | rfl | rfl
        · simp only [repairedExampleFiveSeq] at hpj; exact dvd_trans hpj (by omega : 15 ∣ 70635)
        · simp only [repairedExampleFiveSeq] at hpj; exact dvd_trans hpj (by omega : 17 ∣ 70635)
        · simp only [repairedExampleFiveSeq] at hpj; exact dvd_trans hpj (by omega : 277 ∣ 70635)
        · simp only [repairedExampleFiveSeq] at hpj; exact dvd_trans hpj (by omega : 255 ∣ 70635)
      have h1739561 : repairedExampleFiveSeq 5 = 1739561 := rfl
      omega

/-- The corrected Section 6.2 polynomial
$(X^2 - 15)(X^2 - 17)(X^2 - 277)(X^2 - 255)(X^2 - 1739561)$ is minimally intersective in
$\mathbb{Z}[X]$. -/
theorem isMinimallyIntersective_repairedExampleFivePoly :
    repairedExampleFivePoly.IsMinimallyIntersective := by
  rw [← quadFactorNatPoly_repairedExampleFiveSeq]
  exact isMinimallyIntersective_quadFactorNatPoly_of_admissible repairedExampleFiveSeq_admissible

end Papers.arxiv_2102_09129
