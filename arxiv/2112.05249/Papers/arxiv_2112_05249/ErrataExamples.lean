module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Luca Ferrarini, Stefano
   Gualandi, Greta Lanzarotto, Ludovico Pernazza, "A SAT Encoding to Compute Aperiodic Tiling
   Rhythmic Canons", arXiv:2112.05249 (v1), https://arxiv.org/abs/2112.05249. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05249.BasicTheory
public import Papers.arxiv_2112_05249.ILPModel
public import Papers.arxiv_2112_05249.SATEncoding

/-!
# SAT–ILP Equivalence, Joint Non-Vacuity, and Discrepancy Examples

This module establishes the direct equivalence and constructive bijection between the SAT
encoding (`SATEncoding.lean`) and the ILP formulation (`ILPModel.lean`) of Section 3 of
`arXiv:2112.05249v1`, verifies joint non-vacuity on the Vuza canon in `ZMod 72`, and provides
verified concrete counterexamples for the minor statement discrepancies documented under
`## Formalization Notes` in `Papers/arxiv_2112_05249/README.md`.

## Main declarations

- `Papers.arxiv_2112_05249.satModel_iff_feasibleILP`, `satModelEquivILP`: direct equivalence
  and bijection between satisfying truth assignments of `aperiodicTilingCNF n A` and feasible
  solutions of `IsFeasibleILP n A`.
- `Papers.arxiv_2112_05249.vuza72_feasibleILP`, `vuza72_satModel`: concrete joint non-vacuity
  witnesses for the ILP and SAT formulations on the Vuza canon `(vuza72A, vuza72B)` in `ℤ_72`.
- `Papers.arxiv_2112_05249.non_divisor_period_example`: Example 1's rhythm `B = {0, 3, 6} ⊆ ℤ_9`
  is periodic of period `z = 6` (`6 ∤ 9`), illustrating why the strict-divisor claim on line 279
  applies to `Nat.gcd z.val n` rather than `z.val` directly.
- `Papers.arxiv_2112_05249.remark2_converse_counterexample`: `A = {0, 4} ⊆ ℤ_8` is periodic
  modulo every non-trivial multiple of `2` dividing `8` (namely `4`), yet is not periodic modulo
  `2`, refuting the converse direction stated in Remark 2.
- `Papers.arxiv_2112_05249.eq2_transpose_discrepancy`: on Example 1's rhythm
  `example1A = {0, 1, 5} ⊆ ℤ_9` and `B = {0, 1, 2} ⊆ ℤ_9`, `(T *ᵥ x) 0 = 1` whereas the
  transposed sum `∑ i, T i 0 * x i` of Equation (2) equals `2`.
- `Papers.arxiv_2112_05249.line391_periodicity_typo_example`: in `ℤ_9`, `B = {0, 3, 6}` has
  `0 ∈ B` with `3 + 0 ≠ 0`, yet `B` is periodic modulo `3`.
- `Papers.arxiv_2112_05249.eq6_eq7_upper_limit_counterexample`: on `n = 4, d = 2`,
  `B = {0, 1} ⊆ ℤ_4`, summing up to `k = n / d` (`0, 1, 2`) instead of `n / d - 1` (`0, 1`) in
  Equations (6)–(7) () falsely rejects an aperiodic complement.

## Source correspondence

- Section 2 (`paper_v2.tex` line 279, Remark 2  line 307) and Section 3
  (Equation (2)  line 369, line 391, Equations (6)–(7)
  / lines 418–419, and SAT–ILP equivalence lines 471–474).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2112_05249

section Equivalence

/-- Satisfiability of the SAT encoding `aperiodicTilingCNF n A` is equivalent to feasibility of
the ILP model `IsFeasibleILP n A` (Section 3, lines 471–474). -/
theorem satModel_iff_feasibleILP (n : ℕ) [NeZero n] (A : Rhythm n) :
    (∃ asn : SATAssignment (SATVar n), evalFormula asn (aperiodicTilingCNF n A) = true) ↔
      (∃ sol : ILPAssignment n, IsFeasibleILP n A sol) := by
  constructor
  · rintro ⟨asn, hasat⟩
    have hmem : satSupport asn ∈ aperiodicComplements n A :=
      ((evalFormula_aperiodicTilingCNF_iff n A asn).mp hasat).1
    exact ⟨ilpAssignmentOfRhythm n (satSupport asn),
      ((ilpSolutionEquiv n A).symm ⟨satSupport asn, hmem⟩).2⟩
  · rintro ⟨sol, hsol⟩
    have hmem : sol.support ∈ aperiodicComplements n A :=
      (isFeasibleILP_iff_isAperiodicComplement.mp hsol).1
    exact ⟨canonicalSATAssignment n sol.support,
      ((satModelEquiv n A).symm ⟨sol.support, hmem⟩).2⟩

/-- Explicit bijection between satisfying SAT truth assignments of `aperiodicTilingCNF n A` and
feasible ILP assignments of `IsFeasibleILP n A`. -/
noncomputable def satModelEquivILP (n : ℕ) [NeZero n] (A : Rhythm n) :
    {asn : SATAssignment (SATVar n) // evalFormula asn (aperiodicTilingCNF n A) = true} ≃
      {sol : ILPAssignment n // IsFeasibleILP n A sol} :=
  (satModelEquiv n A).trans (ilpSolutionEquiv n A).symm

/-- Non-vacuity of the ILP model: `ilpAssignmentOfRhythm 72 vuza72B` is a feasible ILP solution
for `vuza72A` with support `vuza72B`. -/
theorem vuza72_feasibleILP :
    IsFeasibleILP 72 vuza72A (ilpAssignmentOfRhythm 72 vuza72B) ∧
      (ilpAssignmentOfRhythm 72 vuza72B).support = vuza72B :=
  ⟨((ilpSolutionEquiv 72 vuza72A).symm
    ⟨vuza72B, vuza72_isVuzaCanon.1, vuza72_isVuzaCanon.2.2⟩).2,
    support_ilpAssignmentOfRhythm 72 vuza72B⟩

/-- Non-vacuity of the SAT encoding: `canonicalSATAssignment 72 vuza72B` satisfies
`aperiodicTilingCNF 72 vuza72A` with support `vuza72B`. -/
theorem vuza72_satModel :
    evalFormula (canonicalSATAssignment 72 vuza72B) (aperiodicTilingCNF 72 vuza72A) = true ∧
      satSupport (canonicalSATAssignment 72 vuza72B) = vuza72B :=
  ⟨((satModelEquiv 72 vuza72A).symm
    ⟨vuza72B, vuza72_isVuzaCanon.1, vuza72_isVuzaCanon.2.2⟩).2,
    satSupport_canonicalSATAssignment 72 vuza72B⟩

end Equivalence

section Counterexamples

/-- Counterexample to the literal phrasing of line 279 (`paper_v2.tex`): in `ℤ_9`,
`B = {0, 3, 6}` is periodic of period `z = 6` (`6 ≠ 0` and `6 + B = B`), even though `6 ∤ 9`.
(As proved in `isPeriodicMod_exists_strict_divisor`, `Nat.gcd 6 9 = 3` is a strict divisor.) -/
theorem non_divisor_period_example :
    IsPeriodicMod 9 example1B (6 : ZMod 9) ∧ ¬ ((6 : ℕ) ∣ 9) :=
  ⟨⟨by decide, by decide⟩, by decide⟩

/-- Counterexample to the converse direction of Remark 2 (`paper_v2.tex`
line 307): in `ℤ_8`, `A = {0, 4}` is periodic modulo every non-trivial multiple of `z = 2`
dividing `8` (the sole such multiple is `m = 4`), yet `A` is not periodic modulo `2`. -/
theorem remark2_converse_counterexample :
    let A : Rhythm 8 := {0, 4}
    (∀ m : ℕ, 2 ∣ m → 2 < m → m ∣ 8 → m < 8 → IsPeriodicMod 8 A (m : ZMod 8)) ∧
      ¬ IsPeriodicMod 8 A (2 : ZMod 8) := by
  dsimp only
  refine ⟨fun m h2 hm2 hm hm8 ↦ ?_, fun hper ↦ ?_⟩
  · have hm4 : m = 4 := by
      rcases h2 with ⟨k, rfl⟩
      rcases hm with ⟨r, hr⟩
      rcases r with _ | _ | _ | r <;> simp only [Nat.mul_zero, Nat.mul_succ] at hr <;> omega
    subst hm4
    exact ⟨by decide, by decide⟩
  · have himg := hper.2
    have h0 : (2 : ZMod 8) ∈ ({0, 4} : Rhythm 8).image (· + (2 : ZMod 8)) :=
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
    rw [himg] at h0
    revert h0
    decide

/-- Pointwise discrepancy between Equation (2) (`paper_v2.tex` line 369:
`∑ i, T_{i,j} x_i = (Tᵀ *ᵥ x)_j`) and line 371 / Equation (3) (line 380:
`(T *ᵥ x)_j = ∑ i, T_{j,i} x_i`): for Example 1's rhythm `example1A = {0, 1, 5} ⊆ ℤ_9` and
`B = {0, 1, 2} ⊆ ℤ_9`, `(tilingCirculant 9 example1A *ᵥ charVec 9 B) 0 = 1` whereas the transposed
sum `∑ i, tilingCirculant 9 example1A i 0 * charVec 9 B i` equals `2`. -/
theorem eq2_transpose_discrepancy :
    let B : Rhythm 9 := {0, 1, 2}
    (tilingCirculant 9 example1A *ᵥ charVec 9 B) 0 = 1 ∧
      (∑ i : ZMod 9, tilingCirculant 9 example1A i 0 * charVec 9 B i) = 2 := by
  dsimp only
  exact ⟨by decide, by decide⟩

/-- Counterexample to the literal phrasing on line 391 (`paper_v2.tex`), which writes
`(d + b) mod n ≠ b` instead of `(d + b) mod n ∉ B`: for `d = 3 ∈ 𝒟_9` and `example1B = {0, 3, 6}`,
`0 ∈ example1B` satisfies `(3 + 0 : ZMod 9) ≠ 0`, yet `example1B` is periodic modulo `3`. -/
theorem line391_periodicity_typo_example :
    (3 : ℕ) ∈ maximalDivisors 9 ∧ (0 : ZMod 9) ∈ example1B ∧
      ((3 : ZMod 9) + 0 ≠ 0) ∧ IsPeriodicMod 9 example1B 3 :=
  ⟨maximalDivisors_9 ▸ Finset.mem_singleton_self 3, by decide, by decide, example1_B_periodic⟩

/-- Counterexample to the upper summation bound `k = n / d` (instead of `n / d - 1`) in
Equations (6)–(7) (, `paper_v2.tex` lines 418–419): for `n = 4`,
`d = 2 ∈ 𝒟_4` (`n / d = 2`), and the aperiodic tiling complement `B = {0, 1} ⊆ ℤ_4` of
`A = {0, 2}`, summing over `k ∈ {0, 1, 2}` (`Finset.range (4 / 2 + 1)`) forces `u_{2,0} = 1`
and `u_{2,1} = 1`, violating `u_{2,0} + u_{2,1} ≤ d - 1 = 1`. -/
theorem eq6_eq7_upper_limit_counterexample :
    let A : Rhythm 4 := {0, 2}
    let B : Rhythm 4 := {0, 1}
    B ∈ aperiodicComplements 4 A ∧
      ¬ ∃ (y z u : Fin 2 → ℕ),
        (∀ i : Fin 2, y i ∈ ({0, 1} : Set ℕ) ∧ z i ∈ ({0, 1} : Set ℕ) ∧
          u i ∈ ({0, 1} : Set ℕ)) ∧
        (∀ i : Fin 2,
          (0 : ℤ) ≤ (∑ k ∈ Finset.range (4 / 2 + 1),
            (charVec 4 B ((i.1 + k * 2 : ℕ) : ZMod 4) : ℤ)) - 2 * (y i : ℤ) ∧
          (∑ k ∈ Finset.range (4 / 2 + 1),
            (charVec 4 B ((i.1 + k * 2 : ℕ) : ZMod 4) : ℤ)) - 2 * (y i : ℤ) ≤ 1) ∧
        (∀ i : Fin 2,
          (0 : ℤ) ≤ (∑ k ∈ Finset.range (4 / 2 + 1),
            (1 - (charVec 4 B ((i.1 + k * 2 : ℕ) : ZMod 4) : ℤ))) - 2 * (z i : ℤ) ∧
          (∑ k ∈ Finset.range (4 / 2 + 1),
            (1 - (charVec 4 B ((i.1 + k * 2 : ℕ) : ZMod 4) : ℤ))) - 2 * (z i : ℤ) ≤ 1) ∧
        (∀ i : Fin 2, y i + z i = u i) ∧
        (∑ i : Fin 2, u i) ≤ 2 - 1 := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [isTilingRhythmicCanon_iff_directSum_eq_univ]
    refine ⟨?_, by decide⟩
    rw [isDirectSum_def, Finset.isDirectSum_iff]
    decide
  · rw [isAperiodicRhythm_iff_forall_maximalDivisors]
    have hd4 : maximalDivisors 4 = {2} := by
      ext d
      simp only [mem_maximalDivisors, Nat.mem_maximalDivisors, Finset.mem_singleton]
      constructor
      · rintro ⟨p, hp, hdvd, _, rfl⟩
        have hp2 : p = 2 := by
          have hp_dvd2 : p ∣ 2 ^ 2 := by simpa using hdvd
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp_dvd2)
        subst hp2
        decide
      · rintro rfl
        exact ⟨2, Nat.prime_two, by decide, by decide, by decide⟩
    rw [hd4]
    intro d hd
    rw [Finset.mem_singleton] at hd
    subst hd
    intro heq
    have hmem : ((2 : ℕ) : ZMod 4) ∈ ({0, 1} : Rhythm 4).image (· + ((2 : ℕ) : ZMod 4)) :=
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
    rw [heq] at hmem
    revert hmem
    decide
  · rintro ⟨y, z, u, hbin, hy, _, hu_eq, hu_sum⟩
    have hy0 : y 0 = 1 := by
      have h0 := hy 0
      have hsum0 : (∑ k ∈ Finset.range (4 / 2 + 1),
          (charVec 4 ({0, 1} : Rhythm 4) (((0 : Fin 2).1 + k * 2 : ℕ) : ZMod 4) : ℤ)) = 2 := by
        decide
      rw [hsum0] at h0
      rcases (hbin 0).1 with h00 | h01 <;> simp_all
    have hy1 : y 1 = 1 := by
      have h1 := hy 1
      have hsum1 : (∑ k ∈ Finset.range (4 / 2 + 1),
          (charVec 4 ({0, 1} : Rhythm 4) (((1 : Fin 2).1 + k * 2 : ℕ) : ZMod 4) : ℤ)) = 2 := by
        decide
      rw [hsum1] at h1
      rcases (hbin 1).1 with h10 | h11 <;> simp_all
    have hu0 : 1 ≤ u 0 := by
      have := hu_eq 0
      omega
    have hu1 : 1 ≤ u 1 := by
      have := hu_eq 1
      omega
    rw [Fin.sum_univ_two] at hu_sum
    omega

end Counterexamples

end Papers.arxiv_2112_05249
