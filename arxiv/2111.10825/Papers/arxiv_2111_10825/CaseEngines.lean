module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Liu, "g-invariant on unary Hermitian
   lattices over imaginary quadratic fields with class number 2 or 3", arXiv:2111.10825v3,
   https://arxiv.org/abs/2111.10825v3, DOI: https://doi.org/10.1016/j.jalgebra.2022.12.007.
   Original paper copyright (c) 2021 Jingbo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2111_10825.Engines

/-!
# Witness-Table Checkers, Residue-Shift Dispatchers, and Case-Summary Builders

Rank monotonicity, the general lower bound `g_d(1) ≥ m_d`, verified coordinate-witness and
witness-table checkers, the computable 3-square-exceptional check with universal 3-sum and
residue-shift dispatching, batch additive-closure non-representability certificates, and complete
class-number-2 and class-number-3 case-packaging theorems for Jingbo Liu, *g-invariant on unary
Hermitian lattices over imaginary quadratic fields with class number 2 or 3* (`arXiv:2111.10825v3`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10825.exists_valid_norm_sum_mono`,
  `Papers.arxiv_2111_10825.gInvariantUnary_ge_minUniversalNormCount`,
  `Papers.arxiv_2111_10825.gInvariantUnary_eq_minUniversalNormCount_of_bound`
- `Papers.arxiv_2111_10825.checkCoordWitness`,
  `Papers.arxiv_2111_10825.exists_valid_norm_sum_of_checkCoordWitness`,
  `Papers.arxiv_2111_10825.checkWitnessTable`,
  `Papers.arxiv_2111_10825.exists_valid_norm_sum_of_mem_witnessTable`
- `Papers.arxiv_2111_10825.isThreeSqExcBool`,
  `Papers.arxiv_2111_10825.isThreeSqExcBool_eq_true_iff`,
  `Papers.arxiv_2111_10825.checkThreeSqExcTable`,
  `Papers.arxiv_2111_10825.rep_four_of_single_shift_and_threeSqExcTable`,
  `Papers.arxiv_2111_10825.checkResidueShifts`,
  `Papers.arxiv_2111_10825.checkSmallRangeCovered`,
  `Papers.arxiv_2111_10825.rep_of_residue_shifts_and_tables`
- `Papers.arxiv_2111_10825.checkExcludedByClosure`,
  `Papers.arxiv_2111_10825.not_isInUnaryRepSet_of_checkExcludedByClosure`
- `Papers.arxiv_2111_10825.conjIdeal_ne_bot_and_mul_eq`,
  `Papers.arxiv_2111_10825.classNumberTwo_case_summary`,
  `Papers.arxiv_2111_10825.classNumberThree_case_summary`

## Source correspondence

- `main.tex` (Sections 2, 3, and 4).

## Formalization notes

None.
-/

public section

open Module Submodule
open scoped NumberField nonZeroDivisors Pointwise

namespace Papers.arxiv_2111_10825

/-! ### 1. Rank Monotonicity and Lower Bound `g_d(1) ≥ m_d` -/

section RankMonotonicity

/-- Monotonicity in rank `m`: if `k * r` is a sum of `m₁` valid ideal-coordinate norms and
`m₁ ≤ m₂`, then it is also a sum of `m₂` valid ideal-coordinate norms by zero-padding. -/
theorem exists_valid_norm_sum_mono {d k m₁ m₂ r : ℕ} {s t : ℤ} (hle : m₁ ≤ m₂)
    (h : ∃ a b : Fin m₁ → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ)) :
    ∃ a b : Fin m₂ → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  rcases h with ⟨a, b, hvalid, hsum⟩
  let a' : Fin m₂ → ℤ := fun j ↦ if hj : j.1 < m₁ then a ⟨j.1, hj⟩ else 0
  let b' : Fin m₂ → ℤ := fun j ↦ if hj : j.1 < m₁ then b ⟨j.1, hj⟩ else 0
  refine ⟨a', b', fun j ↦ ?_, ?_⟩
  · dsimp only [a', b']
    split_ifs with hj
    · exact hvalid ⟨j.1, hj⟩
    · exact isValidIdealCoord_zero d k s t
  · let emb : Fin m₁ ↪ Fin m₂ := Fin.castLEEmb hle
    rw [← hsum]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [a', b', emb, i.isLt]
    · intro j _ hj
      have hnot : ¬ j.1 < m₁ := by
        intro hlt
        exact hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [a', b', hnot]

private lemma one_mul_conjIdeal_one {d : ℕ} [NeZero d] :
    (1 : Ideal (𝓞 (ImagQuadField d))) * conjIdeal 1 =
      Ideal.span {((1 : ℕ) : 𝓞 (ImagQuadField d))} := by
  have hconj1 : conjIdeal (1 : Ideal (𝓞 (ImagQuadField d))) = 1 := by
    ext x
    simp [Ideal.one_eq_top]
  rw [hconj1, mul_one, Nat.cast_one, Ideal.span_singleton_one, Ideal.one_eq_top]

private lemma eq_sq_when_quadNormInt_le' {d : ℕ} {a b : ℤ} {M : ℤ}
    (h1 : quadNormInt d a b ≤ M)
    (hd : M < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ)) :
    quadNormInt d a b = a ^ 2 := by
  have hb0 : b = 0 := by
    by_contra hbne
    have hpos_abs : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hbne
    have hb2_nat : 1 ≤ b.natAbs ^ 2 := by nlinarith
    have hb2 : 1 ≤ b ^ 2 := by
      have : ((1 : ℕ) : ℤ) ≤ ((b.natAbs ^ 2 : ℕ) : ℤ) := Int.ofNat_le.mpr hb2_nat
      simpa [Int.natAbs_sq] using this
    have h4 := four_mul_quadNormInt d a b
    split_ifs at h4 hd with hd4
    · have hdiv : (4 : ℤ) ∣ 1 + (d : ℤ) := by omega
      have hmul := Int.mul_ediv_cancel' hdiv
      have h4d : 4 * M < (d : ℤ) := by omega
      nlinarith [sq_nonneg (2 * a + b)]
    · nlinarith [sq_nonneg a]
  rw [hb0, quadNormInt_intCast_zero]

private lemma sq_emod_three_ne_two (a : ℤ) : a ^ 2 % 3 ≠ 2 := by
  have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hsq : a ^ 2 % 3 = (a % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
  rcases h with h | h | h <;> rw [hsq, h] <;> decide

private lemma sq_emod_four_le_one (a : ℤ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hsq : a ^ 2 % 4 = (a % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
  rcases h with h | h | h | h <;> rw [hsq, h] <;> decide

private lemma sq_emod_seven_ne_five (a : ℤ) : a ^ 2 % 7 ≠ 5 := by
  have hsq : a ^ 2 % 7 = (a % 7) ^ 2 % 7 := by rw [sq, sq, Int.mul_emod]
  have hlt : 0 ≤ a % 7 ∧ a % 7 < 7 :=
    ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
  rw [hsq]
  have hcases : a % 7 = 0 ∨ a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 3 ∨
      a % 7 = 4 ∨ a % 7 = 5 ∨ a % 7 = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h <;> rw [h] <;> decide

private lemma sq_emod_eight_mem' (a : ℤ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have hsq : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := by rw [sq, sq, Int.mul_emod]
  have hlt : 0 ≤ a % 8 ∧ a % 8 < 8 :=
    ⟨Int.emod_nonneg a (by decide), Int.emod_lt_of_pos a (by decide)⟩
  rw [hsq]
  have hcases : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨
      a % 8 = 4 ∨ a % 8 = 5 ∨ a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private lemma one_le_minUniversalNormCount_of_squarefree {d : ℕ} [NeZero d] (hsf : Squarefree d) :
    1 ≤ minUniversalNormCount d := by
  have hd_pos : 0 < d := NeZero.pos d
  by_cases hd4 : d % 4 = 3
  · by_cases hd11 : d = 3 ∨ d = 7 ∨ d = 11
    · rw [minUniversalNormCount_eq_two (by tauto)]; decide
    · by_cases hd27 : d ≤ 27
      · rw [minUniversalNormCount_mod_four_eq_three_three hd4 (by omega) hd27]; decide
      · rw [minUniversalNormCount_mod_four_eq_three_four hd4 (by omega)]; decide
  · by_cases hd2 : d = 1 ∨ d = 2
    · rw [minUniversalNormCount_eq_two (by tauto)]; decide
    · have hd4ne : d ≠ 4 := by
        rintro rfl
        have hu : IsUnit (2 : ℕ) := hsf 2 ⟨1, rfl⟩
        exact (by decide : ¬ IsUnit (2 : ℕ)) hu
      by_cases hd7 : d ≤ 7
      · rw [minUniversalNormCount_mod_four_ne_three_three hd4 (by omega) hd7]; decide
      · rw [minUniversalNormCount_mod_four_ne_three_four hd4 (by omega)]; decide

private lemma exists_not_sum_quadNormInt_of_lt_minUniversalNormCount {d m : ℕ} [NeZero d]
    (hsf : Squarefree d) (hm : 1 ≤ m) (hlt : m < minUniversalNormCount d) :
    ∃ r : ℕ, 0 < r ∧ ¬ ∃ a b : Fin m → ℤ, (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (r : ℤ) := by
  have hd_pos : 0 < d := NeZero.pos d
  have hnot_one_gt : ∀ (hd : (2 : ℤ) < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ)),
      ¬ ∃ a b : Fin 1 → ℤ, (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (2 : ℤ) := by
    intro hd ⟨a, b, hab⟩
    rw [Fin.sum_univ_one] at hab
    have hsq := eq_sq_when_quadNormInt_le' (by linarith : quadNormInt d (a 0) (b 0) ≤ 2) hd
    rw [hsq] at hab
    exact sq_emod_three_ne_two (a 0) (by omega)
  have hnot_two_gt : ∀ (hd : (3 : ℤ) < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ)),
      ¬ ∃ a b : Fin 2 → ℤ, (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (3 : ℤ) := by
    intro hd ⟨a, b, hab⟩
    rw [Fin.sum_univ_two] at hab
    have h0 := quadNormInt_nonneg d (a 0) (b 0)
    have h1 := quadNormInt_nonneg d (a 1) (b 1)
    have h0_le : quadNormInt d (a 0) (b 0) ≤ 3 := by omega
    have h1_le : quadNormInt d (a 1) (b 1) ≤ 3 := by omega
    rw [eq_sq_when_quadNormInt_le' h0_le hd, eq_sq_when_quadNormInt_le' h1_le hd] at hab
    have ha0 := sq_emod_four_le_one (a 0)
    have ha1 := sq_emod_four_le_one (a 1)
    omega
  have hnot_three_gt : ∀ (hd : (7 : ℤ) < if d % 4 = 3 then (1 + (d : ℤ)) / 4 else (d : ℤ)),
      ¬ ∃ a b : Fin 3 → ℤ, (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (7 : ℤ) := by
    intro hd ⟨a, b, hab⟩
    rw [Fin.sum_univ_three] at hab
    have h0 := quadNormInt_nonneg d (a 0) (b 0)
    have h1 := quadNormInt_nonneg d (a 1) (b 1)
    have h2 := quadNormInt_nonneg d (a 2) (b 2)
    have h0_le : quadNormInt d (a 0) (b 0) ≤ 7 := by omega
    have h1_le : quadNormInt d (a 1) (b 1) ≤ 7 := by omega
    have h2_le : quadNormInt d (a 2) (b 2) ≤ 7 := by omega
    rw [eq_sq_when_quadNormInt_le' h0_le hd, eq_sq_when_quadNormInt_le' h1_le hd,
      eq_sq_when_quadNormInt_le' h2_le hd] at hab
    exact Int.not_exists_sq_add_sq_add_sq_of_isThreeSquareExceptional
      Nat.isThreeSquareExceptional_seven ⟨a 0, a 1, a 2, hab⟩
  by_cases hd4 : d % 4 = 3
  · by_cases hd3 : d = 3
    · subst hd3
      rw [minUniversalNormCount_eq_two (by decide)] at hlt
      have hm1 : m = 1 := by omega
      subst hm1
      refine ⟨2, by decide, fun ⟨a, b, hab⟩ ↦ ?_⟩
      rw [Fin.sum_univ_one] at hab
      have h4 := four_mul_quadNormInt 3 (a 0) (b 0)
      simp only [show (3 : ℕ) % 4 = 3 from rfl, ↓reduceIte, hab] at h4
      exact sq_emod_three_ne_two (2 * a 0 + b 0) (by omega)
    · by_cases hd7 : d = 7
      · subst hd7
        rw [minUniversalNormCount_eq_two (by decide)] at hlt
        have hm1 : m = 1 := by omega
        subst hm1
        refine ⟨3, by decide, fun ⟨a, b, hab⟩ ↦ ?_⟩
        rw [Fin.sum_univ_one] at hab
        have h4 := four_mul_quadNormInt 7 (a 0) (b 0)
        simp only [show (7 : ℕ) % 4 = 3 from rfl, ↓reduceIte, hab] at h4
        exact sq_emod_seven_ne_five (2 * a 0 + b 0) (by omega)
      · by_cases hd11 : d = 11
        · subst hd11
          rw [minUniversalNormCount_eq_two (by decide)] at hlt
          have hm1 : m = 1 := by omega
          subst hm1
          exact ⟨2, by decide, hnot_one_gt (by decide)⟩
        · by_cases hd27 : d ≤ 27
          · have hd15 : 15 ≤ d := by omega
            rw [minUniversalNormCount_mod_four_eq_three_three hd4 hd15 hd27] at hlt
            have hm12 : m = 1 ∨ m = 2 := by omega
            rcases hm12 with rfl | rfl
            · exact ⟨2, by decide, hnot_one_gt (by simp [hd4]; omega)⟩
            · exact ⟨3, by decide, hnot_two_gt (by simp [hd4]; omega)⟩
          · have hd28 : 28 ≤ d := by omega
            rw [minUniversalNormCount_mod_four_eq_three_four hd4 hd28] at hlt
            have hm123 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
            rcases hm123 with rfl | rfl | rfl
            · exact ⟨2, by decide, hnot_one_gt (by simp [hd4]; omega)⟩
            · exact ⟨3, by decide, hnot_two_gt (by simp [hd4]; omega)⟩
            · exact ⟨7, by decide, hnot_three_gt (by simp [hd4]; omega)⟩
  · by_cases hd1 : d = 1
    · subst hd1
      rw [minUniversalNormCount_eq_two (by decide)] at hlt
      have hm1 : m = 1 := by omega
      subst hm1
      refine ⟨3, by decide, fun ⟨a, b, hab⟩ ↦ ?_⟩
      rw [Fin.sum_univ_one, quadNormInt_of_mod_four_ne_three (by decide)] at hab
      have ha := sq_emod_four_le_one (a 0)
      have hb := sq_emod_four_le_one (b 0)
      omega
    · by_cases hd2 : d = 2
      · subst hd2
        rw [minUniversalNormCount_eq_two (by decide)] at hlt
        have hm1 : m = 1 := by omega
        subst hm1
        refine ⟨5, by decide, fun ⟨a, b, hab⟩ ↦ ?_⟩
        rw [Fin.sum_univ_one, quadNormInt_of_mod_four_ne_three (by decide)] at hab
        have ha := sq_emod_eight_mem' (a 0)
        have hb := sq_emod_eight_mem' (b 0)
        omega
      · have hd4ne : d ≠ 4 := by
          rintro rfl
          have hu : IsUnit (2 : ℕ) := hsf 2 ⟨1, rfl⟩
          exact (by decide : ¬ IsUnit (2 : ℕ)) hu
        by_cases hd7 : d ≤ 7
        · have hd5 : 5 ≤ d := by omega
          rw [minUniversalNormCount_mod_four_ne_three_three hd4 hd5 hd7] at hlt
          have hm12 : m = 1 ∨ m = 2 := by omega
          rcases hm12 with rfl | rfl
          · exact ⟨2, by decide, hnot_one_gt (by simp [hd4]; omega)⟩
          · exact ⟨3, by decide, hnot_two_gt (by simp [hd4]; omega)⟩
        · have hd8 : 8 ≤ d := by omega
          rw [minUniversalNormCount_mod_four_ne_three_four hd4 hd8] at hlt
          have hm123 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
          rcases hm123 with rfl | rfl | rfl
          · exact ⟨2, by decide, hnot_one_gt (by simp [hd4]; omega)⟩
          · exact ⟨3, by decide, hnot_two_gt (by simp [hd4]; omega)⟩
          · exact ⟨7, by decide, hnot_three_gt (by simp [hd4]; omega)⟩

/-- For every `1 ≤ m < minUniversalNormCount d`, there exists a free unary Hermitian lattice
in `𝔖_d(1)` that is not represented by `I_m`. -/
theorem gInvariantUnary_ge_minUniversalNormCount {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {m : ℕ} (hm : 1 ≤ m) (hlt : m < minUniversalNormCount d) :
    ∃ Λ : BundledUnaryLattice d, IsInUnaryRepSet d Λ ∧
      ¬ IsRepresentedBy Λ.hermitian Λ.lattice (orthonormalSpace d m) (orthonormalLattice d m) := by
  obtain ⟨r, hr, hnot⟩ := exists_not_sum_quadNormInt_of_lt_minUniversalNormCount hsf hm hlt
  refine ⟨bundledModelUnaryLattice (one_ne_zero (α := Ideal (𝓞 (ImagQuadField d))))
      Nat.one_pos hr one_mul_conjIdeal_one,
    isInUnaryRepSet_bundledModelUnaryLattice_one hr one_mul_conjIdeal_one, ?_⟩
  rw [isRepresentedBy_bundledModelUnaryLattice_orthonormal_iff, Nat.cast_one, div_one,
    isRepresentedBy_modelUnaryLattice_one_iff hr]
  rintro ⟨γ, hγ⟩
  choose a b hab using fun ℓ : Fin m ↦ exists_mkInt hsf (γ ℓ)
  refine hnot ⟨a, b, ?_⟩
  have hsumQ : (∑ ℓ : Fin m, (quadNormInt d (a ℓ) (b ℓ) : ℚ)) = (r : ℚ) := by
    rw [← hγ]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← hab ℓ, norm_coe_mkInt]
  exact_mod_cast hsumQ

/-- If `minUniversalNormCount d` is a uniform unary representation bound for `𝔖_d(1)`, then
`gInvariantUnary d = minUniversalNormCount d`. -/
theorem gInvariantUnary_eq_minUniversalNormCount_of_bound {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hbound : IsUniformUnaryBound d (minUniversalNormCount d)) :
    gInvariantUnary d = minUniversalNormCount d :=
  gInvariantUnary_eq_iff hbound fun _ hm hlt ↦ gInvariantUnary_ge_minUniversalNormCount hsf hm hlt

end RankMonotonicity

/-! ### 2. Verified Coordinate-Witness and Witness-Table Checkers -/

section WitnessTables

/-- Decidable check that a list `w : List (ℤ × ℤ)` consists of valid ideal coordinates for
`Ideal.span {k, s + t ω_d}` whose norm sum equals `k * r`. -/
@[expose] def checkCoordWitness (d k : ℕ) (s t : ℤ) (r : ℕ) (w : List (ℤ × ℤ)) : Bool :=
  w.all (fun p ↦ isValidCoordBool d k s t p.1 p.2) &&
    (w.map (fun p ↦ quadNormInt d p.1 p.2)).sum == (k : ℤ) * (r : ℤ)

/-- Soundness of `checkCoordWitness`: a verified coordinate list of length at most `m` yields a
`Fin m`-indexed valid coordinate representation of `k * r`. -/
theorem exists_valid_norm_sum_of_checkCoordWitness {d k m r : ℕ} {s t : ℤ} {w : List (ℤ × ℤ)}
    (hlen : w.length ≤ m) (hcheck : checkCoordWitness d k s t r w = true) :
    ∃ a b : Fin m → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  simp only [checkCoordWitness, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcheck
  refine exists_valid_norm_sum_mono hlen ⟨fun i ↦ (w[i]).1, fun i ↦ (w[i]).2, ?_, ?_⟩
  · intro i
    exact (isValidCoordBool_eq_true_iff d k s t _ _).mp (hcheck.1 w[i] (List.getElem_mem i.2))
  · have hlist : (List.finRange w.length).map (fun i ↦ quadNormInt d (w[i]).1 (w[i]).2) =
        w.map (fun p ↦ quadNormInt d p.1 p.2) := by
      apply List.ext_getElem <;> simp
    rw [Fin.sum_univ_def, hlist, hcheck.2]

/-- Decidable check that every entry `(r, w)` in `tbl` has `w.length ≤ m` and passes
`checkCoordWitness d k s t r w`. -/
@[expose] def checkWitnessTable (d k m : ℕ) (s t : ℤ) (tbl : List (ℕ × List (ℤ × ℤ))) : Bool :=
  tbl.all fun e ↦ decide (e.2.length ≤ m) && checkCoordWitness d k s t e.1 e.2

/-- Soundness of `checkWitnessTable`: any `r` occurring as a key in a verified witness table has a
valid `Fin m`-indexed coordinate representation of `k * r`. -/
theorem exists_valid_norm_sum_of_mem_witnessTable {d k m r : ℕ} {s t : ℤ}
    {tbl : List (ℕ × List (ℤ × ℤ))}
    (htbl : checkWitnessTable d k m s t tbl = true)
    (hmem : (tbl.any fun e ↦ e.1 == r) = true) :
    ∃ a b : Fin m → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  rw [List.any_eq_true] at hmem
  obtain ⟨e, he_mem, he_eq⟩ := hmem
  have hr_eq : e.1 = r := beq_iff_eq.mp he_eq
  simp only [checkWitnessTable, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htbl
  obtain ⟨hlen, hchk⟩ := htbl e he_mem
  rw [hr_eq] at hchk
  exact exists_valid_norm_sum_of_checkCoordWitness hlen hchk

end WitnessTables

/-! ### 3. Three-Square-Exceptional Check and Residue-Shift Dispatcher -/

section ResidueShifts

/-- Fuel-bounded structurally recursive helper for `isThreeSqExcBool`, allowing direct kernel
reduction under `decide`. -/
@[expose] def isThreeSqExcBoolAux : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n =>
    if n = 0 then false
    else if n % 4 = 0 then isThreeSqExcBoolAux fuel (n / 4)
    else n % 8 == 7

/-- Computable Boolean check for `Nat.IsThreeSquareExceptional`: strips powers of `4` and tests
whether the remaining positive integer satisfies `n % 8 = 7`. -/
@[expose] def isThreeSqExcBool (n : ℕ) : Bool :=
  isThreeSqExcBoolAux n n

private lemma isThreeSqExcBoolAux_eq_true_iff (fuel n : ℕ) (hle : n ≤ fuel) :
    isThreeSqExcBoolAux fuel n = true ↔ n.IsThreeSquareExceptional := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    simp [isThreeSqExcBoolAux]
  | succ fuel ih =>
    rw [isThreeSqExcBoolAux]
    split_ifs with h0 h4
    · subst h0
      simp
    · have hmul : n = 4 * (n / 4) := by omega
      rw [ih (n / 4) (by omega)]
      conv_rhs => rw [hmul]
      exact (Nat.four_mul_isThreeSquareExceptional_iff (n / 4)).symm
    · have hndvd : ¬ 4 ∣ n := by omega
      rw [Nat.isThreeSquareExceptional_iff_mod_eight_eq_seven hndvd, beq_iff_eq]

/-- Soundness and completeness of `isThreeSqExcBool`. -/
@[simp]
theorem isThreeSqExcBool_eq_true_iff (n : ℕ) :
    isThreeSqExcBool n = true ↔ n.IsThreeSquareExceptional :=
  isThreeSqExcBoolAux_eq_true_iff n n le_rfl

/-- Decidable check that every 3-square-exceptional `q < (1 + d) / 4` (except possibly `q = 7`
when `skipSeven = true`) has a verified 3-summand coordinate witness for `k * q` in `tbl`. -/
@[expose] def checkThreeSqExcTable (d k : ℕ) (s t : ℤ) (skipSeven : Bool)
    (tbl : List (ℕ × List (ℤ × ℤ))) : Bool :=
  checkWitnessTable d k 3 s t (tbl.map fun e ↦ (k * e.1, e.2)) &&
    (List.range ((1 + d) / 4)).all fun q ↦
      !isThreeSqExcBool q || (skipSeven && q == 7) || tbl.any fun e ↦ e.1 == q

/-- Four-summand representation from a single valid shift `(a₀, b₀)` of norm `k * r₀` combined with
`checkThreeSqExcTable`, for `d % 4 = 3`, `k > 0`, `r ≥ r₀`, `k ∣ r - r₀`, and
`skipSeven = false ∨ r ≠ r₀ + 7 * k`. -/
theorem rep_four_of_single_shift_and_threeSqExcTable {d k r₀ r : ℕ} (hd4 : d % 4 = 3)
    (hk : 0 < k) {s t a₀ b₀ : ℤ} {skipSeven : Bool} {tbl : List (ℕ × List (ℤ × ℤ))}
    (hvalid0 : IsValidIdealCoord d k s t a₀ b₀)
    (hnorm0 : quadNormInt d a₀ b₀ = (k : ℤ) * (r₀ : ℤ))
    (htbl : checkThreeSqExcTable d k s t skipSeven tbl = true)
    (hle : r₀ ≤ r) (hmod : k ∣ r - r₀) (h7 : skipSeven = false ∨ r ≠ r₀ + 7 * k) :
    ∃ a b : Fin 4 → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  obtain ⟨q, hq⟩ := hmod
  have hdiv : (r - r₀) / k = q := by rw [hq, Nat.mul_div_cancel_left q hk]
  by_cases hq_ge : (1 + d) / 4 ≤ q
  · have hle_ge : r₀ + k * ((1 + d) / 4) ≤ r := by
      have hmul : k * ((1 + d) / 4) ≤ k * q := Nat.mul_le_mul_left k hq_ge
      omega
    exact rep_of_shifted_mod_four_eq_three_ge hd4 s t a₀ b₀ r₀ r hvalid0 hnorm0 hle_ge ⟨q, hq⟩
  · by_cases hexc : q.IsThreeSquareExceptional
    · simp only [checkThreeSqExcTable, Bool.and_eq_true, List.all_eq_true] at htbl
      obtain ⟨htbl_wit, htbl_cov⟩ := htbl
      have hq_mem : q ∈ List.range ((1 + d) / 4) := List.mem_range.mpr (by omega)
      have hq_cov := htbl_cov q hq_mem
      have hbool_q : isThreeSqExcBool q = true := (isThreeSqExcBool_eq_true_iff q).mpr hexc
      have hnot_skip : (skipSeven && (q == 7)) = false := by
        rcases h7 with rfl | hne
        · rfl
        · cases hq7 : (q == 7)
          · simp
          · have hq_eq : q = 7 := beq_iff_eq.mp hq7
            rw [hq_eq] at hq
            exfalso
            apply hne
            omega
      simp only [hbool_q, Bool.not_true, hnot_skip, Bool.or_false, Bool.false_or] at hq_cov
      have hmap_any : ((tbl.map fun e ↦ (k * e.1, e.2)).any fun e ↦ e.1 == k * q) = true := by
        rw [List.any_eq_true] at hq_cov ⊢
        obtain ⟨e, he_mem, he_eq⟩ := hq_cov
        refine ⟨(k * e.1, e.2), List.mem_map.mpr ⟨e, he_mem, rfl⟩, ?_⟩
        simp [beq_iff_eq.mp he_eq]
      obtain ⟨a₃, b₃, hv₃, hs₃⟩ :=
        exists_valid_norm_sum_of_mem_witnessTable htbl_wit hmap_any
      refine ⟨![a₀, a₃ 0, a₃ 1, a₃ 2], ![b₀, b₃ 0, b₃ 1, b₃ 2], ?_, ?_⟩
      · intro ℓ
        fin_cases ℓ <;> [exact hvalid0; exact hv₃ 0; exact hv₃ 1; exact hv₃ 2]
      · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [Fin.sum_univ_three] at hs₃
        have hr_eq : (r : ℤ) = (r₀ : ℤ) + ((k * q : ℕ) : ℤ) := by omega
        linear_combination hnorm0 + hs₃ - (k : ℤ) * hr_eq
    · exact rep_of_shifted_three_squares s t a₀ b₀ r₀ r hvalid0 hnorm0 hle ⟨q, hq⟩
        (by rwa [hdiv])

/-- Decidable check that `shifts` is a list of valid ideal-coordinate shifts `(r₀, a₀, b₀)` with
`quadNormInt d a₀ b₀ = k * r₀` covering every nonzero residue class modulo `k`. -/
@[expose] def checkResidueShifts (d k : ℕ) (s t : ℤ) (shifts : List (ℕ × ℤ × ℤ)) : Bool :=
  shifts.all (fun e ↦
    isValidCoordBool d k s t e.2.1 e.2.2 &&
      quadNormInt d e.2.1 e.2.2 == (k : ℤ) * (e.1 : ℤ)) &&
    (List.range k).all fun δ ↦ δ == 0 || shifts.any fun e ↦ e.1 % k == δ

/-- Decidable check that every `r ≤ R` (where `R` is the maximum shift threshold) with `minR ≤ r`,
`r ∉ excl`, and `k ∤ r` is either covered by an applicable shift in `shifts` or listed in
`smallTbl`. -/
@[expose] def checkSmallRangeCovered (k minR : ℕ) (excl : List ℕ) (skipSeven : Bool)
    (shifts : List (ℕ × ℤ × ℤ)) (smallTbl : List (ℕ × List (ℤ × ℤ))) : Bool :=
  let R := shifts.foldl (fun acc e ↦ max acc (e.1 + if skipSeven then 7 * k else 0)) 0
  (List.range (R + 1)).all fun r ↦
    decide (r < minR) || excl.contains r || r % k == 0 ||
      shifts.any (fun e ↦
        e.1 % k == r % k && decide (e.1 ≤ r) && (!skipSeven || r != e.1 + 7 * k)) ||
      smallTbl.any (fun e ↦ e.1 == r)

private lemma le_foldl_max {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun acc e ↦ max acc (f e)) init ∧
      ∀ e ∈ l, f e ≤ l.foldl (fun acc e ↦ max acc (f e)) init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f x))
    refine ⟨(le_max_left _ _).trans h1, ?_⟩
    rintro e (rfl | he)
    · exact (le_max_right _ _).trans h1
    · exact h2 e he

/-- Universal residue-shift and witness-table dispatcher for `d % 4 = 3`: combines divisibility
scaling (`exists_valid_norm_sum_of_dvd` when `k ∣ r`), `checkThreeSqExcTable`,
`checkResidueShifts`, `checkWitnessTable`, and `checkSmallRangeCovered` to prove representability
in rank `m ≥ max 4 (minUniversalNormCount d)` for all `r > 0` with `minR ≤ r` and `r ∉ excl`. -/
theorem rep_of_residue_shifts_and_tables {d k m minR r : ℕ} (hd4 : d % 4 = 3) (hk : 0 < k)
    (hm4 : 4 ≤ m) (hmd : minUniversalNormCount d ≤ m) {s t : ℤ} {excl : List ℕ}
    {skipSeven : Bool} {shifts : List (ℕ × ℤ × ℤ)}
    {threeSqTbl smallTbl : List (ℕ × List (ℤ × ℤ))}
    (htbl3 : checkThreeSqExcTable d k s t skipSeven threeSqTbl = true)
    (hshifts : checkResidueShifts d k s t shifts = true)
    (hsmall : checkWitnessTable d k m s t smallTbl = true)
    (hcov : checkSmallRangeCovered k minR excl skipSeven shifts smallTbl = true)
    (hr : 0 < r) (hmin : minR ≤ r) (hexcl : r ∉ excl) :
    ∃ a b : Fin m → ℤ,
      (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
        (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
  by_cases hdvd : k ∣ r
  · exact exists_valid_norm_sum_mono hmd (exists_valid_norm_sum_of_dvd hr hdvd s t)
  · have hmod_ne : r % k ≠ 0 := fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
    simp only [checkResidueShifts, Bool.and_eq_true, List.all_eq_true] at hshifts
    obtain ⟨hsh_val, hsh_cov⟩ := hshifts
    have hshift_apply : ∀ e ∈ shifts, e.1 % k = r % k → e.1 ≤ r →
        (skipSeven = false ∨ r ≠ e.1 + 7 * k) →
        ∃ a b : Fin m → ℤ,
          (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
            (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ) := by
      intro e he_mem hmod_eq hle h7
      have he_ok := hsh_val e he_mem
      simp only [isValidCoordBool_eq_true_iff, beq_iff_eq] at he_ok
      have hkdvd : k ∣ r - e.1 := by
        refine ⟨r / k - e.1 / k, ?_⟩
        have hr_div := Nat.div_add_mod r k
        have he_div := Nat.div_add_mod e.1 k
        have hle_div : e.1 / k ≤ r / k := Nat.div_le_div_right hle
        rw [Nat.mul_sub]
        omega
      exact exists_valid_norm_sum_mono hm4
        (rep_four_of_single_shift_and_threeSqExcTable hd4 hk he_ok.1 he_ok.2 htbl3 hle hkdvd h7)
    let R := shifts.foldl (fun acc e ↦ max acc (e.1 + if skipSeven then 7 * k else 0)) 0
    by_cases hr_le : r ≤ R
    · simp only [checkSmallRangeCovered, List.all_eq_true] at hcov
      have hr_cov := hcov r (List.mem_range.mpr (by omega))
      have hmin_f : decide (r < minR) = false := decide_eq_false (by omega)
      have hexcl_f : excl.contains r = false := by
        cases hc : excl.contains r
        · rfl
        · exact (hexcl (List.contains_iff_mem.mp hc)).elim
      have hmod_f : (r % k == 0) = false := beq_false_of_ne hmod_ne
      simp only [hmin_f, hexcl_f, hmod_f, Bool.false_or, Bool.or_eq_true] at hr_cov
      rcases hr_cov with hsh_any | hsm_any
      · rw [List.any_eq_true] at hsh_any
        obtain ⟨e, he_mem, he_cond⟩ := hsh_any
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          beq_iff_eq, bne_iff_ne] at he_cond
        exact hshift_apply e he_mem he_cond.1.1 he_cond.1.2 he_cond.2
      · exact exists_valid_norm_sum_of_mem_witnessTable hsmall hsm_any
    · have hδ_cov := hsh_cov (r % k) (List.mem_range.mpr (Nat.mod_lt r hk))
      have hδ_f : (r % k == 0) = false := beq_false_of_ne hmod_ne
      simp only [hδ_f, Bool.false_or, List.any_eq_true, beq_iff_eq] at hδ_cov
      obtain ⟨e, he_mem, hmod_eq⟩ := hδ_cov
      have hbound : e.1 + (if skipSeven then 7 * k else 0) ≤ R :=
        (le_foldl_max (fun e : ℕ × ℤ × ℤ ↦ e.1 + if skipSeven then 7 * k else 0) shifts 0).2
          e he_mem
      have hle : e.1 ≤ r := by omega
      have h7 : skipSeven = false ∨ r ≠ e.1 + 7 * k := by
        cases hsk : skipSeven
        · exact Or.inl rfl
        · right
          simp only [hsk, ↓reduceIte] at hbound
          omega
      exact hshift_apply e he_mem hmod_eq hle h7

end ResidueShifts

/-! ### 4. Batch Closure Non-Representability Checker -/

section BatchClosure

/-- Decidable batch check certifying via `closureReachList` that every `0 < r ≤ R` (where
`R = excl.foldl max minR`) failing `minR ≤ r ∧ r ∉ excl` is unreachable by additive closure of
valid ideal-coordinate norm atoms. -/
@[expose] def checkExcludedByClosure (d k minR : ℕ) (s t : ℤ) (excl : List ℕ) : Bool :=
  let R := excl.foldl max minR
  let reach := closureReachList R (validAtomsUpTo d k R s t)
  (List.range (R + 1)).all fun r ↦
    r == 0 || (decide (minR ≤ r) && !excl.contains r) || !(reach[r]?.getD false)

/-- Soundness of `checkExcludedByClosure`: every `r > 0` failing `minR ≤ r ∧ r ∉ excl` yields a
model unary lattice outside `𝔖_d(1)`. -/
theorem not_isInUnaryRepSet_of_checkExcludedByClosure {d k minR : ℕ} [NeZero d]
    (hsf : Squarefree d) (hk : 0 < k) {s t q u v w : ℤ}
    (hnorm : quadNormInt d s t = (k : ℤ) * q)
    (hbez : u * (k : ℤ) + v * q + w * (if d % 4 = 3 then 2 * s + t else 2 * s) = 1)
    {I : Ideal (𝓞 (ImagQuadField d))}
    (hI_eq : I = Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t})
    (hI_ne : I ≠ ⊥)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    {excl : List ℕ}
    (hcheck : checkExcludedByClosure d k minR s t excl = true)
    {r : ℕ} (hr : 0 < r) (hnot : ¬ (minR ≤ r ∧ r ∉ excl)) :
    ¬ IsInUnaryRepSet d (bundledModelUnaryLattice hI_ne hk hr hprod) := by
  let R := excl.foldl max minR
  have hmax := le_foldl_max (fun x : ℕ ↦ x) excl minR
  have hr_le : r ≤ R := by
    by_cases hmin : minR ≤ r
    · have hmem : r ∈ excl := by
        by_contra hnm
        exact hnot ⟨hmin, hnm⟩
      exact hmax.2 r hmem
    · exact (Nat.le_of_lt (Nat.lt_of_not_ge hmin)).trans hmax.1
  simp only [checkExcludedByClosure, List.all_eq_true] at hcheck
  have hr_chk := hcheck r (List.mem_range.mpr (by omega))
  have hr0 : (r == 0) = false := beq_false_of_ne (by omega)
  have hcond_f : (decide (minR ≤ r) && !excl.contains r) = false := by
    cases hc : decide (minR ≤ r) && !excl.contains r
    · rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      exfalso
      apply hnot
      refine ⟨hc.1, fun hmem ↦ ?_⟩
      have hct : excl.contains r = true := List.contains_iff_mem.mpr hmem
      rw [hc.2] at hct
      cases hct
  simp only [hr0, hcond_f, Bool.false_or, Bool.not_eq_true'] at hr_chk
  exact not_isInUnaryRepSet_of_closureReach_false hsf hk hr hr_le hnorm hbez hI_eq hI_ne hprod
    hr_chk

end BatchClosure

/-! ### 5. Conjugate-Ideal Helper and Class-Number-2 / Class-Number-3 Case Summaries -/

section CaseSummaries

/-- For `d % 4 = 3`, if `I₂ = Ideal.span {k, s + ω_d}` is nonzero with
`I₂ * conjIdeal I₂ = Ideal.span {k}`, then its conjugate
`I₃ = Ideal.span {k, -(s + 1) + ω_d}` is also nonzero with
`I₃ * conjIdeal I₃ = Ideal.span {k}`. -/
theorem conjIdeal_ne_bot_and_mul_eq {d k : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : d % 4 = 3) (hk : 0 < k) (s : ℤ)
    (hI₂_ne : Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s 1} ≠ ⊥)
    (hprod₂ : Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s 1} *
      conjIdeal (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s 1}) =
      Ideal.span {(k : 𝓞 (ImagQuadField d))}) :
    let I₃ := Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1}
    I₃ ≠ ⊥ ∧ I₃ * conjIdeal I₃ = Ideal.span {(k : 𝓞 (ImagQuadField d))} := by
  have hconj : conjIdeal (Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s 1}) =
      Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1} :=
    conjIdeal_span_pair_eq_three hsf hd4 s
  obtain ⟨k', ⟨hk', hprod'⟩, huniq⟩ := exists_unique_pos_nat_mul_conjIdeal hI₂_ne
  have hk_eq : k = k' := huniq k ⟨hk, hprod₂⟩
  refine ⟨?_, ?_⟩
  · intro hbot
    have hspan_bot : Ideal.span {(k' : 𝓞 (ImagQuadField d))} = ⊥ := by
      rw [← hprod', hconj, hbot, mul_bot]
    have hk'0 : (k' : 𝓞 (ImagQuadField d)) = 0 := Ideal.span_singleton_eq_bot.mp hspan_bot
    have hk'E : ((k' : ℚ) : ImagQuadField d) = 0 := by
      simpa using congr_arg (fun z : 𝓞 (ImagQuadField d) ↦ (z : ImagQuadField d)) hk'0
    exact (by exact_mod_cast hk'.ne' : ((k' : ℚ) : ImagQuadField d) ≠ 0) hk'E
  · rw [← hconj, conjIdeal_conjIdeal, mul_comm, hprod', hk_eq]

private lemma isRepresentedBy_modelUnaryLattice_one_of_ge {d m r : ℕ} [NeZero d]
    (hsf : Squarefree d) (hm : minUniversalNormCount d ≤ m) (hr : 0 < r) :
    IsRepresentedBy (unarySpace d (r : ℚ)) (modelUnaryLattice 1)
      (orthonormalSpace d m) (orthonormalLattice d m) := by
  have hspan1 : Ideal.span {((1 : ℕ) : 𝓞 (ImagQuadField d)), mkInt hsf 0 0} = 1 := by
    rw [Nat.cast_one, mkInt_zero_zero, Ideal.one_eq_top, Ideal.eq_top_iff_one]
    exact Ideal.subset_span (Set.mem_insert 1 _)
  have hbase : IsRepresentedBy (unarySpace d (r : ℚ)) (modelUnaryLattice 1)
      (orthonormalSpace d (minUniversalNormCount d))
      (orthonormalLattice d (minUniversalNormCount d)) := by
    have h := isRepresentedBy_modelUnaryLattice_of_dvd hsf Nat.one_pos hr (one_dvd r) 0 0
    rwa [Nat.cast_one, div_one, hspan1] at h
  exact hbase.trans (isRepresentedBy_orthonormalLattice_mono hm)

private lemma isInUnaryRepSet_of_isIsometric_modelUnaryLattice {d k r : ℕ} [NeZero d]
    {Λ : BundledUnaryLattice d} {I : Ideal (𝓞 (ImagQuadField d))}
    (hI : I ≠ ⊥) (hk : 0 < k) (hr : 0 < r)
    (hprod : I * conjIdeal I = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    (hiso : IsIsometric Λ.hermitian Λ.lattice
      (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I))
    (hmod : IsInUnaryRepSet d (bundledModelUnaryLattice hI hk hr hprod)) :
    IsInUnaryRepSet d Λ := by
  rw [isInUnaryRepSet_def] at hmod ⊢
  obtain ⟨m, hm, hrep⟩ := hmod
  rw [isRepresentedBy_bundledModelUnaryLattice_orthonormal_iff] at hrep
  exact ⟨m, hm, (hiso.isRepresentedBy_iff_left _ _).mpr hrep⟩

/-- Complete class-number-2 case-packaging theorem: given a non-principal ideal
`I₂ = Ideal.span {k, s + t ω_d}` with `I₂ * conjIdeal I₂ = Ideal.span {k}`, exact rank
`g = minUniversalNormCount d`, a representability witness in rank `g` for all `r ≥ minR`,
`r ∉ excl`, and non-representability outside that range, establishes the membership biconditional
for `L_{I₂}^r`, the full classification of `𝔖_d(1)` up to isometry, and `gInvariantUnary d = g`. -/
theorem classNumberTwo_case_summary {d k g minR : ℕ} [NeZero d] (hsf : Squarefree d)
    (hcl : NumberField.classNumber (ImagQuadField d) = 2) (hk : 0 < k)
    {s t : ℤ} {I₂ : Ideal (𝓞 (ImagQuadField d))}
    (hI_eq : I₂ = Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s t})
    (hI_ne : I₂ ≠ ⊥)
    (hprod : I₂ * conjIdeal I₂ = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    (hnp : ¬ I₂.IsPrincipal)
    (hg_eq : minUniversalNormCount d = g)
    {excl : List ℕ}
    (hrep : ∀ r : ℕ, 0 < r → minR ≤ r → r ∉ excl →
      ∃ a b : Fin g → ℤ,
        (∀ ℓ, IsValidIdealCoord d k s t (a ℓ) (b ℓ)) ∧
          (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ))
    (hnot_rep : ∀ (r : ℕ) (hr : 0 < r), ¬ (minR ≤ r ∧ r ∉ excl) →
      ¬ IsInUnaryRepSet d (bundledModelUnaryLattice hI_ne hk hr hprod)) :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet d (bundledModelUnaryLattice hI_ne hk hr hprod) ↔
        minR ≤ r ∧ r ∉ excl) ∧
    (∀ Λ : BundledUnaryLattice d,
      IsInUnaryRepSet d Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ minR ≤ r₂ ∧ r₂ ∉ excl ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r₂ : ℚ) / (k : ℚ))) (modelUnaryLattice I₂))) ∧
    gInvariantUnary d = g := by
  have hg_pos : 1 ≤ g := hg_eq ▸ one_le_minUniversalNormCount_of_squarefree hsf
  have hiff₂ : ∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet d (bundledModelUnaryLattice hI_ne hk hr hprod) ↔ minR ≤ r ∧ r ∉ excl := by
    intro r hr
    refine ⟨fun hin ↦ ?_, fun ⟨hmin, hexcl⟩ ↦
      isInUnaryRepSet_of_exists_valid_norm_sum hsf hk hr hI_eq hI_ne hprod hg_pos
        (hrep r hr hmin hexcl)⟩
    by_contra hnot
    exact hnot_rep r hr hnot hin
  let 𝔘 : Fin 2 → Ideal (𝓞 (ImagQuadField d)) := ![1, I₂]
  let ks : Fin 2 → ℕ := ![1, k]
  have h𝔘_ne : ∀ j : Fin 2, 𝔘 j ≠ ⊥ := fun j ↦ by fin_cases j <;> simp [𝔘, hI_ne]
  have hks_pos : ∀ j : Fin 2, 0 < ks j := fun j ↦ by fin_cases j <;> simp [ks, hk]
  have hprods : ∀ j : Fin 2,
      𝔘 j * conjIdeal (𝔘 j) = Ideal.span {((ks j : ℕ) : 𝓞 (ImagQuadField d))} := fun j ↦ by
    fin_cases j
    · simpa [𝔘, ks] using one_mul_conjIdeal_one (d := d)
    · simpa [𝔘, ks] using hprod
  have hcover : ∀ c : ClassGroup (𝓞 (ImagQuadField d)),
      ∃ j : Fin 2, ClassGroup.mk0 ⟨𝔘 j, mem_nonZeroDivisors_iff_ne_zero.mpr (h𝔘_ne j)⟩ = c :=
    classGroup_cover_of_classNumber_eq_two hcl hI_ne hnp
  have hchar : ∀ Λ : BundledUnaryLattice d,
      IsInUnaryRepSet d Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ minR ≤ r₂ ∧ r₂ ∉ excl ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r₂ : ℚ) / (k : ℚ))) (modelUnaryLattice I₂)) := by
    intro Λ
    constructor
    · intro hΛ
      obtain ⟨j, r, hr, hiso⟩ :=
        exists_isIsometric_modelUnaryLattice 𝔘 h𝔘_ne ks hks_pos hprods hcover Λ
      fin_cases j
      · left
        refine ⟨r, hr, ?_⟩
        simpa [𝔘, ks] using hiso
      · right
        have hiso₂ : IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I₂) := by
          simpa [𝔘, ks] using hiso
        have hin₂ := isInUnaryRepSet_bundledModelUnaryLattice_of_isIsometric
          hI_ne hk hr hprod hiso₂ hΛ
        obtain ⟨hmin, hexcl⟩ := (hiff₂ r hr).mp hin₂
        exact ⟨r, hr, hmin, hexcl, hiso₂⟩
    · rintro (⟨r₁, hr₁, hiso⟩ | ⟨r₂, hr₂, hmin, hexcl, hiso⟩)
      · exact isInUnaryRepSet_of_isIsometric_modelUnaryLattice
          (one_ne_zero (α := Ideal (𝓞 (ImagQuadField d)))) Nat.one_pos hr₁
          (one_mul_conjIdeal_one (d := d)) (by simpa using hiso)
          (isInUnaryRepSet_bundledModelUnaryLattice_one hr₁ (one_mul_conjIdeal_one (d := d)))
      · exact isInUnaryRepSet_of_isIsometric_modelUnaryLattice hI_ne hk hr₂ hprod hiso
          ((hiff₂ r₂ hr₂).mpr ⟨hmin, hexcl⟩)
  have hbound : IsUniformUnaryBound d g := by
    refine isUniformUnaryBound_of_finite_classes hg_pos 𝔘 ks h𝔘_ne hks_pos hprods hcover ?_
    intro j r hr hin
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Nat.cast_one, div_one, 𝔘, ks]
      exact isRepresentedBy_modelUnaryLattice_one_of_ge hsf hg_eq.le hr
    · have hin₂ : IsInUnaryRepSet d (bundledModelUnaryLattice hI_ne hk hr hprod) := by
        simpa [𝔘, ks] using hin
      obtain ⟨hmin, hexcl⟩ := (hiff₂ r hr).mp hin₂
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, 𝔘, ks]
      rw [hI_eq, isRepresentedBy_modelUnaryLattice_orthonormal_iff hsf hk hr s t]
      exact hrep r hr hmin hexcl
  refine ⟨hiff₂, hchar, ?_⟩
  rw [← hg_eq]
  exact gInvariantUnary_eq_minUniversalNormCount_of_bound hsf (hg_eq ▸ hbound)

/-- Complete class-number-3 case-packaging theorem for `d % 4 = 3`: given a non-principal ideal
`I₂ = Ideal.span {k, s + ω_d}`, its conjugate `I₃ = Ideal.span {k, -(s + 1) + ω_d}`, a target rank
`g ≥ minUniversalNormCount d`, a representability witness for `I₂` in rank `g`, non-representability
outside `minR ≤ r ∧ r ∉ excl`, and lower-bound witnesses for `1 ≤ m < g`, establishes the membership
biconditionals for `L_{I₂}^r` and `L_{I₃}^r`, the full classification of `𝔖_d(1)` up to isometry,
and `gInvariantUnary d = g`. -/
theorem classNumberThree_case_summary {d k g minR : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : d % 4 = 3) (hcl : NumberField.classNumber (ImagQuadField d) = 3) (hk : 0 < k)
    {s : ℤ} {I₂ I₃ : Ideal (𝓞 (ImagQuadField d))}
    (hI₂_eq : I₂ = Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf s 1})
    (hI₃_eq : I₃ = Ideal.span {(k : 𝓞 (ImagQuadField d)), mkInt hsf (-(s + 1)) 1})
    (hI₂_ne : I₂ ≠ ⊥)
    (hprod₂ : I₂ * conjIdeal I₂ = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    (hI₃_ne : I₃ ≠ ⊥)
    (hprod₃ : I₃ * conjIdeal I₃ = Ideal.span {(k : 𝓞 (ImagQuadField d))})
    (hnp : ¬ I₂.IsPrincipal)
    (hmg : minUniversalNormCount d ≤ g)
    {excl : List ℕ}
    (hrep₂ : ∀ r : ℕ, 0 < r → minR ≤ r → r ∉ excl →
      ∃ a b : Fin g → ℤ,
        (∀ ℓ, IsValidIdealCoord d k s 1 (a ℓ) (b ℓ)) ∧
          (∑ ℓ, quadNormInt d (a ℓ) (b ℓ)) = (k : ℤ) * (r : ℤ))
    (hnot_rep₂ : ∀ (r : ℕ) (hr : 0 < r), ¬ (minR ≤ r ∧ r ∉ excl) →
      ¬ IsInUnaryRepSet d (bundledModelUnaryLattice hI₂_ne hk hr hprod₂))
    (hlower : ∀ m : ℕ, 1 ≤ m → m < g →
      ∃ Λ : BundledUnaryLattice d, IsInUnaryRepSet d Λ ∧
        ¬ IsRepresentedBy Λ.hermitian Λ.lattice (orthonormalSpace d m) (orthonormalLattice d m)) :
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet d (bundledModelUnaryLattice hI₂_ne hk hr hprod₂) ↔
        minR ≤ r ∧ r ∉ excl) ∧
    (∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet d (bundledModelUnaryLattice hI₃_ne hk hr hprod₃) ↔
        minR ≤ r ∧ r ∉ excl) ∧
    (∀ Λ : BundledUnaryLattice d,
      IsInUnaryRepSet d Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ minR ≤ r₂ ∧ r₂ ∉ excl ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r₂ : ℚ) / (k : ℚ))) (modelUnaryLattice I₂)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ minR ≤ r₃ ∧ r₃ ∉ excl ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r₃ : ℚ) / (k : ℚ))) (modelUnaryLattice I₃))) ∧
    gInvariantUnary d = g := by
  have hg_pos : 1 ≤ g := (one_le_minUniversalNormCount_of_squarefree hsf).trans hmg
  have hI₃_conj : I₃ = conjIdeal I₂ := by
    rw [hI₃_eq, hI₂_eq, conjIdeal_span_pair_eq_three hsf hd4 s]
  have hiff₂ : ∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet d (bundledModelUnaryLattice hI₂_ne hk hr hprod₂) ↔ minR ≤ r ∧ r ∉ excl := by
    intro r hr
    refine ⟨fun hin ↦ ?_, fun ⟨hmin, hexcl⟩ ↦
      isInUnaryRepSet_of_exists_valid_norm_sum hsf hk hr hI₂_eq hI₂_ne hprod₂ hg_pos
        (hrep₂ r hr hmin hexcl)⟩
    by_contra hnot
    exact hnot_rep₂ r hr hnot hin
  have hiff₃ : ∀ (r : ℕ) (hr : 0 < r),
      IsInUnaryRepSet d (bundledModelUnaryLattice hI₃_ne hk hr hprod₃) ↔ minR ≤ r ∧ r ∉ excl := by
    intro r hr
    rw [← isInUnaryRepSet_conjIdeal_iff_of_mod_four_eq_three hsf hd4 hk hr s
      hI₂_eq hI₂_ne hprod₂ hI₃_eq hI₃_ne hprod₃]
    exact hiff₂ r hr
  let 𝔘 : Fin 3 → Ideal (𝓞 (ImagQuadField d)) := ![1, I₂, I₃]
  let ks : Fin 3 → ℕ := ![1, k, k]
  have h𝔘_ne : ∀ j : Fin 3, 𝔘 j ≠ ⊥ := fun j ↦ by fin_cases j <;> simp [𝔘, hI₂_ne, hI₃_ne]
  have hks_pos : ∀ j : Fin 3, 0 < ks j := fun j ↦ by fin_cases j <;> simp [ks, hk]
  have hprods : ∀ j : Fin 3,
      𝔘 j * conjIdeal (𝔘 j) = Ideal.span {((ks j : ℕ) : 𝓞 (ImagQuadField d))} := fun j ↦ by
    fin_cases j
    · simpa [𝔘, ks] using one_mul_conjIdeal_one (d := d)
    · simpa [𝔘, ks] using hprod₂
    · simpa [𝔘, ks] using hprod₃
  have hcover : ∀ c : ClassGroup (𝓞 (ImagQuadField d)),
      ∃ j : Fin 3, ClassGroup.mk0 ⟨𝔘 j, mem_nonZeroDivisors_iff_ne_zero.mpr (h𝔘_ne j)⟩ = c := by
    intro c
    obtain ⟨j, hj⟩ := classGroup_cover_of_classNumber_eq_three hcl hI₂_ne hnp hk hprod₂ c
    refine ⟨j, ?_⟩
    convert hj using 2
    apply Subtype.ext
    fin_cases j <;> simp [𝔘, hI₃_conj]
  have hchar : ∀ Λ : BundledUnaryLattice d,
      IsInUnaryRepSet d Λ ↔
        (∃ r₁ : ℕ, 0 < r₁ ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d (r₁ : ℚ)) (modelUnaryLattice 1)) ∨
        (∃ r₂ : ℕ, 0 < r₂ ∧ minR ≤ r₂ ∧ r₂ ∉ excl ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r₂ : ℚ) / (k : ℚ))) (modelUnaryLattice I₂)) ∨
        (∃ r₃ : ℕ, 0 < r₃ ∧ minR ≤ r₃ ∧ r₃ ∉ excl ∧
          IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r₃ : ℚ) / (k : ℚ))) (modelUnaryLattice I₃)) := by
    intro Λ
    constructor
    · intro hΛ
      obtain ⟨j, r, hr, hiso⟩ :=
        exists_isIsometric_modelUnaryLattice 𝔘 h𝔘_ne ks hks_pos hprods hcover Λ
      fin_cases j
      · left
        refine ⟨r, hr, ?_⟩
        simpa [𝔘, ks] using hiso
      · right; left
        have hiso₂ : IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I₂) := by
          simpa [𝔘, ks] using hiso
        have hin₂ := isInUnaryRepSet_bundledModelUnaryLattice_of_isIsometric
          hI₂_ne hk hr hprod₂ hiso₂ hΛ
        obtain ⟨hmin, hexcl⟩ := (hiff₂ r hr).mp hin₂
        exact ⟨r, hr, hmin, hexcl, hiso₂⟩
      · right; right
        have hiso₃ : IsIsometric Λ.hermitian Λ.lattice
            (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I₃) := by
          simpa [𝔘, ks] using hiso
        have hin₃ := isInUnaryRepSet_bundledModelUnaryLattice_of_isIsometric
          hI₃_ne hk hr hprod₃ hiso₃ hΛ
        obtain ⟨hmin, hexcl⟩ := (hiff₃ r hr).mp hin₃
        exact ⟨r, hr, hmin, hexcl, hiso₃⟩
    · rintro (⟨r₁, hr₁, hiso⟩ | ⟨r₂, hr₂, hmin, hexcl, hiso⟩ | ⟨r₃, hr₃, hmin, hexcl, hiso⟩)
      · exact isInUnaryRepSet_of_isIsometric_modelUnaryLattice
          (one_ne_zero (α := Ideal (𝓞 (ImagQuadField d)))) Nat.one_pos hr₁
          (one_mul_conjIdeal_one (d := d)) (by simpa using hiso)
          (isInUnaryRepSet_bundledModelUnaryLattice_one hr₁ (one_mul_conjIdeal_one (d := d)))
      · exact isInUnaryRepSet_of_isIsometric_modelUnaryLattice hI₂_ne hk hr₂ hprod₂ hiso
          ((hiff₂ r₂ hr₂).mpr ⟨hmin, hexcl⟩)
      · exact isInUnaryRepSet_of_isIsometric_modelUnaryLattice hI₃_ne hk hr₃ hprod₃ hiso
          ((hiff₃ r₃ hr₃).mpr ⟨hmin, hexcl⟩)
  have hbound : IsUniformUnaryBound d g := by
    refine isUniformUnaryBound_of_finite_classes hg_pos 𝔘 ks h𝔘_ne hks_pos hprods hcover ?_
    intro j r hr hin
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Nat.cast_one, div_one, 𝔘, ks]
      exact isRepresentedBy_modelUnaryLattice_one_of_ge hsf hmg hr
    · have hin₂ : IsInUnaryRepSet d (bundledModelUnaryLattice hI₂_ne hk hr hprod₂) := by
        simpa [𝔘, ks] using hin
      obtain ⟨hmin, hexcl⟩ := (hiff₂ r hr).mp hin₂
      change IsRepresentedBy (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I₂)
        (orthonormalSpace d g) (orthonormalLattice d g)
      rw [hI₂_eq, isRepresentedBy_modelUnaryLattice_orthonormal_iff hsf hk hr s 1]
      exact hrep₂ r hr hmin hexcl
    · have hin₃ : IsInUnaryRepSet d (bundledModelUnaryLattice hI₃_ne hk hr hprod₃) := by
        simpa [𝔘, ks] using hin
      obtain ⟨hmin, hexcl⟩ := (hiff₃ r hr).mp hin₃
      change IsRepresentedBy (unarySpace d ((r : ℚ) / (k : ℚ))) (modelUnaryLattice I₃)
        (orthonormalSpace d g) (orthonormalLattice d g)
      rw [hI₃_eq, ← isRepresentedBy_conjIdeal_iff_of_mod_four_eq_three hsf hd4 hk hr s,
        isRepresentedBy_modelUnaryLattice_orthonormal_iff hsf hk hr s 1]
      exact hrep₂ r hr hmin hexcl
  exact ⟨hiff₂, hiff₃, hchar, gInvariantUnary_eq_iff hbound hlower⟩

end CaseSummaries

end Papers.arxiv_2111_10825
