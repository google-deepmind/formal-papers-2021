module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ziteng Huang, Weijun Fang, Fang-Wei Fu, "New constructions of MDS self-dual and self-orthogonal
codes via GRS codes", arXiv:2103.11665 (v2), https://arxiv.org/abs/2103.11665. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2103_11665.MainResults

/-!
# Explicit Examples, Example 2 Discrepancy Analysis, and Non-Vacuity Witnesses

This module formalizes Examples 1 and 2 of Section 4, instantiates them over canonical finite
fields `GaloisField p 2`, formalizes the Example 2 branch-swap discrepancy together with symbolic
`evalSetT` criterion-failure witnesses, and provides concrete joint non-vacuity witnesses on small
`GaloisField` fields covering all theorems, remarks, and canonical divisor reductions inside
`namespace Papers.arxiv_2103_11665`.

## Main declarations

* `Papers.arxiv_2103_11665.example1_mds_isSelfDual_149_sq`,
  `Papers.arxiv_2103_11665.example1_galoisField_149_sq`: Example 1 (`q = 149 ^ 2`, lengths `7252`
  and `7402`).
* `Papers.arxiv_2103_11665.not_odd_example2_s1_and_not_even_example2_s2`,
  `Papers.arxiv_2103_11665.example2_evalSetT_criterion_failure`,
  `Papers.arxiv_2103_11665.example2_galoisField_151_sq_criterion_failure`: arithmetic and
  evaluation-set disproofs of the unswapped Example 2 branch assignments for `q = 151 ^ 2`.
* `Papers.arxiv_2103_11665.example2_mds_isSelfDual_151_sq`,
  `Papers.arxiv_2103_11665.example2_galoisField_151_sq`: repaired Example 2 (`q = 151 ^ 2`,
  lengths `n₁ + 2 = 7298` and `n₂ = 7246`).
* `Papers.arxiv_2103_11665.nonvacuity_galoisField_5_sq`,
  `Papers.arxiv_2103_11665.nonvacuity_galoisField_3_sq`,
  `Papers.arxiv_2103_11665.nonvacuity_galoisField_11_sq`: joint non-vacuity witnesses across all
  parameter regimes, self-orthogonal and almost self-dual families, Remarks 1–2, and non-canonical
  divisor-pair reductions.

## Source correspondence

* `New-constr-of-MDS-self-dual.tex` (`arXiv:2103.11665v2`, Sec. 4):
  * Example 1 (p. 7, lines 540–542): `example1_mds_isSelfDual_149_sq`,
    `example1_galoisField_149_sq`.
  * Example 2 (p. 7, lines 543–545): `not_odd_example2_s1_and_not_even_example2_s2`,
    `example2_evalSetT_criterion_failure`, `example2_mds_isSelfDual_151_sq`,
    `example2_galoisField_151_sq`.

## Formalization Notes

* In Sec. 4, Example 2 (p. 7, lines 543–545 of `New-constr-of-MDS-self-dual.tex`,
  `arXiv:2103.11665v2`), for `q = 151 ^ 2` (`r = 151 ≡ 3 (mod 4)`) and `(a, b) = (456, 150)`, the
  parity factor is `((r + 1) * b) / (2 * a) = 25` (odd). Hence `(s₁, t₁) = (76, 23)` makes
  `25 * 76 ^ 2` even (so the `n₁ + 2 = 7298` branch applies and the `n₁ = 7296` branch fails
  Lemma 2's constant-character hypothesis on `T`), while `(s₂, t₂) = (75, 23)` makes `25 * 75 ^ 2`
  odd (so the `n₂ = 7246` branch applies and the `n₂ + 2 = 7248` branch fails Corollary 1's
  `quadraticChar F (-x * nodalDeriv T x) = 1` hypothesis on `T`).
-/

public section

noncomputable section

open TauCeti

namespace Papers.arxiv_2103_11665

/-! ### 1. Galois Field Cardinality Helper -/

private lemma card_galoisField (p n : ℕ) [Fact p.Prime] [Fintype (GaloisField p n)]
    (hn : n ≠ 0) :
    Fintype.card (GaloisField p n) = p ^ n := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn]

/-! ### 2. Concrete Examples and Example 2 Branch-Assignment Disproofs -/

/-- Parameter family over an arbitrary field `F` of cardinality `149 ^ 2`: choosing
`(a, b, s₁, t₁) = (150, 444, 24, 74)` and `(a, b, s₂, t₂) = (150, 444, 25, 74)` yields `149 ^ 2`-ary
MDS Euclidean self-dual codes of lengths `n₁ = 7252` and `n₂ + 2 = 7402`. -/
theorem example1_mds_isSelfDual_149_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 149 ^ 2) :
    (∃ C₁ : LinearCode F (Fin 7252), IsMDS C₁ ∧ C₁.IsSelfDual) ∧
      (∃ C₂ : LinearCode F (Fin 7402), IsMDS C₂ ∧ C₂.IsSelfDual) := by
  refine ⟨?_, ?_⟩
  · exact exists_isMDS_isSelfDual_of_mod_four_eq_one_even
      (r := 149) (a := 150) (b := 444) (s := 24) (t := 74) hF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact exists_isMDS_isSelfDual_add_two_of_mod_four_eq_one_odd
      (r := 149) (a := 150) (b := 444) (s := 25) (t := 74) hF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Instantiation of `example1_mds_isSelfDual_149_sq` over `GaloisField 149 2`. -/
theorem example1_galoisField_149_sq :
    let _ : Fact (Nat.Prime 149) := ⟨by decide⟩
    let _ : DecidableEq (GaloisField 149 2) := Classical.typeDecidableEq _
    (∃ C₁ : LinearCode (GaloisField 149 2) (Fin 7252), IsMDS C₁ ∧ C₁.IsSelfDual) ∧
      (∃ C₂ : LinearCode (GaloisField 149 2) (Fin 7402), IsMDS C₂ ∧ C₂.IsSelfDual) := by
  intro _ _
  let _ : Fintype (GaloisField 149 2) := Fintype.ofFinite _
  exact example1_mds_isSelfDual_149_sq (card_galoisField 149 2 (by decide))

/-- Arithmetic branch-assignment disproof: for `r = 151`, `(a, b) = (456, 150)`, `s₁ = 76`, and
`s₂ = 75`, the parity expression `((r + 1) * b / (2 * a)) * s ^ 2` equals `25 * s ^ 2`, which is
not odd at `s₁ = 76` and not even at `s₂ = 75`. -/
theorem not_odd_example2_s1_and_not_even_example2_s2 :
    ¬ Odd (((151 + 1) * 150 / (2 * 456)) * 76 ^ 2) ∧
      ¬ Even (((151 + 1) * 150 / (2 * 456)) * 75 ^ 2) := by
  decide

/-- Evaluation-set criterion disproof for `r = 151` and `(a, b) = (456, 150)`: for any field `F`
of cardinality `151 ^ 2` and any primitive unit `θ : Fˣ`, the evaluation set
`T₁ = evalSetT θ 456 150 76 23` of size `7296` fails the constant-character self-duality criterion
on `T₁` (taking both values `1` and `-1`), while `T₂ = evalSetT θ 456 150 75 23` of size `7246`
fails the `n + 2` translation-infinity criterion `quadraticChar F (-x * nodalDeriv T₂ x) = 1` at
`1 ∈ T₂`. -/
theorem example2_evalSetT_criterion_failure {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 151 ^ 2) {θ : Fˣ} (hθ : orderOf θ = Fintype.card F - 1) :
    (evalSetT θ 456 150 76 23).card = 7296 ∧
      (¬ ∃ c : ℤ, ∀ x ∈ evalSetT θ 456 150 76 23,
        quadraticChar F (nodalDeriv (evalSetT θ 456 150 76 23) x) = c) ∧
      (evalSetT θ 456 150 75 23).card = 7246 ∧
      (¬ ∀ x ∈ evalSetT θ 456 150 75 23,
        quadraticChar F (-x * nodalDeriv (evalSetT θ 456 150 75 23) x) = 1) := by
  have hr : Odd 151 := ⟨75, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact card_evalSetT hF hr hθ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact not_exists_const_quadraticChar_nodalDeriv_evalSetT_of_even hF hr hθ (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  · exact card_evalSetT hF hr hθ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  · exact not_forall_quadraticChar_neg_mul_nodalDeriv_evalSetT_of_odd hF hr hθ (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

/-- Instantiation of `example2_evalSetT_criterion_failure` over `GaloisField 151 2`. -/
theorem example2_galoisField_151_sq_criterion_failure :
    let _ : Fact (Nat.Prime 151) := ⟨by decide⟩
    let _ : Fintype (GaloisField 151 2) := Fintype.ofFinite _
    let _ : DecidableEq (GaloisField 151 2) := Classical.typeDecidableEq _
    ∃ θ : (GaloisField 151 2)ˣ,
      (evalSetT θ 456 150 76 23).card = 7296 ∧
      (¬ ∃ c : ℤ, ∀ x ∈ evalSetT θ 456 150 76 23,
        quadraticChar (GaloisField 151 2) (nodalDeriv (evalSetT θ 456 150 76 23) x) = c) ∧
      (evalSetT θ 456 150 75 23).card = 7246 ∧
      (¬ ∀ x ∈ evalSetT θ 456 150 75 23,
        quadraticChar (GaloisField 151 2)
          (-x * nodalDeriv (evalSetT θ 456 150 75 23) x) = 1) := by
  intro _ _ _
  obtain ⟨θ, hθ⟩ := exists_primitive_unit_of_finite (F := GaloisField 151 2)
  exact ⟨θ, example2_evalSetT_criterion_failure (card_galoisField 151 2 (by decide)) hθ⟩

/-- Repaired parameter assignment over an arbitrary field `F` of cardinality `151 ^ 2`: choosing
`(a, b, s₁, t₁) = (456, 150, 76, 23)` in the even-parity branch and `(75, 23)` in the odd-parity
branch yields `151 ^ 2`-ary MDS Euclidean self-dual codes of lengths `n₁ + 2 = 7298` and
`n₂ = 7246`. -/
theorem example2_mds_isSelfDual_151_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 151 ^ 2) :
    (∃ C₁ : LinearCode F (Fin 7298), IsMDS C₁ ∧ C₁.IsSelfDual) ∧
      (∃ C₂ : LinearCode F (Fin 7246), IsMDS C₂ ∧ C₂.IsSelfDual) := by
  refine ⟨?_, ?_⟩
  · exact exists_isMDS_isSelfDual_add_two_of_mod_four_eq_three_even
      (r := 151) (a := 456) (b := 150) (s := 76) (t := 23) hF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact exists_isMDS_isSelfDual_of_mod_four_eq_three_odd
      (r := 151) (a := 456) (b := 150) (s := 75) (t := 23) hF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Instantiation of repaired `r = 151`, `(a, b) = (456, 150)` self-dual codes over
`GaloisField 151 2`. -/
theorem example2_galoisField_151_sq :
    let _ : Fact (Nat.Prime 151) := ⟨by decide⟩
    let _ : DecidableEq (GaloisField 151 2) := Classical.typeDecidableEq _
    (∃ C₁ : LinearCode (GaloisField 151 2) (Fin 7298), IsMDS C₁ ∧ C₁.IsSelfDual) ∧
      (∃ C₂ : LinearCode (GaloisField 151 2) (Fin 7246), IsMDS C₂ ∧ C₂.IsSelfDual) := by
  intro _ _
  let _ : Fintype (GaloisField 151 2) := Fintype.ofFinite _
  exact example2_mds_isSelfDual_151_sq (card_galoisField 151 2 (by decide))

/-! ### 3. Concrete Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness over `GaloisField 5 2` (`r = 5 ≡ 1 (mod 4)`): realizes the
`r ≡ 1 (mod 4)` MDS self-dual (`n = 14`, `n + 2 = 12`), MDS almost self-dual (`n + 1 = 11`),
`[14, 3]`-MDS self-orthogonal, maximal-length (`q + 1 = 26`), and non-canonical divisor-pair
reduction `(2, 4) ↦ (6, 4)` constructions on a single concrete field. -/
theorem nonvacuity_galoisField_5_sq :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : DecidableEq (GaloisField 5 2) := Classical.typeDecidableEq _
    (∃ C : LinearCode (GaloisField 5 2) (Fin 14), IsMDS C ∧ C.IsSelfDual) ∧
    (∃ C : LinearCode (GaloisField 5 2) (Fin 12), IsMDS C ∧ C.IsSelfDual) ∧
    (∃ C : LinearCode (GaloisField 5 2) (Fin 11), IsMDS C ∧ IsAlmostSelfDual C) ∧
    (∃ C : LinearCode (GaloisField 5 2) (Fin 14),
      IsMDS C ∧ C.IsSelfOrthogonal ∧ Module.finrank (GaloisField 5 2) C = 3) ∧
    (∃ C : LinearCode (GaloisField 5 2) (Fin 26), IsMDS C ∧ C.IsSelfDual) ∧
    ((2, 4) ∈ validDivisorPairs 5 ∧ 20 ∈ constructedLengths 5 2 4 ∧
      20 ∈ constructedLengths 5 6 4) := by
  intro _ _
  let _ : Fintype (GaloisField 5 2) := Fintype.ofFinite _
  have hF : Fintype.card (GaloisField 5 2) = 5 ^ 2 := card_galoisField 5 2 (by decide)
  have hSD14 : ∃ C : LinearCode (GaloisField 5 2) (Fin 14), IsMDS C ∧ C.IsSelfDual :=
    exists_isMDS_isSelfDual_fang_liu_luo_one (r := 5) (s := 2) (t := 1) hF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := main_result_two (F := GaloisField 5 2) (r := 5) (a := 6) (b := 4) (s := 1) (t := 1)
    hF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (Or.inl ⟨by decide, by decide, by decide⟩)
  have hSO : ∃ C : LinearCode (GaloisField 5 2) (Fin 14),
      IsMDS C ∧ C.IsSelfOrthogonal ∧ Module.finrank (GaloisField 5 2) C = 3 :=
    main_result_three (F := GaloisField 5 2) (r := 5) (a := 6) (b := 4) (s := 2) (t := 1) (k := 3)
      hF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl ⟨by decide, by decide⟩)
  have hmax : ∃ C : LinearCode (GaloisField 5 2) (Fin 26), IsMDS C ∧ C.IsSelfDual :=
    exists_isMDS_isSelfDual_card_add_one hF ⟨2, rfl⟩
  have hpair : (2, 4) ∈ validDivisorPairs 5 := by rw [mem_validDivisorPairs]; decide
  have hmem20 : 20 ∈ constructedLengths 5 2 4 := by
    rw [mem_constructedLengths]
    right
    rw [mem_constructedLengthsFamilyTwo]
    exact ⟨1, 1, by decide, by decide, by decide, by decide,
      Or.inl ⟨by decide, by decide⟩, by decide⟩
  have hsub := (constructedLengths_subset_canonical (r := 5) (by decide) (by decide) hpair).2 hmem20
  have hcan1 : Nat.gcd (Nat.gcd 2 4) (5 - 1) / 2 * (5 + 1) = 6 := by decide
  have hcan2 : Nat.gcd (Nat.gcd 2 4) (5 + 1) / 2 * (5 - 1) = 4 := by decide
  rw [hcan1, hcan2] at hsub
  exact ⟨hSD14, h2.1, h2.2, hSO, hmax, hpair, hmem20, hsub⟩

/-- Joint non-vacuity witness over `GaloisField 3 2` (`r = 3 ≡ 3 (mod 4)`): realizes the
`r ≡ 3 (mod 4)` MDS self-dual (`n = 6`, `n + 2 = 10 = 3 ^ 2 + 1`), MDS almost self-dual
(`n + 1 = 9`), and `[6, 2]`-MDS self-orthogonal constructions on a single concrete field. -/
theorem nonvacuity_galoisField_3_sq :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : DecidableEq (GaloisField 3 2) := Classical.typeDecidableEq _
    (∃ C : LinearCode (GaloisField 3 2) (Fin 6), IsMDS C ∧ C.IsSelfDual) ∧
    (∃ C : LinearCode (GaloisField 3 2) (Fin 10), IsMDS C ∧ C.IsSelfDual) ∧
    (∃ C : LinearCode (GaloisField 3 2) (Fin 9), IsMDS C ∧ IsAlmostSelfDual C) ∧
    (∃ C : LinearCode (GaloisField 3 2) (Fin 6),
      IsMDS C ∧ C.IsSelfOrthogonal ∧ Module.finrank (GaloisField 3 2) C = 2) := by
  intro _ _
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hF : Fintype.card (GaloisField 3 2) = 3 ^ 2 := card_galoisField 3 2 (by decide)
  have hSD6 : ∃ C : LinearCode (GaloisField 3 2) (Fin 6), IsMDS C ∧ C.IsSelfDual :=
    exists_isMDS_isSelfDual_fang_liu_luo_three (r := 3) (s := 1) (t := 1) hF
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := main_result_two (F := GaloisField 3 2) (r := 3) (a := 4) (b := 2) (s := 2) (t := 1)
    hF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide, by decide⟩)
  have hSO : ∃ C : LinearCode (GaloisField 3 2) (Fin 6),
      IsMDS C ∧ C.IsSelfOrthogonal ∧ Module.finrank (GaloisField 3 2) C = 2 :=
    main_result_three (F := GaloisField 3 2) (r := 3) (a := 4) (b := 2) (s := 1) (t := 1) (k := 2)
      hF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr ⟨by decide, by decide⟩)
  exact ⟨hSD6, h2.1, h2.2, hSO⟩

/-- Joint non-vacuity witness over `GaloisField 11 2` (`r = 11 ≡ 3 (mod 4)`): realizes
non-canonical valid divisor pairs `(6, 10)` (with even `k_a = 2`) and `(4, 2)` (with odd
`k_a = 3`), canonical odd-divisor pair `(60, 30)` (`u = 5, v = 3`), and the corresponding
self-dual codes of lengths `34`, `90`, and `6` via
`exists_isMDS_isSelfDual_of_mem_constructedLengths`. -/
theorem nonvacuity_galoisField_11_sq :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ : DecidableEq (GaloisField 11 2) := Classical.typeDecidableEq _
    ((6, 10) ∈ validDivisorPairs 11 ∧ 34 ∈ constructedLengths 11 6 10 ∧
      34 ∈ constructedLengths 11 12 10) ∧
    ((4, 2) ∈ validDivisorPairs 11 ∧ 90 ∈ constructedLengths 11 4 2 ∧
      90 ∈ constructedLengths 11 12 10) ∧
    ((60, 30) ∈ validDivisorPairs 11 ∧ (60, 30) ∈ canonicalDivisorPairs 11) ∧
    (∃ C₁ : LinearCode (GaloisField 11 2) (Fin 34), IsMDS C₁ ∧ C₁.IsSelfDual) ∧
    (∃ C₂ : LinearCode (GaloisField 11 2) (Fin 90), IsMDS C₂ ∧ C₂.IsSelfDual) ∧
    (∃ C₃ : LinearCode (GaloisField 11 2) (Fin 6), IsMDS C₃ ∧ C₃.IsSelfDual) := by
  intro _ _
  let _ : Fintype (GaloisField 11 2) := Fintype.ofFinite _
  have hF : Fintype.card (GaloisField 11 2) = 11 ^ 2 := card_galoisField 11 2 (by decide)
  have hp1 : (6, 10) ∈ validDivisorPairs 11 := by rw [mem_validDivisorPairs]; decide
  have hm34 : 34 ∈ constructedLengths 11 6 10 := by
    rw [mem_constructedLengths]
    right
    rw [mem_constructedLengthsFamilyTwo]
    exact ⟨1, 1, by decide, by decide, by decide, by decide,
      Or.inr ⟨by decide, by decide⟩, by decide⟩
  have hs34 := (constructedLengths_subset_canonical (r := 11) (by decide) (by decide) hp1).2 hm34
  have hc1a : Nat.gcd (Nat.gcd 6 10) (11 - 1) / 2 * (11 + 1) = 12 := by decide
  have hc1b : Nat.gcd (Nat.gcd 6 10) (11 + 1) / 2 * (11 - 1) = 10 := by decide
  rw [hc1a, hc1b] at hs34
  have hp2 : (4, 2) ∈ validDivisorPairs 11 := by rw [mem_validDivisorPairs]; decide
  have hm90 : 90 ∈ constructedLengths 11 4 2 := by
    rw [mem_constructedLengths]
    left
    rw [mem_constructedLengthsFamilyOne]
    exact ⟨1, 1, by decide, by decide, by decide, by decide,
      Or.inr ⟨by decide, by decide⟩, by decide⟩
  have hs90 := (constructedLengths_subset_canonical (r := 11) (by decide) (by decide) hp2).2 hm90
  have hc2a : Nat.gcd (Nat.gcd 4 2) (11 - 1) / 2 * (11 + 1) = 12 := by decide
  have hc2b : Nat.gcd (Nat.gcd 4 2) (11 + 1) / 2 * (11 - 1) = 10 := by decide
  rw [hc2a, hc2b] at hs90
  have hp3 : (60, 30) ∈ validDivisorPairs 11 := by rw [mem_validDivisorPairs]; decide
  have hcan3 : (60, 30) ∈ canonicalDivisorPairs 11 := by
    rw [mem_canonicalDivisorPairs]
    exact ⟨5, 3, by decide, by decide, by decide, by decide, by decide⟩
  have hm6 : 6 ∈ constructedLengths 11 60 30 := by
    rw [mem_constructedLengths]
    left
    rw [mem_constructedLengthsFamilyOne]
    exact ⟨1, 1, by decide, by decide, by decide, by decide,
      Or.inr ⟨by decide, by decide⟩, by decide⟩
  exact ⟨⟨hp1, hm34, hs34⟩, ⟨hp2, hm90, hs90⟩, ⟨hp3, hcan3⟩,
    exists_isMDS_isSelfDual_of_mem_constructedLengths hF hp1 hm34,
    exists_isMDS_isSelfDual_of_mem_constructedLengths hF hp2 hm90,
    exists_isMDS_isSelfDual_of_mem_constructedLengths hF hp3 hm6⟩

end Papers.arxiv_2103_11665
