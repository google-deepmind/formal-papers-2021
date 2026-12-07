module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ziteng Huang, Weijun Fang, Fang-Wei Fu, "New constructions of MDS self-dual and self-orthogonal
codes via GRS codes", arXiv:2103.11665 (v2), https://arxiv.org/abs/2103.11665. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11665.NodalCharacters
public import Papers.arxiv_2103_11665.DivisorReduction

import TauCeti.InformationTheory.Coding.Duality

/-!
# Main MDS Self-Dual, Self-Orthogonal, and Almost Self-Dual Code Constructions

This module formalizes the main theorems, headline results, and special-case remarks of
Ziteng Huang, Weijun Fang, and Fang-Wei Fu, *"New constructions of MDS self-dual and
self-orthogonal codes via GRS codes"* (`arXiv:2103.11665v2`, Sections 1, 3, 4, and 5) inside
`namespace Papers.arxiv_2103_11665`:

* **Theorem 1(i)–(ii)** (`exists_isMDS_isSelfDual_of_mod_four_eq_one_even`,
  `exists_isMDS_isSelfDual_add_two_of_mod_four_eq_one_odd`): two families of `q`-ary MDS Euclidean
  self-dual codes of lengths `n` and `n + 2` for `q = r ^ 2` with `r ≡ 1 (mod 4)`.
* **Theorem 2(i)–(ii)** (`exists_isMDS_isSelfDual_of_mod_four_eq_three_odd`,
  `exists_isMDS_isSelfDual_add_two_of_mod_four_eq_three_even`): two families of `q`-ary MDS
  Euclidean self-dual codes of lengths `n` and `n + 2` for `q = r ^ 2` with `r ≡ 3 (mod 4)`.
* **Bridge from `DivisorReduction`** (`exists_isMDS_isSelfDual_of_mem_constructedLengths`): any
  length `n ∈ constructedLengths r a b` for `(a, b) ∈ validDivisorPairs r` realizes a `q`-ary MDS
  Euclidean self-dual code of length `n`.
* **Remarks 1 and 2** (`exists_isMDS_isSelfDual_fang_liu_luo_one`,
  `exists_isMDS_isSelfDual_fang_liu_luo_three`, `exists_isMDS_isSelfDual_card_add_one`):
  specialization `(a, b) = (r + 1, r - 1)` recovering Fang–Liu–Luo [16, Theorem 1] and maximal
  length `q + 1`.
* **Theorem 3(i)–(ii)** (`exists_isMDS_isSelfOrthogonal_of_mod_four_eq_one`,
  `exists_isMDS_isSelfOrthogonal_of_mod_four_eq_three`): two families of `q`-ary `[n, k]`-MDS
  Euclidean self-orthogonal codes for `1 ≤ k ≤ n / 2 - 1`.
* **Theorem 4(i)–(ii)** (`exists_isMDS_isAlmostSelfDual_of_mod_four_eq_one_odd`,
  `exists_isMDS_isAlmostSelfDual_of_mod_four_eq_three_even`): two families of `q`-ary MDS
  Euclidean almost self-dual codes of length `n + 1`.
* **Section 1 Summary Items (1), (2), (3)** (`main_result_one`, `main_result_two`,
  `main_result_three`): unified statements of the three headline results from Section 1.

## Source correspondence

* `New-constr-of-MDS-self-dual.tex` (`arXiv:2103.11665v2`):
  * Sec. 1, items (1)–(3) (p. 2): `main_result_one`, `main_result_two`, `main_result_three`.
  * Sec. 3, Theorem 1(i)–(ii): `exists_isMDS_isSelfDual_of_mod_four_eq_one_even`,
    `exists_isMDS_isSelfDual_add_two_of_mod_four_eq_one_odd`.
  * Sec. 3, Theorem 2(i)–(ii): `exists_isMDS_isSelfDual_of_mod_four_eq_three_odd`,
    `exists_isMDS_isSelfDual_add_two_of_mod_four_eq_three_even`.
  * Sec. 4, Remark 1: `exists_isMDS_isSelfDual_fang_liu_luo_one`,
    `exists_isMDS_isSelfDual_fang_liu_luo_three`.
  * Sec. 4, Remark 2: `exists_isMDS_isSelfDual_card_add_one`.
  * Sec. 5, Theorem 3(i)–(ii): `exists_isMDS_isSelfOrthogonal_of_mod_four_eq_one`,
    `exists_isMDS_isSelfOrthogonal_of_mod_four_eq_three`.
  * Sec. 5, Theorem 4(i)–(ii): `exists_isMDS_isAlmostSelfDual_of_mod_four_eq_one_odd`,
    `exists_isMDS_isAlmostSelfDual_of_mod_four_eq_three_even`.

## Formalization Notes

None (see `ExamplesAndErrata.lean` and `README.md#formalization-notes` for Example 2).
-/

public section

noncomputable section

open TauCeti

namespace Papers.arxiv_2103_11665

/-! ### 1. Four Families of MDS Self-Dual Codes -/

section SelfDualConstructions

variable {F : Type*} [Field F] [DecidableEq F]

private lemma isMDS_and_isSelfDual_reindex_finCongr {n m : ℕ}
    {C : LinearCode F (Fin n)} (hMDS : IsMDS C) (hSD : C.IsSelfDual) (h : n = m) :
    IsMDS (reindex C (finCongr h).symm) ∧ (reindex C (finCongr h).symm).IsSelfDual := by
  refine ⟨(isMDS_reindex_iff C _).mpr hMDS, ?_⟩
  rw [Submodule.isSelfDual_iff] at hSD ⊢
  rw [euclideanDual_reindex, ← hSD]

private lemma isMDS_isSelfOrthogonal_finrank_reindex_finCongr {n m k : ℕ}
    {C : LinearCode F (Fin n)} (hMDS : IsMDS C) (hSO : C.IsSelfOrthogonal)
    (hdim : Module.finrank F C = k) (h : n = m) :
    IsMDS (reindex C (finCongr h).symm) ∧ (reindex C (finCongr h).symm).IsSelfOrthogonal ∧
      Module.finrank F (reindex C (finCongr h).symm) = k :=
  ⟨(isMDS_reindex_iff C _).mpr hMDS, (isSelfOrthogonal_reindex_iff C _).mpr hSO,
    by rw [finrank_reindex, hdim]⟩

private lemma isMDS_and_isAlmostSelfDual_reindex_finCongr {n m : ℕ}
    {C : LinearCode F (Fin n)} (hMDS : IsMDS C) (hASD : IsAlmostSelfDual C) (h : n = m) :
    IsMDS (reindex C (finCongr h).symm) ∧ IsAlmostSelfDual (reindex C (finCongr h).symm) :=
  ⟨(isMDS_reindex_iff C _).mpr hMDS, (isAlmostSelfDual_reindex_iff C _).mpr hASD⟩

variable [Fintype F]

private lemma card_evalSetS_of_bounds {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1) (ha4 : a % 4 = 2) (hb_even : Even b)
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b) :
    (evalSetS θ a b s t).card = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) ∧
      (evalSetS θ a b s t).Nonempty := by
  have hcard := card_evalSetS hF hr hθ ha hb ha4 hb_even hs ht
  have hsq_pos : 0 < r ^ 2 - 1 := by
    have : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  have ha_pos : 0 < (r ^ 2 - 1) / a :=
    Nat.div_pos (Nat.le_of_dvd hsq_pos ha) (Nat.pos_of_dvd_of_pos ha hsq_pos)
  have hb_pos : 0 < (r ^ 2 - 1) / b :=
    Nat.div_pos (Nat.le_of_dvd hsq_pos hb) (Nat.pos_of_dvd_of_pos hb hsq_pos)
  have hpos : 0 < (evalSetS θ a b s t).card := by
    rw [hcard]
    exact add_pos (Nat.mul_pos hs1 ha_pos) (Nat.mul_pos ht1 hb_pos)
  exact ⟨hcard, Finset.card_pos.mp hpos⟩

private lemma card_evalSetT_of_bounds {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) {θ : Fˣ}
    (hθ : orderOf θ = Fintype.card F - 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1) (ha_even : Even a) (hb4 : b % 4 = 2)
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b) :
    (evalSetT θ a b s t).card = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) ∧
      (evalSetT θ a b s t).Nonempty := by
  have hcard := card_evalSetT hF hr hθ ha hb ha_even hb4 hs ht
  have hsq_pos : 0 < r ^ 2 - 1 := by
    have : 2 ≤ Fintype.card F := Fintype.one_lt_card
    omega
  have ha_pos : 0 < (r ^ 2 - 1) / a :=
    Nat.div_pos (Nat.le_of_dvd hsq_pos ha) (Nat.pos_of_dvd_of_pos ha hsq_pos)
  have hb_pos : 0 < (r ^ 2 - 1) / b :=
    Nat.div_pos (Nat.le_of_dvd hsq_pos hb) (Nat.pos_of_dvd_of_pos hb hsq_pos)
  have hpos : 0 < (evalSetT θ a b s t).card := by
    rw [hcard]
    exact add_pos (Nat.mul_pos hs1 ha_pos) (Nat.mul_pos ht1 hb_pos)
  exact ⟨hcard, Finset.card_pos.mp hpos⟩

/-- First MDS self-dual family for `r ≡ 1 (mod 4)` (`Even s`): for `q = r ^ 2` with
`r % 4 = 1`, divisors `a, b ∣ q - 1` satisfying `a % 4 = 2`, `Even b`, `2 * a ∣ b * (r + 1)`,
`2 * b ∣ a * (r - 1)`, and `1 ≤ s ≤ a / gcd(a, b)`, `1 ≤ t ≤ b / gcd(a, b)` with `Even s`, there
exists a `q`-ary MDS Euclidean self-dual code of length
`s * ((q - 1) / a) + t * ((q - 1) / b)`. -/
theorem exists_isMDS_isSelfDual_of_mod_four_eq_one_even {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr4 : r % 4 = 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha4 : a % 4 = 2) (hb_even : Even b)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (hs_even : Even s) :
    ∃ C : LinearCode F (Fin (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b))),
      IsMDS C ∧ C.IsSelfDual := by
  have hr : Odd r := ⟨r / 2, by omega⟩
  obtain ⟨θ, hθ⟩ := exists_primitive_unit_of_finite (F := F)
  let S := evalSetS θ a b s t
  obtain ⟨hcard, hne⟩ := card_evalSetS_of_bounds hF hr hθ ha hb ha4 hb_even hs1 hs ht1 ht
  have heven : Even S.card := even_card_evalSetS hF hr hθ hr4 ha hb ha4 hb_even h2b hs ht
  have hconst : ∃ c : ℤ, ∀ x ∈ S, quadraticChar F (nodalDeriv S x) = c :=
    ⟨-1, fun _ hx ↦
      quadraticChar_nodalDeriv_evalSetS_of_even hF hr hθ hr4 ha hb ha4 hb_even h2a h2b hs1 hs ht
        hs_even hx⟩
  obtain ⟨C, hMDS, hSD⟩ := exists_isMDS_isSelfDual_of_finset_even_quadraticChar_eq hne heven hconst
  exact ⟨reindex C (finCongr hcard).symm, isMDS_and_isSelfDual_reindex_finCongr hMDS hSD hcard⟩

/-- Second MDS self-dual family for `r ≡ 1 (mod 4)` (`Odd s`): under the same divisor and range
hypotheses, if `Odd s`, there exists a `q`-ary MDS Euclidean self-dual code of length
`s * ((q - 1) / a) + t * ((q - 1) / b) + 2`. -/
theorem exists_isMDS_isSelfDual_add_two_of_mod_four_eq_one_odd {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr4 : r % 4 = 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha4 : a % 4 = 2) (hb_even : Even b)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (hs_odd : Odd s) :
    ∃ C : LinearCode F (Fin (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 2)),
      IsMDS C ∧ C.IsSelfDual := by
  have hr : Odd r := ⟨r / 2, by omega⟩
  obtain ⟨θ, hθ⟩ := exists_primitive_unit_of_finite (F := F)
  let S := evalSetS θ a b s t
  have hle : S.card ≤ Fintype.card F - 1 := card_evalSetS_le θ a b s t
  have heven : Even S.card := even_card_evalSetS hF hr hθ hr4 ha hb ha4 hb_even h2b hs ht
  have h1 : ∀ x ∈ S, quadraticChar F (-x * nodalDeriv S x) = 1 := by
    intro x hx
    rw [neg_mul, neg_eq_neg_one_mul, map_mul, quadraticChar_neg_one_of_card_sq hF hr, one_mul]
    exact quadraticChar_mul_nodalDeriv_evalSetS_of_odd hF hr hθ hr4 ha hb ha4 hb_even h2a h2b hs ht
      hs_odd hx
  have h2 : quadraticChar F (-(∏ x ∈ S, x)) = 1 :=
    quadraticChar_neg_prod_evalSetS hF hr hθ ha hb ha4 hb_even
      (two_mul_dvd_sq_sub_one_of_mod_four_eq_two hr ha ha4).2
      (two_mul_b_dvd_sq_sub_one_of_mod_four_eq_one hr4 ha4 hb h2b).2 hs ht
  obtain ⟨C, hMDS, hSD⟩ :=
    exists_isMDS_isSelfDual_of_finset_quadraticChar_nodalDeriv hle heven h1 h2
  have hcard : S.card + 2 = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 2 := by
    rw [(card_evalSetS_of_bounds hF hr hθ ha hb ha4 hb_even hs1 hs ht1 ht).1]
  exact ⟨reindex C (finCongr hcard).symm, isMDS_and_isSelfDual_reindex_finCongr hMDS hSD hcard⟩

/-- First MDS self-dual family for `r ≡ 3 (mod 4)` (`Odd (((r + 1) * b / (2 * a)) * s ^ 2)`):
for `q = r ^ 2` with `r % 4 = 3`, even divisors `a, b ∣ q - 1` satisfying `b % 4 = 2`,
`2 * a ∣ b * (r + 1)`, `2 * b ∣ a * (r - 1)`, and `1 ≤ s ≤ a / gcd(a, b)`,
`1 ≤ t ≤ b / gcd(a, b)` with `Odd (((r + 1) * b / (2 * a)) * s ^ 2)`, there exists a `q`-ary MDS
Euclidean self-dual code of length `s * ((q - 1) / a) + t * ((q - 1) / b)`. -/
theorem exists_isMDS_isSelfDual_of_mod_four_eq_three_odd {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr4 : r % 4 = 3)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (hodd : Odd (((r + 1) * b / (2 * a)) * s ^ 2)) :
    ∃ C : LinearCode F (Fin (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b))),
      IsMDS C ∧ C.IsSelfDual := by
  have hr : Odd r := ⟨r / 2, by omega⟩
  obtain ⟨θ, hθ⟩ := exists_primitive_unit_of_finite (F := F)
  let T := evalSetT θ a b s t
  obtain ⟨hcard, hne⟩ := card_evalSetT_of_bounds hF hr hθ ha hb ha_even hb4 hs1 hs ht1 ht
  have heven : Even T.card := even_card_evalSetT hF hr hθ hr4 ha hb ha_even hb4 h2a hs ht
  have hconst : ∃ c : ℤ, ∀ x ∈ T, quadraticChar F (nodalDeriv T x) = c :=
    ⟨-1, fun _ hx ↦
      quadraticChar_nodalDeriv_evalSetT_of_odd hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht hodd hx⟩
  obtain ⟨C, hMDS, hSD⟩ := exists_isMDS_isSelfDual_of_finset_even_quadraticChar_eq hne heven hconst
  exact ⟨reindex C (finCongr hcard).symm, isMDS_and_isSelfDual_reindex_finCongr hMDS hSD hcard⟩

/-- Second MDS self-dual family for `r ≡ 3 (mod 4)` (`Even (((r + 1) * b / (2 * a)) * s ^ 2)`):
under the same divisor and range hypotheses, if `Even (((r + 1) * b / (2 * a)) * s ^ 2)`, there
exists a `q`-ary MDS Euclidean self-dual code of length
`s * ((q - 1) / a) + t * ((q - 1) / b) + 2`. -/
theorem exists_isMDS_isSelfDual_add_two_of_mod_four_eq_three_even {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr4 : r % 4 = 3)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (heven_param : Even (((r + 1) * b / (2 * a)) * s ^ 2)) :
    ∃ C : LinearCode F (Fin (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 2)),
      IsMDS C ∧ C.IsSelfDual := by
  have hr : Odd r := ⟨r / 2, by omega⟩
  obtain ⟨θ, hθ⟩ := exists_primitive_unit_of_finite (F := F)
  let T := evalSetT θ a b s t
  have hle : T.card ≤ Fintype.card F - 1 := card_evalSetT_le θ a b s t
  have heven : Even T.card := even_card_evalSetT hF hr hθ hr4 ha hb ha_even hb4 h2a hs ht
  have h1 : ∀ x ∈ T, quadraticChar F (-x * nodalDeriv T x) = 1 := by
    intro x hx
    rw [neg_mul, neg_eq_neg_one_mul, map_mul, quadraticChar_neg_one_of_card_sq hF hr, one_mul]
    exact quadraticChar_mul_nodalDeriv_evalSetT_of_even hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht
      heven_param hx
  have h2 : quadraticChar F (-(∏ x ∈ T, x)) = 1 :=
    quadraticChar_neg_prod_evalSetT hF hr hθ ha hb ha_even hb4
      (two_mul_a_dvd_sq_sub_one_of_mod_four_eq_three hr4 hb4 ha h2a).2
      (two_mul_dvd_sq_sub_one_of_mod_four_eq_two hr hb hb4).2 hs ht
  obtain ⟨C, hMDS, hSD⟩ :=
    exists_isMDS_isSelfDual_of_finset_quadraticChar_nodalDeriv hle heven h1 h2
  have hcard : T.card + 2 = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 2 := by
    rw [(card_evalSetT_of_bounds hF hr hθ ha hb ha_even hb4 hs1 hs ht1 ht).1]
  exact ⟨reindex C (finCongr hcard).symm, isMDS_and_isSelfDual_reindex_finCongr hMDS hSD hcard⟩

/-- Bridge from divisor-pair length sets to code existence: every `n ∈ constructedLengths r a b`
for `(a, b) ∈ validDivisorPairs r` realizes an MDS Euclidean self-dual code of length `n` over
`F`. -/
theorem exists_isMDS_isSelfDual_of_mem_constructedLengths {r a b n : ℕ}
    (hF : Fintype.card F = r ^ 2) (hab : (a, b) ∈ validDivisorPairs r)
    (hn : n ∈ constructedLengths r a b) :
    ∃ C : LinearCode F (Fin n), IsMDS C ∧ C.IsSelfDual := by
  rw [mem_validDivisorPairs] at hab
  rcases hab with ⟨ha, hb, ha_even, hb_even, hmod, h2a, h2b⟩
  rw [mem_constructedLengths] at hn
  rcases hn with hn1 | hn2
  · rw [mem_constructedLengthsFamilyOne] at hn1
    obtain ⟨s, t, hs1, hs, ht1, ht, hcond, rfl⟩ := hn1
    rcases hmod with ⟨hr4, ha4⟩ | ⟨hr4, hb4⟩
    · rcases hcond with ⟨_, hs_ev⟩ | ⟨hr4', _⟩
      · exact exists_isMDS_isSelfDual_of_mod_four_eq_one_even hF hr4 ha hb ha4 hb_even h2a h2b
          hs1 hs ht1 ht hs_ev
      · omega
    · rcases hcond with ⟨hr4', _⟩ | ⟨_, hodd⟩
      · omega
      · exact exists_isMDS_isSelfDual_of_mod_four_eq_three_odd hF hr4 ha hb ha_even hb4 h2a h2b
          hs1 hs ht1 ht hodd
  · rw [mem_constructedLengthsFamilyTwo] at hn2
    obtain ⟨s, t, hs1, hs, ht1, ht, hcond, rfl⟩ := hn2
    rcases hmod with ⟨hr4, ha4⟩ | ⟨hr4, hb4⟩
    · rcases hcond with ⟨_, hs_od⟩ | ⟨hr4', _⟩
      · exact exists_isMDS_isSelfDual_add_two_of_mod_four_eq_one_odd hF hr4 ha hb ha4 hb_even h2a
          h2b hs1 hs ht1 ht hs_od
      · omega
    · rcases hcond with ⟨hr4', _⟩ | ⟨_, hev⟩
      · omega
      · exact exists_isMDS_isSelfDual_add_two_of_mod_four_eq_three_even hF hr4 ha hb ha_even hb4
          h2a h2b hs1 hs ht1 ht hev

/-! ### 2. MDS Self-Orthogonal and Almost Self-Dual Code Families -/

/-- First MDS self-orthogonal family (`r ≡ 1 (mod 4)`): for `q = r ^ 2` with `r % 4 = 1`,
divisors `a, b ∣ q - 1` satisfying `a % 4 = 2`, `Even b`, `2 * a ∣ b * (r + 1)`,
`2 * b ∣ a * (r - 1)`, `1 ≤ s ≤ a / gcd(a, b)`, `1 ≤ t ≤ b / gcd(a, b)`, and
`1 ≤ k ≤ (s * ((q - 1) / a) + t * ((q - 1) / b)) / 2 - 1`, there exists a `q`-ary `[n, k]`-MDS
Euclidean self-orthogonal code. -/
theorem exists_isMDS_isSelfOrthogonal_of_mod_four_eq_one {r a b s t k : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr4 : r % 4 = 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha4 : a % 4 = 2) (hb_even : Even b)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (hk1 : 1 ≤ k) (hk : k ≤ (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b)) / 2 - 1) :
    ∃ C : LinearCode F (Fin (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b))),
      IsMDS C ∧ C.IsSelfOrthogonal ∧ Module.finrank F C = k := by
  have hr : Odd r := ⟨r / 2, by omega⟩
  obtain ⟨θ, hθ⟩ := exists_primitive_unit_of_finite (F := F)
  let S := evalSetS θ a b s t
  have hcard : S.card = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) :=
    (card_evalSetS_of_bounds hF hr hθ ha hb ha4 hb_even hs1 hs ht1 ht).1
  have heven : Even S.card := even_card_evalSetS hF hr hθ hr4 ha hb ha4 hb_even h2b hs ht
  have hk_le : k ≤ S.card / 2 := by rw [hcard]; omega
  have hk_add : 2 * k + 1 ≤ S.card := by
    rcases heven with ⟨m, hm⟩
    rw [← hcard] at hk
    omega
  rcases Nat.even_or_odd s with hs_even | hs_odd
  · let γ : F := ((θ ^ (a / 2) : Fˣ) : F)
    have hγ0 : γ ≠ 0 := (θ ^ (a / 2)).ne_zero
    have hγ_char : quadraticChar F γ = -1 := by
      have ha_half : Odd (a / 2) := ⟨a / 4, by omega⟩
      dsimp only [γ]
      rw [Units.val_pow_eq_pow_val, quadraticChar_unit_pow_generator hF hr hθ,
        Odd.neg_one_pow ha_half]
    have hsq : ∀ x ∈ S, quadraticChar F (γ * nodalDeriv S x) = 1 := by
      intro x hx
      rw [map_mul, hγ_char,
        quadraticChar_nodalDeriv_evalSetS_of_even hF hr hθ hr4 ha hb ha4 hb_even h2a h2b hs1 hs ht
          hs_even hx]
      norm_num
    obtain ⟨C, hMDS, hSO, hdim⟩ :=
      exists_isMDS_isSelfOrthogonal_of_finset_const hk1 hk_le hγ0 hsq
    exact ⟨reindex C (finCongr hcard).symm,
      isMDS_isSelfOrthogonal_finrank_reindex_finCongr hMDS hSO hdim hcard⟩
  · have hsq : ∀ x ∈ S, quadraticChar F (x * nodalDeriv S x) = 1 :=
      fun _ hx ↦
        quadraticChar_mul_nodalDeriv_evalSetS_of_odd hF hr hθ hr4 ha hb ha4 hb_even h2a h2b hs ht
          hs_odd hx
    obtain ⟨C, hMDS, hSO, hdim⟩ :=
      exists_isMDS_isSelfOrthogonal_of_finset_mul_self hk1 hk_add hsq
    exact ⟨reindex C (finCongr hcard).symm,
      isMDS_isSelfOrthogonal_finrank_reindex_finCongr hMDS hSO hdim hcard⟩

/-- Second MDS self-orthogonal family (`r ≡ 3 (mod 4)`): for `q = r ^ 2` with `r % 4 = 3`,
even divisors `a, b ∣ q - 1` satisfying `b % 4 = 2`, `2 * a ∣ b * (r + 1)`, `2 * b ∣ a * (r - 1)`,
`1 ≤ s ≤ a / gcd(a, b)`, `1 ≤ t ≤ b / gcd(a, b)`, and
`1 ≤ k ≤ (s * ((q - 1) / a) + t * ((q - 1) / b)) / 2 - 1`, there exists a `q`-ary `[n, k]`-MDS
Euclidean self-orthogonal code. -/
theorem exists_isMDS_isSelfOrthogonal_of_mod_four_eq_three {r a b s t k : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr4 : r % 4 = 3)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (hk1 : 1 ≤ k) (hk : k ≤ (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b)) / 2 - 1) :
    ∃ C : LinearCode F (Fin (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b))),
      IsMDS C ∧ C.IsSelfOrthogonal ∧ Module.finrank F C = k := by
  have hr : Odd r := ⟨r / 2, by omega⟩
  obtain ⟨θ, hθ⟩ := exists_primitive_unit_of_finite (F := F)
  let T := evalSetT θ a b s t
  have hcard : T.card = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) :=
    (card_evalSetT_of_bounds hF hr hθ ha hb ha_even hb4 hs1 hs ht1 ht).1
  have heven : Even T.card := even_card_evalSetT hF hr hθ hr4 ha hb ha_even hb4 h2a hs ht
  have hk_le : k ≤ T.card / 2 := by rw [hcard]; omega
  have hk_add : 2 * k + 1 ≤ T.card := by
    rcases heven with ⟨m, hm⟩
    rw [← hcard] at hk
    omega
  rcases Nat.even_or_odd (((r + 1) * b / (2 * a)) * s ^ 2) with heven_param | hodd_param
  · have hsq : ∀ x ∈ T, quadraticChar F (x * nodalDeriv T x) = 1 :=
      fun _ hx ↦
        quadraticChar_mul_nodalDeriv_evalSetT_of_even hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht
          heven_param hx
    obtain ⟨C, hMDS, hSO, hdim⟩ :=
      exists_isMDS_isSelfOrthogonal_of_finset_mul_self hk1 hk_add hsq
    exact ⟨reindex C (finCongr hcard).symm,
      isMDS_isSelfOrthogonal_finrank_reindex_finCongr hMDS hSO hdim hcard⟩
  · let ξ : F := ((θ ^ (b / 2) : Fˣ) : F)
    have hξ0 : ξ ≠ 0 := (θ ^ (b / 2)).ne_zero
    have hξ_char : quadraticChar F ξ = -1 := by
      have hb_half : Odd (b / 2) := ⟨b / 4, by omega⟩
      dsimp only [ξ]
      rw [Units.val_pow_eq_pow_val, quadraticChar_unit_pow_generator hF hr hθ,
        Odd.neg_one_pow hb_half]
    have hsq : ∀ x ∈ T, quadraticChar F (ξ * nodalDeriv T x) = 1 := by
      intro x hx
      rw [map_mul, hξ_char,
        quadraticChar_nodalDeriv_evalSetT_of_odd hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht
          hodd_param hx]
      norm_num
    obtain ⟨C, hMDS, hSO, hdim⟩ :=
      exists_isMDS_isSelfOrthogonal_of_finset_const hk1 hk_le hξ0 hsq
    exact ⟨reindex C (finCongr hcard).symm,
      isMDS_isSelfOrthogonal_finrank_reindex_finCongr hMDS hSO hdim hcard⟩

/-- First MDS almost self-dual family (`r ≡ 1 (mod 4)`, `Odd s`): for `q = r ^ 2` with
`r % 4 = 1`, divisors `a, b ∣ q - 1` satisfying `a % 4 = 2`, `Even b`, `2 * a ∣ b * (r + 1)`,
`2 * b ∣ a * (r - 1)`, and `1 ≤ s ≤ a / gcd(a, b)`, `1 ≤ t ≤ b / gcd(a, b)` with `Odd s`, there
exists a `q`-ary MDS Euclidean almost self-dual code of length
`s * ((q - 1) / a) + t * ((q - 1) / b) + 1`. -/
theorem exists_isMDS_isAlmostSelfDual_of_mod_four_eq_one_odd {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr4 : r % 4 = 1)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha4 : a % 4 = 2) (hb_even : Even b)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (hs_odd : Odd s) :
    ∃ C : LinearCode F (Fin (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 1)),
      IsMDS C ∧ IsAlmostSelfDual C := by
  have hr : Odd r := ⟨r / 2, by omega⟩
  obtain ⟨θ, hθ⟩ := exists_primitive_unit_of_finite (F := F)
  let S := evalSetS θ a b s t
  obtain ⟨hcard0, hne⟩ := card_evalSetS_of_bounds hF hr hθ ha hb ha4 hb_even hs1 hs ht1 ht
  have heven : Even S.card := even_card_evalSetS hF hr hθ hr4 ha hb ha4 hb_even h2b hs ht
  have hsq : ∀ x ∈ S, quadraticChar F (-x * nodalDeriv S x) = 1 := by
    intro x hx
    rw [neg_mul, neg_eq_neg_one_mul, map_mul, quadraticChar_neg_one_of_card_sq hF hr, one_mul]
    exact quadraticChar_mul_nodalDeriv_evalSetS_of_odd hF hr hθ hr4 ha hb ha4 hb_even h2a h2b hs ht
      hs_odd hx
  obtain ⟨C, hMDS, hASD⟩ := exists_isMDS_isAlmostSelfDual_of_finset_even hne heven hsq
  have hcard : S.card + 1 = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 1 := by
    rw [hcard0]
  exact ⟨reindex C (finCongr hcard).symm,
    isMDS_and_isAlmostSelfDual_reindex_finCongr hMDS hASD hcard⟩

/-- Second MDS almost self-dual family (`r ≡ 3 (mod 4)`, `Even (((r + 1) * b / (2 * a)) * s ^ 2)`):
for `q = r ^ 2` with `r % 4 = 3`, even divisors `a, b ∣ q - 1` satisfying `b % 4 = 2`,
`2 * a ∣ b * (r + 1)`, `2 * b ∣ a * (r - 1)`, and `1 ≤ s ≤ a / gcd(a, b)`,
`1 ≤ t ≤ b / gcd(a, b)` with `Even (((r + 1) * b / (2 * a)) * s ^ 2)`, there exists a `q`-ary MDS
Euclidean almost self-dual code of length `s * ((q - 1) / a) + t * ((q - 1) / b) + 1`. -/
theorem exists_isMDS_isAlmostSelfDual_of_mod_four_eq_three_even {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr4 : r % 4 = 3)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1)
    (ha_even : Even a) (hb4 : b % 4 = 2)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (heven_param : Even (((r + 1) * b / (2 * a)) * s ^ 2)) :
    ∃ C : LinearCode F (Fin (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 1)),
      IsMDS C ∧ IsAlmostSelfDual C := by
  have hr : Odd r := ⟨r / 2, by omega⟩
  obtain ⟨θ, hθ⟩ := exists_primitive_unit_of_finite (F := F)
  let T := evalSetT θ a b s t
  obtain ⟨hcard0, hne⟩ := card_evalSetT_of_bounds hF hr hθ ha hb ha_even hb4 hs1 hs ht1 ht
  have heven : Even T.card := even_card_evalSetT hF hr hθ hr4 ha hb ha_even hb4 h2a hs ht
  have hsq : ∀ x ∈ T, quadraticChar F (-x * nodalDeriv T x) = 1 := by
    intro x hx
    rw [neg_mul, neg_eq_neg_one_mul, map_mul, quadraticChar_neg_one_of_card_sq hF hr, one_mul]
    exact quadraticChar_mul_nodalDeriv_evalSetT_of_even hF hr hθ hr4 ha hb ha_even hb4 h2a h2b hs ht
      heven_param hx
  obtain ⟨C, hMDS, hASD⟩ := exists_isMDS_isAlmostSelfDual_of_finset_even hne heven hsq
  have hcard : T.card + 1 = s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 1 := by
    rw [hcard0]
  exact ⟨reindex C (finCongr hcard).symm,
    isMDS_and_isAlmostSelfDual_reindex_finCongr hMDS hASD hcard⟩

/-! ### 3. Summary of Main Constructions -/

/-- Headline length-`n` MDS Euclidean self-dual construction: under the standing divisor and range
hypotheses on `(r, a, b, s, t)`, if either `r % 4 = 1 ∧ a % 4 = 2 ∧ Even s` or
`r % 4 = 3 ∧ b % 4 = 2 ∧ Odd (((r + 1) * b / (2 * a)) * s ^ 2)`, then there exists a `q`-ary MDS
Euclidean self-dual code of length `s * ((q - 1) / a) + t * ((q - 1) / b)`. -/
theorem main_result_one {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1) (ha_even : Even a) (hb_even : Even b)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (hcond : (r % 4 = 1 ∧ a % 4 = 2 ∧ Even s) ∨
      (r % 4 = 3 ∧ b % 4 = 2 ∧ Odd (((r + 1) * b / (2 * a)) * s ^ 2))) :
    ∃ C : LinearCode F (Fin (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b))),
      IsMDS C ∧ C.IsSelfDual := by
  rcases hcond with ⟨hr4, ha4, hs_even⟩ | ⟨hr4, hb4, hodd⟩
  · exact exists_isMDS_isSelfDual_of_mod_four_eq_one_even hF hr4 ha hb ha4 hb_even h2a h2b hs1 hs
      ht1 ht hs_even
  · exact exists_isMDS_isSelfDual_of_mod_four_eq_three_odd hF hr4 ha hb ha_even hb4 h2a h2b hs1 hs
      ht1 ht hodd

/-- Headline length-`(n + 2)` MDS self-dual and length-`(n + 1)` MDS almost self-dual
constructions: under the standing divisor and range hypotheses on `(r, a, b, s, t)`, if either
`r % 4 = 1 ∧ a % 4 = 2 ∧ Odd s` or
`r % 4 = 3 ∧ b % 4 = 2 ∧ Even (((r + 1) * b / (2 * a)) * s ^ 2)`, then there exist both a `q`-ary
MDS Euclidean self-dual code of length `n + 2` and a `q`-ary MDS Euclidean almost self-dual code
of length `n + 1`. -/
theorem main_result_two {r a b s t : ℕ}
    (hF : Fintype.card F = r ^ 2)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1) (ha_even : Even a) (hb_even : Even b)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (hcond : (r % 4 = 1 ∧ a % 4 = 2 ∧ Odd s) ∨
      (r % 4 = 3 ∧ b % 4 = 2 ∧ Even (((r + 1) * b / (2 * a)) * s ^ 2))) :
    (∃ C₁ : LinearCode F (Fin (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 2)),
      IsMDS C₁ ∧ C₁.IsSelfDual) ∧
    (∃ C₂ : LinearCode F (Fin (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b) + 1)),
      IsMDS C₂ ∧ IsAlmostSelfDual C₂) := by
  rcases hcond with ⟨hr4, ha4, hs_odd⟩ | ⟨hr4, hb4, heven⟩
  · exact ⟨exists_isMDS_isSelfDual_add_two_of_mod_four_eq_one_odd hF hr4 ha hb ha4 hb_even h2a h2b
      hs1 hs ht1 ht hs_odd,
      exists_isMDS_isAlmostSelfDual_of_mod_four_eq_one_odd hF hr4 ha hb ha4 hb_even h2a h2b hs1 hs
      ht1 ht hs_odd⟩
  · exact ⟨exists_isMDS_isSelfDual_add_two_of_mod_four_eq_three_even hF hr4 ha hb ha_even hb4 h2a
      h2b hs1 hs ht1 ht heven,
      exists_isMDS_isAlmostSelfDual_of_mod_four_eq_three_even hF hr4 ha hb ha_even hb4 h2a h2b hs1
      hs ht1 ht heven⟩

/-- Headline MDS self-orthogonal construction: under the standing divisor and range hypotheses on
`(r, a, b, s, t)` and `1 ≤ k ≤ n / 2 - 1`, if either `r % 4 = 1 ∧ a % 4 = 2` or
`r % 4 = 3 ∧ b % 4 = 2`, then there exists a `q`-ary `[n, k]`-MDS Euclidean self-orthogonal
code. -/
theorem main_result_three {r a b s t k : ℕ}
    (hF : Fintype.card F = r ^ 2)
    (ha : a ∣ r ^ 2 - 1) (hb : b ∣ r ^ 2 - 1) (ha_even : Even a) (hb_even : Even b)
    (h2a : 2 * a ∣ b * (r + 1)) (h2b : 2 * b ∣ a * (r - 1))
    (hs1 : 1 ≤ s) (hs : s ≤ a / Nat.gcd a b)
    (ht1 : 1 ≤ t) (ht : t ≤ b / Nat.gcd a b)
    (hk1 : 1 ≤ k) (hk : k ≤ (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b)) / 2 - 1)
    (hcond : (r % 4 = 1 ∧ a % 4 = 2) ∨ (r % 4 = 3 ∧ b % 4 = 2)) :
    ∃ C : LinearCode F (Fin (s * ((r ^ 2 - 1) / a) + t * ((r ^ 2 - 1) / b))),
      IsMDS C ∧ C.IsSelfOrthogonal ∧ Module.finrank F C = k := by
  rcases hcond with ⟨hr4, ha4⟩ | ⟨hr4, hb4⟩
  · exact exists_isMDS_isSelfOrthogonal_of_mod_four_eq_one hF hr4 ha hb ha4 hb_even h2a h2b hs1 hs
      ht1 ht hk1 hk
  · exact exists_isMDS_isSelfOrthogonal_of_mod_four_eq_three hF hr4 ha hb ha_even hb4 h2a h2b hs1 hs
      ht1 ht hk1 hk

/-! ### 4. Canonical Specializations -/

private lemma canonical_pair_props {r : ℕ} (hr : Odd r) (hr1 : 1 < r) :
    r + 1 ∣ r ^ 2 - 1 ∧ r - 1 ∣ r ^ 2 - 1 ∧ Even (r + 1) ∧ Even (r - 1) ∧
      2 * (r + 1) ∣ (r - 1) * (r + 1) ∧ 2 * (r - 1) ∣ (r + 1) * (r - 1) ∧
      Nat.gcd (r + 1) (r - 1) = 2 ∧
      (r ^ 2 - 1) / (r + 1) = r - 1 ∧ (r ^ 2 - 1) / (r - 1) = r + 1 := by
  have hsq : r ^ 2 - 1 = (r - 1) * (r + 1) := by
    simpa [mul_comm] using Nat.sq_sub_sq r 1
  have hrp_pos : 0 < r + 1 := by omega
  have hrm_pos : 0 < r - 1 := by omega
  have h2_rm : 2 ∣ r - 1 := by rcases hr with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have h2_rp : 2 ∣ r + 1 := by rcases hr with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime ((r - 1) / 2) ((r + 1) / 2) := by
    rcases hr with ⟨k, rfl⟩
    have h1 : (2 * k + 1 - 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  have hgcd : Nat.gcd (r + 1) (r - 1) = 2 := by
    have h1 : r + 1 = 2 * ((r + 1) / 2) := (Nat.mul_div_cancel' h2_rp).symm
    have h2 : r - 1 = 2 * ((r - 1) / 2) := (Nat.mul_div_cancel' h2_rm).symm
    conv_lhs => rw [h1, h2, Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one]
  refine ⟨⟨r - 1, by rw [hsq, mul_comm]⟩, ⟨r + 1, hsq⟩,
    even_iff_two_dvd.mpr h2_rp, even_iff_two_dvd.mpr h2_rm,
    Nat.mul_dvd_mul_right h2_rm (r + 1), Nat.mul_dvd_mul_right h2_rp (r - 1),
    hgcd, ?_, ?_⟩
  · rw [hsq, Nat.mul_div_cancel _ hrp_pos]
  · rw [hsq, Nat.mul_div_cancel_left _ hrm_pos]

/-- Fang–Liu–Luo specialization for `r ≡ 1 (mod 4)`: setting `(a, b) = (r + 1, r - 1)` yields a
`q`-ary MDS Euclidean self-dual code of length `s * (r - 1) + t * (r + 1)` whenever
`1 ≤ s ≤ (r + 1) / 2`, `1 ≤ t ≤ (r - 1) / 2`, and `Even s`. -/
theorem exists_isMDS_isSelfDual_fang_liu_luo_one {r s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr4 : r % 4 = 1)
    (hs1 : 1 ≤ s) (hs : s ≤ (r + 1) / 2)
    (ht1 : 1 ≤ t) (ht : t ≤ (r - 1) / 2) (hs_even : Even s) :
    ∃ C : LinearCode F (Fin (s * (r - 1) + t * (r + 1))), IsMDS C ∧ C.IsSelfDual := by
  have hr : Odd r := ⟨r / 2, by omega⟩
  have hr1 : 1 < r := by omega
  obtain ⟨ha, hb, _, hb_even, h2a, h2b, hgcd, hdiv_a, hdiv_b⟩ := canonical_pair_props hr hr1
  have ha4 : (r + 1) % 4 = 2 := by omega
  have hs' : s ≤ (r + 1) / Nat.gcd (r + 1) (r - 1) := by rwa [hgcd]
  have ht' : t ≤ (r - 1) / Nat.gcd (r + 1) (r - 1) := by rwa [hgcd]
  obtain ⟨C, hMDS, hSD⟩ :=
    exists_isMDS_isSelfDual_of_mod_four_eq_one_even hF hr4 ha hb ha4 hb_even h2a h2b hs1 hs' ht1
      ht' hs_even
  have hlen : s * ((r ^ 2 - 1) / (r + 1)) + t * ((r ^ 2 - 1) / (r - 1)) =
      s * (r - 1) + t * (r + 1) := by rw [hdiv_a, hdiv_b]
  exact ⟨reindex C (finCongr hlen).symm, isMDS_and_isSelfDual_reindex_finCongr hMDS hSD hlen⟩

/-- Fang–Liu–Luo specialization for `r ≡ 3 (mod 4)`: setting `(a, b) = (r + 1, r - 1)` yields a
`q`-ary MDS Euclidean self-dual code of length `s * (r - 1) + t * (r + 1)` whenever
`1 ≤ s ≤ (r + 1) / 2`, `1 ≤ t ≤ (r - 1) / 2`, and `Odd s`. -/
theorem exists_isMDS_isSelfDual_fang_liu_luo_three {r s t : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr4 : r % 4 = 3)
    (hs1 : 1 ≤ s) (hs : s ≤ (r + 1) / 2)
    (ht1 : 1 ≤ t) (ht : t ≤ (r - 1) / 2) (hs_odd : Odd s) :
    ∃ C : LinearCode F (Fin (s * (r - 1) + t * (r + 1))), IsMDS C ∧ C.IsSelfDual := by
  have hr : Odd r := ⟨r / 2, by omega⟩
  have hr1 : 1 < r := by omega
  obtain ⟨ha, hb, ha_even, _, h2a, h2b, hgcd, hdiv_a, hdiv_b⟩ := canonical_pair_props hr hr1
  have hb4 : (r - 1) % 4 = 2 := by omega
  have hs' : s ≤ (r + 1) / Nat.gcd (r + 1) (r - 1) := by rwa [hgcd]
  have ht' : t ≤ (r - 1) / Nat.gcd (r + 1) (r - 1) := by rwa [hgcd]
  have hquot : (r + 1) * (r - 1) / (2 * (r + 1)) = (r - 1) / 2 := by
    have hrp_pos : 0 < r + 1 := by omega
    rw [mul_comm 2 (r + 1), Nat.mul_div_mul_left (r - 1) 2 hrp_pos]
  have hodd_param : Odd (((r + 1) * (r - 1) / (2 * (r + 1))) * s ^ 2) := by
    rw [hquot]
    have hrm_odd : Odd ((r - 1) / 2) := ⟨(r - 1) / 4, by omega⟩
    exact hrm_odd.mul hs_odd.pow
  obtain ⟨C, hMDS, hSD⟩ :=
    exists_isMDS_isSelfDual_of_mod_four_eq_three_odd hF hr4 ha hb ha_even hb4 h2a h2b hs1 hs' ht1
      ht' hodd_param
  have hlen : s * ((r ^ 2 - 1) / (r + 1)) + t * ((r ^ 2 - 1) / (r - 1)) =
      s * (r - 1) + t * (r + 1) := by rw [hdiv_a, hdiv_b]
  exact ⟨reindex C (finCongr hlen).symm, isMDS_and_isSelfDual_reindex_finCongr hMDS hSD hlen⟩

/-- Maximal-length `q + 1` construction: choosing
`(a, b, s, t) = (r + 1, r - 1, (r + 1) / 2, (r - 1) / 2)` in the `n + 2` constructions yields a
`q`-ary MDS Euclidean self-dual code of length `q + 1 = r ^ 2 + 1` for every odd square prime
power `q = r ^ 2`. -/
theorem exists_isMDS_isSelfDual_card_add_one {r : ℕ}
    (hF : Fintype.card F = r ^ 2) (hr : Odd r) :
    ∃ C : LinearCode F (Fin (r ^ 2 + 1)), IsMDS C ∧ C.IsSelfDual := by
  have hr3 : 3 ≤ r := by
    rcases hr with ⟨m, hm⟩
    by_cases hm0 : m = 0
    · exfalso
      have hr1 : r = 1 := by omega
      have hcard1 : Fintype.card F = 1 := by rw [hF, hr1]; norm_num
      exact absurd hcard1 (Nat.ne_of_gt Fintype.one_lt_card)
    · omega
  obtain ⟨ha, hb, ha_even, hb_even, h2a, h2b, hgcd, hdiv_a, hdiv_b⟩ :=
    canonical_pair_props hr (by omega)
  have hs1 : 1 ≤ (r + 1) / 2 := by omega
  have ht1 : 1 ≤ (r - 1) / 2 := by omega
  have hs' : (r + 1) / 2 ≤ (r + 1) / Nat.gcd (r + 1) (r - 1) := by rw [hgcd]
  have ht' : (r - 1) / 2 ≤ (r - 1) / Nat.gcd (r + 1) (r - 1) := by rw [hgcd]
  have hlen : (r + 1) / 2 * ((r ^ 2 - 1) / (r + 1)) +
      (r - 1) / 2 * ((r ^ 2 - 1) / (r - 1)) + 2 = r ^ 2 + 1 := by
    rw [hdiv_a, hdiv_b]
    rcases hr with ⟨k, rfl⟩
    have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1 - 1) / 2 = k := by omega
    have h3 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [h1, h2, h3]
    ring
  have hmod4 : r % 4 = 1 ∨ r % 4 = 3 := by rcases hr with ⟨k, hk⟩; omega
  rcases hmod4 with hr4 | hr4
  · have ha4 : (r + 1) % 4 = 2 := by omega
    have hs_odd : Odd ((r + 1) / 2) := ⟨(r + 1) / 4, by omega⟩
    obtain ⟨C, hMDS, hSD⟩ :=
      exists_isMDS_isSelfDual_add_two_of_mod_four_eq_one_odd hF hr4 ha hb ha4 hb_even h2a h2b hs1
        hs' ht1 ht' hs_odd
    exact ⟨reindex C (finCongr hlen).symm, isMDS_and_isSelfDual_reindex_finCongr hMDS hSD hlen⟩
  · have hb4 : (r - 1) % 4 = 2 := by omega
    have hs_even : Even ((r + 1) / 2) := ⟨(r + 1) / 4, by omega⟩
    have heven_param :
        Even (((r + 1) * (r - 1) / (2 * (r + 1))) * ((r + 1) / 2) ^ 2) :=
      (hs_even.pow_of_ne_zero (by decide)).mul_left _
    obtain ⟨C, hMDS, hSD⟩ :=
      exists_isMDS_isSelfDual_add_two_of_mod_four_eq_three_even hF hr4 ha hb ha_even hb4 h2a h2b hs1
        hs' ht1 ht' heven_param
    exact ⟨reindex C (finCongr hlen).symm, isMDS_and_isSelfDual_reindex_finCongr hMDS hSD hlen⟩

end SelfDualConstructions

end Papers.arxiv_2103_11665
