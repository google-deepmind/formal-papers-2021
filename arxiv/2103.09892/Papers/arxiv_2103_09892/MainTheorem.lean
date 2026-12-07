module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen P. Humphries, Nathan L. Nicholson,
   "Difference sets disjoint from a subgroup II: groups of order $4p^2$", arXiv:2103.09892,
   https://arxiv.org/abs/2103.09892, DOI: https://doi.org/10.1007/s00373-021-02355-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MenonDifferenceSet.Drad
public import PaperLib.Combinatorics.MenonDifferenceSet.PresentedGroups

import Papers.arxiv_2103_09892.Defs
import Papers.arxiv_2103_09892.Sec2_InvolutionCases
import Papers.arxiv_2103_09892.Sec3_CharacterCases
import Papers.arxiv_2103_09892.Sec4_G15CosetSums
import Papers.arxiv_2103_09892.PrimeThree

/-!
# Main Theorem: Nonexistence of DRAD Difference Set Groups of Order $4p^2$

This module proves Theorem 1.2 (`main.tex:122-124`) of Stephen P. Humphries and
Nathan L. Nicholson, *Difference sets disjoint from a subgroup II: groups of order $4p^2$*
(`arXiv:2103.09892`): no finite group $G$ of order $4p^2$, where $p$ is an odd prime, admits a
$(v, k, \lambda)$-DRAD difference set.

The proof combines:
- the unconditional $p = 3$ ($|G| = 36$) elimination in `PrimeThree.lean` (under standard Lean
  axioms); and
- for $p \ge 5$, Iiams' classification `iiams_menon_classification` (Theorem 2.1,
  `main.tex:147-152`, proved via
  `Finset.IsMenonDifferenceSet.iiams_classification_four_mul_prime_sq` in
  `PaperLib.Combinatorics.MenonDifferenceSet.IiamsPillar`) together with the six individual
  group-family eliminations in `Sec2_InvolutionCases.lean`, `Sec3_CharacterCases.lean`, and
  `Sec4_G15CosetSums.lean` (all proved under standard Lean axioms).

It also records sharpness and non-vacuity checks:
- `drad_group_order_sixteen_witness`: at the even prime $p = 2$ ($4 \cdot 2^2 = 16$),
  `Multiplicative (ZMod 4 × ZMod 4)` admits a `(16, 6, 2)`-DRAD difference set (`main.tex:120`),
  proved under standard Lean axioms.
- `nonvacuity_odd_prime_four_mul_prime_sq`: instantiates `no_drad_group_four_mul_prime_sq` on
  genuine non-abelian groups of order $4p^2$ at $p = 3$ (`IiamsG11 3`, order `36`) and $p = 5$
  (`IiamsG15 5 2`, order `100`).

## Main declarations

- `Papers.arxiv_2103_09892.no_drad_differenceSet_four_mul_prime_sq`
- `Papers.arxiv_2103_09892.no_drad_group_four_mul_prime_sq`
- `Papers.arxiv_2103_09892.no_drad_differenceSet_four_mul_prime_sq_ge_five`
- `Papers.arxiv_2103_09892.no_drad_group_four_mul_prime_sq_menon_params`
- `Papers.arxiv_2103_09892.drad_group_order_sixteen_witness`
- `Papers.arxiv_2103_09892.nonvacuity_odd_prime_four_mul_prime_sq`

## Source correspondence

- `main.tex` (`arXiv:2103.09892`):
  - Theorem 1.2 (`main.tex:122-124, 873`): `no_drad_differenceSet_four_mul_prime_sq`,
    `no_drad_group_four_mul_prime_sq`, `no_drad_differenceSet_four_mul_prime_sq_ge_five`,
    `no_drad_group_four_mul_prime_sq_menon_params`.
  - `main.tex:120`: `drad_group_order_sixteen_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09892

open PresentedGroup PaperLib.Combinatorics.MenonDifferenceSet

/-- For any odd prime `p ≥ 5` and any finite group `G` of order `4 * p ^ 2`, `G` admits no
`(v, k, l)`-DRAD difference set `D` relative to any subgroup `H` (Theorem 1.2,
`main.tex:122-124, 873`, $p \ge 5$ branch via Theorem 2.1). -/
theorem no_drad_differenceSet_four_mul_prime_sq_ge_five {p v k l : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hp5 : 5 ≤ p) {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4 * p ^ 2) {H : Subgroup G} {D : Finset G} :
    ¬ D.IsDradDifferenceSet v k l H := fun hD ↦ by
  classical
  have hM : D.IsMenonDifferenceSet := (drad_four_mul_prime_sq_params hp hcard hD).2.2.2.2.2.2
  rcases iiams_menon_classification hp hp5 hcard hM with
    ⟨_, ⟨e⟩⟩ | ⟨f, hf, ⟨e⟩⟩ | h13 | ⟨f, hf, ⟨e⟩⟩ | ⟨f, hf, ⟨e⟩⟩ | ⟨f, hf, ⟨e⟩⟩
  · let _ := IiamsG11.finite hp
    let _ := Fintype.ofFinite (IiamsG11 p)
    exact not_isDradDifferenceSet_iiamsG11 hp hp_odd (e.isDradDifferenceSet_map_iff.mpr hD)
  · let _ := IiamsG4.finite hp hf
    let _ := Fintype.ofFinite (IiamsG4 p f)
    exact not_isDradDifferenceSet_iiamsG4 hp hp_odd hf (e.isDradDifferenceSet_map_iff.mpr hD)
  · obtain ⟨e⟩ := h13
    let _ := IiamsG13.finite hp
    let _ := Fintype.ofFinite (IiamsG13 p)
    exact not_isDradDifferenceSet_iiamsG13 hp hp_odd (e.isDradDifferenceSet_map_iff.mpr hD)
  · let _ := IiamsG14.finite hp hf
    let _ := Fintype.ofFinite (IiamsG14 p f)
    exact not_isDradDifferenceSet_iiamsG14 hp hp_odd hf (e.isDradDifferenceSet_map_iff.mpr hD)
  · let _ := IiamsG15.finite hp hf
    let _ := Fintype.ofFinite (IiamsG15 p f)
    exact not_isDradDifferenceSet_iiamsG15 hp hp_odd hf (e.isDradDifferenceSet_map_iff.mpr hD)
  · let _ := IiamsG16.finite hp hf
    let _ := Fintype.ofFinite (IiamsG16 p f)
    exact not_isDradDifferenceSet_iiamsG16 hp hp_odd hf (e.isDradDifferenceSet_map_iff.mpr hD)

/-- For every odd prime `p` and every finite group `G` of order `4 * p ^ 2`, `G` admits no
`(v, k, l)`-DRAD difference set `D` relative to any subgroup `H` (Theorem 1.2,
`main.tex:122-124`). -/
theorem no_drad_differenceSet_four_mul_prime_sq {p v k l : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4 * p ^ 2) {H : Subgroup G} {D : Finset G} :
    ¬ D.IsDradDifferenceSet v k l H := by
  by_cases hp3 : p = 3
  · subst hp3
    exact not_isDradDifferenceSet_order_36 hcard
  · have hp5 : 5 ≤ p := by
      rcases hp_odd with ⟨m, rfl⟩
      have h2 := hp.two_le
      omega
    exact no_drad_differenceSet_four_mul_prime_sq_ge_five hp hp_odd hp5 hcard

/-- There are no `(v, k, l)`-DRAD difference set groups of order `4 * p ^ 2` for any odd prime `p`
(Theorem 1.2, `main.tex:122-124`). -/
theorem no_drad_group_four_mul_prime_sq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (v k l : ℕ) {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = 4 * p ^ 2) :
    ¬ Group.IsDradGroup v k l G :=
  fun ⟨_, _, hD⟩ ↦ no_drad_differenceSet_four_mul_prime_sq hp hp_odd hcard hD

/-- Canonical Menon-parameter specialization: no finite group of order `4 * p ^ 2` for an odd
prime `p` is a `(4 * p ^ 2, 2 * p ^ 2 - p, p ^ 2 - p)`-DRAD difference set group (Theorem 1.2,
`main.tex:122-127`). -/
theorem no_drad_group_four_mul_prime_sq_menon_params {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] (hcard : Fintype.card G = 4 * p ^ 2) :
    ¬ Group.IsDradGroup (4 * p ^ 2) (2 * p ^ 2 - p) (p ^ 2 - p) G :=
  no_drad_group_four_mul_prime_sq hp hp_odd (4 * p ^ 2) (2 * p ^ 2 - p) (p ^ 2 - p) hcard

/-- Sharpness witness for `Odd p` (`main.tex:120`): at the even prime `p = 2` (order `4 * 2 ^ 2 =
16`), `Multiplicative (ZMod 4 × ZMod 4)` admits a `(16, 6, 2)`-DRAD difference set. -/
theorem drad_group_order_sixteen_witness :
    Nat.Prime 2 ∧
      Fintype.card (Multiplicative (ZMod 4 × ZMod 4)) = 4 * 2 ^ 2 ∧
      Group.IsDradGroup 16 6 2 (Multiplicative (ZMod 4 × ZMod 4)) := by
  refine ⟨Nat.prime_two, by simp [Fintype.card_prod], ?_⟩
  exact Group.isDradGroup_multiplicative_zmod_four_prod

/-- Joint non-vacuity check on non-abelian groups of order `4 * p ^ 2`: for `p = 3` (`IiamsG11 3`,
order `36`) and `p = 5` (`IiamsG15 5 2`, order `100`), all hypotheses of
`no_drad_group_four_mul_prime_sq` hold jointly and yield nonexistence. -/
theorem nonvacuity_odd_prime_four_mul_prime_sq :
    (Nat.Prime 3 ∧ Odd 3 ∧
      ∃ (_ : Fintype (IiamsG11 3)) (_ : DecidableEq (IiamsG11 3)),
        Fintype.card (IiamsG11 3) = 4 * 3 ^ 2 ∧
        (∃ u v : IiamsG11 3, u * v ≠ v * u) ∧
        ¬ Group.IsDradGroup (4 * 3 ^ 2) (2 * 3 ^ 2 - 3) (3 ^ 2 - 3) (IiamsG11 3)) ∧
    (Nat.Prime 5 ∧ Odd 5 ∧
      ∃ (_ : Fintype (IiamsG15 5 2)) (_ : DecidableEq (IiamsG15 5 2)),
        Fintype.card (IiamsG15 5 2) = 4 * 5 ^ 2 ∧
        (∃ u v : IiamsG15 5 2, u * v ≠ v * u) ∧
        ¬ Group.IsDradGroup (4 * 5 ^ 2) (2 * 5 ^ 2 - 5) (5 ^ 2 - 5) (IiamsG15 5 2)) := by
  classical
  have hp3 : Nat.Prime 3 := by decide
  have hodd3 : Odd 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hodd5 : Odd 5 := by decide
  have hf5 : (2 ^ 2 + 1) % 5 = 0 := by decide
  let _ := IiamsG11.finite hp3
  let ft3 : Fintype (IiamsG11 3) := Fintype.ofFinite (IiamsG11 3)
  let _ := IiamsG15.finite hp5 hf5
  let ft5 : Fintype (IiamsG15 5 2) := Fintype.ofFinite (IiamsG15 5 2)
  have hcard3 : @Fintype.card (IiamsG11 3) ft3 = 4 * 3 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, IiamsG11.natCard_eq hp3]
  have hcard5 : @Fintype.card (IiamsG15 5 2) ft5 = 4 * 5 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, IiamsG15.natCard_eq hp5 hf5]
  refine ⟨⟨hp3, hodd3, ft3, inferInstance, hcard3, IiamsG11.exists_mul_ne hp3 hodd3, ?_⟩,
    ⟨hp5, hodd5, ft5, inferInstance, hcard5, IiamsG15.exists_mul_ne hp5 hodd5 hf5, ?_⟩⟩
  · exact no_drad_group_four_mul_prime_sq hp3 hodd3 _ _ _ hcard3
  · exact no_drad_group_four_mul_prime_sq hp5 hodd5 _ _ _ hcard5

end Papers.arxiv_2103_09892
