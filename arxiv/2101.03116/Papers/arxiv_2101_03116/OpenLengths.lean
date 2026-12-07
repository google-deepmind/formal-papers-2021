module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Kotsireas, Christoph Koutschan,
   "Legendre pairs of lengths $\ell \equiv 0$ (mod $3$)", arXiv:2101.03116v3,
   https://arxiv.org/abs/2101.03116, DOI: https://doi.org/10.1002/jcd.21806. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03116.CubicSpectrum
public import Papers.arxiv_2101_03116.Length117Pairs
public import Papers.arxiv_2101_03116.Length129
public import Papers.arxiv_2101_03116.Length133
public import Papers.arxiv_2101_03116.Length147

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Newly Solved Lengths, Open Lengths Below 200, and Subgroups of `(ZMod 87)ˣ`

This module formalizes Section 5 (Conclusion, `main.tex:782-792`) and the summary results in the
abstract (`main.tex:46-49`) of `arXiv:2101.03116v3` under standard Lean axioms:

1. **Newly solved lengths and Hadamard matrices**: existence of Legendre pairs for all four
   newly solved lengths `newlySolvedLengths = [117, 129, 133, 147]` and of the corresponding
   order-`2ℓ + 2` Hadamard matrices of orders `[236, 260, 268, 296]`.
2. **State-of-the-art open lengths below 200**: properties of the twelve unsolved lengths
   `openLengthsBelow200 = [85, 87, 115, 145, 159, 161, 169, 175, 177, 185, 187, 195]`, and exact
   cubic PSD spectra `cubicPsdSortedSpectrum` for those divisible by `3` (`87, 159, 177, 195`).
3. **Classification of subgroups of `(ZMod 87)ˣ` of orders `7`, `2`, and `4`**:
   - uniqueness of `{1, 7, 16, 25, 49, 52, 82}` of order `7` (`card_eq_seven_iff_subgroup87`);
   - complete classification of the three order-`2` subgroups `{1, 28}`, `{1, 59}`, `{1, 86}`
     (`card_eq_two_iff_subgroup87`);
   - complete classification of all three order-`4` subgroups `{1, 17, 28, 41}`,
     `{1, 28, 46, 70}`, and `{1, 28, 59, 86}` (`card_eq_four_iff_subgroup87`), together with
     the sharp cyclic refinement (`card_eq_four_and_isCyclic_iff_subgroup87`) and a counterexample
     disproving the source assertion that `{1, 17, 28, 41}` and `{1, 28, 46, 70}` exhaust all
     order-`4` subgroups (`erratum_subgroup87_order_four_not_only_two`).

## Main declarations

- `Papers.arxiv_2101_03116.newlySolvedLengths`,
  `Papers.arxiv_2101_03116.newlySolvedLengths_props`,
  `Papers.arxiv_2101_03116.exists_legendrePair_of_mem_newlySolvedLengths`,
  `Papers.arxiv_2101_03116.exists_hadamard_newlySolvedLengths`
- `Papers.arxiv_2101_03116.openLengthsBelow200`,
  `Papers.arxiv_2101_03116.openLengthsBelow200_props`,
  `Papers.arxiv_2101_03116.cubicPsdSortedSpectrum_openLengths_div_three`,
  `Papers.arxiv_2101_03116.min_max_cubicPsd_mem_spectrum_open_div_three`
- `Papers.arxiv_2101_03116.card_units_zmod_87`,
  `Papers.arxiv_2101_03116.subgroup87Order7`,
  `Papers.arxiv_2101_03116.subgroup87Order2A`,
  `Papers.arxiv_2101_03116.subgroup87Order2B`,
  `Papers.arxiv_2101_03116.subgroup87Order2C`,
  `Papers.arxiv_2101_03116.subgroup87Order4A`,
  `Papers.arxiv_2101_03116.subgroup87Order4B`,
  `Papers.arxiv_2101_03116.subgroup87Klein4`,
  `Papers.arxiv_2101_03116.card_eq_seven_iff_subgroup87`,
  `Papers.arxiv_2101_03116.card_eq_two_iff_subgroup87`,
  `Papers.arxiv_2101_03116.card_eq_four_iff_subgroup87`,
  `Papers.arxiv_2101_03116.erratum_subgroup87_order_four_not_only_two`,
  `Papers.arxiv_2101_03116.card_eq_four_and_isCyclic_iff_subgroup87`

## Source correspondence

- `arXiv:2101.03116v3`, Abstract (`main.tex:46-49`) and Section 5 (`main.tex:782-792`):
  - Solved open lengths `117, 129, 133, 147`: `newlySolvedLengths`, `newlySolvedLengths_props`,
    `exists_legendrePair_of_mem_newlySolvedLengths`, `exists_hadamard_newlySolvedLengths`.
  - Remaining twelve open lengths `< 200`: `openLengthsBelow200`, `openLengthsBelow200_props`,
    `cubicPsdSortedSpectrum_openLengths_div_three`,
    `min_max_cubicPsd_mem_spectrum_open_div_three`.
  - Subgroups of `(ZMod 87)ˣ` of orders `7`, `4`, and `2` (`main.tex:789`):
    `card_units_zmod_87`, `subgroup87Order7`, `subgroup87Order2A`, `subgroup87Order2B`,
    `subgroup87Order2C`, `subgroup87Order4A`, `subgroup87Order4B`, `subgroup87Klein4`,
    `card_eq_seven_iff_subgroup87`, `card_eq_two_iff_subgroup87`, `card_eq_four_iff_subgroup87`,
    `erratum_subgroup87_order_four_not_only_two`, `card_eq_four_and_isCyclic_iff_subgroup87`.

## Formalization Notes

- `arXiv:2101.03116v3`, Section 5 (`main.tex:789`): The source states "and both subgroups of
  order 4 (namely, `{1, 17, 28, 41}` and `{1, 28, 46, 70}`)". However, `(ZMod 87)ˣ` has order `56`
  (`≅ C₂ × C₂₈`) and possesses three subgroups of order `4`, namely the two cyclic order-`4`
  subgroups `{1, 17, 28, 41}` and `{1, 28, 46, 70}` together with the non-cyclic Klein
  four-subgroup `{1, 28, 59, 86}` (`erratum_subgroup87_order_four_not_only_two`). The sharp
  repair classifies all three (`card_eq_four_iff_subgroup87`) and recovers the two cyclic
  subgroups under `IsCyclic H` (`card_eq_four_and_isCyclic_iff_subgroup87`).
-/

public section

namespace Papers.arxiv_2101_03116

open PeriodicSeq

/-! ### Newly Solved Lengths `[117, 129, 133, 147]` and Open Lengths Below `200` -/

/-- The four formerly open lengths solved in `arXiv:2101.03116v3`: `117`, `129`, `133`, `147`. -/
@[expose] def newlySolvedLengths : List ℕ := [117, 129, 133, 147]

/-- Definitional expansion of `newlySolvedLengths`. -/
theorem newlySolvedLengths_def : newlySolvedLengths = [117, 129, 133, 147] := rfl

/-- Basic arithmetic properties of `newlySolvedLengths`: four strictly increasing odd lengths,
with `[117, 129, 147]` divisible by `3` and `133` prime-to-`3` with `3 ∣ Nat.totient 133`. -/
theorem newlySolvedLengths_props :
    newlySolvedLengths.length = 4 ∧
      newlySolvedLengths.Pairwise (· < ·) ∧
      (∀ ℓ ∈ newlySolvedLengths, Odd ℓ ∧ ℓ < 200) ∧
      newlySolvedLengths.filter (fun ℓ ↦ ℓ % 3 == 0) = [117, 129, 147] ∧
      ¬ 3 ∣ 133 ∧ 3 ∣ Nat.totient 133 := by
  refine ⟨rfl, by decide, ?_, rfl, by decide, ?_⟩
  · intro ℓ hℓ
    simp only [newlySolvedLengths, List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  · rw [show Nat.totient 133 = 108 by decide]; exact ⟨36, rfl⟩

/-- Existence of a Legendre pair for every length `ℓ ∈ [117, 129, 133, 147]`. -/
theorem exists_legendrePair_of_mem_newlySolvedLengths {ℓ : ℕ}
    (hℓ : ℓ ∈ newlySolvedLengths) :
    ∃ a b : Fin ℓ → ℤ, IsLegendrePair a b := by
  simp only [newlySolvedLengths, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl
  · exact exists_legendrePair_117
  · obtain ⟨a, b, _, _, hlp, _⟩ := exists_legendrePair_129
    exact ⟨a, b, hlp⟩
  · exact exists_legendrePair_133
  · exact exists_legendrePair_147

/-- Existence of an integer Hadamard matrix of order `2 * ℓ + 2` (orders `236, 260, 268, 296`)
for every length `ℓ ∈ [117, 129, 133, 147]`. -/
theorem exists_hadamard_newlySolvedLengths {ℓ : ℕ} (hℓ : ℓ ∈ newlySolvedLengths) :
    ∃ H : Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℤ, H.IsHadamard := by
  simp only [newlySolvedLengths, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl
  exacts [exists_hadamard_236, exists_hadamard_260, exists_hadamard_268, exists_hadamard_296]

/-- The twelve remaining open Legendre-pair lengths strictly below `200` reported in
`arXiv:2101.03116v3`: `85, 87, 115, 145, 159, 161, 169, 175, 177, 185, 187, 195`. -/
@[expose] def openLengthsBelow200 : List ℕ :=
  [85, 87, 115, 145, 159, 161, 169, 175, 177, 185, 187, 195]

/-- Definitional expansion of `openLengthsBelow200`. -/
theorem openLengthsBelow200_def :
    openLengthsBelow200 = [85, 87, 115, 145, 159, 161, 169, 175, 177, 185, 187, 195] := rfl

/-- Structural verification of `openLengthsBelow200`: twelve strictly increasing odd integers
below `200`, disjoint from `[117, 129, 133, 147]` and `77`, with `[87, 159, 177, 195]` divisible
by `3`. -/
theorem openLengthsBelow200_props :
    openLengthsBelow200.length = 12 ∧
      openLengthsBelow200.Pairwise (· < ·) ∧
      (∀ ℓ ∈ openLengthsBelow200,
        Odd ℓ ∧ 1 < ℓ ∧ ℓ < 200 ∧ ℓ ∉ newlySolvedLengths ∧ ℓ ≠ 77) ∧
      openLengthsBelow200.filter (fun ℓ ↦ ℓ % 3 == 0) = [87, 159, 177, 195] := by
  refine ⟨rfl, by decide, ?_, rfl⟩
  intro ℓ hℓ
  simp only [openLengthsBelow200, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, by decide, ?_, by decide⟩ <;>
    simp [newlySolvedLengths]

/-- Exact symmetry-reduced cubic PSD spectra `cubicPsdSortedSpectrum` for all four open lengths
below `200` divisible by `3` (`87, 159, 177, 195`). -/
theorem cubicPsdSortedSpectrum_openLengths_div_three :
    cubicPsdSortedSpectrum 87 =
        [(4, 172), (28, 148), (52, 124), (64, 112), (76, 100)] ∧
      cubicPsdSortedSpectrum 159 =
        [(4, 316), (16, 304), (28, 292), (52, 268), (64, 256), (76, 244),
          (112, 208), (124, 196), (148, 172)] ∧
      cubicPsdSortedSpectrum 177 =
        [(52, 304), (64, 292), (100, 256), (112, 244), (148, 208)] ∧
      cubicPsdSortedSpectrum 195 =
        [(4, 388), (28, 364), (76, 316), (100, 292), (124, 268), (148, 244), (196, 196)] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Any hypothetical Legendre pair `(a, b)` of length `ℓ ∈ [87, 159, 177, 195]` must realize a
sorted $(\ell/3)$-rd PSD pair belonging to `cubicPsdSortedSpectrum ℓ`. -/
theorem min_max_cubicPsd_mem_spectrum_open_div_three {ℓ : ℕ}
    (hℓ : ℓ ∈ [87, 159, 177, 195]) (hdvd : ℓ = 3 * (ℓ / 3))
    {a b : Fin ℓ → ℤ} (hlp : IsLegendrePair a b) :
    (min (cubicPsdNat (compressOfEq 3 (ℓ / 3) hdvd a))
        (cubicPsdNat (compressOfEq 3 (ℓ / 3) hdvd b)),
      max (cubicPsdNat (compressOfEq 3 (ℓ / 3) hdvd a))
        (cubicPsdNat (compressOfEq 3 (ℓ / 3) hdvd b))) ∈
      cubicPsdSortedSpectrum ℓ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl <;>
    exact min_max_mem_cubicPsdSortedSpectrum_of_isLegendrePair hlp hdvd

/-! ### Subgroup Structure of `(ZMod 87)ˣ` (Orders `7`, `2`, and `4`) -/

private def checkSubgroup87List (L : List ℕ) : Bool :=
  L.Nodup && L.all (fun a ↦ a < 87) && L.elem 1 &&
    L.all (fun a ↦ L.all (fun b ↦ L.elem ((a * b) % 87))) &&
    L.all (fun a ↦ L.any (fun b ↦ (a * b) % 87 == 1))

private lemma checkSubgroup87List_props {L : List ℕ} (hL : checkSubgroup87List L = true) :
    L.Nodup ∧ (∀ a ∈ L, a < 87) ∧ (1 : ℕ) ∈ L ∧
      (∀ a ∈ L, ∀ b ∈ L, (a * b) % 87 ∈ L) ∧
      (∀ a ∈ L, ∃ b ∈ L, (a * b) % 87 = 1) := by
  simp only [checkSubgroup87List, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.elem_eq_mem, beq_iff_eq] at hL
  rcases hL with ⟨⟨⟨⟨hnod, hlt⟩, h1⟩, hmul⟩, hinv⟩
  exact ⟨hnod, hlt, h1, hmul, hinv⟩

private def findInv87 (L : List ℕ) (a : ℕ) : ℕ :=
  (L.find? (fun b ↦ (a * b) % 87 == 1)).getD 1

private lemma findInv87_spec {L : List ℕ} (hL : checkSubgroup87List L = true)
    {a : ℕ} (ha : a ∈ L) :
    findInv87 L a ∈ L ∧ (a * findInv87 L a) % 87 = 1 := by
  rcases checkSubgroup87List_props hL with ⟨_, _, _, _, hinv⟩
  obtain ⟨b₀, hb₀, hmul₀⟩ := hinv a ha
  have hne : L.find? (fun b ↦ (a * b) % 87 == 1) ≠ none := by
    rw [ne_eq, List.find?_eq_none]
    intro hfalse
    have := hfalse b₀ hb₀
    simp [hmul₀] at this
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
  have hmem := List.mem_of_find?_eq_some hb
  have hpred : (a * b) % 87 = 1 := by simpa using List.find?_some hb
  simpa [findInv87, hb] using ⟨hmem, hpred⟩

private def unitOfMem87 (L : List ℕ) (hL : checkSubgroup87List L = true) (a : ℕ) (ha : a ∈ L) :
    (ZMod 87)ˣ :=
  let b := findInv87 L a
  have hmul : (a : ZMod 87) * (b : ZMod 87) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, (findInv87_spec hL ha).2, Nat.cast_one]
  ⟨(a : ZMod 87), (b : ZMod 87), hmul, mul_comm (b : ZMod 87) (a : ZMod 87) ▸ hmul⟩

private lemma val_unitOfMem87 {L : List ℕ} (hL : checkSubgroup87List L = true)
    {a : ℕ} (ha : a ∈ L) :
    ((unitOfMem87 L hL a ha : (ZMod 87)ˣ) : ZMod 87).val = a := by
  have hlt := (checkSubgroup87List_props hL).2.1 a ha
  exact ZMod.val_natCast_of_lt hlt

private def subgroup87OfList (L : List ℕ) (hL : checkSubgroup87List L = true) :
    Subgroup (ZMod 87)ˣ where
  carrier := {u : (ZMod 87)ˣ | (u : ZMod 87).val ∈ L}
  one_mem' := by
    have hv1 : (((1 : (ZMod 87)ˣ) : ZMod 87)).val = 1 := rfl
    change (((1 : (ZMod 87)ˣ) : ZMod 87)).val ∈ L
    rw [hv1]
    exact (checkSubgroup87List_props hL).2.2.1
  mul_mem' := fun {u v} hu hv ↦ by
    change ((u * v : (ZMod 87)ˣ) : ZMod 87).val ∈ L
    rw [Units.val_mul, ZMod.val_mul]
    exact (checkSubgroup87List_props hL).2.2.2.1 _ hu _ hv
  inv_mem' := fun {u} hu ↦ by
    change ((u⁻¹ : (ZMod 87)ˣ) : ZMod 87).val ∈ L
    obtain ⟨b, hbL, hmul⟩ := (checkSubgroup87List_props hL).2.2.2.2 _ hu
    have hmulZ : (u : ZMod 87) * (b : ZMod 87) = 1 := by
      calc (u : ZMod 87) * (b : ZMod 87) = ((u : ZMod 87).val : ZMod 87) * (b : ZMod 87) := by
            rw [ZMod.natCast_zmod_val]
        _ = (((u : ZMod 87).val * b : ℕ) : ZMod 87) := (Nat.cast_mul _ _).symm
        _ = ((((u : ZMod 87).val * b) % 87 : ℕ) : ZMod 87) := (ZMod.natCast_mod _ 87).symm
        _ = 1 := by rw [hmul, Nat.cast_one]
    have hinv_eq : ((u⁻¹ : (ZMod 87)ˣ) : ZMod 87) = (b : ZMod 87) := by
      calc ((u⁻¹ : (ZMod 87)ˣ) : ZMod 87)
          = ((u⁻¹ : (ZMod 87)ˣ) : ZMod 87) * ((u : ZMod 87) * (b : ZMod 87)) := by
            rw [hmulZ, mul_one]
        _ = (((u⁻¹ : (ZMod 87)ˣ) : ZMod 87) * (u : ZMod 87)) * (b : ZMod 87) :=
            (mul_assoc _ _ _).symm
        _ = (b : ZMod 87) := by simp
    have hblt := (checkSubgroup87List_props hL).2.1 b hbL
    rw [hinv_eq, ZMod.val_natCast_of_lt hblt]
    exact hbL

private lemma card_subgroup87OfList_eq {L : List ℕ} (hL : checkSubgroup87List L = true)
    [Fintype (subgroup87OfList L hL)] :
    Fintype.card (subgroup87OfList L hL) = L.length := by
  let e : subgroup87OfList L hL ≃ L.toFinset :=
    { toFun := fun u ↦ ⟨((u.1 : (ZMod 87)ˣ) : ZMod 87).val, List.mem_toFinset.mpr u.2⟩
      invFun := fun a ↦
        ⟨unitOfMem87 L hL a.1 (List.mem_toFinset.mp a.2), by
          change ((unitOfMem87 L hL a.1 _ : (ZMod 87)ˣ) : ZMod 87).val ∈ L
          rw [val_unitOfMem87]; exact List.mem_toFinset.mp a.2⟩
      left_inv := fun u ↦ by
        apply Subtype.ext; apply Units.ext; apply ZMod.val_injective 87
        exact val_unitOfMem87 hL (List.mem_toFinset.mp (List.mem_toFinset.mpr u.2))
      right_inv := fun a ↦ by
        apply Subtype.ext
        exact val_unitOfMem87 hL (List.mem_toFinset.mp a.2) }
  rw [Fintype.card_congr e, Fintype.card_coe,
    List.toFinset_card_of_nodup (checkSubgroup87List_props hL).1]

private lemma card_of_eq_subgroup87OfList {H : Subgroup (ZMod 87)ˣ} [Fintype H]
    {L : List ℕ} (hL : checkSubgroup87List L = true) (hEq : H = subgroup87OfList L hL) :
    Fintype.card H = L.length := by
  subst hEq; exact card_subgroup87OfList_eq hL

private lemma subgroup87OfList_eq_of_le_card {H : Subgroup (ZMod 87)ˣ} [Fintype H]
    (L : List ℕ) (hL : checkSubgroup87List L = true)
    (hle : H ≤ subgroup87OfList L hL) (hcard : Fintype.card H = L.length) :
    H = subgroup87OfList L hL := by
  let inst : Fintype (subgroup87OfList L hL) := Fintype.ofFinite _
  let f : H → subgroup87OfList L hL := fun x ↦ ⟨x.1, hle x.2⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : subgroup87OfList L hL ↦ z.1) hxy),
     by rw [hcard, card_subgroup87OfList_eq hL]⟩
  ext u
  refine ⟨fun hu ↦ hle hu, fun hu ↦ ?_⟩
  rcases hbij.2 ⟨u, hu⟩ with ⟨⟨v, hv⟩, hfv⟩
  have hvu : v = u := congrArg (fun z : subgroup87OfList L hL ↦ z.1) hfv
  exact hvu ▸ hv

private lemma subgroup87OfList_eq_of_ge_card {H : Subgroup (ZMod 87)ˣ} [Fintype H]
    (L : List ℕ) (hL : checkSubgroup87List L = true)
    (hge : subgroup87OfList L hL ≤ H) (hcard : Fintype.card H = L.length) :
    H = subgroup87OfList L hL := by
  let inst : Fintype (subgroup87OfList L hL) := Fintype.ofFinite _
  let f : subgroup87OfList L hL → H := fun x ↦ ⟨x.1, hge x.2⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : H ↦ z.1) hxy),
     by rw [card_subgroup87OfList_eq hL, hcard]⟩
  ext u
  refine ⟨fun hu ↦ ?_, fun hu ↦ hge hu⟩
  rcases hbij.2 ⟨u, hu⟩ with ⟨⟨v, hv⟩, hfv⟩
  have hvu : v = u := congrArg (fun z : H ↦ z.1) hfv
  exact hvu ▸ hv

private lemma subgroup87OfList_ne_of_mem_notMem {L₁ L₂ : List ℕ}
    (h1 : checkSubgroup87List L₁ = true) (h2 : checkSubgroup87List L₂ = true)
    {a : ℕ} (ha1 : a ∈ L₁) (ha2 : a ∉ L₂) :
    subgroup87OfList L₁ h1 ≠ subgroup87OfList L₂ h2 := fun heq ↦ by
  have hu1 : unitOfMem87 L₁ h1 a ha1 ∈ subgroup87OfList L₁ h1 := by
    change ((unitOfMem87 L₁ h1 a ha1 : (ZMod 87)ˣ) : ZMod 87).val ∈ L₁
    rw [val_unitOfMem87]; exact ha1
  have hu2 : unitOfMem87 L₁ h1 a ha1 ∈ subgroup87OfList L₂ h2 := heq ▸ hu1
  change ((unitOfMem87 L₁ h1 a ha1 : (ZMod 87)ˣ) : ZMod 87).val ∈ L₂ at hu2
  rw [val_unitOfMem87] at hu2
  exact ha2 hu2

private lemma val_pow_mod_eq_one_of_mem {H : Subgroup (ZMod 87)ˣ} [Fintype H]
    (u : (ZMod 87)ˣ) (hu : u ∈ H) :
    ((u : ZMod 87).val ^ Fintype.card H) % 87 = 1 := by
  have hpow : (⟨u, hu⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
  have hu_pow : u ^ Fintype.card H = 1 := congrArg Subtype.val hpow
  have hz_pow : ((u : ZMod 87) ^ Fintype.card H) = 1 := by
    simpa using congrArg (fun x : (ZMod 87)ˣ ↦ (x : ZMod 87)) hu_pow
  have hval := congrArg ZMod.val hz_pow
  have hv1 : (1 : ZMod 87).val = 1 := rfl
  rw [← ZMod.natCast_zmod_val (u : ZMod 87), ← Nat.cast_pow, ZMod.val_natCast, hv1] at hval
  exact hval

/-- The unit group `(ZMod 87)ˣ` has order `56 = φ(87)`. -/
theorem card_units_zmod_87 : Fintype.card (ZMod 87)ˣ = 56 := by
  rw [ZMod.card_units_eq_totient]; decide

/-- The order-`7` subgroup `{1, 7, 16, 25, 49, 52, 82}` of `(ZMod 87)ˣ`. -/
def subgroup87Order7 : Subgroup (ZMod 87)ˣ :=
  subgroup87OfList [1, 7, 16, 25, 49, 52, 82] (by decide)

private lemma subgroup87Order7_def :
    subgroup87Order7 = subgroup87OfList [1, 7, 16, 25, 49, 52, 82] (by decide) := rfl

/-- Explicit `Fintype` instance on `subgroup87Order7`. -/
noncomputable instance instFintypeSubgroup87Order7 : Fintype subgroup87Order7 :=
  Fintype.ofFinite subgroup87Order7

/-- Membership characterization of `subgroup87Order7` in `{0, ..., 86}`. -/
theorem mem_subgroup87Order7_iff_val {u : (ZMod 87)ˣ} :
    u ∈ subgroup87Order7 ↔ (u : ZMod 87).val ∈ [1, 7, 16, 25, 49, 52, 82] := Iff.rfl

/-- Cardinality of `subgroup87Order7`. -/
theorem card_subgroup87Order7 : Fintype.card subgroup87Order7 = 7 :=
  card_of_eq_subgroup87OfList (by decide) subgroup87Order7_def

/-- Uniqueness of the order-`7` subgroup in `(ZMod 87)ˣ`: `H` has cardinality `7` if and only if
`H = subgroup87Order7`. -/
theorem card_eq_seven_iff_subgroup87 (H : Subgroup (ZMod 87)ˣ) [Fintype H] :
    Fintype.card H = 7 ↔ H = subgroup87Order7 := by
  refine ⟨fun hcard ↦ ?_, fun hH ↦ ?_⟩
  · have hdec : ∀ v : Fin 87, (v.val ^ 7) % 87 = 1 →
        v.val ∈ [1, 7, 16, 25, 49, 52, 82] := by decide
    rw [subgroup87Order7_def]
    refine subgroup87OfList_eq_of_le_card [1, 7, 16, 25, 49, 52, 82] (by decide) (fun u hu ↦ ?_)
      hcard
    have hpow := val_pow_mod_eq_one_of_mem u hu
    rw [hcard] at hpow
    exact hdec ⟨(u : ZMod 87).val, ZMod.val_lt _⟩ hpow
  · subst hH; convert card_subgroup87Order7

/-- First order-`2` subgroup `{1, 28}` of `(ZMod 87)ˣ`. -/
def subgroup87Order2A : Subgroup (ZMod 87)ˣ := subgroup87OfList [1, 28] (by decide)

/-- Second order-`2` subgroup `{1, 59}` of `(ZMod 87)ˣ`. -/
def subgroup87Order2B : Subgroup (ZMod 87)ˣ := subgroup87OfList [1, 59] (by decide)

/-- Third order-`2` subgroup `{1, 86}` (`{±1}`) of `(ZMod 87)ˣ`. -/
def subgroup87Order2C : Subgroup (ZMod 87)ˣ := subgroup87OfList [1, 86] (by decide)

private lemma subgroup87Order2A_def :
    subgroup87Order2A = subgroup87OfList [1, 28] (by decide) := rfl

private lemma subgroup87Order2B_def :
    subgroup87Order2B = subgroup87OfList [1, 59] (by decide) := rfl

private lemma subgroup87Order2C_def :
    subgroup87Order2C = subgroup87OfList [1, 86] (by decide) := rfl

/-- Explicit `Fintype` instance on `subgroup87Order2A`. -/
noncomputable instance instFintypeSubgroup87Order2A : Fintype subgroup87Order2A :=
  Fintype.ofFinite subgroup87Order2A

/-- Explicit `Fintype` instance on `subgroup87Order2B`. -/
noncomputable instance instFintypeSubgroup87Order2B : Fintype subgroup87Order2B :=
  Fintype.ofFinite subgroup87Order2B

/-- Explicit `Fintype` instance on `subgroup87Order2C`. -/
noncomputable instance instFintypeSubgroup87Order2C : Fintype subgroup87Order2C :=
  Fintype.ofFinite subgroup87Order2C

/-- Membership characterizations of the three order-`2` subgroups of `(ZMod 87)ˣ`. -/
theorem mem_subgroup87Order2_iff_val {u : (ZMod 87)ˣ} :
    (u ∈ subgroup87Order2A ↔ (u : ZMod 87).val ∈ [1, 28]) ∧
      (u ∈ subgroup87Order2B ↔ (u : ZMod 87).val ∈ [1, 59]) ∧
      (u ∈ subgroup87Order2C ↔ (u : ZMod 87).val ∈ [1, 86]) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The three order-`2` subgroups of `(ZMod 87)ˣ` are pairwise distinct. -/
theorem subgroup87_order2_pairwise_ne :
    subgroup87Order2A ≠ subgroup87Order2B ∧
      subgroup87Order2A ≠ subgroup87Order2C ∧
      subgroup87Order2B ≠ subgroup87Order2C :=
  ⟨subgroup87OfList_ne_of_mem_notMem (by decide) (by decide) (a := 28) (by decide) (by decide),
   subgroup87OfList_ne_of_mem_notMem (by decide) (by decide) (a := 28) (by decide) (by decide),
   subgroup87OfList_ne_of_mem_notMem (by decide) (by decide) (a := 59) (by decide) (by decide)⟩

/-- Complete classification of order-`2` subgroups of `(ZMod 87)ˣ`: there are precisely three,
namely `{1, 28}`, `{1, 59}`, and `{1, 86}`. -/
theorem card_eq_two_iff_subgroup87 (H : Subgroup (ZMod 87)ˣ) [Fintype H] :
    Fintype.card H = 2 ↔
      H = subgroup87Order2A ∨ H = subgroup87Order2B ∨ H = subgroup87Order2C := by
  refine ⟨fun hcard ↦ ?_, fun hH ↦ ?_⟩
  · have hc_er : ((Finset.univ : Finset H).erase 1).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, hcard]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ : Finset H).erase 1).card)
    have hx_ne1 : x.1 ≠ 1 := fun heq ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext heq)
    have hpow := val_pow_mod_eq_one_of_mem x.1 x.2
    rw [hcard] at hpow
    have hdec : ∀ v : Fin 87, (v.val ^ 2) % 87 = 1 → v.val ∈ [1, 28, 59, 86] := by decide
    have hmem := hdec ⟨(x.1 : ZMod 87).val, ZMod.val_lt _⟩ hpow
    have hne1 : (x.1 : ZMod 87).val ≠ 1 := fun h1 ↦ hx_ne1 <|
      Units.ext (ZMod.val_injective 87 (h1.trans (rfl : ((1 : (ZMod 87)ˣ) : ZMod 87).val = 1).symm))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h28 | h59 | h86
    · exact absurd h1 hne1
    · rw [subgroup87Order2A_def]
      refine Or.inl (subgroup87OfList_eq_of_ge_card [1, 28] (by decide) (fun u hu ↦ ?_) hcard)
      change (u : ZMod 87).val ∈ [1, 28] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hu1 | hu28
      · rw [show u = 1 from Units.ext (ZMod.val_injective 87 hu1)]; exact H.one_mem
      · rw [show u = x.1 from Units.ext (ZMod.val_injective 87 (hu28.trans h28.symm))]; exact x.2
    · rw [subgroup87Order2B_def]
      refine Or.inr (Or.inl
        (subgroup87OfList_eq_of_ge_card [1, 59] (by decide) (fun u hu ↦ ?_) hcard))
      change (u : ZMod 87).val ∈ [1, 59] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hu1 | hu59
      · rw [show u = 1 from Units.ext (ZMod.val_injective 87 hu1)]; exact H.one_mem
      · rw [show u = x.1 from Units.ext (ZMod.val_injective 87 (hu59.trans h59.symm))]; exact x.2
    · rw [subgroup87Order2C_def]
      refine Or.inr (Or.inr
        (subgroup87OfList_eq_of_ge_card [1, 86] (by decide) (fun u hu ↦ ?_) hcard))
      change (u : ZMod 87).val ∈ [1, 86] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with hu1 | hu86
      · rw [show u = 1 from Units.ext (ZMod.val_injective 87 hu1)]; exact H.one_mem
      · rw [show u = x.1 from Units.ext (ZMod.val_injective 87 (hu86.trans h86.symm))]; exact x.2
  · rcases hH with rfl | rfl | rfl
    · exact card_of_eq_subgroup87OfList (by decide) subgroup87Order2A_def
    · exact card_of_eq_subgroup87OfList (by decide) subgroup87Order2B_def
    · exact card_of_eq_subgroup87OfList (by decide) subgroup87Order2C_def

/-- First cyclic order-`4` subgroup `{1, 17, 28, 41}` of `(ZMod 87)ˣ`. -/
def subgroup87Order4A : Subgroup (ZMod 87)ˣ := subgroup87OfList [1, 17, 28, 41] (by decide)

/-- Second cyclic order-`4` subgroup `{1, 28, 46, 70}` of `(ZMod 87)ˣ`. -/
def subgroup87Order4B : Subgroup (ZMod 87)ˣ := subgroup87OfList [1, 28, 46, 70] (by decide)

/-- Non-cyclic Klein four-subgroup `{1, 28, 59, 86}` (`C₂ × C₂`) of `(ZMod 87)ˣ`. -/
def subgroup87Klein4 : Subgroup (ZMod 87)ˣ := subgroup87OfList [1, 28, 59, 86] (by decide)

private lemma subgroup87Order4A_def :
    subgroup87Order4A = subgroup87OfList [1, 17, 28, 41] (by decide) := rfl

private lemma subgroup87Order4B_def :
    subgroup87Order4B = subgroup87OfList [1, 28, 46, 70] (by decide) := rfl

private lemma subgroup87Klein4_def :
    subgroup87Klein4 = subgroup87OfList [1, 28, 59, 86] (by decide) := rfl

/-- Explicit `Fintype` instance on `subgroup87Order4A`. -/
noncomputable instance instFintypeSubgroup87Order4A : Fintype subgroup87Order4A :=
  Fintype.ofFinite subgroup87Order4A

/-- Explicit `Fintype` instance on `subgroup87Order4B`. -/
noncomputable instance instFintypeSubgroup87Order4B : Fintype subgroup87Order4B :=
  Fintype.ofFinite subgroup87Order4B

/-- Explicit `Fintype` instance on `subgroup87Klein4`. -/
noncomputable instance instFintypeSubgroup87Klein4 : Fintype subgroup87Klein4 :=
  Fintype.ofFinite subgroup87Klein4

/-- Membership characterizations of all three order-`4` subgroups of `(ZMod 87)ˣ`. -/
theorem mem_subgroup87Order4_iff_val {u : (ZMod 87)ˣ} :
    (u ∈ subgroup87Order4A ↔ (u : ZMod 87).val ∈ [1, 17, 28, 41]) ∧
      (u ∈ subgroup87Order4B ↔ (u : ZMod 87).val ∈ [1, 28, 46, 70]) ∧
      (u ∈ subgroup87Klein4 ↔ (u : ZMod 87).val ∈ [1, 28, 59, 86]) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Cardinality of `subgroup87Order4A`. -/
theorem card_subgroup87Order4A : Fintype.card subgroup87Order4A = 4 :=
  card_of_eq_subgroup87OfList (by decide) subgroup87Order4A_def

/-- Cardinality of `subgroup87Order4B`. -/
theorem card_subgroup87Order4B : Fintype.card subgroup87Order4B = 4 :=
  card_of_eq_subgroup87OfList (by decide) subgroup87Order4B_def

/-- Cardinality of `subgroup87Klein4`. -/
theorem card_subgroup87Klein4 : Fintype.card subgroup87Klein4 = 4 :=
  card_of_eq_subgroup87OfList (by decide) subgroup87Klein4_def

/-- The three order-`4` subgroups of `(ZMod 87)ˣ` are pairwise distinct. -/
theorem subgroup87_order4_pairwise_ne :
    subgroup87Order4A ≠ subgroup87Order4B ∧
      subgroup87Order4A ≠ subgroup87Klein4 ∧
      subgroup87Order4B ≠ subgroup87Klein4 :=
  ⟨subgroup87OfList_ne_of_mem_notMem (by decide) (by decide) (a := 17) (by decide) (by decide),
   subgroup87OfList_ne_of_mem_notMem (by decide) (by decide) (a := 17) (by decide) (by decide),
   subgroup87OfList_ne_of_mem_notMem (by decide) (by decide) (a := 46) (by decide) (by decide)⟩

private lemma le_of_pow_mem_87 {H : Subgroup (ZMod 87)ˣ} {u : (ZMod 87)ˣ} (hu : u ∈ H)
    {a : ℕ} (ha : (u : ZMod 87).val = a) {L : List ℕ} (hL : checkSubgroup87List L = true)
    (hcov : ∀ v ∈ L, v = 1 ∨ v = a ∨ v = (a * a) % 87 ∨ v = (a * a * a) % 87) :
    subgroup87OfList L hL ≤ H := by
  intro w hw
  change (w : ZMod 87).val ∈ L at hw
  have hw_eq : w = 1 ∨ w = u ∨ w = u ^ 2 ∨ w = u ^ 3 := by
    have hcast : ∀ k : ℕ, ((u ^ k : (ZMod 87)ˣ) : ZMod 87).val = (a ^ k) % 87 := fun k ↦ by
      rw [Units.val_pow_eq_pow_val, ← ZMod.natCast_zmod_val (u : ZMod 87), ha,
        ← Nat.cast_pow, ZMod.val_natCast]
    rcases hcov _ hw with h1 | ha1 | ha2 | ha3
    · exact Or.inl (Units.ext (ZMod.val_injective 87 h1))
    · exact Or.inr (Or.inl (Units.ext (ZMod.val_injective 87 (ha1.trans ha.symm))))
    · refine Or.inr (Or.inr (Or.inl (Units.ext (ZMod.val_injective 87 ?_))))
      rw [hcast 2, pow_two]; exact ha2
    · refine Or.inr (Or.inr (Or.inr (Units.ext (ZMod.val_injective 87 ?_))))
      rw [hcast 3, pow_succ, pow_two]; exact ha3
  rcases hw_eq with rfl | rfl | rfl | rfl
  exacts [H.one_mem, hu, H.pow_mem hu 2, H.pow_mem hu 3]

/-- Complete classification of order-`4` subgroups of `(ZMod 87)ˣ`: there are precisely three,
namely `subgroup87Order4A = {1, 17, 28, 41}`, `subgroup87Order4B = {1, 28, 46, 70}`, and
`subgroup87Klein4 = {1, 28, 59, 86}`. -/
theorem card_eq_four_iff_subgroup87 (H : Subgroup (ZMod 87)ˣ) [Fintype H] :
    Fintype.card H = 4 ↔
      H = subgroup87Order4A ∨ H = subgroup87Order4B ∨ H = subgroup87Klein4 := by
  refine ⟨fun hcard ↦ ?_, fun hH ↦ ?_⟩
  · have hdec : ∀ v : Fin 87, (v.val ^ 4) % 87 = 1 →
        v.val ∈ [1, 17, 28, 41, 46, 59, 70, 86] := by decide
    have hsub8 : ∀ u ∈ H, (u : ZMod 87).val ∈ [1, 17, 28, 41, 46, 59, 70, 86] := fun u hu ↦ by
      have hpow := val_pow_mod_eq_one_of_mem u hu
      rw [hcard] at hpow
      exact hdec ⟨(u : ZMod 87).val, ZMod.val_lt _⟩ hpow
    by_cases hA : ∃ u ∈ H, (u : ZMod 87).val = 17 ∨ (u : ZMod 87).val = 41
    · rw [subgroup87Order4A_def]
      rcases hA with ⟨u, hu, h17 | h41⟩
      · refine Or.inl (subgroup87OfList_eq_of_ge_card _ _ ?_ hcard)
        exact le_of_pow_mem_87 hu h17 (by decide) (by decide)
      · refine Or.inl (subgroup87OfList_eq_of_ge_card _ _ ?_ hcard)
        exact le_of_pow_mem_87 hu h41 (by decide) (by decide)
    · by_cases hB : ∃ u ∈ H, (u : ZMod 87).val = 46 ∨ (u : ZMod 87).val = 70
      · rw [subgroup87Order4B_def]
        rcases hB with ⟨u, hu, h46 | h70⟩
        · refine Or.inr (Or.inl (subgroup87OfList_eq_of_ge_card _ _ ?_ hcard))
          exact le_of_pow_mem_87 hu h46 (by decide) (by decide)
        · refine Or.inr (Or.inl (subgroup87OfList_eq_of_ge_card _ _ ?_ hcard))
          exact le_of_pow_mem_87 hu h70 (by decide) (by decide)
      · rw [subgroup87Klein4_def]
        refine Or.inr (Or.inr (subgroup87OfList_eq_of_le_card _ _ (fun u hu ↦ ?_) hcard))
        have hu8 := hsub8 u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu8
        rcases hu8 with h1 | h17 | h28 | h41 | h46 | h59 | h70 | h86
        · change (u : ZMod 87).val ∈ [1, 28, 59, 86]; simp [h1]
        · exact absurd ⟨u, hu, Or.inl h17⟩ hA
        · change (u : ZMod 87).val ∈ [1, 28, 59, 86]; simp [h28]
        · exact absurd ⟨u, hu, Or.inr h41⟩ hA
        · exact absurd ⟨u, hu, Or.inl h46⟩ hB
        · change (u : ZMod 87).val ∈ [1, 28, 59, 86]; simp [h59]
        · exact absurd ⟨u, hu, Or.inr h70⟩ hB
        · change (u : ZMod 87).val ∈ [1, 28, 59, 86]; simp [h86]
  · rcases hH with rfl | rfl | rfl
    · convert card_subgroup87Order4A
    · convert card_subgroup87Order4B
    · convert card_subgroup87Klein4

private lemma isCyclic_subgroup87_of_order_four {L : List ℕ} (hL : checkSubgroup87List L = true)
    (hlen : L.length = 4) {a : ℕ} (ha : a ∈ L) (hsq : (a * a) % 87 ≠ 1) :
    IsCyclic (subgroup87OfList L hL) := by
  let inst : Fintype (subgroup87OfList L hL) := Fintype.ofFinite _
  rw [isCyclic_iff_exists_orderOf_eq_natCard, Nat.card_eq_fintype_card,
    card_subgroup87OfList_eq hL, hlen]
  let u : (ZMod 87)ˣ := unitOfMem87 L hL a ha
  have hu : u ∈ subgroup87OfList L hL := by
    change ((u : (ZMod 87)ˣ) : ZMod 87).val ∈ L; rw [val_unitOfMem87]; exact ha
  let g : subgroup87OfList L hL := ⟨u, hu⟩
  refine ⟨g, ?_⟩
  have hg4 : g ^ 4 = 1 := by
    have hcard4 : Fintype.card (subgroup87OfList L hL) = 4 := by
      rw [card_subgroup87OfList_eq hL, hlen]
    exact hcard4 ▸ pow_card_eq_one
  have hord_dvd : orderOf g ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr hg4
  have hg2 : g ^ 2 ≠ 1 := fun h2 ↦ hsq <| by
    have hu2_eq : u ^ 2 = 1 := congrArg Subtype.val h2
    have hu2 : ((u ^ 2 : (ZMod 87)ˣ) : ZMod 87).val = 1 := by
      have hv1 : (1 : ZMod 87).val = 1 := rfl
      simpa [hv1] using congrArg (fun x : (ZMod 87)ˣ ↦ (x : ZMod 87).val) hu2_eq
    rw [Units.val_pow_eq_pow_val, pow_two, ← ZMod.natCast_zmod_val (u : ZMod 87),
      val_unitOfMem87, ← Nat.cast_mul, ZMod.val_natCast] at hu2
    exact hu2
  have hpos : 0 < orderOf g := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hord_dvd
  have hne1 : orderOf g ≠ 1 := fun h1 ↦ hg2 (by simp [orderOf_eq_one_iff.mp h1])
  have hne2 : orderOf g ≠ 2 := fun h2 ↦ hg2 (h2 ▸ pow_orderOf_eq_one g)
  have hne3 : orderOf g ≠ 3 := fun h3 ↦ by rw [h3] at hord_dvd; norm_num at hord_dvd
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hord_dvd
  omega

/-- The order-`4` subgroup `subgroup87Order4A = {1, 17, 28, 41}` is cyclic. -/
theorem isCyclic_subgroup87Order4A : IsCyclic subgroup87Order4A :=
  isCyclic_subgroup87_of_order_four (by decide) rfl (a := 17) (by decide) (by decide)

/-- The order-`4` subgroup `subgroup87Order4B = {1, 28, 46, 70}` is cyclic. -/
theorem isCyclic_subgroup87Order4B : IsCyclic subgroup87Order4B :=
  isCyclic_subgroup87_of_order_four (by decide) rfl (a := 46) (by decide) (by decide)

/-- The Klein four-subgroup `subgroup87Klein4 = {1, 28, 59, 86}` has exponent `2` and is not
cyclic. -/
theorem not_isCyclic_subgroup87Klein4 : ¬ IsCyclic subgroup87Klein4 := by
  intro hcyc
  rw [isCyclic_iff_exists_orderOf_eq_natCard, Nat.card_eq_fintype_card,
    card_subgroup87Klein4] at hcyc
  rcases hcyc with ⟨g, hg⟩
  have hmem : (g.1 : ZMod 87).val ∈ [1, 28, 59, 86] := g.2
  have hsq : ∀ v ∈ [1, 28, 59, 86], (v * v) % 87 = 1 := by decide
  have hv1 : (((1 : subgroup87Klein4).1 : (ZMod 87)ˣ) : ZMod 87).val = 1 := rfl
  have hg2 : g ^ 2 = 1 := Subtype.ext <| Units.ext <| ZMod.val_injective 87 <| by
    simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, hv1]
    rw [pow_two, ← ZMod.natCast_zmod_val (g.1 : ZMod 87), ← Nat.cast_mul, ZMod.val_natCast,
      hsq _ hmem]
  have hle : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one (by decide) hg2
  change orderOf g = 4 at hg
  omega

/-- Compiling counterexample refuting the assertion in `main.tex:789` (`arXiv:2101.03116v3`) that
`{1, 17, 28, 41}` and `{1, 28, 46, 70}` are the only subgroups of `(ZMod 87)ˣ` of order `4`:
`subgroup87Klein4 = {1, 28, 59, 86}` is a genuine third subgroup of order `4` (non-cyclic). -/
theorem erratum_subgroup87_order_four_not_only_two :
    Fintype.card subgroup87Klein4 = 4 ∧
      subgroup87Klein4 ≠ subgroup87Order4A ∧
      subgroup87Klein4 ≠ subgroup87Order4B ∧
      ¬ IsCyclic subgroup87Klein4 :=
  ⟨card_subgroup87Klein4, subgroup87_order4_pairwise_ne.2.1.symm,
    subgroup87_order4_pairwise_ne.2.2.symm, not_isCyclic_subgroup87Klein4⟩

/-- Sharp repair of `main.tex:789`: a subgroup `H ≤ (ZMod 87)ˣ` is cyclic of order `4` if and
only if `H` is one of `subgroup87Order4A = {1, 17, 28, 41}` or
`subgroup87Order4B = {1, 28, 46, 70}`. -/
theorem card_eq_four_and_isCyclic_iff_subgroup87 (H : Subgroup (ZMod 87)ˣ) [Fintype H] :
    Fintype.card H = 4 ∧ IsCyclic H ↔ H = subgroup87Order4A ∨ H = subgroup87Order4B := by
  refine ⟨fun ⟨hcard, hcyc⟩ ↦ ?_, fun hH ↦ ?_⟩
  · rcases (card_eq_four_iff_subgroup87 H).mp hcard with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hcyc not_isCyclic_subgroup87Klein4
  · rcases hH with rfl | rfl
    · exact ⟨by convert card_subgroup87Order4A, isCyclic_subgroup87Order4A⟩
    · exact ⟨by convert card_subgroup87Order4B, isCyclic_subgroup87Order4B⟩

end Papers.arxiv_2101_03116

end
