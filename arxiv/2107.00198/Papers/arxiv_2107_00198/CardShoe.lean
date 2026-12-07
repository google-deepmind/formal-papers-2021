module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stewart N. Ethier, "Bertrand's analysis of
   baccarat", arXiv:2107.00198 (v6), https://arxiv.org/abs/2107.00198. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00198.PayoffDefs
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Six-Deck Shoe and Card Denomination Distributions for Baccarat

This module connects the physical six-deck, 52-card shoe and 13-denomination card valuation of
Section 1 (`main.tex:44, 78, 111`) with the canonical uniform
probability mass function `PMF.uniformFintype` (`PaperLib.InformationTheory.Entropy.Shannon`),
the single- and two-card distributions `cardPMF` and `twoCardPMF`
(`Papers/arxiv_2107_00198/Defs.lean`), and the payoff functionals `playerFivePayoff` and
`fullGamePayoff` (`Papers/arxiv_2107_00198/PayoffDefs.lean`).

## Main declarations

- `Papers.arxiv_2107_00198.cardDenomValue`: baccarat point value in `Fin 10` assigned to each
  of the 13 denominations `Fin 13` (`A` $\mapsto 1$, `2..9` $\mapsto 2..9$, `10, J, Q, K`
  $\mapsto 0$).
- `Papers.arxiv_2107_00198.shoeCardValue`: baccarat point value of a card in the six-deck shoe
  `Fin 6 × Fin 4 × Fin 13`, independent of deck index and suit.
- `Papers.arxiv_2107_00198.map_uniform_denom_eq_cardPMF`: pushing forward
  `PMF.uniformFintype (Fin 13)` along `cardDenomValue` yields `cardPMF`.
- `Papers.arxiv_2107_00198.map_uniform_multiShoe_denom`: projecting
  `PMF.uniformFintype (Fin n × Fin m × Fin 13)` onto the denomination coordinate yields
  `PMF.uniformFintype (Fin 13)`.
- `Papers.arxiv_2107_00198.map_uniform_shoe_eq_cardPMF`: pushing forward
  `PMF.uniformFintype (Fin 6 × Fin 4 × Fin 13)` along `shoeCardValue` yields `cardPMF`.
- `Papers.arxiv_2107_00198.twoCardPMF_eq_shoe_conv`: pushing forward two independent uniform
  draws from `PMF.uniformFintype (Fin 6 × Fin 4 × Fin 13)` along
  `fun c₁ c₂ ↦ modTenFin (shoeCardValue c₁) (shoeCardValue c₂)` yields `twoCardPMF`.
- `Papers.arxiv_2107_00198.twoCardPMF_toReal`: real-valued evaluation of `twoCardPMF`.
- `Papers.arxiv_2107_00198.playerFivePayoff_eq_pmf_expectation` and
  `Papers.arxiv_2107_00198.fullGamePayoff_eq_pmf_expectation`: real-valued expectation
  representations of `playerFivePayoff` and `fullGamePayoff` in terms of `cardPMF` and
  `twoCardPMF`.

## Source correspondence

- Section 1 (`main.tex:44`): six 52-card decks mixed together; denominations `A`, `2..9`, `10`,
  `J`, `Q`, `K` take values `1`, `2..9`, `0`, `0`, `0`, `0`, respectively, with suits irrelevant.
- Section 2 (`main.tex:78, 111, 131-139`): with-replacement single-card distribution $p(i)$,
  two-card distribution $q(j)$, and conditional payoff functionals $A_{u,v}(f)$.
- Section 4 (`main.tex:283-293`): full-coup payoff functional $\overline{A}_{u,D}(f)$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00198

/-! ### Card denominations and the six-deck shoe -/

/-- Baccarat point value in `Fin 10` of a card denomination `d : Fin 13`: Ace (`0`) has value `1`,
denominations `2..9` (`1..8`) have values `2..9`, and `10, J, Q, K` (`9..12`) have value `0`. -/
@[expose] def cardDenomValue (d : Fin 13) : Fin 10 :=
  if h : d.val < 9 then ⟨d.val + 1, by omega⟩ else 0

/-- Definitional equality for `cardDenomValue`. -/
theorem cardDenomValue_def :
    cardDenomValue = fun d : Fin 13 ↦ if h : d.val < 9 then ⟨d.val + 1, by omega⟩ else 0 :=
  rfl

/-- Evaluation formula for `cardDenomValue`. -/
@[simp, grind =]
theorem cardDenomValue_apply (d : Fin 13) :
    cardDenomValue d = if h : d.val < 9 then ⟨d.val + 1, by omega⟩ else 0 :=
  rfl

/-- Ace (`0 : Fin 13`) has baccarat value `1`. -/
theorem cardDenomValue_zero : cardDenomValue 0 = 1 := by
  simp

/-- Denominations `0..8` (`A` through `9`) have baccarat value `d.val + 1`. -/
theorem cardDenomValue_of_lt_nine (d : Fin 13) (h : d.val < 9) :
    cardDenomValue d = ⟨d.val + 1, by omega⟩ := by
  simp [h]

/-- Denominations `9..12` (`10`, `J`, `Q`, `K`) have baccarat value `0`. -/
theorem cardDenomValue_of_nine_le (d : Fin 13) (h : 9 ≤ d.val) :
    cardDenomValue d = 0 := by
  simp [not_lt.mpr h]

/-- Characterization of denominations with baccarat value `0`. -/
theorem cardDenomValue_eq_zero_iff (d : Fin 13) :
    cardDenomValue d = 0 ↔ 9 ≤ d.val := by
  rw [cardDenomValue_apply]
  split_ifs with h
  · constructor
    · intro hEq
      have hVal : d.val + 1 = 0 := congrArg Fin.val hEq
      omega
    · intro hGe
      omega
  · exact ⟨fun _ ↦ Nat.not_lt.mp h, fun _ ↦ rfl⟩

/-- Baccarat point value of a card `(deck, suit, denom)` in the six-deck 52-card shoe
`Fin 6 × Fin 4 × Fin 13`; deck index and suit are irrelevant. -/
@[expose] def shoeCardValue (c : Fin 6 × Fin 4 × Fin 13) : Fin 10 :=
  cardDenomValue c.2.2

/-- Definitional equality for `shoeCardValue`. -/
theorem shoeCardValue_def :
    shoeCardValue = fun c : Fin 6 × Fin 4 × Fin 13 ↦ cardDenomValue c.2.2 :=
  rfl

/-- Evaluation formula for `shoeCardValue`. -/
@[simp, grind =]
theorem shoeCardValue_apply (c : Fin 6 × Fin 4 × Fin 13) :
    shoeCardValue c = cardDenomValue c.2.2 :=
  rfl

/-! ### Uniform shoe pushforwards to `cardPMF` -/

private theorem sum_univ_thirteen {α : Type*} [AddCommMonoid α] (f : Fin 13 → α) :
    ∑ d : Fin 13, f d =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]
  rfl

private theorem inv_thirteen_eq_ofReal :
    (13 : ENNReal)⁻¹ = ENNReal.ofReal ((1 / 13 : ℚ) : ℝ) := by
  have h13 : ((13 : ℚ) : ℝ) = (13 : ℝ) := by norm_num
  rw [Rat.cast_div, Rat.cast_one, h13, one_div,
    ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- Pushing forward the uniform distribution on the 13 card denominations `Fin 13` along
`cardDenomValue` yields the single-card distribution `cardPMF`. -/
theorem map_uniform_denom_eq_cardPMF :
    (PMF.uniformFintype (Fin 13)).map cardDenomValue = cardPMF := by
  ext i
  rw [PMF.map_apply, tsum_fintype, cardPMF_apply]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
    inv_thirteen_eq_ofReal]
  fin_cases i <;>
    (simp only [sum_univ_thirteen, cardDenomValue_apply, cardWeight_apply]
     norm_num [← ENNReal.ofReal_add])

/-- Projecting the uniform distribution on a multi-deck multi-suit shoe `Fin n × Fin m × Fin 13`
onto the denomination coordinate yields the uniform distribution on `Fin 13`. -/
theorem map_uniform_multiShoe_denom (n m : ℕ) [NeZero n] [NeZero m] :
    (PMF.uniformFintype (Fin n × Fin m × Fin 13)).map (fun c ↦ c.2.2) =
      PMF.uniformFintype (Fin 13) := by
  ext d
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  simp only [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_fin,
    Fintype.sum_prod_type, Nat.cast_mul, Nat.cast_ofNat]
  trans ∑ _ : Fin n, ∑ _ : Fin m, ((n : ENNReal) * ((m : ENNReal) * 13))⁻¹
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    refine (Fintype.sum_eq_single d ?_).trans ?_
    · intro x hx; split_ifs with h <;> [exact absurd h.symm hx; rfl]
    · split_ifs with h <;> [rfl; exact absurd rfl h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.mul_inv (a := (n : ENNReal)) (b := (m : ENNReal) * 13)
      (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne n))) (Or.inl (ENNReal.natCast_ne_top n)),
    ENNReal.mul_inv (a := (m : ENNReal)) (b := (13 : ENNReal))
      (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne m))) (Or.inl (ENNReal.natCast_ne_top m))]
  have hn : (n : ENNReal) * (n : ENNReal)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)
  have hm : (m : ENNReal) * (m : ENNReal)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)
  calc
    (n : ENNReal) * ((m : ENNReal) * ((n : ENNReal)⁻¹ * ((m : ENNReal)⁻¹ * (13 : ENNReal)⁻¹)))
      = ((n : ENNReal) * (n : ENNReal)⁻¹) * ((m : ENNReal) * (m : ENNReal)⁻¹) *
          (13 : ENNReal)⁻¹ := by ring
    _ = (13 : ENNReal)⁻¹ := by rw [hn, hm, one_mul, one_mul]

/-- Pushing forward the uniform distribution on the six-deck 52-card shoe `Fin 6 × Fin 4 × Fin 13`
along `shoeCardValue` yields the single-card distribution `cardPMF`. -/
theorem map_uniform_shoe_eq_cardPMF :
    (PMF.uniformFintype (Fin 6 × Fin 4 × Fin 13)).map shoeCardValue = cardPMF := by
  have hcomp : shoeCardValue = cardDenomValue ∘ (fun c : Fin 6 × Fin 4 × Fin 13 ↦ c.2.2) := rfl
  rw [hcomp, ← PMF.map_comp, map_uniform_multiShoe_denom 6 4, map_uniform_denom_eq_cardPMF]

/-- Pushing forward two independent uniform draws from the six-deck 52-card shoe
`Fin 6 × Fin 4 × Fin 13` along `fun c₁ c₂ ↦ modTenFin (shoeCardValue c₁) (shoeCardValue c₂)`
equals `twoCardPMF`. -/
theorem twoCardPMF_eq_shoe_conv :
    twoCardPMF =
      (PMF.uniformFintype (Fin 6 × Fin 4 × Fin 13)).bind fun c₁ ↦
        (PMF.uniformFintype (Fin 6 × Fin 4 × Fin 13)).map fun c₂ ↦
          modTenFin (shoeCardValue c₁) (shoeCardValue c₂) := by
  rw [twoCardPMF_eq_bind_map, ← map_uniform_shoe_eq_cardPMF, PMF.bind_map]
  simp only [Function.comp_def, PMF.map_comp]

/-! ### Real-valued PMF expectation representations of payoff functionals -/

/-- Real-valued evaluation of `twoCardPMF` at `j : Fin 10`. -/
theorem twoCardPMF_toReal (j : Fin 10) : (twoCardPMF j).toReal = twoCardWeight j := by
  rw [twoCardPMF_apply, ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (twoCardWeight_nonneg j))]

/-- Real-valued expectation formula for `playerFivePayoff` expressed directly in terms of the
canonical `PMF` probabilities `(twoCardPMF _).toReal` and `(cardPMF _).toReal`. -/
theorem playerFivePayoff_eq_pmf_expectation (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℚ) :
    (playerFivePayoff u D f : ℝ) =
      if u = 0 then
        (∑ j : Fin 8,
          if D j none then
            ∑ l : Fin 10,
              (f (5 - modTen (j.val + l.val)) : ℝ) *
                (twoCardPMF ⟨j.val, by omega⟩).toReal * (cardPMF l).toReal
          else
            (f (5 - (j.val : ℤ)) : ℝ) * (twoCardPMF ⟨j.val, by omega⟩).toReal) /
          (∑ j : Fin 8, (twoCardPMF ⟨j.val, by omega⟩).toReal)
      else
        (∑ j : Fin 8, ∑ k : Fin 10,
          if D j (some k) then
            ∑ l : Fin 10,
              (f (modTen (5 + k.val) - modTen (j.val + l.val)) : ℝ) *
                (twoCardPMF ⟨j.val, by omega⟩).toReal * (cardPMF k).toReal * (cardPMF l).toReal
          else
            (f (modTen (5 + k.val) - (j.val : ℤ)) : ℝ) *
              (twoCardPMF ⟨j.val, by omega⟩).toReal * (cardPMF k).toReal) /
          (∑ j : Fin 8, (twoCardPMF ⟨j.val, by omega⟩).toReal) := by
  simp only [twoCardPMF_toReal, cardPMF_toReal]
  rw [playerFivePayoff_def, nonNaturalWeight_def]
  simp only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_div, Rat.cast_sum, Rat.cast_mul]

/-- Real-valued expectation formula for `fullGamePayoff` expressed directly in terms of the
canonical `PMF` probabilities `(twoCardPMF i).toReal`, `(twoCardPMF j).toReal`,
`(cardPMF k).toReal`, and `(cardPMF l).toReal`. -/
theorem fullGamePayoff_eq_pmf_expectation (u : Fin 2) (D : BankerStrategy) (f : ℤ → ℚ) :
    (fullGamePayoff u D f : ℝ) =
      ∑ i : Fin 10, ∑ j : Fin 10,
        (twoCardPMF i).toReal * (twoCardPMF j).toReal *
          if h : i.val < 8 ∧ j.val < 8 then
            if i.val ≤ 4 + u.val then
              ∑ k : Fin 10, (cardPMF k).toReal *
                (if D ⟨j.val, h.2⟩ (some k) then
                  ∑ l : Fin 10, (cardPMF l).toReal *
                    (f (modTen (i.val + k.val) - modTen (j.val + l.val)) : ℝ)
                else
                  (f (modTen (i.val + k.val) - (j.val : ℤ)) : ℝ))
            else
              if D ⟨j.val, h.2⟩ none then
                ∑ l : Fin 10, (cardPMF l).toReal *
                  (f ((i.val : ℤ) - modTen (j.val + l.val)) : ℝ)
              else
                (f ((i.val : ℤ) - j.val) : ℝ)
          else
            (f ((i.val : ℤ) - j.val) : ℝ) := by
  simp only [twoCardPMF_toReal, cardPMF_toReal]
  rw [fullGamePayoff_def]
  simp only [nonNaturalDealPayoff_def, apply_dite (Rat.cast : ℚ → ℝ),
    apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_sum, Rat.cast_mul]

end Papers.arxiv_2107_00198
