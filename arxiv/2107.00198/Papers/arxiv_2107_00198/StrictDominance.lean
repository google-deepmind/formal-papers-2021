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

public import Papers.arxiv_2107_00198.BestResponse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strict Dominance Elimination in $2 \times 2^{88}$ Baccarat Chemin de Fer

This module builds on `Papers.arxiv_2107_00198.BestResponse` to formalize strict-dominance
elimination in the $2 \times 2^{88}$ game of baccarat chemin de fer from Section 2 of Stewart N.
Ethier, *Bertrand's analysis of baccarat* (`arXiv:2107.00198v6`, `main.tex:128`), reducing
Banker's $2^{88}$ pure strategies to the $2^4 = 16$ strategies that agree with the $84$ common
entries of $\bm{D}_0$ and $\bm{D}_1$.

## Main declarations

- `Papers.arxiv_2107_00198.card_bankerStrategy` and
  `Papers.arxiv_2107_00198.card_playerStrategy_mul_bankerStrategy`: exact pure-strategy counts
  `2` for Player and `2 ^ 88` for Banker.
- `Papers.arxiv_2107_00198.undominatedProjection`: projection of any `BankerStrategy` onto the
  $16$-element undominated set by fixing the $84$ entries where $\bm{D}_0$ and $\bm{D}_1$ agree.
- `Papers.arxiv_2107_00198.strictlyDominated_of_not_agree_common`: strict payoff improvement for
  Banker (and strict loss for Player) against both `u = 0` and `u = 1` whenever a strategy differs
  from `bestResponseMatrix 0` on any common entry.
- `Papers.arxiv_2107_00198.strictlyDominatesOn_undominatedProjection`: canonical
  `GameTheory.StrictlyDominatesOn` formulation in `GameTheory.zeroSumPayoff`.
- `Papers.arxiv_2107_00198.strictlyDominatesOn_const_false`: non-vacuity witness showing that
  the constant-stand strategy `fun _ _ ↦ false` is strictly dominated by its projection.
- `Papers.arxiv_2107_00198.card_undominatedBankerStrategies`: exact count `2 ^ 4 = 16` of
  surviving undominated Banker pure strategies.

## Source correspondence

- Section 2 (`main.tex:128`): reduction of the $2 \times 2^{88}$ normal-form game to
  $2 \times 2^4$ by elimination of strictly dominated pure strategies.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_00198

/-! ### Strict dominance elimination in the $2 \times 2^{88}$ game (`main.tex:128`) -/

/-- Exact count of Banker pure strategies in the $2 \times 2^{88}$ game (`main.tex:128`):
`Fintype.card BankerStrategy = 2 ^ 88`. -/
theorem card_bankerStrategy : Fintype.card BankerStrategy = 2 ^ 88 := by
  change Fintype.card (Fin 8 → Option (Fin 10) → Bool) = 2 ^ 88
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_option, Fintype.card_fin]
  norm_num

/-- Exact pure-strategy counts for both players in the $2 \times 2^{88}$ game (`main.tex:128`):
Player has `2` pure strategies (`Fin 2`) and Banker has `2 ^ 88` pure strategies. -/
theorem card_playerStrategy_mul_bankerStrategy :
    Fintype.card (Fin 2) = 2 ∧ Fintype.card BankerStrategy = 2 ^ 88 :=
  ⟨Fintype.card_fin 2, card_bankerStrategy⟩

/-- Projection of a Banker pure strategy `D` onto the $16$-element undominated set
(`main.tex:128`), keeping `D`'s choices on the four contested entries
`{(3, 9), (4, 1), (5, 4), (6, none)}` and setting all other $84$ entries to the common
value `bestResponseMatrix 0 j k = bestResponseMatrix 1 j k`. -/
def undominatedProjection (D : BankerStrategy) : BankerStrategy :=
  fun j k ↦
    if (j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
        (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none) then
      D j k
    else
      bestResponseMatrix 0 j k

/-- Definitional equality for `undominatedProjection`. -/
theorem undominatedProjection_def (D : BankerStrategy) :
    undominatedProjection D =
      fun j k ↦
        if (j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
            (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none) then
          D j k
        else
          bestResponseMatrix 0 j k := by
  rfl

/-- Entrywise evaluation formula for `undominatedProjection`. -/
@[simp, grind =]
theorem undominatedProjection_apply (D : BankerStrategy) (j : Fin 8) (k : Option (Fin 10)) :
    undominatedProjection D j k =
      if (j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
          (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none) then
        D j k
      else
        bestResponseMatrix 0 j k := by
  rfl

private lemma bestResponseMatrix_eq_zero_of_not_diff {j : Fin 8} {k : Option (Fin 10)}
    (h : ¬((j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
      (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none))) (u : Fin 2) :
    bestResponseMatrix u j k = bestResponseMatrix 0 j k := by
  fin_cases u
  · rfl
  · by_contra hne
    exact h ((bestResponseMatrix_diff_iff j k).mp (Ne.symm hne))

private lemma fullGameBankerExp_lt_undominatedProjection (u : Fin 2) {D : BankerStrategy}
    (h : ∃ j : Fin 8, ∃ k : Option (Fin 10),
      ¬((j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
        (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none)) ∧
      D j k ≠ bestResponseMatrix 0 j k) :
    fullGameBankerExp u D < fullGameBankerExp u (undominatedProjection D) := by
  obtain ⟨j₀, k₀, hcommon₀, hne₀⟩ := h
  rw [fullGameBankerExp_eq_sum_bankerCondExp, fullGameBankerExp_eq_sum_bankerCondExp]
  refine Finset.sum_lt_sum ?_ ?_
  · intro j _
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (bankerEntryWeight_pos u j k).le
    rw [undominatedProjection_apply]
    split_ifs with hdiff
    · exact le_rfl
    · rw [← bestResponseMatrix_eq_zero_of_not_diff hdiff u]
      exact (bestResponseMatrix_isBestResponse_local u j k (D j k)).1
  · refine ⟨j₀, Finset.mem_univ j₀, Finset.sum_lt_sum ?_ ?_⟩
    · intro k _
      refine mul_le_mul_of_nonneg_left ?_ (bankerEntryWeight_pos u j₀ k).le
      rw [undominatedProjection_apply]
      split_ifs with hdiff
      · exact le_rfl
      · rw [← bestResponseMatrix_eq_zero_of_not_diff hdiff u]
        exact (bestResponseMatrix_isBestResponse_local u j₀ k (D j₀ k)).1
    · refine ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left ?_ (bankerEntryWeight_pos u j₀ k₀)⟩
      rw [undominatedProjection_apply,
        ite_eq_right_iff.mpr (fun hp ↦ False.elim (hcommon₀ hp)),
        ← bestResponseMatrix_eq_zero_of_not_diff hcommon₀ u]
      have hne_u : D j₀ k₀ ≠ bestResponseMatrix u j₀ k₀ := by
        rwa [bestResponseMatrix_eq_zero_of_not_diff hcommon₀ u]
      exact (bestResponseMatrix_isBestResponse_local u j₀ k₀ (D j₀ k₀)).2 hne_u

/-- Strict dominance in the $2 \times 2^{88}$ game (`main.tex:128`): any Banker pure strategy
`D` that disagrees with the common entries of $\bm{D}_0$ and $\bm{D}_1$ outside
`{(3, 9), (4, 1), (5, 4), (6, none)}` is strictly dominated by `undominatedProjection D` against
both Player pure strategies (`u = 0` and `u = 1`), yielding strictly higher expected profit for
Banker and strictly lower expected payoff for Player. -/
theorem strictlyDominated_of_not_agree_common {D : BankerStrategy}
    (h : ∃ j : Fin 8, ∃ k : Option (Fin 10),
      ¬((j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
        (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none)) ∧
      D j k ≠ bestResponseMatrix 0 j k) :
    (fullGameBankerExp 0 D < fullGameBankerExp 0 (undominatedProjection D) ∧
      fullGameBankerExp 1 D < fullGameBankerExp 1 (undominatedProjection D)) ∧
    (fullGameExp 0 (undominatedProjection D) < fullGameExp 0 D ∧
      fullGameExp 1 (undominatedProjection D) < fullGameExp 1 D) := by
  have hb0 := fullGameBankerExp_lt_undominatedProjection 0 h
  have hb1 := fullGameBankerExp_lt_undominatedProjection 1 h
  have hp0 : fullGameExp 0 (undominatedProjection D) < fullGameExp 0 D := by
    rw [fullGameBankerExp_apply, fullGameBankerExp_apply] at hb0
    linarith
  have hp1 : fullGameExp 1 (undominatedProjection D) < fullGameExp 1 D := by
    rw [fullGameBankerExp_apply, fullGameBankerExp_apply] at hb1
    linarith
  exact ⟨⟨hb0, hb1⟩, ⟨hp0, hp1⟩⟩

/-- Canonical `GameTheory.StrictlyDominatesOn` formulation of strict dominance in the
$2 \times 2^{88}$ game (`main.tex:128`): `undominatedProjection D` strictly dominates `D` for
Banker (player `0`) in `GameTheory.zeroSumPayoff` whenever `D` disagrees with the common entries
of $\bm{D}_0$ and $\bm{D}_1$ outside `{(3, 9), (4, 1), (5, 4), (6, none)}`. -/
theorem strictlyDominatesOn_undominatedProjection {D : BankerStrategy}
    (h : ∃ j : Fin 8, ∃ k : Option (Fin 10),
      ¬((j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
        (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none)) ∧
      D j k ≠ bestResponseMatrix 0 j k) :
    GameTheory.StrictlyDominatesOn
      (fun _ ↦ Set.univ)
      (GameTheory.zeroSumPayoff (fun D' (v : Fin 2) ↦ (fullGameExp v D' : ℝ)))
      0 (undominatedProjection D) D := by
  refine GameTheory.strictlyDominatesOn_iff.mpr ⟨Set.mem_univ _, Set.mem_univ _, fun x _ ↦ ?_⟩
  let u : Fin 2 := x 1
  let d' : GameTheory.twoPlayerSpace BankerStrategy (Fin 2) 0 := D
  let p' : GameTheory.twoPlayerSpace BankerStrategy (Fin 2) 0 := undominatedProjection D
  have h0_D : Function.update x 0 d' 0 = D := Function.update_self 0 d' x
  have h1_D : Function.update x 0 d' 1 = u :=
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) d' x
  have h0_P : Function.update x 0 p' 0 = undominatedProjection D :=
    Function.update_self 0 p' x
  have h1_P : Function.update x 0 p' 1 = u :=
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) p' x
  change
    GameTheory.zeroSumPayoff (fun D' (v : Fin 2) ↦ (fullGameExp v D' : ℝ)) 0
        (Function.update x 0 d') <
      GameTheory.zeroSumPayoff (fun D' (v : Fin 2) ↦ (fullGameExp v D' : ℝ)) 0
        (Function.update x 0 p')
  rw [GameTheory.zeroSumPayoff_zero, GameTheory.zeroSumPayoff_zero,
    h0_D, h1_D, h0_P, h1_P, neg_lt_neg_iff]
  have hb := fullGameBankerExp_lt_undominatedProjection u h
  rw [fullGameBankerExp_apply, fullGameBankerExp_apply, neg_lt_neg_iff] at hb
  exact_mod_cast hb

/-- Non-vacuity witness for strict dominance: the constant-stand Banker strategy `fun _ _ ↦ false`
disagrees with `bestResponseMatrix 0` at the common entry `(0, none)` (where `explicitD0` draws)
and is therefore strictly dominated by `undominatedProjection (fun _ _ ↦ false)`. -/
theorem strictlyDominatesOn_const_false :
    GameTheory.StrictlyDominatesOn
      (fun _ ↦ Set.univ)
      (GameTheory.zeroSumPayoff (fun D' (v : Fin 2) ↦ (fullGameExp v D' : ℝ)))
      0 (undominatedProjection (fun _ _ ↦ false)) (fun _ _ ↦ false) := by
  refine strictlyDominatesOn_undominatedProjection ⟨0, none, ?_, ?_⟩
  · decide
  · rw [bestResponseMatrix_zero_eq, explicitD0_none]
    decide

/-- Exact count of undominated Banker pure strategies surviving strict-dominance elimination in
the $2 \times 2^{88}$ game (`main.tex:128`): fixing the $84$ common entries leaves $2^4 = 16$
pure strategies parameterized by the four contested entries `(3, 9)`, `(4, 1)`, `(5, 4)`, and
`(6, none)`. -/
theorem card_undominatedBankerStrategies :
    Fintype.card {D : BankerStrategy // ∀ j k,
      ¬((j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
        (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none)) →
      D j k = bestResponseMatrix 0 j k} = 2 ^ 4 := by
  let e :
      {D : BankerStrategy // ∀ j k,
        ¬((j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
          (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none)) →
        D j k = bestResponseMatrix 0 j k} ≃
      Bool × Bool × Bool × Bool :=
    { toFun := fun ⟨D, _⟩ ↦ (D 3 (some 9), D 4 (some 1), D 5 (some 4), D 6 none)
      invFun := fun ⟨b1, b2, b3, b4⟩ ↦
        ⟨fun j k ↦
          if j = 3 ∧ k = some 9 then b1
          else if j = 4 ∧ k = some 1 then b2
          else if j = 5 ∧ k = some 4 then b3
          else if j = 6 ∧ k = none then b4
          else bestResponseMatrix 0 j k,
         by
          intro j k h
          have h1 : ¬(j = 3 ∧ k = some 9) := fun hp ↦ h (Or.inl hp)
          have h2 : ¬(j = 4 ∧ k = some 1) := fun hp ↦ h (Or.inr (Or.inl hp))
          have h3 : ¬(j = 5 ∧ k = some 4) := fun hp ↦ h (Or.inr (Or.inr (Or.inl hp)))
          have h4 : ¬(j = 6 ∧ k = none) := fun hp ↦ h (Or.inr (Or.inr (Or.inr hp)))
          simp [h1, h2, h3, h4]⟩
      left_inv := by
        rintro ⟨D, hD⟩
        ext j k
        by_cases h1 : j = 3 ∧ k = some 9
        · rcases h1 with ⟨rfl, rfl⟩
          simp
        · by_cases h2 : j = 4 ∧ k = some 1
          · rcases h2 with ⟨rfl, rfl⟩
            simp
          · by_cases h3 : j = 5 ∧ k = some 4
            · rcases h3 with ⟨rfl, rfl⟩
              simp
            · by_cases h4 : j = 6 ∧ k = none
              · rcases h4 with ⟨rfl, rfl⟩
                simp
              · have hcommon :
                    ¬((j = 3 ∧ k = some 9) ∨ (j = 4 ∧ k = some 1) ∨
                      (j = 5 ∧ k = some 4) ∨ (j = 6 ∧ k = none)) := by
                  rintro (hp | hp | hp | hp)
                  · exact h1 hp
                  · exact h2 hp
                  · exact h3 hp
                  · exact h4 hp
                simp only [h1, h2, h3, h4, ↓reduceIte, (hD j k hcommon).symm]
      right_inv := by
        rintro ⟨b1, b2, b3, b4⟩
        simp }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_prod, Fintype.card_bool]
  norm_num

end Papers.arxiv_2107_00198
