module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reemon Spector, "On the Smallest
   Non-trivial Action of SAut(Fn) for Small n", arXiv:2108.13152,
   https://arxiv.org/abs/2108.13152. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13152.Counterexamples
public import Papers.arxiv_2108_13152.Defs
public import Papers.arxiv_2108_13152.Monotonicity
public import Papers.arxiv_2108_13152.RankFiveBound
public import Papers.arxiv_2108_13152.RankFour
public import Papers.arxiv_2108_13152.RankThree
public import Papers.arxiv_2108_13152.SmallRanks

/-!
# Main Theorems and Summary Bounds for Small-Degree Actions of $\mathrm{SAut}(F_n)$

This module collects the headline consequences of Reemon Spector, *"On the Smallest Non-trivial
Action of $\mathrm{SAut}(F_n)$ for Small $n$"* (`arXiv:2108.13152v2`,
`main.tex`), all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Corollary 3.12 (``, `main.tex:257-264`, repaired with `5 ≤ n`)**: combining
  `eighteen_le_smallestActionCard_five` (Theorem 3.10) with `smallestActionCard_le_of_le`
  (Proposition 3.11) proves $x_n \ge 18$ for all $n \ge 5$, so every action of
  $\mathrm{SAut}(F_n)$ ($n \ge 5$) on a set of fewer than $18$ elements is trivial
  (`eighteen_le_smallestActionCard`, `not_nontrivialActionCard_of_lt_eighteen`,
  `hom_specialAut_fin_eq_one_of_lt_eighteen`, `hom_specialAut_eq_one_of_card_lt_eighteen`,
  `smul_eq_self_of_specialAut_of_card_lt_eighteen`,
  `smul_eq_self_of_specialAut_of_enatCard_lt_eighteen`).
- **Closing Question 4.1 at rank $n = 5$ (`main.tex:271-273`)**: combining the explicit
  degree-$14$ embeddings `altSixToAltFourteen` and `signedSpecialFiveToAltFourteen` with
  triviality of $\mathrm{SAut}(F_5)$-actions on $14$ points settles `QuestionFourOne 5`
  affirmatively (`questionFourOne_five`).
- **Summary of small-rank degrees (`main.tex:38-42, 113-153, 223-238`)**: exact values
  $x_2 = 2$, $x_3 = 7$, $x_4 = 8$, and bounds $18 \le x_5 \le 31$ (`smallestActionCard_small_ranks`,
  `smallestActionCard_five_bounds`).

## Main declarations

- `Papers.arxiv_2108_13152.eighteen_le_smallestActionCard`
- `Papers.arxiv_2108_13152.not_nontrivialActionCard_of_lt_eighteen`
- `Papers.arxiv_2108_13152.hom_specialAut_fin_eq_one_of_lt_eighteen`
- `Papers.arxiv_2108_13152.hom_specialAut_eq_one_of_card_lt_eighteen`
- `Papers.arxiv_2108_13152.smul_eq_self_of_specialAut_of_card_lt_eighteen`
- `Papers.arxiv_2108_13152.smul_eq_self_of_specialAut_of_enatCard_lt_eighteen`
- `Papers.arxiv_2108_13152.questionFourOne_five`
- `Papers.arxiv_2108_13152.smallestActionCard_small_ranks`
- `Papers.arxiv_2108_13152.smallestActionCard_five_bounds`

## Source correspondence

- `main.tex`:
  - Propositions 3.1, 3.2, 3.3 (``, ``, ``, lines 113–153).
  - Theorem 3.10 (``, lines 223–238), Proposition 3.11 (``,
    lines 244–255), and Corollary 3.12 (``, lines 257–264).
  - Section 4 Question 4.1 (lines 271–273).

## Formalization Notes

- **Corollary 3.12 (``, `main.tex:257-260`)**: The compiled statement omits the rank
  hypothesis $n \ge 5$, whereas $n \in \{2, 3, 4\}$ admit nontrivial actions of degrees $2$, $7$,
  and $8$ respectively (witnessed in `Counterexamples.lean`). All statements of Corollary 3.12 here
  carry the explicit bound `5 ≤ n`.
-/

public section

namespace Papers.arxiv_2108_13152

/-! ### Corollary 3.12: Triviality Below Degree $18$ for $n \ge 5$ -/

/-- For every rank $n \ge 5$, the smallest nontrivial finite action degree of $\mathrm{SAut}(F_n)$
is at least $18$. -/
theorem eighteen_le_smallestActionCard {n : ℕ} (hn : 5 ≤ n) : 18 ≤ smallestActionCard n :=
  eighteen_le_smallestActionCard_five.trans
    (smallestActionCard_le_of_le (by decide : 2 ≤ 5) hn)

/-- For every rank $n \ge 5$ and cardinality $m < 18$, $\mathrm{SAut}(F_n)$ admits no nontrivial
action on a finite set of $m$ elements. -/
theorem not_nontrivialActionCard_of_lt_eighteen {n m : ℕ} (hn : 5 ≤ n) (hm : m < 18) :
    ¬ NontrivialActionCard n m := by
  intro hnt
  have hle : smallestActionCard n ≤ m :=
    (isLeast_smallestActionCard (by omega : 2 ≤ n)).2 hnt
  have hge : 18 ≤ smallestActionCard n := eighteen_le_smallestActionCard hn
  omega

/-- For every rank $n \ge 5$ and $m < 18$, every homomorphism
$\mathrm{SAut}(F_n) \to \mathrm{Sym}(\mathrm{Fin}\,m)$ is trivial. -/
theorem hom_specialAut_fin_eq_one_of_lt_eighteen {n m : ℕ} (hn : 5 ≤ n) (hm : m < 18)
    (ψ : FreeGroup.specialAut n →* Equiv.Perm (Fin m)) : ψ = 1 :=
  (not_nontrivialActionCard_iff n m).mp
    (not_nontrivialActionCard_of_lt_eighteen hn hm) ψ

/-- For every rank $n \ge 5$ and finite type $X$ with $\mathrm{Nat.card}\,X < 18$, every
permutation homomorphism $\mathrm{SAut}(F_n) \to \mathrm{Sym}(X)$ is trivial. -/
theorem hom_specialAut_eq_one_of_card_lt_eighteen {n : ℕ} (hn : 5 ≤ n) {X : Type*} [Finite X]
    (hX : Nat.card X < 18) (ψ : FreeGroup.specialAut n →* Equiv.Perm X) : ψ = 1 :=
  hom_perm_eq_one_of_forall_fin_lt
    (fun hm ↦ hom_specialAut_fin_eq_one_of_lt_eighteen hn hm) hX ψ

/-- For every rank $n \ge 5$, every multiplicative action of $\mathrm{SAut}(F_n)$ on a finite type
$X$ with fewer than $18$ elements fixes every point. -/
theorem smul_eq_self_of_specialAut_of_card_lt_eighteen {n : ℕ} (hn : 5 ≤ n) {X : Type*} [Finite X]
    [MulAction (FreeGroup.specialAut n) X] (hX : Nat.card X < 18)
    (g : FreeGroup.specialAut n) (x : X) : g • x = x :=
  smul_eq_self_of_forall_fin_lt
    (fun hm ↦ hom_specialAut_fin_eq_one_of_lt_eighteen hn hm) hX g x

/-- Cardinal-guarded triviality: for every rank $n \ge 5$, every multiplicative action of
$\mathrm{SAut}(F_n)$ on an arbitrary type $X$ with $\mathrm{ENat.card}\,X < 18$ fixes every
point. -/
theorem smul_eq_self_of_specialAut_of_enatCard_lt_eighteen {n : ℕ} (hn : 5 ≤ n) {X : Type*}
    [MulAction (FreeGroup.specialAut n) X] (hX : ENat.card X < 18)
    (g : FreeGroup.specialAut n) (x : X) : g • x = x :=
  smul_eq_self_of_enatCard_lt (k := 18)
    (fun hm ↦ hom_specialAut_fin_eq_one_of_lt_eighteen hn hm) hX g x

/-! ### Closing Question 4.1 at Rank $5$ and Small-Rank Summary -/

/-- Affirmative answer to Question 4.1 at rank $n = 5$ via degree $m = 14$: the explicit embeddings
`altSixToAltFourteen : A_6 ↪ A_{14}` and `signedSpecialFiveToAltFourteen : K_5 ↪ A_{14}` agree on
$A_5$, while every action of $\mathrm{SAut}(F_5)$ on $14$ points is trivial. -/
theorem questionFourOne_five : QuestionFourOne 5 :=
  questionFourOne_five_of_not_nontrivial_fourteen
    (five_not_nontrivialActionCard_of_lt (by decide : 14 < 18))

/-- Summary of the sharp small-rank minimum action degrees $x_2 = 2$, $x_3 = 7$, $x_4 = 8$ and the
rank-$5$ lower bound $x_5 \ge 18$. -/
theorem smallestActionCard_small_ranks :
    smallestActionCard 2 = 2 ∧ smallestActionCard 3 = 7 ∧
    smallestActionCard 4 = 8 ∧ 18 ≤ smallestActionCard 5 :=
  ⟨smallestActionCard_two, smallestActionCard_three, smallestActionCard_four,
    eighteen_le_smallestActionCard_five⟩

/-- Combined lower and mod-$2$ upper bounds for rank $5$: $18 \le x_5 \le 31 = 2^5 - 1$. -/
theorem smallestActionCard_five_bounds :
    18 ≤ smallestActionCard 5 ∧ smallestActionCard 5 ≤ 31 :=
  ⟨eighteen_le_smallestActionCard_five,
    smallestActionCard_le_two_pow_sub_one (by decide : 2 ≤ 5)⟩

end Papers.arxiv_2108_13152
