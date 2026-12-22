/-
Copyright (c) 2026 Jeffrey Arnold. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey Arnold
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Harshaw, Fredrik Sävje, David
   Eisenstat, Vahab Mirrokni, Jean Pouget-Abadie, "Design and Analysis of Bipartite Experiments
   under a Linear Exposure-Response Model", arXiv:2103.06392 (v3),
   https://arxiv.org/abs/2103.06392. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06392.Bipartite.Conservative

/-
Two remarks in the text.

§6 (after Thm 6.1): "When the design is exactly Bernoulli, one can verify that the
regression-based estimand is exactly equal to the ATTE."
- `slope_binary`, `E_tauI_binary`: true when the exposure is `{0,1}`-valued (e.g. `W = I` under
  Bernoulli, the SUTVA case, or the all-or-nothing design): then `Cov(x, y)/Var x = y(1) − y(0)`
  for any response function.
- `sec6_counterexample`: false for Bernoulli randomization of the diversion units. With two fair
  independent coins, weights `(⅓, ⅔)` and `y = x³`, `E[τ̂] = 44/45` but `ATTE = 1`.

§7.1: "Under this design [all diversion units treated or all in control, each with probability
½], all of the exposure variances are 1, which is the largest possible variance."
- `Var_le_quarter`, `Var_x_le_quarter`: any `[0,1]`-valued exposure has variance at most `1/4`,
  under any design.
- `Var_x_allOrNothing`: the all-or-nothing design attains `1/4`, not `1`.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite

variable {Ω O : Type*} [Fintype Ω] [Fintype O]

section Binary

/-- **Binary exposures.** If `x ∈ {0, 1}` and `Var x ≠ 0`, the OLS slope of any response
`y = μ(x)` on `x` is `μ(1) − μ(0)`. -/
theorem slope_binary (P : FiniteDesign Ω) (x : Ω → ℝ) (μ : ℝ → ℝ)
    (hx : ∀ z, x z = 0 ∨ x z = 1) (hV : P.Var x ≠ 0) :
    P.Cov x (fun z => μ (x z)) / P.Var x = μ 1 - μ 0 := by
  have h : ∀ z, μ (x z) = μ 0 + (μ 1 - μ 0) * x z := by
    intro z; rcases hx z with h | h <;> rw [h] <;> ring
  rw [P.Cov_congr (fun _ => rfl) h, Cov_linear]
  field_simp

omit [Fintype O] in
/-- **§6's remark, where it holds.** With `{0,1}`-valued exposures, each ERL term is unbiased for
the unit's own treatment effect `μᵢ(1) − μᵢ(0)`, whatever the response functions. -/
theorem E_tauI_binary (P : FiniteDesign Ω) (X : O → Ω → ℝ) (μ : O → ℝ → ℝ) (i : O)
    (hx : ∀ z, X i z = 0 ∨ X i z = 1) (hV : P.Var (X i) ≠ 0) :
    P.E (tauI P X (fun k z => μ k (X k z)) i) = μ i 1 - μ i 0 := by
  rw [E_tauI _ _ _ _ hV]
  exact slope_binary P (X i) (μ i) hx hV

end Binary

namespace Sec6

/-- Bernoulli(½) randomization of two diversion units (the cluster design with singleton
clusters). -/
noncomputable abbrev bern : FiniteDesign (Fin 2 → Bool) :=
  cdesign (C := Fin 2) (1 / 2) (by norm_num) (by norm_num)

lemma E_bern (f : (Fin 2 → Bool) → ℝ) :
    bern.E f = (f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false]) / 4 := by
  have hp : ∀ z, bern.p z = 1 / 4 := by
    intro z
    simp only [cdesign, clusterDesign, bernoulliDesign, prodDesign_p, Fin.prod_univ_two]
    cases z 0 <;> cases z 1 <;> simp [coinDesign] <;> norm_num
  unfold FiniteDesign.E
  simp only [hp]
  rw [← Finset.mul_sum, ← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp [finTwoArrowEquiv_symm_apply]
  ring

/-- One outcome unit with weights `(⅓, ⅔)`. -/
noncomputable def G : BGraph (Fin 1) (Fin 2) where
  w := ![![1/3, 2/3]]
  w_nonneg := by intro i j; fin_cases i; fin_cases j <;> norm_num
  row_sum := by intro i; fin_cases i; simp [Fin.sum_univ_two]; norm_num

/-- The cubic response `y = x³` (not linear in the exposure). -/
noncomputable def μ : Fin 1 → (Fin 2 → Bool) → ℝ := fun i z => G.x i z ^ 3

lemma x_vals (a b : Bool) : G.x 0 ![a, b] = 1 / 3 * ind a + 2 / 3 * ind b := by
  simp [BGraph.x, G, Fin.sum_univ_two]

/-- **§6's remark fails for diversion-level Bernoulli designs.** The ERL estimand is `44/45`, the
ATTE is `1`. -/
theorem sec6_counterexample : bern.E (erl bern G.x μ) = 44 / 45 ∧ atte μ = 1 := by
  constructor
  · have hV : ∀ i, 0 < bern.Var (G.x i) := by
      intro i
      fin_cases i
      simp only [Fin.zero_eta, FiniteDesign.Var_eq, E_bern, x_vals, ind]
      norm_num
    rw [E_erl _ _ _ hV]
    simp only [Fin.sum_univ_one, Fintype.card_fin]
    simp only [FiniteDesign.Cov_eq, FiniteDesign.Var_eq, E_bern, μ, x_vals, ind]
    norm_num
  · simp [atte, μ, G.x_allTrue, G.x_allFalse]

end Sec6

section Quarter

/-- **A `[0,1]`-valued statistic has variance at most `1/4`.** -/
theorem Var_le_quarter (P : FiniteDesign Ω) (x : Ω → ℝ) (h0 : ∀ z, 0 ≤ x z)
    (h1 : ∀ z, x z ≤ 1) : P.Var x ≤ 1 / 4 := by
  have hsq : P.E (fun z => x z ^ 2) ≤ P.E x := by
    have := P.E_nonneg (X := fun z => x z - x z ^ 2) fun z => by nlinarith [h0 z, h1 z]
    rw [P.E_sub] at this; linarith
  rw [P.Var_eq]
  nlinarith [sq_nonneg (P.E x - 1 / 2)]

/-- **§7.1: exposure variances never exceed `1/4`**, under any design. -/
theorem Var_x_le_quarter {D : Type*} [Fintype D] [DecidableEq D] (G : BGraph O D)
    (P : FiniteDesign (D → Bool)) (i : O) : P.Var (G.x i) ≤ 1 / 4 :=
  Var_le_quarter P (G.x i) (fun z => (G.x_mem_Icc i z).1) (fun z => (G.x_mem_Icc i z).2)

/-- The [all-or-nothing design](goal) of §7.1: every diversion unit treated, or every one in
control, each with probability ½. -/
noncomputable def allOrNothing (D : Type*) [Fintype D] [DecidableEq D] :
    FiniteDesign (D → Bool) :=
  coin.map fun b _ => b

/-- **§7.1's slip.** Under the all-or-nothing design every exposure has variance `1/4`, the
maximum (`Var_x_le_quarter`), not `1`. -/
theorem Var_x_allOrNothing {D : Type*} [Fintype D] [DecidableEq D] (G : BGraph O D) (i : O) :
    (allOrNothing D).Var (G.x i) = 1 / 4 := by
  rw [FiniteDesign.Var_eq, allOrNothing, FiniteDesign.E_map, FiniteDesign.E_map]
  simp [FiniteDesign.E, coin, G.x_allTrue, G.x_allFalse]
  norm_num

end Quarter

end Bipartite

end Papers.arxiv_2103_06392
