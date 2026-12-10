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

public import Papers.arxiv_2103_06392.Bipartite.VarianceEst

/-
§5.1 sets `Rᵢⱼ = 0` whenever `Cov(xᵢ, xⱼ) = 0`, claiming that "the linear response assumption
implies `Cov(τ̂ᵢ, τ̂ⱼ) = 0` when `Cov(xᵢ, xⱼ) = 0`". That is false for general designs:
uncorrelated exposures need not be independent. Counterexample: three diversion units,
with `z₁, z₂` fair and independent and `z₃ = [z₁ = z₂]`; `x₁ = (z₁ + z₂)/2`, `x₂ = z₃`,
and `yₖ = xₖ` (α = 0, β = 1). Then `Cov(x₁, x₂) = 0` but `Cov(τ̂₁, τ̂₂) = 1`.
(It does hold under independent cluster designs; see `ClusterMoments`.)
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset
open Causalean.Experimentation.DesignBased

namespace Bipartite.ZeroCov

/-- The uniform design on two fair coins. -/
noncomputable def coins : FiniteDesign (Bool × Bool) where
  p := fun _ => 1 / 4
  p_nonneg := fun _ => by norm_num
  p_sum := by simp

/-- The assignment of the three diversion units: `(z₁, z₂, [z₁ = z₂])`. -/
def assign (u : Bool × Bool) : Fin 3 → Bool := ![u.1, u.2, u.1 == u.2]

/-- The design on `Fin 3 → Bool`: the pushforward of `coins` by `assign`. -/
noncomputable def design : FiniteDesign (Fin 3 → Bool) := coins.map assign

/-- The graph: outcome unit 0 sees diversion units 0 and 1 with weight 1/2 each; outcome
unit 1 sees diversion unit 2 only. -/
noncomputable def G : BGraph (Fin 2) (Fin 3) where
  w := ![![1/2, 1/2, 0], ![0, 0, 1]]
  w_nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num
  row_sum := by intro i; fin_cases i <;> simp [Fin.sum_univ_three]; norm_num

lemma E_design (f : (Fin 3 → Bool) → ℝ) :
    design.E f = (f (assign (true, true)) + f (assign (true, false))
      + f (assign (false, true)) + f (assign (false, false))) / 4 := by
  unfold design
  rw [FiniteDesign.E_map]
  simp [FiniteDesign.E, coins, Fintype.sum_prod_type]
  ring

lemma x0 (u : Bool × Bool) : G.x 0 (assign u) = (ind u.1 + ind u.2) / 2 := by
  simp [BGraph.x, G, assign, Fin.sum_univ_three]; ring

lemma x1 (u : Bool × Bool) : G.x 1 (assign u) = ind (u.1 == u.2) := by
  simp [BGraph.x, G, assign, Fin.sum_univ_three]

/-- The exposures are uncorrelated. -/
theorem cov_x : design.Cov (G.x 0) (G.x 1) = 0 := by
  simp only [FiniteDesign.Cov, E_design, x0, x1]
  norm_num [ind]

/-- ... but the unit-level ERL terms are correlated: `Cov(τ̂₀, τ̂₁) = 1`. -/
theorem cov_tau :
    design.Cov (tauI design G.x (linY G.x 0 1) 0) (tauI design G.x (linY G.x 0 1) 1) = 1 := by
  simp only [FiniteDesign.Cov, FiniteDesign.Var, tauI, linY, E_design, x0, x1]
  norm_num [ind]

/-- **The zero-covariance rule is invalid for general designs.** -/
theorem zero_cov_rule_fails :
    design.Cov (G.x 0) (G.x 1) = 0 ∧
      design.Cov (tauI design G.x (linY G.x 0 1) 0) (tauI design G.x (linY G.x 0 1) 1) ≠ 0 :=
  ⟨cov_x, by rw [cov_tau]; norm_num⟩

end Bipartite.ZeroCov

end Papers.arxiv_2103_06392
