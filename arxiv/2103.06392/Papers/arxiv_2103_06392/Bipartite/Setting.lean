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

public import Papers.arxiv_2103_06392.Causalean.Experimentation.DesignBased.Designs.ClusterRandomization

/-
The bipartite setting of Harshaw et al. (2021, arXiv:2103.06392), §3: a weighted
bipartite graph, linear exposures, linear responses, and the average total treatment
effect (ATTE). Prop 3.1: under the linear exposure-response model, ATTE = mean slope.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset

namespace Bipartite

/-- A weighted bipartite graph between [outcome units `O`](hyp:O) and [diversion units
`D`](hyp:D): non-negative weights whose rows sum to one (§3.2). -/
structure BGraph (O D : Type*) [Fintype O] [Fintype D] where
  /-- The weight `wᵢⱼ` of the edge from outcome unit `i` to diversion unit `j`. -/
  w : O → D → ℝ
  w_nonneg : ∀ i j, 0 ≤ w i j
  row_sum : ∀ i, ∑ j, w i j = 1

variable {O D : Type*} [Fintype O] [Fintype D]

/-- The treatment indicator of `b` as a real number. -/
@[expose] def ind (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma ind_true : ind true = 1 := rfl
@[simp] lemma ind_false : ind false = 0 := rfl

/-- The [exposure](goal) `xᵢ(z) = ∑ⱼ wᵢⱼ zⱼ` of outcome unit `i`. -/
@[expose] def BGraph.x (G : BGraph O D) (i : O) (z : D → Bool) : ℝ := ∑ j, G.w i j * ind (z j)

/-- Everyone treated gives exposure 1. -/
lemma BGraph.x_allTrue (G : BGraph O D) (i : O) : G.x i (fun _ => true) = 1 := by
  simp [BGraph.x, G.row_sum i]

/-- No one treated gives exposure 0. -/
lemma BGraph.x_allFalse (G : BGraph O D) (i : O) : G.x i (fun _ => false) = 0 := by
  simp [BGraph.x]

/-- Exposures lie in `[0, 1]`. -/
lemma BGraph.x_mem_Icc (G : BGraph O D) (i : O) (z : D → Bool) : G.x i z ∈ Set.Icc 0 1 := by
  have hind : ∀ b, 0 ≤ ind b ∧ ind b ≤ 1 := by intro b; cases b <;> simp
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (G.w_nonneg i j) (hind _).1
  · calc G.x i z ≤ ∑ j, G.w i j := Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (G.w_nonneg i j) (hind _).2
      _ = 1 := G.row_sum i

/-- The [linear exposure-response outcome](goal) `yᵢ(z) = αᵢ + βᵢ xᵢ(z)`. -/
@[expose] def BGraph.y (G : BGraph O D) (α β : O → ℝ) (i : O) (z : D → Bool) : ℝ :=
  α i + β i * G.x i z

/-- The [average total treatment effect](goal) for arbitrary potential outcomes `μ`. -/
@[expose] noncomputable def atte (μ : O → (D → Bool) → ℝ) : ℝ :=
  (1 / (Fintype.card O : ℝ)) * ∑ i, (μ i (fun _ => true) - μ i (fun _ => false))

/-- **Prop 3.1.** Under the linear exposure-response model the ATTE is the mean slope. -/
theorem atte_linear (G : BGraph O D) (α β : O → ℝ) :
    atte (G.y α β) = (1 / (Fintype.card O : ℝ)) * ∑ i, β i := by
  unfold atte BGraph.y
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [G.x_allTrue, G.x_allFalse]; ring

end Bipartite

end Papers.arxiv_2103_06392
