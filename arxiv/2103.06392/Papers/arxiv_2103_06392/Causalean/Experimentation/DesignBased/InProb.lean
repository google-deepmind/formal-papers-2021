/-
Copyright (c) 2026 Jiyuan Tan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiyuan Tan

Derived from Causalean (https://github.com/Jiyuan-Tan/CausalSmith, commit
176974158fbbdd62b709ba138d9bdcd3140acad3), Copyright 2026 Jiyuan Tan, licensed under the
Apache License, Version 2.0. Modified by Jeffrey Arnold, 2026: moved into
`Papers.arxiv_2103_06392`, pruned to the declarations this formalization uses, and adapted
to the formal-papers source policy.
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

public import Papers.arxiv_2103_06392.Causalean.Stat.FiniteDesign.DesignCore
public import Papers.arxiv_2103_06392.Causalean.Stat.FiniteDesign.FiniteDesignMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Convergence in probability for finite designs

Finite-design convergence in probability tracks vanishing assignment-tail probabilities along a
sequence of randomization designs.

The predicate `FiniteDesign.TendstoInProb` states convergence of statistics `X m` to targets `c m`
using the design probabilities of absolute-deviation events. The theorem `tendstoInProb_of_var`
turns vanishing randomization variance into convergence to the design mean via Chebyshev's
inequality. The closure result `TendstoInProb.sub` handles differences, and
`tendstoInProb_div_one` is the Hájek/Slutsky ratio step for denominators converging in probability
to one.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators Topology
open Filter

namespace Causalean
namespace Experimentation
namespace DesignBased
namespace FiniteDesign

variable {Ω : ℕ → Type*} [∀ m, Fintype (Ω m)]

/-- For [a sequence of finite assignment spaces](hyp:Ω), [a sequence of finite randomization
designs](hyp:D), [a sequence of real-valued statistics](hyp:X), and [a sequence of real-valued
targets](hyp:c), the [assertion of convergence in probability](goal) means that, for every positive
$\varepsilon$, the probability that the statistic differs from its target by at least
$\varepsilon$ tends to zero as the sequence index tends to infinity. -/
@[expose] def TendstoInProb (D : ∀ m, FiniteDesign (Ω m)) (X : ∀ m, Ω m → ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun m => (D m).Pr (fun z => ε ≤ |X m z - c m|)) atTop (𝓝 0)

/-- Union bound for two events: `Pr(P ∨ Q) ≤ Pr P + Pr Q`. -/
lemma Pr_or_le {Ω' : Type*} [Fintype Ω'] (D : FiniteDesign Ω') (P Q : Ω' → Prop)
    [DecidablePred P] [DecidablePred Q] :
    D.Pr (fun z => P z ∨ Q z) ≤ D.Pr P + D.Pr Q := by
  unfold FiniteDesign.Pr FiniteDesign.E FiniteDesign.ind
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (D.p_nonneg z)
  by_cases hP : P z <;> by_cases hQ : Q z <;> simp [hP, hQ]

end FiniteDesign
end DesignBased
end Experimentation
end Causalean

end Papers.arxiv_2103_06392
