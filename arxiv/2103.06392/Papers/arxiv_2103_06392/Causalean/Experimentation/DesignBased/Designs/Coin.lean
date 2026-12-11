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

/-! # Single-coin randomization design

This file defines the canonical two-point Bernoulli design and its expectation formula.
Product Bernoulli designs and paper-specific experimentation developments reuse this common
one-coordinate layer.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators
open Finset

namespace Causalean
namespace Experimentation
namespace DesignBased

/-- For [a probability](hyp:p) [between zero and one](hyp:hp0,hp1), the [single-unit coin
randomization design](goal) assigns treatment with probability $p$ and control with probability
$1-p$. -/
@[expose] def coinDesign (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FiniteDesign Bool where
  p := fun b => cond b p (1 - p)
  p_nonneg := by
    intro b
    cases b
    · exact sub_nonneg.mpr hp1
    · exact hp0
  p_sum := by
    rw [Fintype.sum_bool]
    change p + (1 - p) = 1
    ring

/-- For [a probability `p` lying in `[0,1]`](hyp:hp0,hp1), [the expectation of a real-valued
function `g` of a single coin flip that lands heads with probability `p` equals the
probability-weighted two-point sum `p · g(true) + (1 − p) · g(false)`](goal). -/
lemma coinDesign_E (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Bool → ℝ) :
    (coinDesign p hp0 hp1).E g = p * g true + (1 - p) * g false := by
  simp only [FiniteDesign.E, coinDesign, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]

end DesignBased
end Experimentation
end Causalean

end Papers.arxiv_2103_06392
