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

public import Papers.arxiv_2103_06392.Causalean.Experimentation.DesignBased.Designs.Bernoulli

/-! # Cluster randomization designs

Cluster randomization treats all units in a cluster according to one cluster-level coin flip.

This file packages cluster-level Bernoulli assignment and proves the resulting unit-level
inclusion probabilities for same-cluster and cross-cluster pairs.
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators

namespace Causalean
namespace Experimentation
namespace DesignBased

variable {U C : Type*} [Fintype C] [DecidableEq C]

/-- For a finite population [of clusters](hyp:C), [cluster-specific treatment
probabilities](hyp:p) that [are each between zero and one](hyp:hp0,hp1), the [cluster-randomization
design](goal) independently assigns each cluster to treatment with its specified probability.

A unit is treated if and only if its cluster is treated. -/
@[expose] noncomputable def clusterDesign (p : C → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1) :
    FiniteDesign (C → Bool) :=
  bernoulliDesign p hp0 hp1

end DesignBased
end Experimentation
end Causalean

end Papers.arxiv_2103_06392
