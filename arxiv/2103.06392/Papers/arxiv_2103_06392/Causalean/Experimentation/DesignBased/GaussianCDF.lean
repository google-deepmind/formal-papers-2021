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

public import PaperLib.Probability.Distributions.StdNormal.Basic
public import Papers.arxiv_2103_06392.Causalean.Experimentation.DesignBased.InProb

/-! # Standard normal CDF adapter

The design-based standard-normal CDF is a namespace-local presentation of the canonical
Mathlib-facing CDF.

The definition `stdNormalCdf` uses the `.real (Iic t)` probability-measure presentation needed by
design-based interval and CLT statements, while `stdNormalCdf_eq` identifies it with
PaperLib's `ProbabilityTheory.stdNormalCDF`. The remaining lemmas forward the reusable facts needed
downstream: nonnegativity, the upper bound by one, monotonicity, symmetry
`stdNormalCdf_neg`, and continuity `continuous_stdNormalCdf`.
-/

public section

namespace Papers.arxiv_2103_06392

open MeasureTheory Set Filter Topology

namespace Causalean
namespace Experimentation
namespace DesignBased

/-- For [a real threshold](hyp:t), [the standard normal cumulative distribution function](goal)
is the probability that a standard normal random variable is no greater than that threshold.

It equals PaperLib's `ProbabilityTheory.stdNormalCDF` (see `stdNormalCdf_eq`) and is stated in
the probability-measure presentation used by the design-based interval theorems. -/
@[expose] noncomputable def stdNormalCdf (t : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic t)

/-- The design-based `.real (Iic)` presentation agrees with the canonical `stdNormalCDF`. -/
@[simp] lemma stdNormalCdf_eq (t : ℝ) : stdNormalCdf t = ProbabilityTheory.stdNormalCDF t :=
  (ProbabilityTheory.stdNormalCDF_eq_measureReal_Iic t).symm

/-- **Symmetry of the standard normal CDF.** For [any threshold `t`](hyp:t), [the standard
normal CDF satisfies `Φ(−t) = 1 − Φ(t)`](goal). -/
lemma stdNormalCdf_neg (t : ℝ) : stdNormalCdf (-t) = 1 - stdNormalCdf t := by
  rw [stdNormalCdf_eq, stdNormalCdf_eq]; exact ProbabilityTheory.stdNormalCDF_neg t

/-- **Continuity of the standard normal CDF.** [The standard normal cumulative distribution
function `Φ` is continuous](goal). -/
@[fun_prop]
lemma continuous_stdNormalCdf : Continuous stdNormalCdf := by
  rw [show stdNormalCdf = ProbabilityTheory.stdNormalCDF from funext stdNormalCdf_eq]
  exact ProbabilityTheory.continuous_stdNormalCDF

namespace FiniteDesign

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]

end FiniteDesign

end DesignBased
end Experimentation
end Causalean

end Papers.arxiv_2103_06392
