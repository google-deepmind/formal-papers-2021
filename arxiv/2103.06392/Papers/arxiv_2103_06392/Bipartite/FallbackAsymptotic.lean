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

public import Papers.arxiv_2103_06392.Bipartite.CLT
public import Papers.arxiv_2103_06392.Bipartite.Conservative

/-
Prop 5.2, the asymptotic statement: the normalized fallback estimators are asymptotically unbiased.

Along a sequence of experiments (`BipSeq`) satisfying Assumptions 1 and 2:
- `fallback_asymp_unbiased` (**Prop 5.2 as printed**): `|𝓔ₙ| = o(n)` gives
  `E[n V̂'] − n Var τ̂ → 0` for the printed estimator (`varHatLit`), from the finite bound
  `4M² |𝓔|/n` (`fallback_excess_le_cluster`).
- `varHat'_asymp_unbiased`: `d_out |𝓔ₙ| = o(n)` gives the same limit for the repaired estimator
  (`varHat'`), from the finite bound `(2M² d_out/(p(1−p))) |𝓔|/n` (`varHat'_excess_le_cluster`).
-/

public section

namespace Papers.arxiv_2103_06392

open scoped BigOperators Topology
open Finset Filter
open Causalean.Experimentation.DesignBased

namespace Bipartite

variable {O D C : ℕ → Type*} [∀ n, Fintype (O n)] [∀ n, DecidableEq (O n)]
  [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)] [∀ n, Fintype (C n)] [∀ n, DecidableEq (C n)]

omit [(n : ℕ) → DecidableEq (O n)] in
/-- **Prop 5.2 (printed estimator), asymptotic unbiasedness.** Along a sequence of experiments with
[`p(1 − p) ≥ q > 0`](hyp:hq,hpq), [`|y| ≤ M`](hyp:hM), [coefficients that solve the normal
equations on every non-degenerate pair](hyp:hsol), [eventually at least one outcome
unit](hyp:hn) and [`|𝓔ₙ| = o(n)`](hyp:hE), [`E[n V̂'] − n Var τ̂ → 0`](goal). -/
theorem fallback_asymp_unbiased (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (M : ℝ) (hM : ∀ n k z, |S.Y n k z| ≤ M) (a b c : ∀ n, O n → O n → ℝ)
    (hsol : ∀ n i j, i ≠ j → detSigma (S.P n) (S.X n) i j ≠ 0 →
      Solves (S.P n) (S.X n) i j (a n i j) (b n i j) (c n i j))
    (hn : ∀ᶠ n in atTop, 0 < Fintype.card (O n))
    (hE : Tendsto (fun n => ((degPairs (S.P n) (S.X n)).card : ℝ) / Fintype.card (O n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (Fintype.card (O n) : ℝ) *
      ((S.P n).E (varHatLit (S.P n) (S.X n) (a n) (b n) (c n) (S.Y n)) - S.V n))
      atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, _ := hn.mono fun n h =>
    fallback_excess_le_cluster (S.p n) (S.hp0 n) (S.hp1 n) (p_pos_of_q S q hq hpq n).1
      (p_pos_of_q S q hq hpq n).2 (S.G n) (S.clus n) (S.α n) (S.β n) M (hM n) (a n) (b n) (c n)
      (hsol n) h
  exact squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
    (by simpa using hE.const_mul (4 * M ^ 2))

/-- **Repaired fallback, asymptotic unbiasedness.** Along a sequence of experiments with
[`p(1 − p) ≥ q > 0`](hyp:hq,hpq), [`|y| ≤ M`](hyp:hM), [outcome degrees at most
`d_out n`](hyp:hO), [coefficients that solve the normal equations on every good pair](hyp:hS),
[eventually at least one outcome unit](hyp:hn) and [`d_out |𝓔ₙ| = o(n)`](hyp:hE),
[`E[n V̂'] − n Var τ̂ → 0`](goal) for the estimator with off-diagonal fallback
`½(ĉ'ᵢᵢ + ĉ'ⱼⱼ)`. -/
theorem varHat'_asymp_unbiased (S : BipSeq O D C)
    (q : ℝ) (hq : 0 < q) (hpq : ∀ n, q ≤ S.p n * (1 - S.p n))
    (M : ℝ) (hM : ∀ n k z, |S.Y n k z| ≤ M)
    (dO : ℕ → ℕ) (hO : ∀ n i, (S.G n).outdeg i ≤ dO n)
    (good : ∀ n, O n → O n → Prop) [∀ n, DecidableRel (good n)] (a b c : ∀ n, O n → O n → ℝ)
    (hS : ∀ n i j, good n i j →
      Solves (S.P n) (S.X n) i j (a n i j) (b n i j) (c n i j))
    (hn : ∀ᶠ n in atTop, 0 < Fintype.card (O n))
    (hE : Tendsto (fun n => (dO n : ℝ) * (badPairs (good n)).card / Fintype.card (O n))
      atTop (𝓝 0)) :
    Tendsto (fun n => (Fintype.card (O n) : ℝ) *
      ((S.P n).E (varHat' (S.P n) (S.X n) (S.Y n) (good n) (a n) (b n) (c n)) - S.V n))
      atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, _ := hn.mono fun n h =>
    varHat'_excess_le_cluster (S.p n) (S.hp0 n) (S.hp1 n) (p_pos_of_q S q hq hpq n).1
      (p_pos_of_q S q hq hpq n).2 (S.G n) (S.clus n) (S.α n) (S.β n) (good n) M (hM n) (dO n)
      (hO n) (a n) (b n) (c n) (hS n) h
  refine squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun n h => h.2.trans ?_)
    (by simpa using hE.const_mul (2 * M ^ 2 / q))
  calc 2 * M ^ 2 * dO n / (S.p n * (1 - S.p n)) *
        ((badPairs (good n)).card / Fintype.card (O n))
      ≤ 2 * M ^ 2 * dO n / q * ((badPairs (good n)).card / Fintype.card (O n)) := by
        gcongr
        exact hpq n
    _ = _ := by ring

end Bipartite

end Papers.arxiv_2103_06392
