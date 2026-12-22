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

public import Papers.arxiv_2103_06392.ExposureVariance
public import Papers.arxiv_2103_06392.Consistency
public import Papers.arxiv_2103_06392.VarianceLemmas
public import Papers.arxiv_2103_06392.Design
public import Papers.arxiv_2103_06392.Bipartite.Thm51Counterexample
public import Papers.arxiv_2103_06392.Bipartite.Conservative
public import Papers.arxiv_2103_06392.Bipartite.FallbackAsymptotic
public import Papers.arxiv_2103_06392.Bipartite.ZeroCovRule
public import Papers.arxiv_2103_06392.Bipartite.Remarks
public import Papers.arxiv_2103_06392.Bipartite.CIValidity

/-
Index of Harshaw, Sävje, Eisenstat, Mirrokni & Pouget-Abadie, "Design and analysis of bipartite
experiments under a linear exposure-response model" (arXiv:2103.06392v3), by the paper's
numbering. Each numbered result, Assumption 4 and the remarks with Lean content has an alias
pointing to the Lean result that formalizes it, in this directory or in `Bipartite/`.
Where the printed statement is false, the alias names the
counterexample and the repair; `README.md` (Formalization Notes) discusses each one.
-/

public section

namespace Papers.arxiv_2103_06392

namespace NetworkInterference
namespace Harshaw
namespace Paper

/-! ### §3–§4: the estimator -/

/-- Prop 3.1: under linear responses the ATTE is the mean slope. -/
alias prop_3_1 := Bipartite.atte_linear
/-- Thm 4.1: ERL is unbiased. -/
alias thm_4_1 := Bipartite.erl_unbiased
/-- Thm 4.2, the printed finite bound `MSE ≤ κ d_div d_out (M(2 + d_out/(p(1−p))))²/n`. -/
alias thm_4_2 := mse_le_paper
/-- Thm 4.2, asymptotic form as printed (`d_div d_out³ = o(n)`). -/
alias thm_4_2_asymptotic := erl_consistent_paper
/-- The sparse-graph example after Thm 4.2: bounded `d_div`, `d_out ≤ b m/n` and
`m = o(n^{4/3})` give `d_div d_out³ = o(n)`. -/
alias example_4_2_sparse := growth_of_sparse
/-- The display in the proof of Thm 4.3: the Wasserstein bound from Lemma A.4 with the paper's
quantities `D = κ d_div d_out` and `K = M(2 + d_out/(p(1−p)))`. -/
alias thm_4_3_wasserstein := Bipartite.erl_wasserstein
/-- Thm 4.3 as printed: convergence in distribution, `Pr[(τ̂ − τ)/√Var τ̂ ≤ s] → Φ(s)`. -/
alias thm_4_3 := Bipartite.erl_clt
/-- Thm 4.3, the limit its proof establishes: the Wasserstein distance to `N(0, 1)` tends to
zero. -/
alias thm_4_3_limit := Bipartite.erl_wasserstein_tendsto
/-- The remark after Thm 4.3: a variance floor relaxes the condition to `d_div⁴ d_out⁴ = o(n)`
(convergence in distribution). -/
alias remark_4_3 := Bipartite.erl_clt_var_floor

/-! ### §5: variance estimation -/

/-- Prop B.1 / the core of Thm 5.1: `ĉᵢⱼ` is unbiased for `Cov(τ̂ᵢ, τ̂ⱼ)`. -/
alias prop_B_1 := Bipartite.E_covHat
/-- Thm 5.1 when every pair's normal equations are solved (no zero-covariance rule). -/
alias thm_5_1_all_pairs := Bipartite.varHat_unbiased
/-- Thm 5.1, true under cluster designs. -/
alias thm_5_1_cluster := Bipartite.varHatZ_unbiased_cluster
/-- Thm 5.1 is false for general designs. -/
alias thm_5_1_counterexample := Bipartite.Thm51.thm_5_1_counterexample
/-- App B.1's printed diagonal coefficient `b_ii` has the wrong sign. -/
alias app_B_1_diag := Bipartite.paper_diag_solves_iff
/-- Prop 5.2 for the printed estimator: `0 ≤ E[n V̂'] − n Var τ̂ ≤ 4M² |𝓔|/n`, where `𝓔` is the set
of degenerate pairs. This is the printed rate `O(|𝓔|/n)`. -/
alias prop_5_2 := Bipartite.fallback_excess_le_cluster
/-- Prop 5.2, asymptotic form as printed: `E[n V̂'] − n Var τ̂ → 0` if `|𝓔| = o(n)`. -/
alias prop_5_2_asymptotic := Bipartite.fallback_asymp_unbiased
/-- Prop 5.2 for the repaired fallback `½(ĉ'ᵢᵢ + ĉ'ⱼⱼ)`, conservative term by term:
`0 ≤ E[n V̂'] − n Var τ̂ ≤ (2M² d_out/(p(1−p))) · |𝓔|/n`. -/
alias prop_5_2_repaired := Bipartite.varHat'_excess_le_cluster
/-- The repaired fallback is asymptotically unbiased if `d_out |𝓔| = o(n)`. -/
alias prop_5_2_repaired_asymptotic := Bipartite.varHat'_asymp_unbiased
/-- The factor `d_out` in `prop_5_2_repaired` comes from the repaired fallback `½(ĉ'ᵢᵢ + ĉ'ⱼⱼ)`: a
bad pair can have excess exactly `2M²/Var xᵢ`. The printed estimator does not need it
(`prop_5_2`). -/
alias prop_5_2_tight := Bipartite.excess_tight
/-- Prop 5.2's printed fallback can be anti-conservative for a single pair. -/
alias prop_5_2_fallback_false := Bipartite.paper_fallback_anticonservative
/-- Conservativeness of the repaired fallback estimator under any design: `E[V̂'] ≥ Var τ̂`. -/
alias prop_5_2_conservative := Bipartite.varHat'_conservative
/-- Prop 5.2 for the printed fallback estimator under independent cluster designs: the exact excess,
and `E[V̂'] ≥ Var τ̂`. -/
alias prop_5_2_printed_cluster := Bipartite.fallback_conservative_cluster
/-- Prop 5.2 for the printed fallback estimator fails under complete randomization. -/
alias prop_5_2_printed_needs_cluster := Bipartite.FallbackCR.fallback_needs_cluster
/-- Thm 5.3, with the corrected growth condition `d_div³ d_out³/(Δ² n) → 0`. -/
alias thm_5_3 := Bipartite.varHat_consistent
/-- Cor 5.4: the Wald interval has asymptotic coverage `1 − α`. -/
alias cor_5_4 := Bipartite.ci_valid

/-! ### §6–§7: arbitrary responses and design -/

/-- Thm 6.1: `E[τ̂]` under arbitrary responses, for exposures with positive variance. -/
alias thm_6_1 := Bipartite.E_erl
/-- Prop 7.1: Exposure-Design is `p(1−p)` times Corr-Clust. -/
alias prop_7_1 := Bipartite.exposureDesign_eq_corrClust
/-- Prop 7.1: the two problems have the same maximizers. -/
alias prop_7_1_argmax := exposureDesign_isMax_iff
/-- Prop C.1 with `z ∈ {±1}ᵐ`. -/
alias prop_C_1 := E_spreadPM_cluster
/-- Prop C.1: Exposure-Spread and Exposure-Design at `φ = 1/(n−1)` have the same maximizers. -/
alias prop_C_1_argmax := exposureSpread_le_iff
/-- Prop C.2, corrected signs. -/
alias prop_C_2 := Bipartite.corrClust_cs
/-- Prop C.2 as printed is false. -/
alias prop_C_2_printed_false := Bipartite.corrClust_cs_paper_false

/-! ### Appendix lemmas -/

/-- Lemma A.1: the dependency degree is at most `κ d_div d_out`. -/
alias lemma_A_1 := Bipartite.card_dep_le
/-- Lemma A.2 for any design with non-negatively correlated assignments. -/
alias lemma_A_2 := Var_x_ge_paper
/-- Lemma A.3: the moment bound on `|τ̂ᵢ − βᵢ|`. -/
alias lemma_A_3 := moment_le
/-- Lemma B.2, counting step: at most `4m²` pairs. -/
alias lemma_B_2 := card_B2_pairs_le
/-- Lemma B.3: each coefficient is at most `2/Δ` (in fact `1/(2Δ)`). -/
alias lemma_B_3 := abs_coef_le_paper
/-- Lemma B.4 with `C = 2`. -/
alias lemma_B_4 := Var_covHat_le_paper
/-- Lemma B.5, conditional form: given consistency of `n V̂` (hypothesis `hcons`, supplied by
`thm_5_3` under the corrected growth condition) and `n Var τ̂ ≥ c` for all `n`,
`Pr[V̂ < (1 − η) Var τ̂] → 0` and `Pr[(1 + η) Var τ̂ < V̂] → 0`, that is `V̂/Var τ̂ → 1` in
probability. The paper states `Var τ̂/V̂ → 1`; its Chebyshev step bounds `|V̂ − Var τ̂|/Var τ̂`. -/
alias lemma_B_5 := Bipartite.vhat_ratio
/-- Lemma A.4 (Lemma 3.6 of Ross 2011), with the constant `√28` and the paper's normalization,
under PaperLib's pair dependency neighbourhoods. -/
alias lemma_A_4 := Bipartite.ross_wasserstein_le

/-! ### Assumption 4 and remarks -/

/-- Assumption 4 on the diagonal: `det Σᵢᵢ = 0` iff `xᵢ` takes at most two values. -/
alias assumption_4_diag := detD_eq_zero_iff
/-- Assumption 4 fails for any outcome unit with a single incident diversion unit. -/
alias assumption_4_single := detDiag_eq_zero_of_single
/-- §5.1: the rule "`Cov(xᵢ, xⱼ) = 0` implies `Cov(τ̂ᵢ, τ̂ⱼ) = 0`" fails for general designs. -/
alias sec_5_zero_cov_rule_false := Bipartite.ZeroCov.zero_cov_rule_fails
/-- §6: the Bernoulli-design remark is false. -/
alias sec_6_bernoulli_false := Bipartite.Sec6.sec6_counterexample
/-- §6: the remark holds for `{0,1}`-valued exposures. -/
alias sec_6_binary := Bipartite.E_tauI_binary
/-- §7.1: the A/A mean squared error formula (with the sum over the `n` outcome units). -/
alias sec_7_1_aa_mse := Bipartite.mse_aa
/-- §7.1: under the all-or-nothing design every exposure variance is `1/4`, not `1`. -/
alias sec_7_1_all_or_nothing := Bipartite.Var_x_allOrNothing
/-- §7.1: `1/4` is the largest possible exposure variance, under any design. -/
alias sec_7_1_variance_max := Bipartite.Var_x_le_quarter
/-- §7.2: at `φ = 0` a single cluster is always optimal. -/
alias sec_7_2_phi_zero := phi_zero_single_cluster
/-- §7.2: the penalty term is non-positive under cluster designs. -/
alias sec_7_2_penalty := edObj_le_sum_var
/-- §7.2: the penalty term vanishes iff the exposures are uncorrelated. -/
alias sec_7_2_penalty_zero := edObj_eq_sum_var_iff

end Paper
end Harshaw
end NetworkInterference

end Papers.arxiv_2103_06392
