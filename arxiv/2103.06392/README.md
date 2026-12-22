# Design and Analysis of Bipartite Experiments under a Linear Exposure-Response Model (`arXiv:2103.06392v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Christopher Harshaw, Fredrik Sävje, David Eisenstat, Vahab Mirrokni and Jean
Pouget-Abadie, *Design and Analysis of Bipartite Experiments under a Linear Exposure-Response
Model* (`arXiv:2103.06392v3`), in Lean 4 (`v4.36.0`). Every declaration builds with `0` `sorry`
under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Twelve
supporting modules under `Causalean/` are adapted from Causalean (Jiyuan Tan, Apache-2.0); see
[Third-party Lean code](#third-party-lean-code-causalean).

## Source & Attribution

- **Title**: *Design and Analysis of Bipartite Experiments under a Linear Exposure-Response Model*
- **Author(s)**: Christopher Harshaw, Fredrik Sävje, David Eisenstat, Vahab Mirrokni, Jean Pouget-Abadie
- **Copyright**: Copyright © 2021 Christopher Harshaw, Fredrik Sävje, David Eisenstat, Vahab Mirrokni, Jean Pouget-Abadie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.06392 (`arXiv:2103.06392v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

### Third-party Lean code (Causalean)

The modules under `Papers/arxiv_2103_06392/Causalean/` are derived from Causalean
(https://github.com/Jiyuan-Tan/CausalSmith, commit `176974158fbbdd62b709ba138d9bdcd3140acad3`),
Copyright 2026 Jiyuan Tan, licensed under the Apache License, Version 2.0. Causalean's `NOTICE`
file reads, in full:

```text
Causalean
Copyright 2026 Jiyuan Tan

This product includes software developed as part of the Causalean project
(https://github.com/Jiyuan-Tan/AutoID), a Lean 4 library laying foundations
for the formalization of causal inference, together with the CausalSmith
theorem-generation pipeline.

This software is licensed under the Apache License, Version 2.0 (see LICENSE).

Third-party dependencies retain their own licenses, including:
  - Mathlib (Apache-2.0), leanprover-community
  - CLT (RemyDegenne/CLT)

This product vendors an adapted copy of lean-rademacher (FoML) under
third_party/lean-rademacher/, used under the MIT License
(Copyright (c) 2025 AutoRes; https://github.com/auto-res/lean-rademacher,
arXiv:2503.19605). See third_party/lean-rademacher/LICENSE and UPSTREAM.md.
```

None of the code carried over here comes from Causalean's third-party dependencies: no module
derives from lean-rademacher (Causalean's `third_party/`) or from RemyDegenne/CLT, and every
carried-over file carries only Jiyuan Tan's copyright. The copies here were moved into the `Papers.arxiv_2103_06392` namespace, pruned to the
declarations this formalization uses, and adapted to this repository's source policy. Each
file's header records its origin and the modifications. Causalean supplies the finite-design
probability layer (`FiniteDesign`, `TendstoInProb`, the Wald-coverage lemma); Stein's method for
Thm 4.3 comes from PaperLib.

## Scope Summary

The paper studies bipartite experiments: treatments go to diversion units, outcomes are measured
on outcome units, and exposures are `xᵢ = ∑ⱼ wᵢⱼ zⱼ`. Under linear responses it proposes the
Exposure-Reweighted Linear (ERL) estimator, a variance estimator, Wald intervals and a cluster
design chosen by correlation clustering. The package covers the numbered results of §3–§7 and
Appendices A–C, Assumption 4 on the diagonal, and the remarks in §4, §5.1, §6, §7.1 and §7.2
that make mathematical claims (see Main Results). Lemma A.4 is proved under PaperLib's pair
dependency neighbourhoods (note 3). Not formalized: Algorithm 1 (the paper states no property
of it), running times and the NP-hardness remark (§7, App. C), and
the simulations (§8). Lean-only infrastructure: finite designs as probability spaces
(`FiniteDesign`), sequences of experiments (`Bipartite.BipSeq`), the block dependency graph for
product designs, and the Causalean-derived probability layer. Treatments use the main text's
`{0, 1}` convention; some of the paper's proofs use `{±1}` (notes 9, 13, 15).

## Module Map

- `Bipartite/Setting`, `Unbiased`, `ClusterMoments`: setting (§3), ERL estimator, Thms 4.1 and
  6.1, cluster-design moments.
- `Bipartite/Consistency`, `Consistency`, `Bipartite/Ross`, `Bipartite/CLT`, `ExposureVariance`:
  Lemmas A.1–A.4, Thms 4.2 and 4.3, Assumption 4 on the diagonal.
- `Bipartite/VarianceEst`, `Thm51Counterexample`, `ZeroCovRule`, `Conservative`,
  `FallbackAggregate`, `FallbackAsymptotic`, `VarConsistency`, `CIValidity`, `VarianceLemmas`: §5
  and Appendix B.
- `Bipartite/Remarks`, `Bipartite/ExposureDesign`, `Design`: §6, §7 and Appendix C.
- `Bipartite/NonVacuity`, `Witness`, `WitnessSmall`, `WitnessFallback`: non-vacuity witnesses.
- `Core/Design/SaturationDesign`, `Causalean/**`: block dependency graph and probability layer.
- `Paper`: index of aliases by the paper's numbering.

## Main Results

All aliases live in `Papers.arxiv_2103_06392.NetworkInterference.Harshaw.Paper`; the table
writes `Paper.` for that prefix. Line references are to the v3 LaTeX source.

| Source Result | Lean Declaration | Status |
| :--- | :--- | :--- |
| Prop 3.1 (`experimental-setting.tex:111`) | `Paper.prop_3_1` | as stated |
| Thm 4.1 (`estimator.tex:28`) | `Paper.thm_4_1` | as stated |
| Thm 4.2, finite-sample bound (`proofs.tex:149`) | `Paper.thm_4_2` | as in the proof (note 2) |
| Thm 4.2, consistency (`estimator.tex:58`) | `Paper.thm_4_2_asymptotic` | as stated |
| Sparse-graph example after Thm 4.2 | `Paper.example_4_2_sparse` | as stated |
| Thm 4.3 (`estimator.tex:102`) | `Paper.thm_4_3`, `Paper.thm_4_3_limit`, `Paper.thm_4_3_wasserstein` | as stated, by the paper's route (note 3) |
| Remark after Thm 4.3 | `Paper.remark_4_3` | as stated |
| Lemmas A.1, A.2, A.3 (`app-estimator.tex:33,80,111`) | `Paper.lemma_A_1`, `Paper.lemma_A_2`, `Paper.lemma_A_3` | as stated |
| Lemma A.4 (`app-estimator.tex:234`) | `Paper.lemma_A_4` | under pair dependency neighbourhoods (note 3) |
| Assumption 4, diagonal (`variance.tex:138`) | `Paper.assumption_4_diag`, `Paper.assumption_4_single` | characterized (note 4) |
| App. B.1 coefficients (`app-var-and-intervals.tex:55`) | `Paper.app_B_1_diag` | repair (note 5) |
| Prop B.1 (`app-var-and-intervals.tex:71`) | `Paper.prop_B_1` | stated without the zero rule (note 6) |
| §5.1 zero-covariance rule (`variance.tex:44`) | `Paper.sec_5_zero_cov_rule_false` | counterexample (note 6) |
| Thm 5.1 (`variance.tex:149`) | `Paper.thm_5_1_counterexample`, `Paper.thm_5_1_cluster`, `Paper.thm_5_1_all_pairs` | repair (note 6) |
| Prop 5.2 (`variance.tex:177`) | `Paper.prop_5_2`, `Paper.prop_5_2_asymptotic`, `Paper.prop_5_2_repaired`, `Paper.prop_5_2_repaired_asymptotic`, `Paper.prop_5_2_tight`, `Paper.prop_5_2_conservative`, `Paper.prop_5_2_fallback_false`, `Paper.prop_5_2_printed_cluster`, `Paper.prop_5_2_printed_needs_cluster` | as stated for independent cluster designs; proof repaired (note 7) |
| Lemma B.2 (`app-var-and-intervals.tex:168`) | `Paper.lemma_B_2` | counting step; proof repaired (note 8) |
| Lemma B.3 (`app-var-and-intervals.tex:226`) | `Paper.lemma_B_3` | as stated, `{0, 1}` convention (note 9) |
| Lemma B.4 (`app-var-and-intervals.tex:265`) | `Paper.lemma_B_4` | as stated, with `C = 2` |
| Thm 5.3 (`variance.tex:210`) | `Paper.thm_5_3` | repair (note 10) |
| Lemma B.5 (`app-var-and-intervals.tex:378`) | `Paper.lemma_B_5` | repair, conditional form (note 11) |
| Cor 5.4 (`variance.tex:243`) | `Paper.cor_5_4` | repair (note 11) |
| Thm 6.1 (`no-assumption.tex:17`) | `Paper.thm_6_1` | as stated, for `Var xᵢ > 0` |
| §6 Bernoulli-design remark (`no-assumption.tex:34`) | `Paper.sec_6_binary`, `Paper.sec_6_bernoulli_false` | ambiguous; true under the natural reading (note 12) |
| §7.1 A/A mean squared error (`design.tex:28`) | `Paper.sec_7_1_aa_mse` | as stated |
| §7.1 all-or-nothing design (`design.tex:16`) | `Paper.sec_7_1_all_or_nothing`, `Paper.sec_7_1_variance_max` | convention mismatch (note 13) |
| Prop 7.1 (`design.tex:65`) | `Paper.prop_7_1`, `Paper.prop_7_1_argmax` | as stated, with the factor `p(1 − p)` (note 14) |
| §7.2 remark on `φ = 0` (`design.tex:58`) | `Paper.sec_7_2_phi_zero` | "often" sharpened to "always" (note 14) |
| §7.2 remark on the penalty term (`design.tex:90`) | `Paper.sec_7_2_penalty`, `Paper.sec_7_2_penalty_zero` | as stated (note 14) |
| Prop C.1 (`app-design.tex:90`) | `Paper.prop_C_1`, `Paper.prop_C_1_argmax` | as stated, `±1` assignments (note 15) |
| Prop C.2 (`app-design.tex:165`) | `Paper.prop_C_2`, `Paper.prop_C_2_printed_false` | repair (note 16) |

Non-vacuity witnesses: `Bipartite/NonVacuity.lean` instantiates `Paper.thm_4_3`, `Paper.thm_5_3` and
`Paper.cor_5_4` on a sequence of graphs (`n` outcome units, each with two private diversion units of
weight `1/2`, `p = 1/2`, `y = 1 + x`). `Witness.lean` instantiates `Paper.thm_4_2_asymptotic`,
`Paper.thm_4_3_limit`, `Paper.remark_4_3`, the finite bound of `Paper.thm_4_3_wasserstein`, the
hypotheses of `Paper.lemma_A_4` (all at once, for the errors `τ̂ᵢ − βᵢ` of one experiment) and the
diagonal case of `Paper.lemma_B_4` on the same sequence. Its summands are independent, so
`WitnessSmall.lean` adds dependent instances: a two-unit graph with correlated exposures (Lemmas
A.2, B.2, B.3 and B.4 off the diagonal, the finite bound of Thm 4.2, Prop 7.1) and a cycle sequence
with clusters of size two (`Paper.thm_4_2_asymptotic`). `WitnessFallback.lean` instantiates
`Paper.prop_5_2_asymptotic` and `Paper.prop_5_2_repaired_asymptotic` on a sequence with one
degenerate pair (`𝓔 = {(0, 0)}`).

## Formalization Notes

The estimator theory holds in its main lines. Where a printed claim is shown false (notes 5, 6,
16), the counterexample satisfies the paper's standing hypotheses. Prop 5.2 (note 7) holds as
printed under independent cluster designs; its term-by-term argument does not. Thm 5.3, Cor 5.4 and Lemmas
B.2 and B.5 (notes 8, 10, 11) have no counterexample: the printed claims are neither proved nor
disproved here, and the Lean proves them under stronger or corrected hypotheses. Result numbers
and line references are v3's (`macros.tex`: one counter per section for theorems, propositions,
lemmas and corollaries; assumptions numbered 1–4 globally).

### 1. Setting

`Bipartite.BGraph O D` has non-negative weights with unit row sums; `Bipartite.cdesign p` treats
each cluster of `clus : D → C` independently with probability `p`. Assumption 2 is used as
`p(1 − p) ≥ q > 0` with cluster sizes at most `κ`; `d_div`, `d_out` bound the degrees.

### 2. Thm 4.2: the finite-sample bound

- **Source location**: `estimator.tex:58` (theorem), `proofs.tex:149` (explicit bound).
- **Repaired formulation (`Consistency.lean`)**: no discrepancy. The theorem states only
  `O(d_div d_out³/n)` and consistency under `d_div d_out³ = o(n)`; `Paper.thm_4_2` states the
  proof's explicit bound `κ d_div d_out (M(2 + d_out/(p(1−p))))²/n`, and
  `Paper.thm_4_2_asymptotic` the consistency statement. `Bipartite.mse_le` is a proof step.

### 3. Thm 4.3 and Lemma A.4: hypotheses of Ross's bound

- **Source location**: `estimator.tex:102-107` (Thm 4.3), `app-estimator.tex:12-20` (definition
  of dependency neighbourhoods), `app-estimator.tex:234` (Lemma A.4).
- **Statement discrepancy**: none in Thm 4.3. Lemma A.4 is printed under Ross's definition of
  dependency neighbourhoods, which asks only that each `eᵢ` be independent of the variables
  outside `Nᵢ`. The formalization (`Paper.lemma_A_4`) assumes PaperLib's
  `IsPairDependencyNeighborhood`, which also asks that each pair `(eᵢ, eⱼ)` be independent of
  the variables outside `Nᵢ ∪ Nⱼ`. The two conditions differ: PaperLib's
  `exists_singleton_indep_not_isPairDependencyNeighborhood` gives a family that meets the
  singleton condition and not the pair condition. That family is not a counterexample to the
  bound, which is neither proved nor disproved here under the singleton condition alone.
  Independent cluster designs meet the stronger condition, since each error reads only the
  clusters incident to its unit (`Bipartite.isPairDependencyNeighborhood_dep`). The constant is
  PaperLib's `√26`, which is at most the printed `√28`; the statement keeps `√28` and the
  paper's normalization `X = ((1/n) ∑ᵢ eᵢ)/σ`.
- **Proof route (`Bipartite/Ross.lean`, `Bipartite/CLT.lean`)**: the paper's. With
  `D = κ d_div d_out` (Lemma A.1) and `K = M(2 + d_out/(p(1−p)))` (Lemma A.3), Lemma A.4 gives
  the display in the proof, `d_W ≤ D²K³/(σ³ n²) + √(28/π) D^{3/2} K²/(σ² n^{3/2})`
  (`Paper.thm_4_3_wasserstein`). Under Assumptions 1–3 and the printed `d_div⁴ d_out¹⁰ = o(n)`
  it tends to zero (`Paper.thm_4_3_limit`), and PaperLib's bound `|F(s) − Φ(s)| ≤ 2 √d_W`
  gives convergence in distribution, the theorem as printed (`Paper.thm_4_3`). The remark after
  Thm 4.3 is proved the same way, in distribution (`Paper.remark_4_3`). The display is stated for `(τ̂ − τ)/√Var τ̂` rather than the
  proof's `(τ − τ̂)/√Var τ̂`; the two distances are equal because `N(0, 1)` is symmetric.

### 4. Assumption 4 on the diagonal

- **Source location**: `variance.tex:138`, remark at `variance.tex:155`.
- **Repaired formulation (`ExposureVariance.lean`)**: no discrepancy. The remark (`det Σᵢᵢ > 0`
  iff `xᵢ` takes at least three values) is proved for full-support designs
  (`Paper.assumption_4_diag`), with the single-diversion-unit case as a corollary
  (`Paper.assumption_4_single`).

### 5. App. B.1: the sign of `b_ii`

- **Source location**: `app-var-and-intervals.tex:55`.
- **Statement discrepancy**: with the printed `a_ii`, the normal equations need
  `b_ii = −Cov(xᵢ, xᵢ²)/det Σᵢᵢ`, not the printed `+`.
- **Counterexample (`Bipartite/VarianceEst.lean`)**: the printed sign satisfies the second
  equation only when `Var xᵢ · Cov(xᵢ, xᵢ²) = 0` (`Paper.app_B_1_diag`).
- **Repaired formulation (`Bipartite/VarianceEst.lean`)**: later results take any coefficients
  solving the normal equations (`Bipartite.Solves`); the corrected closed forms solve them.

### 6. Thm 5.1 and the zero-covariance rule

- **Source location**: `variance.tex:44`, `app-var-and-intervals.tex:77` (rule);
  `variance.tex:149` (Thm 5.1).
- **Statement discrepancy**: §5.1 sets `Rᵢⱼ = 0` when `Cov(xᵢ, xⱼ) = 0`, since linear responses
  then give `Cov(τ̂ᵢ, τ̂ⱼ) = 0`. For general designs uncorrelated exposures need not be
  independent, so the rule, and with it Thm 5.1 (`E[V̂] = Var τ̂`), fails.
- **Counterexample (`Bipartite/ZeroCovRule.lean`, `Bipartite/Thm51Counterexample.lean`)**: with
  fair coins `z₁, z₂`, `z₃ = 1[z₁ = z₂]`, `x₁ = (z₁ + z₂)/2`, `x₂ = z₃`, `yₖ = xₖ`:
  `Cov(x₁, x₂) = 0` but `Cov(τ̂₁, τ̂₂) = 1` (`Paper.sec_5_zero_cov_rule_false`). Under complete
  randomization of 2 of 4 diversion units, with Assumption 4 for every pair and uncorrelated
  exposures, `E[V̂] − Var τ̂ = 1/4` (`Paper.thm_5_1_counterexample`).
- **Repaired formulation (same files, `Bipartite/VarianceEst.lean`)**: under independent cluster
  designs the rule is valid and Thm 5.1 holds (`Paper.thm_5_1_cluster`); for any design, solving
  every pair's normal equations gives an unbiased estimator (`Paper.thm_5_1_all_pairs`). Prop B.1
  (`Paper.prop_B_1`) is stated in that form, without the zero rule.

### 7. Prop 5.2: the fallback estimator

- **Source location**: `variance.tex:177`.
- **Statement discrepancy**: none under independent cluster designs (Assumption 2). Prop 5.2
  replaces degenerate pairs by estimable upper bounds and claims
  `0 ≤ E[n V̂'] − n Var τ̂ = O(|𝓔|/n)`. For the printed estimator this holds, with no degree factor.
  The proof is what fails: it argues term by term, but the off-diagonal term as printed, read
  literally (`yᵢ yⱼ · ½(Qᵢᵢ + Qⱼⱼ)`), is not conservative on its own, and does not estimate the
  text's bound `½(Var τ̂ᵢ + Var τ̂ⱼ)`. The displayed definition of `𝓔` writes `det Σᵢᵢ` for
  `det Σᵢⱼ`; we use `det Σᵢⱼ`, as the text does.
- **Counterexample (`Bipartite/Conservative.lean`, `Bipartite/FallbackAggregate.lean`)**: to the
  term-by-term step: with `xᵢ = xⱼ = z` for one fair coin, `yᵢ = z`, `yⱼ = −z`, that term has
  expectation `−2` while `Cov(τ̂ᵢ, τ̂ⱼ) = −1` (`Paper.prop_5_2_fallback_false`). To the conclusion
  without Assumption 2: under complete randomization of 1 of 3 diversion units,
  `E[V̂'] = 51/16 < 39/8 = Var τ̂` (`Paper.prop_5_2_printed_needs_cluster`).
- **Repaired formulation, printed estimator (`Bipartite/FallbackAggregate.lean`,
  `Bipartite/FallbackAsymptotic.lean`)**: under Assumption 2 the excess is exactly
  `(1/n²) ∑ᵢ ∑ⱼ 1[det Σᵢᵢ = 0, xⱼ = xᵢ] βᵢ βⱼ ≥ 0` (`Paper.prop_5_2_printed_cluster`). With
  Assumption 1, `0 ≤ E[n V̂'] − n Var τ̂ ≤ 4M² |𝓔|/n` (`Paper.prop_5_2`), so the bias vanishes when
  `|𝓔| = o(n)` (`Paper.prop_5_2_asymptotic`).
- **Repaired formulation, repaired estimator (`Bipartite/Conservative.lean`,
  `Bipartite/FallbackAsymptotic.lean`)**: taking the off-diagonal fallback to be `½(ĉ'ᵢᵢ + ĉ'ⱼⱼ)`,
  which does follow the text's bound (`variance.tex:166-171`), makes every term conservative:
  `E[V̂'] ≥ Var τ̂` for every design with `Var xᵢ > 0` (`Paper.prop_5_2_conservative`). Its rate is
  weaker. Under Assumptions 1 and 2, `0 ≤ E[n V̂'] − n Var τ̂ ≤ (2M² d_out/(p(1−p))) |𝓔|/n`
  (`Paper.prop_5_2_repaired`), which vanishes when `d_out |𝓔| = o(n)`
  (`Paper.prop_5_2_repaired_asymptotic`). The factor `d_out` belongs to this estimator only: a bad
  pair can have excess exactly `2M²/Var xᵢ` (`Paper.prop_5_2_tight`).

### 8. Lemma B.2: the counting step

- **Source location**: `app-var-and-intervals.tex:168`; proof lines 189, 200, 209.
- **Statement discrepancy**: the bound `(2κ d_div d_out)² = 4m²` holds, but the proof counts
  `C(2m, 2)` pairs, as if both `k` and `l` shared a cluster with `i` or `j`. By the proof's own
  condition (line 200) only `k` need; `l` ranges over `k`'s neighbourhood. Line 189 writes
  `S(i) ∪ S(i)` for `S(i) ∪ S(j)`. No counterexample.
- **Repaired formulation (`VarianceLemmas.lean`)**: counting `k` among the `2m` units and
  `l ∈ 𝒩ₖ`, and symmetrically, gives `4m²` (`Paper.lemma_B_2`; the counting step only).

### 9. Lemma B.3: the `{0, 1}` convention

- **Source location**: `app-var-and-intervals.tex:226`.
- **Repaired formulation (`VarianceLemmas.lean`)**: no discrepancy. With exposures in `[0, 1]`,
  `|aᵢⱼ| + |bᵢⱼ| + |cᵢⱼ| ≤ 1/(2Δ)`, implying the printed `2/Δ` (`Paper.lemma_B_3`); Lemma B.4
  holds with `C = 2` (`Paper.lemma_B_4`). The proof's `[−1, 1]` convention rescales `Δ` (by `2⁶`
  for `det Σᵢᵢ`), so constants do not compare directly across conventions.

### 10. Thm 5.3: the condition on `Δ`

- **Source location**: `variance.tex:210`.
- **Statement discrepancy**: the printed bound is `O((d_div³ d_out⁷ + Δ⁻²)/n)`, with consistency
  when `d_div³ d_out⁷ = o(n)` and `Δ = ω(n^{-1/2})`. It is neither proved nor disproved here; no
  counterexample.
- **Repaired formulation (`Bipartite/VarConsistency.lean`)**: `Paper.thm_5_3` proves consistency
  of `n V̂` (in mean square and in probability) under Assumptions 1–2, degree bounds, `Δ > 0`
  bounding `det Σᵢᵢ` for every `i` and `det Σᵢⱼ` for every pair with `Cov(xᵢ, xⱼ) ≠ 0`,
  `d_div³ d_out⁷ = o(n)`, and `d_div³ d_out³/(Δ² n) → 0` in place of `Δ = ω(n^{-1/2})` (which it
  implies, and equals for bounded degrees). The finite-sample bound multiplies `Δ⁻²` by
  `d_div³ d_out³`.

### 11. Cor 5.4 and Lemma B.5: transposed exponents

- **Source location**: `variance.tex:243`, `app-var-and-intervals.tex:378`.
- **Statement discrepancy**: Cor 5.4 assumes `d_out⁴ d_div¹⁰ = o(n)` but rests on Thm 4.3's
  `d_div⁴ d_out¹⁰ = o(n)`, and the transposed condition implies neither Thm 4.3's nor Thm 5.3's.
  Lemma B.5 assumes `d_out³ d_div⁷` where Thm 5.3 has `d_div³ d_out⁷`, and states `Var τ̂/V̂ → 1`
  while its Chebyshev step bounds `|V̂ − Var τ̂|/Var τ̂`. No counterexample.
- **Repaired formulation (`Bipartite/CIValidity.lean`)**: `Paper.cor_5_4` under
  `d_div⁴ d_out¹⁰ = o(n)` and note 10's condition on `Δ`. `Paper.lemma_B_5` states the proof's
  form as two tail bounds, given consistency of `n V̂` (from `Paper.thm_5_3`) and `n Var τ̂ ≥ c`.

### 12. §6: the "exactly Bernoulli" remark

- **Source location**: `no-assumption.tex:33-34`.
- **Statement discrepancy**: ambiguous. After a design whose exposures "concentrate around `0`
  and `1`", §6 says that "when the design is exactly Bernoulli … the regression-based estimand is
  exactly equal to the ATTE".
- **Counterexample (`Bipartite/Remarks.lean`)**: read as Bernoulli randomization of the diversion
  units, it fails: weights `(1/3, 2/3)` on two fair coins and `y = x³` give `E[τ̂] = 44/45`, ATTE
  `1` (`Paper.sec_6_bernoulli_false`).
- **Repaired formulation (`Bipartite/Remarks.lean`)**: read in context, as `{0, 1}`-valued
  exposures, it holds (`Paper.sec_6_binary`).

### 13. §7.1: the all-or-nothing design

- **Source location**: `design.tex:16`.
- **Statement discrepancy**: a convention mismatch, not an error. "All of the exposure variances
  are 1, which is the largest possible variance" is correct under the `±1` convention of the
  proofs (`proofs.tex:95`, `proofs.tex:548`, `app-design.tex:86`).
- **Repaired formulation (`Bipartite/Remarks.lean`)**: under the main text's `{0, 1}` convention
  every exposure variance is at most `1/4` (`Paper.sec_7_1_variance_max`), attained by this
  design (`Paper.sec_7_1_all_or_nothing`). The argument is the same under either convention.

### 14. Prop 7.1 and §7.2

- **Source location**: `design.tex:65` (Prop 7.1); `design.tex:58`, `design.tex:90` (§7.2).
- **Repaired formulation (`Bipartite/ExposureDesign.lean`, `Design.lean`)**: no discrepancy.
  Exposure-Design is `p(1 − p)` times Corr-Clust (`Paper.prop_7_1`), so the maximizers agree for
  `0 < p < 1` (`Paper.prop_7_1_argmax`; over all partitions only when `card C ≥ card D`). §7.2's
  "often a single cluster" at `φ = 0` holds always (`Paper.sec_7_2_phi_zero`). Its remark that
  cluster designs cannot induce negative correlation, "so the second term of the objective attains
  its maximum when the exposures are uncorrelated", is `Paper.sec_7_2_penalty` (penalty `≤ 0`
  for `φ > 0`) and `Paper.sec_7_2_penalty_zero` (equality iff uncorrelated).

### 15. Prop C.1: `±1` assignments

- **Source location**: `app-design.tex:90`.
- **Repaired formulation (`Design.lean`)**: no discrepancy; with `z ∈ {±1}ᵐ` as printed, the
  expected spread is `4(n − 1)/n` times Exposure-Design at `φ = 1/(n − 1)` (`Paper.prop_C_1`), so
  the maximizers agree (`Paper.prop_C_1_argmax`).

### 16. Prop C.2: signs in the CS reformulation

- **Source location**: `app-design.tex:165`.
- **Statement discrepancy**: the identity needs `w_out = −min{0, ω} ≥ 0` (the proof's `ω⁻`), not
  the printed `min{0, ω}`; the proof also writes `ω = ω⁺ + ω⁻` for `ω = ω⁺ − ω⁻`.
- **Counterexample (`Bipartite/ExposureDesign.lean`)**: two units in different clusters with
  `ω = [[0, −1], [−1, 0]]`: left side `2`, printed right side `−2` (`Paper.prop_C_2_printed_false`).
- **Repaired formulation (`Bipartite/ExposureDesign.lean`)**: the corrected identity
  (`Paper.prop_C_2`).
