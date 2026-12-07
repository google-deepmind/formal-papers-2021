# Asynchronous finite differences in most probable distribution with finite numbers of particles

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Q. H. Liu, *Asynchronous finite differences in most probable distribution with finite numbers of particles* (`arXiv:2110.04155v2`, *Annals of Physics* 441 (2022) 168884).

## Source & Attribution

- **Title**: *Asynchronous finite differences in most probable distribution with finite numbers of particles*
- **Author(s)**: Q. H. Liu
- **Copyright**: Copyright © 2021 Q. H. Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.04155 (`arXiv:2110.04155v2`); DOI: https://doi.org/10.1016/j.aop.2022.168884; Annals of Physics 441 (2022) 168884
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, tables, equations, and theorems from compiled `main.tex` (`arXiv:2110.04155v2`) are formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. All declarations live strictly inside `namespace Papers.arxiv_2110_04155`, reusing Mathlib's forward finite difference `fwdDiff` (`Δ_[h]`), `PaperLib`'s backward finite difference `backwardDiff`, and standard Lean/Mathlib combinatorics and analysis (`Nat.choose`, `Nat.factorial`, `Real.log`, `Real.exp`, `Filter.Tendsto`).

Three compiled-source mathematical discrepancies uncovered during formalization—together with compiling counterexamples and exact sharp hypotheses—as well as the explicit hypotheses required for Section IV occupation monotonicity are documented in [Formalization Notes](#formalization-notes). Note also two minor typographical notations in the source TeX resolved cleanly in the Lean statements: in Table V (`1f2f`, `main.tex:609`), `g_i + 2` stands for `g_{i_max} + 2`, and in the Fermi variation (`main.tex:539-541`), outer parentheses around `+\delta n_i (\alpha + \beta \varepsilon_i)` are restored consistently with Eq. (20).

## Module Map

| Module | Source Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2110_04155/DiscreteCalculus.lean`](Papers/arxiv_2110_04155/DiscreteCalculus.lean) | Section II (`140-352`): differences, quotients, linear class `L`, `1f2f`/`1f2b`/`1b2f`/`1b2b`, Lagrange invariance | `fwdDiffQuot`, `bwdDiffQuot`, `IsDiscreteLinear`, `isDiscreteLinear_int_iff_affine`, `isDiscreteLinear_coord_affine`, `pairDiffFF`–`pairDiff2BB`, `pairDiff_linear_absorb_comm`, `logFactorial` |
| [`Papers/arxiv_2110_04155/BoseDistribution.lean`](Papers/arxiv_2110_04155/BoseDistribution.lean) | Section III (`353-493`): Bose `Ω`, `f`, Tables I–IV, Eqs. (12a)–(12c), Eq. (13), `n → ∞` limit | `boseSingleOmega`, `boseOmega`, `bosePsi1`, `boseFunctional`, `boseSingleLagrangian`, `pairDiffFF_bose_stationary_iff`–`pairDiffBB_bose_stationary_iff`, `boseDistribution_eq_of_oneFtwoB`, `bose_ratios_tendsto_one`, `bose_solutions_ratio_tendsto_one`, `boseSecondArgFF`–`boseSecondArgBB`, `bose1_identity`–`bose3_pos`, `bose_secondOrder_selection_ge_two`, `bose_secondOrder_selection_deg_one`, `nonvacuity_boseDistribution_selection` |
| [`Papers/arxiv_2110_04155/BoltzmannFermi.lean`](Papers/arxiv_2110_04155/BoltzmannFermi.lean) | Section III (`495-570`): Boltzmann `Ω`, Eq. (17), 2nd-order dominance; Fermi `Ω`, Eq. (21), 4 branches, `1f2b` dominance | `boltzSingleOmega`, `boltzOmega`, `boltzFunctional`, `boltz_fwd_firstOrder_iff`, `boltz_bwd_firstOrder_iff`, `boltz_bwd_secondOrder_abs_gt_fwd`, `boltz_solution_pair_dominance`, `boltz_bwd_secondOrder_tendsto_atBot`, `fermiSingleOmega`, `fermiOmega`, `fermiPsi1`, `fermiFunctional`, `fermiDistribution_eq_of_oneFtwoB`, `pairDiff2FB_fermi_strict_max`, `nonvacuity_boltzmann_g4_n2`, `nonvacuity_fermi_g6_n2` |
| [`Papers/arxiv_2110_04155/FiniteParticles.lean`](Papers/arxiv_2110_04155/FiniteParticles.lean) | Section IV (`571-664`): constraints Eq. (22), `ρ_i`, monotonicity, Table V (`n = 1`), `δ ∈ {0,1}`, `N = 1` reduction, `n ≥ 1` extensions Eqs. (25)–(26) | `totalParticles`, `totalEnergy`, `occupationProb`, `occupationProb_tendsto_zero_of_one`, `bose_occupation_antitone`, `boltz_occupation_antitone`, `fermi_occupation_antitone`, `tableV_oneFtwoF_stationary_iff`–`tableV_oneBtwoB_stationary_iff`, `tableV_oneFtwoB_tendsto_atBot`, `tableV_oneBtwoB_tendsto_atBot`, `bose_unified_delta_one_iff`, `singleParticle_unique_occupied_level`, `boseDistribution_all_pos_int`, `fermi_n_one_branches`, `fermi_n_one_tendsto_atBot`, `fermiDistribution_all_pos_int`, `nonvacuity_finiteParticles_single_and_tableV` |
| [`Papers/arxiv_2110_04155/ErrataCounterexamples.lean`](Papers/arxiv_2110_04155/ErrataCounterexamples.lean) | Counterexamples to Section II Eq. (6) at distinct `n^ξ`, Table V `g = 1` omissions, Table V `n_i = 0` caption | `erratum_sol_distinct_branches_counterexample`, `erratum_sol_distinct_branches_diverge_witness`, `erratum_tableV_deg_one_oneBtwoB_not_divergent`, `erratum_tableV_deg_one_oneBtwoF_boundary`, `erratum_tableV_n_zero_arg_eq_zero` |

## Formalization Notes

This section records compiled-source mathematical discrepancies and substantive formalization clarifications found while formalizing Q. H. Liu, *Asynchronous finite differences in most probable distribution with finite numbers of particles* (`arXiv:2110.04155v2`, `main.tex`). Where applicable, each item is paired with a compiling counterexample on genuine domain objects satisfying all standing assumptions of the paper in [`Papers/arxiv_2110_04155/ErrataCounterexamples.lean`](Papers/arxiv_2110_04155/ErrataCounterexamples.lean).

### 1. Evaluating Eq. (6) at Distinct Branch Solutions `n^ξ` (`main.tex:314-327`)

- **Source statement**: In Section II (`arXiv:2110.04155v2`, `main.tex:293-327`), after introducing the four stationary equations (5a)–(5d) with distinct solutions `n¹(α), n²(α), n³(α), n⁴(α)`, Eq. (6) states that the true solution `n^ξ` is the one whose second-order difference `|Δ²Ψ(n^ξ)|` maximizes `{|Δ²Ψ{n¹}|, |Δ²Ψ{n²}|, |Δ²Ψ{n³}|, |Δ²Ψ{n⁴}|}` across the four solutions.
- **Discrepancy**: In Section III (`main.tex:467-484`, Table IV and Eqs. (12a)–(12c)), the paper does not evaluate Eq. (6) at distinct branch solutions `n^ξ`; instead, it compares all four second-order difference operators at a common occupation `n_i ≥ 2`. When evaluated directly at the distinct stationary solutions `n²` (`1f2b`) and `n⁴` (`1b2b`) of Table III for the Bose system, the criterion does not always select the Bose-Einstein `1f2b` solution:
  1. Taking `g = 2`, `α = 0`, `β = 1`, `ε = ln(6/5)`, `n² = 10` solves the `1f2b` stationary equation (yielding Eq. (13)), and `n⁴ = 5` solves the `1b2b` stationary equation. Both satisfy the concavity condition `Δ² < 0`, yet `|Δ²_{1f2b}(10)| = ln(40/39) < ln(25/24) = |Δ²_{1b2b}(5)|`.
  2. Taking `g = 2`, `α = 0`, `β = 1`, `ε = ln 2`, `n² = 2` solves `1f2b` with finite `|Δ²_{1f2b}(2)| = ln(8/5)`, whereas `n⁴ = 1` solves `1b2b` where the `1b2b` second-order branch diverges to `-∞` as `x → 1⁺`.
- **Counterexamples**: [`erratum_sol_distinct_branches_counterexample`](Papers/arxiv_2110_04155/ErrataCounterexamples.lean#L101) and [`erratum_sol_distinct_branches_diverge_witness`](Papers/arxiv_2110_04155/ErrataCounterexamples.lean#L155).
- **Resolution in formalization**: Following the paper's actual Section III derivation, [`bose_secondOrder_selection_ge_two`](Papers/arxiv_2110_04155/BoseDistribution.lean#L819), [`bose_secondOrder_selection_deg_one`](Papers/arxiv_2110_04155/BoseDistribution.lean#L833), and [`pairDiff2FB_fermi_strict_max`](Papers/arxiv_2110_04155/BoltzmannFermi.lean#L793) formalize the second-order magnitude comparison across the four difference operators at a common integer occupation `n ≥ 2` (and [`boltz_solution_pair_dominance`](Papers/arxiv_2110_04155/BoltzmannFermi.lean#L320) proves the distinct-solution comparison for Boltzmann when `n₂ ≥ 2`).

### 2. Table V Degeneracy-`1` Boundary for `1b2b` and `1b2f` (`main.tex:596-619`)

- **Source statement**: Section IV, Table V (`arXiv:2110.04155v2`, `main.tex:596-619`) lists `δ²f = -∞` for `1b2b` at `n_{i_max} = 1` and `-ln((3/2)(g_{i_max} - 1)/g_{i_max})` for `1b2f` at `n_{i_max} = 1`, without requiring `g_{i_max} ≥ 2`.
- **Discrepancy**: Nondegenerate energy levels (`g = 1`) are explicitly allowed in the Bose microstate formula (`(n + 1 - 1)! / (n! 0!) = 1`). When `g = 1`, `boseSingleOmega 1 n = 1` for every `n`, so `boseSecondArgBB 1 x = 1` for all `x > 1` and `-Real.log (boseSecondArgBB 1 x) → 0` (not `-∞`) as `x → 1⁺`. Similarly, at `g = 1` the `1b2f` formula `(3/2)(g - 1)/g` equals `0`, leaving the positive domain `(0, ∞)` of the real logarithm (`pairDiff2BF` at `n = 1` requires `3 ≤ 1 + g`, i.e., `2 ≤ g`).
- **Counterexamples**: [`erratum_tableV_deg_one_oneBtwoB_not_divergent`](Papers/arxiv_2110_04155/ErrataCounterexamples.lean#L200) and [`erratum_tableV_deg_one_oneBtwoF_boundary`](Papers/arxiv_2110_04155/ErrataCounterexamples.lean#L256).
- **Resolution in formalization**: [`tableV_oneBtwoF_secondOrder`](Papers/arxiv_2110_04155/FiniteParticles.lean#L297) and [`tableV_oneBtwoB_tendsto_atBot`](Papers/arxiv_2110_04155/FiniteParticles.lean#L350) include the sharp hypothesis `2 ≤ g` (while [`tableV_oneFtwoB_tendsto_atBot`](Papers/arxiv_2110_04155/FiniteParticles.lean#L334) holds for all `1 ≤ g`), and the analogous Fermi `n = 1` second-order statements ([`fermi_n_one_secondOrder_finite`](Papers/arxiv_2110_04155/FiniteParticles.lean#L590), [`fermi_n_one_tendsto_atBot`](Papers/arxiv_2110_04155/FiniteParticles.lean#L649)) include `3 ≤ g`.

### 3. Table V Caption `ln(-1)` Remark at `n_i = 0` (`main.tex:600-603`)

- **Source statement**: The caption of Table V (`arXiv:2110.04155v2`, `main.tex:600-603`) remarks that for `n_i = 0`, the second-order variation runs into `ln(-1)` for both `1f2b` and `1b2b`.
- **Discrepancy**: In the Table IV rational expressions `(n_i/(n_i - 1))((n_i + g_i)/(n_i + g_i + 1))` (`1f2b`) and `(n_i/(n_i - 1))((n_i + g_i - 2)/(n_i + g_i - 1))` (`1b2b`), substituting `n_i = 0` gives nonzero denominators `-1` and `g_i + 1` (for `1 ≤ g_i` in `1f2b`) and `-1` and `g_i - 1` (for `2 ≤ g_i` in `1b2b`). Thus the rational argument evaluates to `0` rather than `-1` (leaving `(0, ∞)` at the zero boundary rather than at `-1`).
- **Counterexample**: [`erratum_tableV_n_zero_arg_eq_zero`](Papers/arxiv_2110_04155/ErrataCounterexamples.lean#L289).

### 4. Section IV Occupation Monotonicity Hypotheses (`main.tex:580-582`)

- **Source statement**: In Section IV (`arXiv:2110.04155v2`, `main.tex:580-582`), the paper states that in general `n_0 ≥ n_1 ≥ ... ≥ n_{i_max}` from Eqs. (13), (17), and (21) with increasing energy levels `ε_0 < ε_1 < ...`.
- **Clarification**: Monotonicity of the level occupations `n_i` does not follow from increasing energies alone if `β < 0` or if degeneracies `g_i` increase with `i` (since an increase in `g_i` can outweigh the exponential factor `exp(α + β ε_i)`).
- **Resolution in formalization**: `bose_occupation_antitone`, `boltz_occupation_antitone`, and `fermi_occupation_antitone` in [`Papers/arxiv_2110_04155/FiniteParticles.lean`](Papers/arxiv_2110_04155/FiniteParticles.lean) explicitly assume `0 ≤ β` and non-increasing degeneracies (`∀ i ≤ j, g j ≤ g i`), together with `0 < α + β * ε 0` for the Bose denominator `exp(α + β ε_i) - 1` to remain positive.
