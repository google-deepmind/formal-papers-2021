# Irreducible Non-Metrizable Path Systems in Graphs (`arXiv:2104.08770`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the minor statement and proof discrepancies identified while formalizing Daniel Cizma and Nati Linial, *"Irreducible nonmetrizable path systems in graphs"* (`arXiv:2104.08770`, `PaleySystems.tex`), together with verified Lean 4 counterexamples in `Papers/arxiv_2104_08770/Main.lean`.

### 1. System `\eqref{eq:LP1}` Omits the Exclusion `2a ≠ -3` (`PaleySystems.tex`, line 202)

- **Source statement (`PaleySystems.tex`, lines 199–206)**:
  The first constraint in `\eqref{eq:LP1}` is stated for all `a, b, c ∈ R` with `2a = b + c ≠ 3` as `2x_a ≤ x_b + x_c`, claiming that metrizability via `w` (and its cyclic average `\tilde{w}`) implies feasibility of `\eqref{eq:LP1}`.
- **Note**:
  Whenever `-1 ∈ R` and `2, 3 ∈ N`, the element `a = (-3) / 2 = (p - 3) / 2` belongs to `R` (`neg_three_div_two_mem_paleyR`) and satisfies `2a = -3 ≠ 3`. However, `0 - 2a = 3`, so by definition of `P_{0, 2a} = (0, -1, -2, -3)` its cyclic-averaged weight is `3x_1` rather than `2x_a`. Consequently, the minimization inequality `\tilde{w}(P_{0, -3}) ≤ \tilde{w}(0, b, -3)` gives `3x_1 ≤ x_b + x_c`, not `2x_a ≤ x_b + x_c`. (Lines 203 and 227 also carry an unused binder `a` in `a, b, c ∈ R, 3 = b + c` and `a, b, c ∈ R', 3 = b + c`.)
- **Formal counterexample (`lp1_ineq_false_on_zmod_29` in `Main.lean`)**:
  For `p = 29`, the strictly positive cyclic-invariant edge weight `w(s(u, v))` taking value `1` if `u - v = ±1`, `10` if `u - v = ±13`, and `2` otherwise satisfies `w(P_{0, 26}) = 3 ≤ w(Q)` for every `0`-to-`26` simple path `Q` in `G_29`, while `13, 4, 22 ∈ R` satisfy `2 · 13 = 4 + 22 ≠ 3` and `2 · w(s(0, 13)) = 20 > 4 = w(s(0, 4)) + w(s(0, 22))`.
- **Impact & resolution**:
  `\eqref{eq:LP3}` (`line 224`) already passes to `R' = R \ {(p + 3) / 2, (p - 3) / 2}`, removing `a = -3 / 2`. Both `prop:PaleyNonMet` and `thm:main` follow directly from `\eqref{eq:LP3}` (`metrizable_imp_paleyLP3_feasible`) and are unaffected.

### 2. Two-Step Path Claim for `4a = b` in `` (`PaleySystems.tex`, line 271)

- **Source statement (`PaleySystems.tex`, lines 270–271)**:
  In the proof of `` (for `p ≥ 1711`), line 271 asserts that when `4a = b` (`a, b ∈ R'`), there is a 2-step directed path `a → β → b` in `\vec{D}` for every `β ∈ R' \ {a, b}`.
- **Discrepancy & universal counterexample (`not_two_step_path_four_mul` and `exists_paleyPrime_ge_1711_not_two_step_path_four_mul` in `Main.lean`)**:
  For **every** prime `p > 5` with `-1 ∈ R` and `2, 3 ∈ N` (and in particular for infinitely many primes `p ≥ 1711`), taking `a = -1 ∈ R'` and `b = -4 = 4a ∈ R'`, there is **no** vertex `β ∈ R'` admitting a 2-step directed path `a → β → b` in `paleyLP3Digraph`: since `-1 ≠ 1`, any first edge `(-1, β)` must be of type I (`-2 - β ∈ R'`, so `-2 - β ∈ R`); `β = 1` gives `-3 ∈ R` (contradicting `-1 ∈ R` and `3 ∈ N`), whereas `β ≠ 1` forces any second edge `(β, -4)` to be of type I (`2β + 4 = (-2)(-2 - β) ∈ R`, contradicting `-1 ∈ R` and `2 ∈ N`). (An additional concrete small-prime example `(a, b) = (6, 24)` at `p = 53` is recorded in `not_two_step_path_four_mul_zmod_53`.)
- **Resolution in formalization (`PaleyLP3.lean`)**:
  For `p ≥ 77` (`paleyLP3_isStronglyConnected_of_ge_77`), when `4a = b`, we select `c ∈ {-1, 1, 4} ⊆ R'` avoiding both `4a` and `b / 4` (so `4a ≠ c` and `4c ≠ b`) and concatenate two 2-step paths `a → β₁ → c → β₂ → b` from the `4x ≠ y` common-neighbors step (`two_step_of_ne_four_mul`). The remaining primes `p = 29` and `p = 53` are proved strongly connected directly via explicit closed spanning walks (`paleyLP3_isStronglyConnected_29`, `paleyLP3_isStronglyConnected_53`).

### 3. Omitted `1/8` Factor in the Expanded Sum of `` (`PaleySystems.tex`, line 255)

- **Source text (`PaleySystems.tex`, line 255)**:
  In expanding `(1/8) ∑_{i=0}^{p-1} (1 + (x-i/p))(1 + (y-i/p))(1 - (z-i/p))`, the displayed expression writes `p/8 + ∑_{i=0}^{p-1} [...]`, omitting the overall factor `1/8` in front of the sum (as well as the linear terms `(x-i/p) + (y-i/p) - (z-i/p)`, each of which sums to `0` over `𝔽_p`).
- **Resolution (`CharacterSums.lean`)**:
  Restoring the `1/8` prefactor yields the sharper estimate `|#(commonNeighborsDiff hp4 x y z) - p / 8| ≤ (1 / 4) * √p + 9 / 8` (`card_commonNeighborsDiff_sub_le_sharp`), which immediately implies the stated bound `5√p + 1` (`card_commonNeighborsDiff_sub_le`) and extends the analytic proof of `` down to `p ≥ 77`.

### 4. Minor Proof-Exposition & Standing-Hypothesis Notes

- **`` (`PaleySystems.tex`, lines 167, 169)**:
  At line 167, when `l = 0` (`|V(R_1)| = 1`, `V(R_1) = {0}`), both `-1 ∈ V(R_{2k}) ⊆ B` and `1 ∈ V(R_2) ⊆ B` lie in `B`, so the contradiction comes from `P_{-1, 1} = (-1, 0, 1)` rather than `P_{-1, 2} = (-1, 0, 1, 2)` (whereas `1 ∈ V(R_2) ⊆ B` rather than `A`). At line 169, `b ∈ V(R_1) ⊂ B, 0 ∈ V(R_0) ⊂ A` is an index typo for `b ∈ V(R_2) ⊂ B, 0 ∈ V(R_1) ⊂ A`. Both are handled directly in `PaleySystem.lean`.
- **`` (`PaleySystems.tex`, lines 233–236)**:
  The character sum inequality `|∑_{x=0}^{p-1} ∏_{i=1}^k (x - a_i / p)| ≤ (k - 1)√p` implicitly uses `k ≥ 1` and odd prime `p > 2` (for `k = 0`, the empty product sums to `p > -√p`; for `p = 2, k = 1, a_1 = 0`, the sum is `1 > 0`). In the paper's setting (`p ≡ 1 (mod 4)` and `k ∈ {1, 2, 3}`), both standing hypotheses hold automatically; the formal statement (`legendreSym_prod_sub_sum_abs_le`) states `hp2 : p ≠ 2` and `hk : 0 < k` explicitly.
- **Computer check range in `` (`PaleySystems.tex`, lines 148–150, 161)**:
  Line 161 proves `` for `p ≥ 30` and line 150 notes that small primes `5 < p < 1711` are checked computationally. The formalization proves `p = 29` for irreducibility (`paleyPathSystem_isIrreducible_29`) and `p = 29, 53` for strong connectivity (`paleyLP3_isStronglyConnected_29`, `paleyLP3_isStronglyConnected_53`), making `thm:main` unconditional for all primes `p > 5` with `-1 ∈ R` and `2, 3 ∈ N`.

## Source & Attribution

- **Title**: *Irreducible nonmetrizable path systems in graphs*
- **Author(s)**: Daniel Cizma, Nati Linial
- **Copyright**: Copyright © 2022 Daniel Cizma, Nati Linial (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.08770 (`arXiv:2104.08770v1`); DOI: https://doi.org/10.1002/jgt.22854; Journal of Graph Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Daniel Cizma and Nati Linial, *"Irreducible nonmetrizable path systems in graphs"* (`arXiv:2104.08770`, source `PaleySystems.tex`), entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems or additional axioms:

- **Definitions & Petersen Example** (Sections 1–2, ``, ``, ``): consistent symmetric path systems, positive edge-weight metrizability, reductions, irreducibility, and the explicit reducible non-metrizable path system on `SimpleGraph.petersenGraph`.
- **Paley Path Systems & Infinitude** (Section 1 & ``): equivalence between `-1 ∈ R`, `2, 3 ∈ N` and `p ≡ 5 (mod 24)` for primes `p > 5`, Dirichlet infinitude of such primes, consistency and cyclic shift invariance of `paleyPathSystem`, and irreducibility for `p ≥ 30` (`prop:irreducible`) together with a direct proof for `p = 29`.
- **Linear-Inequality & Character-Sum Machinery** (Section 2, ``, ``, ``, ``): the strongly connected LP criterion, the Weil/Burgess multiplicative character sum bound (proved via `ZMod.norm_sum_mulChar_prod_sub_le` under standard Lean axioms), and the Paley common-neighbors estimate (`|#(Γ(x) ∩ Γ(y) \ Γ(z)) - p / 8| ≤ 5√p + 1`, via the sharper `(1/4)√p + 9/8` bound).
- **Non-Metrizability & Main Theorem** (Section 2, ``, ``, ``, ``): cyclic averaging reduction to `\eqref{eq:LP3}`, strong connectivity for all `p ≥ 77` (with a repaired 4-step argument for `4a = b`) and explicit closed spanning walks for `p = 29` and `p = 53`, yielding an unconditional proof of `` across all Paley primes `p > 5` with `-1 ∈ R` and `2, 3 ∈ N` without relying on unverified external computation.
- **Section 3 Open Questions**: Section 3's `Conjecture` and `Open Problem 1` are formalized as open `Prop` definitions (`erdosRenyiIrreducibleNonMetrizableConjecture` and `almostAllPathSystemsIrreducibleNonMetrizableQuestion`) over `SimpleGraph.binomialRandom (Fin n) (1/2)`. Open Problem 2 (whether irreducibility has an efficient recognition algorithm) and Open Problem 3 (characterizing when consistent path systems on a bipartition extend to a consistent non-metrizable path system on `G`) are open-ended complexity/classification prompts not stated as formal `Prop` claims.

## Module & Theorem Map

| Source item (`PaleySystems.tex`) | Lean declaration (`Papers.arxiv_2104_08770`) | Module |
|:--- |:--- |:--- |
| ``, `` | `PathSystem`, `PathSystem.IsConsistent`, `walkWeight`, `PathSystem.IsMetrizable`, `PathSystem.IsReduction`, `PathSystem.IsIrreducible` | `PathSystem.lean` |
| `` | `petersenPathSystem`, `petersenPathSystem_isConsistent`, `petersenPathSystem_isReduction`, `not_petersenPathSystem_isIrreducible`, `not_petersenPathSystem_isMetrizable` | `PathSystem.lean` |
| Section 1 (`p ≡ 5 (mod 24)`, Dirichlet) | `paleyPrime_mod_24_eq_5_iff`, `paleyPrime_ge_29`, `exists_paleyPrime_gt` | `PaleySystem.lean` |
| Section 1 (`\mathcal{P}_p`) | `paleyPathSystem`, `paleyPathSystem_isConsistent`, `paleyShiftIso`, `paleyPathSystem_shift` | `PaleySystem.lean` |
| `` (+ `p = 29`) | `paleyPathSystem_isIrreducible_of_ge_30`, `paleyPathSystem_isIrreducible_29`, `paleyPathSystem_isIrreducible` | `PaleySystem.lean` |
| ``, `` | `ineqDigraph`, `IsIneqFeasible`, `eq_of_isIneqFeasible_of_isStronglyConnected`, `isIneqFeasible_iff_forall_eq_two_of_isStronglyConnected` | `LinearSystem.lean` |
| `` | `quadraticChar_prod_sub_sum_abs_le`, `legendreSym_prod_sub_sum_abs_le` | `CharacterSums.lean` |
| `` | `commonNeighborsDiff`, `card_commonNeighborsDiff_sub_le_sharp`, `card_commonNeighborsDiff_sub_le` | `CharacterSums.lean` |
| `\eqref{eq:LP3}` & cyclic averaging | `PaleyRPrime`, `PaleyLP3Idx`, `paleyLP3Digraph`, `cyclicAvgWeight`, `metrizable_imp_paleyLP3_feasible` | `PaleyLP3.lean` |
| `` | `paleyLP3_isStronglyConnected_of_ge_77`, `paleyLP3_isStronglyConnected_29`, `paleyLP3_isStronglyConnected_53`, `paleyLP3_isStronglyConnected` | `PaleyLP3.lean` |
| `` | `paleyPathSystem_not_isMetrizable` | `Main.lean` |
| `` & infinite family | `paleyPathSystem_isIrreducible_and_not_isMetrizable`, `paleyPathSystem_29_consistent_irreducible_nonMetrizable`, `exists_infinite_paleyPathSystem` | `Main.lean` |
| Formalization notes counterexamples | `neg_three_div_two_mem_paleyR`, `lp1_ineq_false_on_zmod_29`, `not_two_step_path_four_mul`, `exists_paleyPrime_ge_1711_not_two_step_path_four_mul`, `not_two_step_path_four_mul_zmod_53` | `Main.lean` |
| Section 3 `Conjecture`, `Open Problem 1` | `erdosRenyiIrreducibleNonMetrizableConjecture`, `almostAllPathSystemsIrreducibleNonMetrizableQuestion` | `Main.lean` |

## Upstream Mathematical Building Blocks Reused

- `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Path` (`Mathlib.Combinatorics.SimpleGraph.Paths`)
- `SimpleGraph.petersenGraph` (`PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic`)
- `FiniteField.paleyGraph`, `FiniteField.paleyGraph_adj_iff`, `FiniteField.paleyGraph_adj_iff_quadraticChar_eq_one` (`PaperLib.NumberTheory.LegendreSymbol.PaleyClique`)
- `Digraph`, `Digraph.IsStronglyConnected` (`PaperLib.Combinatorics.Digraph.Connectivity`)
- `ZMod.norm_sum_mulChar_prod_sub_le` (`PaperLib.NumberTheory.ExponentialSum.PerelmuterSum`)
- `SimpleGraph.binomialRandom` (`Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs`)
- `Nat.forall_exists_prime_gt_and_modEq`, `legendreSym`, `quadraticChar`, quadratic reciprocity (`Mathlib.NumberTheory.*`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2104_08770'
lake exe axioms --module 'Papers.arxiv_2104_08770'
```

See `## Formalization Notes` for statement and proof discrepancies encountered during formalization.
