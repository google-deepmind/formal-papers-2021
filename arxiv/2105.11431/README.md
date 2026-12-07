# A lower bound for the $n$-queens problem (`arXiv:2105.11431v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zur Luria and Michael Simkin, *"A lower bound for the $n$-queens problem"* (`arXiv:2105.11431v2`, compiled from `torus.tex`).

## Main Results

All declarations live in `namespace Papers.arxiv_2105_11431` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.

| Source item (`torus.tex`) | Lean declaration | Module |
| --- | --- | --- |
| Theorem 1.1 (`thm:main`, L147–152) | `thm_main`, `thm_main_eventually` | `MainTheorem.lean` |
| Rivin–Vardi–Zimmerman limit (L154–157) | `cor_rivin_vardi_zimmerman` | `MainTheorem.lean` |
| Concluding-remark `liminf` bound (L647) | `cor_root_ratio_eventually_ge`, `cor_liminf_root_ratio_ge` | `MainTheorem.lean` |
| Algorithm 2.1 (`alg:rga`, L188–202) | `rgaPMF`, `rgaMeasure`, `rgaBoard`, `rgaAvail` | `RGAProcess.lean` |
| Algorithm 2.2 (`alg:absorption`, L215–230) | `absorptionStep`, `runAbsorption`, `completeByAbsorption` | `AbsorbingAlgorithm.lean` |
| Proposition 3.1 (`prop:dynamic concentration`, L245–251) | `prop_dynamic_concentration`, `tendsto_prob_isConcentratedRGATraj` | `RGAConcentration.lean` |
| Theorem 3.2 (`thm:azuma`, Wormald 1995 Lemma 1, L259–264) | `thm_azuma`, `supermartingale_measureReal_sub_ge_le_exp_const` | `RGAConcentration.lean` |
| Definition 4.1 (`def:epsilon absorbing`, L355–357) | `IsAbsorbing` | `Defs.lean` |
| Lemma 4.2 (`lem:absorbing procedure works`, L359–361) | `lem_absorbing_procedure_works` | `AbsorbingAlgorithm.lean` |
| Lemma 4.3 (`lem:an abundance of absorbers`, L380–382) | `lem_an_abundance_of_absorbers`, `lem_an_abundance_of_absorbers_exp` | `CouplingAndAbundance.lean` |
| Definition 4.4 & Fig. 1 (`fig:safe absorbers`, L390–408) | `IsSafeAbsorber`, `safeAbsorbers`, `fig_safe_absorber_example` | `Defs.lean`, `BoardAndQueens.lean` |
| Observation 4.5 (`obs:safe absorbers survive`, L412–414) | `safeAbsorbers_mono_of_toroidal` | `BoardAndQueens.lean` |
| Claim 4.6 (`clm:safe absorber probability`, L424–429) | `clm_safe_absorber_probability` | `BinomialSafeAbsorber.lean` |
| Definition 4.7 & Fig. 2 (`fig:balanced`, L462–477) | `IsBalanced`, `fig_balanced_grid20_example` | `Defs.lean`, `BalancedPositions.lean` |
| Unlabelled Claim `S ⊆ balanced` (L479–481) | `isBalanced_of_mem_repairedBalancedSet`, `isBalanced_of_mem_balancedBandSet_of_dvd_ten` | `BalancedPositions.lean` |
| Claim (`clm:S intersection large`, L489–491) | `card_row_inter_repairedBalancedSet_ge`, `card_col_inter_repairedBalancedSet_ge` | `BalancedPositions.lean` |
| Claim (`clm:many balanced positions`, L499–501) | `card_balancedCandidates_ge` | `BalancedPositions.lean` |
| Theorem (`thm:bounded differences`, Warnke 2016 Cor. 1.4, L513–518) | `ProbabilityTheory.measureReal_abs_sub_integral_ge_le_setBernoulli` | `PaperLib.Probability.Concentration.BernoulliBoundedDifferencesExtra` |
| Claim (`clm:tR contained in QT`, L526–528) | `clm_tR_contained_in_QT` | `CouplingAndAbundance.lean` |
| Claim (`clm:tR has lots of absorbers`, L538–540) | `clm_tR_has_lots_of_absorbers`, `clm_tR_has_lots_of_safe_absorbers` | `BinomialSafeAbsorber.lean` |
| Claim (`clm:tR Lipschitz`, L544–546) | `clm_tR_lipschitz` | `BinomialSafeAbsorber.lean` |

## Module Structure

- `Papers/arxiv_2105_11431.lean`: umbrella exporting all paper modules.
- `Papers/arxiv_2105_11431/Defs.lean`: board coordinates, lines, classical/toroidal/far diagonals, partial and complete $n$-queens configurations, availability, absorbers, safe absorbers, and balanced positions.
- `Papers/arxiv_2105_11431/BoardAndQueens.lean`: line-intersection geometry, far-diagonal counts, safe-absorber survival (`obs:safe absorbers survive`), and Figure 1 verification.
- `Papers/arxiv_2105_11431/AbsorbingAlgorithm.lean`: absorption replacement, Algorithm 2, Lemma `lem:absorbing procedure works`, and the absorption preimage bound.
- `Papers/arxiv_2105_11431/BalancedPositions.lean`: balanced position sets, row/column intersection bounds, balanced candidate counts, and Figure 2 verification.
- `Papers/arxiv_2105_11431/RGAProcess.lean`: Algorithm 1 trajectory space, PMF/measure, filtration, and one-step conditional expectation formula.
- `Papers/arxiv_2105_11431/RGAStoppedProcess.lean`: stopping times $\tau$ and $\tau_\ell$, stopped shifted processes $S_\ell^{\pm}$, adaptedness, and $O(1)$ increment bounds.
- `Papers/arxiv_2105_11431/RGASupermartingale.lean`: conditional drift calculation showing $S_\ell^+$ and $S_\ell^-$ are supermartingales.
- `Papers/arxiv_2105_11431/RGAConcentration.lean`: supermartingale Azuma–Hoeffding inequality (`thm:azuma`) proved via `TauCeti.Probability.Moments.Azuma`, union bound proving Proposition `prop:dynamic concentration`, and the $n^{-2/5}$ relative availability estimate.
- `Papers/arxiv_2105_11431/BinomialSafeAbsorber.lean`: safe-absorber probability in binomial subsets, Lipschitz bound for `nonThreatenedSet`, and bounded-differences concentration of safe absorbers.
- `Papers/arxiv_2105_11431/CouplingAndAbundance.lean`: uniform $[0,1]$ coupling between Algorithm 1 and the binomial subset, Claim `clm:tR contained in QT`, and Lemma `lem:an abundance of absorbers`.
- `Papers/arxiv_2105_11431/EnumerationBounds.lean`: trajectory overcounting, factorial/Stirling bounds, and asymptotic convergence of the subexponential correction factor.
- `Papers/arxiv_2105_11431/MainTheorem.lean`: Theorem `thm:main`, the Rivin–Vardi–Zimmerman limit, and the concluding-remark `liminf` bound.
- `Papers/arxiv_2105_11431/Errata.lean`: formal counterexamples for the balanced-band formalization note documented in `## Formalization Notes`.

Supporting reusable probability theory formalized in `PaperLib/`:

- `PaperLib/Probability/Concentration/BernoulliBoundedDifferencesExtra.lean`: Bennett-type bounded-differences inequality for product Bernoulli and `setBer` measures (Warnke 2016, Corollary 1.4).

## Formalization Notes

One localized formulation discrepancy in the `arXiv:2105.11431v2` compiled LaTeX source (`torus.tex:466-470, 479-487`, the off-by-one boundary in the unlabelled balanced-set inclusion claim) is documented below with a formal counterexample and repair (`Papers/arxiv_2105_11431/Errata.lean`, `Papers/arxiv_2105_11431/BalancedPositions.lean`). It is a minor formulation slip that leaves Theorem `thm:main` and the paper's proof architecture intact. (Two earlier `v1` formulation slips—absorber condition (b) at `torus.tex:209` and the initial vanishing of $\varepsilon(t)$ at `torus.tex:240, 246`—were corrected by the authors in `v2`.)

### 1. Unlabelled balanced-set inclusion claim (`torus.tex:466-470, 479-487`, `arXiv:2105.11431v2`)

- **Compiled statement**: Section 4 (`torus.tex:466-470`) defines $S \subseteq [n]^2$ by excluding the bands $x - n/10 \le y \le x + n/10$ and $\frac{9}{10} n - x \le y \le \frac{11}{10} n - x$, and the unlabelled Claim (`torus.tex:479-481`) asserts that every $(x, y) \in S$ is balanced (meaning $|\ell_1^{\mathrm{far}}(x, y)|, |\ell_2^{\mathrm{far}}(x, y)| \ge n/10$).
- **Note**: Since $|\ell_1^{\mathrm{far}}(x, y)| = |x + y - (n + 1)|$, the strict inequality $x + y > \frac{11}{10} n$ gives $x + y - (n + 1) > \frac{n}{10} - 1$. When $10 \mid n$, integrality forces $x + y - (n + 1) \ge n/10$, so the claim holds (`isBalanced_of_mem_balancedBandSet_of_dvd_ten` in `BalancedPositions.lean`). When $10 \nmid n$, however, the strict inequality $x + y - (n + 1) > n/10 - 1$ does not imply $x + y - (n + 1) \ge n/10$. For any $n = 10k + 5$ ($k \ge 1$), the square $(6k + 4, 5k + 2) \in [n]^2$ (e.g., $(10, 7)$ for $n = 15$) belongs to $S$ yet satisfies $|\ell_1^{\mathrm{far}}(x, y)| = k < k + 1/2 = n/10$.
- **Formal counterexample**: In `Papers/arxiv_2105_11431/Errata.lean`, `erratum_balancedBandSet_n15` verifies the concrete counterexample at $n = 15$, and `erratum_balancedBandSet_family` proves the failure for the infinite family $n = 10k + 5$ ($k \ge 1$).
- **Formalization**: Centering the anti-diagonal exclusion band at $n + 1$ instead of $n$ — i.e., defining $S_{\mathrm{rep}} = \{(x, y) \in [n]^2 : |x - y| \ge n/10 \text{ and } |x + y - (n + 1)| \ge n/10\}$ (`repairedBalancedSet` in `Papers/arxiv_2105_11431/BalancedPositions.lean`, matching Figure 2 / `flag2.png`) — restores the exact symmetry $(r, c) \mapsto (n + 1 - r, c)$ invoked at `torus.tex:494` as well as Claims `clm:S intersection large` and `clm:many balanced positions` for all $n$ (not only multiples of $10$).

## Source & Attribution

- **Title**: *A lower bound for the $n$-queens problem*
- **Author(s)**: Zur Luria, Michael Simkin
- **Copyright**: Copyright © 2021 Zur Luria, Michael Simkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.11431 (`arXiv:2105.11431v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
