# On the Uniform Distribution of Regular Expressions (`arXiv:2103.13175v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sabine Broda, António Machiavelo, Nelma Moreira, and Rogério Reis, *"On the Uniform Distribution of Regular Expressions"* (`arXiv:2103.13175v1`), proved completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *On the Uniform Distribution of Regular Expressions*
- **Author(s)**: Sabine Broda, António Machiavelo, Nelma Moreira, Rogério Reis
- **Copyright**: Copyright © 2021 Sabine Broda, António Machiavelo, Nelma Moreira, Rogério Reis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.13175v1 (`arXiv:2103.13175v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Reuse

The paper investigates the asymptotic enumeration and average Glushkov automaton complexity of standard regular expressions over a finite alphabet $\Sigma$ of size $k \ge 1$ when unions containing absorbing patterns of the form $(\sigma_{i_1} + \cdots + \sigma_{i_k})^\star$ (a permutation of $\Sigma$ parenthesized arbitrarily inside a Kleene star) are excluded, defining the restricted class $\mathcal{R}$ of expressions.

All declarations live inside `namespace Papers.arxiv_2103_13175` and reuse canonical upstream libraries directly:
- **Mathlib**: `RegularExpression` (`Mathlib.Computability.RegularExpressions`), `Language`, `Polynomial`, `HasFPowerSeriesOnBall`, `Complex.Gamma`, `Asymptotics.IsEquivalent`.
- **TauCeti**: `TauCeti.Contour.cauchyIntegralFormula_iteratedDeriv_nullHomologous` (used to prove the Flajolet–Odlyzko singularity-analysis transfer theorem on Δ-domains) and `TauCeti.rouche` (used to isolate the unique dominant real root $\eta_k \in (\rho_k, r_k)$ of $\Delta_k(z)$ inside the disk $|z| \le r_k$).
- **Cslib**: `Cslib.Automata.NA.FinAcc` and `Cslib.Automata.Acceptor.language` (used as the exact carrier for the Glushkov automaton `glushkovAutomaton r`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [RegularExpr.lean](Papers/arxiv_2103_13175/RegularExpr.lean) | Standard regular expressions, absorbing patterns, finite enumerations `stdREFinset`/`rFinset`/`rPFinset`, Lemma 2 (`lem_grcorrect`), and exact recurrences for `bCount`/`rCount`. |
| [KeyholeContour.lean](Papers/arxiv_2103_13175/KeyholeContour.lean) | Δ-domains (`deltaDomain`) and piecewise-`C¹` keyhole contours with null-homologous winding properties. |
| [TransferTheorem.lean](Papers/arxiv_2103_13175/TransferTheorem.lean) | Cauchy-integral little-`o` transfer theorem and Theorem 1 (`thm_approxNewtonBinomial`). |
| [Singularity.lean](Papers/arxiv_2103_13175/Singularity.lean) | `eq_EstCk`, Rouché root isolation `deltaPoly_zero_count`, `eta`, `eta_mem_Ioo` (`eq:EtaBounds`), `tendsto_mul_eta_sq` (`eq:lim_Eta_k`), and `psiPoly` factorization. |
| [Asymptotics.lean](Papers/arxiv_2103_13175/Asymptotics.lean) | Holomorphic square roots `sqrtP`/`sqrtDelta`, Equation (2) (`eq_znB`), Theorem 3 (`thm_asymt_Rk`), and Theorem 4 (`thm_asymt_ratio`, `thm_asymt_ratio_tendsto_zero`). |
| [Letters.lean](Papers/arxiv_2103_13175/Letters.lean) | Letter-count generating function `L_k`, repaired Theorem 5 (`thm_asymt_Lk`) and Theorem 6 (`thm_asymt_letter_ratio`), printed-`eq:gk` counterexamples, Lemma 7 (`lemma_asymptCk`), and Theorem 8 (`thm_UmEmeio`). |
| [GlushkovAutomaton.lean](Papers/arxiv_2103_13175/GlushkovAutomaton.lean) | Position marking `markPositions`, inductive `First`/`Last`/`Follow`/`Follow*` sets, and `glushkovAutomaton : Cslib.Automata.NA.FinAcc`. |
| [GlushkovLanguage.lean](Papers/arxiv_2103_13175/GlushkovLanguage.lean) | Glushkov correctness `glushkovAutomaton_language` and exact language characterizations of `First`, `Last`, and `Follow`. |
| [GlushkovCounts.lean](Papers/arxiv_2103_13175/GlushkovCounts.lean) | Reversal involution `lastSum_eq_firstSum` and exact recurrences and exponential bounds for `rEpsCount`, `firstSum`, `followSum`, `followStarSum`, `transSum`. |
| [TransitionSeries.lean](Papers/arxiv_2103_13175/TransitionSeries.lean) | Analytic generating functions `R_{ε,k}`, `R_{\bar{ε},k}`, `F_k`, `E_k`, `T_k = F_k + E_k`, boundary non-vanishing on `closedBall 0 (eta k)`, and compactness extension past `η_k`. |
| [Transitions.lean](Papers/arxiv_2103_13175/Transitions.lean) | Taylor-coefficient matches for `F_k`, `E_k`, `T_k`, strict positivity of `transitionRatioLimit k`, Theorem 9 (`thm_Um`), and concrete `Fin 2` ground witness `glushkov_ground_witness_k2`. |

## Declaration Map

All 9 numbered/unlabeled theorems and lemmas of `main.tex` (`arXiv:2103.13175v1`), together with Equation (2), key intermediate equations, and the Section 4 Glushkov automaton equivalence, are formalized 1-to-1 under `namespace Papers.arxiv_2103_13175`:

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Theorem 1 (`thm:ApproxNewtonBinomial`, `main.tex:344-360`) | `thm_approxNewtonBinomial`, `thm_approxNewtonBinomial_add_const_isEquivalent` | Faithful |
| Equation (2) (`eq:znB(z)`, `main.tex:398-399`) | `eq_znB` | Faithful |
| Lemma 2 (`lem:grcorrect`, `main.tex:433-437`) | `lem_grcorrect`, `exists_inR_matches'_eq` | Faithful |
| Equation (`eq:EstCk`, `main.tex:533-536`) | `eq_EstCk` | Faithful |
| Theorem 3 (`thm:asymt_Rk`, `main.tex:655-661`) | `thm_asymt_Rk` | Faithful |
| Theorem 4 (`thm:asymt_ratio`, `main.tex:663-673`) | `thm_asymt_ratio`, `thm_asymt_ratio_tendsto_zero` | Faithful |
| Glushkov automaton & language equivalence (`main.tex:691-715`) | `glushkovAutomaton`, `glushkovAutomaton_language`, `mem_glushkovFirst_iff`, `mem_glushkovLast_iff`, `mem_glushkovFollow_iff` | Faithful |
| Theorem 5 (`thm:asymt_Lk`, `main.tex:781-788`) | `thm_asymt_Lk` (repaired); `thm_asymt_Lk_printed_false`, `thm_asymt_Lk_printed_false_two` (counterexamples) | Repaired (see Formalization Notes) |
| Unlabeled Theorem 6 (`main.tex:793-802`) | `thm_asymt_letter_ratio` (repaired); `thm_asymt_letter_ratio_printed_false` (counterexample) | Repaired (see Formalization Notes) |
| Equations (`eq:lim_Eta_k`, `eq:EtaBounds`, `main.tex:806, 870`) | `tendsto_mul_eta_sq`, `eta_mem_Ioo` | Faithful |
| Lemma 7 (`lemma:asymptCk`, `main.tex:879-884`) | `lemma_asymptCk` | Faithful |
| Theorem 8 (`thm:UmEmeio`, `main.tex:899-902`) | `thm_UmEmeio` | Faithful |
| Theorem 9 (`thm:Um`, `main.tex:1174-1180`) | `thm_Um`, `thm_Um_asymp`, `thm_Um_tendsto_one`, `transitionRatioLimit_pos` | Faithful |
| Non-vacuity ground witness (`k = 2`) | `glushkov_ground_witness_k2` | Concrete witness |

## Formalization Notes

### Exponent slip in `eq:gk` (`main.tex:759-760`, `arXiv:2103.13175v1`)

When simplifying the generating function $L_k(z)$ for the total number of letters in Section 4.1, `main.tex:759-760` defines the auxiliary polynomial $g_k(z)$ as
$$g_k^{\mathrm{printed}}(z) = 2 - C_k z^{2k-1}\bigl(h_k(z) - C_k z^{2k-1}\bigr),$$
whereas direct algebraic simplification of `eq:Lk` (`main.tex:729-730`) and `eq:Rk` (`main.tex:497`) yields
$$g_k^{\mathrm{true}}(z) = 2 - C_k z^{2k-1}\bigl(h_k(z) - C_k z^{2k+1}\bigr),$$
with inner exponent $2k + 1$ rather than $2k - 1$. The two expressions differ at $z = \eta_k$ by
$$g_k^{\mathrm{printed}}(\eta_k) - g_k^{\mathrm{true}}(\eta_k) = C_k^2 \eta_k^{4k-2}(1 - \eta_k^2) > 0 \qquad (k \ge 1).$$

Consequently, the exact leading constant in Theorem 5 (`thm:asymt_Lk`, `main.tex:781-788`) and in the following unlabeled letter-ratio theorem (`main.tex:793-802`) is strictly smaller than the value obtained by substituting the literal printed $g_k^{\mathrm{printed}}(\eta_k)$, while the $k \to \infty$ limit in Theorem 8 (`thm:UmEmeio`, `main.tex:899-902`) is unaffected because $C_k^2 \eta_k^{4k-2} \to 0$ by Lemma 7.

In [Letters.lean](Papers/arxiv_2103_13175/Letters.lean), we formalize both sides under standard Lean axioms:
- **Exact difference and refutations of the printed constant**: `Papers.arxiv_2103_13175.gReal_printed_sub_true`, `Papers.arxiv_2103_13175.gReal_printed_ne_true`, `Papers.arxiv_2103_13175.thm_asymt_Lk_printed_false`, `Papers.arxiv_2103_13175.thm_asymt_letter_ratio_printed_false`, and concrete $k = 2$ ground witness `Papers.arxiv_2103_13175.thm_asymt_Lk_printed_false_two`.
- **Repaired theorems and downstream limit**: `Papers.arxiv_2103_13175.thm_asymt_Lk`, `Papers.arxiv_2103_13175.thm_asymt_letter_ratio`, and `Papers.arxiv_2103_13175.thm_UmEmeio`.

### Direct linear-system proof of Theorem 9 (`main.tex:1123-1180`)

In Section 4.2 (`main.tex:1123-1171`), the paper eliminates $T_k(z)$ into a quadratic equation involving a 437-monomial computer-algebra polynomial $q_k(z)$ of degree $10 + 28k$. Instead of reproducing that polynomial by symbolic elimination, [TransitionSeries.lean](Papers/arxiv_2103_13175/TransitionSeries.lean) and [Transitions.lean](Papers/arxiv_2103_13175/Transitions.lean) solve the exact $2 \times 2$ linear system for $(E_k, E^\star_k)$ directly over $\mathbb{C}(z, \sqrt{\Delta_k})$, observe that the determinant factors algebraically as $\sqrt{\Delta_k(z)} \cdot (\sqrt{\Delta_k(z)} + z + 2 z R_{\bar{\varepsilon},k}(z))$, establish non-vanishing of all denominators on $|z| \le \eta_k$ via nonnegative Taylor coefficients and extend past $\eta_k$ by compactness, and evaluate the resulting slope `transitionRatioLimit k` algebraically for all $k \ge 1$ and in the limit $k \to \infty$ without any computer-algebra certificates.
