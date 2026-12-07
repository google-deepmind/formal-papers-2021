# Formalization of `arXiv:2104.14448`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Tobias Harz, *"On smoothing of
plurisubharmonic functions on unbounded domains"*, *Proceedings of the American Mathematical Society*
(2023-01-24).

## Formalization Notes

Three proof-step discrepancies in the compiled source are documented with compiling Lean 4
counterexamples on genuine carriers and adjusted formulations in [Formalization Notes](#formalization-notes):

1. **Section 2 (line 296)**: unshifted truncation $\max(\tilde{\varphi}, -2)$ can be positive on
   $\omega \subseteq \Omega$ (`Papers.arxiv_2104_14448.errata_sec2_unshifted_max_positive`);
   repaired in `Theorem1.lean` by shifting down by the upper bound (`-5`).
2. **Section 3 (line 375)**: with $\|w_0\| = 4$ and threshold $3$, the claimed bound
   $\log 5 < \frac{3}{4}$ fails and $\sigma(z) > 0$ fails at $z = \frac{11}{4}$
   (`Papers.arxiv_2104_14448.errata_sec3_log5_not_lt_three_fourths`,
   `Papers.arxiv_2104_14448.errata_sec3_polydisc_and_positivity_fail_for_valid_weights`);
   repaired in `LogSeries.lean` and `Theorem2.lean` via $\|z\| > 3$ and shifted parameters
   ($\|w_0\| = 5$, threshold $8$).
3. **Section 3 (line 422)**: L'Hôpital's rule justification for $(\lambda')^2 \le L\lambda$ fails when
   $\lambda'$ oscillates near $1^-$
   (`Papers.arxiv_2104_14448.errata_sec3_lhopital_oscillation_counterexample`);
   repaired unconditionally in `SmoothPerturbation.lean` via Glaeser's inequality
   (`Papers.arxiv_2104_14448.sq_deriv_le_mul_of_contDiffOn_nonneg_zero_ge_one`).

This file documents three proof-level statement discrepancies in the compiled source
`main.tex` (Tobias Harz, *On smoothing of plurisubharmonic functions on
unbounded domains*, *Proceedings of the American Mathematical Society*, 2023-01-24, DOI
`https://doi.org/10.1090/proc/16237`, `arXiv:2104.14448v1`; lines 178–459 strictly before
`\end{document}`, excluding `%`-commented draft blocks). None of the main theorems (`Theorem 1`,
`Theorem 2`, `Lemma 1`, the Section 3 cutoff Lemma, `Example 1`, or Section 4) are affected once the
proof parameters and arguments are adjusted as below; all counterexamples compile on genuine carriers
satisfying every standing and local hypothesis of `main.tex`.

---

### 1. Unshifted truncation $\varphi \coloneqq \max(\tilde{\varphi}, -2)$ in Section 2 (line 296)

1. **Source location**: `main.tex`, Section 2, line 296 (inside the
   proof of ``, lines 236–243).
2. **Discrepancy explanation**: Line 296 notes that $\tilde{\varphi} < 4 - \frac{1}{2}|w|^2$ on
   $\Omega$, and immediately defines $\varphi \coloneqq \max(\tilde{\varphi}, -2)$ as the witness
   for Theorem 1(1), which requires $\varphi < 0$ on $\Omega$ (line 239). Because $\tilde{\varphi}$ is
   bounded above by $4$ on $\Omega$ rather than $0$, the unshifted $\max(\tilde{\varphi}, -2)$ can
   take positive values inside $\omega \subseteq \Omega$. Specifically, for a valid dense angle
   sequence $\{\theta_j\} \subset [0, 2\pi]$, convergent logarithmic series $\sigma(z)$ with
   $|\sigma| < 1$ on $\overline{\mathbb{D}}$ (in fact $|\sigma| \le 1/32$), and $\|w_0\| = 2$, the
   point $p = (\frac{7}{8}, 0) \in \omega \subseteq \Omega$ satisfies
   \[
     \tilde{\varphi}(p) = \sigma\!\left(\frac{7}{8}\right) + \log\frac{7}{8} + \frac{1}{2}\log 2
     + \left(\frac{7}{8}\right)^2 \ge -\frac{1}{32} - \frac{1}{7} + 0 + \frac{49}{64} > 0,
   \]
   so $\max(\tilde{\varphi}(p), -2) > 0$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2104_14448/ErrataCounterexamples.lean`):
   - `Papers.arxiv_2104_14448.errata_sec2_unshifted_max_positive`: constructs valid Section 2
     parameters for every $n \ge 2$ and exhibits $p = \mathrm{prodToEuclideanCLE}\, hn\, (7/8, 0) \in \omega \subseteq \Omega$
     satisfying $0 < \max(\tilde{\varphi}(p), -2)$.
4. **Adjusted formulation** (`Papers/arxiv_2104_14448/Theorem1.lean`):
   - Subtracting the upper bound (defining $\varphi \coloneqq \max(\tilde{\varphi}, -2) - 5$, which
     lies in $[-7, -1]$ on $\Omega$ and agrees with $\tilde{\varphi} - 5$ on $\omega$) yields $\varphi < 0$
     everywhere on $\Omega$, strict plurisubharmonicity on $\omega$, and two-sided boundedness as
     stated in `Papers.arxiv_2104_14448.theorem_locboundedC0_bounded` and
     `Papers.arxiv_2104_14448.theorem_locboundedC0`.

---

### 2. Numerical inequality $\log 5 < \frac{3}{4}$ and positivity $\sigma(z) > 0$ for $|z| > \frac{5}{2}$ in Section 3 (line 375)

1. **Source location**: `main.tex`, Section 3, line 375 (proof of
   properties (4) and (5) on lines 371–372 inside the proof of ``).
2. **Discrepancy explanation**: With $\|w_0\| = 4$ and sublevel threshold $3$ in the definition of
   $\Omega$ (lines 361–364), line 375 justifies (4) and (5) by two statements that can fail as
   written:
   - *(a) Polydisc inclusion (5)*: Line 375 states $\log|w - w_0| \le \log 5 < \frac{3}{4}$ for
     $w \in \overline{\mathbb{B}}$, whereas $\log 5 > 1 > \frac{3}{4}$ (since $e < 3 < 5$ and
     $e^3 < 27 < 625 = 5^4$). For valid weights $(\delta_j)$ satisfying Section 3 conditions (1)–(3)
     with $\theta_0 = 0$ ($a_0 = 2$) and $\delta_0$ dominant, at $z = -1 \in \overline{\mathbb{D}}$
     and $w = -w_0/4 \in \overline{\mathbb{B}}$ (so $\|w - w_0\| = 5$), we have $\sigma(-1) > 0$ and
     \[
       \sigma(-1) + \log\|w - w_0\| + \|z\|^2 + \|w\|^2 > 0 + \log 5 + 2 > 3,
     \]
     so $\overline{\mathbb{D}} \times \overline{\mathbb{B}}$ need not be contained in the sublevel
     set $\{p : \sigma(z) + \log\|w - w_0\| + \|z\|^2 + \|w\|^2 < 3\}$.
   - *(b) Sign of $\sigma(z)$ for $|z| > \frac{5}{2}$*: Line 375 asserts $\sigma(z) > 0$ whenever
     $|z| > \frac{5}{2}$. However, since $a_j = (1 + \frac{1}{j}) e^{i\theta_j}$ satisfies
     $|a_j| \le 2$, the point $z = \frac{11}{4}$ satisfies $|z| = \frac{11}{4} > \frac{5}{2}$ and
     $z \notin \bigcup_{j=1}^\infty D_j$ (indeed $|z - a_j| \ge \frac{3}{4}$ for all $j$), yet when
     $\theta_0 = 0$ ($a_0 = 2$) we have $|z - a_0| = \frac{3}{4} < 1$ and $\delta_0 \log \frac{3}{4}$
     dominates the positive tail of $\sigma(z)$, yielding $\sigma(\frac{11}{4}) < 0$. (Note that
     $|z| > 3$ suffices for $|z - a_j| > 1$ and hence $\sigma(z) > 0$ for all $j$.)
3. **Compiling Lean counterexamples** (`Papers/arxiv_2104_14448/ErrataCounterexamples.lean`):
   - `Papers.arxiv_2104_14448.errata_sec3_log5_not_lt_three_fourths`: proves
     $\frac{3}{4} < \log 5$ and $\neg(\log 5 + 2 < 3)$.
   - `Papers.arxiv_2104_14448.errata_sec3_polydisc_and_positivity_fail_for_valid_weights`: for
     every $n \ge 2$, constructs $\theta$, continuous entire subharmonic $u$ with open-disc plateaus
     $D_j$ from Lemma 1, valid weights $\delta$ satisfying Section 3 (1)–(3), and $\|w_0\| = 4$,
     refuting both the threshold-$3$ polydisc inclusion at $(-1, -w_0/4)$ and $\sigma(z) > 0$ at
     $z = \frac{11}{4}$.
4. **Adjusted formulation** (`Papers/arxiv_2104_14448/LogSeries.lean`, `Papers/arxiv_2104_14448/Theorem2.lean`):
   - Using threshold $3$ as a uniform radius bound gives $\sigma(z) > 0$ whenever $\|z\| > 3$
     (`Papers.arxiv_2104_14448.logPotentialSeries_pos_of_one_lt_norm_sub`). Choosing shifted
     parameters $\|w_0\| = 5$, sublevel threshold $8$, collar $3 \le \|w\| \le 4$, and cutoff radius
     $\frac{7}{2}$ preserves all properties (4)–(6) cleanly:
     $\overline{\mathbb{D}} \times \overline{\mathbb{B}} \subset \Omega$ (since
     $\frac{1}{4} + \log 6 + 2 < 8$), $\|z\| \le 3$ on $\Omega \cap \{\|w\| \le 4\}$ (using
     $\log\|w - w_0\| \ge 0$ for $\|w\| \le 4$), and $\log\|w - w_0\| + \|z\|^2 + \|w\|^2 \ge 9$ on
     $3 \le \|w\| \le 4$, proving `Papers.arxiv_2104_14448.theorem_C0C1_bounded` and
     `Papers.arxiv_2104_14448.theorem_C0C1`.

---

### 3. L'Hôpital's rule justification for $(\lambda')^2 \le L \lambda$ in Section 3 (line 422)

1. **Source location**: `main.tex`, Section 3, line 422 (inside the
   proof of the unnumbered Lemma on lines 396–427).
2. **Discrepancy explanation**: Line 422 claims that for any smooth function
   $\lambda : [0, \infty) \to [0, 1]$ with $\{\lambda > 0\} = [0, 1)$ and $\lambda \equiv 1$ near
   $0$, *"an easy application of L'Hospital's rule shows that $(\lambda')^2 \le L \lambda$ for some
   constant $L > 0$."* While the inequality $(\lambda')^2 \le L \lambda$ itself is **true** for every
   such $\lambda$ (by Glaeser's inequality: $0 \le \lambda(t + h) = \lambda(t) + h\lambda'(t) + \frac{1}{2} h^2 \lambda''(\xi)$),
   applying L'Hôpital's rule to $\frac{(\lambda'(t))^2}{\lambda(t)}$ as $t \to 1^-$ requires
   $\lambda'(t) \ne 0$ on some punctured left neighborhood $(a, 1)$ of $1$. Under the stated
   hypotheses on $\lambda$ alone, $\lambda'$ can change sign infinitely often as $t \to 1^-$: defining
   \[
     \lambda(t) \coloneqq \chi(t) + (1 - \chi(t)) \cdot \frac{1}{4}\bigl(2 + \sin(3(1-t)^{-1})\bigr) e^{-(1-t)^{-1}}
   \]
   for $t < 1$ and $\lambda(t) = 0$ for $t \ge 1$ (with $\chi \in C^\infty(\mathbb{R}, [0, 1])$ equal
   to $1$ on $(-\infty, \frac{1}{4}]$ and $0$ on $[\frac{1}{2}, \infty)$), $\lambda$ satisfies every
   hypothesis of the Section 3 Lemma, yet on every interval $(a, 1)$ ($a < 1$) $\lambda'$ takes
   strictly positive values, strictly negative values, and vanishes.
3. **Compiling Lean counterexample** (`Papers/arxiv_2104_14448/ErrataCounterexamples.lean`):
   - `Papers.arxiv_2104_14448.errata_sec3_lhopital_oscillation_counterexample`: constructs the
     $C^\infty$ cutoff $\lambda$ above, verifies all Section 3 Lemma hypotheses (`ContDiffOn ℝ ⊤`,
     range $[0, 1]$, $\{\lambda > 0\} \cap [0, \infty) = [0, 1)$, $\lambda \equiv 1$ near $0$), and
     proves that $\neg \exists a < 1, \forall t \in (a, 1), \lambda'(t) \ne 0$.
4. **Adjusted formulation** (`Papers/arxiv_2104_14448/SmoothPerturbation.lean`):
   - `Papers.arxiv_2104_14448.sq_deriv_le_mul_of_contDiffOn_nonneg_zero_ge_one` proves Glaeser's
     inequality $(\lambda'(t))^2 \le L \lambda(t)$ for **every** cutoff satisfying the exact
     hypotheses of the Section 3 Lemma without any non-oscillation condition, via second-order
     Taylor expansion of the $1$-extension of $\lambda$ on $(-\infty, \infty)$ (after which
     `Papers.arxiv_2104_14448.exists_const_psh_and_strictlyPsh_cutoff_prod` and
     `Papers.arxiv_2104_14448.exists_const_psh_and_isStrictlyPlurisubharmonicOn_cutoff_prod` prove
     the Section 3 Lemma in full generality).

## Source & Attribution

- **Title**: *On smoothing of plurisubharmonic functions on unbounded domains*
- **Author**: Tobias Harz
- **Copyright**: Copyright © Tobias Harz (retained under CC BY 4.0)
- **Source preprint**: [`arXiv:2104.14448`](https://arxiv.org/abs/2104.14448) (`main.tex`)
- **Published journal reference**: *Proceedings of the American Mathematical Society* (2023-01-24),
  DOI [`https://doi.org/10.1090/proc/16237`](https://doi.org/10.1090/proc/16237)
- **Source license**: CC BY 4.0 ([`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/),
  legalcode: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of warranties**: Provided without warranties (see Section 5 of the CC BY 4.0 license).
- **Modification / adaptation notice**: These Lean 4 modules, and `README.md` are an
  AI-generated formalization adapted from the source preprint.
- **Non-endorsement notice**: No endorsement by the original author or licensor of this adapted
  formalization is implied.

## Scope & Compiled TeX Coverage

- **Axiom status**: Every declaration in `Papers.arxiv_2104_14448` and its underlying
  `PaperLib` plurisubharmonic infrastructure is proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
  megatheorems or unproven conjectures.
- **Compiled TeX coverage**: Covers every formalizable result in the compiled body of
  `main.tex` (Abstract and Sections 1–4, lines 178–459 before
  `\end{document}`), excluding `%`-commented unpublished draft notes (`ex:realcore` on lines
  228–234 and the commented remark/proposition on lines 435–444) and post-`\end{document}` text
  (lines 471–473).
- **Reusable plurisubharmonic infrastructure**: Locality of `EReal`-valued plurisubharmonicity,
  sublevel pseudoconvexity, Liouville's theorem, the planar Hopf lemma with $C^1$ outer-annulus
  growth, the identity principle for the $-\infty$ locus, general compactly supported smooth
  perturbation strict plurisubharmonicity (`Complex.IsStrictlyPlurisubharmonicOn`), local
  boundedness (`Complex.IsLocallyBoundedOn`), and the core sets `Complex.pshCore`,
  `Complex.pshCoreLocBounded`, and `Complex.pshCoreSmooth` are formalized in
  [`PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SeveralComplexVariables/Plurisubharmonic/Locality.lean)
  and
  [`PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Core`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SeveralComplexVariables/Plurisubharmonic/Core.lean).
- **Entry module**: [`Papers.arxiv_2104_14448`](Papers/arxiv_2104_14448/).

## Module Architecture & Source Correspondence

| Source item (`main.tex`) | Lean module | Key declarations (`namespace Papers.arxiv_2104_14448`) |
|:--- |:--- |:--- |
| Sec. 1, core inclusion chain (L210) & Example 1 (``, L216–222) | [`ExampleCoreLine.lean`](Papers/arxiv_2104_14448/ExampleCoreLine.lean) | `pshCore_chain_inclusions`, `exampleCoreLineDefining`, `exampleCoreLineDomain`, `complexLineFst`, `isOpen_exampleCoreLineDomain`, `isConnected_exampleCoreLineDomain`, `isPseudoconvex_exampleCoreLineDomain`, `exampleCoreLineDomain_smooth_strictlyPseudoconvex_boundary`, `isStrictlyPlurisubharmonicOn_exampleCoreLineDefining`, `pshCore_exampleCoreLineDomain`, `complexLineFst_subset_pshCoreLocBounded_exampleCoreLineDomain`, `pshCore_ssubset_pshCoreLocBounded_exampleCoreLineDomain`, `pshCore_ne_pshCoreLocBounded_exampleCoreLineDomain` |
| Sec. 2 & 3 shared splitting (`ℂⁿ ≃ ℂ × ℂⁿ⁻¹`), $a_j = (1 + \frac{1}{j})e^{i\theta_j}$, $\sigma(z) = \sum \delta_j \log\|z - a_j\|$ (L261–285, L351–376) | [`LogSeries.lean`](Papers/arxiv_2104_14448/LogSeries.lean) | `fstCoordCLM`, `tailCoordsCLM`, `prodToEuclideanCLE`, `norm_sq_eq_fst_add_tail`, `exists_norm_eq_in_tail`, `circleApproxPt`, `sphere_subset_closure_range_circleApproxPt`, `exists_dense_seq_Icc_two_pi`, `logPotentialSeries`, `isPlurisubharmonicOn_logPotentialSeries`, `exists_weights_logPotential_abs_lt_one`, `exists_weights_logPotential_sec3` |
| Sec. 1, Theorem 1 (``, L236–243) & Sec. 2 (L261–303) | [`Theorem1.lean`](Papers/arxiv_2104_14448/Theorem1.lean) | `theorem_locboundedC0_bounded`, `theorem_locboundedC0` |
| Sec. 3, Lemma 1 (``, L312–349) & open-disc plateau note (L351) | [`SubharmonicDimOne.lean`](Papers/arxiv_2104_14448/SubharmonicDimOne.lean) | `exists_continuous_subharmonic_eq_one_on_discs`, `eq_one_on_closedBall_of_contDiffOn_one_subharmonic`, `lemma_shdimension1` |
| Sec. 3, smooth cutoff & unnumbered Lemma (L385–427) | [`SmoothPerturbation.lean`](Papers/arxiv_2104_14448/SmoothPerturbation.lean) | `sq_deriv_le_mul_of_contDiffOn_nonneg_zero_ge_one`, `exists_smooth_cutoff_unitInterval`, `exists_const_psh_and_strictlyPsh_cutoff_prod`, `exists_const_psh_and_isStrictlyPlurisubharmonicOn_cutoff_prod` |
| Sec. 1, Theorem 2 (``, L246–253) & Sec. 3 (L351–394) | [`Theorem2.lean`](Papers/arxiv_2104_14448/Theorem2.lean) | `theorem_C0C1_bounded`, `theorem_C0C1` |
| Sec. 4 (`\section{Remark}`, L432–433) & Abstract (L182–184) | [`Remark.lean`](Papers/arxiv_2104_14448/Remark.lean) | `exists_bounded_locBounded_psh_not_tendsto_continuous`, `exists_bounded_continuous_psh_not_tendsto_contDiffOn_one`, `exists_bounded_continuous_psh_not_tendsto_bounded_contDiffOn_one`, `abstract_core_separation_and_nonapproximability` |
| Proof-step discrepancy witnesses (L296, L375, L422) | [`ErrataCounterexamples.lean`](Papers/arxiv_2104_14448/ErrataCounterexamples.lean) | `errata_sec3_log5_not_lt_three_fourths`, `errata_sec3_polydisc_and_positivity_fail_for_valid_weights`, `errata_sec2_unshifted_max_positive`, `errata_sec3_lhopital_oscillation_counterexample` |
