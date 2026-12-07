# Lean 4 Formalization of *$L^p$ Maximal Estimates for Quadratic Weyl Sums* (`arXiv:2103.05555v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Roger Baker's paper
*$L^p$ maximal estimates for quadratic Weyl sums* (`arXiv:2103.05555v1`), proved entirely
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with a local
repair to the quadratic Fresnel asymptotic in Lemma 4 and an explicit $N \ge 2$ domain guard
in the main theorem (`## Formalization Notes`).

## Formalization Notes

The notes below record statement discrepancies and explicit domain guards identified in the
compiled LaTeX source `main.tex` (`arXiv:2103.05555v1`) of Roger Baker,
*$L^p$ maximal estimates for quadratic Weyl sums*, together with formal counterexamples
under standard Lean axioms and repaired formalizations.

### 1. Main Term in the Quadratic Fresnel Asymptotic (Lemma 4)

- **Source location**: `main.tex:224-229` (`arXiv:2103.05555v1`),
  Lemma 4 (`main.tex:224-229`).
- **Printed statement**: For real $A > 0$ and $X > 0$,
  $$\int_{-X}^{X} e(A \gamma^2)\, d\gamma = \frac{1}{2\sqrt{A}} + \frac{\lambda}{AX}$$
  with $|\lambda| \le 7/12$.
- **Note**: Because $\gamma \mapsto e(A \gamma^2)$ is even (not Hermitian),
  doubling $\int_0^Y e(x^2)\, dx = \frac{e(1/8)}{2\sqrt{2}} + O(Y^{-1})$ adds two copies of
  $e(1/8)$ rather than $e(1/8) + e(-1/8)$ (`main.tex:245-248`). Since
  $e(1/8) = \frac{1+i}{\sqrt{2}}$, we have $\frac{2\,e(1/8)}{2\sqrt{2}} = \frac{1+i}{2}$, so
  the rescaled main term is $\frac{1+i}{2\sqrt{A}}$ rather than $\frac{1}{2\sqrt{A}}$.
- **Formal refutation (`Errata.lean`)**:
  - `Papers.arxiv_2103_05555.not_lemma4_unrepaired_at_one_ten`: proves under standard Lean
    axioms (`propext`, `Classical.choice`, `Quot.sound`) that no $\lambda \in \mathbb{C}$ with
    $\|\lambda\| \le 7/12$ satisfies the printed identity at $(A, X) = (1, 10)$ (comparing with
    the true asymptotic forces $\|i/2\| = 1/2 \le 7/60$, a contradiction).
  - `Papers.arxiv_2103_05555.not_lemma4_unrepaired`: refutes the universally quantified
    printed statement for all $A, X > 0$.
- **Repaired formalization and downstream validity (`OscillatoryIntegrals.lean`,
  `LowerBoundAndMain.lean`)**:
  - `Papers.arxiv_2103_05555.integral_stdExp_sq_eq` and
    `Papers.arxiv_2103_05555.integral_stdExp_mul_sq_eq` prove the amended identity
    $$\int_{-X}^{X} e(A \gamma^2)\, d\gamma = \frac{1+i}{2\sqrt{A}} + \frac{\lambda}{AX}$$
    with $|\lambda| \le 7/12$ for all $A, X > 0$.
  - Because $\left|\frac{1+i}{2\sqrt{A}}\right| = \frac{1}{\sqrt{2A}} > \frac{1}{2\sqrt{A}}$,
    the Section 4 oscillatory-integral lower bound Eq. (1.6) (`main.tex:173, 418-427`)
    and the main theorem (Eq. (1.2)) continue to hold under standard Lean axioms, proved in
    `Papers.arxiv_2103_05555.norm_quadOscIntegral_sub_sq_ge` and
    `Papers.arxiv_2103_05555.quadWeylMaxMoment_order_of_magnitude`.

### 2. Explicit Domain Guard $N \ge 2$ in the Main Theorem (Eq. (1.2))

- **Source location**: `main.tex:124-140` (`arXiv:2103.05555v1`), unnumbered Theorem (Eq. (1.2)).
- **Note**: The printed theorem leaves the lower bound on $N$ implicit. Because $b(4) = 1$
  and $\log 1 = 0$, at $N = 1$ and $p = 4$ we have $M_4(1) = 1$ while
  $1^{a(4)} (\log 1)^{b(4)} = 0$, so the upper bound $M_p(N) \ll_p N^{a(p)} (\log N)^{b(p)}$
  requires $N \ge 2$ (as is standard in analytic number theory when $\log N$ appears in an
  asymptotic; for $p \ne 4$, $b(p) = 0$ and the two-sided bound also holds at $N = 1$).
- **Formalization (`UpperBound.lean`, `LowerBoundAndMain.lean`)**:
  - `Papers.arxiv_2103_05555.quadWeylMaxMoment_le_upper`,
    `Papers.arxiv_2103_05555.quadWeylMaxMoment_ge_lower`, and
    `Papers.arxiv_2103_05555.quadWeylMaxMoment_order_of_magnitude` state the hypothesis
    `2 ≤ N` explicitly for all real $p \ge 1$.

## Source & Attribution

- **Title**: *$L^p$ maximal estimates for quadratic Weyl sums*
- **Author(s)**: Roger Baker
- **Copyright**: Copyright © 2021 Roger Baker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.05555 (`arXiv:2103.05555v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from
  the source preprint. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **External citations proved directly**: All cited literature inputs used in the paper's
  proofs—Baker (1982/1992) on simultaneous Diophantine approximation for quadratic Weyl sums
  (Lemma 1), Vaughan (1997, Theorems 7.2 and 7.3) on major-arc approximation and van der
  Corput oscillatory integral bounds (Lemmas 2 and 5), and Estermann (1962) and Davenport
  (1980, Chapter 2) on complete quadratic modular sums (Lemma 3)—are proved directly in Lean
  from `Mathlib` and `PaperLib` foundations.
- **Statement discrepancy repaired**: The main term $\frac{1}{2\sqrt{A}}$ printed in
  Lemma 4 (`main.tex:224-229`) does not hold as stated (`not_lemma4_unrepaired` in
  `Errata.lean`) and is amended to $\frac{1+i}{2\sqrt{A}}$ in
  `integral_stdExp_mul_sq_eq` (`OscillatoryIntegrals.lean`), leaving all downstream results
  including the main theorem intact. See `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2103_05555/Defs.lean` | Core definitions: `quadWeylSum`, `quadWeylMax`, `maxPhaseTime`, `quadWeylMaxMoment`, `quadModSum`, `quadOscIntegral`, `upperExponent`, `logExponent`, plus continuity, periodicity, Lipschitz, and trivial-bound APIs. |
| `Papers/arxiv_2103_05555/GaussSumBounds.lean` | Lemma 3: general upper bound `norm_quadModSum_le` and exact odd-modulus evaluation `quadModSum_one_of_odd` (generalizing the paper by omitting the unused $\gcd(q, a_1) = 1$ hypothesis). |
| `Papers/arxiv_2103_05555/OscillatoryIntegrals.lean` | Lemma 4 (repaired): `integral_stdExp_sq_eq`, `integral_stdExp_mul_sq_eq`; Lemma 5: `norm_quadOscIntegral_le`; Section 4 lower bound Eq. (1.6): `norm_quadOscIntegral_sub_sq_ge`. |
| `Papers/arxiv_2103_05555/OddTotientSums.lean` | Lemma 6: odd Möbius identity `tsum_odd_moebius_div_sq` and parts (i)–(iii) (`sum_odd_totient_sub_le`, `sum_odd_totient_div_rpow_ge`, `sum_odd_totient_div_sq_ge`). |
| `Papers/arxiv_2103_05555/DiophantineAndMajorArc.lean` | Lemma 1 (`exists_rat_approx_of_norm_quadWeylSum_ge`, via Weyl differencing and Kusmin–Landau) and Lemma 2 (`norm_quadWeylSum_sub_major_approx_le`). |
| `Papers/arxiv_2103_05555/UpperBound.lean` | Section 3 (upper bound): superlevel set `majorSupportSet`, off-support bound, Diophantine sharpening `exists_major_arc_of_mem_majorSupportSet`, $p = 2$ comparison with $p = 3$, and `quadWeylMaxMoment_le_upper` for all $p \ge 1$ and $N \ge 2$. |
| `Papers/arxiv_2103_05555/LowerBoundAndMain.lean` | Section 1 ($p > 4$) and Section 4 ($1 \le p \le 4$) lower bounds (`quadWeylMaxMoment_ge_lower`) and Main Theorem Eq. (1.2) (`quadWeylMaxMoment_order_of_magnitude`) for all $p \ge 1$ and $N \ge 2$. |
| `Papers/arxiv_2103_05555/Errata.lean` | Formal counterexamples `not_lemma4_unrepaired_at_one_ten` and `not_lemma4_unrepaired` to the unmodified printed Lemma 4. |

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2103_05555` | Notes |
|:--- |:--- |:--- |
| Section 1 (`S(x, t)`, `t(x)`, `M_p(N)`, `S(q, \mathbf{a})`, `I(\boldsymbol{\beta})`, `a(p)`, `b(p)`) | `quadWeylSum`, `quadWeylMax`, `maxPhaseTime`, `quadWeylMaxMoment`, `quadModSum`, `quadOscIntegral`, `upperExponent`, `logExponent` | `Defs.lean` |
| Unnumbered Theorem (Eq. (1.2), `main.tex:124-140`) | `quadWeylMaxMoment_order_of_magnitude` | Holds for all $p \ge 1$ and all $N \ge 2$; `LowerBoundAndMain.lean` |
| Lemma 1 (`main.tex:185-197`) | `exists_rat_approx_of_norm_quadWeylSum_ge` | `DiophantineAndMajorArc.lean` |
| Lemma 2 (`main.tex:199-208`) | `norm_quadWeylSum_sub_major_approx_le` | `DiophantineAndMajorArc.lean` |
| Lemma 3(i) (`main.tex:210-212`) | `norm_quadModSum_le_sqrt_two_mul`, `norm_quadModSum_le` | `GaussSumBounds.lean` |
| Lemma 3(ii) (`main.tex:214-222`) | `quadModSum_one_of_odd_mod_four_eq_one`, `quadModSum_one_of_odd_mod_four_eq_three`, `quadModSum_one_of_odd`, `norm_quadModSum_one_of_odd` | Generalizes source by omitting unused $(q, a_1) = 1$; `GaussSumBounds.lean` |
| Lemma 4 (`main.tex:224-249`) | `integral_stdExp_sq_eq`, `integral_stdExp_mul_sq_eq` (repaired); `not_lemma4_unrepaired_at_one_ten`, `not_lemma4_unrepaired` (counterexamples) | Main term repaired from $1/(2\sqrt{A})$ to $(1+i)/(2\sqrt{A})$; `OscillatoryIntegrals.lean`, `Errata.lean`, `## Formalization Notes` |
| Lemma 5 (`main.tex:251-258`) | `norm_quadOscIntegral_le` | `OscillatoryIntegrals.lean` |
| Lemma 6(i)–(iii) (`main.tex:260-309`) | `tsum_odd_moebius_div_sq`, `sum_odd_totient_sub_le`, `sum_odd_totient_div_rpow_ge`, `sum_odd_totient_div_sq_ge` | `OddTotientSums.lean` |
| Section 3 Upper Bound (`main.tex:312-365`) | `majorSupportSet`, `setIntegral_compl_majorSupportSet_le`, `exists_major_arc_of_mem_majorSupportSet`, `quadWeylMaxMoment_le_upper` | Covers $p \ne 2$, $p = 2$ via $p = 3$, and all $N \ge 2$; `UpperBound.lean` |
| Section 1 ($p > 4$) & Section 4 Lower Bounds (`main.tex:142, 366-431`) | `lowerArcInterval`, `lowerPhaseTime`, `lowerArcInterval_subset_Ioc`, `pairwiseDisjoint_lowerArcInterval`, `norm_quadOscIntegral_sub_sq_ge`, `norm_quadWeylSum_lowerPhaseTime_ge`, `quadWeylMaxMoment_ge_lower` | `OscillatoryIntegrals.lean`, `LowerBoundAndMain.lean` |
