# The Bose-Chowla argument for Sidon sets

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of Melvyn B. Nathanson,
*The Bose-Chowla argument for Sidon sets* (`arXiv:2104.12711`).

## Formalization Notes

This document records discrepancies between the compiled LaTeX source
`main.tex` of Melvyn B. Nathanson,
*The Bose-Chowla argument for Sidon sets* (`arXiv:2104.12711`, dated April 29, 2021; published in
*Journal of Number Theory*, 2022, DOI: https://doi.org/10.1016/j.jnt.2021.08.005) and the
formalized Lean 4 statements.

### 1. Omitted coprimality clause in the statement of Theorem 4 (``)

- **Location**: Section 5, Theorem 4 (``, lines 797–805 of
  `main.tex`).
- **Source statement**:
  > Let $h \geq 2$ and let $\mathcal{P}(h)$ be the finite set of primes $p$ such that $p-1$ divides
  > $h$. Let $\varphi = c_1 x_1 + \cdots + c_h x_h$ be a linear form whose coefficients
  > $c_1, \ldots, c_h$ are nonzero integers such that for all $i \in \{1, \ldots, h\}$ and
  > $p \in \mathcal{P}(h)$. Then
  > $\liminf_{n \to \infty} \frac{F_{\varphi, h!}(n)}{n^{1/h}} \geq 1$.
- **Note**: The condition $\gcd(c_i, p) = 1$ was accidentally omitted right after "such that"
  in the typesetting of Theorem 4, leaving the sentence grammatically incomplete. Both the abstract
  (lines 184–187), Lemma 2 (``, line 644), the proof of Theorem 4
  (lines 816–822, invoking Lemma 2), and Section 6 Open Problem (i) (lines 857–862, asking whether
  the lower bound $> 0$ holds with no divisibility condition on $c_i$) confirm that the intended
  hypothesis is $\gcd(c_i, p) = 1$ for all $i \in \{1, \ldots, h\}$ and all $p \in \mathcal{P}(h)$.
- **Formalization**: `Papers.arxiv_2104_12711.one_le_liminf_maxLinearFormSidonCard_div_rpow` in
  `Papers/arxiv_2104_12711/LargeSidonSystems.lean` restores the explicit hypothesis
  `∀ i, ∀ p ∈ Papers.arxiv_2104_12711.badPrimes h, Int.gcd (c i) p = 1` matching Lemma 2 and the
  proof of Theorem 4. (Note that whether the unrestricted conclusion holds without this
  divisibility hypothesis is explicitly posed as Open Problem (i) in Section 6, so no
  counterexample to the unrestricted statement is claimed.)

## Source & Attribution

- **Title**: The Bose-Chowla argument for Sidon sets
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2021 Melvyn B. Nathanson (retained by the author under the source
  license below).
- **Source**: [https://arxiv.org/abs/2104.12711](https://arxiv.org/abs/2104.12711) (`arXiv:2104.12711v3`);
  published in *Journal of Number Theory* (2022), DOI:
  [https://doi.org/10.1016/j.jnt.2021.08.005](https://doi.org/10.1016/j.jnt.2021.08.005).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work is provided without warranties under Section 5 of
  CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2104_12711.lean`,
  `Papers/arxiv_2104_12711/*.lean`, `Papers/arxiv_2104_12711/README.md`, and
  `## Formalization Notes`) is an AI-generated adaptation translating the mathematical
  definitions, theorems, and proofs of the source preprint into machine-checked Lean 4 code. No
  endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

All definitions, lemmas, theorems, corollaries, examples, and open-problem statements in the paper
are formalized inside `namespace Papers.arxiv_2104_12711` and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
external axiom pillars:

- **Classical Sidon sets and Bose–Chowla (Sections 1–2)**: orbit action of $S_h$ on $A^h$,
  representation functions $r_{A,h}$, $R_{A,h}$, and $r^{(m)}_{A,h}$ (including
  $R_{A,h}(w) \le h! \cdot r_{A,h}(w)$ for arbitrary subsets $A$), classical $B_h[g]$-sets
  (`Set.IsAddSidonOfOrder` from `PaperLib.Combinatorics.Additive.HigherSidon`) and modular Sidon
  sets (`Papers.arxiv_2104_12711.IsModAddSidonOfOrder`), the extremal function $F_h(n)$ with
  $\limsup_{n\to\infty} F_h(n)/n^{1/h} < \infty$, Theorem 1 (Bose–Chowla finite-field
  construction), Corollary 1 ($F_h(q^h - 2) \ge q$), and Theorem 2
  ($\liminf_{n\to\infty} F_h(n)/n^{1/h} \ge 1$ and $> 0$, proved unconditionally via
  `Nat.exists_prime_gt_and_le_add_rpow` in
  `PaperLib.NumberTheory.ExplicitPrimeAbundancy.HeathBrownPrimes`).
- **$\varphi$-Sidon systems (Section 3)**: linear forms
  $\varphi(x_1,\dots,x_h) = \sum_{i=1}^h c_i x_i$ (reusing `Finset.linearFormEval` from
  `PaperLib.Combinatorics.LinearFormSidon.Basic` and bridging constant $h$-tuples of
  multiplicity $1$ to `Set.IsLinearFormSidon`), representation function $R_{\mathcal{A},\varphi}$,
  $\varphi$-Sidon systems of multiplicity $g$, counting identities, and the mixed-radix example.
- **Size bounds and translation invariance (Section 4)**: translation equivariance
  $R_{\mathcal{A}+\mathbf{t},\varphi}(b+\varphi(\mathbf{t})) = R_{\mathcal{A},\varphi}(b)$,
  invariance of $\varphi$-Sidon systems under translation and reduction to nonnegative sets
  containing $0$, the interval counting inequality $q^h \le g(2Cn+1)$, the extremal function
  $F_{\varphi,g}(n)$, and
  $\limsup_{n\to\infty} F_{\varphi,g}(n)/n^{1/h} \le (2 g C)^{1/h} < \infty$.
- **Constructing large $\varphi$-Sidon systems and open problems (Sections 5–6)**: Lemma 1
  (existence of $u_p$ with $\gcd(u_p, p) = \gcd(u_p^h - 1, p) = 1 \iff p - 1 \nmid h$), Lemma 2
  (coprime arithmetic progression $u \pmod Q$ with $\gcd(q^h - 1, c_i) = 1$), Theorem 3
  (Bose–Chowla construction of $\varphi$-Sidon systems of multiplicity at most $h!$, yielding
  $F_{\varphi, h!}(q^h - 2) \ge q$), Theorem 4
  ($\liminf_{n\to\infty} F_{\varphi, h!}(n)/n^{1/h} \ge 1$ under $\gcd(c_i, p) = 1$ for all
  $p \in \mathcal{P}(h)$, proved unconditionally via Dirichlet's Prime Number Theorem in
  arithmetic progressions `NumberField.Chebotarev.tendsto_primeCount_primesCongruent`, which
  yields primes in every multiplicative window $((1 - \delta) y, y]$), and formal statements of
  Open Problems (i)–(iii).

## Section-to-Module Map

| Paper section | Source labels / results | Lean module | Main declarations (`Papers.arxiv_2104_12711.*`) |
|:--- |:--- |:--- |:--- |
| Section 1 & Section 2 opening | ``, $r_{A,h}$, $R_{A,h}$, $r^{(m)}_{A,h}$, $B_h[g]$-sets, modular Sidon sets, $F_h(n)$, $\limsup F_h(n)/n^{1/h} < \infty$ | `Papers/arxiv_2104_12711/ClassicalSidon.lean` | `tuplePermAction`, `ncard_tuplePermOrbit_le_factorial`, `ncard_tuplePermOrbit_eq_factorial_iff`, `orderedRepCount_le_factorial_mul_unorderedRepCount`, `IsModAddSidonOfOrder`, `maxSidonCard`, `limsup_maxSidonCard_div_rpow_lt_top` |
| Section 2 | Theorem 1 (``), Corollary 1 (``), Theorem 2 (``) | `Papers/arxiv_2104_12711/BoseChowla.lean` | `boseChowlaExp`, `boseChowlaSet`, `boseChowla_theorem`, `le_maxSidonCard_primePow_sub_two`, `one_le_liminf_maxSidonCard_div_rpow`, `zero_lt_liminf_maxSidonCard_div_rpow` |
| Section 3 | Linear forms, $\varphi$-Sidon systems, counting identities, mixed-radix example | `Papers/arxiv_2104_12711/SidonSystems.lean` | `linearFormEval`, `linearFormRepCount`, `IsLinearFormSidon`, `isLinearFormSidon_const_one_iff`, `prod_card_eq_sum_linearFormRepCount`, `prod_card_le_mul_card_finsetLinearFormImage`, `mixedRadix_isLinearFormSidon` |
| Section 4 | Translation invariance, ``, `` | `Papers/arxiv_2104_12711/SidonSystemBounds.lean` | `translateTuple`, `linearFormRepCount_translateTuple`, `isLinearFormSidon_translateTuple_iff`, `exists_translateTuple_nonneg_zero_mem`, `pow_le_mul_two_mul_add_one`, `maxLinearFormSidonCard`, `limsup_maxLinearFormSidonCard_div_rpow_le` |
| Sections 5–6 | Lemma 1 (``), Lemma 2 (``), Theorem 3 (``, ``), Theorem 4 (``), Open Problems (i)–(iii) | `Papers/arxiv_2104_12711/LargeSidonSystems.lean` | `badPrimes`, `exists_coprime_and_pow_sub_one_coprime_iff`, `exists_prog_coprime_pow_sub_one`, `exists_linearFormSidon_of_prime_coprime_pow_sub_one`, `le_maxLinearFormSidonCard_prime_pow_sub_two`, `one_le_liminf_maxLinearFormSidonCard_div_rpow`, `OpenProblemI`, `OpenProblemII`, `OpenProblemIII` |

See [Formalization Notes](#formalization-notes) for a minor typographical omission in the statement of Theorem 4.
