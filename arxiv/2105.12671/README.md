# Formalization of `arXiv:2105.12671`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Candice Marshall and Asamoah Nkwanta, *"Constructing Pseudo-involutions in
the Riordan Group"* (manuscript heading: *"Fibonacci and Lucas Riordan Arrays and Construction of
Pseudo-Involutions"*), `arXiv:2105.12671`.

## Formalization Notes

This document records three minor discrepancies identified in the compiled LaTeX source
`main.tex` of Candice Marshall and Asamoah Nkwanta,
*"Constructing Pseudo-involutions in the Riordan Group"* (`arXiv:2105.12671`). Each discrepancy is
repairable without affecting downstream constructions; for each item we formally prove both a
counterexample to (or disproof of) the literal statement and the sharp amended theorem under
standard Lean axioms.

### 1. Theorem 5 (`main.tex:161–164`, A- and Z-sequence characterization)

- **Literal statement**: Let $L = (l_{n,k})$ be an infinite triangular matrix. Then $L$ is a Riordan
  matrix if and only if there exist sequences $A = \{a_0, a_1, \dots\}$ and
  $Z = \{z_0, z_1, \dots\}$ with $a_0 \neq 0$ and $z_0 \neq 0$ satisfying
  $l_{n+1, k+1} = \sum_{j=0}^{\infty} a_j l_{n, k+j}$ and
  $l_{n+1, 0} = \sum_{j=0}^{\infty} z_j l_{n, j}$.
- **Note**:
  1. In the forward direction, the condition $z_0 \neq 0$ is too strong: for the identity Riordan
     matrix $L = (1, z)$ (and more generally any proper Riordan matrix with $g_1 = 0$, such as the
     Associated subgroup arrays $(1, f(z))$ in Proposition 17 and Subsection 6.1), one has
     $l_{0,0} = 1$, $l_{0,j} = 0$ for $j \ge 1$, and $l_{1,0} = 0$, which forces $z_0 = 0$.
     Formally proved in `Papers.arxiv_2105_12671.theorem5_forward_counterexample`.
  2. In the backward direction, the condition $l_{0,0} \neq 0$ is omitted: the zero matrix $L = 0$
     is lower triangular and satisfies both recurrences for any sequences $A, Z$ with
     $a_0 \neq 0, z_0 \neq 0$, yet is not a proper Riordan matrix (since $g_0 = l_{0,0} = 0$).
     Formally proved in `Papers.arxiv_2105_12671.theorem5_backward_counterexample`.
- **Formalization**: Requiring $l_{0,0} \neq 0$ and dropping the restriction $z_0 \neq 0$ yields the
  exact characterization proved in `Papers.arxiv_2105_12671.theorem5_repaired`: a lower-triangular
  matrix $L$ is a proper Riordan matrix if and only if $l_{0,0} \neq 0$ and there exist sequences
  $A, Z$ with $a_0 \neq 0$ satisfying both recurrences.

### 2. Corollary 12 (`main.tex:207`, characterization of pseudo-involutions)

- **Literal statement**: A Riordan matrix $(g(z), -f(z))$ is a pseudo-involution if and only if
  $g(z) \cdot g(-f(z)) = 1$ and $-f(-f(z)) = z$.
- **Note**: Passing from Proposition 11 (`main.tex:199`) via $F(z) = -f(z)$ characterizes
  when $(g(z), -f(z)) = (g(z), f(z)) * M$ is an *involution*, i.e., when $(g(z), f(z))$—not
  $(g(z), -f(z))$—is a *pseudo-involution*. Taking $g(z) = \frac{1}{1-z}$ and
  $f(z) = \frac{z}{1-z}$ (the Pascal matrix $P$), the right-hand side holds, whereas
  $(g(z), -f(z)) = P * M$ is not a pseudo-involution because $((P * M) * M)^2 = P^2 \neq I$.
  Formally proved in `Papers.arxiv_2105_12671.corollary12_literal_counterexample`.
- **Formalization**: A Riordan matrix $(g(z), f(z))$ is a pseudo-involution if and only if
  $g(z) \cdot g(-f(z)) = 1$ and $-f(-f(z)) = z$ (which is the statement used in the proof of
  Proposition 24 at `main.tex:325`). Formally proved in
  `Papers.arxiv_2105_12671.corollary12_repaired`.

### 3. Proposition 19 (`main.tex:237–239`, Hitting time subgroup)

- **Literal statement**: An element of the Hitting time subgroup,
  $\left(\frac{f'(z)}{f(z)}, f(z)\right)$, is a pseudo-involution iff $-f(z)$ has compositional
  order $2$.
- **Note**: The factor $z$ in the numerator of the Hitting time subgroup formula
  $\left(\frac{z f'(z)}{f(z)}, f(z)\right)$ is omitted at `main.tex:238` (it appears correctly in
  the proof of Theorem 25 at `main.tex:381` and in Subsection 6.1 at `main.tex:469`). Since
  $f(0) = 0$ and $f'(0) = f_1 \neq 0$, no formal power series $g(z) \in \mathbb{C}[[z]]$ satisfies
  $g(z) f(z) = f'(z)$ (evaluating constant coefficients yields $0 = f_1 \neq 0$). Formally proved in
  `Papers.arxiv_2105_12671.proposition19_literal_no_powerSeries`.
- **Formalization**: An element $\left(\frac{z f'(z)}{f(z)}, f(z)\right)$ of the Hitting time
  subgroup (`D ∈ Combinatorics.RiordanArray.hittingTimeSubgroup R`) is a pseudo-involution if and
  only if $-f(-f(z)) = z$. Formally proved in `Papers.arxiv_2105_12671.proposition19_repaired`.

## Source & Attribution

- **Title**: *Constructing Pseudo-involutions in the Riordan Group*
- **Author(s)**: Candice Marshall, Asamoah Nkwanta
- **Copyright**: Copyright © 2021 Candice Marshall, Asamoah Nkwanta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.12671 (`arXiv:2105.12671v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, example, displayed matrix, and
  `A`-/`Z`-sequence calculation in `main.tex` is formalized in
  `namespace Papers.arxiv_2105_12671` over the canonical `Combinatorics.RiordanArray` and
  `PowerSeries` carriers.
- All declarations are proved solely under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- Three minor compiled discrepancies in Theorem 5 (`main.tex:161–164`), Corollary 12
  (`main.tex:207`), and Proposition 19 (`main.tex:237–239`) are documented in `## Formalization Notes`, each
  with a formal counterexample/disproof of the literal text and a formal proof of the adjusted formulation.
- Subsection 5.3 (`main.tex:352–366`) is a MATLAB implementation of Theorem 22, and Section 7
  (`main.tex:491–495`) is a prose conclusion summarizing open combinatorial interpretation questions;
  neither introduces additional mathematical theorem statements beyond Sections 2–6.

## Module Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2105_12671/Defs.lean` | §2 (`main.tex:87–183`) | `fibSeq`, `fibSeq_binet`, `fibSeries`, `modLucasSeq`, `modLucasSeries`, `sqrtSeries`, `IsStochasticArray`, `RiordanPair`, `IsStochasticRiordanMatrix`, `signMatrix`, `IsInvolution`, `IsPseudoInvolution`, `IsCompositionalInvolution`, `HasCompositionalOrderTwo` |
| `Papers/arxiv_2105_12671/Preliminaries.lean` | §2 (`main.tex:96–195`) | Definition 1 (`definition1_riordanArray`), Example 2 (`pascalMatrix`, `example2_pascal_entry`), Theorem 3 (`theorem3_fundamental`), Theorem 4 (`theorem4_mul_toMatrix`, `theorem4_inv_g`, `theorem4_inv_f`), Theorem 5 (`theorem5_forward_counterexample`, `theorem5_backward_counterexample`, `theorem5_repaired`), production matrix (`productionMatrix_col_zero`, `productionMatrix_col_succ`), Proposition 9 (`proposition9_inv_eq`, `proposition9_inv_entry`), Example 10 (`pascal_isPseudoInvolution`, `example10_inv_pascal_leadPrincipal`) |
| `Papers/arxiv_2105_12671/Subgroups.lean` | §3 (`main.tex:197–239`) | Proposition 11 (`proposition11`), Corollary 12 (`corollary12_literal_counterexample`, `corollary12_repaired`), Proposition 13 (`proposition13`), Proposition 14 (`proposition14`), Example 15 (`example15Array_mem_appellSubgroup`, `example15Array_isPseudoInvolution`), Proposition 16 (`proposition16`), Proposition 17 (`proposition17`), Proposition 18 (`proposition18`), Proposition 19 (`proposition19_literal_no_powerSeries`, `proposition19_repaired`) |
| `Papers/arxiv_2105_12671/StochasticLucas.lean` | §4 (`main.tex:241–265`) | Lemma 20 (`lemma20_stochastic_f`, `isStochastic_iff_f_eq`, `isStochasticRiordanMatrix_iff_f_eq`), Example 21 (`stochasticLucasArray_isStochastic`, `stochasticLucasArray_not_proper`, `stochasticLucasArray_leadPrincipal_9`), stochastic Lucas matrix (`stochasticLucasMatrix_isStochastic`, `stochasticLucasMatrix_leadPrincipal_9`, `stochasticLucasMatrix_aSeries_eq`, `stochasticLucasMatrix_aSeq_first_eight`, `stochasticLucasMatrix_aSeq_infinite`, `stochasticLucasMatrix_zSeries_eq`, `stochasticLucasMatrix_zSeq_first_eight`, `stochasticLucasMatrix_zSeq_infinite`) |
| `Papers/arxiv_2105_12671/LucasAndFibonacciPI.lean` | §5 (`main.tex:268–347`) | Theorem 22 (`theorem22_existsUnique_pseudoInvolution`, `theorem22_existsUnique_f`, `existsUnique_pseudoInvolution_of_constantCoeff_eq_pm_one`), Example 23 (`lucasGBar_eq_substInv`, `lucasPseudoInvolutionF_eq_neg_GBar`, `lucasPseudoInvolution_isPseudoInvolution`, `lucasPseudoInvolution_entries_9x9`, `lucasPseudoInvolution_aSeq_first8`, `lucasPseudoInvolution_zSeq_first8`, `lucasPseudoInvolution_aSeq_infinite`, `lucasPseudoInvolution_zSeq_infinite`), Proposition 24 (`proposition24_powG_isPseudoInvolution`, `zpowG_isPseudoInvolution`), convolved Fibonacci pseudo-involutions (`fibPseudoInvolutionF_eq_theorem22`, `convolvedFibPseudoInvolution_isPseudoInvolution`, `convolvedFibPseudoInvolution_two_entries_9x9`, `convolvedFibPseudoInvolution_two_aSeq_first8`, `convolvedFibPseudoInvolution_two_zSeq_first8`, `convolvedFibPseudoInvolution_two_aSeq_eq_fib`, `convolvedFibPseudoInvolution_two_aSeq_infinite`, `convolvedFibPseudoInvolution_two_zSeq_infinite`) |
| `Papers/arxiv_2105_12671/StartingWithF.lean` | §6 (`main.tex:372–488`) | Theorem 25 (`pseudoInvolutionGSubgroup`, `theorem25_infinite`, `pseudoInvolutionGSubgroup_neg_X_eq_pair`), Subsection 6.1 Fibonacci-type pseudo-involutions (`fibAssociatedPI_isPseudoInvolution`, `fibAssociatedPI_entries_10x10`, `fibBellPI_isPseudoInvolution`, `fibBellPI_entries_10x10`, `derivative_fibPseudoInvolutionF`, `fibDerivativePI_isPseudoInvolution`, `fibDerivativePI_entries_10x10`, `fibHittingTimePI_isPseudoInvolution`, `fibHittingTimePI_entries_10x10`, `six_fib_pseudoInvolutions_distinct`) |
| `Papers/arxiv_2105_12671.lean` | All | Top-level umbrella re-exporting all six modules |
