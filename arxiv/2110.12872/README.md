# On the Structure of the Ring of Integer-Valued Entire Functions (`arXiv:2110.12872`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Béchir Amri, *On the structure of the ring of integer-valued entire functions* (`arXiv:2110.12872`, `main.tex`).

## Formalization Notes

The notes below record three statement discrepancies encountered while formalizing Béchir Amri, *On the structure of the ring of integer-valued entire functions* (`arXiv:2110.12872`, `main.tex`), together with Lean counterexamples and amended statements. Routine non-degeneracy hypotheses tacit in the prose (not all $f_j = 0$, entailing $r > 0$, and removable-singularity quotient evaluation in Theorem 2.9, `Papers/arxiv_2110_12872/PrincipalIdeals.lean`; $P \neq (0)$ in Theorem 3.5, `Papers/arxiv_2110_12872/FixedPrimes.lean`) are made explicit directly in the Lean theorem signatures without being listed as discrepancies here.

### 1. Missing properness assumption in Theorem 3.7 (``)

- **Source location**: `main.tex:226-229` (`arXiv:2110.12872`, Section 3, Theorem ``).
- **Note**: The theorem states that if $P$ is a prime ideal of $\mathfrak{A}$ containing a function nonvanishing on $\mathbb{Z}$ and $f \in \mathfrak{A}$ satisfies $m(f) = 1$, then $(P, f)$ is a maximal ideal. When $P$ and $f$ are coprime in $\mathfrak{A}$, the generated ideal $(P, f)$ equals the whole ring $\mathfrak{A}$ rather than a proper maximal ideal.
- **Lean counterexample**: `Papers.arxiv_2110_12872.IntValuedEntire.not_isMaximal_sup_span_singleton` (`Papers/arxiv_2110_12872/MaximalExtensions.lean`) takes $P = M_{0,2} = \{g \in \mathfrak{A} \mid 2 \mid g(0)\}$ (which is maximal, hence prime, and contains the constant function $2$ nonvanishing on $\mathbb{Z}$) and the constant function $f = 3$ (which satisfies $m(3) = 1$). Then $3 - 2 = 1 \in (P, 3) = \mathfrak{A}$, so $(P, 3)$ is not maximal.
- **Formalized statement**: `Papers.arxiv_2110_12872.IntValuedEntire.isMaximal_sup_span_singleton_of_ne_top` (`Papers/arxiv_2110_12872/MaximalExtensions.lean`) adds the properness hypothesis $P \sqcup \mathrm{span}\{f\} \neq \top$ and establishes maximality of $(P, f)$.

### 2. Integral closure failure in Theorem 3.11

- **Source location**: `main.tex:290-298` (`arXiv:2110.12872`, Section 3, Theorem 3.11).
- **Note**: The theorem asserts that $\mathfrak{A}$ is integrally closed. Although $\mathfrak{A}$ and $\mathcal{O}(\mathbb{C})$ share the same fraction field (`Papers.arxiv_2110_12872.IntValuedEntire.fractionRingEquiv`) and $\mathcal{O}(\mathbb{C})$ is integrally closed (`Complex.EntireFunction.instIsIntegrallyClosed`), an element of $\mathrm{Frac}(\mathfrak{A})$ integral over $\mathfrak{A}$ is only constrained to lie in $\mathcal{O}(\mathbb{C})$ and take algebraic-integer values (rather than rational-integer values) on $\mathbb{Z}$.
- **Lean counterexample**: `Papers.arxiv_2110_12872.IntValuedEntire.not_isIntegrallyClosed` (`Papers/arxiv_2110_12872/IntegralClosure.lean`) forms $g(z) = i \sin(\pi z) \in \mathfrak{A}$ and $s(z) = \sin(\pi z) \in \mathfrak{A} \setminus \{0\}$. In $\mathrm{Frac}(\mathfrak{A})$, $x = g / s$ satisfies $x^2 + 1 = 0$ (so $x$ is integral over $\mathfrak{A}$), yet if $x \in \mathfrak{A}$ then the representing entire function $z \mapsto i$ would take an integer value at $0$.
- **Amended statements**: `Papers.arxiv_2110_12872.IntValuedEntire.exists_entire_isIntegral_int_of_isIntegral` shows every element of $\mathrm{Frac}(\mathfrak{A})$ integral over $\mathfrak{A}$ comes from an entire function $f \in \mathcal{O}(\mathbb{C})$ satisfying `IsIntegral ℤ (f (n : ℂ))` for all $n \in \mathbb{Z}$; `Papers.arxiv_2110_12872.IntValuedEntire.mem_range_algebraMap_of_isIntegral_of_rat_on_int` proves the sharp closure result that such an element lies in $\mathfrak{A}$ whenever $f(\mathbb{Z}) \subseteq \mathbb{Q}$ (`Papers/arxiv_2110_12872/IntegralClosure.lean`).

### 3. Exponent sign and inclusion reversal in Example 3.17

- **Source location**: `main.tex:383-395` (`arXiv:2110.12872`, Section 3, Example 3.17).
- **Note**:
  1. For $|n| > k$, `main.tex:389` defines $f_k(n) = p^{n^k}$, which is non-integral for odd $k$ and negative integers $n$ (e.g., $k = 1$, $n = -2$ gives $p^{-2} \notin \mathbb{Z}$).
  2. For $f_{k+1} \gg f_k$, `main.tex:394` writes the strictly ascending inclusion $P_{f_k} \subsetneq P_{f_{k+1}}$. Because $P_g = \{h \in M \mid h \gg g\}$ reverses the domination order, $f_{k+1} \gg f_k$ yields the opposite inclusion $P_{f_{k+1}} \subsetneq P_{f_k}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2110_12872.IntValuedEntire.not_int_valued_example_exponent` (`Papers/arxiv_2110_12872/KrullDimension.lean`) proves that for every prime integer $p$, $(p : \mathbb{Q})^{(-2 : \mathbb{Z})^1} \notin \mathbb{Z}$.
  - `Papers.arxiv_2110_12872.IntValuedEntire.not_domPrimeIdeal_strictMono_example` (`Papers/arxiv_2110_12872/KrullDimension.lean`) shows that using the integer-valued replacement $f_k(n) = 1$ ($|n| \le k$) and $f_k(n) = p^{|n|^k}$ ($|n| > k$) gives $f_{k+1} \gg f_k$, $P_{f_k} \not\subseteq P_{f_{k+1}}$, and $P_{f_{k+1}} < P_{f_k}$.
- **Formalized statement**: `Papers.arxiv_2110_12872.IntValuedEntire.exists_strictAnti_domPrimeIdeal_chain` and `Papers.arxiv_2110_12872.IntValuedEntire.ringKrullDim_eq_top` (`Papers/arxiv_2110_12872/KrullDimension.lean`) construct the strictly descending chain $P_{f_0} \supsetneq P_{f_1} \supsetneq \cdots$ and establish that $\mathfrak{A}$ still has infinite Krull dimension (`ringKrullDim IntValuedEntire = ⊤`).

## Source & Attribution

- **Title**: *On the structure of the ring of integer-valued entire functions*
- **Author(s)**: Béchir Amri (Bechir Amri)
- **Copyright**: Copyright © 2021 Béchir Amri (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2110.12872](https://arxiv.org/abs/2110.12872) (`arXiv:2110.12872v1`, arXiv `math.CV`, publication date `2021-10-15`, `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind as set forth in Section 5 of CC BY 4.0 ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization ([`Papers/arxiv_2110_12872.lean`](Papers/arxiv_2110_12872/), the 14 submodules under `Papers/arxiv_2110_12872/`, and `README.md`) is an AI-generated mathematical adaptation translating the definitions, statements, and proofs of the source preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in Section 2 and Section 3 (`main.tex:47-397`) are formalized in Lean 4 without `sorry`.
- **Discrepancies & repairs**: Three source statement discrepancies (`Theorem 3.7`, `Theorem 3.11`, and `Example 3.17`) are refuted by compiling Lean counterexamples and proved in sharp amended form; see `## Formalization Notes`. Standard non-degeneracy hypotheses tacit in the informal prose (not all $f_j = 0$, entailing $r > 0$, and removable-singularity quotient limits in Theorem 2.9; $P \neq (0)$ in Theorem 3.5) are stated explicitly in the Lean signatures.

## Module Structure

- Umbrella module: [`Papers/arxiv_2110_12872.lean`](Papers/arxiv_2110_12872/) (`'Papers.arxiv_2110_12872'`, all declarations inside `namespace Papers.arxiv_2110_12872`, under `IntValuedEntire`).
- Complex-analytic foundation (`PaperLib.Analysis.Complex.EntireFunction`):
  - `PaperLib.Analysis.Complex.EntireFunction.Basic`: commutative $\mathbb{C}$-algebra `Complex.EntireFunction` ($\mathcal{O}(\mathbb{C})$), unit and logarithm-lifting criteria, zero sets, and vanishing orders.
  - `PaperLib.Analysis.Complex.EntireFunction.Weierstrass`: Weierstrass elementary factors $E_p$, Weierstrass divisor-realization theorem, and global entire and nowhere-vanishing interpolation on $\mathbb{Z}$.
  - `PaperLib.Analysis.Complex.EntireFunction.Helmer`: Helmer's coprime Bézout theorem, GCD extraction, `IsBezout`, integral closure of $\mathcal{O}(\mathbb{C})$, and irreducible/prime classification.

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2110_12872/Defs.lean) | Section 2 (lines 47–67): core ring $\mathfrak{A}$, Lemma 2.1, Corollary 2.2, units | `IntValuedEntire`, `toEntireHom`, `intVal`, `zeroSet`, `orderAt`, `exists_entire_apply_int_eq`, `exists_isUnit_entire_apply_int_eq`, `isUnit_iff`, `dvd_iff_of_forall_intVal_ne_zero` |
| [`Irreducibles.lean`](Papers/arxiv_2110_12872/Irreducibles.lean) | Section 2 (lines 68–99): Prop. 2.3, Cor. 2.4, Prop. 2.5–2.6 | `irreducible_iff`, `exists_irred_intPrime`, `exists_irred_zero`, `prime_iff_irreducible`, `not_uniqueFactorizationMonoid`, `not_isNoetherianRing` |
| [`PrincipalIdeals.lean`](Papers/arxiv_2110_12872/PrincipalIdeals.lean) | Section 2 (lines 102–137): Lemmas 2.7–2.8, Theorem 2.9 | `exists_mul_add_mul_eq_one_of_disjoint_zeroSet`, `isCoprime_iff`, `exists_gcd_of_disjoint_int`, `isPrincipal_span_pair_of_disjoint_int`, `isPrincipal_span_range_iff`, `exists_common_divisor_of_forall_int_ne_zero` |
| [`InvertibleIdeals.lean`](Papers/arxiv_2110_12872/InvertibleIdeals.lean) | Section 2 (lines 138–149): non-Bézout witness, Corollary 2.10 | `not_isPrincipal_span_coord_sinePi`, `not_isBezout`, `isPrincipal_of_isUnit_fractionalIdeal`, `isPrincipal_fractionalIdeal_of_isUnit` |
| [`FixedIdeals.lean`](Papers/arxiv_2110_12872/FixedIdeals.lean) | Section 3 (lines 150–153): $M_a$, $P_n$, $M_{n,p}$ | `evalRingHom`, `fixedZeroIdeal`, `fixedModIdeal`, `isPrime_fixedZeroIdeal`, `fixedZeroIdeal_ne_bot`, `isMaximal_fixedZeroIdeal`, `not_isMaximal_fixedZeroIdeal_int`, `isMaximal_fixedModIdeal` |
| [`IrredDivisorOrders.lean`](Papers/arxiv_2110_12872/IrredDivisorOrders.lean) | Section 3 (lines 154–160): Def. 3.1 ($\Pi(f)$, $o(\delta, f)$, $m(f)$) | `irredDivisors`, `orderIrred`, `supOrderIrred`, `le_orderIrred_iff_pow_dvd`, `orderIrred_mul`, `orderIrred_pow`, `supOrderIrred_eq_one_iff`, `disjoint_irredDivisors_iff`, `exists_split_irredDivisors_of_supOrderIrred_eq_one` |
| [`MaximalCriterion.lean`](Papers/arxiv_2110_12872/MaximalCriterion.lean) | Section 3 (lines 162–194): Lemma 3.2, Theorem 3.3, Corollary 3.4 | `exists_coprime_of_isMaximal_of_not_mem`, `exists_supOrderIrred_eq_one_of_isMaximal`, `isMaximal_iff_exists_supOrderIrred_eq_one`, `exists_dvd_mem_of_isMaximal`, `exists_common_divisor_with_supOrderIrred_of_isMaximal` |
| [`FixedPrimes.lean`](Papers/arxiv_2110_12872/FixedPrimes.lean) | Section 3 (lines 195–225): Theorem 3.5, Corollary 3.6 | `fixed_prime_ideal_classification`, `fixedZeroIdeal_lt_fixedModIdeal`, `unique_prime_lt_fixedModIdeal`, `existsUnique_prime_lt_fixedModIdeal`, `isMaximal_of_fixedZeroIdeal_le`, `isMaximal_and_fixedZeroIdeal_le_iff` |
| [`MaximalExtensions.lean`](Papers/arxiv_2110_12872/MaximalExtensions.lean) | Section 3 (lines 226–259): Theorem 3.7, Corollary 3.8 | `exists_split_coprime_of_forall_int_ne_zero`, `not_isMaximal_sup_span_singleton`, `isMaximal_sup_span_singleton_of_ne_top`, `existsUnique_isMaximal_of_isPrime_of_exists_forall_int_ne_zero` |
| [`ValuationQuotients.lean`](Papers/arxiv_2110_12872/ValuationQuotients.lean) | Section 3 (lines 260–289): Theorem 3.9, Theorem 3.10 | `valuationRing_quotient`, `isPrincipal_map_maximal_quotient`, `existsUnique_isMaximal_quotient_and_isPrincipal`, `comap_toEntireHom_injective`, `primeSpectrum_comap_injective`, `not_surjective_comap_toEntireHom`, `isMaximal_comap_toEntireHom_iff` |
| [`IntegralClosure.lean`](Papers/arxiv_2110_12872/IntegralClosure.lean) | Section 3 (lines 290–298): Theorem 3.11 | `fractionRingEquiv`, `fractionRingEquiv_algebraMap`, `not_isIntegrallyClosed`, `exists_entire_isIntegral_int_of_isIntegral`, `mem_range_algebraMap_of_isIntegral_of_rat_on_int` |
| [`NearlyAnalytic.lean`](Papers/arxiv_2110_12872/NearlyAnalytic.lean) | Section 3 (lines 299–320): Theorem 3.12 | `iInf_pow_eq_iInf_pos`, `iInf_pow_eq_iInf_succ`, `strictAnti_pow_of_isMaximal`, `pairwise_ne_pow_of_isMaximal`, `isPrime_iInf_pow_of_isMaximal`, `isGreatest_iInf_pow_nonmaximal_prime` |
| [`DominationPrimes.lean`](Papers/arxiv_2110_12872/DominationPrimes.lean) | Section 3 (lines 321–382): Rem. 3.13, Lemmas 3.14–3.15, Theorem 3.16 | `domLE`, `domLL`, `domLE_iff_exists_supOrderIrred_eq_one`, `domLE_total`, `domLE_of_mul_domLE_pow_two_mul`, `domPrimeSingleIdeal`, `isPrime_domPrimeSingleIdeal`, `domPrimeIdeal`, `isPrime_domPrimeIdeal` |
| [`KrullDimension.lean`](Papers/arxiv_2110_12872/KrullDimension.lean) | Section 3 (lines 383–395): Example 3.17, infinite Krull dimension | `cofiniteModIdeal`, `cofiniteModIdeal_ne_top`, `not_int_valued_example_exponent`, `not_domPrimeIdeal_strictMono_example`, `exists_strictAnti_domPrimeIdeal_chain`, `ringKrullDim_eq_top` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Analysis.Complex.EntireFunction.Basic PaperLib.Analysis.Complex.EntireFunction.Weierstrass PaperLib.Analysis.Complex.EntireFunction.Helmer 'Papers.arxiv_2110_12872'
lake exe runLinter --no-build PaperLib.Analysis.Complex.EntireFunction.Basic PaperLib.Analysis.Complex.EntireFunction.Weierstrass PaperLib.Analysis.Complex.EntireFunction.Helmer 'Papers.arxiv_2110_12872'
lake exe module-system PaperLib.Analysis.Complex.EntireFunction.Basic PaperLib.Analysis.Complex.EntireFunction.Weierstrass PaperLib.Analysis.Complex.EntireFunction.Helmer 'Papers.arxiv_2110_12872'
lake exe axioms --module PaperLib.Analysis.Complex.EntireFunction.Basic
lake exe axioms --module PaperLib.Analysis.Complex.EntireFunction.Weierstrass
lake exe axioms --module PaperLib.Analysis.Complex.EntireFunction.Helmer
lake exe axioms --module 'Papers.arxiv_2110_12872'
```
