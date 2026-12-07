# Combinatorial Relationship Between Finite Fields and Fixed Points of Functions Going Up and Down

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emerson León and Julián Pulido, *"Combinatorial Relationship Between Finite Fields and Fixed Points of Functions Going Up and Down"*, `arXiv:2111.13745v3` (`ff2023.tex`, `arXiv:2111.13745`, 2023).

## Formalization Notes

The notes below record statement discrepancies identified in `arXiv:2111.13745v3` (`ff2023.tex`) during formalization under standard Lean axioms, together with the corresponding compiling counterexamples in `Papers.arxiv_2111_13745.ErrataCounterexamples` and the repaired declarations.

### 1. Subinterval Denominator in Definition 1.1 (`ff2023.tex`, §1)

- **Source text**: While the introductory sentence in §1 defines the subintervals $I_k := [k / p, (k + 1) / p]$ for $0 \le k \le p - 1$, the displayed piecewise formula in Definition 1.1 prints $\frac{k}{p^n} \le x \le \frac{k + 1}{p^n}$ with an unbound exponent $n$.
- **Counterexample**: `Papers.arxiv_2111_13745.defg_printed_subintervals_not_cover` verifies for $p = 2, n = 2$ that $3 / 4 \in [0, 1]$ lies outside $\bigcup_{k < 2} [k / 2^2, (k + 1) / 2^2]$.
- **Formalization**: `Papers.arxiv_2111_13745.sawtooth` (`SawtoothMap.lean`) uses the intended subintervals $[k / p, (k + 1) / p]$ from §1 and Proposition 3.5.

### 2. Factorization of $T_p^n(x) - x$ in Proposition 5.9 (`ff2023.tex`, §5.1)

- **Source text**: Proposition 5.9 in `ff2023.tex` (§5.1) writes
  $$T_p^n(x) = x + \prod_{k=0}^{(p^n - 1)/2} \left(x - \cos\left(\frac{2k\pi}{p^n - 1}\right)\right)\left(x - \cos\left(\frac{(2k + 1)\pi}{p^n + 1}\right)\right).$$
  Three minor slips appear in this displayed formula:
  1. $T_{p^n}(x) - x$ has leading coefficient $2^{p^n - 1}$ for $p^n \ge 2$, whereas the displayed product is monic;
  2. for odd indices $j = 2k + 1$, Proposition 3.1 gives $x_{2k + 1} = \frac{(2k + 1) + 1}{p^n + 1} = \frac{2k + 2}{p^n + 1}$ rather than $\frac{2k + 1}{p^n + 1}$;
  3. for odd primes $p$, ranging $k$ from $0$ to $(p^n - 1)/2$ in both factors yields $p^n + 1$ linear factors (degree $p^n + 1$), because the final even index $j = p^n - 1$ ($x_{p^n - 1} = 1$, root $\cos(\pi) = -1$) has no paired odd index $2k + 1 < p^n$ (while for $p = 2$, $(2^n - 1)/2$ is half-integral).
- **Counterexamples**:
  - `Papers.arxiv_2111_13745.chebyshev_printed_factorization_eval_ne_two_one` proves for $p = 2, n = 1, x = 0 \in [-1, 1]$ that $T_2(0) = -1$ differs from the printed right-hand side $\cos(\pi / 3) \ge 0$.
  - `Papers.arxiv_2111_13745.chebyshev_printed_factorization_natDegree_ne_three_one` proves for $p = 3, n = 1$ that $T_3(X) \in \mathbb{R}[X]$ has degree $3$ whereas the printed polynomial has degree $4$.
- **Amended theorems**: `Papers.arxiv_2111_13745.chebyshev_T_pow_eq_X_add_prod`, `Papers.arxiv_2111_13745.chebyshev_T_pow_eq_X_add_even_odd_prod`, and `Papers.arxiv_2111_13745.chebyshev_T_two_pow_eq_X_add_prod` (`ContinuousAndChebyshev.lean`).

### 3. Right Endpoint $x = 1$ in Definition 6.1 and Fixed-Point Count in Proposition 6.3 (`ff2023.tex`, §6)

- **Source text**: Definition 6.1 specifies $g_{p,I} : [0, 1] \to [0, 1]$ on the half-open intervals $[k / p, (k + 1) / p)$ for $0 \le k \le p - 1$, omitting $x = 1$, and remarks immediately afterward that when $I = \{0, 1, \dots, p - 1\}$, $g_{p,I}(x)$ coincides with the fractional part of $px$. At $x = 1$, $\mathrm{fract}(p \cdot 1) = 0 \neq 1$, which leaves $g_{p,I}^n$ with only $p^n - 1$ fixed points instead of the $p^n$ fixed points stated in Proposition 6.3 (where $k = p^n - 1 \in I_{p^n}$ gives $x_{p^n - 1} = \frac{p^n - 1}{p^n - 1} = 1$).
- **Counterexample**: `Papers.arxiv_2111_13745.fractMap_eq_sawtoothGen_on_Ico` and `Papers.arxiv_2111_13745.ncard_fixedPoints_fractMap_two_ne` verify for $p = 2, I = \{0, 1\}, n = 1$ that $x \mapsto \mathrm{fract}(2x)$ agrees with Definition 6.1 on $[0, 1)$ yet has only $1 \neq 2^1$ fixed point on $[0, 1]$.
- **Amended definition and theorem**: `Papers.arxiv_2111_13745.sawtoothGen` (`SawtoothMap.lean`) extends the $k = p - 1$ branch continuously from the left to $x = 1$ (`1` if $p - 1 \in I$, `0` otherwise), under which `Papers.arxiv_2111_13745.fixedPoints_sawtoothGen_iterate_eq_range` and `Papers.arxiv_2111_13745.ncard_fixedPoints_sawtoothGen_iterate` (`FixedPoints.lean`) hold for all $p \ge 2$, $n \ge 1$, and $I$.

### 4. Improper Base-$p$ Expansions at Discontinuities in Proposition 6.4 (`ff2023.tex`, §6)

- **Source text**: Proposition 6.4 states for any $x = \sum_{i \ge 1} a_i / p^i$ with $0 \le a_i \le p - 1$ that $g_{p,I}(x) = \sum_{i \ge 1} a_{i+1} / p^i$ if $a_1 \in I$ and $\sum_{i \ge 1} (p - 1 - a_{i+1}) / p^i$ otherwise. Unlike $g_p$, $g_{p,I}$ can jump at interior grid points $(a_1 + 1) / p$ when $a_1 < p - 1$ and $a_1 \in I \iff a_1 + 1 \in I$; for the improper expansion $(a_1, p - 1, p - 1, \dots)$ representing $x = (a_1 + 1) / p \in [(a_1 + 1)/p, (a_1 + 2)/p)$, the two sides disagree ($0$ vs $1$).
- **Counterexample**: `Papers.arxiv_2111_13745.ginbasepI_unguarded_counterexample` proves for $p = 3$, $I = \{0, 1\}$, and $a = (0, 2, 2, 2, \dots)$ that $x = 1 / 3 \in (0, 1)$ has $g_{3,\{0,1\}}(1 / 3) = 0$ while the unguarded formula gives $1$.
- **Amended theorems**: `Papers.arxiv_2111_13745.sawtoothGen_ofDigits_iff`, `Papers.arxiv_2111_13745.sawtoothGen_ofDigits`, and `Papers.arxiv_2111_13745.sawtoothGen_ofDigits_of_exists_lt` (`BasePRepresentation.lean`), which hold in particular for all standard base-$p$ expansions (including all periodic expansions of fixed points of $g_{p,I}^n$).

### 5. Zero-Mapped Index in $B_{\alpha,I}$ in Definition 6.9 and Theorem 6.10 (`ff2023.tex`, §6)

- **Source text**: Definition 6.9 defines $B_{\alpha,I} : \mathrm{FP}(g_{p,I}^n) \to \mathbb{F}_{p^n}$ by setting $B_\alpha(x_{\pi_{p^n,I}(0)}) = 0$ and $B_\alpha(x_k) = \alpha^{\pi_{p^n,I}(k)}$ for other $k > 0$ (and Theorem 6.10 writes $\mathrm{FP}(f_p^n)$ in place of $\mathrm{FP}(g_{p,I}^n)$). Whenever $\pi_{p^n,I}(0) \neq 0$ (which occurs whenever $0 \notin I$ and $n \ge 2$, as in Example 6.11 with $p = 3, n = 3, I = \{2\}$ where $\pi_{27,\{2\}}(0) = 8$ and $\pi_{27,\{2\}}(6) = 0$), mapping $k = \pi_{p^n,I}(0)$ (or $k = 0$) to $0$ leaves both $k = \pi_{p^n,I}^{-1}(0)$ and $k = \pi_{p^n,I}^{-1}(p^n - 1)$ mapped to $\alpha^0 = 1 = \alpha^{p^n - 1}$, so the map is neither injective nor Frobenius-equivariant.
- **Counterexamples**: `Papers.arxiv_2111_13745.exists_isPrimitiveRoot_galoisField_three_three`, `Papers.arxiv_2111_13745.bijAlphaGen_printed_zero_rule_not_bijective`, and `Papers.arxiv_2111_13745.bijAlphaGen_naive_zero_rule_counterexample` verify on Example 6.11 ($p = 3, n = 3, I = \{2\}$, $\mathbb{F}_{3^3}$) that both alternative rules fail injectivity, bijectivity, and Frobenius equivariance.
- **Amended definition and theorem**: `Papers.arxiv_2111_13745.bijAlphaGen` and `Papers.arxiv_2111_13745.bijAlphaGen_pow_eq` (`PermutationAndBijection.lean`) map the unique index $k = \pi_{p^n,I}^{-1}(0)$ (where $\pi_{p^n,I}(k) = 0$) to $0 \in \mathbb{F}_{p^n}$ and all other $k$ to $\alpha^{\pi_{p^n,I}(k)}$, establishing bijectivity and $B_{\alpha,I}(x_k)^p = B_{\alpha,I}(g_{p,I}(x_k))$ for all $x_k \in \mathrm{FP}(g_{p,I}^n)$.

### 6. Index Notation in the Möbius Inversion Formula (`ff2023.tex`, §2)

- **Source text**: In the proof of Theorem 1.2 (§2 of `ff2023.tex`), the displayed Möbius inversion equation prints $J_p(m) = m I_p(m) = \sum_{d \mid n} \mu(n / d) p^d$ with index $n$ on the right-hand side and $m$ on the left-hand side.
- **Formalization**: `Papers.arxiv_2111_13745.ncard_periodicOfOrder_sawtooth_eq_moebius_sum` and `Papers.arxiv_2111_13745.ncard_periodicOfOrder_sawtoothGen_eq_moebius_sum` (`CombinatorialCount.lean`) use the consistent order variable $m$ on both sides.

## Source & Attribution

- **Title**: *Combinatorial Relationship Between Finite Fields and Fixed Points of Functions Going Up and Down*
- **Author(s)**: Emerson León, Julián Pulido
- **Copyright**: Copyright © 2021 Emerson León, Julián Pulido (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13745 (`arXiv:2111.13745v3` / `ff2023.tex`); arXiv math.CO (2021, rev. 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, proposition, theorem, corollary, and concrete numerical/algebraic example in `arXiv:2111.13745v3` (`ff2023.tex`) is formalized inside `namespace Papers.arxiv_2111_13745` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conditional hypotheses.

Canonical shared carriers from `Mathlib` and `PaperLib` are used throughout:
- `unitInterval` (`Set.Icc (0 : ℝ) 1`) and `Set.Icc u v` for interval dynamics;
- `Function.IsFixedPt`, `Function.fixedPoints`, `Function.minimalPeriod`, and `Function.Semiconj` for periodic points and topological semiconjugacy;
- `Real.ofDigits` for infinite base-$p$ expansions;
- `GaloisField p n`, `AlgebraicClosure (ZMod p)`, `IsPrimitiveRoot`, and `Polynomial.monicIrreducibleCount` (`PaperLib.FieldTheory.Finite.IrreducibleCount`) for finite fields and irreducible polynomials;
- `Polynomial.Chebyshev.T` for Chebyshev polynomials of the first kind.

Illustrative plot figures (`p24I0`, `p33I02`, `Chebyshev`, `p32I2`, `p33I2`, and the inline sketch of $g_2$ and $g_2^2$) depict fixed-point graphs and orbit diagrams whose underlying mathematical values and tables are proved directly in the modules below. Five minor statement discrepancies in the preprint (such as omitted constants in the Chebyshev product formula and the zero-index convention in $B_{\alpha,I}$) are documented with compiling counterexamples and amended theorems in `## Formalization Notes` and `ErrataCounterexamples.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2111.13745/SawtoothMap.lean` | Definitions of $g_{p,I}$ (`sawtoothGen`) and $g_p$ (`sawtooth`) on `unitInterval`, subinterval affine formulas, and continuity of $g_p$ (`continuous_sawtooth`). |
| `Papers/arxiv-2111.13745/IncreasingIndices.lean` | Increasing-branch index sets $I_{p^n}$ (`increasingIndices`), recursive base-$p$ characterization (`propI_mem`, `propI_notMem`), iterate identity $g_p^n = g_{p^n}$ (`sawtooth_iterate_eq_sawtooth_pow`), and Example 6.11 index sets. |
| `Papers/arxiv-2111.13745/FixedPoints.lean` | Big-endian $n$-digit base-$p$ representation (`digitBig`, `ofDigitsBig`), explicit fixed-point enumerations and order isomorphisms for $\mathrm{FP}(g_{p,I}^n)$ (`fixedPtGenOrderIso`) and $\mathrm{FP}(g_p^n)$ (`fixedPtOrderIso`), transition index formula (`sawtoothGen_fixedPtGen`), and Examples 3.4 & 3.6. |
| `Papers/arxiv-2111.13745/BasePRepresentation.lean` | Periodic and antiperiodic base-$p$ expansions of $k / (p^n - 1)$ and $(k + 1) / (p^n + 1)$ (`ofDigits_periodicDigits`, `ofDigits_antiperiodicDigits`) and base-$p$ digit action of $g_p$ (`sawtooth_ofDigits`) and $g_{p,I}$ (`sawtoothGen_ofDigits_iff`, `sawtoothGen_ofDigits`). |
| `Papers/arxiv-2111.13745/CombinatorialCount.lean` | Points periodic of order $m$ (`periodicOfOrder`), divisor partition, Möbius inversion (`ncard_periodicOfOrder_sawtooth_eq_moebius_sum`), equality with roots of degree-$m$ monic irreducibles over $\mathbb{F}_p$ (`ncard_periodicOfOrder_sawtooth_eq_ncard_monicIrreducibleRoots_algClosure`, `ncard_periodicOfOrder_sawtooth_eq_ncard_monicIrreducibleRoots_galoisField`), and Frobenius-equivariant bijections (`exists_equiv_fixedPoints_sawtooth_frobenius`). |
| `Papers/arxiv-2111.13745/PermutationAndBijection.lean` | Recursive permutations $\pi_{p^n,I}$ (`permGen`) and $\pi_{p^n}$ (`perm`), base-$p$ and base-$2$ digit formulas (`digitBig_perm`, `digitBig_perm_two`, `permGenNat_mul_add`), explicit finite-field bijections $B_{\alpha,I}$ (`bijAlphaGen`) and $B_\alpha$ (`bijAlpha`) with Frobenius equivariance (`bijAlphaGen_pow_eq`, `bijAlpha_pow_eq`) and multiplicative law (`bijAlpha_mul_fixedPt`), and Examples 1.5, 4.3, 6.6, and 6.11. |
| `Papers/arxiv-2111.13745/ContinuousAndChebyshev.lean` | Continuous functions going up and down $p$ times (`GoesUpAndDown`) instantiated on $g_p$ and $T_p$, topological conjugacy transfer (`bijConjugate`, `exists_equiv_fixedPoints_of_semiconj`), Chebyshev polynomials and semiconjugacy via $\cos(\pi x)$ (`semiconj_cosPiMap_sawtooth_chebMap`), Chebyshev fixed-point bijection (`bijChebyshev`, `exists_equiv_fixedPoints_chebMap`), and repaired polynomial factorizations of $T_{p^n}(X) - X$ (`chebyshev_T_pow_eq_X_add_even_odd_prod`). |
| `Papers/arxiv-2111.13745/ErrataCounterexamples.lean` | Compiling counterexamples on canonical carriers verifying each item in `## Formalization Notes`. |
| `Papers/arxiv-2111.13745.lean` | Umbrella module re-exporting all submodules above. |
