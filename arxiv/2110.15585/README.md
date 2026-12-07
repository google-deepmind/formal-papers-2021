# Formalization of `arXiv:2110.15585v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lucien Lapierre and Petr Lisoněk, *Non-existence results for vectorial
bent functions with Dillon exponent* (`arXiv:2110.15585v1`).

## Formalization Notes

All line references below refer to the compiled LaTeX source
`main.tex` (`arXiv:2110.15585v1`). Every counterexample and
amended statement is proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2110_15585`.

### 1. Boundary Case `m = 2` in Theorem 1.6 (`main.tex:183-188`)

- **Compiled claim (Theorem 1.6, `main.tex:183-188`)**:
  > Let $m$ be even and let $a \in \mathbb{F}_{2^m}^*$. The function
  > $f(x) = \mathrm{Tr}^{2m}_{m/2}(a x^{2^m - 1})$ is not bent.
- **Note**: For the even integer $m = 2$, we have $m/2 = 1$ and $2m = 4$, so
  $f : \mathbb{F}_{16} \to \mathbb{F}_2$ is the Boolean Dillon monomial
  $f(x) = \mathrm{Tr}^4_1(a x^3)$. By Proposition 1.4 and
  Dillon's characterization (Theorem 1.3), $f$ is bent if and only if
  $\mathcal{K}_4(u) = 0$ for all $u \in a \mathbb{F}_2^* = \{a\}$. Over $\mathbb{F}_4$,
  $\mathcal{K}_4(1) = 4$ whereas $\mathcal{K}_4(a) = 0$ for both elements
  $a \in \mathbb{F}_4 \setminus \{0, 1\}$, so $f$ **is** bent for those two coefficients.
  (The original proof of Theorem 12 in `[LL-ISIT16]` implicitly assumes $m \ge 4$, where the
  modulo-16 trace/subtrace characterization applies.)
- **Formalized counterexample**:
  - `Papers.arxiv_2110_15585.exists_isBent_dillonMonomial_half_two` (over the concrete tower
    $\mathbb{Z}/2\mathbb{Z} \subset \mathrm{GF}(2^2) \subset \mathrm{GF}(2^4)$) and
    `Papers.arxiv_2110_15585.exists_isBent_dillonMonomial_half_of_binaryDegree_eq_two` (for any
    tower $[M : K] = 2$, $[L : M] = 2$ with $[M : \mathbb{F}_2] = 2$).
- **Adjusted formulation formalized**:
  - `Papers.arxiv_2110_15585.not_isBent_dillonMonomial_half_of_mem_subfield` and
    `Papers.arxiv_2110_15585.not_isBent_dillonMonomial_half` establish non-existence for all
    even $m \ge 4$ (`4 ≤ FiniteField.binaryDegree M`, equivalently `2 ≤ FiniteField.binaryDegree K`)
    and all $a \in \mathbb{F}_{2^{2m}}^*$.

### 2. Evaluation of $D(b, z)$ at $z = 0$ (`main.tex:286-291`)

- **Compiled claim (`main.tex:286-291`)**:
  > We note that $\mathrm{Tr}_{2^m}(b z) = C(b, z)$ and $\mathrm{S}_{2^m}(b z) = D(b, z)$ for each
  > $b \in \mathbb{F}_{2^m}$ and each $z \in \mathbb{F}_{2^k}$.
- **Note**: In the polynomial $D(b, u) = \sum_{0 \le i < j < m} b^{2^i + 2^j}
  u^{(2^i + 2^j) \bmod (2^k - 1)}$, whenever an exponent $2^i + 2^j$ is divisible by $2^k - 1$,
  the corresponding reduced exponent $(2^i + 2^j) \bmod (2^k - 1)$ is $0$, contributing
  $b^{2^i + 2^j}$ to the constant coefficient $D_0(b) = D(b, 0)$. By contrast,
  $\mathrm{S}_{2^m}(b \cdot 0) = 0$. For instance, when $k = 2$, $m = 6$, $b = 1$, and $z = 0$,
  there are $9$ pairs $(i, j)$ with $0 \le i < j < 6$ and $3 \mid (2^i + 2^j)$, giving
  $D(1, 0) = 9 \cdot 1 = 1 \neq 0 = \mathrm{S}_{64}(0)$ in $\mathbb{F}_2$.
- **Formalized counterexample**:
  - `Papers.arxiv_2110_15585.eval_subtracePolyD_zero_ne_subtrace_example` proves
    `(subtracePolyD 2 6 (1 : ZMod 2)).eval 0 ≠ FiniteField.subtrace 6 ((1 : ZMod 2) * 0)`.
- **Adjusted formulation formalized**:
  - `Papers.arxiv_2110_15585.eval_subtracePolyD_eq_subtrace` proves
    $\mathrm{S}_{2^m}(b z) = D(b, z)$ for all $z \in \mathbb{F}_{2^k}^*$ (`z ≠ 0`).
  - Downstream deduction (`main.tex:309-313`) remains completely valid:
    `Papers.arxiv_2110_15585.subtracePolyD_eq_zero_of_forall_eval_eq_zero` shows that vanishing on
    the $2^k - 1$ nonzero elements of $\mathbb{F}_{2^k}^*$ still forces $D(a, u) = 0$ because
    $\deg D(a, u) \le 2^k - 2 < 2^k - 1$.

## Source & Attribution

- **Title**: *Non-existence results for vectorial bent functions with Dillon exponent*
- **Author(s)**: Lucien Lapierre, Petr Lisonek
- **Copyright**: Copyright © 2021 Lucien Lapierre, Petr Lisonek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.15585 (`arXiv:2110.15585v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, theorem, and worked example in the compiled
source `main.tex` (`arXiv:2110.15585v1`) is formalized in Lean 4
and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero external axioms or `sorry`. In addition to the paper's new results (Section 2), all cited
background results in Section 1—the Lisoněk–Moisio subfield Kloosterman zero theorem, Dillon's
hyperbentness characterization, the unit-coset bentness criterion, the modulo-16 trace/subtrace
characterization of binary Kloosterman sums, and the $k = m$ and $k = m/2$ non-existence
theorems—are proved from first principles under standard Lean axioms.

Two statement discrepancies in `arXiv:2110.15585v1`—the omitted $m \ge 4$ hypothesis in Theorem 1.6
(`main.tex:183-188`) and the $z \neq 0$ restriction in the evaluation identity
$\mathrm{S}_{2^m}(b z) = D(b, z)$ (`main.tex:286-291`)—are documented in
`## Formalization Notes` together with formalized counterexamples and sharp amended theorems.

## Module Architecture

- **Reusable Theory (`PaperLib.NumberTheory.Kloosterman`)**:
  - `PaperLib.NumberTheory.Kloosterman.BinaryKloosterman`: intrinsic binary degree
    `FiniteField.binaryDegree`, characteristic-2 trace `FiniteField.absTrace`, quadratic subtrace
    `FiniteField.subtrace`, canonical binary additive character `FiniteField.binaryAddChar`, binary
    Kloosterman sum `FiniteField.binaryKloostermanSum`, bridges to `AddChar.kloostermanSum`,
    Frobenius/ring-isomorphism symmetries, unit first moment, modulo-4 divisibility, and small
    degree evaluations.
  - `PaperLib.NumberTheory.Kloosterman.TeichmullerSum`: 2-adic divisibility in `WittVector 2 F`
    and modulo-4 / modulo-8 Teichmüller sum decompositions.
  - `PaperLib.NumberTheory.Kloosterman.BinaryCongruence`: Witt-vector congruences for binary
    Kloosterman sums modulo 8 and modulo 16 (`FiniteField.eight_dvd_binaryKloostermanSum_iff` and
    `FiniteField.sixteen_dvd_binaryKloostermanSum_iff`), plus degree-3 and degree-4 witnesses.
  - `PaperLib.NumberTheory.Kloosterman.SubfieldZero`: complete proof under standard Lean
    axioms of the Lisoněk–Moisio subfield zero theorem via Carlitz's extension identity and
    2-adic Lucas-sequence congruences.
- **Paper Modules (`Papers/arxiv_2110_15585/`, `namespace Papers.arxiv_2110_15585`)**:
  - [`Defs.lean`](Papers/arxiv_2110_15585/Defs.lean): `walshTransform`, `IsBent`, `IsHyperbent`, `IsKloostermanZero`,
    `unitCoset`, `dillonMonomial`, `absDillonMonomial`, `frobeniusSubfield`,
    `frobeniusIntermediateField`, and coherent `GaloisField` scalar towers.
  - [`Background.lean`](Papers/arxiv_2110_15585/Background.lean): Theorem 1.2, Dillon's hyperbentness characterization
    (Theorem 1.3), Proposition 1.4, WLOG coefficient reduction to $\mathbb{F}_{2^m}^*$,
    Theorem 1.5, amended Theorem 1.6 ($m \ge 4$), and $m = 2$ counterexample.
  - [`PolynomialSystem.lean`](Papers/arxiv_2110_15585/PolynomialSystem.lean): Proposition 2.1, unit-coset trace/subtrace
    vanishing, polynomials $C(A, u)$ and $D(A, u)$, closed forms for $C_1$ and $D_1$,
    root-counting vanishing (including the $z = 0$ counterexample for $D$), $G(A)$, and
    $a^{2^k - 1} \in \mathbb{F}_{2^k}$ / $a^{3(2^k - 1)} + 1 = 0$.
  - [`MainTheorems.lean`](Papers/arxiv_2110_15585/MainTheorems.lean): cyclic primitive-element argument, Theorem 2.2
    (non-existence for $m = 3k$, odd $k \ge 3$), Theorem 2.3 (necessary condition
    $a^{3(2^k - 1)} + 1 = 0$ for $m = 3k$, even $k$), and joint-hypothesis non-vacuity checks.
  - [`ExampleSix.lean`](Papers/arxiv_2110_15585/ExampleSix.lean): irreducibility of $X^6 + X^3 + 1$, primitive 9th roots
    of unity, computable `Fin 64` Kloosterman evaluation, Example 2.4 ($m = 6, k = 2$), and
    sharpness of $3 \le k$ at $k = 1$.

## Main Results Correspondence (`arXiv:2110.15585v1`)

| Paper Reference | Formalized Declaration (`Papers.arxiv_2110_15585.*`) | Notes |
|:--- |:--- |:--- |
| Definition 1.1 (`main.tex:106-110`) | `walshTransform`, `IsBent`, `IsHyperbent` | `Defs.lean` |
| Theorem 1.2 (`thm:KZerosNotInSbflds`) | `kloostermanZero_not_in_subfield`, `kloostermanZero_not_in_subfield_galoisField` | `Background.lean` |
| Theorem 1.3 (`cor:dilloncharacterization`) | `isHyperbent_absDillonMonomial_iff`, `isHyperbent_dillonMonomial_ZMod2_iff` | `Background.lean` |
| Proposition 1.4 (`prop-K-vanishes-on-coset`) | `isBent_dillonMonomial_iff_forall_unitCoset`, `isBent_dillonMonomial_galoisField_iff_forall_unitCoset` | `Background.lean` |
| WLOG $a \in \mathbb{F}_{2^m}^*$ (`main.tex:162-165`) | `exists_mem_subfield_isBent_dillonMonomial_iff` | `Background.lean` |
| Theorem 1.5 (`thm-mrd2`) | `not_isBent_dillonMonomial_self`, `not_isBent_dillonMonomial_self_of_mem_subfield` | `Background.lean` |
| Theorem 1.6 (`thm:4mtomnonexist`) | `not_isBent_dillonMonomial_half` ($m \ge 4$); `exists_isBent_dillonMonomial_half_two` ($m = 2$ counterexample) | `Background.lean`, `## Formalization Notes` |
| Proposition 2.1 (`prop-K-16`) | `absTrace_eq_zero_and_subtrace_eq_zero_of_sixteen_dvd` | `PolynomialSystem.lean` |
| Sec. 2 evaluation & polynomial system | `eval_tracePolyC_eq_absTrace`, `eval_subtracePolyD_eq_subtrace` ($z \neq 0$), `eval_subtracePolyD_zero_ne_subtrace_example`, `subtraceCoeffPoly_one_eq_auxPolyG_pow`, `auxPolyG_add_X_pow_mul_traceCoeffPoly_one`, `pow_two_pow_sub_one_mem_range_of_kloostermanCoset` | `PolynomialSystem.lean`, `## Formalization Notes` |
| Theorem 2.2 (`thm-6k-k`) | `not_isBent_dillonMonomial_three_mul_odd`, `not_isBent_dillonMonomial_three_mul_odd_galoisField` | `MainTheorems.lean` |
| Theorem 2.3 (`thm-6k-k-even`) | `pow_three_mul_two_pow_sub_one_add_one_eq_zero_of_isBent`, `pow_two_pow_sub_one_mem_subfield_and_cube_eq_one_of_isBent`, `pow_three_mul_two_pow_sub_one_add_one_eq_zero_of_isBent_galoisField` | `MainTheorems.lean` |
| Example 2.4 (`main.tex:382-393`) | `irreducible_X_pow_six_add_X_pow_three_add_one`, `binaryKloostermanSum_eq_zero_of_root_X_pow_six`, `isBent_dillonMonomial_example_six`, `exists_isBent_dillonMonomial_example_six_galoisField` | `ExampleSix.lean` |
| Sharpness of $3 \le k$ at $k = 1$ | `exists_isBent_dillonMonomial_three_mul_one` | `ExampleSix.lean` |
