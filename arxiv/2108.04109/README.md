# Algebras of Length One (`arXiv:2108.04109`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of O. V. Markova, C. Martínez, and R. L. Rodrigues, *Algebras of length one* (`arXiv:2108.04109`), characterizing finite-dimensional unital (not necessarily associative) algebras of length one over fields of arbitrary characteristic.

## Source & Attribution

- **Title**: *Algebras of length one*
- **Author(s)**: O. V. Markova, C. Martínez, R. L. Rodrigues
- **Copyright**: Copyright © 2021 O. V. Markova, C. Martínez, R. L. Rodrigues (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04109 (`arXiv:2108.04109v2`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all main results from `main.tex` (`arXiv:2108.04109`), spanning the Introduction, Section 1 (Preliminaries and Markova's associative classification), Section 2 (General results on nonassociative algebras of length one), Section 3 (Characteristic different from `2`, including Jordan, flexible, and associative characterizations), and Section 4 (Characteristic `2` across dimensions `3` and `≥ 4`, both over `𝔽₂` and proper extensions of `𝔽₂`).
- **Statement discrepancies**: Five compiled statements in the preprint require side conditions, extra cases, corrected parameter indexing, or corrected multiplication-table coefficients; each discrepancy is documented in [Formalization Notes](#formalization-notes), witnessed by compiling counterexamples in [`Errata.lean`](Papers/arxiv_2108_04109/Errata.lean), and paired with its sharp repaired theorem.

## Module Structure

| Module | Source Sections | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2108_04109.lean`](Papers/arxiv_2108_04109/) | Package root | Re-exports all paper modules under `Papers.arxiv_2108_04109` |
| [`Preliminaries.lean`](Papers/arxiv_2108_04109/Preliminaries.lean) | Intro, §§1–2 | `wordSpan_iSup_eq_unitalAdjoin`, `wordSpan_stabilizes_of_two_mul`, `guterman_kudryavtsev_bound`, `markova_classification`, `proposition0`, `corollary_lemma0`, `corollary_dim_two_algLength_eq_one`, `corollary_isPowerAssociative`, `corollary_subalgebra_algLength` |
| [`CharNeTwo.lean`](Papers/arxiv_2108_04109/CharNeTwo.lean) | §3 (bases, `char ≠ 2`) | `IsCanonicalBasis`, `IsSpecialBasisWith`, `IsSpecialBasis`, `lemma3_1`, `lemma3_2`, `prop_dim_three_charNeTwo`, `cor_dim_three_charNeTwo`, `theorem3_5`, `algLength_eq_one_of_isSpecialBasis`, `main_theorem` |
| [`CharNeTwoJordanFlex.lean`](Papers/arxiv_2108_04109/CharNeTwoJordanFlex.lean) | §3 (Jordan, flexible, assoc) | `IsJordanAlgebra`, `theorem_jordan_length_one`, `corollary_jordan_spinFactor`, `spinFactor_algLength_eq_one`, `spinFactor_dotBilin_rat_witness`, `theorem3_12`, `theorem3_9_repaired`, `theorem3_9_dim_two_counterexample` |
| [`CharTwoBase.lean`](Papers/arxiv_2108_04109/CharTwoBase.lean) | §4 (notation) | `congOne` (`≡ mod 1_A`), characteristic-`2` arithmetic and basis-shift lemmas |
| [`CharTwoDimGeFour.lean`](Papers/arxiv_2108_04109/CharTwoDimGeFour.lean) | §4 (`dim ≥ 4`) | `IsCharTwoDimGeFourTypeI`, `IsCharTwoDimGeFourTypeII`, `theorem4_6_repaired`, `theorem4_6_typeII_commutator`, `remark_743_typeI`, `remark_743_typeII`, `theorem4_6_types_disjoint` |
| [`CharTwo.lean`](Papers/arxiv_2108_04109/CharTwo.lean) | §4 (`dim = 3`) | `lemma4_1`, `IsCharTwoDimThreeType1`–`4`, `theorem4_2_repaired`, `theorem4_2_types_mutually_exclusive`, `theorem4_3`, `IsCharTwoProperDimThreeType2`, `corollary4_5_repaired`, `not_algLength_eq_one_of_type3_proper_ext` |
| [`Errata.lean`](Papers/arxiv_2108_04109/Errata.lean) | Discrepancy witnesses | `erratum_theorem3_9_counterexample`, `erratum_remark_547_counterexample`, `erratum_remark_547_repaired`, `erratum_theorem4_2_counterexample`, `erratum_corollary4_5_counterexample`, `erratum_theorem4_6_counterexample` |

## Formalization Notes

This note documents five statement discrepancies encountered when formalizing the compiled text of O. V. Markova, C. Martínez, and R. L. Rodrigues, *Algebras of length one* (`main.tex`, `arXiv:2108.04109`). Each item includes a compiling Lean 4 counterexample on genuine mathematical carriers satisfying all standing assumptions of the corresponding section, together with the repaired statement proved in the formalization.

### 1. Theorem 3.13 (`main.tex:508–514`): missing $\dim \mathcal{A} \ge 3$ assumption

- **Compiled statement**: Over a field $\mathbb{F}$ with $\mathrm{char}(\mathbb{F}) \neq 2$, if $\mathcal{A}$ is a unital algebra with $l(\mathcal{A}) = 1$ and special basis $\mathcal{B} = \{1_{\mathcal{A}}, a_2, \ldots, a_n\}$, then $\mathcal{A}$ is associative if and only if (A1) $\mu_i = \beta_i^2$ for every $i \in \{2, \ldots, n\}$ and (A2) $\alpha_{ij} = \beta_j \beta_i = \alpha_{ji}$ for all $i \neq j \in \{2, \ldots, n\}$.
- **Discrepancy**: In dimension $n = 2$, the pair condition (A2) is vacuous and the parameters $\beta_i$ never appear in the multiplication table of $\{1_{\mathcal{A}}, a_2\}$. The proof in `main.tex:516–531` reduces associativity to $3$-dimensional subalgebras $\mathbb{F}(1_{\mathcal{A}}, a_i, a_j)$, which tacitly requires $\dim \mathcal{A} \ge 3$. When $n = 2$, an associative length-one algebra can satisfy $a_2^2 = \mu_2 1_{\mathcal{A}}$ for a non-square $\mu_2 \in \mathbb{F}$.
- **Counterexample (`erratum_theorem3_9_counterexample` in `Errata.lean`)**: Take $\mathbb{F} = \mathbb{R}$ and $\mathcal{A} = \mathbb{C}$ with basis `{1, I}` (`Complex.basisOneI`). Then `(2 : ℝ) ≠ 0`, `Module.finrank ℝ ℂ = 2`, `NonAssocAlgebra.algLength ℝ ℂ = 1`, `ℂ` is associative, and `Complex.basisOneI` is a special basis; however, for every choice of parameters `(μ, β, α)` witnessing `IsSpecialBasisWith Complex.basisOneI μ β α`, we have `μ 1 = -1 < 0 ≤ β 1 ^ 2`, so `(A1)` fails.
- **Repaired statement**: `theorem3_9_repaired` in `CharNeTwoJordanFlex.lean` proves the exact equivalence under the sharp dimension hypothesis `3 ≤ n`.

### 2. Remark 3.14 (`main.tex:546–548`): $b^2 = b$ coefficient in the 3-dimensional example

- **Compiled statement**: The remark asserts that the $3$-dimensional unital algebra $\mathbb{F}(1_{\mathcal{A}}, a, b)$ defined by $a^2 = 0$, $b^2 = b$, $ab = 2 \cdot 1_{\mathcal{A}} + a + b$, and $ba = -a - b$ is nonassociative and has length $1$.
- **Discrepancy**: With $b^2 = b$, one obtains $(a + b)^2 = a^2 + ab + ba + b^2 = 2 \cdot 1_{\mathcal{A}} + b \notin \mathbb{F}(1_{\mathcal{A}}, a + b)$, so by Proposition 0 the algebra has length strictly greater than $1$. Note that shifting $b$ to a canonical basis vector $b' = b - \frac{1}{2} 1_{\mathcal{A}}$ gives $a b' + b' a = 2 \cdot 1_{\mathcal{A}} - a \notin \mathbb{F} \cdot 1_{\mathcal{A}}$, violating Lemma 3.2. Replacing $b^2 = b$ by $b^2 = 0$ makes $\{1_{\mathcal{A}}, a, b\}$ a special basis with $\mu_a = \mu_b = 0$, $\beta_a = -1$, $\beta_b = 1$, $\alpha_{ab} = 2$, and $\alpha_{ba} = 0$, yielding a genuine nonassociative length-one algebra.
- **Counterexample & Repair (`erratum_remark_547_counterexample`, `erratum_remark_547_repaired` in `Errata.lean`)**: `Remark547CounterexampleAlg` constructs the literal multiplication table over `ℚ` and proves `(a + b) * (a + b) ∉ Submodule.span ℚ {1, a + b}` and `algLength ℚ Remark547CounterexampleAlg ≠ 1`. `Remark547RepairedAlg` modifies `b * b` to `0`, proves `(a * b) * a ≠ a * (b * a)` (nonassociativity), and proves `algLength ℚ Remark547RepairedAlg = 1` via `algLength_eq_one_of_isSpecialBasis`.

### 3. Theorem 4.2 (`main.tex:573–624`): omitted fourth normal form over $\mathbb{F}_2$

- **Compiled statement**: A $3$-dimensional unital $\mathbb{F}_2$-algebra $\mathcal{A}$ has length $1$ if and only if it admits a basis $\{1_{\mathcal{A}}, a_2, a_3\}$ satisfying one of three normal forms:
  1. $a_2^2 \equiv 0$, $a_3^2 \equiv 0$, $a_2 a_3 \equiv 0$, $a_3 a_2 \equiv 0$;
  2. $a_2^2 \equiv a_2$, $a_3^2 \equiv a_3$, $a_2 a_3 \equiv 0$, $a_3 a_2 \equiv 0$;
  3. $a_2^2 \equiv 0$, $a_3^2 \equiv a_3$, $a_2 a_3 \equiv 0$, $a_3 a_2 \equiv a_3$.
- **Discrepancy**: In Case 3 of the proof (`main.tex:603–607`), when $b_2^2 \equiv 0$ and $b_3^2 \equiv b_3$, Lemma 4.1 gives $\beta_2 + \beta_2^* = \beta_3 + \beta_3^* + 1$. The proof treats only the subcase $\beta_2 + \beta_2^* = 0$ (which produces Type 3), omitting the symmetric subcase $\beta_2 + \beta_2^* = 1$ (equivalently $\beta_3 + \beta_3^* = 0$, giving $b_2 b_3 + b_3 b_2 \equiv b_2$). Under that branch, shifting $a_2 = \beta_3 1_{\mathcal{A}} + b_2$ and $a_3 = \beta_2 1_{\mathcal{A}} + b_3$ produces the fourth normal form:
  4. $a_2^2 \equiv 0$, $a_3^2 \equiv a_3$, $a_2 a_3 \equiv 0$, $a_3 a_2 \equiv a_2$ (`IsCharTwoDimThreeType4`).
- **Counterexample (`erratum_theorem4_2_counterexample` in `Errata.lean`)**: The $3$-dimensional associative algebra `Algebra.upperTriTwoSubalgebra (ZMod 2)` of upper-triangular $2 \times 2$ matrices over $\mathbb{F}_2$ has `algLength = 1` and admits the basis $\{I, E_{12}, E_{11}\}$ of type `IsCharTwoDimThreeType4`. By `theorem4_2_types_mutually_exclusive`, no basis of this algebra can satisfy Type 1, Type 2, or Type 3.
- **Repaired statement**: `theorem4_2_repaired` in `CharTwo.lean` proves the exact equivalence with all four types `IsCharTwoDimThreeType1`–`IsCharTwoDimThreeType4`, and `theorem4_2_types_mutually_exclusive` proves they are pairwise mutually exclusive.

### 4. Corollary 4.5 (`main.tex:661–688`): third type invalid over proper extensions of $\mathbb{F}_2$

- **Compiled statement**: Over a proper extension $\mathbb{F}$ of $\mathbb{F}_2$, a $3$-dimensional unital $\mathbb{F}$-algebra $\mathcal{A}$ has length $1$ if and only if it admits a basis $\{1_{\mathcal{A}}, a_2^*, a_3^*\}$ satisfying one of three normal forms: Type 1 (zero squares and products mod $1_{\mathcal{A}}$), Type 2 (${a_2^*}^2 \equiv a_2^*$, ${a_3^*}^2 \equiv a_3^*$, $a_2^* a_3^* \equiv a_3^*$, $a_3^* a_2^* \equiv a_2^*$), or Type 3 (${a_2^*}^2 \equiv 0$, ${a_3^*}^2 \equiv a_3^*$, $a_2^* a_3^* \equiv 0$, $a_3^* a_2^* \equiv a_3^*$).
- **Discrepancy**: In Case 3 of the proof (`main.tex:687`, where $\delta_2 = 0$ and $\delta_3 = 1$), Theorem 4.4 yields $\beta_2^* = \beta_2 + 1$ and $\beta_3^* = \beta_3$, so $a_2 a_3 \equiv \beta_2 a_2 + \beta_3 a_3$ and $a_3 a_2 \equiv \beta_3 a_3 + (\beta_2 + 1) a_2$. Line 687 reverses the terms in $a_3 a_2$, writing $a_3 a_2 = \beta_2 a_2 + (\beta_3 + 1) a_3$, which misidentifies the shifted basis as Type 3. In fact, the actual shifted basis yields Type 4 ($a_2^* a_3^* \equiv 0$, $a_3^* a_2^* \equiv a_2^*$), which over any proper extension $\mathbb{F}$ of $\mathbb{F}_2$ (picking $k \in \mathbb{F} \setminus \{0, 1\}$) reduces to Type 2 via $\{1_{\mathcal{A}}, a_2^* + a_3^*, k a_2^* + a_3^*\}$. Conversely, Type 3 never has length $1$ over a proper extension of $\mathbb{F}_2$, since $(a_2^* + k a_3^*)^2 \equiv (k + k^2) a_3^* \notin \mathbb{F}(1_{\mathcal{A}}, a_2^* + k a_3^*)$ for $k \notin \{0, 1\}$.
- **Counterexample (`erratum_corollary4_5_counterexample` in `Errata.lean`)**: `ProperExtType3Alg` constructs the $3$-dimensional algebra with multiplication table Type 3 over `GaloisField 2 2` ($\mathbb{F}_4$, satisfying `CharP _ 2` and `Nat.card _ = 4 > 2`), and proves `algLength ≠ 1` via `not_algLength_eq_one_of_type3_proper_ext`.
- **Repaired statement**: `corollary4_5_repaired` in `CharTwo.lean` proves the exact equivalence with only the two normal forms `IsCharTwoDimThreeType1` and `IsCharTwoProperDimThreeType2`.

### 5. Theorem 4.6 (`main.tex:693–741`): doubly-indexed parameters $\beta_{ij}, \beta_{ji}$ in dimension $\ge 4$

- **Compiled statement**: Over a field $\mathbb{F}$ of characteristic $2$, an algebra $\mathcal{A}$ of dimension $n \ge 4$ has length $1$ if and only if there is a basis $\{1_{\mathcal{A}}, a_2^*, \ldots, a_n^*\}$ satisfying one of:
  - **(I)** ${a_i^*}^2 \equiv 0$ and $a_i^* a_j^* \equiv a_j^* a_i^* \equiv \beta_{ij} a_i^* + \beta_{ji} a_j^*$ ($i \neq j$);
  - **(II)** ${a_i^*}^2 \equiv a_i^*$ and $a_i^* a_j^* \equiv \beta_{ij} a_i^* + (1 + \beta_{ji}) a_j^*$ ($i \neq j$).
- **Discrepancy**: In both (I) and (II), the theorem statement writes doubly-indexed scalars $\beta_{ij}, \beta_{ji}$ depending on both $i$ and $j$, whereas steps (i)–(ii) (`main.tex:710–711`) and the converse proof (`main.tex:732, 737`) use singly-indexed scalars $\beta_j, \beta_i$ (independent of the companion basis index). With unconstrained doubly-indexed scalars, neither (I) nor (II) implies $l(\mathcal{A}) = 1$.
- **Counterexample (`erratum_theorem4_6_counterexample` in `Errata.lean`)**: `DoublyIndexedDim4Alg` constructs the $4$-dimensional algebra over `ZMod 2` with basis $\{1, a_1, a_2, a_3\}$ satisfying $a_i^2 = 0$, $a_1 a_2 = a_2 a_1 = a_1$, and all other off-diagonal products $0$. This satisfies the literal doubly-indexed condition (I) with $\beta_{12} = 1$ and all other $\beta_{ij} = 0$, yet $a_2 (a_1 + a_3) = a_1 \notin \mathbb{F}_2(1, a_2, a_1 + a_3)$, so `algLength (ZMod 2) DoublyIndexedDim4Alg ≠ 1`.
- **Repaired statement**: `theorem4_6_repaired` in `CharTwoDimGeFour.lean` proves the exact equivalence using singly-indexed normal forms `IsCharTwoDimGeFourTypeI` and `IsCharTwoDimGeFourTypeII`.
