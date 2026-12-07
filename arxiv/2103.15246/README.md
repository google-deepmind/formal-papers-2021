# Formalization of *On Arroyo-Figueroa's Proof that $\mathrm{P} \neq \mathrm{NP}$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers and labels below refer to the compiled LaTeX source `main.tex` of Mandar Juvekar, David E. Narváez, and Melissa Welsh, *On Arroyo-Figueroa's Proof that $\mathrm{P} \neq \mathrm{NP}$*, `arXiv:2103.15246v1` (March 28, 2021).

### 1. Definition of One-Way Functions (Section 1, ``, lines 112–118)

#### Source Statement

`` defines a function $f : \{0,1\}^* \to \{0,1\}^*$ to be one-way if it is computable by a polynomial-time algorithm and every probabilistic polynomial-time algorithm $F$ satisfies, *"for large enough inputs $x$ and all positive integers $c$,"*

$$\mathrm{Pr}(f(F(f(x), \mathrm{unary}(n))) = f(x)) < n^{-c},$$

where $n = |x|$ and $\mathrm{unary}(n)$ is a bit string of $n$ ones.

#### Note

Taken verbatim, this prose differs from the standard definition of cryptographic (average-case) one-way functions in two respects:

1. **Pointwise vs. average-case quantification over $x$**: Requiring success probability $< n^{-c}$ *for every sufficiently long individual input $x$* rather than averaged over uniformly random $x \leftarrow \{0,1\}^n$ renders the class empty. Because the inverter $F$ receives $\mathrm{unary}(n)$ as input, the deterministic polynomial-time algorithm that ignores $f(x)$ and always outputs $0^n$ (`zeroStringInverter` in `Papers/arxiv_2103_15246/Basic.lean`) succeeds with probability $1$ on $x = 0^n$ for *every* function $f : \{0,1\}^* \to \{0,1\}^*$.
2. **Quantifier order between $x$ (or $n$) and $c$**: Reading *"for large enough inputs $x$ and all positive integers $c$"* with the length threshold $N$ outside $\forall c \ge 1$ ($\exists N, \forall n \ge N, \forall c \ge 1$) also yields an uninhabited class, even if probability is averaged over uniform $n$-bit inputs $x \leftarrow \{0,1\}^n$. Since `zeroStringInverter` inverts $0^n$ with probability $1$, its average inversion probability at length $n$ is at least $2^{-n}$; choosing $n = \max(N, 2)$ and $c = n + 1$ violates $2^{-n} < n^{-(n+1)}$.

#### Compiling Counterexamples and Amended Statement

Both literal readings are formally refuted for every `f : List Bool → List Bool` in `Papers/arxiv_2103_15246/Basic.lean`:

- **`Papers.arxiv_2103_15246.IsPointwiseOneWayLiteral`** (pointwise over $x$, $\forall c \ge 1, \exists N \ge 1, \forall x$ with $N \le |x|$): refuted for all `f` by `not_isPointwiseOneWayLiteral` using `zeroStringInverter` (`computableInPolyTime_zeroStringInverter`) on $x = 0^N$ with $c = 1$.
- **`Papers.arxiv_2103_15246.IsPointwiseSwappedOneWayLiteral`** (pointwise over $x$, $\exists N \ge 1, \forall x$ with $N \le |x|, \forall c \ge 1$): refuted for all `f` by `not_isPointwiseSwappedOneWayLiteral`.
- **`Papers.arxiv_2103_15246.IsAvgOneWaySwappedLiteral`** (average-case over $x \leftarrow \{0,1\}^n$, $\exists N \ge 1, \forall n \ge N, \forall c \ge 1$): refuted for all `f` by `not_isAvgOneWaySwappedLiteral` using $n = \max(N, 2)$ and $c = n + 1$.

Following Footnote 1 of `arXiv:2103.15246v1`—which identifies Arroyo-Figueroa's target notion as standard cryptographic average-case one-wayness—Section 1's implication theorems (`averageCaseOneWay_implies_worstCaseOneWay_and_not_pEqNP` and `worstCaseOneWay_iff_not_pEqNP`) use the standard definition **`Computability.IsAverageCaseOneWay`** (`PaperLib/Computability/OneWayFunctions/Basic.lean`), which averages success probability over uniform length-$n$ inputs and allows the threshold $N$ to depend on $c$.

## Source & Attribution

- **Title**: *On Arroyo-Figueroa's Proof that $\mathrm{P} \neq \mathrm{NP}$*
- **Author(s)**: Mandar Juvekar, David E. Narváez, Melissa Welsh
- **Copyright**: Copyright © 2021 Mandar Juvekar, David E. Narváez, Melissa Welsh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.15246 (`arXiv:2103.15246v1`); arXiv cs.CC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes the mathematical content of `arXiv:2103.15246v1` (`main.tex`, Sections 1, 2, 3.1, 3.2, and 4) with zero `sorry`s.

A formalization note on the phrasing of Definition 1 (``) in Section 1 of `arXiv:2103.15246v1`—together with compiling Lean refutations of the literal pointwise and swapped-quantifier variants and the standard cryptographic formulation `Computability.IsAverageCaseOneWay` used in the Section 1 implication chain—is documented in `## Formalization Notes`.

## Supporting Reusable Modules

- **`PaperLib.Combinatorics.UniversalHash.Basic`** ([`Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/UniversalHash/Basic.lean)):
  `HashFamily.IsUniversalHashFamily`, counting/`Fin m`/uniform-measure characterizations, explicit Carter--Wegman linear matrix hash families over finite fields and $\mathbb{F}_2$, compressing Boolean families for $k < n$, constant-family refutations, product preimage intersections, and uniform fiber selection ratios.
- **`PaperLib.Computability.OneWayFunctions.Basic`** ([`Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/Complexity/OneWayFunctions/Basic.lean)) and **`PaperLib.Computability.OneWayFunctions.Selman`** ([`Selman.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Computability/Complexity/OneWayFunctions/Selman.lean)):
  `Computability.unaryOneString`, probabilistic polynomial-time inversion probabilities over Turing-machine encoders (`Computability.inversionSuccessProbOnInput`, `Computability.avgInversionSuccessProb`), cryptographic average-case, polynomially honest, worst-case, and length-aware worst-case one-way function predicates (`Computability.IsAverageCaseOneWay`, `Computability.IsHonest`, `Computability.IsWorstCaseOneWay`, `Computability.IsLengthWorstCaseOneWay`), prefix-free binary string pairing (`Computability.pairBit`), Selman's characterization `selman_exists_worstCaseOneWay_iff_not_pEqNP`, and the unconditional average-to-worst-case transfer `IsAverageCaseOneWay.exists_worstCaseOneWay`.

## Module Structure & Source Correspondence

- **[`Papers/arxiv_2103_15246.lean`](Papers/arxiv_2103_15246/)**:
  Top-level umbrella module re-exporting `Basic` and `Separation`.
- **[`Papers/arxiv_2103_15246/Basic.lean`](Papers/arxiv_2103_15246/Basic.lean)** (Sections 1, 2, and 3.1):
  - **Section 1 (``, ``, Footnote 1, `[Sel92, Proposition 1]`)**:
    Literal one-wayness variants (`IsPointwiseOneWayLiteral`, `IsAvgOneWaySwappedLiteral`, `IsPointwiseSwappedOneWayLiteral`), explicit deterministic polynomial-time inverter `zeroStringInverter` (`computableInPolyTime_zeroStringInverter`), refutations `not_isPointwiseOneWayLiteral`, `not_isAvgOneWaySwappedLiteral`, `not_isPointwiseSwappedOneWayLiteral`, and the repaired cryptographic implication chain `averageCaseOneWay_implies_worstCaseOneWay_and_not_pEqNP` and `worstCaseOneWay_iff_not_pEqNP`.
  - **Section 2 (``, ``, `[AF16, Lemmas 6 & 10]`)**:
    `isUniversalHashFamily_boolFin_iff`, `f2LinearHashFamilyFin`, `isUniversalHashFamily_f2LinearHashFamilyFin`, `exists_universalHashFamily_fin_shrink`, `af16_preimage_intersection_eq`, `af16_uniformProb_preimage_eq_iInter`, `af16_uniformProb_preimage_eq_card_div`, `af16_lemma6_preimage_prob_one_div_eight`, and the concrete 3-bit hash preimage non-vacuity witness `exists_hash_preimage_card_div_eight`.
  - **Section 3.1 (``)**:
    Block-concatenation length and cardinality inconsistencies (`length_flatten_ofFn_blocks_eq_sq`, `output_length_eq_sq_iff`, `output_length_lt_sq`, `domain_card_lt_sq_codomain_card`, `isEmpty_equiv_boolVec_sq`, `uniform_target_prob_sq_lt`) and hash-codomain mismatches (`card_boolVec_three_ne_four`, `card_log_buckets_lt_card_boolVec`).
- **[`Papers/arxiv_2103_15246/Separation.lean`](Papers/arxiv_2103_15246/Separation.lean)** (Sections 3.2 and 4):
  - **Section 3.2 (``, `[AF16, Theorem 1 & Corollary 3]`)**:
    Uniform random preimage probability (`uniformPreimageProb`, `uniformPreimageProb_eq_uniformOfFinset_toReal`, `HasNegligibleUniformPreimageProb`), the general counterexample criterion for injective polynomial-time-invertible functions (`hasNegligibleUniformPreimageProb_of_injective`, `not_isAverageCaseOneWay_of_polyTime_inverse`, `not_isWorstCaseOneWay_of_polyTime_inverse`, `not_isLengthWorstCaseOneWay_of_polyTime_inverse`), the polynomial-time length-preserving involution `bitwiseNot` (`hasNegligibleUniformPreimageProb_bitwiseNot`, `not_isAverageCaseOneWay_bitwiseNot`, `not_isWorstCaseOneWay_bitwiseNot`, `not_isLengthWorstCaseOneWay_bitwiseNot`), the infinite counterexample family `flipAtLength`, and refutations `exists_polyTime_negligibleUniformPreimage_not_oneWay`, `not_forall_oneWay_of_negligibleUniformPreimage`, and `not_family_oneWay_of_negligibleUniformPreimage`.
  - **Section 4 (`Conclusions`)**:
    Family-level separations `exists_family_negligiblePreimage_and_all_not_oneWay`, `exists_infinite_family_negligiblePreimage_and_all_not_oneWay`, and summary theorem `af16_template_cannot_separate_oneWay_from_p_eq_np_converse`.
