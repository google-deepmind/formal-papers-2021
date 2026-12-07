# On the role of the Fibonacci matrix as key in modified ECC (`arXiv:2112.11013v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization, proved under standard Lean axioms, of the mathematical definitions, cryptographic constructions, worked example, key-space analysis, and sharp formalization notes repairs for:

> Munesh Kumari and Jagmohan Tanti, *"On the role of the Fibonacci matrix as key in modified ECC"*, `arXiv:2112.11013v1` (2021).

## Formalization Notes

- **Authors**: Munesh Kumari, Jagmohan Tanti
- **Source**: `arXiv:2112.11013v1` (https://arxiv.org/abs/2112.11013)

The following three repairable discrepancies were identified in the compiled LaTeX source (`MuneshECC20.tex`, `arXiv:2112.11013v1`). Each is accompanied by a formal counterexample on genuine canonical carriers proved under standard Lean axioms, together with an adjusted formulation verified in this formalization.

### 1. Modulo-$p$ Key-Matrix Reduction Fails on Non-Anomalous Curves (Section 3 & Section 3.1)

- **Location**: `MuneshECC20.tex:225, 236, 253, 259-260, 279-280, 287-289` (`arXiv:2112.11013v1`).
- **Source statement**: In Section 3 and Section 3.1, the encryption key matrix is reduced modulo the base-field prime $p$ ($K \equiv F_n^k \pmod p$), the decryption key matrix is reduced modulo $p$ ($D \equiv F_n^{-k} \pmod p$), and decryption computes $P \equiv D C + k(-E)J \equiv D C - kEJ \pmod p$ for an arbitrary nonsingular elliptic curve $E_{\mathbb{F}_p}(a, b)$ and generator $E$.
- **Mathematical issue**: Over $\mathbb{Z}$, reducing $F_n^k$ and $F_n^{-k}$ modulo $p$ yields matrices satisfying $D K = I_n + p M$ for some $M \in M_n(\mathbb{Z})$. Acting by scalar multiplication on the additive group $E_{\mathbb{F}_p}(a, b)$, this produces $D (K Q) = Q + p (M Q)$, which equals $Q$ in general only when $p \cdot R = \mathcal{O}$ on the curve (or subgroup), i.e., for anomalous curves such as Example 1's $E_{\mathbb{F}_{47}}(3, 41)$ (where $|E_{\mathbb{F}_{47}}(3, 41)| = 47 = p$). On non-anomalous curves ($|E_{\mathbb{F}_p}(a, b)| \ne p$), decryption fails under all standing and local hypotheses of Sections 2.1 and 3.
- **Formal counterexample**: `Papers.arxiv_2112_11013.modProtocol_decrypt_encrypt_counterexample` (`Papers/arxiv_2112_11013/Errata.lean`), proved under standard Lean axioms on the nonsingular curve $E_{\mathbb{F}_5}(1, 1) : y^2 = x^3 + x + 1$ ($p = 5 \ne 2$, $4(1)^3 + 27(1)^2 \equiv 1 \not\equiv 0 \pmod 5$, $|E_{\mathbb{F}_5}(1, 1)| = 9$, cyclic generator $E = (0, 1)$ of order $9$, primitive root $\beta = 2$ modulo $5$, secrets $r = e = 2$ with $1 < r, e < 4$, shared key $k = 1$, matrix order $n = 2$, and plaintext $P = \begin{bmatrix} E & \mathcal{O} \\ \mathcal{O} & \mathcal{O} \end{bmatrix}$). Entry $(1, 0)$ decrypts to $E \ne \mathcal{O}$.
- **Formalization**: Reduce $K = F_n^k$ and $D = F_n^{-k}$ modulo any positive annihilating modulus $m$ of the curve or subgroup—specifically the curve order $N = |E_{\mathbb{F}_p}(a, b)|$ (`Papers.arxiv_2112_11013.modCardProtocol_decrypt_encrypt`) or the subgroup order $\mathrm{ord}(E)$ (`Papers.arxiv_2112_11013.modSubgroupProtocol_decrypt_encrypt`)—or keep $K, D \in M_n(\mathbb{Z})$ unreduced (`Papers.arxiv_2112_11013.protocol_decrypt_encrypt`). This specializes cleanly to modulo-$p$ reduction on anomalous curves (`Papers.arxiv_2112_11013.modProtocol_decrypt_encrypt`, applied in Example 1) and recovers the plaintext unconditionally on the counterexample instance (`Papers.arxiv_2112_11013.counterexample_modCardProtocol_decrypt_encrypt`, `Papers.arxiv_2112_11013.counterexample_protocol_decrypt_encrypt`).

### 2. Omitted Characteristic Hypothesis $p \ne 2$ in Definition 2.1 (Section 2.1)

- **Location**: `MuneshECC20.tex:72-78, 107` (`arXiv:2112.11013v1`).
- **Source statement**: Definition 2.1 defines $E_{\mathbb{F}_p}(a, b) : y^2 = x^3 + ax + b$ over a prime field $\mathbb{F}_p$ to be an elliptic curve whenever $4a^3 + 27b^2 \not\equiv 0 \pmod p$, without requiring $p \ne 2$.
- **Mathematical issue**: The short Weierstrass discriminant is $\Delta = -16(4a^3 + 27b^2)$. Over $\mathbb{F}_2$, $\Delta = 0$ identically even when $4a^3 + 27b^2 \equiv b^2 \not\equiv 0 \pmod 2$, so every short Weierstrass curve $y^2 = x^3 + ax + b$ over $\mathbb{F}_2$ is singular. (Over $\mathbb{F}_3$, $-16 \equiv -1 \ne 0$, so $4a^3 + 27b^2 = a^3 \ne 0$ already implies $\Delta \ne 0$.)
- **Formal counterexample**: `Papers.arxiv_2112_11013.not_isElliptic_zmod_two` (`Papers/arxiv_2112_11013/Preliminaries.lean`), showing that $(a, b) = (0, 1)$ over $\mathbb{F}_2$ satisfies $4a^3 + 27b^2 \ne 0$ yet `ellipticCurve (0 : ZMod 2) 1` is not an elliptic curve (`¬ (ellipticCurve (0 : ZMod 2) 1).IsElliptic`).
- **Formalization**: Add the hypothesis $p \ne 2$ (`Papers.arxiv_2112_11013.isElliptic_ellipticCurve`, `Papers.arxiv_2112_11013.nonsingular_ellipticCurve_iff`).

### 3. Inline Coordinate Typo for `'C'` in Example 1 (Section 3.2)

- **Location**: `MuneshECC20.tex:377` (`arXiv:2112.11013v1`).
- **Source statement**: In the inline plaintext mapping table for `'COVID-19'`, the character `'C'` is printed with coordinates `(21, 14)`.
- **Mathematical issue**: Over $\mathbb{F}_{47}$, $14^2 = 196 \equiv 8 \not\equiv 12 \equiv 21^3 + 3 \cdot 21 + 41 \pmod{47}$, so $(21, 14)$ does not lie on $E_{\mathbb{F}_{47}}(3, 41)$. The main 47-character lookup table (`MuneshECC20.tex:319`) and the plaintext matrix $P_1$ (`MuneshECC20.tex:387, 408, 499`) all use the correct curve point $(21, 24) = 3E$.
- **Formal verification**: `Papers.arxiv_2112_11013.not_equation_exampleCurve_21_14` (`Papers/arxiv_2112_11013/Example.lean`), while `Papers.arxiv_2112_11013.ptC` and `Papers.arxiv_2112_11013.exampleCharTable_eq_nsmul` verify $(21, 24) = 3E \in E_{\mathbb{F}_{47}}(3, 41)$.

## Source & Attribution

- **Title**: *On the role of the Fibonacci matrix as key in modified ECC*
- **Author(s)**: Munesh Kumari, Jagmohan Tanti
- **Copyright**: Copyright © 2021 Munesh Kumari, Jagmohan Tanti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.11013 (`arXiv:2112.11013v1`); arXiv cs.CR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled mathematical content of `arXiv:2112.11013v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2112_11013`, building on canonical Mathlib elliptic-curve and $\mathrm{GL}_n$ carriers and the reusable `PaperLib.Algebra.LinearRecurrence.MultinacciMatrix` library module:

1. **Elliptic curves over finite fields (Section 2.1)**:
   - Short Weierstrass curves $E_{\mathbb{F}_p}(a, b) : y^2 = x^3 + ax + b$ over $\mathbb{F}_p = \mathrm{ZMod}\ p$ (`ellipticCurve`) built on Mathlib's `WeierstrassCurve.Affine (ZMod p)`.
   - Characterization of affine solutions (`equation_ellipticCurve_iff`), discriminant identity $\Delta = -16(4a^3 + 27b^2)$ (`discr_ellipticCurve`), nonsingularity for primes $p \ne 2$ when $4a^3 + 27b^2 \ne 0$ (`isElliptic_ellipticCurve`, `nonsingular_ellipticCurve_iff`), characteristic-$2$ counterexample (`not_isElliptic_zmod_two`), equivalence between the additive abelian group of rational points and affine solutions plus the point at infinity $\mathcal{O}$ (`ellipticCurvePointEquiv`), and point negation $-(x, y) = (x, -y)$ (`neg_some_ellipticCurve`).
2. **Generalized Fibonacci (multinacci) sequences and matrices (Section 2.2)**:
   - Two-sided generalized Fibonacci sequence $(t_k)_{k \in \mathbb{Z}}$ of order $n$ (`multinacci`), initial matrix $F_n$ (`fibInitMatrix`, `fibInitGL`), explicit multinacci matrix $F_n^k$ (`genFibMatrix`), identification with $(F_n)^k$ (`genFibMatrix_eq_fibInitGL_zpow`, `genFibMatrix_natCast`), direct inverse $(F_n^k)^{-1} = F_n^{-k}$ (`genFibMatrix_mul_neg`, `genFibMatrix_neg_mul`, `inv_genFibMatrix`), and determinant $\det(F_n^k) = (-1)^{k(n-1)}$ (`det_genFibMatrix`), transparently recalled from `PaperLib.Algebra.LinearRecurrence.MultinacciMatrix`.
3. **Modified ECC-ElGamal encryption and decryption scheme (Section 3 & Section 3.1)**:
   - Column-major packing and unpacking between length-$n^2$ plaintext/ciphertext blocks and $n \times n$ point matrices (`packPointMatrix`, `unpackPointMatrix`, `packPointMatrixEquiv`), all-ones matrix $J_{n \times n}$ (`onesMatrix`), and constant point matrix $Q J_{n \times n}$ (`pointOnesMatrix`).
   - Action of integer and modular (mod-$p$ / mod-$m$) scalar matrices on $n \times n$ point matrices (`matrixPointMul`, `modMatrixPointMul`).
   - ElGamal key agreement: $E_1 \equiv \beta^r \pmod p$ (`publicKeyComponent`, `publicKey`), $a \equiv \beta^e \pmod p$ (`ephemeralKey`), shared exponent $k \equiv E_1^e \equiv a^r \pmod p$ (`senderSharedScalar`, `receiverSharedScalar`, `senderSharedScalar_eq_receiverSharedScalar`).
   - Modified ECC encryption $C = K(P + k E J_{n \times n})$ and decryption $P = D C + k(-E) J_{n \times n} = D C - k E J_{n \times n}$ with $K = F_n^k$ and $D = F_n^{-k}$ over $\mathbb{Z}$ (`protocol_decrypt_encrypt`), modulo $p$ on anomalous curves (`modProtocol_decrypt_encrypt`), and modulo any annihilating modulus $m$—in particular the curve order $|E_{\mathbb{F}_p}(a, b)|$ (`modCardProtocol_decrypt_encrypt`) or subgroup order $\mathrm{ord}(E)$ (`modSubgroupProtocol_decrypt_encrypt`)—for unconditional correctness on every nonsingular curve $E_{\mathbb{F}_p}(a, b)$ ($p \ne 2$), together with the chosen-plaintext ECDLP offset equations (`cpa_ciphertext_eq`, `ecdlp_offset_of_ciphertext`, `mod_ecdlp_offset_of_ciphertext`, `modOrder_ecdlp_offset_of_ciphertext`).
4. **Worked example encrypting `'COVID-19'` on $E_{\mathbb{F}_{47}}(3, 41)$ (Section 3.2)**:
   - Nonsingularity and exact order $|E_{\mathbb{F}_{47}}(3, 41)| = 47$ (`exampleCurve_discr_ne_zero`, `exampleAffineCoords_eq_filter`, `card_exampleAffineCoords`, `card_exampleCurve_points`, `exampleCurve_nsmul_fortySeven`), generator $E = (2, 14)$ of exact order $47$ (`addOrderOf_exampleGenerator`, `zmultiples_exampleGenerator`), and complete 47-entry character-to-point bijection verified against $(i + 1)E$ (`exampleCharTable`, `exampleCharTable_eq_nsmul`, `exampleCharTable_bijective`).
   - ElGamal parameter verification ($\beta = 31$ primitive root mod $47$ via `isPrimitiveRoot_exampleBeta`, secrets $r = 14, e = 21$ in $(1, 46)$, $E_1 = 37$, $a = 38$, $k = 8$), Fibonacci matrices $K = F_2^8 \bmod 47 = \begin{bmatrix} 34 & 21 \\ 21 & 13 \end{bmatrix}$ and $D = F_2^{-8} \bmod 47 = \begin{bmatrix} 13 & 26 \\ 26 & 34 \end{bmatrix}$, column-major packing/unpacking of `'COVID-19'` and `'KMNE!N6L'` (`packPointMatrix_exampleP1`, `packPointMatrix_exampleP2`, `unpackPointMatrix_exampleC1`, `unpackPointMatrix_exampleC2`), and exact encryption and decryption (including the explicit $+ (-8E)J$ form in `modDecryptPointMatrix_exampleC1_add_negShift`, `modDecryptPointMatrix_exampleC2_add_negShift`).
5. **Key-space and brute-force probability analysis on $\mathrm{GL}_n(\mathbb{F}_p)$ (Section 4)**:
   - Order formula $|\mathrm{GL}_n(\mathbb{F}_p)| = \prod_{i=0}^{n-1} (p^n - p^i) = (p^n - p^{n-1})\cdots(p^n - 1)$ (`card_GL_zmod`, `card_GL_zmod_descending`), closed forms for $n = 3, 4$, and exact Table 1 cardinalities for all ten primes $p \in \{29, 31, 37, 41, 43, 47, 53, 59, 61, 67\}$ (`table1_glKeySpaceSize_three`, `table1_glKeySpaceSize_four`).
   - Embedding $F_n^k \in \mathrm{GL}_n(\mathbb{F}_p)$ (`genFibGL`, `genFibKeySubgroup`, `card_genFibKeySubgroup_dvd`, `card_genFibKeySubgroup_le`), strict monotonicity in $p$ and $n$, uniform brute-force probability $1 / |\mathrm{GL}_n(\mathbb{F}_p)|$ with tight two-sided Table 2 intervals (`table2_bruteForceProbability_three_bounds`, `table2_bruteForceProbability_four_bounds`), and convergence to $0$ as $p \to \infty$ or $n \to \infty$.

## Section-to-Module Mapping

| Paper section | Lean module | Main contents |
|:--- |:--- |:--- |
| Section 2.1–2.2 (`\label{n^{th}term}`, , ) | `Papers/arxiv_2112_11013/Preliminaries.lean` | Short Weierstrass curve $E_{\mathbb{F}_p}(a, b)$, rational point group equivalence, char-$2$ counterexample, and transparent recalls of the multinacci sequence $t_k$ and generalized Fibonacci matrix $F_n^k$ from `PaperLib.Algebra.LinearRecurrence.MultinacciMatrix` |
| Section 3, Section 3.1 & Eq. (4.2) () | `Papers/arxiv_2112_11013/ProposedScheme.lean` | Column-major packing/unpacking, $J_{n \times n}$, ElGamal key agreement, modified ECC encryption/decryption over $\mathbb{Z}$, mod $p$, and mod $m \in \{|E_{\mathbb{F}_p}(a, b)|, \mathrm{ord}(E)\}$, and chosen-plaintext ECDLP offset relations |
| Section 3 & 3.1 formalization note counterexample | `Papers/arxiv_2112_11013/Errata.lean` | Concrete counterexample on $E_{\mathbb{F}_5}(1, 1)$ ($|E_{\mathbb{F}_5}(1, 1)| = 9 \ne 5$) to modulo-$p$ key-matrix reduction, plus verification of the repaired protocol on the same instance |
| Section 3.2 (Example 1) | `Papers/arxiv_2112_11013/Example.lean` | Complete verification of $E_{\mathbb{F}_{47}}(3, 41)$ (order $47$), generator $E = (2, 14)$ of order $47$, complete 47-entry character table bijection, ElGamal primitivity and key exchange, $K = F_2^8 \bmod 47$, $D = F_2^{-8} \bmod 47$, `'COVID-19'` $\leftrightarrow$ `'KMNE!N6L'`, and inline typo check |
| Section 4 (Tables 1 & 2) | `Papers/arxiv_2112_11013/KeySpace.lean` | Cardinality formula for $\mathrm{GL}_n(\mathbb{F}_p)$, `genFibGL` recall, Table 1 exact sizes and tight two-sided Table 2 probability bounds, strict monotonicity, and vanishing brute-force limits |
| Umbrella | `Papers/arxiv_2112_11013.lean` | Re-exports all five paper modules |
