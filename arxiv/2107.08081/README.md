# Discriminants and Sums of Squares (`arXiv:2107.08081v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mustapha Raïs**, *Discriminants et sommes de carrés* (`arXiv:2107.08081v1`, `math.RT`, 2021).

## Formalization Notes

- **Author**: Mustapha Raïs
- **Title**: *Discriminants et sommes de carrés*
- **Source Version**: `arXiv:2107.08081v1` (`main.tex`, French)

During the Lean 4 formalization of `arXiv:2107.08081v1` under standard Lean axioms, two localized formula/sign discrepancies were identified in compiled subsections of `main.tex`. Both are purely local repairs: in each case we formalize both a counterexample theorem on genuine carriers and the corrected statement together with all downstream results.

---

### 1. §2.6.3 (*Paires orthogonales*, `main.tex:1255-1323`, `arXiv:2107.08081v1`) — Root Vectors for $\pm\lambda'_{ij}$ in $(\mathfrak{so}(p, p), \mathfrak{so}(p) \times \mathfrak{so}(p))$

### Statement in Source

For the split orthogonal symmetric pair $(\mathfrak{g}, \mathfrak{k}) = (\mathfrak{so}(p, p), \mathfrak{so}(p) \times \mathfrak{so}(p))$ (where block matrices $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ in $\mathfrak{so}(p, p)$ satisfy $A^{\mathsf{T}} = -A$, $D^{\mathsf{T}} = -D$, and $C = B^{\mathsf{T}}$), the Cartan subspace is $\mathfrak{a} = \left\{\begin{pmatrix} 0 & D \\ D & 0 \end{pmatrix} : D = \operatorname{diag}(x_1, \dots, x_p)\right\}$, and the restricted roots are $\Delta(\mathfrak{a}) = \{\pm\lambda_{ij}, \pm\lambda'_{ij} : 1 \le i < j \le p\}$ with $\lambda_{ij}(H) = x_i - x_j$ and $\lambda'_{ij}(H) = x_i + x_j$. With $2 E'_{ij} = E_{ij} + E_{ji}$ and $2 E''_{ij} = E_{ij} - E_{ji}$ ($1 \le i < j \le p$), `main.tex:1284-1294` writes for $\mathfrak{g}_{\pm\lambda'_{ij}}$:

$$R^+_{ij} = \begin{pmatrix} E''_{ij} & E'_{ij} \\ E'_{ij} & -E''_{ij} \end{pmatrix}, \qquad R^-_{ij} = \begin{pmatrix} E''_{ij} & -E'_{ij} \\ -E'_{ij} & -E''_{ij} \end{pmatrix}.$$

### Discrepancy & Counterexample Theorem

Both matrices $R^{\pm}_{ij}$ belong to $\mathfrak{so}(p, p)$ (since $E''_{ij}$ is skew-symmetric and $\pm E'_{ij}$ is symmetric), and the companion matrices for $\pm\lambda_{ij}$ in `main.tex:1274-1283` are exact. However, for $H = \begin{pmatrix} 0 & D \\ D & 0 \end{pmatrix}$ with $D = \operatorname{diag}(x_1, \dots, x_p)$, one has $D E'_{ij} - E'_{ij} D = (x_i - x_j) E''_{ij}$ while $D E''_{ij} + E''_{ij} D = (x_i + x_j) E''_{ij}$. Consequently $[H, R^{\pm}_{ij}]$ evaluates to $\pm(x_i - x_j) E''_{ij}$ in the upper-left block and $-(x_i + x_j) E''_{ij}$ in the upper-right block, so neither $R^+_{ij}$ nor $R^-_{ij}$ is an $\operatorname{ad}(H)$-eigenvector for $\pm\lambda'_{ij}(H) = \pm(x_i + x_j)$. This is verified explicitly on $p = 2$, $(i, j) = (0, 1)$ at $H = \operatorname{diag}_{\mathfrak{a}}(1, 2)$ in:

- `Papers.arxiv_2107_08081.so22ClaimedPlusVec`, `Papers.arxiv_2107_08081.so22ClaimedMinusVec`, and `Papers.arxiv_2107_08081.so22_claimed_rootVectors_not_mem_rootSpace` (`Papers/arxiv_2107_08081/SplitOrthogonalPair.lean`).

### Repair & Downstream Results

Because $(E''_{ij})^{\mathsf{T}} = -E''_{ij}$, replacing the off-diagonal blocks $\pm E'_{ij}$ by $\mp E''_{ij}$ satisfies $C = B^{\mathsf{T}}$ (hence stays in $\mathfrak{so}(p, p)$) and gives exact basis vectors for the 1-dimensional root spaces $\mathfrak{g}_{\pm\lambda'_{ij}}$ for all $1 \le i < j \le p$:

$$V^+_{ij} = \begin{pmatrix} E''_{ij} & -E''_{ij} \\ E''_{ij} & -E''_{ij} \end{pmatrix} \in \mathfrak{g}_{\lambda'_{ij}}, \qquad V^-_{ij} = \begin{pmatrix} E''_{ij} & E''_{ij} \\ -E''_{ij} & -E''_{ij} \end{pmatrix} \in \mathfrak{g}_{-\lambda'_{ij}}$$

(`Papers.arxiv_2107_08081.splitRootVecPlusPos`, `Papers.arxiv_2107_08081.splitRootVecPlusNeg`). Note also that $\operatorname{proj}_{\mathfrak{p}}(V^-_{ij}) = \begin{pmatrix} 0 & E''_{ij} \\ -E''_{ij} & 0 \end{pmatrix}$, matching `main.tex:1308-1312` directly (`Papers.arxiv_2107_08081.splitOrth_pRootSpaces_eq`). Together with `Papers.arxiv_2107_08081.splitRootVecMinusPos` and `Papers.arxiv_2107_08081.splitRootVecMinusNeg`, every restricted root $\pm\lambda_{ij}, \pm\lambda'_{ij}$ ($1 \le i < j \le p$) has multiplicity $\mu = 1$ (matching `main.tex:1295`), and all downstream results in §2.6.3 and §2.9.3 hold as stated (`Papers.arxiv_2107_08081.splitOrth_rootSpaces_and_multiplicity`, `Papers.arxiv_2107_08081.splitOrth_roots_eq`, `Papers.arxiv_2107_08081.splitOrth_discriminant_eq_lieDiscr`, `Papers.arxiv_2107_08081.splitOrth_gradWedgeNormSq_eq_discriminant`).

---

### 2. §2.9.1 (`main.tex:1484`) & §2.9.4 (`main.tex:1562`, `arXiv:2107.08081v1`) — Sign of the Power-Sum Vandermonde Jacobian

### Statement in Source

For the normalized power-sum polynomials $p_k(x_1, \dots, x_n) = \frac{1}{k}(x_1^k + \cdots + x_n^k)$ ($1 \le k \le n$), `main.tex:1484` (and again `main.tex:1562`) writes the Jacobian determinant on the diagonal Cartan subspace as

$$J(p_1, \dots, p_n)(x_1, \dots, x_n) = \prod_{1 \le i < j \le n} (x_i - x_j).$$

### Discrepancy & Counterexample Theorem

Since $\frac{\partial p_i}{\partial x_j} = x_j^{i-1}$, the Jacobian matrix is the classical Vandermonde matrix $(x_j^{i-1})_{1 \le i, j \le n}$, whose determinant is

$$\det(x_j^{i-1})_{1 \le i, j \le n} = \prod_{1 \le i < j \le n} (x_j - x_i) = (-1)^{n(n-1)/2} \prod_{1 \le i < j \le n} (x_i - x_j).$$

When $n(n - 1)/2$ is odd (for instance $n = 2$, where $J(p_1, p_2)(x_1, x_2) = x_2 - x_1 = -(x_1 - x_2)$), this differs by a sign $-1$ from $+\prod_{i < j} (x_i - x_j)$:

- `Papers.arxiv_2107_08081.vandermonde_jacPoly_ne_literal_prod_fin_two` (`Papers/arxiv_2107_08081/HermitianMatrices.lean`).

### Repair & Downstream Results

We prove the exact signed Jacobian identity together with its square:

- `Papers.arxiv_2107_08081.eval_jacPoly_powerSumMvPoly` and `Papers.arxiv_2107_08081.eval_jacPoly_powerSumMvPoly_sq` (`Papers/arxiv_2107_08081/HermitianMatrices.lean`).

Because every discriminant identity in §§2.8–2.9 uses $J(x)^2 = \prod_{1 \le i < j \le n} (x_i - x_j)^2$, all downstream formulas (`Papers.arxiv_2107_08081.symm_powerSum_gradWedgeNormSq_eq_discriminant` in §2.9.1 and `Papers.arxiv_2107_08081.hermitianJacobian_sq_ne_discriminant` in §2.9.4) hold without modification for all $n$.

## Source & Attribution

- **Title**: *Discriminants et sommes de carrés*
- **Author(s)**: Mustapha Raïs
- **Copyright**: Copyright © 2021 Mustapha Raïs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.08081 (`arXiv:2107.08081`, version `arXiv:2107.08081v1`); arXiv math.RT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Language

- **Source Language**: The preprint `arXiv:2107.08081v1` (`main.tex`, compiled lines 1–1740) is written in **French**, with Ilyushechkin's theorem quoted in English in §1.6 (`main.tex:478-484`). All Lean 4 declarations and documentation are written in English inside `namespace Papers.arxiv_2107_08081` and exported via `Papers/arxiv_2107_08081.lean`.
- **Verification**: Every declaration in `Papers/arxiv_2107_08081/` compiles with `0` `sorry` and depends only on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization notes**: Two localized sign/formula discrepancies in compiled formulas of `main.tex` (§2.6.3 candidate root vectors for $\pm\lambda'_{ij}$ in $\mathfrak{so}(p, p)$ and §§2.9.1/2.9.4 Vandermonde Jacobian sign $(-1)^{n(n-1)/2}$) are documented in `## Formalization Notes`, each accompanied by a counterexample theorem on genuine carriers together with the amended theorem and all downstream results.
- **Open Questions in Source Prose**: Remarks noting open problems in the literature (§1.5 Remark (c) on determining all real Rudin triples $W_{\mathbb{R}}(k, n, p)$, §1.9 on the exact sum-of-squares length $l(D)$ for $n \ge 3$ beyond $l(D) \le \dim H(n, n)$, and §2.10 *Conclusion*) are narrative commentary rather than theorem claims; all surrounding mathematical statements and bounds ($l(D) \le \dim H(n, n)$ and $\dim H(3, 3) = 7$) are formalized.

## Module Map

| Module | Lines | Sections Covered |
| --- | ---: | --- |
| `Papers/arxiv_2107_08081/Ilyushechkin.lean` | 433 | §1.6 (`main.tex:464-511`): Ilyushechkin matrix $Z_*$, Cauchy–Binet identity, normal & real symmetric discriminant sums of squares |
| `Papers/arxiv_2107_08081/IlyushechkinSymm.lean` | 595 | §1.6 & §2.7 (`main.tex:512-526, 1325-1362`): orthonormal basis of $\mathrm{Sym}_n(\mathbb{R})$ and $\binom{n(n+1)/2}{n}$-squares refinement |
| `Papers/arxiv_2107_08081/SphereMonomials.lean` | 1,078 | §1.4 & §1.5 (`main.tex:307-402`): real quadratic forms, Motzkin's non-SOS polynomial, Alexander's proper map, and $L^2(\Sigma)$ sphere-monomial inner product |
| `Papers/arxiv_2107_08081/Rudin.lean` | 1,279 | §1.5 (`main.tex:340-396`): Rudin's complex class $W(k, n, p)$, multinomial sphere identities, and $U(n)$-irreducibility of $P_{\mathbb{C}}(k, n)$ |
| `Papers/arxiv_2107_08081/RudinReal.lean` | 914 | §1.5 Remarks (a)–(c) (`main.tex:403-462`): real Rudin class $W_{\mathbb{R}}(k, n, p)$, $SO(n)$ reproducing kernels, and $H(k, n)$ / $P(k, n)$ dimensions |
| `Papers/arxiv_2107_08081/HarmonicIrreducible.lean` | 980 | §1.5 Remark (b) & §1.9: $SO(n)$-irreducibility of the real harmonic space $H(d, n)$ for all $(n, d)$ |
| `Papers/arxiv_2107_08081/HilbertSchmidt.lean` | 827 | §2 (`main.tex:656-796`): exterior powers of inner product spaces, Hilbert–Schmidt inner product, and polynomial / $G$-covariant maps |
| `Papers/arxiv_2107_08081/Covariants.lean` | 807 | §2.2 (`main.tex:735-796`): Domokos's orbital alternating covariant $C_{\theta}$, $P_{\theta} = \|C_{\theta}\|^2$, and the $\mathfrak{so}(3)$ example |
| `Papers/arxiv_2107_08081/SymmetricPair.lean` | 801 | §1.3 & §§2.0–2.2 (`main.tex:266-306, 591-734`): symmetric Lie pairs $(\mathfrak{g}, \theta)$, $f(x), g(x)$, Proposition (`P_j` is SOS), Remark, and §2.1 |
| `Papers/arxiv_2107_08081/CommutingOperators.lean` | 566 | §§2.4–2.5: simultaneous orthogonal weight-space decomposition for commuting symmetric endomorphisms |
| `Papers/arxiv_2107_08081/RootSpaces.lean` | 1,261 | §§2.4–2.5 (`main.tex:1043-1170`): Cartan subspaces $\mathfrak{a}$, restricted root spaces, multiplicities, discriminant $D$, and regular locus |
| `Papers/arxiv_2107_08081/JacobianDiscriminant.lean` | 1,255 | §§2.7–2.9 (`main.tex:1363-1458`): gradient-wedge covariant $F(x)$, Gram determinant, Weyl reflection divisibility, and $S_2$ example |
| `Papers/arxiv_2107_08081/SymmetricMatrices.lean` | 1,493 | §§1.1–1.3, §1.8, §2.3.1, §2.6.1, & §2.9.1: pair $(\mathfrak{gl}(n, \mathbb{R}), \mathfrak{so}(n))$, Parlett formulas, and power-sum / elementary symmetric Gram determinants |
| `Papers/arxiv_2107_08081/LaxVanishing.lean` | 233 | §1.7 (`main.tex:527-550`): Lax's vanishing subspace $V$ and Lax's basis sum-of-squares theorem |
| `Papers/arxiv_2107_08081/DomokosSubspace.lean` | 1,487 | §1.9 (`main.tex:561-590`): SOS length $l(D)$, Domokos's $SO(n)$-submodule theorem, Krylov embedding $H(n, n) \hookrightarrow V$, and $\dim H(3, 3) = 7$ |
| `Papers/arxiv_2107_08081/HermitianMatrices.lean` | 1,136 | §2.3.2, §2.6.2, & §2.9.4 (`main.tex:851-899, 1197-1218, 1555-1572`): pair $(\mathfrak{gl}(n, \mathbb{C}), \mathfrak{u}(n))$ |
| `Papers/arxiv_2107_08081/OrthogonalPair.lean` | 812 | §2.3.3 (`main.tex:900-935`): pseudo-orthogonal Lie algebra $\mathfrak{so}(p, q)$ and Cartan subspace ($q \le p$) |
| `Papers/arxiv_2107_08081/LorentzPair.lean` | 771 | §2.3.3 & §2.9.2 (`main.tex:936-1042, 1495-1519`): Lorentzian pair $(\mathfrak{so}(p, 1), \mathfrak{so}(p))$ |
| `Papers/arxiv_2107_08081/SplitOrthogonalPair.lean` | 1,491 | §2.6.3 & §2.9.3 (`main.tex:1219-1324, 1520-1554`): split pair $(\mathfrak{so}(p, p), \mathfrak{so}(p) \times \mathfrak{so}(p))$ |

## 1:1 Correspondence with French Source Sections & Labels

All declarations below reside in `namespace Papers.arxiv_2107_08081`.

### Section 1 — *Introduction* (`main.tex:216-590`)

- **§1.1 — Discriminant of real symmetric matrices (`main.tex:217-236`)**:
  - Eigenvalue formula $D(X) = \prod_{i < j} (\lambda_i - \lambda_j)^2$ and $SO(n)$-invariant uniqueness: `Papers.arxiv_2107_08081.symm_discriminant_eq_charpoly_discr`, `Papers.arxiv_2107_08081.symm_unique_so_invariant_discriminant`.
- **§1.2 — Sylvester / Bezoutiant Gram determinant (`main.tex:237-265`)**:
  - Power-sum and characteristic-coefficient gradient-Gram determinant expressions for $D(X)$: `Papers.arxiv_2107_08081.symm_powerSum_gradWedgeNormSq_eq_discriminant`, `Papers.arxiv_2107_08081.symm_charpolyCoeff_det_gram_eq_discriminant`.
- **§1.3 — Parlett's first formula `(1.2)` and remarks (`main.tex:266-306`)**:
  - Commutator operators $f(X), g(X)$ on $\mathfrak{gl}(n, \mathbb{R}) = \mathfrak{k} \oplus \mathfrak{p}$ and $D(X) = P_{n(n-1)/2}(X) = Q_{n(n-1)/2}(X) = \det g(X)$: `Papers.arxiv_2107_08081.symm_discriminant_eq_polyP_eq_polyQ_eq_det_opG`.
- **§1.4 — Quadratic forms and Motzkin's non-SOS polynomial (`main.tex:307-339`)**:
  - Positive semidefinite real quadratic forms as sums of squares of linear forms: `Papers.arxiv_2107_08081.quadForm_eq_sum_sq_linear`.
  - Nonnegative real polynomial not expressible as a finite sum of squares (Motzkin's polynomial $M(x, y) = x^4 y^2 + x^2 y^4 + 1 - 3 x^2 y^2$, `main.tex:315-317`): `Papers.arxiv_2107_08081.motzkinPoly`, `Papers.arxiv_2107_08081.motzkinPoly_nonneg`, `Papers.arxiv_2107_08081.motzkinPoly_not_sum_of_squares`.
- **§1.5 — Alexander's example, Rudin's theorem, and Remarks (`Remarques`) `a.`, `b.`, `c.` (`main.tex:340-462`)**:
  - Alexander's proper polynomial map $(z_0, z_1) \mapsto (z_0^2, \sqrt{2} z_0 z_1, z_1^2)$ (`main.tex:345-352`): `Papers.arxiv_2107_08081.alexander_example`, `Papers.arxiv_2107_08081.alexanderMap`, `Papers.arxiv_2107_08081.norm_alexanderMap`, `Papers.arxiv_2107_08081.isProperMap_alexanderMap`.
  - $L^2(\Sigma)$ Hermitian inner product and orthonormal monomial basis $(c_\alpha z^\alpha)_{|\alpha|=k}$ of $P(k, n)$: `Papers.arxiv_2107_08081.sphereL2Inner`, `Papers.arxiv_2107_08081.sphereL2Inner_monomial`, `Papers.arxiv_2107_08081.monomialSphereNormConst`, `Papers.arxiv_2107_08081.isSphereOrthonormal_normalizedMonomials`.
  - Complex Rudin class $W(k, n, p)$, emptiness for $p \ne N = \binom{n+k-1}{k}$, characterization via $L^2(\Sigma)$ orthonormal bases, and $U(n)$-irreducibility of $P_{\mathbb{C}}(k, n)$: `Papers.arxiv_2107_08081.RudinClass`, `Papers.arxiv_2107_08081.rudin_card_eq`, `Papers.arxiv_2107_08081.rudin_empty_of_ne`, `Papers.arxiv_2107_08081.mem_rudinClass_iff_orthonormal`, `Papers.arxiv_2107_08081.rudinClass_nonempty_of_eq`, `Papers.arxiv_2107_08081.unitary_irreducible_homogeneousSubmodule`.
  - Complex and real multinomial sphere identities $\frac{1}{N}\sum_{|\alpha|=k} c_\alpha^2 |z^\alpha|^2 = (\sum_i |z_i|^2)^k$ and $\frac{1}{N}\sum_{|\alpha|=k} c_\alpha^2 (x^\alpha)^2 = (x_1^2 + \cdots + x_n^2)^k$ (`main.tex:393-402`): `Papers.arxiv_2107_08081.norm_sq_sum_pow_eq_sum_monomial`, `Papers.arxiv_2107_08081.real_norm_sq_sum_pow_eq_sum_monomial`.
  - *Remarque a.* (`W_ℝ(k, n, p) ≠ ∅ → W_ℝ(k + 2, n, p) ≠ ∅`): `Papers.arxiv_2107_08081.realRudinClass_add_two_nonempty`.
  - *Remarque b.* (reproducing kernel $\mathcal{K}$ of an $SO(n)$-submodule $V \subseteq P_{\mathbb{R}}(k, n)$, harmonic polynomials $H(k, n)$, dimension formulas, and $SO(n)$-irreducibility): `Papers.arxiv_2107_08081.remark_b_reproducingKernel_and_realRudinClass`, `Papers.arxiv_2107_08081.realRudinClass_harmonic_nonempty`, `Papers.arxiv_2107_08081.finrank_harmonicSubmodule_mul_factorial`, `Papers.arxiv_2107_08081.finrank_homogeneousSubmodule_mul_factorial`, `Papers.arxiv_2107_08081.harmonicInHomogeneous_isIrreducible_so`.
  - *Remarque c.* (binary odd/even powers $(x_1^2 + x_2^2)^{2m+1}$ as 2 squares and $(x_1^2 + x_2^2)^{2m}$ as 1 square): `Papers.arxiv_2107_08081.realRudinClass_fin_two_odd_nonempty`, `Papers.arxiv_2107_08081.realRudinClass_fin_two_even_nonempty`.
- **§1.6 — Ilyushechkin's `Theorem` (`theo-1`) and symmetric refinement (`main.tex:464-526`)**:
  - $|D(Z)| = \sum |D(i_1, \dots, i_n; j_1, \dots, j_n)|^2$ for complex normal matrices $Z$, real specialization $D(X) = \sum (\text{minor})^2$, and refined $\binom{n(n+1)/2}{n}$-squares identity for real symmetric matrices: `Papers.arxiv_2107_08081.norm_discr_charpoly_eq_sum_norm_sq_ilyushechkinMinor`, `Papers.arxiv_2107_08081.discr_charpoly_eq_sum_sq_ilyushechkinMinor`, `Papers.arxiv_2107_08081.discr_charpoly_eq_sum_sq_symmIlyushechkinMinor`.
- **§1.7 — Lax's vanishing subspace $V$ and Lax's theorem (`main.tex:527-550`)**:
  - Non-triviality $V \ne 0$ and basis linear-combination sum-of-squares representation of $D(X)$: `Papers.arxiv_2107_08081.symmDiscriminantVanishingSubmodule`, `Papers.arxiv_2107_08081.symmDiscriminantVanishingSubmodule_ne_bot`, `Papers.arxiv_2107_08081.lax_discriminant_sum_sq_linear_combinations`.
- **§1.8 — Parlett's second formula (`main.tex:551-560`)**:
  - $D(X) = \det g(X)$ on $\mathfrak{k} = \mathfrak{so}(n)$: `Papers.arxiv_2107_08081.symm_discriminant_eq_polyP_eq_polyQ_eq_det_opG`.
- **§1.9 — Domokos's theorem on $l(D)$ and $H(n, n)$ (`main.tex:561-590`)**:
  - Minimum sum-of-squares length $l(D)$, general $SO(n)$-submodule bound $l(D) \le \dim W$, $SO(n)$-equivariant Krylov embedding $H(n, n) \hookrightarrow V$, universal bound $l(D) \le \dim H(n, n)$, and $\dim H(3, 3) = 7$: `Papers.arxiv_2107_08081.symmDiscriminantSosLength`, `Papers.arxiv_2107_08081.domokos_sos_and_length_le_of_so_invariant_submodule`, `Papers.arxiv_2107_08081.exists_so_invariant_submodule_equiv_harmonic`, `Papers.arxiv_2107_08081.symmDiscriminantSosLength_le_finrank_harmonic`, `Papers.arxiv_2107_08081.finrank_harmonicSubmodule_three_three`.

### Section 2 — *Ma contribution* (`main.tex:591-1589`)

- **§2.0 — Symmetric Lie pairs, `Proposition`, and `Remarque` (`main.tex:591-710`)**:
  - Symmetric Lie pair $(\mathfrak{g}, \theta)$, operators $A(x), B(x), f(x), g(x)$, characteristic relation $t^s \det(t I_{\mathfrak{p}} - f(x)) = t^r \det(t I_{\mathfrak{k}} - g(x))$ ($r = \dim \mathfrak{p}$, $s = \dim \mathfrak{k}$), and `P_j = Q_j`: `Papers.arxiv_2107_08081.SymmetricLiePair`, `Papers.arxiv_2107_08081.SymmetricLiePair.X_pow_mul_charpoly_opF_eq`, `Papers.arxiv_2107_08081.SymmetricLiePair.polyP_eq_polyQ`.
  - *Proposition* (`main.tex:653-655`, each $P_j$ is a sum of squares) and *Remarque* (`main.tex:701-709`, $\binom{r}{k} \times \binom{s}{k}$ minor count via $B(x)$): `Papers.arxiv_2107_08081.SymmetricLiePair.polyP_eq_sum_sq_minors`, `Papers.arxiv_2107_08081.SymmetricLiePair.exists_sum_sq_homogeneous_mvPolynomial_polyP`, `Papers.arxiv_2107_08081.SymmetricLiePair.polyP_eq_hilbertSchmidtNormSq_mapB`.
- **§2.1 — *Un complément* (`main.tex:711-734`)**:
  - Common vanishing $P_k(x) = 0 \iff \operatorname{rg} f(x) < k \iff \operatorname{rg} B(x) < k$: `Papers.arxiv_2107_08081.SymmetricLiePair.polyP_eq_zero_iff_finrank_range_opF_lt`, `Papers.arxiv_2107_08081.SymmetricLiePair.polyP_eq_zero_iff_finrank_range_mapB_lt`.
- **§2.2 — *Covariants et sommes de carrés* (`main.tex:735-796`)**:
  - Domokos's alternating orbital covariant $C_{\theta}(x) = \bigwedge^k L_{\theta}(x)$, invariant $P_{\theta}(x) = \|C_{\theta}(x)\|^2$, connection $P_k(x) = P_{\theta}(x)$ for symmetric pairs, and the worked example $\mathfrak{g} = \mathfrak{so}(3)$ ($P_{\theta}(x) = \|x\|^4$ as 3 squares): `Papers.arxiv_2107_08081.domokosCovariant`, `Papers.arxiv_2107_08081.domokosPoly`, `Papers.arxiv_2107_08081.domokosPoly_eq_sum_sq_minors`, `Papers.arxiv_2107_08081.SymmetricLiePair.polyP_eq_domokosPoly`, `Papers.arxiv_2107_08081.domokosPoly_so3_two_eq`, `Papers.arxiv_2107_08081.domokosPoly_so3_two_eq_norm_pow_four`.
- **§2.3 — *Des exemples* (`main.tex:797-1042`)**:
  - *§2.3.1 La paire $(\mathfrak{gl}(n, \mathbb{R}), \mathfrak{so}(n))$* (`main.tex:806-850`): `Papers.arxiv_2107_08081.glRealPair`, `Papers.arxiv_2107_08081.symm_charpoly_and_discriminant_diag`, `Papers.arxiv_2107_08081.symm_charpoly_opF_and_opG_conj`.
  - *§2.3.2 La paire $(\mathfrak{gl}(n, \mathbb{C}), \mathfrak{u}(n))$* (`main.tex:851-899`): `Papers.arxiv_2107_08081.glComplexPair`, `Papers.arxiv_2107_08081.glComplex_charpoly_opG_eq_charpoly_opF`, `Papers.arxiv_2107_08081.hermitianCharpoly_opF_and_opG`.
  - *§2.3.3 Les paires $(\mathfrak{so}(p, q), \mathfrak{so}(p) \times \mathfrak{so}(q))$* (`main.tex:900-1042`): `Papers.arxiv_2107_08081.soPQPair`, `Papers.arxiv_2107_08081.isCartanSubspace_soPQCartan`, `Papers.arxiv_2107_08081.lorentz_charpoly_opF`, `Papers.arxiv_2107_08081.lorentz_charpoly_opG`, `Papers.arxiv_2107_08081.lorentz_charpoly_ad`.
- **§2.4 & §2.5 — *Les espaces symétriques de rang maximal* & *Cas général* (`main.tex:1043-1170`)**:
  - Cartan subspaces $\mathfrak{a} \subseteq \mathfrak{p}$, restricted root spaces $\mathfrak{g}^{\alpha}, \mathfrak{p}^{\alpha}, \mathfrak{k}^{\alpha}$, multiplicities $m_{\alpha} = \dim \mathfrak{p}^{\alpha} = \dim \mathfrak{k}^{\alpha}$, characteristic polynomials of $\operatorname{ad} x$, $f(x)$, $g(x)$, discriminant $D(x) = P_{r-l}(x)$, regular elements, and maximal-rank criterion $\mathfrak{z}_{\mathfrak{k}}(\mathfrak{a}) = 0 \iff D = \det g$: `Papers.arxiv_2107_08081.SymmetricLiePair.finrank_pRootSpace_and_kRootSpace_eq_multiplicity`, `Papers.arxiv_2107_08081.SymmetricLiePair.charpoly_ad_eq`, `Papers.arxiv_2107_08081.SymmetricLiePair.charpoly_opF_eq`, `Papers.arxiv_2107_08081.SymmetricLiePair.charpoly_opG_eq`, `Papers.arxiv_2107_08081.SymmetricLiePair.discriminant_eq_prod_roots`, `Papers.arxiv_2107_08081.SymmetricLiePair.centralizerK_eq_bot_iff_exists_det_opG_ne_zero`, `Papers.arxiv_2107_08081.SymmetricLiePair.discriminant_eq_det_opG_of_centralizerK_eq_bot`.
- **§2.6 — *Exemples* (`main.tex:1171-1324`)**:
  - Root systems and centralizers for $(\mathfrak{gl}(n, \mathbb{R}), \mathfrak{so}(n))$, $(\mathfrak{gl}(n, \mathbb{C}), \mathfrak{u}(n))$, $(\mathfrak{so}(p, 1), \mathfrak{so}(p))$, and $(\mathfrak{so}(p, p), \mathfrak{so}(p) \times \mathfrak{so}(p))$: `Papers.arxiv_2107_08081.symmCentralizerK_eq_bot`, `Papers.arxiv_2107_08081.hermitianCentralizerK_ne_bot`, `Papers.arxiv_2107_08081.soPQCentralizerK_eq_bot_iff`, `Papers.arxiv_2107_08081.lorentz_rootSpaces_and_multiplicity`, `Papers.arxiv_2107_08081.splitOrth_rootSpaces_and_multiplicity`, `Papers.arxiv_2107_08081.splitOrth_discriminant_eq_lieDiscr`.
- **§2.7 & §2.8 — *L'héritage d'Ilyushechkin* & *Compléments* (`main.tex:1325-1458`)**:
  - Gradient-wedge covariant $F(x) = dp_1(x) \wedge \cdots \wedge dp_l(x)$, Gram determinant $\|F(x)\|^2 = \det(\langle dp_i(x), dp_j(x)\rangle)$, Cartan restriction $J(x) = \operatorname{Jac}(q_1, \dots, q_l)(x)$, Weyl semi-invariance and reflection divisibility, reflection-group order / reflection-count formulas, and the $S_2$ example: `Papers.arxiv_2107_08081.gradWedge`, `Papers.arxiv_2107_08081.gradWedgeNormSq_eq_det_gradGramMatrix`, `Papers.arxiv_2107_08081.gradWedgeNormSq_restrict_eq_of_mem`, `Papers.arxiv_2107_08081.prod_linearFormPoly_dvd_jacPoly`, `Papers.arxiv_2107_08081.exists_const_mul_prod_of_card_eq_deg`, `Papers.arxiv_2107_08081.weylGroup_card_eq_prod_degrees`, `Papers.arxiv_2107_08081.weylGroup_card_reflections_eq_sum_degrees_sub_one`, `Papers.arxiv_2107_08081.s2_gradWedgeNormSq_eq`.
- **§2.9 — *Exemples* (`main.tex:1459-1572`)**:
  - *§2.9.1 $(\mathfrak{gl}(n, \mathbb{R}), \mathfrak{so}(n))$* (`\|F(X)\|^2 = D(X)`): `Papers.arxiv_2107_08081.symm_powerSum_gradWedgeNormSq_eq_discriminant`.
  - *§2.9.2 $(\mathfrak{so}(p, 1), \mathfrak{so}(p))$* (`\|dp_1(X)\|^2 = \|u\|^2 \ne \|u\|^{2(p-1)} = D(X)` for $p \ge 3$): `Papers.arxiv_2107_08081.lorentz_gradNormSq_eq`, `Papers.arxiv_2107_08081.lorentz_gradNormSq_ne_discriminant`.
  - *§2.9.3 $(\mathfrak{so}(p, p), \mathfrak{so}(p) \times \mathfrak{so}(p))$* (`\|F(X)\|^2 = D(X)` via modified trace-power invariants): `Papers.arxiv_2107_08081.splitOrth_gradWedgeNormSq_eq_discriminant`.
  - *§2.9.4 $(\mathfrak{gl}(n, \mathbb{C}), \mathfrak{u}(n))$* ($J(x)^2 = \prod_{i < j} (x_i - x_j)^2 \ne \prod_{i < j} (x_i - x_j)^4 = D(x)$ for $n \ge 2$): `Papers.arxiv_2107_08081.hermitianJacobian_sq_ne_discriminant`.
