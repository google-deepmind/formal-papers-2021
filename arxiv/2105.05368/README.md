# Normalized Laplacian Spectra of Central Vertex Join and Central Edge Join of Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jahfar T K and Chithra A V**, *"Normalized Laplacian spectra of central vertex join and central edge join of graphs"* (`arXiv:2105.05368v1`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing **Jahfar T K and Chithra A V**, *"Normalized Laplacian spectra of central vertex join and central edge join of graphs"*, `arXiv:2105.05368v1` (`normalisedcentralfinal.tex`). Each item below cites the compiled `.tex` location in `arXiv:2105.05368v1`, explains the algebraic discrepancy, gives a Lean counterexample on connected regular graphs satisfying all standing assumptions of the paper, and links the amended theorem proved under standard Lean axioms.

---

### 1. Sign in the Hoffman-Polynomial Product of Theorem 3.1

- **Source location (`arXiv:2105.05368v1`)**: `normalisedcentralfinal.tex`, Section 3, Theorem 3.1, line 170 (cf. proof conclusion on line 199 and Corollary 3.2 on lines 207–208).
- **Note**: Line 170 states
  $$f(\mathcal{L}(C(G)), x) = (x - 1)^{m - n} \prod_{i=1}^{n} \left((x - 1)\Big((x - 1) - \frac{P(\lambda_i) - 1 - \lambda_i}{n - 1}\Big) - \frac{\lambda_i + r}{2(n - 1)}\right),$$
  with a minus sign before $\frac{P(\lambda_i) - 1 - \lambda_i}{n - 1}$. In the proof (line 199) and in Corollary 3.2 (lines 207–208), the diagonal block $(x - 1) I_n + \frac{J_n - I_n - A(G)}{n - 1}$ has a plus sign, giving $(x - 1) + \frac{P(\lambda_i) - 1 - \lambda_i}{n - 1}$. In addition, rewriting $J_n = P(A(G))$ via Lemma 2.2 requires $G$ to be connected (whereas separating the $\lambda_1 = r$ factor from $i = 2, \dots, n$, as in Corollary 3.2, holds for all $r$-regular graphs on $n \ge 2$ vertices without connectedness).
- **Lean counterexample**: `Papers.arxiv_2105_05368.not_charpoly_centralGraph_printed_minus_completeBipartite_three` and `Papers.arxiv_2105_05368.not_charpoly_centralGraph_hoffman_printed_sign_completeBipartite_three` (`Papers/arxiv_2105_05368/CentralSpectrum.lean`) verify on the connected $3$-regular graph $G = K_{3,3}$ ($n = 6, m = 9$) that $\det(-\mathcal{L}(C(K_{3,3}))) = 0$ at $x = 0$, whereas the printed product on line 170 evaluates to a nonzero value at $x = 0$.
- **Amended Lean theorems**: `Papers.arxiv_2105_05368.charpoly_normLapMatrix_centralGraph_hoffman` (for connected $r$-regular $G$) and `Papers.arxiv_2105_05368.mul_charpoly_normLapMatrix_centralGraph` / `Papers.arxiv_2105_05368.charpoly_normLapMatrix_centralGraph` (for all $r$-regular $G$ on $n \ge 2$ vertices) in `Papers/arxiv_2105_05368/CentralSpectrum.lean`.

---

### 2. Constant-Term Sign and Multiplicity Phrasing in Example 3.1 ($C(K_{p,p})$)

- **Source location (`arXiv:2105.05368v1`)**: `normalisedcentralfinal.tex`, Section 3, Example 3.1, line 212 (cf. $p = 3$ specialization on line 213).
- **Note**: For $G = K_{p,p}$ ($n = 2p$, $r = p$, $m = p^2$), line 212 lists the roots of
  $$(4p - 2)x^2 - (8p - 2)x - 3p = 0$$
  among the normalized Laplacian eigenvalues of $C(K_{p,p})$. Clearing denominators in the Corollary 3.2 quadratic $(x - 1)\big((x - 1) - \frac{1}{2p - 1}\big) - \frac{p}{2(2p - 1)} = 0$ at the multiplicity-$(2p - 2)$ eigenvalue $\lambda_i = 0$ yields constant term $+3p$, i.e. $(4p - 2)x^2 - (8p - 2)x + 3p = 0$ — matching the $p = 3$ specialization $10x^2 - 22x + 9 = 0$ printed on line 213. Furthermore, the quadratic $(2p - 1)x^2 + (1 - 3p)x + p = 0$ corresponds to the single anti-regular eigenvalue $\lambda_{2p} = -p$ (multiplicity $1$, contributing $2$ eigenvalues rather than $2p - 2$), while $(4p - 2)x^2 - (8p - 2)x + 3p = 0$ occurs $2p - 2$ times (contributing $4p - 4$ eigenvalues), so total eigenvalue count is $1 + 1 + (p^2 - 2p) + 2 + (4p - 4) = p^2 + 2p = |V(C(K_{p,p}))|$.
- **Lean counterexample**: `Papers.arxiv_2105_05368.exists_neg_root_printed_quadratic_centralGraph_completeBipartite` and `Papers.arxiv_2105_05368.exists_neg_root_printed_quadratic_centralGraph_completeBipartite_three` (`Papers/arxiv_2105_05368/CentralSpectrum.lean`) prove that for every $p \ge 1$ (and in particular $p = 3$, $G = K_{3,3}$), $(4p - 2)x^2 - (8p - 2)x - 3p$ has a strictly negative real root $x < 0$, which cannot belong to the spectrum of the positive semidefinite matrix $\mathcal{L}(C(K_{p,p}))$.
- **Amended Lean theorems**: `Papers.arxiv_2105_05368.charpoly_normLapMatrix_centralGraph_completeBipartite`, `Papers.arxiv_2105_05368.roots_charpoly_normLapMatrix_centralGraph_completeBipartite`, `Papers.arxiv_2105_05368.charpoly_normLapMatrix_centralGraph_completeBipartite_three`, and `Papers.arxiv_2105_05368.roots_charpoly_normLapMatrix_centralGraph_completeBipartite_three` in `Papers/arxiv_2105_05368/CentralSpectrum.lean`.

---

### 3. Reduced-Quadratic Vieta Term and Outer Parentheses in Theorem 5.3 and $Kf^*(G_1 \dot{\vee} G_2)$

- **Source location (`arXiv:2105.05368v1`)**: `normalisedcentralfinal.tex`, Section 5, Theorem 5.3 (line 569) and companion $Kf^*(G_1 \dot{\vee} G_2)$ display (lines 578–579).
- **Note**:
  1. In Theorem 5.3 (line 569), the contribution to $K(G_1 \dot{\vee} G_2)$ from the two nonzero roots of the cubic factor in Corollary 4.2(3) (lines 340–341) is printed as
     $$\frac{n_1(2n_1 + 3n_2 + r_1 + r_2) + 2n_2 r_2 - 2n_1 - r_2 - r_1 r_2}{n_1(n_1 + 2n_2 - 2) + n_2 r_2}.$$
     Dividing the cubic factor by $x$ yields the monic reduced quadratic `centralVertexJoinReducedQuad`, whose linear and constant coefficients give sum-over-product of reciprocals
     $$\frac{n_1(2n_1 + 3n_2 + r_1 + r_2) + 2n_2 r_2 - 2n_1 - r_2 + r_1 r_2}{n_1(n_1 + 2n_2 + r_1 - 1) + n_2 r_2}$$
     (with $+ r_1 r_2$ in the numerator rather than $- r_1 r_2$, and $n_1(n_1 + 2n_2 + r_1 - 1) + n_2 r_2$ in the denominator rather than $n_1(n_1 + 2n_2 - 2) + n_2 r_2$).
  2. In the companion formula for $Kf^*(G_1 \dot{\vee} G_2)$ (lines 578–579), outer parentheses around the $2|E(G_1 \dot{\vee} G_2)|$ prefactor $2m_1 + 2m_2 + 2n_1 n_2 + n_1(n_1 - 1)$ are omitted before the bracketed expression for $K(G_1 \dot{\vee} G_2)$.
- **Lean counterexample**: `Papers.arxiv_2105_05368.not_kemenyConstant_centralVertexJoin_printed` and `Papers.arxiv_2105_05368.not_degreeKirchhoffIndex_centralVertexJoin_printed` (`Papers/arxiv_2105_05368/KemenyKirchhoff.lean`) verify on the connected regular graphs $G_1 = K_4$ ($n_1 = 4, m_1 = 6, r_1 = 3$) and $G_2 = K_3$ ($n_2 = 3, m_2 = 3, r_2 = 2$) that $K(K_4 \dot{\vee} K_3) = 3998 / 315 \ne 8728 / 665$ and $Kf^*(K_4 \dot{\vee} K_3) = 23988 / 35$ (differing from both $471312 / 665$ with outer parentheses and $132666 / 665$ without).
- **Amended Lean theorems**: `Papers.arxiv_2105_05368.kemenyConstant_centralVertexJoin` and `Papers.arxiv_2105_05368.degreeKirchhoffIndex_centralVertexJoin` in `Papers/arxiv_2105_05368/KemenyKirchhoff.lean`.

---

### 4. Quartic/Quadratic Vieta Terms, Line-Break Operator, and Edge-Count Prefactor in Theorem 5.4 and $Kf^*(G_1 \veebar G_2)$

- **Source location (`arXiv:2105.05368v1`)**: `normalisedcentralfinal.tex`, Section 5, Theorem 5.4 (lines 586–587) and companion $Kf^*(G_1 \veebar G_2)$ display (lines 595–596).
- **Note**:
  1. Across the line break between lines 586 and 587 (and lines 595–596), the `+` sign separating the two rational terms from the quartic factor is omitted (and line 587 omits a closing `)` before the fraction bar, which appears on line 595).
  2. Factoring the quartic in Corollary 4.4(3) (lines 486–487) as $(x - 1) \cdot x \cdot Q_{\mathrm{red}}(x)$ (`centralEdgeJoinQuartic_eq_mul_centralEdgeJoinCubic` and `centralEdgeJoinCubic_eq_X_mul_centralEdgeJoinReducedQuad`), the reciprocal sum $1 + (x_1^{-1} + x_2^{-1})$ of its three nonzero roots has denominator
     $$m_1(2n_2^2 r_1 + 2n_1 n_2 + 6n_2 r_1 + 4n_1 - 2n_2 + 4r_1 - 4) + 2n_2 r_1 r_2 + n_2^2 r_1 r_2,$$
     whereas lines 586–587 and 595–596 print $m_1(2n_2^2 r_1 + 2n_1 n_2 + 6n_2 r_1 + 4n_1 + 2n_2) + 2n_2 r_1 + n_2^2 r_1 r_2$.
  3. Expanding the quadratic in Corollary 4.4(4) (line 487) at $x = 0$ gives constant term $\frac{n_1 n_2 + n_2 r_1 + 2n_1 - n_2 r_1 \tilde{\mu}_i(G_1) - r_1 \tilde{\mu}_i(G_1)}{(n_1 - 1)(n_2 + 2)}$, so the denominator of the $G_1$-eigenvalue sum in $K(G_1 \veebar G_2)$ has $- r_1 \tilde{\mu}_i(G_1)$ rather than the printed $- 3 r_1 \tilde{\mu}_i(G_1)$.
  4. In the companion formula for $Kf^*(G_1 \veebar G_2)$ (lines 595–596), Definition 2.3 (line 163) gives $|E(G_1 \veebar G_2)| = m_1 + m_2 + m_1 n_2 + \frac{n_1(n_1 - 1)}{2}$, so $2|E(G_1 \veebar G_2)| = 2m_1 + 2m_2 + 2m_1 n_2 + n_1(n_1 - 1)$ (enclosed in outer parentheses multiplying $K(G_1 \veebar G_2)$), whereas line 595 prints $2m_1 + 2m_2 + 2m_1 m_2 + n_1(n_1 - 1)$ without outer parentheses.
- **Lean counterexamples**:
  - `Papers.arxiv_2105_05368.not_kemenyConstant_centralEdgeJoin_printed` (`Papers/arxiv_2105_05368/KemenyKirchhoff.lean`) proves on $G_1 = K_4$ and $G_2 = K_3$ that $K(K_4 \veebar K_3) = 1447 / 117$, differing from lines 586–587 both with `+` inserted at the line break ($17501 / 747$) and with literal juxtaposition multiplication.
  - `Papers.arxiv_2105_05368.not_degreeKirchhoffIndex_centralEdgeJoin_printed` (`Papers/arxiv_2105_05368/KemenyKirchhoff.lean`) proves on $G_1 = K_4$ and $G_2 = K_4$ ($n_2 = 4 \ne 6 = m_2$) that $2|E(K_4 \veebar K_4)| = 84 \ne 108 = 2m_1 + 2m_2 + 2m_1 m_2 + n_1(n_1 - 1)$ and $Kf^*(K_4 \veebar K_4) = 5529 / 5$, differing from all four parenthesization/line-break readings of lines 595–596.
- **Amended Lean theorems**: `Papers.arxiv_2105_05368.kemenyConstant_centralEdgeJoin` and `Papers.arxiv_2105_05368.degreeKirchhoffIndex_centralEdgeJoin` in `Papers/arxiv_2105_05368/KemenyKirchhoff.lean` (note also the connectivity guard `0 < r₁` documented in Note 10 below).

---

### 5. Positive-Degree Guard in Definition 2.1 ($\chi_{\mathcal{L}(G)}(x, \alpha)$)

- **Source location (`arXiv:2105.05368v1`)**: `normalisedcentralfinal.tex`, Section 2, Definition 2.1, lines 135–140.
- **Note**: Line 139 states that for an $r$-regular graph $G$ of order $n$, $\chi_{\mathcal{L}(G)}(x, \alpha) = \frac{n}{x + \alpha - 1}$. When $r = 0$ ($G = \perp$, the edgeless graph), $\mathcal{L}(G) = 0$, so $\mathcal{L}(G) \circ (\alpha J_n + (1 - \alpha) I_n) = 0$ and $\chi_{\mathcal{L}(G)}(x, \alpha) = \frac{n}{x}$, which differs from $\frac{n}{x + \alpha - 1}$ whenever $\alpha \ne 1$.
- **Lean formalization**: `Papers.arxiv_2105_05368.genMatrixCoronal_normLapMatrix` (`Papers/arxiv_2105_05368/MatrixCoronal.lean`) adds the positive-degree hypothesis `hr : 0 < r` alongside the explicit invertibility guard `IsUnit (x • 1 - G.normLapMatrix ⊙ (α • allOnesMatrix n + (1 - α) • 1))` (reflecting "(if exists)" on line 136).

---

### 6. Nonsingularity Guard $c - n d \ne 0$ in Lemma 2.6

- **Source location (`arXiv:2105.05368v1`)**: `normalisedcentralfinal.tex`, Section 2, Lemma 2.6, lines 156–158.
- **Note**: Line 157 states $(c I_n - d J_n)^{-1} = \frac{1}{c} I_n + \frac{d}{c(c - nd)} J_n$ assuming only $c, d > 0$, omitting the nonsingularity condition $c - n d \ne 0$ (for example, $n = 2, c = 2, d = 1$ gives the singular matrix $2 I_2 - J_2$ with determinant $0$).
- **Lean formalization**: `Papers.arxiv_2105_05368.isUnit_smul_one_sub_smul_allOnesMatrix` and `Papers.arxiv_2105_05368.inv_smul_one_sub_smul_allOnesMatrix` (`Papers/arxiv_2105_05368/MatrixCoronal.lean`) generalize $c, d > 0$ to `c ≠ 0` and add the explicit guard `c - (Fintype.card n : ℝ) * d ≠ 0`.

---

### 7. Extraneous $I_{n_2}$, Nonemptiness, and $0 < r_2$ Remark in Theorem 4.1

- **Source location (`arXiv:2105.05368v1`)**: `normalisedcentralfinal.tex`, Section 4, Theorem 4.1, lines 217–224 (and proof lines 260–263).
- **Note**: Line 220 prints an extraneous matrix symbol $I_{n_2}$ inside the scalar product $\prod_{i=2}^{n_2} \big((x - \frac{n_1}{r_2 + n_1}) I_{n_2} - \frac{r_2}{r_2 + n_1}\tilde{\mu}_i(G_2)\big)$ (whereas Corollary 4.2, line 339, writes the scalar factor $(x - \frac{n_1}{r_2 + n_1}) - \frac{r_2}{r_2 + n_1}\tilde{\mu}_i(G_2)$ without $I_{n_2}$). Moreover, the statement requires nonempty vertex sets (`[Nonempty V₁] [Nonempty V₂]`) and `n₁ ≤ m₁` (or `2 ≤ r₁`) for the $(x - 1)^{m_1 - n_1}$ exponent not to truncate in `ℕ`. Note also that the Hadamard identity $\mathcal{L}(G_2) \circ B = I_{n_2} - (n_1 + r_2)^{-1} A(G_2)$ in the proof (lines 260–263) requires $0 < r_2$ (when $r_2 = 0$, $\mathcal{L}(G_2) = 0$); the Lean proof establishes the block identity directly via $A(G_2) = r_2 I_{n_2} - r_2 \mathcal{L}(G_2)$ for all $r_2 \ge 0$ (and separately proves the Hadamard identity under `0 < r₂` in `normLapMatrix_hadamard_centralVertexJoin`).
- **Lean formalization**: `Papers.arxiv_2105_05368.charpoly_normLapMatrix_centralVertexJoin_mul_pow`, `Papers.arxiv_2105_05368.charpoly_normLapMatrix_centralVertexJoin`, and `Papers.arxiv_2105_05368.charpoly_normLapMatrix_centralVertexJoin_of_two_le` (`Papers/arxiv_2105_05368/VertexJoinSpectrum.lean`).

---

### 8. Extraneous $I_{n_2}$, Order/Size Guards, and Cubic vs. Quartic Split in Theorem 4.3 & Corollary 4.4

- **Source location (`arXiv:2105.05368v1`)**: `normalisedcentralfinal.tex`, Section 4, Theorem 4.3 (lines 351–359) and Corollary 4.4 (lines 481–489).
- **Note**: Line 355 prints the same extraneous $I_{n_2}$ inside the scalar product $\prod_{i=2}^{n_2} \big((x - \frac{m_1}{r_2 + m_1}) I_{n_2} - \frac{r_2}{r_2 + m_1}\tilde{\mu}_i(G_2)\big)$ (absent in Corollary 4.4, line 484). In addition, the $(x - 1)^{m_1 - n_1 - 1}$ factor requires $n_1 + 1 \le m_1$: when $m_1 = n_1$ (for example, when $G_1$ is $2$-regular), the quartic factor splits as $(x - 1) \cdot \mathrm{cubic}$ so the extra $(x - 1)$ factor is absorbed into $(x - 1)^{m_1 - n_1}$. The theorem also requires `2 ≤ n₁`, nonempty $V_2$, and `0 < r₂ + m₁` in the cleared-power identity.
- **Lean formalization**: `Papers.arxiv_2105_05368.charpoly_normLapMatrix_centralEdgeJoin_mul_pow`, `Papers.arxiv_2105_05368.charpoly_normLapMatrix_centralEdgeJoin`, `Papers.arxiv_2105_05368.charpoly_normLapMatrix_centralEdgeJoin_of_le`, `Papers.arxiv_2105_05368.roots_charpoly_normLapMatrix_centralEdgeJoin`, and `Papers.arxiv_2105_05368.roots_charpoly_normLapMatrix_centralEdgeJoin_of_le` (`Papers/arxiv_2105_05368/EdgeJoinSpectrum.lean`).

---

### 9. Regularity Counterexamples and Degree/Order/Connectedness Guards in Theorem 5.1

- **Source location (`arXiv:2105.05368v1`)**: `normalisedcentralfinal.tex`, Section 5, Theorem 5.1, lines 496–501.
- **Note**: Line 497 claims unconditionally that $G_1 \dot{\vee} H_1$, $G_2 \dot{\vee} H_2$ and $G_1 \veebar H_1$, $G_2 \veebar H_2$ are non-regular for all $\mathcal{L}$-cospectral regular graphs $(G_1, G_2)$ and $(H_1, H_2)$. This fails in small edge cases: $K_2 \dot{\vee} K_1 \simeq C_4$ is $2$-regular (`isRegularOfDegree_centralVertexJoin_top_fin_two_bot_fin_one` in `Papers/arxiv_2105_05368/GraphOperations.lean`), $2K_1 \dot{\vee} K_2$ is $2$-regular, and $3K_2 \veebar K_3$ ($n_1 = 6, r_1 = 1, m_1 = 3, n_2 = 3, r_2 = 2$) is $5$-regular.
- **Lean formalization**: `Papers.arxiv_2105_05368.areNormLapCospectral_and_not_regular_centralVertexJoin` adds `[Nonempty V₁]`, `1 ≤ r₁`, and `2 ≤ Fintype.card W₁`; `Papers.arxiv_2105_05368.areNormLapCospectral_and_not_regular_centralEdgeJoin` adds `[Nonempty V₁]`, `[Nonempty W₁]`, and `2 ≤ r₁` (with `areNormLapCospectral_and_not_regular_centralEdgeJoin_of_connected` covering `1 ≤ r₁` when `G₁, G₂` are connected) in `Papers/arxiv_2105_05368/Cospectrality.lean`.

---

### 10. Positive-Degree Connectivity Guard $0 < r_1$ in Theorem 5.4

- **Source location (`arXiv:2105.05368v1`)**: `normalisedcentralfinal.tex`, Section 5, Theorem 5.4, lines 584–596.
- **Note**: Beyond the algebraic and typographic discrepancies documented in Note 4, when $r_1 = 0$ ($G_1 = \perp$, $m_1 = 0$), no subdivision vertices exist to connect $C(\perp) = K_{n_1}$ to $G_2$, so $G_1 \veebar G_2$ is disconnected and Kemeny's constant / the degree Kirchhoff index are not given by the connected spectral formula.
- **Lean formalization**: `Papers.arxiv_2105_05368.kemenyConstant_centralEdgeJoin` and `Papers.arxiv_2105_05368.degreeKirchhoffIndex_centralEdgeJoin` (`Papers/arxiv_2105_05368/KemenyKirchhoff.lean`) include the explicit guard `hr₁ : 0 < r₁` (alongside `2 ≤ Fintype.card V₁` and `[Nonempty V₂]`).

## Source & Attribution

- **Title**: *Normalized Laplacian spectra of central vertex join and central edge join of graphs*
- **Author(s)**: Jahfar T K, Chithra A V (listed as Chithra A in arXiv metadata)
- **Copyright**: Copyright © 2021 Jahfar T K, Chithra A V (Chithra A) (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.05368 (`arXiv:2105.05368v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, lemmas, theorems, corollaries, and concrete graph examples (including Figures 1–2) from `arXiv:2105.05368v1` (`normalisedcentralfinal.tex`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or conditional hypotheses. All declarations reside in `namespace Papers.arxiv_2105_05368`. Example 5.1 and Figures 1–2 (`pict1000.jpg`, `pict1001.jpg`, `pict102.jpg`, `pict104.jpg`, plus the source archive diagram `pict101.jpg`) are formalized directly via the drawn 10-vertex 4-regular Van Dam–Haemers cospectral pair (`vanDamHaemersTenG` and `vanDamHaemersTenH` on `Fin 10`), together with general isomorphism-rigidity theorems for $C(\cdot)$, $(\cdot) \dot{\vee} K_2$, and $(\cdot) \veebar K_2$.

Graphs are modeled on `SimpleGraph V` over arbitrary finite vertex types `V`, with the central graph $C(G)$ constructed on `V ⊕ G.edgeSet` and the central vertex join $G_1 \dot{\vee} G_2$ and central edge join $G_1 \veebar G_2$ constructed on `(V₁ ⊕ G₁.edgeSet) ⊕ V₂`. Normalized Laplacian matrices, characteristic polynomials, eigenvalues, Kemeny's constant, and effective-resistance degree Kirchhoff indices connect directly to `SimpleGraph.normLapMatrix`, `SimpleGraph.kemenyConstant`, and `SimpleGraph.effectiveResistance`.

## Module Structure

- `Papers/arxiv_2105_05368.lean`: Top-level umbrella module re-exporting all seven leaf modules.
- `Papers/arxiv_2105_05368/MatrixCoronal.lean` (**Sections 1–2, Preliminaries**): Ascending normalized Laplacian eigenvalues `normLapEigenvalues`, $\mathcal{L}$-cospectrality `AreNormLapCospectral`, effective-resistance degree Kirchhoff index `degreeKirchhoffIndex` and Chen–Zhang spectral identity $Kf^*(G) = 2|E(G)| K(G) = 2|E(G)| \sum_{i \ge 2} \tilde{\mu}_i(G)^{-1}$, Schur-complement block determinants (Lemma 2.1), Hoffman's polynomial $P(A) = J_n$ for connected regular graphs (Lemma 2.2), matrix coronal $\chi_M(x)$ and Hadamard generalized coronal $\chi_M(x, \alpha)$ (Definition 2.1, Lemma 2.3), rank-one determinant identities (Lemma 2.4, Corollary 2.5), and $(c I_n - d J_n)^{-1}$ (Lemma 2.6).
- `Papers/arxiv_2105_05368/GraphOperations.lean` (**Sections 1–4, Graph Constructions & Block Matrices**): Vertex-edge incidence matrix $I(G)$ and $I(G) I(G)^T = A(G) + D(G) = 2r I_n - r \mathcal{L}(G)$, central graph `centralGraph` (Definition 1.1), central vertex join `centralVertexJoin` (Definition 2.2), central edge join `centralEdgeJoin` (Definition 2.3), vertex/edge cardinalities, vertex degrees, connectedness, and $2 \times 2$ / $3 \times 3$ block decompositions of $A$ and $\mathcal{L}$ (including Hadamard blocks $\mathcal{L}(G_2) \circ B$ and $\mathcal{L}(G_2) \circ C$).
- `Papers/arxiv_2105_05368/CentralSpectrum.lean` (**Section 3, Central Graph Spectrum**): Normalized Laplacian characteristic polynomial and eigenvalue multiset of $C(G)$ for $r$-regular graphs (Theorem 3.1 and Corollary 3.2), closed-form spectra of $C(K_{p,p})$ and $C(K_{3,3})$ (Example 3.1), and counterexample witnesses for the printed signs in Theorem 3.1 and Example 3.1.
- `Papers/arxiv_2105_05368/VertexJoinSpectrum.lean` (**Section 4, Part 1, Central Vertex Join Spectrum**): Normalized Laplacian characteristic polynomial and eigenvalue multiset of $G_1 \dot{\vee} G_2$ for regular graphs $G_1, G_2$ (Theorem 4.1 and Corollary 4.2), together with closed-form spectra of $K_{p,p} \dot{\vee} K_2$ and $K_{3,3} \dot{\vee} K_2$ (Example 4.1).
- `Papers/arxiv_2105_05368/EdgeJoinSpectrum.lean` (**Section 4, Part 2, Central Edge Join Spectrum**): Normalized Laplacian characteristic polynomial and eigenvalue multiset of $G_1 \veebar G_2$ for regular graphs $G_1, G_2$ (Theorem 4.3 and Corollary 4.4), quartic factorization $(x - 1) x Q_{\mathrm{red}}(x)$, and closed-form spectra of $K_{p,p} \veebar K_2$ and $K_{3,3} \veebar K_2$ (Example 4.2).
- `Papers/arxiv_2105_05368/Cospectrality.lean` (**Section 5, Part 1, Non-Regular $\mathcal{L}$-Cospectral Graphs**): $\mathcal{L}$-cospectrality and non-regularity of $C(G)$, $G_1 \dot{\vee} H_1$, and $G_1 \veebar H_1$ (Theorem 5.1), isomorphism rigidity under $C(\cdot)$, $(\cdot) \dot{\vee} K_2$, and $(\cdot) \veebar K_2$, and explicit formalization of the drawn 10-vertex 4-regular Van Dam–Haemers cospectral pair (`vanDamHaemersTenG` and `vanDamHaemersTenH` on `Fin 10`) from Figures 1–2 (`pict1000.jpg`, `pict1001.jpg`, `pict102.jpg`, `pict104.jpg`, `pict101.jpg`), proving cospectrality via Godsil–McKay switching, non-isomorphism via common-neighbor counts, and Example 5.1 witness theorems.
- `Papers/arxiv_2105_05368/KemenyKirchhoff.lean` (**Section 5, Part 2, Kemeny's Constant & Degree Kirchhoff Index**): Exact formulas for $K$ and $Kf^*$ on $C(G)$ (Theorem 5.2 and companion display), $G_1 \dot{\vee} G_2$ (Theorem 5.3 and companion display), and $G_1 \veebar G_2$ (Theorem 5.4 and companion display), counterexamples to the printed formulas in Theorems 5.3 and 5.4 on $K_4$, $K_3$, and $K_4$, and a joint intended-domain witness `intended_domain_nonvacuity_k4_k3`.

## Source-to-Lean Correspondence

| Paper item (`normalisedcentralfinal.tex`) | Module | Primary Lean declarations |
|:--- |:--- |:--- |
| §1 Eigenvalues, $\mathcal{L}$-cospectrality, $Kf^*$, $K$ (lines 94–107) | `MatrixCoronal.lean` | `normLapEigenvalues`, `normLapEigenvalues_of_isRegularOfDegree`, `AreNormLapCospectral`, `degreeKirchhoffIndex`, `kemenyConstant_eq_sum_inv_normLapEigenvalues`, `degreeKirchhoffIndex_eq_two_mul_card_edges_mul_sum_inv` |
| §1 Incidence & complement matrices (lines 109–111) | `GraphOperations.lean` | `edgeIncMatrix`, `edgeIncMatrix_mul_transpose`, `edgeIncMatrix_mul_transpose_of_isRegularOfDegree`, `edgeIncMatrix_mul_transpose_eq_normLapMatrix_of_isRegularOfDegree`, `compl_adjMatrix_of_isRegularOfDegree` |
| Definition 1.1: Central graph $C(G)$ (lines 112–114) | `GraphOperations.lean` | `centralGraph`, `card_verts_centralGraph`, `two_mul_card_edgeFinset_centralGraph`, `card_edgeFinset_centralGraph`, `connected_centralGraph`, `normLapMatrix_centralGraph` |
| Lemma 2.1: Block matrix determinants (lines 118–124) | `MatrixCoronal.lean` | `det_fromBlocks_of_isUnit_left`, `det_fromBlocks_of_isUnit_right`, `det_fromBlocks_of_commute` |
| Lemma 2.2: Hoffman polynomial $P(A) = J_n$ (lines 131–133) | `MatrixCoronal.lean` | `hoffmanPolynomial`, `aeval_hoffmanPolynomial`, `eval_hoffmanPolynomial_self`, `eval_hoffmanPolynomial_adjEigenvalues_of_ne_zero` |
| Definition 2.1, Lemma 2.3 & remarks: Matrix coronals (lines 135–147) | `MatrixCoronal.lean` | `matrixCoronal`, `genMatrixCoronal`, `genMatrixCoronal_one`, `genMatrixCoronal_normLapMatrix`, `matrixCoronal_adjMatrix`, `matrixCoronal_lapMatrix`, `matrixCoronal_smul_lapMatrix` |
| Lemma 2.4 & Corollary 2.5: Rank-$1$ updates (lines 150–155) | `MatrixCoronal.lean` | `det_add_smul_allOnesMatrix`, `det_charmatrix_sub_smul_allOnesMatrix` |
| Lemma 2.6: Inverse of $c I_n - d J_n$ (lines 156–158) | `MatrixCoronal.lean` | `isUnit_smul_one_sub_smul_allOnesMatrix`, `inv_smul_one_sub_smul_allOnesMatrix` |
| Definition 2.2: Central vertex join $G_1 \dot{\vee} G_2$ (lines 159–161) | `GraphOperations.lean` | `centralVertexJoin`, `card_verts_centralVertexJoin`, `card_edgeFinset_centralVertexJoin`, `connected_centralVertexJoin`, `normLapMatrix_centralVertexJoin_hadamard` |
| Definition 2.3: Central edge join $G_1 \veebar G_2$ (lines 162–164) | `GraphOperations.lean` | `centralEdgeJoin`, `card_verts_centralEdgeJoin`, `card_edgeFinset_centralEdgeJoin`, `connected_centralEdgeJoin`, `normLapMatrix_centralEdgeJoin_hadamard` |
| Theorem 3.1 & Corollary 3.2: $\mathcal{L}$-spectrum of $C(G)$ (lines 167–210) | `CentralSpectrum.lean` | `mul_charpoly_normLapMatrix_centralGraph`, `charpoly_normLapMatrix_centralGraph`, `charpoly_normLapMatrix_centralGraph_hoffman`, `roots_charpoly_normLapMatrix_centralGraph`, `roots_charpoly_normLapMatrix_centralGraph_explicit` |
| Example 3.1: $C(K_{p,p})$ and $C(K_{3,3})$ (lines 211–214) | `CentralSpectrum.lean` | `charpoly_normLapMatrix_centralGraph_completeBipartite`, `roots_charpoly_normLapMatrix_centralGraph_completeBipartite`, `roots_charpoly_normLapMatrix_centralGraph_completeBipartite_three` |
| Theorem 4.1 & Corollary 4.2: $\mathcal{L}$-spectrum of $G_1 \dot{\vee} G_2$ (lines 217–343) | `VertexJoinSpectrum.lean` | `charpoly_normLapMatrix_centralVertexJoin_mul_pow`, `charpoly_normLapMatrix_centralVertexJoin`, `roots_charpoly_normLapMatrix_centralVertexJoin` |
| Example 4.1: $K_{p,p} \dot{\vee} K_2$ and $K_{3,3} \dot{\vee} K_2$ (lines 345–348) | `VertexJoinSpectrum.lean` | `roots_charpoly_normLapMatrix_centralVertexJoin_completeBipartiteGraph_completeGraph`, `roots_charpoly_normLapMatrix_centralVertexJoin_k33_k2` |
| Theorem 4.3 & Corollary 4.4: $\mathcal{L}$-spectrum of $G_1 \veebar G_2$ (lines 351–489) | `EdgeJoinSpectrum.lean` | `charpoly_normLapMatrix_centralEdgeJoin_mul_pow`, `charpoly_normLapMatrix_centralEdgeJoin`, `roots_charpoly_normLapMatrix_centralEdgeJoin` |
| Example 4.2: $K_{p,p} \veebar K_2$ and $K_{3,3} \veebar K_2$ (lines 490–493) | `EdgeJoinSpectrum.lean` | `roots_charpoly_normLapMatrix_centralEdgeJoin_completeBipartite_completeTwo`, `roots_charpoly_normLapMatrix_centralEdgeJoin_completeBipartiteThree_completeTwo` |
| Theorem 5.1: Non-regular $\mathcal{L}$-cospectral joins (lines 496–501) | `Cospectrality.lean` | `AreNormLapCospectral.centralGraph`, `AreNormLapCospectral.centralVertexJoin`, `AreNormLapCospectral.centralEdgeJoin`, `areNormLapCospectral_and_not_regular_centralVertexJoin`, `areNormLapCospectral_and_not_regular_centralEdgeJoin` |
| Example 5.1 & Figures 1–2: Non-isomorphic cospectral families (lines 502–554) | `Cospectrality.lean` | `vanDamHaemersTenG`, `vanDamHaemersTenH`, `areNormLapCospectral_vanDamHaemersTenG_vanDamHaemersTenH`, `isEmpty_iso_vanDamHaemersTenG_vanDamHaemersTenH`, `vanDamHaemersTen_centralGraph_witness`, `vanDamHaemersTen_centralVertexJoin_witness`, `vanDamHaemersTen_centralEdgeJoin_witness` |
| Theorem 5.2 & companion $Kf^*(C(G))$ (lines 556–565) | `KemenyKirchhoff.lean` | `kemenyConstant_centralGraph`, `degreeKirchhoffIndex_centralGraph` |
| Theorem 5.3 & companion $Kf^*(G_1 \dot{\vee} G_2)$ (lines 567–579) | `KemenyKirchhoff.lean` | `kemenyConstant_centralVertexJoin`, `degreeKirchhoffIndex_centralVertexJoin` |
| Theorem 5.4 & companion $Kf^*(G_1 \veebar G_2)$ (lines 584–596) | `KemenyKirchhoff.lean` | `kemenyConstant_centralEdgeJoin`, `degreeKirchhoffIndex_centralEdgeJoin` |

## Formalization Context

All source discrepancies and domain guards identified during formalization (covering Definition 2.1, Lemma 2.6, Theorem 3.1, Example 3.1, Theorem 4.1, Theorem 4.3, Corollary 4.4, Theorem 5.1, Theorem 5.3 + companion $Kf^*$, and Theorem 5.4 + companion $Kf^*$) are documented in `## Formalization Notes` together with explicit counterexamples on regular graphs ($K_{3,3}$, $K_4$, $K_3$, $K_2$, $K_1$) and verified amended statements.
