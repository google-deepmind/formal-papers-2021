# Biharmonic Distance of Graphs (`arXiv:2110.02656`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Biharmonic distance of graphs"* by Yulong Wei, Rong-hua Li, and Weihua Yang (`arXiv:2110.02656`).

## Formalization Notes

The notes below record two statement discrepancies encountered in Section 5.3 of Yulong Wei, Rong-hua Li, and Weihua Yang, *"Biharmonic distance of graphs"*, `arXiv:2110.02656` (`Biharmonic-Distance.tex`), together with concrete counterexamples and amended theorems formalized in `Papers.arxiv_2110_02656.SpecialGraphs`.

---

### 1. Normalization and Complex Modulus in Theorem 5.5 (``)

- **Source location**: `arXiv:2110.02656`, Section 5.3 (*"The Cayley graph of a finite abelian group"*), Theorem 5.5 (``, `Biharmonic-Distance.tex` lines 491–494).
- **Source statement**: For a finite abelian group $\Gamma$ and inverse-closed subset $S \subseteq \Gamma \setminus \{1\}$, the biharmonic distance between vertices $u, v$ in the Cayley graph $G(\Gamma, S)$ is written as
  $$d_B(u, v) = \left(\sum_{1_\chi \ne \chi \in \widehat{\Gamma}} (|S| - \alpha_\chi)^{-2} (\chi(u) - \chi(v))^2\right)^{1/2},$$
  where $\alpha_\chi = \sum_{s \in S} \chi(s)$.
- **Note**: Theorem 3.1 (``) expands $d_B^2(u, v)$ in an **orthonormal** eigenbasis of the Laplacian matrix $L$. By Lemma 5.4 (``), each character $\chi : \Gamma \to \mathbb{C}^\times$ is an eigenvector of $L$ with real eigenvalue $|S| - \alpha_\chi$, but $\chi$ has squared Euclidean norm $\sum_{g \in \Gamma} |\chi(g)|^2 = |\Gamma|$ rather than $1$; normalizing $\widetilde{\chi} = |\Gamma|^{-1/2} \chi$ contributes a factor of $|\Gamma|^{-1}$ inside the square root. In addition, when $\Gamma$ has elements of order greater than $2$, characters take non-real values on the unit circle, so the Hermitian spectral projection $\lvert\langle \widetilde{\chi}, \delta_{uv} \rangle\rvert^2$ produces the squared complex modulus $|\chi(u) - \chi(v)|^2$ rather than the unconjugated complex square $(\chi(u) - \chi(v))^2$.
- **Formalized counterexamples** (`Papers/arxiv_2110_02656/SpecialGraphs.lean`):
  1. `Papers.arxiv_2110_02656.cayley_literal_formula_counterexample_zmod2`: On $\Gamma = \mathbb{Z}/2\mathbb{Z}$ (written multiplicatively) with $S = \{1\}$, $S$ is inverse-closed with $1_\Gamma \notin S$ and $G(\Gamma, S) \cong K_2$ is connected, with all character values real ($\pm 1$). For $u = 0$ and $v = 1$, $d_B(u, v) = \sqrt{2}/2$, whereas omitting $|\Gamma|^{-1} = 1/2$ yields $((1 - (-1))^{-2}(1 - (-1))^2)^{1/2} = 1 \ne \sqrt{2}/2$.
  2. `Papers.arxiv_2110_02656.cayley_complex_square_counterexample_zmod3`: On $\Gamma = \mathbb{Z}/3\mathbb{Z}$ (written multiplicatively) with $S = \{1, 2\}$, $S$ is inverse-closed with $1_\Gamma \notin S$ and $G(\Gamma, S) \cong K_3$ is connected. For $u = 1$ and $v = 2$, $d_B^2(u, v) = 2/9$ and $d_B(u, v) = \sqrt{2}/3$, whereas the unconjugated complex sum $\sum_{\chi \ne 1_\chi} (|S| - \alpha_\chi)^{-2}(\chi(u) - \chi(v))^2$ evaluates to $-2/3 < 0$.
- **Amended statements**: `Papers.arxiv_2110_02656.biharmonicDistSq_mulCayley` and `Papers.arxiv_2110_02656.biharmonicDist_mulCayley` establish, for every connected finite abelian Cayley graph $G(\Gamma, S)$ (`∀ s ∈ S, s⁻¹ ∈ S`, `1 ∉ S`),
  $$d_B(u, v) = \left(|\Gamma|^{-1} \sum_{1_\chi \ne \chi \in \widehat{\Gamma}} (|S| - \mathrm{Re}(\alpha_\chi))^{-2} \|\chi(u) - \chi(v)\|^2\right)^{1/2},$$
  together with `cayleyAdjEig_im_eq_zero` showing $\mathrm{Im}(\alpha_\chi) = 0$.

---

### 2. Normalization Prefactor in Corollary 5.6 (``)

- **Source location**: `arXiv:2110.02656`, Section 5.3, Corollary 5.6 (``, `Biharmonic-Distance.tex` lines 512–523).
- **Source statement**: For two vertices $u, v$ in the $n$-dimensional hypercube $Q_n$, the biharmonic distance is written as
  $$d_B(u, v) = \frac{\sqrt{2}}{2} \left(\sum_{\emptyset \ne I \subseteq \{1,\dots,n\}} |I|^{-2} \left(1 - (-1)^{\sum_{i \in I} (u_i + v_i)}\right)\right)^{1/2}.$$
- **Note**: Because Corollary 5.6 is derived directly by substituting $\Gamma = (\mathbb{Z}/2\mathbb{Z})^n$ ($|\Gamma| = 2^n$) and $\alpha_I = n - 2|I|$ into Theorem 5.5 (``), the omitted $|\Gamma|^{-1} = 2^{-n}$ factor inside the square root propagates to Corollary 5.6: the prefactor outside the square root is $\frac{1}{\sqrt{2^{n+1}}} = \frac{\sqrt{2}}{2\sqrt{2^n}}$ rather than $\frac{\sqrt{2}}{2}$ (differing by $2^{-n/2}$ for all $n \ge 1$).
- **Formalized counterexamples** (`Papers/arxiv_2110_02656/SpecialGraphs.lean`):
  1. `Papers.arxiv_2110_02656.hypercube_literal_formula_counterexample_one`: On $Q_1 \cong K_2$ with $u = (0)$ and $v = (1)$, $d_B(u, v) = \sqrt{2}/2$, whereas the displayed formula evaluates to $\frac{\sqrt{2}}{2}\sqrt{2} = 1 \ne \sqrt{2}/2$.
  2. `Papers.arxiv_2110_02656.hypercube_literal_formula_counterexample_two`: On $Q_2 \cong C_4$ with adjacent vertices $u = (0, 0)$ and $v = (1, 0)$, $d_B(u, v) = \sqrt{5}/4$, whereas the displayed formula evaluates to $\frac{\sqrt{2}}{2}\sqrt{5/2} = \sqrt{5}/2 \ne \sqrt{5}/4$.
- **Amended statements**: `Papers.arxiv_2110_02656.biharmonicDistSq_hypercubeGraph`, `Papers.arxiv_2110_02656.biharmonicDist_hypercubeGraph`, and `Papers.arxiv_2110_02656.biharmonicDist_hypercubeGraph_eq_sqrt_two_div` prove
  $$d_B(u, v) = \frac{1}{\sqrt{2^{n+1}}} \left(\sum_{\emptyset \ne I \subseteq \{1,\dots,n\}} |I|^{-2} \left(1 - (-1)^{\sum_{i \in I} (u_i + v_i)}\right)\right)^{1/2} = \frac{\sqrt{2}}{2\sqrt{2^n}} \left(\sum_{\emptyset \ne I \subseteq \{1,\dots,n\}} |I|^{-2} \left(1 - (-1)^{\sum_{i \in I} (u_i + v_i)}\right)\right)^{1/2}.$$

## Source & Attribution

- **Title**: *Biharmonic distance of graphs*
- **Author(s)**: Yulong Wei, Rong-hua Li, Weihua Yang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.02656 (`arXiv:2110.02656v2`); arXiv math.CO (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable definition, lemma, theorem, corollary, remark, and worked example in `arXiv:2110.02656` (`Biharmonic-Distance.tex`, Sections 2–5) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorem axioms. Section 6 (``, lines 526–539) states three open research problems and contains no theorems or definitions to formalize.

All paper-specific declarations reside inside `namespace Papers.arxiv_2110_02656` on Mathlib's `SimpleGraph V`, `SimpleGraph.lapMatrix`, `SimpleGraph.boxProd`, and `SimpleGraph.mulCayley`. Two normalization/conjugation discrepancies in Section 5.3 (`` and ``) are documented with explicit counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

| Source section | Lean module | Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers.arxiv_2110_02656` (`Papers/arxiv_2110_02656.lean`) | Re-exports all four section modules |
| Section 2 (``) | `Papers.arxiv_2110_02656.Preliminaries` (`Preliminaries.lean`) | Vertex-difference vectors $\delta_{uv}$; zero Laplacian eigenvalue multiplicity (``); ascending orthonormal Laplacian eigenbasis `lapEigenbasis`; spectral characterization of $K_n$ (``); Kirchhoff's Matrix-Tree Theorem (``); Moore–Penrose pseudoinverse Laplacian $L^+$ and $L^{2+} = (L^+)^2 = (L^2)^+$ (``); biharmonic distance $d_B(u, v)$, metric axioms (``, Eq. ``), and biharmonic index $B(G)$ (``) |
| Section 3 (``) | `Papers.arxiv_2110_02656.DistanceCharacterizations` (`DistanceCharacterizations.lean`) | Spectral formula for $d_B(u, v)$ (``); sharp eigenvalue bounds $\sqrt{2}\lambda_n^{-1} \le d_B(u, v) \le \sqrt{2}\lambda_2^{-1}$ and equality conditions via `sigmaTwo` and `sigmaMax` (``); worked examples $K_4^-$ (`diamondGraph`) and $W_5$ (`wheelGraph5`) (``, Figure 1); generalized-inverse invariance (``) and principal-minor / spanning-tree formula $d_B(u, v) = \sqrt{\det(L^2(u,v\mid u,v))} / (\sqrt{n}\tau(G))$ (``); minimum-norm solution characterization of $Lx = \delta_{uv}$ (``) |
| Section 4 (``) | `Papers.arxiv_2110_02656.BiharmonicIndex` (`BiharmonicIndex.lean`) | Spectral trace identity $B(G) = n \sum_{i=2}^n \lambda_i^{-2}$ (``); Kirchhoff index $Kf(G)$ on effective resistance and its spectral sum (``); Cauchy–Schwarz inequality $B(G) \ge Kf(G)^2 / (n(n - 1))$ and $K_n$ equality criterion (``); edge-deletion Laplacian eigenvalue interlacing (``); strict edge-addition monotonicity $B(G + e) < B(G)$ (``); sharp lower bound $B(G) \ge (n - 1) / n$ with equality iff $G \cong K_n$ (``) |
| Section 5 (``) | `Papers.arxiv_2110_02656.SpecialGraphs` (`SpecialGraphs.lean`) | Biharmonic distance of graph complements $G^c$ (``); Kronecker product Laplacian spectrum (``) and Cartesian product $G_1 \square G_2$ biharmonic distance (``); finite abelian Cayley graph character spectrum (``) and normalized Hermitian biharmonic distance (``); hypercube $Q_n$ Cayley isomorphism, subset characters (``), and combinatorial biharmonic distance formula (``) |

## Main Formalized Statements

- **Definitions 2.4 & 2.5 (``, ``)**: `biharmonicDistSq`, `biharmonicDist` (with metric properties `biharmonicDist_nonneg`, `biharmonicDist_eq_zero_iff`, `biharmonicDist_symm`, `biharmonicDist_triangle`), and `biharmonicIndex`.
- **Theorem 3.1 (``)**: `biharmonicDist_eq_sqrt_sum_eigenbasis` and `biharmonicDist_eq_sqrt_sum_lapEigenbasis`.
- **Theorem 3.2 (``)**: `sqrt_two_mul_inv_last_le_biharmonicDist`, `biharmonicDist_le_sqrt_two_mul_inv_one`, `biharmonicDist_eq_sqrt_two_mul_inv_one_iff`, and `biharmonicDist_eq_sqrt_two_mul_inv_last_iff`.
- **Theorem 3.4 (``)**: `biharmonicDist_eq_sqrt_det_div_spanningTree`.
- **Theorem 3.5 (``)**: `biharmonicDist_eq_norm_of_minNorm_solution`, `biharmonicDist_eq_euclideanNorm_of_minNorm_solution`, and `existsUnique_minNorm_lapMatrix_deltaVec`.
- **Theorem 4.1 (``)**: `biharmonicIndex_eq_mul_trace_lapPseudoInvSq` and `biharmonicIndex_eq_card_mul_sum_inv_sq`.
- **Theorem 4.3 (``)**: `kirchhoffIndex_sq_div_le_biharmonicIndex` and `biharmonicIndex_eq_kirchhoffIndex_sq_div_iff`.
- **Theorems 4.5 & 4.6 (``, ``)**: `biharmonicIndex_sup_fromEdgeSet_lt`, `card_sub_one_div_card_le_biharmonicIndex`, and `biharmonicIndex_eq_card_sub_one_div_card_iff`.
- **Theorems 5.1 & 5.3 (``, ``)**: `biharmonicDist_compl_eq_sqrt_sum_eigenbasis` and `biharmonicDist_boxProd_eq_sqrt_sum_eigenbasis`.
- **Theorem 5.5 & Corollary 5.6 (``, ``, repaired)**: `biharmonicDist_mulCayley`, `biharmonicDist_hypercubeGraph`, and `biharmonicDist_hypercubeGraph_eq_sqrt_two_div` (see `## Formalization Notes`).
