# Formalization of `arXiv:2102.03576v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cui Chen, Ya Wang, and Yu-Xia Liang, *On quasi-similarity of multiplication operator on the weighted Bergman space in the unit ball* (`arXiv:2102.03576v1`).

**Important scope note**: All results are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every sound definition, Lemma 1(i)–(iii), the operator decomposition $M_{z^n} = \bigoplus_j M_{z^n}|_{\mathcal{A}_j}$, the basis-action formulas, and the sound one-sided bounded quasi-invertible intertwining operators $X_j$ and $Y = \bigoplus_j X_j$ are proved. However, the paper's main claim (**Theorem 1**, `similarity.tex:92-94`) is **mathematically false** under all standing hypotheses ($N \ge 2$, $\alpha > -1$, $n_i \ge 1$ for all $i$, and $n_{i_0} \ge 2$ for some $i_0$) and is formally **refuted** here rather than proved (see [Formalization Notes](#formalization-notes)).

## Sound Results Formalized

All mathematically sound definitions and results from `similarity.tex` are proved under standard Lean axioms on the canonical carrier `Complex.WeightedBallBergmanSpace N α`:

- **Definitions & monomial basis (`Papers/arxiv_2102_03576/Defs.lean`)**:
  - Multi-index operations `multiAbs`, `multiFact`, `multiAddMul`, `oneMultiIndex`, and `RemainderIndex` (`similarity.tex:60-69`).
  - Probability-normalized weighted measure `probWeightedBallMeasure` and exact monomial inner-product formula `integral_monomial_mul_conj_prob` (`similarity.tex:71-79`).
  - Orthonormal basis `monomialBasisVec` and `monomialHilbertBasis` (`similarity.tex:80`).
  - Sharp unit-ball supremum `monomialBallSup`, bounded multiplication operators `mulMonomialOp`, `mulZOp`, and `directSumMulZOp`, and definitions `QuasiInvertible` and `QuasiSimilar` (`similarity.tex:91-93, 135`).
- **Lemma 1 & operator decomposition (`Papers/arxiv_2102_03576/Decomposition.lean`)**:
  - Residue subspaces `residueSubspace` (`similarity.tex:98`).
  - Lemma 1(i): `orthonormal_residueBasisVec` and `residueHilbertBasis` (`similarity.tex:100, 106-119`).
  - Lemma 1(ii): `residueSubspace_orthogonal_ne`, `isInternal_residueSubspace`, and unitary equivalence `residueDirectSumEquiv` (`similarity.tex:102, 121-127`).
  - Lemma 1(iii): `residueSubspace_isReducing`, `restrictedMulOp`, and direct-sum decomposition `residueDirectSumEquiv_mulMonomialOp` (`similarity.tex:104, 129-131`).
  - Explicit basis-action formulas `mulZOp_monomialBasisVec` and `restrictedMulOp_residueBasisVec` (`similarity.tex:135-140`).
- **One-sided intertwiner & unboundedness of $Y_j$ (`Papers/arxiv_2102_03576/Intertwiner.lean`)**:
  - Diagonal weights `intertwinerCoeff`, strict positivity `intertwinerCoeff_pos`, factorization `intertwinerCoeff_sq_factor`, and uniform upper bound `intertwinerCoeff_le` (`similarity.tex:143, 157-160`).
  - Bounded quasi-invertible one-sided intertwiners `intertwinerOp` ($X_j M_z = M_j X_j$, `intertwinerOp_comp_mulZOp`, `quasiInvertible_intertwinerOp`) and global assembly `globalIntertwinerOp` ($M_{z^n} Y = Y (\bigoplus_1^{\prod n_i} M_z)$, `mulMonomialOp_comp_globalIntertwinerOp`, `quasiInvertible_globalIntertwinerOp`) (`similarity.tex:141-154, 248`).
  - Vanishing along a sequence with $|k(t)| \to \infty$ (`exists_seq_tendsto_intertwinerCoeff_zero`), non-invertibility of $X_j$ (`not_exists_leftInverse_intertwinerOp`), and unboundedness of the formal reverse intertwiner $Y_j$ (`not_exists_bounded_reverseIntertwiner`) (`similarity.tex:155-246`).
- **Disproof of Theorem 1 (`Papers/arxiv_2102_03576/Disproof.lean`)**:
  - Strict ball-supremum gap `monomialBallSup_lt_oneMultiIndex` ($R_n < N^{-N/2}$).
  - Dual point-evaluation functional `exists_eval_functional_mulZOp_eigenvalue_gt_sup`.
  - Strong obstruction `no_denseRange_intertwiner_mulMonomialOp_to_directSumMulZOp`, refutation `not_quasiSimilar_mulMonomialOp_directSumMulZOp`, and non-vacuity witness `standing_hypotheses_nonvacuous`.

## Module Map

- `Papers/arxiv_2102_03576.lean`: top-level umbrella importing all four modules.
- `Papers/arxiv_2102_03576/Defs.lean`: multi-indices, monomial inner product, Hilbert basis, multiplication operators, and quasi-similarity definitions.
- `Papers/arxiv_2102_03576/Decomposition.lean`: Lemma 1(i)–(iii), orthogonal direct sum, reducing subspaces, and basis actions.
- `Papers/arxiv_2102_03576/Intertwiner.lean`: bounded quasi-invertible one-sided intertwiners `X_j` and `Y`, vanishing of `c_{kj}`, and unboundedness of `Y_j`.
- `Papers/arxiv_2102_03576/Disproof.lean`: strict ball-supremum gap, refutation of Theorem 1, and standing-hypothesis non-vacuity witness.

## Source & Attribution

- **Title**: *On quasi-similarity of multiplication operator on the weighted Bergman space in the unit ball*
- **Author(s)**: Cui Chen, Ya Wang, and Yu-Xia Liang
- **Copyright**: Copyright © 2021 Cui Chen, Ya Wang, and Yu-Xia Liang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03576 (`arXiv:2102.03576v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Cui Chen, Ya Wang, and Yu-Xia Liang, *On quasi-similarity of multiplication operator on the weighted Bergman space in the unit ball*, `arXiv:2102.03576v1` (`similarity.tex`).

### 1. Theorem 1 (`similarity.tex:92-94`, `arXiv:2102.03576v1`) — Refuted under all standing hypotheses

### Compiled statement

Under the standing hypotheses of `similarity.tex:87` ($N \ge 2$, $\alpha > -1$, and $n = (n_1, \dots, n_N) \in \mathbb{N}_0^N$ with $n_i \ge 1$ for every $i$ and $n_{i_0} \ge 2$ for at least one coordinate $i_0$), Theorem 1 (`similarity.tex:92-94`) asserts that the multiplication operator $M_{z^n}$ is quasi-similar to $\bigoplus_1^{\prod_{i=1}^N n_i} M_z$ on the weighted Bergman space $A_\alpha^2(\mathbb{B}_N)$, where $M_z$ denotes multiplication by $z_1 \cdots z_N$ (`similarity.tex:135`).

### Mathematical reason for failure

1. **Exact proof breakdown (`similarity.tex:246-248`)**: For each remainder index $j < n$, the diagonal operator $X_j : A_\alpha^2(\mathbb{B}_N) \to \mathcal{A}_j$ given by $X_j e_k = c_{kj} e_{nk+j}$ is genuinely bounded and quasi-invertible with $X_j M_z = M_j X_j$ (`Papers.arxiv_2102_03576.intertwinerOp`, `Papers.arxiv_2102_03576.intertwinerOp_comp_mulZOp`, `Papers.arxiv_2102_03576.quasiInvertible_intertwinerOp`), and assembling these yields a bounded quasi-invertible one-sided intertwiner $Y : \bigoplus_1^{\prod n_i} A_\alpha^2(\mathbb{B}_N) \to A_\alpha^2(\mathbb{B}_N)$ satisfying $M_{z^n} Y = Y (\bigoplus_1^{\prod n_i} M_z)$ (`Papers.arxiv_2102_03576.mulMonomialOp_comp_globalIntertwinerOp`, `Papers.arxiv_2102_03576.quasiInvertible_globalIntertwinerOp`). However, as the paper itself establishes (`similarity.tex:155-246`), $\liminf_{|k| \to \infty} c_{kj} = 0$ and therefore $\limsup_{|k| \to \infty} b_{kj} = \infty$ for $b_{kj} = c_{kj}^{-1}$. At `similarity.tex:246-248`, the formal inverse $Y_j e_{nk+j} = b_{kj} e_k$ is nevertheless treated as a bounded quasi-invertible operator in $\mathcal{L}(\mathcal{A}_j, A_\alpha^2(\mathbb{B}_N))$. Because $\sup_k b_{kj} = \infty$, no bounded linear operator $Y_j \in \mathcal{L}(\mathcal{A}_j, A_\alpha^2(\mathbb{B}_N))$ can satisfy $Y_j e_{nk+j} = c_{kj}^{-1} e_k$ for all $k$ (`Papers.arxiv_2102_03576.not_exists_bounded_reverseIntertwiner`).

2. **Irreparable obstruction to Theorem 1 (`similarity.tex:92-94`)**: The statement of Theorem 1 itself is false for every choice of $(N, \alpha, n)$ satisfying the standing hypotheses. On the Euclidean unit ball $\mathbb{B}_N$ with $N \ge 2$,
   $$\|M_{z^n}\| \le R_n := \sup_{w \in \mathbb{B}_N} |w^n| = \prod_{i=1}^N \left(\frac{n_i}{|n|}\right)^{n_i / 2} < N^{-N/2} = \sup_{w \in \mathbb{B}_N} |w_1 \cdots w_N| = R_1,$$
   proved in `Papers.arxiv_2102_03576.monomialBallSup_lt_oneMultiIndex`. Choose $w \in \mathbb{B}_N$ with $R_n < |w_1 \cdots w_N| < R_1$, and let $\varphi_w(u) = u(w)$ be the bounded point-evaluation functional on $A_\alpha^2(\mathbb{B}_N)$. Then $\varphi_w \neq 0$ and $\varphi_w \circ M_z = (w_1 \cdots w_N)\,\varphi_w$ (`Papers.arxiv_2102_03576.exists_eval_functional_mulZOp_eigenvalue_gt_sup`). If any bounded operator $X \in \mathcal{L}(A_\alpha^2(\mathbb{B}_N), \bigoplus_1^{\prod n_i} A_\alpha^2(\mathbb{B}_N))$ with dense range satisfied $X M_{z^n} = (\bigoplus_1^{\prod n_i} M_z) X$, composing $\varphi_w$ with a coordinate projection and $X$ would yield a nonzero bounded functional $L$ satisfying $L \circ M_{z^n} = (w_1 \cdots w_N) L$, forcing $|w_1 \cdots w_N| \le \|M_{z^n}\| \le R_n$, a contradiction.

### Formalized disproofs (under standard Lean axioms)

- `Papers.arxiv_2102_03576.not_exists_bounded_reverseIntertwiner`: disproof of the boundedness of $Y_j$ (`similarity.tex:246`).
- `Papers.arxiv_2102_03576.no_denseRange_intertwiner_mulMonomialOp_to_directSumMulZOp`: nonexistence of any bounded dense-range operator $X$ with $X M_{z^n} = (\bigoplus_1^{\prod n_i} M_z) X$.
- `Papers.arxiv_2102_03576.not_quasiSimilar_mulMonomialOp_directSumMulZOp`: disproof of Theorem 1 (`similarity.tex:92-94`) under all standing hypotheses ($N \ge 2$, $\alpha > -1$, $\forall i, 1 \le n_i$, $\exists i, 2 \le n_i$).
- `Papers.arxiv_2102_03576.standing_hypotheses_nonvacuous`: non-vacuity witness instantiating all standing hypotheses on the nontrivial Hilbert space `Complex.WeightedBallBergmanSpace 2 0` with $n = (2, 1)$.
- Downstream dependents of Theorem 1: None (Theorem 1 is the paper's sole theorem; there are no subsequent corollaries or theorems depending on it).
