# Formalization of *Right-hand side decoding of Gabidulin codes and applications* (`arXiv:2112.07322v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Maxime Bombar and Alain Couvreur, *"Right-hand side decoding of Gabidulin codes and applications"* (`arXiv:2112.07322v2`).

## Formalization Notes

The notes below record two minor prose slips in Maxime Bombar and Alain Couvreur, *"Right-hand side decoding of Gabidulin codes and applications"* (`arXiv:2112.07322v2`, `main.tex`), together with the exact statements proved in our Lean 4 formalization (`Papers/arxiv_2112_07322/Errata.lean`).

### 1. Unique Interpolator of $q$-Degree $< n$ Need Not Be Monic (`main.tex:402-404`)

- **Source text (`arXiv:2112.07322v2`, Section 2.2, lines 402–404)**:
  > *"First we choose $Y$ as the interpolator of lowest degree by choosing the unique monic interpolator of degree $< n$."*
- **Note**: Because the $K$-linear evaluation map $\mathcal{L}_{< n} \to L^n$, $P \mapsto (P(g_1), \dots, P(g_n))$, is bijective for $K$-linearly independent points $g_1, \dots, g_n \in L$ ($n \le m = [L:K]$), every vector $\mathbf{y} \in L^n$ has a **unique** interpolator $Y \in \mathcal{L}_{< n}$ (`Papers.arxiv_2112_07322.exists_unique_interpolator_lt`), whose leading coefficient is uniquely determined by $\mathbf{y}$ and cannot be normalized to $1$ in general. In particular, for the zero received vector $\mathbf{y} = \mathbf{0}$, the unique interpolator in $\mathcal{L}_{< n}$ is $Y = 0$, which is not monic (and for any nonzero $Y \in \mathcal{L}_{< n}$, its leading coefficient is fixed rather than freely scalable without changing $(Y(g_1), \dots, Y(g_n))$).
- **Resolution & Formalized Counterexample**: All results in Section 2.2 (`punctured_reformulation_properties`, `punctured_right_wb_decoding`) hold for the unique interpolator $Y \in \mathcal{L}_{< n}$ without requiring $Y$ to be monic. The impossibility of choosing a monic interpolator in $\mathcal{L}_{< n}$ for $\mathbf{y} = \mathbf{0}$ is formalized in `Papers.arxiv_2112_07322.erratum_zero_vector_no_monic_interpolator_lt` (`Papers/arxiv_2112_07322/Errata.lean`):
  ```lean
  theorem erratum_zero_vector_no_monic_interpolator_lt {n : ℕ}
      {g : Fin n → L} (hg : LinearIndependent K g) :
      ¬ ∃ Y : QPoly K L, Y ∈ qPolyLT K L n ∧ IsInterpolator K L g 0 Y ∧ Y.leadingCoeff = 1
  ```

### 2. Implicit Full-Length Hypothesis $n = m$ in Lemma 1 (`main.tex:567-573`)

- **Source text (`arXiv:2112.07322v2`, Section 3.3, Lemma 1, lines 567–573)**:
  > *"Denoting by $E_i$ the interpolator $q$-polynomial of $\mathbf{e}^{(i)}$, there exists $\Lambda \in \mathcal{L}_{\le t}$ such that $E_i \circ \Lambda = 0 \pmod{X^{q^m}-X}, \forall i \in \{1,\ldots,u\}$."*
- **Note**: In Section 3.3 the authors carry over the full-length setting $n = m = [L:K]$ from Section 2.1 without restating $n = m$ in Lemma 1. When $n < m$, the interpolator $E_i \in \mathcal{L}_{< n}$ of $\mathbf{e}^{(i)}$ is only constrained on the $n$-dimensional subspace $V = \mathrm{Span}_K(g_1, \dots, g_n) \subsetneq L$, so a common right annihilator of $\mathbf{e}^{(1)}, \dots, \mathbf{e}^{(u)}$ of $q$-degree $t$ annihilates $E_i \circ G$ (where $G \in \mathcal{L}_{\le m - n}$ is the co-interpolator from Proposition 3 with $\mathrm{Im}(\mathrm{ev}(G)) = V$), rather than $E_i$ directly. Indeed, for $m = [L:K] \ge 2$, $n = 1 < m$, $u = 1$, $t = 1$, $g = (1) \in L^1$, and $\mathbf{E} = (1) \in \mathcal{M}_{1 \times 1}(L)$, the interpolator in $\mathcal{L}_{< 1}$ is $E_1 = 1$, and for every nonzero $\Lambda \in \mathcal{L}_{\le 1}$ we have $\deg_q(E_1 \circ \Lambda) = \deg_q(\Lambda) \le 1 < m$, so $\mathrm{ev}(E_1 \circ \Lambda) \neq 0$ (i.e. $E_1 \circ \Lambda \not\equiv 0 \pmod{X^{q^m} - X}$).
- **Resolution & Formalized Counterexample**: We formalize both the full-length statement under $n = m$ (`Papers.arxiv_2112_07322.exists_commonLocatorPolynomial`) and the punctured generalization $(E_i \circ G) \circ \Lambda \equiv 0 \pmod{X^{q^m} - X}$ for arbitrary $n \le m$ (`Papers.arxiv_2112_07322.exists_commonLocatorPolynomial_punctured`), and prove the counterexample for $n = 1 < 2 \le m$ in `Papers.arxiv_2112_07322.erratum_commonLocatorPolynomial_requires_coInterpolator_when_lt` (`Papers/arxiv_2112_07322/Errata.lean`):
  ```lean
  theorem erratum_commonLocatorPolynomial_requires_coInterpolator_when_lt
      (hm : 2 ≤ Module.finrank K L) :
      let g : Fin 1 → L := fun _ ↦ 1
      let E : Matrix (Fin 1) (Fin 1) L := 1
      let Epoly : Fin 1 → QPoly K L := fun _ ↦ 1
      LinearIndependent K g ∧
        interleavedRankWeight K L E = 1 ∧
        (∀ i : Fin 1, IsInterpolator K L g (E i) (Epoly i)) ∧
        ¬ ∃ Λ : QPoly K L, Λ ≠ 0 ∧ Λ ∈ qPolyLE K L 1 ∧
          ∀ i : Fin 1, evalQPoly K L (Epoly i * Λ) = 0
  ```

## Source & Attribution

- **Title**: *Right-hand side decoding of Gabidulin codes and applications*
- **Author(s)**: Maxime Bombar, Alain Couvreur
- **Copyright**: Copyright © 2021 Maxime Bombar, Alain Couvreur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.07322 (`arXiv:2112.07322v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- **`PaperLib/InformationTheory/Coding/Gabidulin.lean`** & **`PaperLib/InformationTheory/Coding/LinearizedGabidulin.lean`** (`namespace RankMetric`): canonical vector rank-metric and Gabidulin code foundation (`gabidulinCode`, `vectorRankWeight`), extended with column/row supports (`colSupport`, `extMatrix`, `rowSupport`, `rankWeight`, `vectorRankDist`, `rankMinDist`), skew $q$-linearized polynomials (`QPoly K L := TauCeti.OreExtension (FiniteField.frobeniusAlgHom K L) 0`, `qPolyLT`, `qPolyLE`, `evalQPoly`, `qPolyRank`, right Euclidean division `exists_rightDivMod` / `rightDivMod_unique`, kernel dimension bound `finrank_ker_evalQPoly_le`, trace-adjoint `qPolyAdjoint` with `range_evalQPoly_qPolyAdjoint`, and surjectivity of evaluation), and the bridge `mem_gabidulinCode_iff_qPolyLT` and MRD Singleton bound `rankMinDist_gabidulinCode`.
- **`Papers/arxiv_2112_07322.lean`**: top-level barrel module exporting the entire paper formalization under `namespace Papers.arxiv_2112_07322`.
- **`Papers/arxiv_2112_07322/Defs.lean`**: paper-specific definitions for linearized-polynomial interpolation (`IsInterpolator`, `exists_unique_interpolator_lt`), right annihilators (`IsRightAnnihilator`), single-codeword right-hand side Welch–Berlekamp systems `(1)` and `(2)` (`IsRightWBNLSolution`, `IsRightWBSLSolution`), interleaved Gabidulin codes (`interleavedGabidulinCode`, `interleavedGabidulinEvalMap`), row-wise extension matrices (`interleavedExtMatrix`), interleaved rank weight (`interleavedRankWeight`), and interleaved systems `(4)` and `(5)` (`IsInterleavedRightWBNLSolution`, `IsInterleavedRightWBSLSolution`).
- **`Papers/arxiv_2112_07322/FullLengthDecoding.lean`**: Section 2.1 full-length ($n = m = [L:K]$) right-hand side Welch–Berlekamp decoding.
- **`Papers/arxiv_2112_07322/PuncturedDecoding.lean`**: Section 2.2 non-full-length ($n < m$) right-hand side decoding via co-interpolators and trace-adjoint construction.
- **`Papers/arxiv_2112_07322/InterleavedDecoding.lean`**: Section 3 burst rank-error model, interleaved right-hand side decoding, and Section 3.4 cryptanalytic analysis of the LIGA encryption scheme.
- **`Papers/arxiv_2112_07322/Errata.lean`**: formal counterexamples for two minor prose slips documented in `## Formalization Notes`.

## Statement-to-Lean Index

| Paper Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1.1: Rank metric, extension matrix, Gabidulin codes $\mathscr{G}_k(\mathbf{g})$, MRD property | `RankMetric.colSupport`, `RankMetric.extMatrix`, `RankMetric.rowSupport`, `RankMetric.rankWeight`, `RankMetric.rankMinDist`, `RankMetric.gabidulinCode`, `RankMetric.finrank_gabidulinCode`, `RankMetric.rankMinDist_gabidulinCode` |
| Section 1.2: Linearized polynomials $\mathcal{L}$, $q$-degree, $\mathcal{L}_{<k}$, $\mathcal{L}_{\le k}$, right Euclidean division, $\dim_K \ker(\mathrm{ev}(P)) \le \deg_q(P)$, trace adjoint $P^\vee$ | `RankMetric.QPoly`, `RankMetric.qPolyLT`, `RankMetric.qPolyLE`, `RankMetric.evalQPoly`, `RankMetric.qPolyRank`, `RankMetric.exists_rightDivMod`, `RankMetric.rightDivMod_unique`, `RankMetric.finrank_ker_evalQPoly_le`, `RankMetric.qPolyAdjoint`, `RankMetric.range_evalQPoly_qPolyAdjoint` |
| Section 2.1, Proposition 1: Existence & uniqueness of monic right annihilator $\Lambda \in \mathcal{L}_{\le t}$ of $E$ | `Papers.arxiv_2112_07322.IsRightAnnihilator`, `Papers.arxiv_2112_07322.exists_monic_range_eq_subspace`, `Papers.arxiv_2112_07322.exists_unique_rightAnnihilator` |
| Section 2.1, Eq. `(1)` & `(2)`: Nonlinear and linearized right-hand side Welch–Berlekamp systems | `Papers.arxiv_2112_07322.IsRightWBNLSolution`, `Papers.arxiv_2112_07322.IsRightWBSLSolution` |
| Section 2.1, Proposition 2 (Parts 1 & 2) & full-length right Euclidean division recovery | `Papers.arxiv_2112_07322.rightWBNL_to_rightWBSL`, `Papers.arxiv_2112_07322.rightWBSL_eq_mul_of_le_half_dist`, `Papers.arxiv_2112_07322.exists_nonzero_rightWBSLSolution`, `Papers.arxiv_2112_07322.right_wb_fullLength_decoding` |
| Section 2.2, Proposition 3: Existence & trace-adjoint construction $G = (X^n \circ G_0)^\vee$ of co-interpolator | `Papers.arxiv_2112_07322.exists_coInterpolator`, `Papers.arxiv_2112_07322.coInterpolator_via_traceAdjoint` |
| Section 2.2, Eq. `(3)` & non-full-length two-stage decoding | `Papers.arxiv_2112_07322.punctured_reformulation_properties`, `Papers.arxiv_2112_07322.punctured_right_wb_decoding` |
| Section 3.1: $u$-interleaved Gabidulin codes $I\mathscr{G}_{u,k}(\mathbf{g})$, row-wise extension matrix, burst rank-error weight | `Papers.arxiv_2112_07322.interleavedGabidulinCode`, `Papers.arxiv_2112_07322.interleavedGabidulinEvalMap`, `Papers.arxiv_2112_07322.interleavedExtMatrix`, `Papers.arxiv_2112_07322.interleavedRankWeight` |
| Section 3.2, Proposition 4: Row supports contained in joint row space of dimension $t$ | `Papers.arxiv_2112_07322.rowSpace_interleavedExtMatrix_eq`, `Papers.arxiv_2112_07322.interleavedRankWeight_eq_rank_interleavedExtMatrix`, `Papers.arxiv_2112_07322.prop_common_row_support`, `Papers.arxiv_2112_07322.prop_common_row_support_extMatrix` |
| Section 3.3, Lemma 1: Common right locator $\Lambda \in \mathcal{L}_{\le t}$ | `Papers.arxiv_2112_07322.exists_commonLocatorPolynomial_punctured`, `Papers.arxiv_2112_07322.exists_commonLocatorPolynomial` |
| Section 3.3, Eq. `(4)` & `(5)`, radius $t \le \frac{u}{u+1}(n-k)$, right division recovery | `Papers.arxiv_2112_07322.IsInterleavedRightWBNLSolution`, `Papers.arxiv_2112_07322.IsInterleavedRightWBSLSolution`, `Papers.arxiv_2112_07322.interleavedRightWBNL_to_SL`, `Papers.arxiv_2112_07322.exists_nonzero_interleavedRightWBSLSolution`, `Papers.arxiv_2112_07322.interleaved_system_counts`, `Papers.arxiv_2112_07322.recover_interleaved_from_WBSL` |
| Section 3.4: LIGA encryption scheme rank-$\zeta$ reduction & failure condition $t > \frac{\zeta}{\zeta+1}(n-k) \iff \zeta < \frac{t}{n-k-t}$ | `Papers.arxiv_2112_07322.interleavedRankWeight_units_mul`, `Papers.arxiv_2112_07322.exists_units_mul_rows_eq_zero_of_rank_le`, `Papers.arxiv_2112_07322.liga_rank_zeta_reduction`, `Papers.arxiv_2112_07322.liga_rank_zeta_reduction_of_rank_le`, `Papers.arxiv_2112_07322.liga_failure_threshold_iff` |
