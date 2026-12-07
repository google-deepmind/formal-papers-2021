# Iterating the Big-Pieces Operator and Larger Sets (`arXiv:2108.01581`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jared Krandel and Raanan Schul, *Iterating the Big-Pieces operator and larger sets*, `arXiv:2108.01581v2` (2022-03-23; *Bulletin of the London Mathematical Society*, 2022, DOI: https://doi.org/10.1112/blms.12683), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Paper**: Jared Krandel and Raanan Schul, *Iterating the Big-Pieces operator and larger sets*, `arXiv:2108.01581v2` (2022-03-23; *Bulletin of the London Mathematical Society*, 2022, DOI: https://doi.org/10.1112/blms.12683; compiled source `BP_-_FINAL.tex`).

Below we record three statement-level discrepancies in the compiled source `BP_-_FINAL.tex` (`arXiv:2108.01581v2`), together with machine-checked metric-space counterexamples (verified under standard Lean axioms in `Papers/arxiv_2108_01581/Counterexamples.lean`) and the corresponding formulations proved in this formalization.

### 1. Scale Range of the Upper Ahlfors–David Regularity Bound (Section 1 and Theorem 3.1)

- **Source location**: Section 1 (`BP_-_FINAL.tex`, lines 100–102) and Theorem 3.1 (`BP_-_FINAL.tex`, lines 131–144).
- **Statement in source**: Section 1 defines a closed set $E \subseteq \mathbb{X}$ (with more than one point) to be $k$-Ahlfors–David regular if there exists $C > 1$ such that $C^{-1} r^k < \mathcal{H}^k(E \cap B(x, r)) < C r^k$ for all $x \in E$ and $r \in (0, \mathrm{diam}(E))$.
- **Note**: In Euclidean space $\mathbb{R}^n$ (or any metric doubling ambient space), the upper inequality on $(0, \mathrm{diam}(E))$ automatically implies $\mathcal{H}^k(E \cap B(x, r)) \lesssim r^k$ for all $r > 0$. In an arbitrary metric space $\mathbb{X}$, however, restricting the upper inequality to $r \in (0, \mathrm{diam}(E))$ allows bounded non-doubling sets of finite diameter and infinite $\mathcal{H}^k$-measure, whereas the proofs in Section 3 apply upper regularity at arbitrary positive scales $r > 0$ (`BP_-_FINAL.tex`, lines 240, 370, 456) and dyadic cube decompositions of bounded regular sets (`BP_-_FINAL.tex`, line 173). Under the bounded-scale upper condition alone (`IsADRLiteralWith`), Theorem 3.1 fails at dimension $k = 1$.
- **Counterexample**: `Papers.arxiv_2108_01581.exists_counterexample_literalADR_superset_dim_one` (`Papers/arxiv_2108_01581/Counterexamples.lean`) constructs a metric Borel space $\mathbb{X}$, a family $\mathcal{F}$ of closed sets satisfying `IsADRLiteralWith 1 3`, and a set $E \in \mathrm{bigPiecesLiteralWith}\ 1\ 3\ 1\ (\mathrm{bigPiecesLiteralWith}\ 1\ 3\ 1\ \mathcal{F})$ for which no superset $F \supseteq E$ satisfies `IsADRLiteral 1 F` and has big pieces of $\mathcal{F}$.
- **Formalized statement**: `Papers.arxiv_2108_01581.IsADRWith` (`Papers/arxiv_2108_01581/Defs.lean`) requires the lower bound for $0 < r < \mathrm{diam}(E)$ (`ENNReal.ofReal r < Metric.ediam E`) and the upper bound $\mathcal{H}^k(E \cap B(x, r)) < C r^k$ for all $r > 0$, matching standard metric-space Ahlfors–David regularity and the arguments of Section 3.

### 2. Fixed-$(\theta_1', \theta_2')$ Set Equality vs. Quantitative Inclusion and Existential Stabilization (Corollary 3.2)

- **Source location**: Corollary 3.2 (`BP_-_FINAL.tex`, lines 146–167).
- **Statement in source**: Corollary 3.2 states that for any $j > 2$ and any constants $\theta_1, \dots, \theta_j > 0$ defining $\mathrm{BP}^j(\mathcal{F})$, there exist $\theta_1', \theta_2' > 0$ such that the family $\mathrm{BP}(\mathrm{BP}(\mathcal{F}))$ defined using $\theta_1', \theta_2'$ is equal to $\mathrm{BP}^j(\mathcal{F})$ defined using $\theta_1, \dots, \theta_j$.
- **Note**: Decreasing $\theta_1', \theta_2'$ to absorb the quantitative constant loss from Theorem 3.1 yields a quantitative *inclusion* of the $j$-fold class (with fixed regularity and Big-Pieces parameters) into a two-fold class, and hence exact *set equality* $\mathrm{BP}^j(\mathcal{F}) = \mathrm{BP}^2(\mathcal{F})$ for the existential iterated operator (as proved on lines 153–167). However, no single pair $(\theta_1', \theta_2')$ yields set equality with the fixed-parameter $j$-fold class in general, because lowering $\theta_1', \theta_2'$ enlarges the two-fold class to admit sets outside the fixed-$(\theta_1, \dots, \theta_j)$ class.
- **Counterexample**: `Papers.arxiv_2108_01581.exists_counterexample_fixed_theta_bigPieces_eq` (`Papers/arxiv_2108_01581/Counterexamples.lean`) constructs a finite metric Borel space $\mathbb{X}$ and a family $\mathcal{F}$ of closed `IsADRWith 0 11` sets such that for every $\theta_1' > 0$ and $\theta_2' > 0$, `bigPiecesTheta 0 θ₁' (bigPiecesTheta 0 θ₂' ℱ)` differs from the three-fold class `bigPiecesTheta 0 (3 / 4) (bigPiecesTheta 0 (3 / 4) (bigPiecesTheta 0 (3 / 4) ℱ))`.
- **Formalized statement**: `Papers.arxiv_2108_01581.Stabilization` proves both the quantitative inclusion (`bigPiecesWith_three_subset_two` and `exists_two_params_bigPiecesQuant_subset`) and exact set equality `bigPiecesIter k ℱ j = bigPiecesIter k ℱ 2` for all $j \ge 2$ (`bigPiecesIter_eq_two_of_two_le`, `bigPiecesIter_gt_two_eq_two`).

### 3. Dependence of the Extension Big-Pieces Constant on $C_E$ (Lemma 3.4)

- **Source location**: Lemma 3.4 (`BP_-_FINAL.tex`, lines 328–335 and 422–426).
- **Statement in source**: Part (ii) of Lemma 3.4 writes the Ahlfors–David regularity constant of the extension $\tilde{G}$ as $C(k, C_E, A)$, while the final sentence writes the Big-Pieces constant of $\tilde{G}$ as $\theta(k, \theta_E, A)$, omitting $C_E$.
- **Note**: The proof on lines 422–425 bounds $\mathcal{H}^k(B(x, R) \cap \tilde{G} \cap H_{y, cR}) \ge \mathcal{H}^k(B(y, cR) \cap E \cap H_{y, cR})$ from below using the lower regularity constant $C_E^{-1}$ of $E$ on $B(y, cR)$ and bounds $\mathcal{H}^k(B(x, R) \cap \tilde{G})$ from above using the upper regularity constant $C_E$ of $E$ on $B(x, R)$, introducing dependence on $C_E$. No positive constant $\theta(k, \theta_E, A)$ independent of $C_E$ can hold uniformly across all $C_E > 1$.
- **Counterexample**: `Papers.arxiv_2108_01581.exists_counterexample_extension_bp_indep_of_adrConst` (`Papers/arxiv_2108_01581/Counterexamples.lean`) proves that at $k = 0$, $\theta_E = 1 / 2$, and $A = 10$, for every candidate $\theta' > 0$ there exist a finite metric Borel space $\mathbb{X}$, a regularity constant $C_E > 1$, a set $E$ satisfying `IsADRWith 0 C_E E` and `HasBigPiecesWith 0 (1 / 2) ℱ E` over a family $\mathcal{F}$ of closed $0$-regular sets, and a bounded nontrivial subset $G \subseteq E$ such that no extension $\tilde{G} \subseteq E$ within distance $3\,\mathrm{diam}(G) / 10$ of $G$ satisfies `HasBigPiecesWith 0 θ' ℱ G̃`.
- **Formalized statement**: `Papers.arxiv_2108_01581.extensionBPConst` and `Papers.arxiv_2108_01581.exists_adr_extension` (`Papers/arxiv_2108_01581/Extension.lean`) include $C_E$ explicitly in the quantitative Big-Pieces constant `(θ_E * extensionBallRatio A ^ k) / (C_E ^ 2 * 4 ^ k)`.

## Source & Attribution

- **Title**: *Iterating the Big‐Pieces operator and larger sets*
- **Author(s)**: Jared Krandel, Raanan Schul
- **Copyright**: Copyright © 2022 Jared Krandel, Raanan Schul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01581v2 (`arXiv:2108.01581v2`, 2022-03-23); DOI: https://doi.org/10.1112/blms.12683; Bulletin of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem, lemma, corollary, and proof in the compiled source `BP_-_FINAL.tex` (`arXiv:2108.01581v2`) is formalized under standard Lean axioms, with zero custom axioms, megatheorems, or unproved conjecture hypotheses:

- **Christ / Hytönen–Kairema dyadic cube decompositions on bounded doubling metric spaces** (`PaperLib/Topology/MetricSpace/DyadicCubes.lean`): `Metric.DyadicCubeTree` and `Metric.exists_dyadicCubeTree`, constructing hierarchical Borel partitions of any bounded nontrivial Borel subset $E \subseteq X$ whose induced metric subspace is doubling.
- **Quantitative and iterated Big-Pieces operators** (`Papers/arxiv_2108_01581/Defs.lean`): quantitative and existential $k$-dimensional Ahlfors–David regularity (`IsADRWith`, `IsADR`) with respect to Hausdorff measure $\mu_H^k$ on Borel metric spaces, metric subspace doubling (`IsADRWith.isDoublingWith_subtype`), and the quantitative, existential, and $j$-fold iterated Big-Pieces operators (`HasBigPiecesWith`, `bigPiecesWith`, `bigPieces`, `bigPiecesQuant`, `bigPiecesIter`).
- **Ahlfors–David regular extension of bounded subsets** (`Papers/arxiv_2108_01581/Extension.lean`, Lemma 3.4): `exists_adr_extension`, extending any bounded nontrivial subset $G \subseteq E$ inside a $k$-Ahlfors–David regular set $E$ to a closed regular subset $\tilde{G} \subseteq E$ within distance $3\,\mathrm{diam}(G) / A$ while preserving the quantitative Big-Pieces property.
- **Dyadic corona stopping tree and descendant measure bound** (`Papers/arxiv_2108_01581/CoronaTree.lean`, Lemma 3.3): `dyadicCoronaPiece`, `dyadicCoronaCubes`, `dyadicCoronaDescendants`, and `hausdorffMeasure_biUnion_dyadicCoronaDescendants`.
- **Bounded-diameter Big-Pieces superset theorem** (`Papers/arxiv_2108_01581/BoundedCase.lean`, Theorem 3.1 for $\mathrm{diam}(E) < \infty$): `exists_superset_bigPiecesWith_of_isBounded` (covering $0 < k$ via the dyadic corona stopping tree and $k = 0$ via finite counting measure).
- **Unbounded-diameter gluing and full Big-Pieces superset theorem** (`Papers/arxiv_2108_01581/UnboundedCase.lean`, Theorem 3.1): `exists_superset_bigPiecesWith_of_unbounded`, the unified quantitative theorem `exists_superset_bigPiecesWith`, and the existential statement `exists_superset_bigPieces_of_mem_bigPiecesIter_two`.
- **Stabilization of the iterated Big-Pieces operator** (`Papers/arxiv_2108_01581/Stabilization.lean`, Corollary 3.2): quantitative parameter reduction (`bigPiecesWith_three_subset_two`, `exists_two_params_bigPiecesQuant_subset`), exact stabilization $\mathrm{BP}^j(\mathcal{F}) = \mathrm{BP}^2(\mathcal{F})$ for all $j \ge 2$ (`bigPiecesIter_eq_two_of_two_le`, `bigPiecesIter_gt_two_eq_two`), and compatibility bridges (`IsADRWith.isAhlforsRegularUpTo`, `IsADR.isAhlforsDavidRegularSet`) to `MeasureTheory.IsAhlforsDavidRegularSet`.
- **Statement-level clarifications and counterexamples** (`Papers/arxiv_2108_01581/Counterexamples.lean` and `## Formalization Notes`): three metric-space counterexamples clarifying the positive-scale upper regularity range, quantitative inclusion vs. existential set equality in Corollary 3.2, and dependence of the extension Big-Pieces constant on $C_E$ in Lemma 3.4.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2108_01581/Defs.lean` | `IsADRWith`, `IsADR`, subspace doubling, `HasBigPiecesWith`, `bigPiecesWith`, `bigPieces`, `bigPiecesQuant`, `bigPiecesIter`, and real witnesses. |
| `Papers/arxiv_2108_01581/Extension.lean` | Quantitative Ahlfors–David regular extension of bounded subsets (`exists_adr_extension`, Lemma 3.4). |
| `Papers/arxiv_2108_01581/CoronaTree.lean` | Dyadic corona stopping-time tree and descendant Hausdorff measure bound (`hausdorffMeasure_biUnion_dyadicCoronaDescendants`, Lemma 3.3). |
| `Papers/arxiv_2108_01581/BoundedCase.lean` | Bounded-diameter Big-Pieces superset theorem (`exists_superset_bigPiecesWith_of_isBounded`, Theorem 3.1). |
| `Papers/arxiv_2108_01581/UnboundedCase.lean` | Unbounded annular gluing and full Big-Pieces superset theorem (`exists_superset_bigPiecesWith`, `exists_superset_bigPieces_of_mem_bigPiecesIter_two`, Theorem 3.1). |
| `Papers/arxiv_2108_01581/Stabilization.lean` | Quantitative parameter reduction and stabilization $\mathrm{BP}^j(\mathcal{F}) = \mathrm{BP}^2(\mathcal{F})$ for $j \ge 2$ (`bigPiecesIter_eq_two_of_two_le`, Corollary 3.2). |
| `Papers/arxiv_2108_01581/Counterexamples.lean` | Metric Borel space counterexamples accompanying `## Formalization Notes`. |
