# $q$-Analogs of Strongly Regular Graphs (`arXiv:2105.14525`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system) formalization of Michael Braun, Dean Crnković, Maarten De Boeck, Vedrana Mikulić Crnković, and Andrea Švob, *$q$-Analogs of strongly regular graphs* (`arXiv:2105.14525`, published in *Linear Algebra and its Applications*, DOI `10.1016/j.laa.2023.11.001`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero conditional conjecture assumptions.

## Formalization Notes

All notes below refer strictly to the compiled source `main.tex` (`arXiv:2105.14525`). Standing background conventions (e.g., nonempty underlying sets/spaces $0 < v$ in parameter identities, or the definition of designs requiring positive replication number $0 < \lambda$ and block size $k \le v$) are respected silently where appropriate; only boundary omissions that allow genuine finite graphs or $q$-ary graphs under the stated hypotheses to violate the stated conclusions are recorded here.

---

### 1. Missing non-completeness and positivity hypotheses in Theorem `thm:graphtodesign` (`main.tex`, lines 151–153)

- **Compiled statement**: If $\Gamma = (V, E) \in \mathrm{SRG}(v, k, \mu - 2, \mu)$, then the set $\mathcal{B}_\Gamma := \{N_\Gamma(x) \mid x \in V\}$ of all closed neighborhoods determines a symmetric $2$-$(v, k + 1, \mu)$ design with point set $V$.
- **Boundary omission**: For the complete graph $\Gamma = K_v$ ($v \ge 2$), $k = v - 1$, $\lambda = v - 2$, and $\mu$ can be chosen arbitrarily in the definition of $\mathrm{SRG}(v, k, \lambda, \mu)$ (since there are no non-adjacent pairs of distinct vertices). In particular, setting $\mu = v$ yields $K_v \in \mathrm{SRG}(v, v - 1, \mu - 2, \mu)$ with $\mu - 2 = v - 2$, yet every vertex has closed neighborhood $N_{K_v}(x) = V$, so $|\mathcal{B}_{K_v}| = 1 \ne v$: $\mathcal{B}_{K_v}$ as a set has $1$ block rather than $v$ blocks, and every $2$-subset lies in $1$ block rather than $\mu = v$ blocks. Moreover, if $\mu = 0$ (or $\mu = 1$), $\mu - 2$ in $\mathbb{N}$ collides with $\lambda = 0$ (for instance the empty graph $\overline{K_v} \in \mathrm{SRG}(v, 0, 0, 0)$ with $k = 0, \mu = 0$ has $N_{\overline{K_v}}(x) = \{x\}$ of size $1 < 2$, which cannot contain any $2$-element subset).
- **Lean counterexample**: `Papers.arxiv_2105_14525.complete_fin4_isSRGWith_and_not_isTDesign` in `StronglyRegular.lean` exhibits `(⊤ : SimpleGraph (Fin 4))` with `(v, k, l, μ) = (4, 3, 2, 4)`, showing `(⊤ : SimpleGraph (Fin 4)).IsSRGWith 4 3 (4 - 2) 4`, `#(neighborhoodDesignBlocks (⊤ : SimpleGraph (Fin 4))) = 1`, `¬ (neighborhoodDesignBlocks (⊤ : SimpleGraph (Fin 4))).IsTDesign 2 4 4 4`, and `¬ (neighborhoodDesignBlocks (⊤ : SimpleGraph (Fin 4))).IsSymmetricBIBD 4 4 4`.
- **Formalized statement**: `Papers.arxiv_2105_14525.isSymmetricBIBD_neighborhoodDesignBlocks` (`StronglyRegular.lean`) adds `hμ : 2 ≤ μ` and non-completeness `hkv : k + 1 < v`, and is jointly witnessed on the $4$-cycle by `Papers.arxiv_2105_14525.isSymmetricBIBD_neighborhoodDesignBlocks_cycleFourGraph`.

---

### 2. Missing lower bound $4 \le v$ in the symplectic polarity family (`main.tex`, Example `ex:sypmlectic`, lines 249–251)

- **Compiled statement**: Let $\varphi$ be a symplectic polarity on $\mathbb{F}_q^v$, $v$ even, and let $\mathcal{E}$ be the $q$-ary graph whose edge set consists of the totally isotropic vector planes of $\varphi$. Then $\mathcal{E} \in \mathrm{SRG}(v, v - 2, \mu - 2, \mu; q)$ with $\mu = \bigl[\begin{smallmatrix}v - 2\\1\end{smallmatrix}\bigr]_q$.
- **Boundary omission**: When $v = 2$ ($v$ even and nonzero), $\mathbb{F}_q^2$ carries nondegenerate alternating bilinear forms, so $\mu = \bigl[\begin{smallmatrix}0\\1\end{smallmatrix}\bigr]_q = 0$. No $2$-dimensional subspace of $\mathbb{F}_q^2$ is totally isotropic, so the edge set of $\mathcal{E}$ is empty, the neighborhood of every $1$-space $X$ is $X$ itself (dimension $1 = (v - 2) + 1$, corresponding to $0$-regularity) rather than the hyperplane $X^\perp = X$ formed by the totally isotropic planes through $X$ (which is empty), and the expression $\mu - 2$ is $-2 < 0$ (so $\mu - 2$ is undefined as a non-negative intersection parameter).
- **Lean counterexample**: `Papers.arxiv_2105_14525.symplectic_fin2_zmod2_counterexample` in `ExamplesAndDesigns.lean` exhibits `B := LinearMap.BilinForm.skewSymmFinTwo (ZMod 2)` on `Fin 2 → ZMod 2`, verifying `B.IsAlt`, `B.Nondegenerate`, `Even (Module.finrank (ZMod 2) (Fin 2 → ZMod 2))`, `Nontrivial (Fin 2 → ZMod 2)`, `(QGraph.ofSymplecticForm B).edgeSet = ∅`, empty union of isotropic planes through every $1$-space `X`, and `qBinom (Fintype.card (ZMod 2)) (2 - 2) 1 = 0 < 2`.
- **Formalized statement**: `Papers.arxiv_2105_14525.QGraph.isSRGWith_ofSymplecticForm` (`ExamplesAndDesigns.lean`) requires `4 ≤ v` (`Even v` then follows automatically from the existence of a nondegenerate alternating form via `NullPolarity.even_finrank`), and is witnessed on `Fin 4 → ZMod 2` by `symplectic_fin4_zmod2_isSRGWith_and_design`.

---

### 3. Missing non-completeness and positivity hypotheses in Theorem `thm:design` (`main.tex`, lines 264–270)

- **Compiled statement**: If $\mathcal{E} \in \mathrm{SRG}(v, k, \mu - 2, \mu; q)$ with vertex set $V$, then the set $\mathcal{B}_{\mathcal{E}} := \{N_{\mathcal{E}}(X) \mid X \in V\}$ of all neighborhoods determines a $2$-$(v, k + 1, \mu; q)$ design with point set $V$.
- **Boundary omission**: Exactly as in Item 1, the complete $q$-ary graph on $\mathbb{F}_q^v$ ($v \ge 2$) belongs to $\mathrm{SRG}(v, v - 1, [v]_q - 2, \mu; q)$ for any choice of $\mu$ (Remark/Example `ex:completegraph`, lines 238–242). Taking $\mu = [v]_q$ yields $\mathcal{E} \in \mathrm{SRG}(v, v - 1, \mu - 2, \mu; q)$, yet every vertex has neighborhood $N_{\mathcal{E}}(X) = \mathbb{F}_q^v$, so $\mathcal{B}_{\mathcal{E}} = \{\mathbb{F}_q^v\}$ has cardinality $1 \ne [v]_q$ and every $2$-dimensional subspace lies in $1$ block rather than $\mu = [v]_q$ blocks. Likewise $\mu < 2$ fails when $\mu - 2$ is interpreted over $\mathbb{N}$ (e.g., $\mu = 0$ on an edgeless graph gives $k = 0$ and $1$-dimensional neighborhoods that contain no $2$-dimensional subspace).
- **Lean counterexample**: `Papers.arxiv_2105_14525.complete_fin3_zmod2_counterexample` in `ExamplesAndDesigns.lean` exhibits `QGraph.complete (ZMod 2) (Fin 3 → ZMod 2)` with `(v, k, l, μ) = (3, 2, 5, 7)`, proving `E.IsSRGWith 3 2 (7 - 2) 7`, `#(E.neighborhoodSubspaceBlocks) = 1`, and `¬ Submodule.IsSubspaceDesign 2 3 3 7 E.neighborhoodSubspaceBlocks`.
- **Formalized statement**: `Papers.arxiv_2105_14525.QGraph.IsSRGWith.isSymmetricSubspaceDesign_neighborhoodSubspaceBlocks` (`ExamplesAndDesigns.lean`) adds `hμ : 2 ≤ μ` and `hkv : k + 1 < v`, and proves the stronger symmetric $2$-$(v, k + 1, \mu; q)$ design property (jointly witnessed on `Fin 4 → ZMod 2` by `symplectic_fin4_zmod2_isSRGWith_and_design`).

## Source & Attribution

- **Title**: *q-analogs of strongly regular graphs*
- **Author(s)**: Michael Braun, Dean Crnković, Maarten De Boeck, Vedrana Mikulić Crnković, Andrea Švob
- **Copyright**: Copyright © 2024 Michael Braun, Dean Crnković, Maarten De Boeck, Vedrana Mikulić Crnković, Andrea Švob (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.14525 (`arXiv:2105.14525v2`); DOI: https://doi.org/10.1016/j.laa.2023.11.001; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes 100% of the compiled mathematical content of `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). In particular:

- **Classical background (Section 2)**: `SimpleGraph`, $1$- and $2$-subset identifications, closed neighborhoods and their graph-as-map correspondence, regular and strongly regular graphs, the standard parameter identity, neighborhood symmetric $2$-designs, and `RG(v, 1) = SRG(v, 1, 0, 0)`.
- **$q$-ary strongly regular graphs (Section 3)**: `QGraph`, projective-line correspondence, neighborhoods, $k$-regularity `RG(v, k; q)` and its map equivalence, `SRG(v, k, \lambda, \mu; q)`, the parameter equation, the $q \to 1$ specialization, complete $q$-ary graphs, spread $q$-ary graphs and `RG(v, 1; q) = SRG(v, 1, q - 1, 0; q)`, symplectic polarity $q$-ary graphs, $t$-$(v, k, \lambda; q)$ subspace designs, the neighborhood $2$-design theorem, and projections to classical $2$-$([v]_q, [k]_q, \lambda)$ block designs and classical strongly regular graphs.
- **Classification (Section 4)**: the three-family parameter reduction, the symplectic characterization via a characteristic-free proof of the null polarity representation theorem, the full nonexistence proof of `SRG(5, 2, q - 1, 1; q)` via the bipartite incidence graph and rational-trace spectrum (proving the Feit–Higman $(q, q)$ generalized pentagon exclusion directly under standard Lean axioms), and the main classification theorem.
- **Statement discrepancies**: Three boundary omissions (`k + 1 < v` and `2 \le \mu` for classical and $q$-ary neighborhood designs, and `4 \le v` for symplectic polarity $q$-ary graphs) are documented with compiling finite counterexamples and amended statements in `## Formalization Notes`.

## Module Map

### Shared Mathematical Prerequisites (`PaperLib/`)

- [`PaperLib/LinearAlgebra/BilinearForm/NullPolarity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/BilinearForm/NullPolarity.lean): Characteristic-free null polarity predicate (`LinearMap.BilinForm.IsNullPolarity`), representation by a nondegenerate alternating bilinear form (`LinearMap.BilinForm.exists_isAlt_nondegenerate_of_isNullPolarity`), even-dimension corollary (`LinearMap.BilinForm.IsNullPolarity.even_finrank`), isotropic-plane union description in dimension $\ge 4$, and finite benchmarks on `Fin 4 -> ZMod 2` and `Fin 3 -> ZMod 2`.
- [`PaperLib/Combinatorics/BlockDesign/SubspaceDesign.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/BlockDesign/SubspaceDesign.lean): $t$-$(v, k, \lambda; q)$ subspace designs (`Submodule.IsSubspaceDesign`, `Submodule.IsSymmetricSubspaceDesign`), linear-equivalence transport, complete Grassmannian designs, and projective reduction to classical `Finset.IsTDesign` / `Finset.IsSymmetricBIBD` on `ℙ F W` (`Submodule.IsSubspaceDesign.isTDesign_projectiveBlockFamily`).

### Paper Modules (`Papers/arxiv_2105_14525/`)

- [`Papers/arxiv_2105_14525.lean`](Papers/arxiv_2105_14525/): Root umbrella re-exporting all six paper modules in `namespace Papers.arxiv_2105_14525`.
- [`Papers/arxiv_2105_14525/StronglyRegular.lean`](Papers/arxiv_2105_14525/StronglyRegular.lean): Section 2 classical simple-graph definitions, closed neighborhoods, regularity, strongly regular parameter identity (`standard_equation`), neighborhood design theorem (`isSymmetricBIBD_neighborhoodDesignBlocks`), `C_4` joint witness, and `K_4` boundary counterexample.
- [`Papers/arxiv_2105_14525/QGraph.lean`](Papers/arxiv_2105_14525/QGraph.lean): `QGraph` definition, projective-line correspondence, neighborhoods, `QGraph.IsRegular` / `QGraph.IsRGWith`, map equivalence (`regularQGraphEquivMap`), `QGraph.IsSRGWith`, classical projection (`QGraph.IsSRGWith.projGraph_isSRGWith`), $q$-ary parameter identity (`QGraph.IsSRGWith.param_eq`), and $q \to 1$ check (`qParam_eq_at_one`).
- [`Papers/arxiv_2105_14525/ExamplesAndDesigns.lean`](Papers/arxiv_2105_14525/ExamplesAndDesigns.lean): Complete $q$-ary graphs, spread $q$-ary graphs, `QGraph.isRGWith_one_iff_isSRGWith`, symplectic polarity $q$-ary graphs (`QGraph.isSRGWith_ofSymplecticForm`), $2$-$(v, k + 1, \mu; q)$ neighborhood designs (`QGraph.IsSRGWith.isSymmetricSubspaceDesign_neighborhoodSubspaceBlocks`), `Fin 2 -> ZMod 2` and `Fin 3 -> ZMod 2` boundary counterexamples, and `Fin 4 -> ZMod 2` spread and symplectic witnesses.
- [`Papers/arxiv_2105_14525/NonexistenceFive.lean`](Papers/arxiv_2105_14525/NonexistenceFive.lean): Bipartite incidence graph (`QGraph.incidenceGraph`), $(q+1)$-regularity, $4$-/$6$-/$8$-cycle exclusion, exact point-point and point-line distances, diameter `5`, girth `10`, and rational-trace nonexistence of `SRG(5, 2, q - 1, 1; q)` (`not_isSRGWith_five_two`).
- [`Papers/arxiv_2105_14525/ParameterClassification.lean`](Papers/arxiv_2105_14525/ParameterClassification.lean): Three-family parameter trichotomy (`srg_numbers`), one-or-all hyperplane incidence (`edge_le_or_finrank_inf_eq_one`), null-polarity verification (`isNullPolarity_neighborSubmodule_of_isSRGWith`), and symplectic characterization (`eq_ofSymplecticForm_of_isSRGWith`).
- [`Papers/arxiv_2105_14525/Classification.lean`](Papers/arxiv_2105_14525/Classification.lean): Main classification theorem (`classification_qSRG`) and joint non-redundancy witness (`exists_both_classification_families_fin4_zmod2`).
- `## Formalization Notes`: Statement boundary notes with Lean 4 counterexamples and amended theorem statements.
