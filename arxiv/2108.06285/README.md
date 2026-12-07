# A Geometric Approach to Spectrum Interlacing (`arXiv:2108.06285`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ricardo S. Leite and Carlos Tomei, *A geometric approach to spectrum interlacing* (`arXiv:2108.06285`; published in *Journal of Mathematical Analysis and Applications* 518 (2023), 126605).

All mathematical definitions, intermediate propositions, and main theorems of the compiled manuscript are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside the namespace `Papers.arxiv_2108_06285`.

## Formalization Notes

All compiled mathematical statements in Ricardo S. Leite and Carlos Tomei, *A geometric approach to spectrum interlacing* (`interlacing.tex`, `arXiv:2108.06285`), are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor statement discrepancies in the compiled source text were identified during formalization and repaired with sharp statements and explicit Lean counterexamples.

### 1. Sign constraint $c > 0$ in the converse of Cauchy's interlacing theorem (``)

- **Source location**: `interlacing.tex`, Section 1, Theorem `` (line 174): *"For a sequence $\{\mu_j\}$ interlacing $\{\lambda_k\}$, there exist $v \in \mathbb{C}^n$ and $c > 0$ for which the eigenvalues of $T = T(v, c)$ are $\{\mu_j\}$."*
- **Note**: Because the trace of the bordered matrix $T(v, c)$ equals $\operatorname{tr}(S) + c = \sum_{k=1}^n \lambda_k + c$, any realization of $\{\mu_j\}_{j=1}^{n+1}$ as the spectrum of $T(v, c)$ uniquely determines the corner entry as
  $$c = \sum_{j=1}^{n+1} \mu_j - \sum_{k=1}^n \lambda_k \in \mathbb{R},$$
  which need not be positive when $\sum_{j=1}^{n+1} \mu_j \le \sum_{k=1}^n \lambda_k$.
- **Lean counterexample**: `Papers.arxiv_2108_06285.cauchy_converse_pos_c_counterexample` in [`InverseInterlacingConverse.lean`](Papers/arxiv_2108_06285/InverseInterlacingConverse.lean) takes $n = 1$, $S = (0) \in \mathbb{C}^{1 \times 1}$ ($\lambda_1 = 0$), and $\mu = (-2, 0)$, which satisfies the interlacing inequalities $-2 \le 0 \le 0$, and proves that no $v \in \mathbb{C}^1$ and $c > 0$ satisfy $\sigma_o(T(v, c)) = (-2, 0)$ (every realization has $c = -2$).
- **Formalized statement**: `Papers.arxiv_2108_06285.cauchy_interlacing_converse` in [`InverseInterlacingConverse.lean`](Papers/arxiv_2108_06285/InverseInterlacingConverse.lean) proves the existence of $v \in \mathbb{K}^n$ and $c \in \mathbb{R}$ for every interlacing tuple $\mu \in \mathcal{P}_G(\lambda)$ and every Hermitian matrix $S$.

### 2. Fiber dimension count in Theorem `` (2)

- **Source location**: `interlacing.tex`, Section 1, Theorem `` item (2) (line 256): *"If $\mathbb{K} = \mathbb{R}$, a point $\mu \in \mathcal{P}_F$ belonging to exactly $k$ faces has $2^{n-k}$ preimages under $\hat F$ or $\hat G$. If $\mathbb{K} = \mathbb{C}$, for both functions the preimages of $\mu$ form a product of $n - k - 1$ circles: a torus."*
- **Note**:
  1. For $\mathbb{K} = \mathbb{C}$, as noted in the proof in Section 5 (line 819), each nonzero coordinate of $v = F^{-1}(\mu)$ in the eigenbasis $\mathcal{Q}$ contributes an independent circle factor $S^1$ to the fiber $\mathrm{abs}_Q^{-1}(v)$. Thus, when $v$ has $m$ zero coordinates (so $n - m$ nonzero coordinates), the complex fiber is homeomorphic to the $(n - m)$-torus $(S^1)^{n - m}$ rather than $(S^1)^{n - k - 1}$; in particular, for an interior point $\mu \in \operatorname{int}(\mathcal{P}_F)$ ($k = m = 0$), the fiber is an $n$-torus $(S^1)^n$ rather than an $(n - 1)$-torus.
  2. Moreover, the exponent is $n - m$ where $m = \#\{i : \lambda_i \in \sigma(T)\} = \#\{i : v \in E_i\}$ is the number of orthant faces $E_i$ containing $v$, rather than the number $k$ of polytope facets containing $\mu$: along crease intersections where $\mu_i = \mu_{i+1} = \lambda_i$ (for $i > 1$ in $\mathcal{P}_F$, or any $i$ in $\mathcal{P}_G$), $\mu$ lies simultaneously on two facets of the target polytope while $v$ lies on a single orthant face $E_i$ ($k > m$). Off crease intersections (when $\mu$ has no repeated eigenvalue $\lambda_i$), $m = k$, giving $2^{n-k}$ preimages over $\mathbb{R}$ and an $(n - k)$-torus over $\mathbb{C}$.
- **Lean counterexample**: `Papers.arxiv_2108_06285.teoremadois_complex_fiber_dim_counterexample` in [`ExtensionsAndFibers.lean`](Papers/arxiv_2108_06285/ExtensionsAndFibers.lean) takes $n = 2$, $S = \operatorname{diag}(0, 1)$, and $\mu = (1/2, 2) \in \operatorname{int}(\mathcal{P}_F)$ ($k = 0$ facets), and constructs an explicit homeomorphism from the complex fiber $\hat F^{-1}(\mu) \subset \mathbb{C}^2$ onto $(S^1)^2$.
- **Amended theorems**: `Papers.arxiv_2108_06285.card_preimage_mapF_real`, `Papers.arxiv_2108_06285.card_preimage_mapG_real`, `Papers.arxiv_2108_06285.homeomorph_preimage_mapF_complex`, `Papers.arxiv_2108_06285.homeomorph_preimage_mapG_complex`, and the off-crease specialization `Papers.arxiv_2108_06285.zeroCoordCount_eq_polytopeFFaceCount_of_strictMono` in [`ExtensionsAndFibers.lean`](Papers/arxiv_2108_06285/ExtensionsAndFibers.lean).

## Source & Attribution

- **Title**: *The geometry of spectral interlacing* (arXiv title: *A geometric approach to spectrum interlacing*)
- **Author(s)**: Ricardo S. Leite, Carlos Tomei
- **Copyright**: Copyright © 2021–2023 Ricardo S. Leite, Carlos Tomei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06285 (`arXiv:2108.06285v2`); DOI: https://doi.org/10.1016/j.jmaa.2022.126605; *Journal of Mathematical Analysis and Applications* 518 (2023), 126605
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

- **Rank-one perturbations and bordered matrices (`Defs.lean`, `ForwardInterlacing.lean`)**: Formalizes the rank-one perturbation $T(v) = S + v \otimes v$, the bordered Hermitian matrix $T(v, c)$, unitary eigenbasis positive orthants $\mathcal{O}_Q$, the orthant fold $\operatorname{abs}_Q : \mathbb{K}^n \to \mathcal{O}_Q$, the interlacing parallelotopes $\mathcal{P}_F$ and $\mathcal{P}_G$, their trace and Hilbert–Schmidt slices $\mathcal{P}_F^r$, $\mathcal{P}_G^c$, and $\mathcal{P}_G^{r, c}$, and the forward directions of standard interlacing and Cauchy's interlacing theorem.
- **Nonlinear-analysis homeomorphism criterion (`RealAnalysisLemma.lean`)**: Proves the global homeomorphism and interior $C^k$ diffeomorphism lemma (``) for proper maps between closed convex subsets of finite-dimensional real normed spaces whose interior restriction is a local diffeomorphism avoiding the target frontier and whose boundary restriction is a homeomorphism.
- **Simple eigenvalue calculus and boundary creasing (`SimpleEigenvalueCalculus.lean`, `BoundaryReduction.lean`)**: Proves local $C^k$ regularity and the Hellmann–Feynman derivative formula for simple eigenvalues of smooth families of real symmetric matrices via the implicit function theorem, together with orthant face embeddings, decoupled-coordinate eigenvalue insertion, and the two-branch creasing formulas for $F$ and $G$ on orthant faces.
- **Regularity and global homeomorphisms (`RankOneRegularity.lean`, `RankOneHomeomorphism.lean`, `BorderedRegularity.lean`, `BorderedHomeomorphism.lean`)**: Verifies spectral coincidence criteria, properness, and invertibility of the interior Jacobians (``, ``, ``, ``, ``), and proves inductively that $F : \mathcal{O}_Q \to \mathcal{P}_F$, $G : \mathcal{O}_Q \times \mathbb{R} \to \mathcal{P}_G$, and their slice restrictions $F^r$, $G^c$, and $G^{r, c}$ are homeomorphisms and interior diffeomorphisms (``).
- **General converse interlacing and fiber structure (`InverseInterlacingConverse.lean`, `ExtensionsAndFibers.lean`)**: Deduces the converse directions of both standard rank-one interlacing and Cauchy's interlacing theorem for arbitrary Hermitian matrices (including repeated eigenvalues) via perturbative approximation, characterizes the fibers of the extended maps $\hat F$ and $\hat G$ on $\mathbb{R}^n$ and $\mathbb{C}^n$ (``), and establishes sharp statements and explicit counterexamples for the two minor statement discrepancies documented in `## Formalization Notes`.

## Source-to-Module Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (setup) & Sections 3–4 (polytopes, maps) | [`Defs.lean`](Papers/arxiv_2108_06285/Defs.lean) | `rankOnePerturb`, `borderedMatrix`, `IsEigenbasisMatrix`, `positiveOrthant`, `absOrthant`, `polytopeF`, `polytopeG`, `polytopeFr`, `polytopeGc`, `polytopeGrc`, `mapF`, `mapG`, `tildeF`, `tildeG` |
| Section 1 (``, `` forward) | [`ForwardInterlacing.lean`](Papers/arxiv_2108_06285/ForwardInterlacing.lean) | `tildeF_mem_polytopeF_of_mono`, `standard_interlacing_forward`, `cauchy_interlacing_forward`, `mapF_mem_polytopeFr`, `mapG_mem_polytopeGc`, `mapG_mem_polytopeGrc` |
| Section 2 (``) | [`RealAnalysisLemma.lean`](Papers/arxiv_2108_06285/RealAnalysisLemma.lean) | `isProperMap_domRestrict_of_isBounded_preimage`, `homeomorph_of_proper_localDiffeo` |
| Section 3–4 (simple eigenvalue derivatives) | [`SimpleEigenvalueCalculus.lean`](Papers/arxiv_2108_06285/SimpleEigenvalueCalculus.lean) | `contDiffAt_eigenvaluesInc_of_simple`, `hasFDerivAt_eigenvaluesInc_of_simple`, `eigenvectorCoordEquivOfSimple` |
| Section 3–4 (orthant faces & creasing) | [`BoundaryReduction.lean`](Papers/arxiv_2108_06285/BoundaryReduction.lean) | `orthantFaceHomeomorph`, `eigenvaluesInc_insert_of_zero_rowCol`, `tildeF_insertZero_zero`, `tildeF_insertZero_succ_of_le`, `tildeF_insertZero_succ_of_ge`, `tildeG_insertZero_of_le`, `tildeG_insertZero_of_ge` |
| Section 3 (``, ``, ``) | [`RankOneRegularity.lean`](Papers/arxiv_2108_06285/RankOneRegularity.lean) | `tildeF_eq_lambda_iff`, `tildeF_mem_interior_polytopeF_of_mem_interior`, `isProperMap_tildeF`, `contDiffOn_tildeF_interior`, `isInvertible_fderiv_tildeF` |
| Section 3 (`` for $F, F^r$) | [`RankOneHomeomorphism.lean`](Papers/arxiv_2108_06285/RankOneHomeomorphism.lean) | `tildeFHomeomorph`, `mapFHomeomorph`, `mapFRealInteriorHomeomorph`, `mapFrHomeomorph` |
| Section 4 (``, ``) | [`BorderedRegularity.lean`](Papers/arxiv_2108_06285/BorderedRegularity.lean) | `tildeG_eq_lambda_iff`, `tildeG_mem_interior_polytopeG_of_mem_interior`, `isProperMap_tildeG`, `contDiffOn_tildeG_interior`, `isInvertible_fderiv_tildeG` |
| Section 4 (`` for $G, G^c, G^{r,c}$) | [`BorderedHomeomorphism.lean`](Papers/arxiv_2108_06285/BorderedHomeomorphism.lean) | `tildeGHomeomorph`, `mapGHomeomorph`, `mapGRealInteriorHomeomorph`, `mapGcHomeomorph`, `mapGrcHomeomorph` |
| Section 1 (``, `` converse) | [`InverseInterlacingConverse.lean`](Papers/arxiv_2108_06285/InverseInterlacingConverse.lean) | `standard_interlacing_converse`, `cauchy_interlacing_converse`, `cauchy_converse_pos_c_counterexample` |
| Section 5 (``) | [`ExtensionsAndFibers.lean`](Papers/arxiv_2108_06285/ExtensionsAndFibers.lean) | `mapF_eq_iff_absOrthant_eq`, `mapG_eq_iff_absOrthant_eq`, `card_preimage_mapF_real`, `card_preimage_mapG_real`, `homeomorph_preimage_mapF_complex`, `homeomorph_preimage_mapG_complex`, `teoremadois_complex_fiber_dim_counterexample` |
