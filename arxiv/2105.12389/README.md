# Formalization of `arxiv-2105.12389`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Mingcai Ding, Xiaoliang Song, and Bo Yu, *An inexact proximal DC algorithm with sieving
strategy for rank constrained least squares semidefinite programming* (`arXiv:2105.12389v1`).

**Umbrella module**: `Papers.arxiv_2105_12389` (`Papers/arxiv_2105_12389.lean`)

## Source & Attribution

- **Title**: *An inexact proximal DC algorithm with sieving strategy for rank constrained least squares semidefinite programming*
- **Author(s)**: Mingcai Ding, Xiaoliang Song, Bo Yu
- **Copyright**: Copyright © 2021 Mingcai Ding, Xiaoliang Song, Bo Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.12389 (`arXiv:2105.12389v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Notes

Section 5 reports empirical Matlab 2020a experiments on the COIL-20, ORL, and YaleB datasets (Tables 1–3) together with heuristic parameter selections; the underlying mathematical identities and formulations in Section 5 (`` rescaling, `` RKHS kernel reduction, and `` PDCAe subproblem) are fully formalized.

## Module Architecture (`6,709` LOC across 6 leaf modules)

| Module | Lines | Scope (`manuscript.tex`, `arXiv:2105.12389v1`) |
| :--- | ---: | :--- |
| `Papers/arxiv_2105_12389/ExactPenalty.lean` | 1,378 | Sections 1, 2, and 5 (``–``, ``–``, ``, ``, ``): SDPP, graph/LSSDP/RCLSSDP equivalences, trace–Ky Fan penalty gap, exact penalty recovery, sharp $\varepsilon$-optimality (for all $n : \mathbb{N}$ and $c > 0$) + negative-$c$ counterexample, penalty monotonicity, Hilbert–Schmidt rescaling, and RKHS kernel SDPP |
| `Papers/arxiv_2105_12389/KyFanConjugate.lean` | 1,450 | Sections 3.1 and 4.2 (``, ``, ``, ``, ``, ``): scaled Ky Fan $r$-norm convexity/Lipschitzness, top-$r$ eigenspace subgradients, proper/closed/convex PSD-restricted Fenchel conjugate + unrestricted-subdifferential counterexample, semialgebraicity under standard Lean axioms, `IsSubdiffKLFun`, and Bolte–Sabach–Teboulle Uniformized KL + literal KL counterexamples |
| `Papers/arxiv_2105_12389/PrimalSubproblem.lean` | 554 | Sections 3.1 and 3.3 (``, ``–``, ``, ``–``): `dcFirstGrad`, `psdNormalCone` and limiting/Fréchet/indicator bridges, exact and $\Delta$-perturbed proximal DC subproblems, KKT and PSD-projection equivalences, and unique solvability |
| `Papers/arxiv_2105_12389/DualABCD.lean` | 1,053 | Sections 3.1–3.3 and 5.1 (``–``, ``, ``–``, line 440, ``): weak/strong duality, dual KKT system, ABCD `z`/`Y`-block updates, automatic first-KKT identity, Nesterov sequence, polar rank complementarity $\mathrm{rank}(Y^j) + \mathrm{rank}(U^{(j)}) \le d$, factored `sdppLinearOp`, reliable inexact trial projection and stopping tolerance, sharp HS-norm identity + cross-term counterexample, and closed-form PDCAe subproblem + unsquared-proximal counterexample |
| `Papers/arxiv_2105_12389/SubsequentialConvergence.lean` | 919 | Sections 3.1, 4, 4.1, and 4.2 (``, ``, ``, ``, ``, ``, ``): DC and $\varepsilon$-DC stationarity, `IsSIPDCASeq` trajectory predicate and unconditional existence, attained `restrictedIsometryConst` and spectral top-$r$/tail coercivity on $\mathcal{S}_+^d$, sufficient decrease, finite-serious-step convergence, and global subsequential stationarity |
| `Papers/arxiv_2105_12389/GlobalKLConvergence.lean` | 1,355 | Section 4.2 (``, ``, ``, ``): auxiliary merit functional `auxEnergyEReal`, semialgebraicity and KL property under standard Lean axioms, serious-step decrease, compact cluster set, linear subdifferential error bound, finite-length global convergence $\sum_k \lVert U^{k+1} - U^k \rVert_F < \infty$ to a DC stationary point, universal-rank counterexample, and intended-domain joint non-vacuity benchmark |

## Canonical Carriers & Joint Non-Vacuity Verification

- **Canonical shared carriers**: Symmetric matrices equipped with the Frobenius inner product are
  modeled on `Matrix.SymmFrobenius (Fin d)` with positive semidefinite cone
  `ProperCone.psdCone (Fin d)`, Euclidean observation targets on `EuclideanSpace ℝ (Fin p)`,
  singular-value Ky Fan sums on `LinearMap.kyFanSum`, convex subdifferentials on
  `TauCeti.subdifferential`, limiting subdifferentials and KL properties on
  `VariationalAnalysis.limitingSubdiff` / `VariationalAnalysis.HasLocalSubdiffKLAt` /
  `TauCeti.IsDesingularizingOn`, and RKHS feature maps in arbitrary (possibly infinite-dimensional)
  real inner product spaces `[NormedAddCommGroup H] [InnerProductSpace ℝ H]`.
- **Joint intended-domain non-vacuity (`Papers.arxiv_2105_12389.exists_joint_nonvacuous_sipdca_sdpp`)**:
  Constructs an explicit non-degenerate $2 \times 2$ rank-$1$ SDPP problem ($d = 2, r = 1, n = 5,
  p = 4$) from rational pairwise feature differences, with `A = sdppLinearOp τ`,
  `SatisfiesRIP 1 A` ($R_1 \le 207/625 < 1$), nonzero rank-$1$ initial matrix `U 0 ≠ 0`, antitone
  positive tolerances $\varepsilon_k = 1/(k + 1) \to 0$, and an explicit `IsSIPDCASeq` trajectory
  performing infinitely many serious steps, verifying that every hypothesis of Propositions 4.0.1
  and 4.2.1 and Theorems 4.1, 4.2, and 4.3 holds simultaneously.

## Formalization Notes

During formalization of `manuscript.tex` (`arXiv:2105.12389v1`),
several minor Case-1 formulations in intermediate statements were paired with compiling
standard-Lean-axioms counterexamples and sharp repaired theorems preserving all downstream results:

1. **Positivity hypothesis $0 < c$ in Proposition 2.0.2 (`manuscript.tex:175–181`,
   `arXiv:2105.12389v1`, ``, ``)**:
   Proposition 2.0.2 omits $0 < c$ (stated explicitly in Proposition 2.0.3 and Algorithms 1–3). For
   $c < 0$, $(J(\mathbf{U}_r) - J(\hat{\mathbf{U}}^*))/c \le 0 < \varepsilon$ holds automatically,
   while negative $c$ rewards larger rank-penalty gaps; at $d = 2, r = 1, n = 1, c = -1/10 < 0,
   \varepsilon = 1/2$ with isometric $\mathcal{A}$ and $\boldsymbol{b} = \mathcal{A}(\mathbf{I}_2)$,
   the unique global minimizer $\mathbf{U}_c^* = \frac{41}{40}\mathbf{I}_2$ violates both bounds in
   `\eqref{eq_9}` (`Papers.arxiv_2105_12389.exists_counterexample_prop_2_neg_penalty`). Under
   $0 < c$ and $0 < \varepsilon$, `Papers.arxiv_2105_12389.dclssdp_eps_optimal_of_pos_penalty`
   proves both conclusions for all $n : \mathbb{N}$.
2. **Universal-minimizer rank equality in the Section 2 Remark (`manuscript.tex:202–204`,
   `arXiv:2105.12389v1`, Remark after ``)**:
   While $\mathbf{U}_{\hat{c}}^*$ remains globally optimal of rank $\hat{r}$ at $c > \hat{c}$ and
   every global minimizer $\mathbf{U}_c^*$ at $c > \hat{c}$ satisfies $\mathrm{rank}(\mathbf{U}_c^*)
   \le r$ (`Papers.arxiv_2105_12389.rank_le_of_isMinOn_gt_penalty`), an *arbitrary* global
   minimizer at $c$ need not retain rank $\hat{r}$ when $\hat{r} < r$: on $3 \times 3$ matrices
   ($d = 3, p = 1, n = 1, r = 2, \hat{r} = 1, \hat{c} = 1, c = 2$) with $\mathcal{A} =
   \mathrm{sdppLinearOp}(e_0) \ne 0$ and $\boldsymbol{b} = e_0 \ne 0$, both $e_0 e_0^\top$ (rank $1$)
   and $e_0 e_0^\top + e_1 e_1^\top$ (rank $2$) globally minimize $J_{c'}$
   (`Papers.arxiv_2105_12389.exists_counterexample_remark_universal_rank_eq`).
3. **Cross-term factor $2$ in the dimension-reduced Hilbert–Schmidt norm identity
   (`manuscript.tex:440`, `arXiv:2105.12389v1`, Section 3.3)**:
   Line 440 omits the factor $2$ in the inner-product expansion $\lVert S - T \rVert_F^2 =
   \lVert S \rVert_F^2 + \lVert T \rVert_F^2 - 2\langle S, T \rangle$ (evaluated on
   $\mathcal{S}^d$ rather than $\mathbb{R}^{d^2}$), which fails at $d = 1, p = 1, n = 2,
   \alpha = 1/2$ (`Papers.arxiv_2105_12389.exists_counterexample_line_440_hs_norm`). The sharp
   identity with factor $2$ is proved in `Papers.arxiv_2105_12389.hilbertSchmidtNorm_inexactPerturbOp`.
4. **PSD-restricted conjugate subdifferential reciprocity (`manuscript.tex:642–650`,
   `arXiv:2105.12389v1`, ``, ``)**:
   Because `\eqref{eq_55}` defines $f_2^*(\mathbf{W}) = \sup_{\mathbf{U} \in \mathcal{S}_+^d}
   \{\langle \mathbf{W}, \mathbf{U} \rangle - f_2(\mathbf{U})\}$, it is the Fenchel conjugate of
   $f_2 + \delta_{\mathcal{S}_+^d}$ (`dcSecondCone`) rather than unconstrained $f_2$, so literal
   unrestricted Fenchel–Young equality and subdifferential reciprocity fail at $d = 1, r = 1, c = 1$
   with $\mathbf{W} = -2\mathbf{I}_1$, $\mathbf{U} = 0$, and $\mathbf{U}' = -\mathbf{I}_1$
   (`Papers.arxiv_2105_12389.exists_counterexample_eq_56_unrestricted_subdiff`). The valid
   Fenchel–Moreau theory for `dcSecondCone` and `dcSecondConj` is proved in
   `Papers.arxiv_2105_12389.fenchel_young_dcSecondConj`,
   `Papers.arxiv_2105_12389.fenchel_young_dcSecondConj_eq_iff`,
   `Papers.arxiv_2105_12389.mem_subdifferential_dcSecondCone_iff_conj`, and
   `Papers.arxiv_2105_12389.dcSecondSubdiff_subset_subdifferential_dcSecondCone`.
5. **Strict level-set bounds and open-left $C^1$ domain in KL Definition 4.2 (`manuscript.tex:614–626`,
   `arXiv:2105.12389v1`, $\mathbf{\Xi}_a$ and ``)**:
   Line 618 writes $\varphi \in C^1([0, a))$ (excluding standard $s^{1-\theta}$ desingularizers) and
   line 624 writes non-strict bounds $h(\bar{\boldsymbol{u}}) \le h(\boldsymbol{u}) \le
   h(\bar{\boldsymbol{u}}) + a$, which include $\boldsymbol{u} = \bar{\boldsymbol{u}}$ and fail
   at any critical point such as $\bar{u} = 0$ for $h(x) = x^2$
   (`Papers.arxiv_2105_12389.not_literal_def_3_at_critical_pt`). The sharp characterization with
   strict bounds on $(0, a)$ is proved in `Papers.arxiv_2105_12389.hasLocalSubdiffKLAt_iff_infDist`.
6. **Tubular neighborhood and strict level-set bounds in the Uniformized KL Lemma
   (`manuscript.tex:628–635`, `arXiv:2105.12389v1`, ``, ``)**:
   Lines 634–635 specify $\{\boldsymbol{u} \mid \mathrm{dist}(0, \partial h(\boldsymbol{u})) <
   \varepsilon \text{ and } h(\bar{\boldsymbol{u}}) \le h(\boldsymbol{u}) \le
   h(\bar{\boldsymbol{u}}) + a\}$ rather than the Bolte–Sabach–Teboulle tubular neighborhood
   $\{\boldsymbol{u} \mid \mathrm{dist}(\boldsymbol{u}, \mathbf{\Gamma}) < \varepsilon \text{ and }
   h(\bar{\boldsymbol{u}}) < h(\boldsymbol{u}) < h(\bar{\boldsymbol{u}}) + a\}$ used later in
   `` (`manuscript.tex:747–750`); the literal form fails at $u = \bar{u} = 0$ for
   $h(x) = x^2$, $\mathbf{\Gamma} = \{0\}$
   (`Papers.arxiv_2105_12389.not_literal_lemma_1_uniformized_kl`). The sharp Bolte–Sabach–Teboulle
   lemma is proved in `Papers.arxiv_2105_12389.uniformized_kl_on_compact`.
7. **Squared proximal penalty and adjoint in the PDCAe subproblem (`manuscript.tex:858–862`,
   `arXiv:2105.12389v1`, ``)**:
   Line 859 prints $\frac{L}{2}\lVert \mathbf{U} - \tilde{\mathbf{U}}^k \rVert_F$ (omitting `^2`),
   $\mathcal{S}_+^n$ for $\mathcal{S}_+^d$, and $\mathcal{A}(\mathcal{A}(\tilde{\mathbf{U}}^k) -
   \boldsymbol{b})$ without the adjoint `*` (plus $\tilde{\mathbf{U}}^k$ on the RHS of line 861),
   while line 862 states the closed-form minimizer of the squared proximal objective; the literal
   unsquared objective fails to be minimized by the line-862 candidate at $d = 1, p = 1, n = 1,
   c = 1, L = 1, \mathcal{A} = 0, \boldsymbol{b} = 0, \tilde{\mathbf{U}} = 0, \mathbf{W} =
   2\mathbf{I}_1$ (`Papers.arxiv_2105_12389.exists_counterexample_eq_72_unsquared`). The sharp
   squared-proximal characterization and unique solvability are proved in
   `Papers.arxiv_2105_12389.isMinOn_pdcaeSubprobObj_psdCone_iff` and
   `Papers.arxiv_2105_12389.existsUnique_isMinOn_pdcaeSubprobObj_psdCone`.
8. **Minor display differences in `` (`manuscript.tex:666`) and ``
   (`manuscript.tex:159`)**:
   Line 666 prints $+\frac{\kappa\alpha}{2}\lVert \mathbf{U}^{k_l} - \mathbf{U}^{k_{l-1}} \rVert_F^2$
   whereas the proof at line 730 establishes the sharp negative decrease
   $-\frac{\kappa\alpha}{2}\lVert \mathbf{U}^{k_l} - \mathbf{U}^{k_{l-1}} \rVert_F^2$; both the sharp
   bound (`IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_succ_sub_le`) and its literal weakening
   (`IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_succ_sub_le_pos`) are proved. Line 159 omits the
   positive factor $1/n$ present in `\eqref{eq_4}`, `\eqref{eq_6}`, and `\eqref{eq_8}`;
   `lssdpObj_isMinOn_rclssdpFeasible_iff_unscaledLssdpObj` proves exact minimizer equivalence for
   all $n > 0$.
