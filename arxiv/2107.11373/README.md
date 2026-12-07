# Cardinality-Constrained Structured Data-Fitting Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and structured optimization formulations in
Zhenan Fan, Huang Fang, and Michael P. Friedlander, *"Cardinality-constrained structured
data-fitting problems"*, `arXiv:2107.11373v2` (2021-07-23).

## Formalization Notes

Notes on mathematical statements and proof steps in Zhenan Fan, Huang Fang, and Michael P.
Friedlander, *"Cardinality-constrained structured data-fitting problems"*, `arXiv:2107.11373v2`,
together with the corresponding counterexample and amended theorem declarations in
`namespace Papers.arxiv_2107_11373` (all verified under standard Lean axioms).

1. **Table 1, Row 1 (Section 3) — Nonnegative Orthant Atomic Support**:
   - **Source statement**: For $\mathcal{A} = \mathrm{cone}(\{e_1, \dots, e_n\}) = \mathbb{R}^n_+$,
     Table 1 lists $\gamma_{\mathcal{A}}(x) = \delta_{\mathbb{R}^n_+}(x)$ and
     $\mathrm{supp}_{\mathcal{A}}(x) = \mathrm{cone}(\{e_i \mid x_i > 0\})$.
   - **Observation & counterexample**: Because $\mathcal{A} = \mathbb{R}^n_+$ is already a cone,
     $\gamma_{\mathcal{A}}(x) = 0$ for every $x \in \mathbb{R}^n_+$. Under Definition 1
     (Section 3), an atomic support $S \subseteq \mathcal{A}$ of $x$ requires a finite sum
     $x = \sum_{a \in S} c_a a$ with $c_a > 0$ and $\sum_{a \in S} c_a = \gamma_{\mathcal{A}}(x) = 0$,
     which forces $S = \emptyset$ and $x = 0$. Consequently, no nonzero $x \in \mathbb{R}^n_+$
     admits an atomic support (`not_exists_isAtomicSupport_nonnegCanonicalCone` in
     `CommonAtoms.lean`).
   - **Formalization**: Every nonzero $x \in \mathbb{R}^n_+$ belongs to $\mathrm{cone}(\{e_i \mid x_i > 0\})$
     (`mem_cone_posSingle_of_forall_nonneg_ne_zero`), and every $x \in \mathbb{R}^n_+$ belongs to
     the $\mathbb{R}_{\ge 0}$-span of $\{e_i \mid x_i > 0\}$ (`mem_span_nnreal_posSingle_of_forall_nonneg`).

2. **Table 1, Row 4 (Section 3) — Symmetric Rank-One Support Function**:
   - **Source statement**: For the symmetric rank-one dictionary
     $\mathcal{A} = \{v v^T \mid v \in \mathbb{R}^n,\ \|v\|_2 = 1\}$, Table 1 lists
     $\sigma_{\mathcal{A}}(Z) = \max\{\lambda_{\max}(Z), 0\}$.
   - **Observation & counterexample**: By definition (Section 3, Definition 2),
     $\sigma_{\mathcal{A}}(Z) = \sup_{a \in \mathcal{A}} \langle a, Z \rangle = \sup_{\|v\|_2 = 1} v^T Z v = \lambda_{\max}(Z)$
     for symmetric $Z$ (`supportFun_symmRankOneMatrixAtoms` in `MatrixAtoms.lean`), since
     $0 \notin \mathrm{conv}(\mathcal{A})$ (`not_zero_mem_convexHull_symmRankOneMatrixAtoms`). For
     $Z = -I_n$ ($n \ge 1$), $\sigma_{\mathcal{A}}(-I_n) = -1 \ne 0 = \max\{\lambda_{\max}(-I_n), 0\}$
     (`not_supportFun_symmRankOneMatrixAtoms_eq_max`).
   - **Formalization**: Adjoining the origin yields
     $\sigma_{\{0\} \cup \mathcal{A}}(Z) = \max\{\lambda_{\max}(Z), 0\}$
     (`supportFun_insert_zero_symmRankOneMatrixAtoms`).

3. **Corollary 15 (Section 6.2) — Optimal Singular-Value Gap**:
   - **Source statement**: Corollary 15 states that if dual iterates $Y^{(t)}$ for $(D_i)$
     ($i = 1, 2, 3$) satisfy $d_i(Y^{(t)}) - d_i(Y^*) \in \mathcal{O}(t^{-r})$ (written with
     rate exponent $\alpha > 0$ in the paper) and $\mathcal{A}$ is spectral, then Algorithm 1
     with tolerance $\epsilon > 0$ terminates in $\mathcal{O}(\epsilon^{-4/r})$ iterations.
   - **Observation & counterexample**: Propositions 13 and 14 require a strict singular-value gap
     $\sigma_1(M^*(Y)) > \sigma_{k+1}(M^*(Y))$. When $\sigma_1(M^*(Y^*)) = \sigma_{k+1}(M^*(Y^*))$
     at the dual optimum $Y^*$, dual iterates converging at rate $\mathcal{O}(t^{-2})$ ($r = 2$)
     may break the tie in an orthogonal singular direction at every iteration: on $2 \times 2$
     matrices with $k = 1$, $M = \mathrm{id}$, $f(W) = \tfrac{1}{2}\|W\|_F^2$,
     $B = \mathrm{diag}(2, 1)$, $\tau = 1$, data-fitting threshold $\alpha = 1$ in $(P)$
     (distinct from the Corollary 15 rate exponent $r = 2$), optimal pair
     $X^* = \mathrm{diag}(1, 0)$ and $Y^* = I_2$, and
     $Y^{(t)} = \mathrm{diag}(1 - (2(t+2)^2)^{-1}, 1)$, all stated hypotheses hold with dual gap
     $d_2(Y^{(t)}) - d_2(Y^*) \in \mathcal{O}(t^{-2})$, while the unique leading singular vector
     of $Y^{(t)}$ is $\pm e_2$, giving recovered objective $f(B - X^{(t)}) = 2 > 1 + 4^{-1}$
     for every $t \in \mathbb{N}$ (`not_coro_spectral_without_gap` in `SpectralRetrieval.lean`).
   - **Formalization**: Assuming $\sigma_1(M^*(Y^*)) > \sigma_{k+1}(M^*(Y^*))$ ensures via Weyl
     singular value perturbation that $\sigma_1(M^*(Y^{(t)})) - \sigma_{k+1}(M^*(Y^{(t)}))$ stays
     bounded away from zero for large $t$, yielding $\mathcal{O}(\epsilon^{-4/r})$ termination
     for all $\epsilon > 0$ across $i = 1, 2, 3$ (`coro_spectral₁`, `coro_spectral₂`,
     `coro_spectral₃`).

4. **Appendix A (Theorem 16 and Dual Derivations) — Sign and Sublevel/Infimum Conventions**:
   - **Source statement**: Theorem 16 writes
     $\inf_x \{f(Mx) + g(x)\} = \inf_y \{f^*(-y) + g^*(M^* y)\}$ without a leading minus sign on
     the dual infimum (whereas Problems $(D_1)$–$(D_3)$ use the standard sign $p_i^* = -d_i^*$).
     In the subsequent derivations of $(D_2)$ and $(D_3)$, Appendix A writes
     $\delta(x \mid \tau\mathcal{A})$ for $\{x \mid \gamma_{\mathcal{A}}(x) \le \tau\}$, and
     writes $\min_{\beta > 0}$ for the perspective infimum over $\beta > 0$.
   - **Observation & counterexample**: On $\mathbb{R}$ with $f(u) = \tfrac{1}{2}u^2$,
     $g(w) = \tfrac{1}{2}(w - 2)^2$, and $M = \mathrm{id}$, $\inf_x (f(x) + g(x)) = 1$ while
     $\inf_y (f^*(y) + g^*(-y)) = -1$ (`not_fenchel_inf_eq_pos_inf_on_real` in
     `DualDerivations.lean`). For $\mathcal{A} = \{-1, 1\} \subset \mathbb{R}$ and $\tau = 1$,
     $\{x \mid \gamma_{\mathcal{A}}(x) \le 1\} = [-1, 1] \ne \{-1, 1\} = \tau\mathcal{A}$
     (`sublevel_atomicGauge_ne_smul_atoms_fin_one`); and at $y = 0$ with $f(w) = \tfrac{1}{2}w^2$
     and $\alpha = 2^{-1}$, $\inf_{\beta > 0} \beta(f^*(0) + 2^{-1}) = 0$ is not attained by any
     $\beta > 0$ (`not_exists_pos_beta_attaining_dualObj₃_at_zero`).
   - **Formalization**: `fenchel_rockafellar_strong_duality` proves
     $\inf_x \{f(Mx) + g(x)\} = -\inf_y \{f^*(-y) + g^*(M^* y)\}$; `strong_duality₂` uses
     $\{x \mid \gamma_{\mathcal{A}}(x) \le \tau\}$ ($\tau\,\mathrm{conv}(\mathcal{A})$ for compact
     $\mathcal{A}$ with $0 \in \mathrm{conv}(\mathcal{A})$); and `strong_duality₃` formulates
     `dualObj₃` with `⨅ β > 0`.

5. **Appendix B (Proof of Theorem 5(a)) — Intermediate Step at $x_1^* = 0$**:
   - **Source statement**: In the proof of Theorem 5(a) in Appendix B, the derivation asserts
     $\sigma_{\mathcal{A}}(M^* y_1^*) = \lambda$ and
     $\mathcal{E}_{\mathcal{A}}(M^* y_1^*) \subseteq \mathcal{E}_{\mathcal{A}}(M^* y_1, \epsilon_1)$.
   - **Observation & counterexample**: Theorem 5(a) itself
     ($\mathrm{supp}_{\mathcal{A}}(x_1^*) \subseteq \mathcal{E}_{\mathcal{A}}(M^* y_1, \epsilon_1)$)
     holds unconditionally (`subset_approxExposedAtoms_epsTol₁` in `AtomIdentification.lean`)
     because $\mathrm{supp}_{\mathcal{A}}(0) = \emptyset$. When $x_1^* = 0$, however, $y_1^* = 0$
     can be optimal with $\sigma_{\mathcal{A}}(0) = 0 < \lambda$ and
     $\mathcal{E}_{\mathcal{A}}(0) = \mathcal{A} \not\subseteq \mathcal{E}_{\mathcal{A}}(M^* y_1, \epsilon_1)$
     (`not_exposedAtoms_subset_approxExposedAtoms_epsTol₁_at_zero`).
   - **Formalization**: Both intermediate relations hold whenever $x_1^* \ne 0$
     (`erealSupportFun_adjoint_eq_lam_of_isPrimalDualOpt₁` and
     `exposedAtoms_subset_approxExposedAtoms_epsTol₁_of_ne_zero`).

6. **Appendix C (Bounds on $\beta^*$) — Reciprocal Scaling $w = y / \beta$**:
   - **Source statement**: Substituting $w = y / \beta$ ($\beta > 0$) into $(D_3)$ (where
     $\sigma_{\mathcal{A}}(M^* y) \le 1$), the rescaled dual problem in Appendix C writes
     $\sigma_{\mathcal{A}}(M^* w) \le \beta$ and concludes that $(D_3)$ at $\beta^*$ corresponds
     to $(D_1)$ at $\lambda = \beta^*$ with bracket $\lambda_2 \le \beta^* \le \lambda_1$ (for
     $\lambda_2 < \lambda_1$).
   - **Observation & counterexample**: By positive homogeneity of $\sigma_{\mathcal{A}}$,
     $w = \beta^{-1} y$ transforms $\sigma_{\mathcal{A}}(M^* y) \le 1$ into
     $\sigma_{\mathcal{A}}(M^* w) \le \beta^{-1}$, corresponding to $(D_1)$ at
     $\lambda = (\beta^*)^{-1}$. On a 1-D quadratic problem with $\beta^* = 2^{-1}$, $w^* = 2$
     solves $(D_1)$ at $\lambda = 2$ rather than $\lambda = 2^{-1}$
     (`not_dual3_equiv_dual1_at_betaStar` in `DualDerivations.lean`).
   - **Formalization**: The reciprocal correspondence $\lambda = (\beta^*)^{-1}$, gradient identity
     $(\beta^*)^{-1} = \sigma_{\mathcal{A}}(M^* \nabla f(b - M x^*))$, and bracket bounds
     $\lambda_1^{-1} \le \beta^* \le \lambda_2^{-1}$ (for $\lambda_2 < \lambda_1$ with
     $\gamma_{\mathcal{A}}(x_{\lambda_1}) \le \gamma_{\mathcal{A}}(x^*) \le \gamma_{\mathcal{A}}(x_{\lambda_2})$)
     are proved in `dualFeas₃_iff_dualFeas₁_inv_smul`, `isPrimalDualOpt₁_inv_betaStar_of_isPrimalDualOpt₃`,
     `inv_betaStar_eq_supportFun_grad`, `betaStar_mem_Icc_of_primalOpt₁_brackets`, and
     `betaStar_mem_Icc_inv_supportFun_of_brackets`.

7. **Lemma 19 (Appendix F) — Nonemptiness and Closedness of $\widehat{\mathcal{A}}$**:
   - **Source statement**: Lemma 19 asserts that if
     $\mathrm{dist}(\mathrm{supp}_{\mathcal{A}}(x^*), \widehat{\mathcal{A}}) \le \xi$ for some
     $\xi > 0$, then there exists $\hat{x} \in \mathrm{cone}(\widehat{\mathcal{A}})$ such that
     $\|\hat{x} - x^*\|_2 \le \xi \gamma_{\mathcal{A}}(x^*)$, without explicitly assuming that
     $\widehat{\mathcal{A}}$ is nonempty and closed.
   - **Observation**: The proof selects, for each atom $a \in \mathrm{supp}_{\mathcal{A}}(x^*)$, a
     closest atom $\hat{a} \in \widehat{\mathcal{A}}$ attaining
     $\inf_{b \in \widehat{\mathcal{A}}} \|a - b\|_2$. Without nonemptiness and closedness of
     $\widehat{\mathcal{A}}$, this infimum need not be attained (for instance, when
     $\widehat{\mathcal{A}}$ is a nonempty open arc inside the $2 \times 2$ rank-one matrix atoms).
   - **Formalization**: `lemma_dist_to_sol` and `lemma_dist_to_sol_lp` (in
     `SpectralRetrieval.lean`) include the hypotheses `Ahat.Nonempty` and `IsClosed Ahat`, which
     guarantee infimum attainment and are automatically satisfied by the compact reduced spectral
     dictionary `reducedSpectralAtoms` in Proposition 14 (`prop_spectral₁`, `prop_spectral₂`,
     `prop_spectral₃`).

## Source & Attribution

- **Title**: *Cardinality-constrained structured data-fitting problems*
- **Author(s)**: Zhenan Fan, Huang Fang, Michael P. Friedlander
- **Copyright**: Copyright © 2021 Zhenan Fan, Huang Fang, Michael P. Friedlander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11373 (`arXiv:2107.11373v2`); arXiv math.OC (2021-07-23)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2107_11373/` are proved in `namespace Papers.arxiv_2107_11373`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms, zero megatheorems, and zero conjecture hypotheses.

- **Formalized mathematical content**: Every mathematical definition, optimization formulation,
  table entry, example model, lemma, proposition, theorem, corollary, and appendix proof in
  Sections 1–6, Section 7.3 (RPCA), and Appendices A–F of `arXiv:2107.11373v2` is formalized,
  together with concrete counterexamples and adjusted formulations for seven minor mathematical
  adjustments documented in `## Formalization Notes`.
- **Empirical benchmark boundary**: The empirical Julia benchmark tables and figures in Section 7
  (Sparco basis-pursuit runtimes in Tables 2–3, NOAA temperature subsampling curve in Figure 1a,
  and Yale B face deshadowing images in Figures 1b–1c) report numerical experiments rather than
  mathematical theorems and are outside formal theorem scope; the mathematical optimization models
  underlying all three experiments (BPDN in Example 6, LRMC in Example 11, and the RPCA sum-of-atoms
  gauge equivalence in Section 7.3) are formalized in `PolyhedralRetrieval.lean` and
  `MatrixApplications.lean`.

## Shared `PaperLib` Foundations

Reusable paper-independent convex-analytic foundations developed alongside this formalization live in
`PaperLib/Analysis/Convex/` (reusing canonical `Convex.supportFun` from
`PaperLib/Geometry/Convex/LpMinkowski/Basic.lean` and `Metric.directedHausdorffDist` from
`PaperLib/Topology/MetricSpace/HausdorffLp.lean`):

- `PaperLib/Analysis/Convex/AtomicGauge.lean`: extended-real support functions (`Convex.erealSupportFun`) bridged to `Convex.supportFun`, one-sided real polar sets (`Convex.realPolar`), exposed and `ε`-approximately exposed atoms, extended-real Minkowski gauges, atomic gauges (`Convex.atomicGauge`), atomic cardinalities (`Convex.atomicCard`), atomic supports (`Convex.IsAtomicSupport`), Fenchel conjugates of gauges and gauge sublevel indicators, compact sublevel sets, and optimal support exposure.
- `PaperLib/Analysis/Convex/SublevelPerspective.lean`: sublevel-perspective functionals (`Convex.sublevelPerspective`) and Fenchel conjugates of convex sublevel indicators via perspective minimization.

## Module Map (`Papers/arxiv_2107_11373/`)

| Module | Main Contents | Source Sections (`arXiv:2107.11373v2`) |
|:--- |:--- |:--- |
| `Defs.lean` | Main cardinality-constrained problem `(P)`, convex relaxations `(P₁)`–`(P₃)` and duals `(D₁)`–`(D₃)`, weak duality, blanket feasibility (Assumption 3), atomic operator norm `‖M‖_A`, tolerances `ε₁`–`ε₃`, top-`k` polyhedral cones/spans, centrosymmetry, `δ`-nondegeneracy (Definition 7), reduced cone recovery, and stopping criterion | §§1–5, §6.1, Alg. 1 |
| `CommonAtoms.lean` | Signed canonical unit vectors (`ℓ¹`/`ℓ^∞`) and nonnegative canonical cone (`ℝ^n_+`), support/gauge/cardinality/exposed-face formulas, and Table 1 Row 1 support counterexample | §3 (Table 1 Rows 1–2), §6.1 |
| `MatrixAtoms.lean` | Asymmetric and symmetric rank-one matrix dictionaries, nuclear norm and PSD trace gauges, spectral/max-eigenvalue support functions, Table 1 Row 4 counterexample & `{0} ∪ A` repair, and asymmetric/symmetric spectral essential cones | §3 (Table 1 Rows 3–4), §6.2 |
| `FrobBridge.lean` | Frobenius Hilbert-space linear isometry `toFrobLp` / `ofFrobLp` between `Matrix (Fin m) (Fin n) ℝ` and `EuclideanSpace ℝ (Fin m × Fin n)` with cone, gauge, cardinality, support, exposed-atom, support-function, and directed Hausdorff transfer lemmas | §6.2 |
| `AtomIdentification.lean` | Conjugate `(1 / L)`-strong convexity (Lemma 18), dual quadratic error bounds (including unconditional local error bound for infimal `(D₃)`), exact optimal support identification (Theorem 4), generalized approximate atom identification (Theorem 5a–c), and Appendix B `x₁^* = 0` boundary witness | §§4–5, App. B |
| `DualDerivations.lean` | Fenchel–Rockafellar strong duality (Theorem 16), gauge-polar conjugacy (Proposition 17), strong duality and attainment for `(P₁)`–`(D₃)`, reciprocal scaling `w = β⁻¹ • y`, and bisection bounds on `β^*` | §3, App. A, App. C |
| `PolyhedralRetrieval.lean` | Essential-cone inclusions, coordinate cone/span subproblems, `δ`-nondegenerate top-`k` identification (Proposition 8), `O(δ^{-2/r})` complexity (Corollary 9), centrosymmetric span recovery (Corollary 10), BPDN (Example 6), and 3-D underdetermined joint witness | §6, §6.1, Ex. 6, App. D |
| `SpectralRetrieval.lean` | Unconstrained and PSD-constrained spectral subproblems, truncated-SVD directed Hausdorff error bound (Proposition 13), conic Hausdorff approximation (Lemma 19), spectral objective error bound (Proposition 14), `2 × 2` gap-necessity counterexample, repaired `O(ε^{-4/r})` complexity (Corollary 15), and `3 × 3` joint witness | §6.2, App. E, App. F |
| `MatrixApplications.lean` | Low-rank matrix completion via coordinate masks (Example 11), arbitrary-dimension partial-SVD limitation counterexample (Example 12), and RPCA sum-of-dictionaries gauge & optimization equivalence | §6.2 (Ex. 11–12), §7.3 |
