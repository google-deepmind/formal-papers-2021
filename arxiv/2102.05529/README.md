# Formalization of *"Hoffman's ratio bound"* (`arXiv:2102.05529v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Hoffman's ratio bound*
- **Author(s)**: Willem H. Haemers
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.05529 (`arXiv:2102.05529v2`, submitted `2021-02-10`); arXiv math.CO (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This package formalizes all sound mathematical definitions, theorems, propositions,
derivations, and equality analyses in Willem H. Haemers's survey *"Hoffman's ratio bound"*
(`arXiv:2102.05529v2`, submitted `2021-02-10`; Section 1 is historical narrative prose with no
mathematical assertions), while documenting, formally refuting for general non-regular graphs,
and repairing via Laplacian equitability the equality remark following Godsil–Newman's Laplacian
bound (`main.tex:237`; see `## Formalization Notes`).

- **Division-guard conventions**: Because Lean's real division is totalized (`x / 0 = 0`),
  divided ratio statements carry explicit non-degeneracy hypotheses (`1 ≤ k` for Hoffman's bound,
  `λ_n(W) < r` for the weighted bound, `G ≠ ⊥` for Haemers's and Godsil–Newman's bounds, and
  `k + 1 < |V|` for the induced-clique bound), paired with unconditional cleared-denominator
  multiplicative inequalities (`hoffman_ratio_mul_le`, `weighted_hoffman_indepNum_mul_le`,
  `weighted_hoffman_lovaszTheta_mul_le`, `weighted_hoffman_shannonCapacity_mul_le`,
  `regular_induced_subgraph_clique_mul_le`) and explicit sharpness witnesses
  (`edgeless_fin_two_hoffman_sharpness`, `negative_weight_gap_sharpness_witness`).

## Formalization Notes

1. **Equality Remark Following Godsil–Newman's Laplacian Bound (`main.tex:237`, `arXiv:2102.05529v2`)**:

   After deriving $\alpha \le n(1 - \delta / \varphi)$ by applying two-block quotient interlacing to
   the Laplacian matrix $L = D - A$ on the bipartition $(C, V \setminus C)$ where $C$ is an
   independent set of size $\alpha$, Section 4 of
   `main.tex`
   (line 237) states: *"If equality holds, we get the same conclusion as for equality in (3)."*

   Equality in Haemers's adjacency bound, Eq. (3), forces the two-block quotient of the **adjacency**
   matrix $A$ to attain $(\mu_1, \mu_2) = (\lambda_1, \lambda_n)$, making $(C, V \setminus C)$
   equitable for $A$: every $u \in C$ has degree $\delta$ (all neighbors in $V \setminus C$), every
   $v \notin C$ has $\alpha \delta / (n - \alpha)$ neighbors in $C$, and every $v \notin C$ has a
   constant number of neighbors inside $V \setminus C$ (`haemers_ratio_bound_eq_equitable` in
   [`InterlacingApplications.lean`](Papers/arxiv_2102_05529/InterlacingApplications.lean)).

   By contrast, equality in Godsil–Newman's bound forces $(\mu_1, \mu_2) = (\varphi, 0)$ for the
   **Laplacian** matrix $L$, which makes $(C, V \setminus C)$ equitable for $L$, not necessarily for
   $A$. Because $(L_{1,2})_{u,v} = -A_{u,v}$ and $(L_{2,1})_{v,u} = -A_{v,u}$, $L$-equitability
   forces every $u \in C$ to have degree $\delta$ and every $v \notin C$ to have
   $\alpha \delta / (n - \alpha)$ neighbors in $C$. However, for any $v \notin C$, the $(2,2)$-block
   row sum of $L$ is $\sum_{w \in V \setminus C} L_{v,w} = \deg_G(v) - \deg_{V \setminus C}(v) = \deg_C(v)$,
   so constancy of the row sums of $L_{2,2}$ imposes no constraint on $\deg_{V \setminus C}(v)$ or
   $\deg_G(v)$ when $G$ is non-regular.

   On the 6-vertex connected graph $G = (K_3 \sqcup P_3)^c$ (`godsilNewmanCounterexample` in
   [`GodsilNewman.lean`](Papers/arxiv_2102_05529/GodsilNewman.lean), where $C = \{0, 1, 2\}$ is independent and
   $\{3, 4, 5\}$ induces the single edge $\{3, 5\}$ with all edges between $\{0, 1, 2\}$ and
   $\{3, 4, 5\}$ present), all standing hypotheses hold ($G \neq \perp$, $G$ connected, $\delta = 3$,
   $\varphi = 6$, $\alpha = |C| = 3 = 6(1 - 3/6)$), yet vertex $3 \notin C$ has $1$ neighbor in $C^c$
   (degree $4$) while vertex $4 \notin C$ has $0$ neighbors in $C^c$ (degree $3$). This yields the
   counterexample [`godsilNewmanCounterexample_spec`](Papers/arxiv_2102_05529/GodsilNewman.lean) and the universal disproof
   `Papers.arxiv_2102_05529.not_godsil_newman_eq_adjEquitable` ([`GodsilNewman.lean`](Papers/arxiv_2102_05529/GodsilNewman.lean))
   under standard Lean axioms (with standing-hypothesis positive equality witnessed on `cycleGraph 4`
   in [`cycleGraph_four_section4_witness`](Papers/arxiv_2102_05529/Examples.lean)), alongside the sharp repaired Laplacian
   equitability theorem [`godsil_newman_eq_lapEquitable`](Papers/arxiv_2102_05529/GodsilNewman.lean) and regular adjacency
   equitability theorem [`godsil_newman_eq_regular_adjEquitable`](Papers/arxiv_2102_05529/GodsilNewman.lean). The subsequent
   regular specialization (`main.tex:238`) holds unconditionally and is formalized in
   [`godsil_newman_regular_eq_hoffman`](Papers/arxiv_2102_05529/GodsilNewman.lean).

2. **Standing Non-Degeneracy Division Guards**:

   The explicit positivity/non-degeneracy hypotheses on divided inequalities reflect totalized real
   division in Lean (`x / 0 = 0`) rather than source discrepancies: Hoffman's ratio bound in
   Section 2 (`hoffman_ratio_bound`, `hoffman_ratio_bound_div`) assumes `1 ≤ k` alongside
   unconditional `hoffman_ratio_mul_le` (sharpness on `⊥ : SimpleGraph (Fin 2)` in
   [`edgeless_fin_two_hoffman_sharpness`](Papers/arxiv_2102_05529/Examples.lean)); weighted Hoffman divided bounds in
   Section 3 assume `λₙ(W) < r` (or `0 < r`, or `W ≠ 0` and `0 ≤ r`) alongside unconditional
   `*_mul_le` inequalities (sharpness in [`negative_weight_gap_sharpness_witness`](Papers/arxiv_2102_05529/WeightedHoffman.lean));
   Haemers's and Godsil–Newman's bounds in Section 4 assume `G ≠ ⊥` (`n ≥ 2`, `λ₁ > 0`, `λₙ < 0`,
   `φ > 0`); and `regular_induced_subgraph_clique_bound` assumes `k + 1 < |V|` so `G ≠ ⊤` and
   `λ₂ + n - k > 0`.

## Source-to-Lean Correspondence

| Paper section / item | Content | Lean declarations |
| :--- | :--- | :--- |
| Section 2 (Theorem 1, Eq. (1)) | `A * 1 = k * 1`, `k = λ₁`, shifted matrix `E = A - ((k - λₙ)/n) J - λₙ I ⪰ 0`, principal submatrix `E_S ⪰ 0`, Hoffman's ratio bound | [`HoffmanBound.lean`](Papers/arxiv_2102_05529/HoffmanBound.lean): `eigenvalues₀_zero_eq_degree_of_regular`, `hoffmanShiftMatrix`, `posSemidef_hoffmanShiftMatrix`, `hoffman_ratio_mul_le`, `hoffman_ratio_bound` |
| Section 3 (Eq. (2)) | Delsarte clique bound `ω ≤ 1 - k / λₙ`, SRG complement eigenvalues `n - k - 1`, `-λ₂ - 1` | [`HistoryAndSRG.lean`](Papers/arxiv_2102_05529/HistoryAndSRG.lean): `srgSchemeAdj`, `isSymmAssociationScheme_srgSchemeAdj`, `delsarte_cliqueNum_le_of_isSRGWith`, `srg_compl_eigenvalues` |
| Section 3 (SRG identity & LP) | `(k - λ₂)(k - λₙ) = (k + λ₂ λₙ) n`, clique–coclique product bound, LP derivation of Hoffman's bound | [`HistoryAndSRG.lean`](Papers/arxiv_2102_05529/HistoryAndSRG.lean): `srg_eigenvalue_identity`, `srg_delsarte_compl_eq_hoffman`, `IsPrimalSchemeLP`, `symm_scheme_primal_lp_product_le`, `srg_clique_coclique_mul_le`, `srg_indepNum_le_of_clique_coclique` |
| Section 3 (Chromatic bound) | Coloring bound `1 - λ₁ / λₙ ≤ n / α ≤ χ(G)` | [`HistoryAndSRG.lean`](Papers/arxiv_2102_05529/HistoryAndSRG.lean): `hoffman_chromaticNumber_bound`, `hoffman_chromaticNumber_of_regular` |
| Section 3 (Lovász & weighted Hoffman) | `α ≤ Θ ≤ ϑ`, Lovász Thm 9, symmetric weighted adjacency Hoffman bounds for `α`, `ϑ`, `α(G^{⊠ m})`, and `Θ` | [`WeightedHoffman.lean`](Papers/arxiv_2102_05529/WeightedHoffman.lean): `lovasz_sandwich`, `lovasz_thm9_hoffman`, `posSemidef_weighted_hoffman_matrix`, `weighted_hoffman_indepNum_le`, `weighted_hoffman_lovaszTheta_le`, `weighted_hoffman_strongPow_indepNum_le`, `weighted_hoffman_shannonCapacity_le` |
| Section 4 (Theorem 2) | Split tight interlacing `A U = U B`, quotient matrix interlacing & equitability for 2-block symmetric matrices | [`QuotientInterlacing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/QuotientInterlacing.lean) & [`InterlacingApplications.lean`](Papers/arxiv_2102_05529/InterlacingApplications.lean): `Matrix.SplitTightlyInterlaces`, `Matrix.isEquitablePartition_fin_two_of_eigenvalues₀_eq`, `twoPartQuotient_interlacing_and_equitable`, `twoBlockQuotient_interlacing_and_equitable` |
| Section 4 (Eq. (3)) | Haemers's coclique ratio bound `α ≤ n(-λ₁ λₙ)/(δ² - λ₁ λₙ)`, regular reduction, equitability & neighbor counts on equality | [`InterlacingApplications.lean`](Papers/arxiv_2102_05529/InterlacingApplications.lean): `haemers_quotient_coclique_det`, `haemers_coclique_avg_degree_bound`, `haemers_ratio_bound`, `haemers_ratio_bound_eq_equitable`, `hoffman_eq_neighbors_of_regular` |
| Section 4 (Induced subgraphs) | Regular induced-subgraph interlacing `λₙ ≤ (nℓ - mk)/(n - m) ≤ λ₂`, `ℓ = 0` Hoffman, `ℓ = m - 1` clique bound & complement reduction | [`MaxAverageDegree.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/MaxAverageDegree.lean) & [`InterlacingApplications.lean`](Papers/arxiv_2102_05529/InterlacingApplications.lean): `SimpleGraph.inducedAverageDegree`, `regular_induced_subgraph_interlacing`, `regular_induced_subgraph_indep_hoffman`, `regular_induced_subgraph_clique_bound` |
| Section 4 (Godsil–Newman) | Laplacian coclique bound `α ≤ n(1 - δ / φ)`, regular reduction, repaired `L`-equitability, disproof & `(K₃ ⊔ P₃)ᶜ` counterexample | [`GodsilNewman.lean`](Papers/arxiv_2102_05529/GodsilNewman.lean): `godsil_newman_quotient_coclique`, `godsil_newman_bound`, `godsil_newman_regular_eq_hoffman`, `godsil_newman_eq_lapEquitable`, `godsil_newman_eq_regular_adjEquitable`, `godsilNewmanCounterexample_spec`, `not_godsil_newman_eq_adjEquitable` |
| Non-vacuity & sharpness | Witnesses on `C₄`, `⊥` (`Fin 2`), `C₅`, non-regular `K_{2,3}` (`completeBipartiteGraph (Fin 2) (Fin 3)`), `K₃ ⊕ K₂`, `-A_{K₂}` | [`Examples.lean`](Papers/arxiv_2102_05529/Examples.lean) & [`WeightedHoffman.lean`](Papers/arxiv_2102_05529/WeightedHoffman.lean) |

## Related formalizations

- [https://github.com/mattppal/hoffman-ratio](https://github.com/mattppal/hoffman-ratio) — Independent Lean 4 formalization referencing arXiv:2102.05529.

## Verification

Built and checked from `Papers.arxiv_2102_05529` (imports `Papers.arxiv_2102_05529.{HoffmanBound,HistoryAndSRG,WeightedHoffman,InterlacingApplications,GodsilNewman,Examples}`):
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2102_05529'`
