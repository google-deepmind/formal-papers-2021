# On Efficient Aggregation of Distributed Energy Resources (`arXiv:2103.14254`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the benchmark direct participation model, the two-part pricing distributed energy resource (DER) aggregation Stackelberg game, the welfare efficiency equivalence theorem, and the illustrative single-node examples from *On Efficient Aggregation of Distributed Energy Resources*.

## Formalization Notes

The notes below record the statement discrepancies identified when formalizing *On Efficient Aggregation of Distributed Energy Resources* (`arXiv:2103.14254`, compiled from `CDC21.tex` prior to `\end{document}`), together with compiling counterexamples on genuine carriers (`Papers/arxiv_2103_14254/Errata.lean`) and the corresponding sharp amended theorems.

### 1. Unstated Price-Positivity Hypotheses in Single-Agent Optimality (`lem:prosdirect`, `lem:geneopt`, `lem:prosopt`, `lem:aggopt`, `prop:equi`)

- **Source location (`arXiv:2103.14254`)**:
  - `direct_model.tex` lines 34–39 (`Lemma 1`, `` / ``): states *"given any $\lambda^i$"* without requiring $\lambda^i > 0$.
  - `direct_model.tex` lines 57–62 (`Lemma 2`, `` / ``): states *"given any $\lambda^i$"* without requiring $\lambda^i > 0$.
  - `efficient_model.tex` lines 38–55 (`Lemma 3`, `` / ``), lines 76–87 (`Lemma 4`, ``), and lines 105–116 (`Proposition 2`, ``): omit explicit $\lambda^i > 0$ and $p^i_j > 0$ positivity hypotheses when asserting existence and uniqueness of $(z_1, z_2)$ solving $u'(z_1) = \lambda^i$ and $u'(z_2) = p^i_j$.
- **Note**:
  Under Assumptions 1 and 2 (`assum:prosu` and `assum:gene`), both $u'(z) > 0$ on $(0, Z)$ (with $u'(z) \to 0$ as $z \to Z^-$) and $c'(y) > 0$ on $(\underline{y}, \overline{y})$ (with $c'(y) \to 0$ as $y \to \underline{y}^+$) hold everywhere on the interior. Consequently:
  1. For any $\lambda^i \le 0$ (or $p^i_j < 0$), no interior point satisfies $u'(z) = \lambda^i$ or $c'(y) = \lambda^i$ (and for $\lambda^i < 0$ or $p^i_j < 0$, not even one-sided boundary derivatives can match the price); the unique maximizers sit at the lower box boundary $(x - d)^* = C - Z$ and $y^* = \underline{y}$.
  2. For $p^i_j = 0$ with $\lambda^i > 0$ and $P^i_j \ge 0$, no interior $z_2 \in (0, Z)$ satisfies $u'(z_2) = 0$, and every optimal prosumer response has $x = 0$.
- **Lean counterexamples (`Papers/arxiv_2103_14254/Errata.lean`)**:
  All four lemmas below instantiate genuine square-root utility and cost functions satisfying `IsProsumerUtility 1 u₀` and `IsGeneratorCost 0 1 c₀` with `C = 1 / 2 ∈ [0, 1)`:
  - `erratum_directProsumer_nonpos` (`lam = -1`): proves no `z ∈ [0, 1]` satisfies `HasDerivWithinAt u₀ (-1) (Icc 0 1) z`, and the unique maximizer on `[C - 1, C]` is `-1 / 2 = C - 1`.
  - `erratum_directGenerator_nonpos` (`lam = -1`): proves no `y ∈ [0, 1]` satisfies `HasDerivWithinAt c₀ (-1) (Icc 0 1) y`, and the unique maximizer on `[0, 1]` is `0 = yLo`.
  - `erratum_aggProsumer_p_nonpos` (`lam = 1`, `p = 0` and `p = -1`): proves no `z₂ ∈ (0, 1)` satisfies `deriv u₀ z₂ = 0` (and every feasible maximizer at `P = 0` satisfies `x = 0`), and at `p = -1` no `z₂ ∈ [0, 1]` satisfies `HasDerivWithinAt u₀ (-1) (Icc 0 1) z₂`.
  - `erratum_aggProsumer_lam_nonpos` (`lam = -1`): proves no `z₁ ∈ [0, 1]` satisfies `HasDerivWithinAt u₀ (-1) (Icc 0 1) z₁` and no `z₁ ∈ (0, 1)` satisfies `deriv u₀ z₁ = -1`.
- **Amended theorems**:
  - `Assumptions.lean`: `isMaxOn_directProsumerNetPayoff_iff` (`0 < lam`), `isMaxOn_directProsumerNetPayoff_of_nonpos` (`lam ≤ 0`), `isMaxOn_directGeneratorPayoff_iff` (`0 < lam`), `isMaxOn_directGeneratorPayoff_of_nonpos` (`lam ≤ 0`).
  - `EfficientModel.lean`: `isMaxOn_aggProsumerOpt` (`0 < p ≤ lam`, `0 ≤ P`), `isMaxOn_aggProsumerBestResponse`, `aggOptimal_isMax`, and `stackelbergEquilibrium_of_pos` (`∀ i, 0 < lam i`).

### 2. Boundary Attainment and Negative Nodal Multipliers Under Network Congestion (`prop:compeq`, `appendix.tex` line 26, `prop:equi1`)

- **Source location (`arXiv:2103.14254`)**:
  - `direct_model.tex` lines 121–127 (`Proposition 1`, ``): claims that under Assumptions 1–3, the optimal dispatch $((x - d)^*, y^*)$ and the Lagrange multipliers $\pmb{\lambda}$ satisfy `\eqref{eq:prosopt}` and `\eqref{eq:geneopt}`.
  - `appendix.tex` lines 26–33 (proof of `prop:compeq`): asserts that under Assumptions 1 and 2, *"it should be clear that the optimal solution $(x^i_j - d^i_j)^* \neq C^i_j$, $(x^i_j - d^i_j)^* \neq C^i_j - Z$, and ${y^i_j}^* \neq \overline{y}^i_j$, ${y^i_j}^* \neq \underline{y}^i_j$,"* concluding all box multipliers $\overline{\mu}, \underline{\mu}, \overline{\nu}, \underline{\nu}$ vanish and $u' = \lambda^i$, $c' = \lambda^i$.
  - `efficient_model.tex` lines 157–165 (`Proposition 3`, ``): carries the same unconditional competitive-equilibrium statement over to the aggregated dispatch problem `\eqref{eq:soa}`.
- **Note**:
  Assumptions 1 and 2 enforce infinite marginal slopes at the upper boundaries ($u'(z) \to \infty$ as $z \to 0^+$ and $c'(y) \to \infty$ as $y \to \overline{y}^-$), which under strict box feasibility strictly rules out upper-boundary optima ($(x - d)^* < C$ and $y^* < \overline{y}$). At the lower boundaries, however, $u'(Z^-) = 0$ and $c'(\underline{y}^+) = 0$ remain finite. When a transmission constraint $B h \le f$ binds, the nodal price identity $\lambda^i = \gamma + \sum_l \nu_l B_{l i}$ with $\nu_l \ge 0$ can drive a node's multiplier $\lambda^i < 0$, in which case its unique optimal dispatch hits the lower box boundaries $(x^i_j - d^i_j)^* = C^i_j - Z$ and ${y^i_j}^* = \underline{y}^i_j$ with strictly positive lower-box multipliers $\underline{\mu}^i_j, \underline{\nu}^i_j > 0$ and no derivative matching $\lambda^i$.
- **Lean counterexample (`Papers/arxiv_2103_14254/Errata.lean`)**:
  `erratum_congestion_counterexample` constructs an explicit 3-node, 1-line power network (`Z = 10`, `C = (0, 5, 5)` satisfying `0 <= C < Z`, `yLo = 0`, `yHi = 10`, `B = [1, 0, -1]`, `f = 1 > 0`, and scaled square-root utility/cost functions satisfying `IsProsumerUtility 10` and `IsGeneratorCost 0 10` everywhere), together with an interior strictly box-feasible point (`IsDirectDispatchStrictBoxFeasible`). It proves:
  1. The unique optimal direct dispatch is `(h*, w*, y*)` with `h* = (6, -11, 5)`, `w* = (-8, 4, -5)`, `y* = (2, 7, 0)`, and the lifted dispatch `(h*, x*, d*, y*)` is optimal for the aggregated problem.
  2. At node 2, `wStar 2 0 = C 2 0 - 10` and `yStar 2 0 = yLo 2 0`, directly falsifying the lower-boundary exclusions in `appendix.tex` line 26.
  3. **Every** direct or aggregated KKT multiplier tuple `(lam, ...)` at this unique optimum is forced to satisfy `lam 2 = -1 < 0`, so neither `u 2 0` nor `c 2 0` admits any point in `[0, 10]` with derivative `lam 2`.
- **Amended theorems**:
  - `DirectModel.lean`: `exists_kkt_of_isDirectDispatchOpt_of_strictFeasible` (under strict box feasibility), `competitiveEquilibrium_of_lam_pos` (assuming `∀ i, 0 < lam i`), and `competitiveEquilibrium_of_uncongested` (deriving `ν = 0` and `0 < lam i = γ` unconditionally when `∀ l, (B *ᵥ h*) l < f l` and at least one agent exists).
  - `EfficientModel.lean`: `isAggDispatchKKT_of_isDirectDispatchKKT`, `aggCompetitiveEquilibrium_of_lam_pos`, and `aggCompetitiveEquilibrium_of_uncongested`.

### 3. Plain Feasibility vs. Strict Box Feasibility (`assum:exist`, `assum:exist1`, `prop:compeq`, `appendix.tex` line 26, `prop:equi1`)

- **Source location (`arXiv:2103.14254`)**:
  - `direct_model.tex` line 17 (footnote 1, permitting $C^i_j = 0$ for regular consumers), lines 99–101 (`Assumption 3`, ``), and lines 121–127 (`Proposition 1`, ``).
  - `appendix.tex` lines 26–33 (proof of `prop:compeq`): asserts $(x^i_j - d^i_j)^* \neq C^i_j$, $(x^i_j - d^i_j)^* \neq C^i_j - Z$, ${y^i_j}^* \neq \overline{y}^i_j$, and ${y^i_j}^* \neq \underline{y}^i_j$ under `assum:prosu`–`assum:exist`, concluding all box multipliers vanish and finite KKT multipliers satisfy `eq:prosopt` and `eq:geneopt`.
  - `efficient_model.tex` lines 153–165 (`Assumption 4`, ``, and `Proposition 3`, ``).
- **Note**:
  Plain feasibility of `\eqref{eq:so}` or `\eqref{eq:soa}` allows the feasible set to touch only a boundary face or singleton of the participant boxes $[C^i_j - Z, C^i_j] \times [\underline{y}^i_j, \overline{y}^i_j]$, even on a 1-node uncongested network with $f_l > 0$ and genuine utility/cost functions:
  1. When box bounds force the unique feasible dispatch onto the lower faces $(x - d)^* = C - Z$ and $y^* = \underline{y}$ (e.g., $C = 1/2, Z = 1, \underline{y} = 1/2, \overline{y} = 1$ at a single node), every KKT multiplier satisfies $\lambda^0 \le 0$ and admits no interior root of $u'(z) = \lambda^0$ or $c'(y) = \lambda^0$.
  2. When $C = 0$ (explicitly permitted by `direct_model.tex` fn. 1) at a node without conventional generators ($G_0 = 0$), the unique feasible dispatch is $(x - d)^* = 0 = C$, hitting the upper prosumer box boundary where $u'(z) \to \infty$ as $z \to 0^+$; no concave supergradient, finite one-sided derivative, or finite Lagrange/KKT multiplier tuple exists at all.
- **Lean counterexamples (`Papers/arxiv_2103_14254/Errata.lean`)**:
  - `erratum_boundary_lower_singleton`: 1-node, 1-line uncongested network (`Z = 1`, `C = 1 / 2`, `yLo = 1 / 2`, `yHi = 1`, `B = 0`, `f = 1`, nonempty prosumer and generator, square-root utility and cost) proving `¬ IsDirectDispatchStrictBoxFeasible`, unique optimality of `(0, -1 / 2, 1 / 2)`, lower-boundary attainment `w* 0 0 = C 0 0 - Z` and `y* 0 0 = yLo 0 0`, and `lam 0 ≤ 0` (with no interior derivative root) for every direct or aggregated KKT tuple.
  - `erratum_boundary_upper_singleton`: 1-node, 1-line uncongested network (`Z = 1`, `C = 0`, `Pros 0 = Fin 1`, `Gen 0 = Empty`, `B = 0`, `f = 1`, square-root utility) proving `¬ IsDirectDispatchStrictBoxFeasible`, unique optimality of `(0, 0)` hitting `w* 0 0 = C 0 0`, nonexistence of any finite one-sided derivative or concave supergradient of `u 0 0` at `0`, and nonexistence of any direct or aggregated KKT multiplier tuple.
- **Amended theorems**:
  - `DirectModel.lean`: `exists_kkt_of_isDirectDispatchOpt_of_strictFeasible` and `competitiveEquilibrium_of_uncongested` require `IsDirectDispatchStrictBoxFeasible`.
  - `EfficientModel.lean`: `aggCompetitiveEquilibrium_of_uncongested` likewise requires `IsDirectDispatchStrictBoxFeasible`.

## Source & Attribution

- **Title**: *On Efficient Aggregation of Distributed Energy Resources*
- **Author(s)**: Zuguang Gao, Khaled Alshehri, John R. Birge
- **Copyright**: Copyright © 2021 Zuguang Gao, Khaled Alshehri, John R. Birge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.14254 (`arXiv:2103.14254v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

Formalizes the compiled definitions, assumptions, lemmas, propositions, main welfare equivalence theorem, and Section IV illustrative examples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) from the compiled TeX source (`CDC21.tex`, inputting `header.tex`, `introduction.tex`, `direct_model.tex`, `efficient_model.tex`, `examples.tex`, and `appendix.tex` prior to `\end{document}`; `SOURCE_LICENSE.txt` records `arXiv:2103.14254` dated `2021-03-26`, and schematic/simulation figures `Sketch.pdf`, `Sketch2.pdf`, and `numerical.pdf` are not bundled in the source folder), using repaired positive-price, strict-box-feasibility, and uncongestedness/KKT-positivity hypotheses as detailed below and in `## Formalization Notes`:

Mathematical scope and explicit hypothesis accounting:

- **Single-agent price positivity (Sections II–III)**: Lemmas 1–4 and Proposition 2 are proved under explicit positive-price hypotheses (`0 < lam`, `0 < p <= lam`, `0 <= P`), alongside exact corner-solution characterizations when `lam <= 0` (`C - Z`, `yLo`) or `p = 0` (`x = 0`). See `## Formalization Notes` for the concrete counterexamples when `lam <= 0` or `p <= 0`.
- **Network congestion, strict box feasibility, and competitive equilibrium (Propositions 1 and 3)**: Existence and uniqueness of optimal dispatch (`existsUnique_isDirectDispatchOpt`, `exists_isAggDispatchOpt_and_eff`) and exact welfare equivalence (`W_A* = W_B*`) hold in full generality under Assumptions 1–3 (`0 <= C < Z` and feasibility). Polyhedral KKT multipliers exist whenever strict box feasibility holds (`IsDirectDispatchStrictBoxFeasible`), and full competitive equilibrium follows whenever all nodal KKT multipliers are positive (`∀ i, 0 < lam i`), which is proved unconditionally for any uncongested network (`∀ l, (B *ᵥ h*) l < f l`) with at least one agent (`competitiveEquilibrium_of_uncongested`, `aggCompetitiveEquilibrium_of_uncongested`). Without strict box feasibility, even a 1-node uncongested singleton feasible set can hit lower box boundaries (`lam <= 0`) or upper box boundaries (where `u'` diverges and no finite KKT multiplier exists); under active line congestion, nodal multipliers can become negative and push optimal dispatches onto lower box boundaries. See `## Formalization Notes`.
- **Section IV illustrative models (`Examples.lean`, `Witnesses.lean`)**: Because the illustrative quadratic generator cost `c(y) = α y^2 + β y` has `c'(0) = β != 0` and the isoelastic utility `u(z)` has `u'(Z) = Z^(-η) != 0` (and diverges as `z -> 0+` for `η >= 1`), Section IV is formalized directly on `quadGenCost` and `isoelasticUtility` guarded on the positive-consumption domain `0 < d + C - x`, while canonical `IsProsumerUtility`/`IsGeneratorCost` instances and a concrete 2-node network equilibrium witness are instantiated via square-root utilities and costs (`sqrtUtility`, `sqrtGenCost`, `fin2_efficientAggregation_witness` in `Witnesses.lean`). One-part pricing inefficiency is established via the direct three-way social welfare comparison `W_N* < W_A(x_O, 0, y_O) < W_A*` (`onePart_strict_efficiency_loss_witness`), noting that the ratio `PoAg := C_O* / C_A*` is not unconditionally `>= 1` across parameter regimes where `W_A* > 0` makes `C_A* := -W_A*` negative or where `C_O` omits `u(C - x)`.

## Section-to-Module Mapping

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2103_14254.lean` | Imports all submodules below |
| Sec. II (`assum:prosu`, `assum:gene`) | `Papers/arxiv_2103_14254/Assumptions.lean` | `IsProsumerUtility`, `utilityInv`, `IsGeneratorCost`, `costInv` |
| Sec. II.A–B (`lem:prosdirect`, `lem:geneopt`) | `Papers/arxiv_2103_14254/Assumptions.lean` | `directProsumerNetPayoff`, `isMaxOn_directProsumerNetPayoff_iff`, `isMaxOn_directProsumerNetPayoff_of_nonpos`, `directGeneratorPayoff`, `isMaxOn_directGeneratorPayoff_iff`, `isMaxOn_directGeneratorPayoff_of_nonpos` |
| Sec. II.C, App. (`eq:directcons`, `eq:WB`, `eq:so`, `prop:compeq`) | `Papers/arxiv_2103_14254/DirectModel.lean` | `IsDirectDispatchFeasible`, `IsDirectDispatchStrictBoxFeasible`, `prosumerSurplusDirect`, `generatorSurplus`, `merchandisingSurplus`, `socialWelfareB`, `surplus_sum_eq_socialWelfareB`, `IsDirectDispatchOpt`, `IsDirectDispatchKKT`, `existsUnique_isDirectDispatchOpt`, `exists_kkt_of_isDirectDispatchOpt_of_strictFeasible`, `competitiveEquilibrium_of_lam_pos`, `competitiveEquilibrium_of_uncongested` |
| Sec. III.A (`eq:aggpros`, `lem:prosopt`) | `Papers/arxiv_2103_14254/EfficientModel.lean` | `aggProsumerPayoff`, `IsAggProsumerFeasible`, `aggProsumerOptX`, `aggProsumerOptD`, `isMaxOn_aggProsumerOpt`, `aggProsumerBestResponse`, `isMaxOn_aggProsumerBestResponse` |
| Sec. III.B (`eq:aggobj`, `lem:aggopt`) | `Papers/arxiv_2103_14254/EfficientModel.lean` | `aggregatorAgentProfit`, `aggregatorTotalProfit`, `aggregatorOptimalP`, `aggOptimal_isMax`, `aggProfit_eq_zero_of_le`, `aggProfit_le_zero_of_le` |
| Sec. III.C (Def. 1, `prop:equi`) | `Papers/arxiv_2103_14254/EfficientModel.lean` | `IsStackelbergEquilibrium`, `stackelbergEquilibrium_of_pos` |
| Sec. III.E, App. (`eq:soa`, `thm:eff`, `prop:equi1`) | `Papers/arxiv_2103_14254/EfficientModel.lean` | `IsAggDispatchFeasible`, `prosumerSurplusAgg`, `aggregatorSurplusAgg`, `socialWelfareA`, `IsAggDispatchOpt`, `exists_isAggDispatchOpt_and_eff`, `IsAggDispatchKKT`, `aggCompetitiveEquilibrium_of_lam_pos`, `aggCompetitiveEquilibrium_of_uncongested` |
| Intended-domain witnesses (`assum:prosu`–`prop:equi1`) | `Papers/arxiv_2103_14254/Witnesses.lean` | `sqrtUtility`, `isProsumerUtility_sqrtUtility`, `sqrtGenCost`, `isGeneratorCost_sqrtGenCost`, `fin2_efficientAggregation_witness` |
| Sec. IV (`eq:isoelastic`, `eq:exso`, `eq:exson`, `eq:exsoo`) | `Papers/arxiv_2103_14254/Examples.lean` | `quadGenCost`, `isoelasticUtility`, `isoelastic_twoPart_eq`, `exNoDerWelfare_le_exAggWelfare`, `exOneProsWelfare_le_exTwoProsWelfare`, `exTwoPros_strict_improvement_witness`, `existsUnique_onePartAggregatorOpt`, `onePartLogOpt`, `onePartInvSupply_onePartLogOptX`, `onePartLogOptX_onePartInvSupply`, `integral_onePartInvSupply`, `onePart_strict_efficiency_loss_witness` |
| Verified statement discrepancies | `Papers/arxiv_2103_14254/Errata.lean` | `erratum_directProsumer_nonpos`, `erratum_directGenerator_nonpos`, `erratum_aggProsumer_p_nonpos`, `erratum_aggProsumer_lam_nonpos`, `erratum_congestion_counterexample`, `erratum_boundary_lower_singleton`, `erratum_boundary_upper_singleton` |
