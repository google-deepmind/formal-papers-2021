# Bridged Hamiltonian Cycles in Sub-critical Random Geometric Graphs (`arXiv:2112.05641`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ghurumuruhan Ganesan, *"Bridged Hamiltonian Cycles in Sub-critical Random Geometric Graphs"* (`arXiv:2112.05641`), built under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

All citations below refer to the compiled LaTeX source `rgg_ham_bridge.tex` (`arXiv:2112.05641v1`). Each discrepancy below affects an intermediate step under unrestricted $\omega_n \to \infty$ or a literal symbolic omission; every counterexample theorem and every amended statement is proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Theorem 1 (`Papers.arxiv_2112_05641.thm_rob_rgg`) itself remains valid for arbitrary $\omega_n \to \infty$ after truncating $\omega'_n := \min(\omega_n, 27 \log n)$ and applying connectivity monotonicity (`bridgedHCEvent_mono`).

---

### 1. Unrestricted grid discretization `(3.1)` and Appendix (`tn_def`, `:246–250, 564–576`)

- **Literal statement in source**: Equation `(3.1)` (`tn_def`, `rgg_ham_bridge.tex:246–250`) writes
  $$8 n t_n^2 = \theta_n - \gamma_n, \qquad \theta_n := \frac{1}{\varepsilon_1}(\log n + \alpha \log\log n + \omega_n),$$
  claiming that for any $\omega_n \to \infty$ there exists $\gamma_n \in (0, 1)$ making $1 / t_n$ an integer for all sufficiently large $n$. The Appendix justification (`:575–576`) uses an unstated upper bound $\theta_n \le D_2 \log n$ to conclude $C_2 \sqrt{n / \theta_n^3} \ge 1$.
- **Note**: Without an upper growth condition on $\omega_n$ (and hence on $\theta_n$), such $(N, \gamma) \in \mathbb{N} \times (0, 1)$ need not exist. For instance, when $\varepsilon_1 = 1$ and $\theta_n = 8n$ (which grows faster than $D_2 \log n$ while still having $\omega_n \to \infty$), $8n (1/N)^2$ takes values $8n$ at $N=1$ and $\le 2n$ at $N \ge 2$, missing $(8n - 1, 8n)$ for every $n \ge 2$.
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2112_05641.appendix_discretization_counterexample`: exhibits $\varepsilon_1 = \alpha = 1$ and $\omega_n = 8n - \log n - \log\log n \to \infty$ with $\theta_n = 8n$ for $n \ge 2$, proving that no $(N, \gamma) \in \mathbb{N} \times (0, 1)$ satisfies $8n (1/N)^2 = \theta_n - \gamma$ for any $n \ge 2$.
  - `Papers.arxiv_2112_05641.appendix_discretization_counterexample_standing`: strengthens this under all Theorem 1 standing hypotheses ($f \equiv 1$, $\varepsilon_1 = \varepsilon_2 = 1$, $L = 9$, $\alpha = 80$, $\omega_n \to \infty$).
- **Repair (`Discretization.lean`)**:
  - `Papers.arxiv_2112_05641.exists_perfect_grid_div_of_bounds` and `Papers.arxiv_2112_05641.exists_perfect_grid_div_of_le_log` prove the existence of $K \ge 1$ and $\gamma \in (0, 1)$ with $N = K M$ and $8 n (1 / N)^2 = \theta_n - \gamma$ explicitly under $\log n / \varepsilon_1 \le \theta_n \le D_2 \log n$.

---

### 2. Literal Lemma 2 sparse-cell estimate `(3.2)` (`good_lem`, `:263–288`)

- **Literal statement in source**: Lemma 2 (`good_lem`, `(3.2)` `sj_sparse`, `rgg_ham_bridge.tex:263–268`) asserts that for any $q \ge 1$ and any $q$ squares $S_{j_1}, \dots, S_{j_q}$,
  $$\mathbb{P}\!\left(\bigcap_{i=1}^q E(j_i)\right) \le \frac{C}{n^{q/8} (\log n)^{q\alpha_1}} \exp\!\left(-\frac{q\omega_n}{8}\right)$$
  for some $C = C(q) > 0$ and all sufficiently large $n$. Its proof (`:280`) invokes $n t_n^2 \le \frac{2}{\varepsilon_1} \log n$, which implicitly requires $\theta_n \le D_2 \log n$ (cf. `(3.1)`).
- **Note**: Even when all Theorem 1 standing hypotheses hold **and** exact integer grid counts $N_n \in \mathbb{N}$ with $\gamma_n \in (0, 1)$ satisfying `(3.1)` exist for all large $n$, if $\omega_n \to \infty$ grows super-logarithmically (violating $\theta_n \le D_2 \log n$), the right-hand side of `(3.2)` decays exponentially in $\omega_n$, whereas the probability of a single sparse square can remain much larger. Choosing $N_n = \lfloor \sqrt{n / (\log n)^3} \rfloor$, $\gamma_n = 1/2$, $q = 1$, $L = 9$, $\alpha = 80$, and $f \equiv 1$ gives $N_n^2 \asymp n / (\log n)^3$ and $\omega_n / 8 \approx n / N_n^2$, so the RHS of `(3.2)` behaves like $C (\log n)^9 e^{-n/N_n^2}$ while $\mathbb{P}(E(j))$ is bounded below by the probability of 8 nodes in a square, $\gtrsim (\log n)^{24} e^{-n/N_n^2}$, strictly reversing `(3.2)` for all large $n$.
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2112_05641.good_lem_counterexample_cell` and `Papers.arxiv_2112_05641.good_lem_counterexample`: construct `goodLemErrataGrid` and `goodLemErrataOmega` satisfying all standing hypotheses of Theorem 1 ($f \equiv 1$, $\varepsilon_1 = \varepsilon_2 = 1$, $L = 9$, $\alpha = 80$), $q = 1$, $\gamma = 1/2 \in (0, 1)$, and $N_n \ge 1$, $8n / N_n^2 = \theta_n - \gamma$ for all sufficiently large $n$, and prove that for every $C > 0$, `(3.2)` strictly reverses for all large $n$ and every square $S_{ij}$.
- **Repair (`Discretization.lean`, `BackboneEvents.lean`)**:
  - `Papers.arxiv_2112_05641.measureReal_iInter_sparseCellEvent_le_uniform` and `Papers.arxiv_2112_05641.measureReal_iInter_sparseCellEvent_le_repaired` (plus `measureReal_iInter_sparseCellEvent_le_sharp`) establish `(3.2)` under the explicit upper growth bound $\theta_n \le D_2 \log n$.

---

### 3. Literal symbolic definition `(4.2)` of $I(A)$ vs. `(4.4)` (`za_def`, `ei_main_est`, `:399–407`)

- **Literal statement in source**: Equation `(4.2)` (`za_def`, `rgg_ham_bridge.tex:399`) writes
  $$I(A) := F_n \cap \{\mathcal{T}(A) \neq \mathcal{T}(\mathcal{B})\}, \qquad I_n := \bigcup_{A \in \{S_j\}} I(A),$$
  and `(4.4)` (`ei_main_est`, `:407`) claims $\mathbb{P}(I_n) \le \frac{C_I}{(\log n)^{\alpha - 8L + 1}} e^{-3\omega_n / 8}$ for large $n$. Earlier on line `:390`, $\mathcal{T}(A)$ was defined to be $\emptyset$ whenever $A$ is sparse, while on $F_n$ the backbone component satisfies $\mathcal{T}(\mathcal{B}) \neq \emptyset$ (`:401`). Meanwhile, the proof of `(4.4)` (`:425–431`) assumes $A$ is a dense square inside its dense component $\mathcal{C}(A) = \mathcal{T}(A)$.
- **Note**: Reading `(4.2)` literally without requiring $A$ to be dense makes $I^{\mathrm{lit}}(A) = F_n$ whenever $A$ is sparse (because $\mathcal{T}(A) = \emptyset \neq \mathcal{T}(\mathcal{B})$). Thus $I_n^{\mathrm{lit}}$ holds whenever $F_n$ occurs and at least one square is sparse. In the regime $f \equiv 1$, $L = 9$, $\alpha = 72$, $M = 96$, and $\omega_n = \log\log n \to \infty$ (which also satisfies $\theta_n \le D_2 \log n$), the empty-square union has probability $\ge 1/2$ by the second moment method while $\mathbb{P}(F_n) \ge 3/4$, giving $\mathbb{P}(I_n^{\mathrm{lit}}) \ge 1/4$ for all large $n$, whereas the RHS of `(4.4)` converges to $0$.
- **Counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2112_05641.literal_inEvent_counterexample`: defines `literalInCellEvent` and `literalInEvent` verbatim from `(4.2)`–`(4.3)` without the dense-cell condition and proves that under all Theorem 1 standing hypotheses ($f \equiv 1$, $L = 9$, $\alpha = 72$, $M = 96$, $\omega_n = \log\log n \to \infty$), together with $\theta_n \le D_2 \log n$ and `(3.1)` grid discretization, `(4.4)` strictly reverses for all sufficiently large $n$.
- **Repair (`BackboneEvents.lean`, `IsolatedBounds.lean`)**:
  - `Papers.arxiv_2112_05641.inCellEvent` includes `isDenseCell L ω A = true` (matching `:401` and `:431`), under which `Papers.arxiv_2112_05641.measureReal_inEvent_le` establishes `(4.4)`.

## Source & Attribution

- **Title**: *Bridged Hamiltonian Cycles in Sub-critical Random Geometric Graphs*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2021 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.05641v1 (`arXiv:2112.05641v1`; arXiv math.PR)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This repository directory (`Papers/arxiv_2112_05641.lean`, `Papers/arxiv_2112_05641/*.lean`, and `README.md`) is an AI-generated Lean 4 formalization and companion documentation adapted from the source preprint; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2112_05641`, exported via `Papers/arxiv_2112_05641.lean`, and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers every mathematical definition, discretization lemma, planar duality crossing argument, deterministic cycle-stitching construction, probabilistic tail bound, and main theorem in `rgg_ham_bridge.tex`:

- **Section 2 (Model, Definition 1, and Theorem 1)**: density-weighted i.i.d. sampling on $S = [-1/2, 1/2]^2$ (`nodeMeasure`, `sampleMeasure`), the strict random geometric graph `strictRGG`, `(w, γ)`-bridged Hamiltonian cycles (`IsBridgedHamiltonianCycle`, `bridgedHCEvent`), and Theorem 1 (`thm_rob_rgg`, `thm_rob_rgg_sqrt`, `thm_rob_rgg_tendsto`, and joint non-vacuity `thm_rob_rgg_nonvacuous`).
- **Section 3 & Appendix (Discretization, Lemma 2, and Lemma 3)**: $N \times N$ square tiling (`squareCell`, `cellNodeCount`, `sparseCellEvent`, `isDenseCell`), repaired Appendix grid discretization under $\theta_n \le D_2 \log n$ (`exists_perfect_grid_div_of_bounds`, `exists_perfect_grid_div_of_le_log`), exact binomial counts (`hasLaw_sum_cellNodeCount`), uniform and amended Lemma 2 sparse-cell bounds (`measureReal_iInter_sparseCellEvent_le_uniform`, `measureReal_iInter_sparseCellEvent_le_repaired`), box crossing duality (`exists_mooreLR_or_latticeTB`, `mooreLR_touches_mooreTB`), backbone crossings (`fnEvent`), and Lemma 3 (`measureReal_fnEvent_ge`, `measureReal_fnEvent_ge_one_sub_pow_ten`).
- **Section 4 (Isolation, Sparse Neighborhoods, and Cycle Stitching)**: backbone component uniqueness and spatial isolation (`backbone_component_unique_and_isolated`), surrounding 4-connected boundary cycle (`surroundingBoundary`, `walk_to_compl_inBox_meets_surroundingBoundary`), Case I/II/III cardinality lower bounds (`card_surroundingBoundary_inter_inBox_ge_three`, `_five`, `_eight`), isolated dense and sparse square estimates `(4.4)` and `(4.11)` (`measureReal_inEvent_le`, `measureReal_jnEvent_le`), combined event `(4.13)` (`measureReal_hnEvent_ge_pow_ten`, `measureReal_hnEvent_ge`), and deterministic cycle merging and sparse-cell splicing with bridge fraction $\le 16 / (L - 8)$ (`exists_bridgedHamiltonianCycle_of_backbone`).

Three literal statement discrepancies in the intermediate bounds (`tn_def`/Appendix, Lemma 2 `good_lem`, and symbolic `(4.2)` `za_def`) are documented with standard-Lean-axioms counterexample theorems and amended statements in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2112_05641/Errata.lean). Notably, Theorem 1 (`thm_rob_rgg`) itself still holds unconditionally for **every** $\omega_n \to \infty$ (without requiring $\theta_n \le D_2 \log n$) by truncating $\omega'_n := \min(\omega_n, 27 \log n)$ and applying connectivity monotonicity (`bridgedHCEvent_mono`).

## Proof Adaptations and Notational Notes

1. **Unconditional Theorem 1 via truncation (`MainTheorem.lean`)**: Because Lemma 2 and the Appendix discretization require $\theta_n \le D_2 \log n$ (`## Formalization Notes` items 1–2), `thm_rob_rgg` applies the intermediate machinery to the truncated offset $\omega'_n = \min(\omega_n, 27 \log n) \to \infty$ and lifts the resulting bridged Hamiltonian cycle from radius $r'_n \le r_n$ to $r_n$ using `bridgedHCEvent_mono`.
2. **Lemma 3 exponent and constant dependence (`BackboneEvents.lean`)**: Lemma 3 (`fn_lem`, `(3.7)`) is formalized via `measureReal_iInter_sparseCellEvent_le_sharp` (replacing $\le Lq$ with $\le (L-1)q$ since sparsity means strictly fewer than $L$ nodes) under $\theta_n \le D_2 \log n$, keeping the dependence of $D$ on $M$, $\varepsilon_2$, and $D_2$ explicit and deriving `(4.1)` (`measureReal_fnEvent_ge_one_sub_pow_ten`) at $M = 96$.
3. **Minor typographical conventions in Section 4 (`CycleStitching.lean`, `IsolatedBounds.lean`)**: Line 523 of `rgg_ham_bridge.tex` prints $L \ge 8$ in passing when checking that an adjacent dense square retains at least one unremoved edge after at most 7 removals, whereas Theorem 1 (`thm_rob_rgg`) and `(4.15)` (`(L - 8)t \le n`, `:534`) require $L \ge 9$; `exists_bridgedHamiltonianCycle_of_backbone` and `thm_rob_rgg` enforce `9 ≤ L`. Likewise, in `J(A)` (`(4.11)`, `rgg_ham_bridge.tex:476`), "squares adjacent to $A$" means the 8-neighbors $Z \neq A$ of $A$ inside $S$ (yielding $\ge 3, 5, 8$ neighbors in Cases I, II, III), formalized in `jnCellEvent` via `(cellMooreGraph N).Adj A Z`.
4. **Domain of `(2.2)` for small $n$ (`MainTheorem.lean`)**: For very small $n$ (such as $n = 2$), `(2.2)` can yield a negative right-hand side if $\alpha \log\log n + \omega_n$ is negative; `thm_rob_rgg` quantifies over $0 \le r$ satisfying `(2.2)` (and any finite small-$n$ prefix below $n_{\mathrm{cut}}$ makes the lower bound non-positive and is absorbed into the constant $C$), while `thm_rob_rgg_sqrt` and `thm_rob_rgg_nonvacuous` prove eventual realizability and explicit joint non-vacuity for all $n \ge 2$.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2112_05641.lean`](Papers/arxiv_2112_05641/) | Root export re-exporting all 11 modules below |
| [`Defs.lean`](Papers/arxiv_2112_05641/Defs.lean) | `nodeMeasure`, `sampleMeasure`, `strictRGG`, `IsBridgedHamiltonianCycle`, `bridgedHCEvent`, `squareCell`, `sparseCellEvent`, `isDenseCell`, `thetaSeq` |
| [`Discretization.lean`](Papers/arxiv_2112_05641/Discretization.lean) | Repaired Appendix discretization (`exists_perfect_grid_div_of_le_log`), radius/grid comparisons, `hasLaw_sum_cellNodeCount`, uniform & amended Lemma 2 (`measureReal_iInter_sparseCellEvent_le_repaired`) |
| [`BoxCrossingDuality.lean`](Papers/arxiv_2112_05641/BoxCrossingDuality.lean) | Discrete box crossings (`IsBoxMooreLRCrossing`, `IsBoxLatticeTBCrossing`), duality (`exists_mooreLR_or_latticeTB`, `mooreLR_touches_mooreTB`), `gridCoord`, `cellMooreGraph` |
| [`BackboneIsolation.lean`](Papers/arxiv_2112_05641/BackboneIsolation.lean) | `HasBackboneCrossings`, `denseComp`, uniqueness and `L^∞`-ball isolation (`backbone_component_unique_and_isolated`) |
| [`CycleStitching.lean`](Papers/arxiv_2112_05641/CycleStitching.lean) | Deterministic cycle merging & sparse-cell splicing (`exists_bridgedHamiltonianCycle_of_backbone`) |
| [`SurroundingCycle.lean`](Papers/arxiv_2112_05641/SurroundingCycle.lean) | Outer 4-connected boundary (`surroundingBoundary`), Case I/II/III predicates and counts |
| [`SurroundingBounds.lean`](Papers/arxiv_2112_05641/SurroundingBounds.lean) | Case I/II/III lower bounds (`≥ 3`, `≥ 5`, `≥ 8` sparse interior cells) and `exists_sparse_ballCells_subset_of_isolated` |
| [`BackboneEvents.lean`](Papers/arxiv_2112_05641/BackboneEvents.lean) | Events `fnEvent`, `inEvent`, `jnEvent`, `hnEvent`, measurability, `bridgedHCEvent_of_hnEvent`, Lemma 3 (`measureReal_fnEvent_ge`, `measureReal_fnEvent_ge_one_sub_pow_ten`) |
| [`IsolatedBounds.lean`](Papers/arxiv_2112_05641/IsolatedBounds.lean) | Shared union sum (`sum_case_three_five_eight_bound`), `(4.4)` (`measureReal_inEvent_le`), `(4.11)` (`measureReal_jnEvent_le`), `(4.13)` (`measureReal_hnEvent_ge`) |
| [`MainTheorem.lean`](Papers/arxiv_2112_05641/MainTheorem.lean) | Theorem 1 (`thm_rob_rgg`, `thm_rob_rgg_sqrt`, `thm_rob_rgg_tendsto`, `thm_rob_rgg_nonvacuous`) |
| [`Errata.lean`](Papers/arxiv_2112_05641/Errata.lean) | Explicit counterexamples to the three literal statement discrepancies (`appendix_discretization_counterexample*`, `good_lem_counterexample*`, `literal_inEvent_counterexample`) |
