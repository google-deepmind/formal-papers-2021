# On the Difference Between Proximity and Other Distance Parameters in Triangle-Free Graphs and $C_4$-Free Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Peter Dankelmann** and **Sonwabile Mafunda**, *"On the difference between proximity and other distance parameters in triangle-free graphs and $C_4$-free graphs"* (`arXiv:2106.02500v1`).

## Formalization Notes

All numbered theorem, lemma, and corollary statements in Sections 1–5 of Peter Dankelmann and Sonwabile Mafunda, *"On the difference between proximity and other distance parameters in triangle-free graphs and $C_4$-free graphs"* (`arXiv:2106.02500v1`), hold verbatim as stated. During formalization under standard Lean axioms, three minor statement discrepancies were noted in the extremal example constructions and sharpness calculations; none affect the main theorems or their asymptotic sharpness conclusions.

---

### 1. Final Four-Block Group Orientation in $G_{\delta, k}$ (`main.tex`, Section 3, Example 3.1, ``, lines 362–366 & 370–376)

- **Source statement**: For $\delta \ge 3$ and even $k \in \mathbb{N}$ ($k \ge 2$), $G_{\delta, k}$ is written as the sequential sum
  $$\overline{K}_1 + \overline{K}_\delta + \overline{K}_{\delta - 1} + \overline{K}_1 + \left[\overline{K}_1 + \overline{K}_{\delta - 1} + \overline{K}_{\delta - 1} + \overline{K}_1\right]^{k - 2} + \overline{K}_1 + \overline{K}_\delta + \overline{K}_{\delta - 1} + \overline{K}_1,$$
  and stated to have minimum degree $\delta$, median total distance $2\delta k^2 + 4k - 3$, and margin total distance $(2\delta k + 2)(2k - \tfrac{1}{2})$.
- **Discrepancy and counterexample**: Because the final four-block group is written in unreversed order $\overline{K}_1 + \overline{K}_\delta + \overline{K}_{\delta - 1} + \overline{K}_1$, the unique vertex in the last $\overline{K}_1$ block is adjacent only to $\overline{K}_{\delta - 1}$ and therefore has degree $\delta - 1$. Consequently, the literal graph (`literalNecklaceGraph` in `TriangleFreeNecklace.lean`) has minimum degree $\delta - 1 \ne \delta$ for all $\delta \ge 3$ and $k \ge 2$ (`literalNecklaceGraph_minDegree`, `literalNecklaceGraph_minDegree_ne`), and at $(\delta, k) = (3, 2)$ ($n = 14$) its minimum and maximum transmissions are $28$ and $50$ rather than $29$ and $49$ (`literalNecklaceGraph_three_two_transmissions`).
- **Formalization**: Reversing the final four-block group to $\overline{K}_1 + \overline{K}_{\delta - 1} + \overline{K}_\delta + \overline{K}_1$ produces a palindromic block sequence (`extremalNecklaceGraph` in `TriangleFreeNecklace.lean`) with minimum degree $\delta$ (`extremalNecklaceGraph_minDegree`) for which every stated formula in Example 3.1 holds verbatim (`transmission_median_extremalNecklaceGraph`, `transmission_margin_extremalNecklaceGraph_real`, `proximity_extremalNecklaceGraph`, `remoteness_extremalNecklaceGraph`, `remoteness_sub_proximity_extremalNecklaceGraph_sharpness`).

---

### 2. Characteristic-$2$ Nucleus Choice in $H_q'$ and $H_{q, k}$ (`main.tex`, Section 3, Example 3.2, ``, lines 462–469)

- **Source statement**: For a prime power $q = \delta + 1$ with $\delta \ge 3$, let $z$ be a self-orthogonal vertex of the projective polarity graph $H_q$ over $GF(q)$ and let $u, v$ be two neighbors of $z$ in $H_q$. The text states that $H_q' = H_q - z - M$ and the $k$-copy chained graph $H_{q, k}$ ($k \ge 2$) have minimum degree $q - 1 = \delta$.
- **Discrepancy and counterexample**: A vertex of $H_q'$ achieves degree $q - 1$ if and only if it lies in $(N_{H_q}(u) \setminus \{z\}) \cup (N_{H_q}(v) \setminus \{z\})$ and is self-orthogonal (`minDegree_puncturedOrthogonalityGraph_eq_sub_one_iff` in `ProjectivePolarityGraph.lean`). In odd characteristic every choice of $(z, u, v)$ satisfies this condition (`exists_selfOrthogonal_neighbor_of_char_ne_two`). When $\mathrm{char}(GF(q)) = 2$, however, $x_0^2 + x_1^2 + x_2^2 = (x_0 + x_1 + x_2)^2$, so the $q + 1$ self-orthogonal points are precisely the neighbors of the nucleus $[1 : 1 : 1]$ (`isSelfOrthogonal_iff_adj_charTwoNucleus`). If neither $u$ nor $v$ is chosen to be $[1 : 1 : 1]$—for example over $GF(4)$ (`GaloisField 2 2`, $q = 4$, $\delta = 3$)—then no vertex in $(N_{H_4}(u) \setminus \{z\}) \cup (N_{H_4}(v) \setminus \{z\})$ is self-orthogonal, and both $H_4'$ and $H_{4, k}$ have minimum degree $4 \ne 3$ (`exists_charTwo_nonNucleus_minDegree_ne`, `exists_charTwo_chained_minDegree_ne`).
- **Formalization**: Choosing $(z, u, v)$ so that $u$ or $v$ has a self-orthogonal neighbor distinct from $z$ (in particular, taking $u = [1 : 1 : 1]$ in characteristic $2$, which exists for every prime power $q \ge 4$ by `exists_valid_puncture_of_four_le_card`) yields $\delta(H_q') = \delta(H_{q, k}) = q - 1 = \delta$ across all prime powers $q \ge 4$ (`minDegree_chainedOrthogonalityGraph`).

---

### 3. Algebraic Simplification in the Radius-Sharpness Remark (`main.tex`, Section 5, Proof of Corollary 5.2, ``, lines 899–902)

- **Source statement**: Substituting $\mathrm{rad}(G_{\delta, k}) = \frac{n - 2}{\delta}$ and $\pi(G_{\delta, k}) = \frac{n + 1}{2\delta} - \frac{6\delta + 3}{2\delta(n - 1)}$ for $G_{\delta, k}$ ($n = 2k\delta + 2$, $\delta \ge 3$, $k \ge 2$ even), the text writes
  $$\mathrm{rad}(G_{\delta, k}) - \pi(G_{\delta, k}) = \frac{n - 2}{\delta} - \frac{n + 1}{2\delta} + \frac{6\delta + 3}{2\delta(n - 1)} = \frac{n - 1}{2\delta} + \frac{6\delta + 5}{2\delta(n - 1)},$$
  and remarks that this differs from the Corollary 5.2 upper bound $\frac{n - 1}{2\delta} + \frac{11}{2}$ by less than $4$.
- **Discrepancy and counterexample**: Combining $\frac{2(n - 2) - (n + 1)}{2\delta}$ gives $\frac{n - 5}{2\delta} + \frac{6\delta + 3}{2\delta(n - 1)}$ (`radius_sub_proximity_extremalNecklaceGraph`). At $(\delta, k) = (3, 2)$ ($n = 14$), $\frac{n - 1}{2\delta} + \frac{11}{2} = \frac{23}{3}$ while $\mathrm{rad}(G_{3, 2}) - \pi(G_{3, 2}) = 4 - \frac{29}{13} = \frac{23}{13}$, so the difference is $\frac{230}{39} \approx 5.897 > 4$ (`radius_sub_proximity_extremalNecklaceGraph_three_two_gt_four`).
- **Formalization**: Using the exact identity $\mathrm{rad}(G_{\delta, k}) - \pi(G_{\delta, k}) = \frac{n - 5}{2\delta} + \frac{6\delta + 3}{2\delta(n - 1)}$, the additive gap to $\frac{n - 1}{2\delta} + \frac{11}{2}$ equals $\frac{11}{2} + \frac{2}{\delta} - \frac{6\delta + 3}{2\delta(n - 1)} < \frac{37}{6}$ for all $\delta \ge 3$ and even $k \ge 2$ (`radius_sub_proximity_extremalNecklaceGraph_sharpness`), confirming additive-constant sharpness of Corollary 5.2.

## Source & Attribution

- **Title**: *On the difference between proximity and other distance parameters in triangle-free graphs and $C_4$-free graphs*
- **Author(s)**: Peter Dankelmann, Sonwabile Mafunda
- **Copyright**: Copyright © 2021 Peter Dankelmann, Sonwabile Mafunda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02500 (`arXiv:2106.02500v1`, submitted 2021-06-04); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, corollary, extremal graph construction, and sharpness calculation in `arXiv:2106.02500v1` (Sections 1–5) is formalized in `namespace Papers.arxiv_2106_02500` on `Mathlib`'s canonical `SimpleGraph V` and `Projectivization F (Fin 3 → F)` carriers under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture hypotheses.

All numbered theorem, lemma, and corollary statements in Sections 1–5 hold verbatim as stated in `arXiv:2106.02500v1`. Three minor statement discrepancies in the extremal constructions and sharpness remarks (Section 3 Examples 3.1–3.2 and Section 5 Corollary 5.2 remark) are accompanied by formal counterexamples on the literal formulations and proved in sharp amended form; see `## Formalization Notes` for details.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2106_02500.lean` | Top-level umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2106_02500/Defs.lean` | Section 1–2 & 5 definitions (`avgDist`, `proximity`, `remoteness`, `SimpleGraph.closedNeighborSet`, `SimpleGraph.setClosedNeighborSet`, `distLayer`, `distAtMost`, `distAtLeast`, `distToSet`, `totalDistOn`, `IsMedianVertex`, `IsMarginVertex`, `graphRadius`, `seqSumGraph`, `fourBlockRepeat`, `edgeNeighborSet`, `edgeDist`), geodesic packing lemmas, Lemma 3.2 (`ncard_distAtMost_two_ge_of_cycleFour_free`), and Theorem 4.1 (`diam_le_of_cliqueFree_three`, `diam_le_of_cycleFour_free`). |
| `Papers/arxiv_2106_02500/IntroductionAouchicheHansen.lean` | Theorems 1.1 and 1.2: sharp Aouchiche–Hansen upper bounds and iff equality characterizations for $\rho(G) - \pi(G)$ (path-endpoint identifications `IsPathEndpointIdentification`) and $\mathrm{diam}(G) - \pi(G)$ (paths `SimpleGraph.pathGraph n`). |
| `Papers/arxiv_2106_02500/IntroductionRadiusAH.lean` | Theorem 1.3: sharp Aouchiche–Hansen upper bound on $\mathrm{rad}(G) - \pi(G)$ and equality on even paths $P_n$, even cycles $C_n$, and odd cycles with a triangle chord (`cycleWithTriangleChord`). |
| `Papers/arxiv_2106_02500/IntroductionBounds.lean` | Theorems 1.4, 1.5, and 1.6: Dankelmann minimum-degree upper bounds on $\rho(G) - \pi(G)$, $\mathrm{diam}(G) - \pi(G)$, and $\mathrm{rad}(G) - \pi(G)$ for general finite connected graphs. |
| `Papers/arxiv_2106_02500/IntroductionSharpness.lean` | Equality in Theorem 1.3 on odd cycles with two crossed chords on four successive vertices (`cycleWithCrossedChords`), and $3k$-block sequential clique-chain sharpness (`extremalCliqueChainGraph`) for Theorems 1.4–1.6. |
| `Papers/arxiv_2106_02500/RemotenessDiam.lean` | Section 3 and Section 4 bounds: Theorem 3.1 (`remoteness_sub_proximity_le_of_cliqueFree_three`), Theorem 3.3 (`remoteness_sub_proximity_le_of_cycleFour_free`), Theorem 4.2 (`proximity_ge_of_cliqueFree_three_diam`), Corollary 4.3 (`diam_sub_proximity_le_of_cliqueFree_three`), Theorem 4.4 (`proximity_ge_of_cycleFour_free_diam`), and Corollary 4.5 (`diam_sub_proximity_le_of_cycleFour_free`). |
| `Papers/arxiv_2106_02500/RadiusProximity.lean` | Section 5 bounds: Theorem 5.1 (`proximity_ge_of_cliqueFree_three_radius`), Corollary 5.2 (`radius_sub_proximity_le_of_cliqueFree_three`), Theorem 5.3 (`proximity_ge_of_cycleFour_free_radius`), and Corollary 5.4 (`radius_sub_proximity_le_of_cycleFour_free`). |
| `Papers/arxiv_2106_02500/TriangleFreeNecklace.lean` | Example 3.1 and Corollary 4.3 / 5.2 sharpness: literal unreversed necklace (`literalNecklaceGraph`) and symmetric repaired necklace $G_{\delta, k}$ (`extremalNecklaceGraph`), exact invariants, median/margin characterizations, proximity/remoteness formulas, and additive-constant sharpness bounds. |
| `Papers/arxiv_2106_02500/TriangleFreeTwinExtension.lean` | Example 4.1 and Theorem 5.1 sharpness: general false-twin extension (`falseTwinExtension`), twin-extended necklaces $G^n_{\delta, k}$ (`twinExtendedNecklaceGraph`) for $d \equiv 7 \pmod{8}$, modified arbitrary-diameter necklaces (`anyDiamNecklaceGraph`) for all $d \ge 5$, and intended-domain joint non-vacuity (`extremalNecklaceGraph_three_four_joint_nonvacuity`). |
| `Papers/arxiv_2106_02500/ProjectivePolarityGraph.lean` | Example 3.2 polarity graphs: projective orthogonality graph $H_q$ (`orthogonalityGraph`), perfect matching $M$ (`puncturedMatchingEquiv`), punctured subgraph $H_q' = H_q - z - M$ (`puncturedOrthogonalityGraph`) of diameter $4$, and characteristic-$2$ nucleus characterization (`isSelfOrthogonal_iff_adj_charTwoNucleus`, `exists_charTwo_nonNucleus_minDegree_ne`). |
| `Papers/arxiv_2106_02500/CycleFourFreeChain.lean` | Example 3.2 chained graphs $H_{q, k}$ (`chainedOrthogonalityGraph`), exact diameter $5k - 1$ and radius $\frac{5}{2} k$, explicit $\mathcal{O}(1)$ bounds on $\pi(H_{q, k})$, $\rho(H_{q, k})$, $\rho - \pi$, $\mathrm{diam} - \pi$, and $\mathrm{rad} - \pi$, asymptotic $n$-coefficient ratio limit (`tendsto_cycleFour_ball_coeff_ratio`), and intended-domain joint non-vacuity over $\mathbb{F}_5$ and $\mathbb{F}_4$. |

## Summary of Main Results

| Source Item (`arXiv:2106.02500v1`) | Principal Lean Declaration(s) |
|:--- |:--- |
| Theorem 1.1 (``) | `remoteness_sub_proximity_le_aouchiche_hansen`, `remoteness_sub_proximity_eq_aouchiche_hansen_iff` |
| Theorem 1.2 (``) | `diam_sub_proximity_le_aouchiche_hansen`, `diam_sub_proximity_eq_aouchiche_hansen_iff` |
| Theorem 1.3 (``) | `radius_sub_proximity_le_aouchiche_hansen`, `radius_sub_proximity_pathGraph_even`, `radius_sub_proximity_cycleGraph_even`, `radius_sub_proximity_cycleWithTriangleChord_odd`, `radius_sub_proximity_cycleWithCrossedChords_odd` |
| Theorem 1.4 (``) | `remoteness_sub_proximity_le_dankelmann`, `remoteness_sub_proximity_extremalCliqueChainGraph_sharpness` |
| Theorem 1.5 (``) | `diam_sub_proximity_le_dankelmann`, `diam_sub_proximity_extremalCliqueChainGraph_sharpness` |
| Theorem 1.6 (``) | `radius_sub_proximity_le_dankelmann`, `radius_sub_proximity_extremalCliqueChainGraph_sharpness` |
| Theorem 3.1 (``) | `remoteness_sub_proximity_le_of_cliqueFree_three` |
| Example 3.1 (``) | `extremalNecklaceGraph`, `proximity_extremalNecklaceGraph`, `remoteness_extremalNecklaceGraph`, `remoteness_sub_proximity_extremalNecklaceGraph_sharpness` |
| Lemma 3.2 (``) | `ncard_distAtMost_two_ge_of_cycleFour_free`, `ncard_metricBall_two_ge_of_cycleFour_free_le` |
| Theorem 3.3 (``) | `remoteness_sub_proximity_le_of_cycleFour_free` |
| Example 3.2 (``) | `orthogonalityGraph`, `puncturedOrthogonalityGraph`, `chainedOrthogonalityGraph`, `remoteness_sub_proximity_chainedOrthogonalityGraph_bound`, `tendsto_cycleFour_ball_coeff_ratio` |
| Theorem 4.1 (``) | `diam_le_of_cliqueFree_three`, `diam_le_of_cycleFour_free` |
| Theorem 4.2 (``) | `proximity_ge_of_cliqueFree_three_diam` |
| Example 4.1 (``) | `falseTwinExtension`, `twinExtendedNecklaceGraph_sharpness_summary`, `anyDiamNecklaceGraph_sharpness` |
| Corollary 4.3 (``) | `diam_sub_proximity_le_of_cliqueFree_three`, `diam_sub_proximity_extremalNecklaceGraph_sharpness` |
| Theorem 4.4 (``) | `proximity_ge_of_cycleFour_free_diam` |
| Corollary 4.5 (``) | `diam_sub_proximity_le_of_cycleFour_free`, `diam_sub_proximity_chainedOrthogonalityGraph_bound` |
| Definition 5.1 (edge distance & neighborhood) | `edgeDist`, `edgeNeighborSet` |
| Theorem 5.1 (``) | `proximity_ge_of_cliqueFree_three_radius`, `proximity_falseTwinExtension_extremalNecklaceGraph_radius_sharpness` |
| Corollary 5.2 (``) | `radius_sub_proximity_le_of_cliqueFree_three`, `radius_sub_proximity_extremalNecklaceGraph_sharpness` |
| Theorem 5.3 (``) | `proximity_ge_of_cycleFour_free_radius` |
| Corollary 5.4 (``) | `radius_sub_proximity_le_of_cycleFour_free`, `radius_sub_proximity_chainedOrthogonalityGraph_bound` |
