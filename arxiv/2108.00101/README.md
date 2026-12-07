# The Pyro Game: A Slow Intelligent Fire (`arXiv:2108.00101v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *The Pyro game: a slow intelligent fire* by Margaret-Ellen Messinger and Spencer Yarnell (`arXiv:2108.00101v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper introduces the **Pyro game**, an adversarial two-player variant of the Firefighter problem on a graph $G$: starting from a single burning root vertex $r$ at step $0$, at each subsequent round the **firefighters** first permanently protect up to $k$ unburned vertices, and then **Pyro** chooses one burning vertex and spreads the fire to all of its unprotected, unburned neighbors (whenever such a move exists). On finite graphs the objective is the maximum number of saved vertices (`msvPyro`); on infinite graphs the objective is finite-time containment (`PyroCanContain`).

## Formalization Notes

### Statement and Algorithm Discrepancies (`arXiv:2108.00101v1`)

This note records two repairable statement and algorithm discrepancies encountered while formalizing *The Pyro game: a slow intelligent fire* (`arXiv:2108.00101v1`, `NewFFandPyro.tex`), together with the corresponding counterexample and amended theorems in `Papers.arxiv_2108_00101` (proved under standard Lean axioms).

---

### 1. Sign Typo in the Corner Shield $T$ (`NewFFandPyro.tex:196`)

- **Paper statement (`NewFFandPyro.tex:194-198`)**: Section 4.1 defines the corner subset $T \subseteq S_{29}$ on the $\ell_\infty$ sphere of radius $29$ by four coordinate clauses, writing `-29 < x \le 23, |y| = 29` for the second clause on `NewFFandPyro.tex:196`, and then states $|T| = 52$ on `NewFFandPyro.tex:198` (matching Figure 3).
- **Note**: Because $-29 < x \le 23$ omits the minus sign on $-23$, the literal union has cardinality $142$ rather than $52$ (including the entire top and bottom segments $-22 \le x \le 22$, $|y| = 29$).
- **Counterexample theorem**: `Papers.arxiv_2108_00101.card_strongCornersTLiteral` proves `strongCornersTLiteral.card = 142` (in contrast to `52`) for the literal set `Papers.arxiv_2108_00101.strongCornersTLiteral`.
- **Formalization**: Correcting `-29 < x \le 23` to `-29 < x \le -23` (equivalently `23 ≤ |x| ∧ 23 ≤ |y|` on $S_{29}$) yields `Papers.arxiv_2108_00101.strongCornersT`, for which `Papers.arxiv_2108_00101.card_strongCornersT` proves `strongCornersT.card = 52`.

---

### 2. Corner-Strip Axis-Projection Test in Algorithm 6 (`NewFFandPyro.tex:215-219, 227`)

- **Paper statement (`NewFFandPyro.tex:207-219, 227`)**: In Step 4 of Algorithm 6 (`NewFFandPyro.tex:215-219`, and `NewFFandPyro.tex:227` in the proof of Theorem 7), when Pyro spreads at step $t \ge 26$ from a burning vertex $(x, y)$ at $\ell_\infty$-distance $29 - i$ from the origin for $i \in \{1, 2, 3, 4\}$, the text writes "$|x| \ge 25$ and $|y| \ge 25$" (a slip for $|x| \ge 25$ or $|y| \ge 25$ on $\|(x, y)\|_\infty = 29 - i$) and branches on whether $(x, y + i) \in D$ (protecting in $A_t$) or $(x + i, y) \in D$ (protecting in $B_t$), where $D = S_{29} \setminus T$.
- **Note**: When $(x, y)$ lies in the corner strip $23 \le |x| \le 24$ with $\|(x, y)\|_\infty = |y| = 29 - i \in \{25, 26, 27, 28\}$ (and symmetrically $23 \le |y| \le 24$ with $|x| = 29 - i$), the radial point $(x, \mathrm{sgn}(y)\cdot 29)$ lies in $T$ (so $(x, y + i) \notin D$) while $|x + i| \le 28 < 29$ (so $(x + i, y) \notin S_{29}$, hence $(x + i, y) \notin D$). Nevertheless, $(x, y)$ can still reach $D$ at step $29$ via diagonal moves into $(\pm 22, \pm 29)$ or $(\pm 21, \pm 29)$, which belong to the wall window $A_t$. For example, starting from $(24, 24)$ at step $24$, Pyro can play $(24, 25) \to (24, 26) \to (24, 27) \to (23, 28) \to (22, 29) \in D$, bypassing any strategy that only activates $A_t$ or $B_t$ when $(x, y \pm i) \in D$ or $(x \pm i, y) \in D$.
- **Counterexample theorems**:
  - `Papers.arxiv_2108_00101.strongBoundaryD_corner_strip_counterexample` proves that for every lattice point $(x, y)$ in the corner strip $23 \le |x| \le 24$, $25 \le |y| \le 28$ (which satisfies $25 \le \|(x, y)\|_\infty \le 28$) and every integer shift $i$ with $1 \le |i| \le 4$, neither $(x, y + i)$ nor $(x + i, y)$ belongs to `strongBoundaryD`.
  - `Papers.arxiv_2108_00101.literalStrongPyroStrategy_burns_sphere29` constructs the literal axis-test 2-firefighter strategy `Papers.arxiv_2108_00101.literalStrongPyroStrategy` and explicit Pyro strategy `Papers.arxiv_2108_00101.cornerEscapeAdvStrategy`, proving that Pyro burns a vertex of `strongSphere29` by step $29$.
- **Formalization**: Selecting wall window $A_t$ whenever $|x| \le 24$ (with $|y| = 29 - i$) and $B_t$ whenever $|y| \le 24$ (with $|x| = 29 - i$) — falling back to arbitrary vertices of $D$ only when $25 \le |x|$ and $25 \le |y|$, where every vertex of $S_{29}$ within $\ell_\infty$ distance $i \le 4$ already lies in $T$ — closes the corner-strip escape. This repaired strategy is formalized as `Papers.arxiv_2108_00101.strongPyroStrategy`, and `Papers.arxiv_2108_00101.strongPyroStrategy_avoids_sphere29` together with `Papers.arxiv_2108_00101.pyroContained_intStar2_two` prove containment against every Pyro strategy on `Combinatorics.Grid.intStarGraph 2`.

## Source & Attribution

- **Title**: *The Pyro game: a slow intelligent fire*
- **Author(s)**: Margaret-Ellen Messinger, Spencer Yarnell
- **Copyright**: Copyright © 2021 Margaret-Ellen Messinger, Spencer Yarnell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.00101v1 (`arXiv:2108.00101v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2108_00101/Defs.lean` | Core definitions and structural lemmas for the `k`-Pyro game and `k`-Firefighter problem on `SimpleGraph V` |
| `Papers/arxiv_2108_00101/IntroExamples.lean` | Section 1 finite-graph comparisons on paths `P_n` and the `(m + 9)`-vertex spider-clique graph `S_m` |
| `Papers/arxiv_2108_00101/Complexity.lean` | Section 2 `PYRO` decision languages and bipartite reduction `x3cToPyro` from Exact Cover by 3-Sets |
| `Papers/arxiv_2108_00101/ComplexityNP.lean` | Section 2 deterministic polynomial-time computability of `x3cToPyro` and $\mathrm{NP}$-hardness of `PYRO` on bipartite and general graphs |
| `Papers/arxiv_2108_00101/CartesianGrid.lean` | Section 3 one-firefighter Pyro containment inside $\ell_1$ radius $47$ on $\mathbb{Z}^2$, the distance-$7$ conjecture, and 3D bounds $1 \le f \le 6$ |
| `Papers/arxiv_2108_00101/StrongPyro.lean` | Section 4.1 two-firefighter Pyro containment strictly inside $\ell_\infty$ radius $29$ on the 2D strong grid, the one-firefighter conjecture, and amended statement counterexamples |
| `Papers/arxiv_2108_00101/StrongFirefighter.lean` | Section 4.2 sharp Firefighter threshold on the 2D strong grid: three firefighters per step cannot contain a fire, whereas four suffice |

## Source-to-Lean Correspondence

| Paper item (`NewFFandPyro.tex`) | Lean declaration(s) in `Papers.arxiv_2108_00101` | Notes |
|:--- |:--- |:--- |
| Section 1 (lines 46–69): Pyro game and Firefighter problem definitions | `CanSpread`, `PyroState`, `PyroFFStrategy`, `PyroAdvStrategy`, `stepPyro`, `playPyro`, `PyroContained`, `PyroCanContain`, `pyroSavedVertices`, `msvPyro`, `FirefighterState`, `FirefighterStrategy`, `stepFirefighter`, `playFirefighter`, `FirefighterContained`, `FirefighterCanContain`, `msvFirefighter` | Defined for arbitrary `SimpleGraph V` with isomorphism transport (`pyroCanContain_iff_of_iso`, `firefighterCanContain_iff_of_iso`) |
| Section 1 (lines 53–62, Figure 1): path and spider-clique `MSV` comparisons | `msvFirefighter_pathGraph_of_leaf`, `msvPyro_pathGraph_of_leaf`, `msvFirefighter_pathGraph_of_nonleaf`, `msvPyro_pathGraph_of_nonleaf`, `spiderCliqueGraph`, `msvFirefighter_spiderCliqueGraph`, `msvPyro_spiderCliqueGraph` | On `spiderCliqueGraph m` ($m \ge 4$), 1-Firefighter saves $5$ vertices while 1-Pyro saves $m + 3$ |
| Section 2, Theorem 1 (lines 100–116): `PYRO` is $\mathrm{NP}$-hard for bipartite graphs | `pyroLanguage`, `bipartitePyroLanguage`, `x3cToPyro`, `x3cToPyro_isBipartite`, `x3cToPyro_mem_iff`, `computableInPolyTime_x3cToPyro`, `polyTimeManyOneReducible_x3c_bipartitePyro`, `bipartitePyroLanguage_isNPHard`, `pyroLanguage_isNPHard` | Polynomial-time many-one reduction from `Computability.canonicalExactThreeCoverLanguage` via deterministic `ArrayMachine` execution |
| Section 3, Algorithm 2 (lines 147–159) and Theorem 3 (lines 161–175): 1-firefighter Cartesian-grid containment avoiding $D_{48}$ | `T_cart`, `threatSet`, `threatCenterSet`, `closestToCenter`, `cartPyroStrategy`, `cartPyroStrategy_avoids_sphere48`, `pyroContained_intLattice2_one`, `pyroContained_gridGraphZ2_one` | Proved on both `Combinatorics.Grid.intLatticeGraph 2` and `Combinatorics.Grid.gridGraphZ2` |
| Section 3, Conjecture 4 (line 179): 1-firefighter distance-$7$ bound on $\mathbb{Z}^2$ | `cartesianPyroSevenConjecture`, `pyroCanContain_of_cartesianPyroSevenConjecture` | Stated as a `Prop` definition with containment corollary |
| Section 3, Question 5 (lines 182–184): minimum firefighters on $\mathbb{Z}^3$ | `minFirefightersCart3D`, `minFirefightersCart3D_mem`, `one_le_minFirefightersCart3D`, `minFirefightersCart3D_le_six` | Formalized on `Combinatorics.Grid.intLatticeGraph 3` together with $1 \le f \le 6$ |
| Section 4.1, Algorithm 6 (lines 207–219) and Theorem 7 (lines 223–239): 2-firefighter containment on the 2D strong grid | `strongSphere29`, `strongCornersT`, `strongBoundaryD`, `strongPyroStrategy`, `strongPyroStrategy_avoids_sphere29`, `pyroContained_intStar2_two` | Keeps all burned vertices inside $\ell_\infty$ radius $28$ on `Combinatorics.Grid.intStarGraph 2`; see `## Formalization Notes` for corner-strip repair |
| Section 4.1, Conjecture 8 (line 243): 1 firefighter cannot contain Pyro on the 2D strong grid | `strongGridPyroOneConjecture` | Stated as `¬ PyroCanContain (intStarGraph 2) 1 0` |
| Section 4.2, Theorem 9 (lines 255–283): 3 firefighters per step cannot contain a fire in the Firefighter problem on the 2D strong grid | `not_firefighterCanContain_intStar2_three` | Proved on `Combinatorics.Grid.intStarGraph 2` via outer-shell and half-space strong-neighborhood growth bounds |
| Section 4.2, Corollary 10 and Figure 5 (lines 285–295): 4 firefighters per step suffice on the 2D strong grid | `fourFFStrategy`, `fourFFStrategy_contained`, `firefighterCanContain_intStar2_four` | Explicit eight-round barrier strategy enclosing the burned region inside $[-1, 4] \times [-7, 0]$ |

## Statement and Proof Notes

Minor typographical and corner-strip discrepancies in Section 4.1 of `NewFFandPyro.tex` (along with their public counterexample theorems and amended formulations in `StrongPyro.lean`) are documented in `## Formalization Notes`. In Section 4.2, the proof of `not_firefighterCanContain_intStar2_three` establishes the exact paper statement directly by tracking the outer-shell and half-space strong neighborhoods up to the first step at which at least two bounding-box extents stop growing, avoiding a protection-timing subtlety in the paper's corner-popping step.
