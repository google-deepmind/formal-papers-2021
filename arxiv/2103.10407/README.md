# Explicit Constructions of Finite Groups as Monodromy Groups (`arXiv:2103.10407`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Explicit Constructions of Finite Groups as Monodromy Groups* (`arXiv:2103.10407`, 2021-03-18) by Ra-Zakee Muhammad, Javier Santiago, and Eyob Tsegaye.

All definitions, lemmas, theorems, counterexamples, and amended statements are formalized inside `namespace Papers.arxiv_2103_10407` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two statements in the source manuscript require side conditions (`triangleFuchsian` fails for non-cyclic finite spherical and Euclidean triangle groups, and `mainResultTriangle` (ii)–(iii) fail at degrees `n = 3, 4` for non-cyclic subgroups such as `S_3` and `S_4`); both are formally refuted and repaired with sharp hypotheses, leaving both constructive proofs of Greenberg's theorem (`greenberg_via_freeGroup` and `greenberg_via_triangleGroup`) intact. See `## Formalization Notes` for full details.

## Formalization Notes

Source: Ra-Zakee Muhammad, Javier Santiago, and Eyob Tsegaye, *Explicit Constructions of Finite Groups as Monodromy Groups*, `arXiv:2103.10407` (`main.tex`).

Two compiled statements in `arXiv:2103.10407` omit standard hyperbolicity/cyclicity side conditions in their literal wording. Both are formally refuted on genuine carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and replaced by sharp amended theorems that preserve every downstream construction of the paper (in particular, both constructive proofs of Greenberg's theorem in `FreeConstruction.lean` and `TriangleConstruction.lean` hold unconditionally).

### 1. Theorem `triangleFuchsian` (`main.tex:148-150`)

- **Literal statement (`main.tex:148-150`)**: States unconditionally that for all $m, n, k \in \mathbb{N}$, the triangle group $\Delta(m, n, k)$ is a Fuchsian subgroup of $\mathrm{PSL}_2(\mathbb{R})$.
- **Note**: Every finite subgroup of $\mathrm{PSL}_2(\mathbb{R})$ is cyclic (and every discrete abelian subgroup of $\mathrm{PSL}_2(\mathbb{R})$ is cyclic). Consequently:
  1. Finite non-cyclic spherical triangle groups — $\Delta(2, 2, m) \simeq D_m$ ($m \ge 2$), $\Delta(2, 3, 2) \simeq D_3 \simeq S_3$, $\Delta(2, 3, 3) \simeq A_4$, $\Delta(2, 4, 3) \simeq \Delta(2, 3, 4) \simeq S_4$, and $\Delta(2, 3, 5) \simeq A_5$ — admit no injective homomorphism into $\mathrm{PSL}_2(\mathbb{R})$.
  2. Euclidean crystallographic triangle groups — $\Delta(3, 3, 3)$, $\Delta(2, 4, 4)$, and $\Delta(2, 3, 6)$ — contain a $\mathbb{Z}^2$ translation subgroup and therefore admit no discrete embedding into $\mathrm{PSL}_2(\mathbb{R})$.
- **Formal refutations (`Papers/arxiv_2103_10407/FiniteSubgroupsPSL2R.lean`)**:
  - `Papers.arxiv_2103_10407.not_exists_fuchsian_triangleGroup_two_two` ($m \ge 2$)
  - `Papers.arxiv_2103_10407.not_exists_fuchsian_triangleGroup_two_three_two`
  - `Papers.arxiv_2103_10407.not_exists_fuchsian_triangleGroup_two_four_three`
  - `Papers.arxiv_2103_10407.not_exists_fuchsian_triangleGroup_two_three_three`
  - `Papers.arxiv_2103_10407.not_exists_fuchsian_triangleGroup_two_three_four`
  - `Papers.arxiv_2103_10407.not_exists_fuchsian_triangleGroup_two_three_five`
  - `Papers.arxiv_2103_10407.not_exists_fuchsian_triangleGroup_three_three_three`
  - `Papers.arxiv_2103_10407.not_exists_fuchsian_triangleGroup_two_four_four`
  - `Papers.arxiv_2103_10407.not_exists_fuchsian_triangleGroup_two_three_six`
  - `Papers.arxiv_2103_10407.triangleFuchsian_literal_false`
- **Adjusted formulations (`Papers/arxiv_2103_10407/FiniteSubgroupsPSL2R.lean`)**:
  - Hyperbolic signature (`1/m + 1/n + 1/k < 1`, with `0` representing `∞`): `triangleFuchsian_of_isHyperbolic`, `triangleFuchsian_of_hyperbolic_params`, and `exists_fuchsian_triangleGroup_of_hyperbolic_params` realize $\Delta(m, n, k)$ as a cofinite Fuchsian subgroup of $\mathrm{PSL}_2(\mathbb{R})$.
  - Order-1 cyclic signature (`1 ∈ {m, n, k}`): `triangleFuchsian_of_eq_one` realizes $\Delta(m, n, k) \simeq \mathrm{ZMod}(d)$ inside $\mathrm{PSL}_2(\mathbb{R})$ via `⟨rotation (π / d)⟩` ($d > 0$) or `⟨genA⟩ ≤ Γ(2)` ($d = 0$).

### 2. Theorem `mainResultTriangle` (ii)–(iii) at $n = 3, 4$ (`main.tex:96-99, 202-211`)

- **Literal statement (`main.tex:84-101, 202-211`)**: Applies parts (ii)–(iii) uniformly for all degrees $n$ and all subgroups $G \le S_n$, using `triangleFuchsian` at `main.tex:202` to regard $\Gamma = \varphi^{-1}(G)$ and $\Gamma' = \ker \varphi$ inside $\Delta(2, n, n - 1)$ as Fuchsian subgroups of $\mathrm{PSL}_2(\mathbb{R})$.
- **Note**: Part (i) holds for all $n \ge 2$ (`mainResultTriangle_i`), with $\varphi \colon \Delta(2, n, n - 1) \to S_n$ being an isomorphism for $n \in \{2, 3, 4\}$. However, at $n = 3$ and $n = 4$ the ambient triangle groups $\Delta(2, 3, 2) \simeq S_3$ and $\Delta(2, 4, 3) \simeq S_4$ are finite and non-cyclic. Taking $G = S_3$ (at $n = 3$) or $G = S_4$ (at $n = 4$) gives $\Gamma = \varphi^{-1}(G) \simeq S_n$, which admits no injective homomorphism into $\mathrm{PSL}_2(\mathbb{R})$ and thus cannot be a Fuchsian subgroup of $\mathrm{PSL}_2(\mathbb{R})$.
- **Formal refutations (`Papers/arxiv_2103_10407/TriangleConstruction.lean`)**:
  - `Papers.arxiv_2103_10407.mainResultTriangle_ii_counterexample_three`
  - `Papers.arxiv_2103_10407.mainResultTriangle_ii_counterexample_four`
  - `Papers.arxiv_2103_10407.mainResultTriangle_ii_literal_false`
- **Adjusted formulations (`Papers/arxiv_2103_10407/TriangleConstruction.lean`)**:
  - Restricting to degrees where $\Delta(2, n, n - 1)$ admits a Fuchsian realization (`n ≥ 5`, where $\frac{1}{2} + \frac{1}{n} + \frac{1}{n-1} < 1$, or `n = 2`, where $\Delta(2, 2, 1) \simeq C_2$ is cyclic) recovers both (ii) and (iii) in full: `mainResultTriangle_repaired_of_five_le`, `mainResultTriangle_repaired_two`, and `mainResultTriangle_repaired`.
  - Since Cayley's theorem embeds any finite group $G$ into $S_n$ for $n = \max(\lvert G \rvert, 5) \ge 5$, the paper's constructive proof of Greenberg's theorem (`greenberg_via_triangleGroup`) stays entirely within the hyperbolic regime $n \ge 5$ and remains valid without change.

## Source & Attribution

- **Title**: *Explicit Constructions of Finite Groups as Monodromy Groups*
- **Author(s)**: Ra-Zakee Muhammad, Javier Santiago, Eyob Tsegaye
- **Copyright**: Copyright © 2021 Ra-Zakee Muhammad, Javier Santiago, Eyob Tsegaye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.10407 (`arXiv:2103.10407v1`); arXiv math.GR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2103_10407.lean](Papers/arxiv_2103_10407/) | Root umbrella re-exporting all modules |
| [Defs.lean](Papers/arxiv_2103_10407/Defs.lean) | Fuchsian subgroups (`IsFuchsian`), quotient projections on `ℍ` and `freeLocus`, `Γ(2)` (`gammaTwoPSL`), `freeSubgroup r`, triangle generators `(triGen0, triGen1, triGenInfty)`, and `triangleToPerm` |
| [FuchsianMonodromy.lean](Papers/arxiv_2103_10407/FuchsianMonodromy.lean) | Neighborhood definition of Fuchsian groups, subgroup inheritance, discreteness of `PSL(2, ℤ)` and subgroups of `SL(2, ℤ)`, covering map `freeQuotientProj`, normal-core monodromy isomorphism, and `normalIntersection` |
| [FiniteSubgroupsPSL2R.lean](Papers/arxiv_2103_10407/FiniteSubgroupsPSL2R.lean) | Cyclic obstruction for finite subgroups of `PSL(2, ℝ)`, counterexamples to `triangleFuchsian`, and adjusted formulations for hyperbolic and order-1 cyclic parameters |
| [FreeConstruction.lean](Papers/arxiv_2103_10407/FreeConstruction.lean) | Identifications `Γ(2) ≃* F_2 ≃* Δ(0, 0, 0)`, Lemma `frContainsFtwo` via ping-pong on `ℤ × ℤ`, Theorem `mainResultFree` (with Schreier rank), `greenberg_via_freeGroup`, and presentation remark |
| [TriangleConstruction.lean](Papers/arxiv_2103_10407/TriangleConstruction.lean) | Theorem `mainResultTriangle` (i), counterexamples to (ii) at `n = 3, 4`, adjusted formulations for `n = 2` and `n ≥ 5`, Cayley realization `greenberg_via_triangleGroup`, and `F_2 / N → F_2 / K` quotient remark |

## Source Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2103_10407` | Status |
|:--- |:--- |:--- |
| Def 2.1 (`main.tex:109-111`) | `IsFuchsian`, `isFuchsian_iff_forall_mem_exists_nhds` | Verified |
| Rmk (`main.tex:113`) | `IsFuchsian.mono`, `isFuchsian_psl2zToPSL2R_range`, `isFuchsian_map_sl2zToPSL2R` | Verified |
| Normal-core monodromy (`main.tex:116`) | `isCoveringMap_freeQuotientProj`, `mem_normalCore_subgroupOf_iff`, `normalCore_subgroupOf_eq_iInf`, `le_normalCore_subgroupOf_of_normal`, `monodromyGroup_freeQuotientProj_equiv_quotientNormalCore` | Verified |
| Cor `normalIntersection` (`main.tex:118-119`) | `normalIntersection`, `monodromyGroup_freeQuotientProj_ker_equiv` | Verified |
| `Γ(2) ≃ F_2` (`main.tex:123-124`) | `gammaTwoPSL_eq_closure`, `gammaTwoPSL_equiv_freeGroup` | Verified |
| Lemma `frContainsFtwo` (`main.tex:125-126`) | `frContainsFtwo`, `freeGroup_equiv_freeSubgroup`, `rank_freeSubgroup` | Verified |
| Def `Δ(m, n, k)` (`main.tex:136-144`) | `TauCeti.TriangleGroup`, `triGen0`, `triGen1`, `triGenInfty`, `liftTriangle` | Verified |
| Thm `triangleFuchsian` (`main.tex:148-150`) | `triangleFuchsian_literal_false` (refuted); `triangleFuchsian_of_isHyperbolic`, `triangleFuchsian_of_hyperbolic_params`, `triangleFuchsian_of_eq_one` (repaired) | Repaired (see `## Formalization Notes`) |
| Rmk `Γ(2) ≃ Δ(∞, ∞, ∞)` (`main.tex:152-154`) | `gammaTwoPSL_equiv_triangleZero` | Verified |
| Thm `mainResultFree` (`main.tex:168-183`) | `mainResultFree_i`, `mainResultFree_ii`, `mainResultFree_monodromyEquiv`, `mainResultFree`, `greenberg_via_freeGroup` | Verified |
| Presentation Rmk (`main.tex:185-187`) | `ker_eq_normalClosure_of_presentedGroupEquiv`, `ker_eq_map_of_quotientEquiv` | Verified |
| Thm `mainResultTriangle` (i) (`main.tex:93, 201`) | `mainResultTriangle_i_surjective`, `mainResultTriangle_i_bijective_of_lt_five`, `mainResultTriangle_i_not_injective_of_five_le`, `mainResultTriangle_i` | Verified |
| Thm `mainResultTriangle` (ii)–(iii) (`main.tex:96-99, 202-211`) | `mainResultTriangle_ii_counterexample_three`, `mainResultTriangle_ii_counterexample_four`, `mainResultTriangle_ii_literal_false` (refuted); `mainResultTriangle_repaired_of_five_le`, `mainResultTriangle_repaired_two`, `mainResultTriangle_repaired` (repaired) | Repaired (see `## Formalization Notes`) |
| Cayley realization (`main.tex:103`) | `cayleyPermFinHom`, `greenberg_via_triangleGroup` | Verified |
| Quotient Rmk `F_2 / N → F_2 / K` (`main.tex:213-215`) | `triangleFreeLift`, `triangleToPerm_quotient_factor`, `ker_triangleToPerm_equiv` | Verified |

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2103_10407'
```
