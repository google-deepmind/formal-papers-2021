# Formalization of Pasini (`arXiv:2105.12616v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Antonio Pasini, *"Computations regarding certain graphs associated to finite polar spaces"* (`arXiv:2105.12616v1`, `main.tex`). All six discrepancies below admit concrete counterexamples on classical finite polar spaces proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Papers/arxiv_2105_12616/ErrataCounterexamples.lean`](Papers/arxiv_2105_12616/ErrataCounterexamples.lean), together with adjusted formulations and full proofs of all downstream theorems and corollaries in the paper.

---

### 1. Reversed Hypothesis in Proposition 2.7 (`main.tex:223-225`)

- **Printed statement (`main.tex:223-225`)**: Under the standing assumption $i < j$ of Section 2, Proposition 2.7 states: *"If $|\Delta_i| \leq |\Delta_j|$ then $2n - 3 + \log_s t \leq i + 2j$."*
- **Discrepancy & counterexample**: Under $i < j$ and $|\Delta_i| \leq |\Delta_j|$, the inequality fails for small indices. On the symplectic polar space $W(9, \mathbb{F}_2)$ ($n = 5, s = 2, t = 2$) with $(i, j) = (0, 1)$, we have $|\Delta_0| \le |\Delta_1|$, whereas $2n - 3 + \log_s t = 8 > 2 = i + 2j$.
  - Formal refutation: `Papers.arxiv_2105_12616.errata_lemma_com_4_counterexample` (`ErrataCounterexamples.lean`).
- **Adjusted formulation & downstream resolution**: Reversing the cardinality hypothesis to $|\Delta_j| \le |\Delta_i|$ restores validity across all $2 \le s$, `HasClassicalOrderRatio s t`, and $i < j < n$:
  - `Papers.arxiv_2105_12616.lemma_com_4_repaired_int`
  - `Papers.arxiv_2105_12616.lemma_com_4_repaired`
  - `Papers.arxiv_2105_12616.natCard_rankSubspace_lemma_com_4_repaired`
  This repaired direction matches the application in Corollary 2.8 (`main.tex:229-231`, `cor_delta_eq_bounds`) and in the tables of Proposition 2.9 (`main.tex:295, 318`).

---

### 2. Typo in the Special-Case Formula for $\chi_2$ in Remark 4 (`main.tex:328`)

- **Printed formula (`main.tex:328`)**: In Remark 4 (Section 2.3) for $(n, i, j) = (5, 2, 3)$ and $t = s$, the degree of $(\Delta_2, \perp \cup \approx)$ is written $\chi_2 = \kappa_2 + s^5(s^3 + s + 1)$.
- **Discrepancy & counterexample**: By Eq. (20) (`main.tex:465`), $\lambda_2 = s^{2\cdot 5 - 2\cdot 2 - 2} \cdot s \cdot (s^3 - 1)/(s - 1) = s^5(s^2 + s + 1)$ rather than $s^5(s^3 + s + 1)$. The printed expression disagrees with the actual degree $\chi_2$ for every $s \ge 2$.
  - Arithmetic refutation for all $s \ge 2$: `Papers.arxiv_2105_12616.errata_remark_chi_two_arithmetic` (`ErrataCounterexamples.lean`).
  - Genuine-carrier counterexample on $W(9, \mathbb{F}_2)$: `Papers.arxiv_2105_12616.errata_remark_chi_two_counterexample` (`ErrataCounterexamples.lean`).
- **Adjusted formulation & downstream resolution**: `Papers.arxiv_2105_12616.chiFormula_five_two_repaired` establishes $\chi_2 = \kappa_2 + s^5(s^2 + s + 1)$, and `Papers.arxiv_2105_12616.chiFormula_five_three_lt_two` proves the resulting strict separation $\chi_3 < \chi_2$ for all $s \ge 2$.

---

### 3. Claim $\chi_i < \chi_0$ for All $i > 0$ (`main.tex:340`)

- **Printed claim (`main.tex:340`)**: In the opening overview of Section 3, after noting $\chi_0 = |\Delta_0| - 1$, the paper writes: *"...while $\chi_i < \chi_0$ for every $i > 0$."*
- **Discrepancy & counterexample**: Because $|\Delta_i|$ can exceed $|\Delta_0|$ in the lower range $0 < i < (n - 2)/2$, the degree $\chi_i$ can exceed $\chi_0$. On the symplectic polar space $W(7, \mathbb{F}_2)$ ($n = 4, s = 2, t = 2$) at $i = 1$, `perpOrApproxGraph` is regular of degree $\chi_0 = 254$ on $\Delta_0$ and of degree $\chi_1 = 426$ on $\Delta_1$, so $\chi_1 < \chi_0$ fails.
  - Formal refutation: `Papers.arxiv_2105_12616.errata_sec3_chi_lt_chi_zero_counterexample` (`ErrataCounterexamples.lean`).
- **Downstream resolution**: No theorem in the paper relies on $\chi_i < \chi_0$. Theorem 1.8 uses Proposition 3.6 ($\chi_j < \chi_i$ for $(n-2)/2 \le i < j < n$, `chiFormula_lt_of_le_sub`), and Corollary 1.6 uses $\chi_{n-2} < \kappa_i < \chi_i$ for $1 \le i < (n-2)/2$ (`chiFormula_sub_two_lt_kappaFormula` and `kappaFormula_lt_chiFormula`).

---

### 4. Omitted $(i, j, s) = (0, n - 2, 2)$ Guard in Proposition 1.3 (`main.tex:79-85`)

- **Printed statement (`main.tex:79-85`, citing `[DSP]`)**: For $i < j < n - 1$ with $i + j - k = n - 1$, Proposition 1.3 states unconditionally across all finite polar spaces that for distinct $X, Y \in \Delta_u$ ($u \in \{i, j\}$):
  - (1) if $h(\Delta) > 2$, then $\mathrm{N}(\mathrm{N}(X, Y)) = \{X, Y\} \iff X \perp Y$;
  - (2) if $h(\Delta) = 2$, then $\mathrm{N}(\mathrm{N}(X, Y)) = \{X, Y\} \iff X \perp Y \text{ or } X \approx Y$.
- **Discrepancy & counterexamples**: When $s = 2$ and $(i, j) = (0, n - 2)$ (so $u = j = n - 2$ compares submaximal subspaces via common point neighbors), both parts fail:
  - For $h(\Delta) = 3 > 2$ on $W(5, \mathbb{F}_2)$ ($n = 3, s = 2, t = 2, i = 0, j = 1$), two distinct perpendicular lines `symplecticWitnessX` and `symplecticWitnessY` satisfy $X \perp Y$, yet every common point neighbor in $\Gamma_{0,1;-1,2}$ is also adjacent to `symplecticWitnessX'`, so `¬ (weylTwinRightGraph ...).Adj symplecticWitnessX symplecticWitnessY`.
  - For $h(\Delta) = 2$ on $Q^+(5, \mathbb{F}_2)$ ($n = 3, s = 2, t = 1, i = 0, j = 1$), the intersecting lines `quadricWitnessX` and `quadricWitnessY` satisfy $X \approx Y$ (hence $X \perp Y \text{ or } X \approx Y$), yet fail adjacency in `weylTwinRightGraph`.
  - Formal refutations: `Papers.arxiv_2105_12616.errata_prop_N1_symplectic_counterexample`, `Papers.arxiv_2105_12616.errata_dspN1_unguarded_false`, and `Papers.arxiv_2105_12616.errata_prop_N1_quadric_and_N2_counterexample` (`ErrataCounterexamples.lean`).
- **Adjusted formulation & downstream resolution**: `PolarSpace.DspN1Hypothesis` incorporates the sharp guard `3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)`. When `(i, j) = (0, n - 2)`, Corollaries 1.4, 1.6, and 1.7 (`cor_N1_bis`, `cor_N2_bis`, `cor_N2_ter`) and Theorem 1.2 (`theo_1_finite`) hold unconditionally by comparing slice cardinalities via $|\Delta_0| < |\Delta_{n-2}|$ (`natCard_rankSubspace_zero_lt_sub_two`).

---

### 5. Omitted $(i, j, s) = (0, n - 2, 2)$ Guard in Proposition 1.5 (`main.tex:93-101`)

- **Printed statement (`main.tex:93-101`, citing `[DSP]`)**: Under the same hypotheses, Proposition 1.5(1) (at $u = n - 2 \ge (n - 2)/2$, $h(\Delta) > 2$) states $X \perp_{\mathrm{max}} Y \iff X \sim_u Y$ and $\mathrm{N}(X, Y)$ is a non-trivial clique, and Proposition 1.5(3) (at $u = n - 2$, $v = 0$, $h(\Delta) = 2$) states $X \approx Y \iff X \sim_u Y$ and $\mathrm{N}(X, Y)$ is a non-trivial clique.
- **Discrepancy & counterexamples**: At $s = 2$ and $(i, j) = (0, n - 2)$ ($u = j = 1$), `symplecticWitnessX` and `symplecticWitnessY` in $W(5, \mathbb{F}_2)$ satisfy $X \perp_{\mathrm{max}} Y$ while failing $X \sim_1 Y$, and `quadricWitnessX` and `quadricWitnessY` in $Q^+(5, \mathbb{F}_2)$ satisfy $X \approx Y$ while failing $X \sim_1 Y$.
  - Formal refutations: `Papers.arxiv_2105_12616.errata_prop_N1_quadric_and_N2_counterexample` and `Papers.arxiv_2105_12616.errata_dspN2_unguarded_false` (`ErrataCounterexamples.lean`).
- **Adjusted formulation & downstream resolution**: `PolarSpace.DspN2Hypothesis` likewise includes the sharp guard `3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)`. Note that in Corollary 1.7, the hypotheses $n \ge 3$ and $(n - 2)/2 \le i < j \le n - 2$ force $0 < i$, so the excluded boundary does not arise there, while `(i, j) = (0, n - 2)` in Corollary 1.6 and Theorem 1.2 is settled unconditionally by `natCard_rankSubspace_zero_lt_sub_two`.

---

### 6. Reversal of Intermediate Inequality Eq. (17) (`main.tex:387-389`)

- **Printed inequality (`main.tex:387-389`)**: In the proof of Lemma 3.1, the paper asserts termwise monotonicity $F_{i,k} G_{i,k} > F_{i+1,k} G_{i+1,k}$ for all $2i - n + 3 \le k \le i - 1$ (derived from a ratio formula at `main.tex:391-404`; the preceding expansion at `main.tex:381, 385` also writes $G_{2i-n+2}$ for $G_{i, 2i-n+2}$).
- **Discrepancy & counterexample**: The termwise inequality Eq. (17) can reverse near the lower endpoint $k = 2i - n + 3$. On the hyperbolic quadric $Q^+(11, \mathbb{F}_2)$ ($n = 6, s = 2, t = 1$) with $i = 2$ and $k = 1$ (`rk = 2`, satisfying $(n - 2)/2 \le i < n - 1$ and $2i - n + 3 = 1 \le k \le i - 1$), we have $F_{2,1} G_{2,1} = 490 < 3360 = F_{3,1} G_{3,1}$.
  - Formal refutation: `Papers.arxiv_2105_12616.errata_kappa_com_2_counterexample` (`ErrataCounterexamples.lean`).
- **Repair & downstream resolution**: Lemma 3.1 ($\kappa_{i+1} < \kappa_i$ for $(n-2)/2 \le i < n - 1$) itself holds without restriction. In `Papers.arxiv_2105_12616.PerpDegrees`, `kappaTerm_shift_lt` and `kappaFormula_succ_lt` prove it directly by pairing shifted summands $\kappa_{i+1, k+2} < \kappa_{i, k}$ across $k_{\min}(i) \le k \le i - 2$ (`rk + 2` against `rk`) together with the positive leftover term $\kappa_{i, i-1}$.

## Source & Attribution

- **Title**: *Computations regarding certain graphs associated to finite polar spaces*
- **Author(s)**: Antonio Pasini
- **Copyright**: Copyright © 2021 Antonio Pasini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.12616 (`arXiv:2105.12616v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization establishes the definitions, combinatorial cardinality bounds, graph regularity formulas, degree-separation theorems, special-case rank comparisons, and bipartite Weyl-graph automorphism results of `arXiv:2105.12616v1` in `namespace Papers.arxiv_2105_12616` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

- **Unpublished manuscript & open conjecture binders**: Results that cite the unpublished manuscript by De Schepper and Pasini (`[DSP]`) or Pasini's Conjecture 3.8 carry explicit `Prop` hypothesis binders defined on canonical finite polar space types in `PaperLib.Geometry.Incidence.PolarSpace.WeylSubspaceGraphs`:
  - `PolarSpace.DspN1Hypothesis` (Proposition 1.3, sharply guarded by `3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)`)
  - `PolarSpace.DspN2Hypothesis` (Proposition 1.5, sharply guarded by `3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)`)
  - `PolarSpace.SameCardinalitySameDegreeConjecture` (Conjecture 3.8)
- **Formalization notes**: Six discrepancies in `main.tex` are documented in `## Formalization Notes`, refuted by standard-Lean-axioms counterexample theorems on genuine classical finite polar spaces in [`Papers/arxiv_2105_12616/ErrataCounterexamples.lean`](Papers/arxiv_2105_12616/ErrataCounterexamples.lean), and paired with sharp mathematical repairs preserving all main theorems.
- **Concrete polar space witnesses**: Classical symplectic spaces $W(2n - 1, \mathbb{F}_q)$ and hyperbolic quadrics $Q^+(2n - 1, \mathbb{F}_q)$ (`PaperLib.Geometry.Incidence.PolarSpace.ClassicalModels`) inhabit all standing polar-space, order, hyperbolic-order, and main-theorem hypotheses (`witness_W5_zmod2`, `witness_W5_zmod3`, `witness_W9_zmod2`, `witness_Qplus5_zmod2`, `witness_Qplus9_zmod2`).

---

## Module Map

### Shared Library Modules (`PaperLib/Geometry/Incidence/PolarSpace/`)

- `Defs.lean`: incidence configurations, polar spaces (`Configuration.IsPolarSpace`), singular subspaces (`PolarSpace.SingularSubspace`), and perpendicularity `IsPerp`.
- `ProjectiveRank.lean`: modular projective rank lattice (`SingularSubspace.rank`), Veblen–Young condition (`HasSingularVeblenYoung`), and `IsProjectivePolarSpace`.
- `Residue.lean`: point/subspace residues (`ResiduePoint`, `ResidueLine`) preserving finite polar space structure and order shifts, together with `IsFinitePolarSpace` and hyperbolic order `HasHyperbolicOrder`.
- `Counting.lean`: arithmetic subspace count `polarSubspaceCount` and double-counting cardinalities (`natCard_singularSubspace_rank`, `natCard_not_collinear`, intersection fiber counts).
- `WeylSubspaceGraphs.lean`: slice carrier `RankSubspace P L i` ($\Delta_i$), the five regular graphs (`perpGraph`, `approxGraph`, `perpOrApproxGraph`, `perpAndApproxGraph`, `perpMaxGraph`), `weylBipartiteGraph`, twin graphs, `SwitchesClasses`, `DspN1Hypothesis`, `DspN2Hypothesis`, and `SameCardinalitySameDegreeConjecture`.
- `ClassicalModels.lean`: concrete symplectic polar spaces $W(2n - 1, F)$ and hyperbolic quadrics $Q^+(2n - 1, F)$ in characteristic-free form (including characteristic $2$).

### Paper Modules (`Papers/arxiv_2105_12616.lean` and `Papers/arxiv_2105_12616/`)

- [`Papers/arxiv_2105_12616.lean`](Papers/arxiv_2105_12616/): umbrella module re-exporting all nine paper files.
- [`Papers/arxiv_2105_12616/Basic.lean`](Papers/arxiv_2105_12616/Basic.lean): classical order predicate `HasClassicalOrderRatio`, half-exponent `logHalfIndex`, cardinality function `delta`, and unimodal maximizer `iMax`.
- [`Papers/arxiv_2105_12616/DegreeFormulas.lean`](Papers/arxiv_2105_12616/DegreeFormulas.lean): closed-form regularity degree functions `kappaFormula`, `lambdaFormula`, `chiFormula`, `xiFormula`, `muFormula`, `nuFormula`, and algebraic identities.
- [`Papers/arxiv_2105_12616/CardinalityComparison.lean`](Papers/arxiv_2105_12616/CardinalityComparison.lean): Section 2.1–2.2 cardinality comparisons, Proposition 2.2, Question 2.1, Propositions 2.3–2.4 and 2.6, repaired Proposition 2.7, and Corollaries 2.5 and 2.8.
- [`Papers/arxiv_2105_12616/PerpDegrees.lean`](Papers/arxiv_2105_12616/PerpDegrees.lean): Section 3.1 double counting (`perpGraph_isRegularOfDegree`) and degree comparisons (Lemma 3.1, Proposition 3.2, Lemma 3.3, Eq. (19), Lemma 3.4, Proposition 3.5).
- [`Papers/arxiv_2105_12616/ResidueNeighborCount.lean`](Papers/arxiv_2105_12616/ResidueNeighborCount.lean): Section 3.2 residue count `natCard_approx_not_perp`, $\chi_0 = |\Delta_0| - 1$, strict monotonicity of `lambdaFormula`, `xiFormula`, `nuFormula`, `muFormula`, and bridge inequality $\chi_{n-2} < \kappa_i$.
- [`Papers/arxiv_2105_12616/JoinAndMaxPerpDegrees.lean`](Papers/arxiv_2105_12616/JoinAndMaxPerpDegrees.lean): regularity of `perpOrApproxGraph`, `perpMaxGraph`, `perpAndApproxGraph`, `approxGraph`, `chiFormula` monotonicity (Proposition 3.6), ratio identities for `xiFormula` (Proposition 3.7), and graph non-isomorphism theorems.
- [`Papers/arxiv_2105_12616/SpecialCaseRankComparison.lean`](Papers/arxiv_2105_12616/SpecialCaseRankComparison.lean): Section 2.3 special case $j = n - 2$ (Eq. (9), Proposition 2.9, and Remark 4 closed-form degrees at $n = 5, t = s$).
- [`Papers/arxiv_2105_12616/MainTheorems.lean`](Papers/arxiv_2105_12616/MainTheorems.lean): Theorem 1.8, Corollaries 1.4, 1.6, and 1.7, finite Theorem 1.2, partial verification of Conjecture 3.8, and non-vacuity witnesses.
- [`Papers/arxiv_2105_12616/ErrataCounterexamples.lean`](Papers/arxiv_2105_12616/ErrataCounterexamples.lean): genuine-carrier counterexamples for all six compiled-source discrepancies documented in `## Formalization Notes`.

---

## Correspondence to Compiled Source (`main.tex`)

| Paper Item | Lean Declaration (`Papers.arxiv_2105_12616.*`) | Notes |
|:--- |:--- |:--- |
| Sec. 1.1 Graph $\Gamma_{i,j;k,\ell}(\Delta)$ | `PolarSpace.weylBipartiteGraph` | Shared canonical carrier |
| Theorem 1.2 (finite case) | `theo_1_finite`, `theo_1_of_sameCardinalitySameDegreeConjecture` | Uses explicit `DspN1Hypothesis` / `DspN2Hypothesis` (or `SameCardinalitySameDegreeConjecture`) |
| Proposition 1.3 (`[DSP]`) | `PolarSpace.DspN1Hypothesis` | Guarded by `3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)`; see `## Formalization Notes` §4 |
| Corollary 1.4 | `cor_N1_bis` | `(i, j) = (0, n - 2)` proved unconditionally |
| Proposition 1.5 (`[DSP]`) | `PolarSpace.DspN2Hypothesis` | Guarded by `3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)`; see `## Formalization Notes` §5 |
| Corollary 1.6 | `cor_N2_bis` | Unconditional on `(i, j) = (0, n - 2)` |
| Corollary 1.7 | `cor_N2_ter` | `(n - 2)/2 ≤ i` excludes `i = 0` |
| Theorem 1.8 | `theo_2` | Non-isomorphism of `perpGraph`, `perpOrApproxGraph`, `perpMaxGraph` |
| Question 2.1 | `quest_affirmative_of_two_mul_mod_three`, `quest_affirmative_five`, `natCard_rankSubspace_symplectic_quest` | Affirmative when $t = s$ and $3 \mid 2n - 1$ |
| Sec. 2.1 Eqs. (1)–(2) | `delta_ratio_eq`, `delta_prod_mul_eq`, `delta_prod_real_eq`, `delta_zero_real_eq` | Matched against `Nat.card (RankSubspace P L i)` |
| Proposition 2.2 | `delta_strictMono_le_iMax`, `delta_strictAnti_ge_iMax`, `delta_le_iMax`, `delta_iMax_sub_one_eq_iMax` | Twin maximizers when $t = s$ and $2n \equiv 1 \pmod 3$ |
| Remark 2 (floor/ceil) | `iMax_floor_eq_ceil_sub_one_of_not_int`, `iMax_floor_gt_ceil_sub_one_of_int` | Coincidence off integers, strict gap on positive integers |
| Propositions 2.3–2.4 | `lemma_com_1`, `lemma_com_2`, `natCard_rankSubspace_lemma_com_{1,2}` | Upper and lower linear bounds |
| Corollary 2.5 | `res_com_1`, `natCard_rankSubspace_res_com_1` | Sandwich around $i_{\mathrm{max}}$ |
| Proposition 2.6 | `lemma_com_3`, `natCard_rankSubspace_lemma_com_3` | Asymmetric bound $2i + j \le 2n - 4 + \log_s t$ |
| Proposition 2.7 (repaired) | `lemma_com_4_repaired`, `natCard_rankSubspace_lemma_com_4_repaired` | Repaired direction $|\Delta_j| \le |\Delta_i|$; see `## Formalization Notes` §1 |
| Corollary 2.8 | `cor_delta_eq_bounds`, `natCard_rankSubspace_cor_delta_eq_bounds` | Combines Proposition 2.6 and repaired Proposition 2.7 |
| Sec. 2.3 Eq. (9) | `com_spec_1_int`, `com_spec_1`, `res_com_2_index_bounds` | Index restriction for $j = n - 2$ |
| Proposition 2.9 | `delta_eq_sub_two_iff`, `natCard_rankSubspace_eq_sub_two_iff` | Unique equality at $n = 5, i = 2, t = s$ |
| Remarks 3–4 (Sec. 2.3) | `delta_five_special_max`, `{kappa,chi,xi}Formula_five_{two,three}`, `*_lt_two` | Includes repaired $\chi_2$ formula; see `## Formalization Notes` §2 |
| Sec. 3.1.1 Degree $\kappa_i$ (Eq. (15)) | `natCard_perp_rank_fiber`, `perpGraph_isRegularOfDegree` | Regularity via double counting |
| Lemma 3.1 | `kappaFormula_succ_lt` | Proved via shifted pairing `kappaTerm_shift_lt`; see `## Formalization Notes` §6 |
| Proposition 3.2 | `kappaFormula_lt_of_le_sub` | Strict decrease for $(n - 2)/2 \le i < j < n$ |
| Eq. (19) & Lemma 3.3 | `kappaTerm_le_succ_of_lt_third`, `kappaFormula_lt_succ`, `remark_kappa_com_5_small_n` | Strict increase for $i < (n - 5 + \log_s t)/3$ |
| Lemma 3.4 & Proposition 3.5 | `kappaFormula_four_order`, `kappaFormula_three_order`, `kappaFormula_lt_of_le_ceil` | Small-rank cases ($n = 3, 4$) and ceiling bound |
| Sec. 3.2 Degree $\chi_i$ (Eq. (20)) & Proposition 3.6 | `natCard_approx_not_perp`, `perpOrApproxGraph_isRegularOfDegree`, `chiFormula_lt_of_le_sub` | Plus `chiFormula_zero_eq_delta_sub_one`, `chiFormula_sub_two_lt_kappaFormula` |
| Sec. 3.3 Degree $\xi_i$ (Eq. (21)) & Proposition 3.7 | `perpMaxGraph_isRegularOfDegree`, `xiFormula_step_ratio`, `xiFormula_lt_of_lt` | Maximal-span perpendicularity graph |
| Conjecture 3.8 | `sameCardinalitySameDegreeConjecture_of_le_sub`, `approx_and_perpAndApprox_card_degree_ne_of_lt` | Proved for $(n - 2)/2 \le i < j < n$ and for $\approx, \approx \cap \perp$ |
| Sec. 4 Degrees $\mu_i$, $\nu_i$ | `perpAndApproxGraph_isRegularOfDegree`, `approxGraph_isRegularOfDegree`, `{mu,nu}Formula_lt_of_lt` | Regularity and strict monotonicity across all $i < j < n$ |
