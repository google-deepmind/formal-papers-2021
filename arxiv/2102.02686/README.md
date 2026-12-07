# Variation of Stratifications From Toric GIT (`arXiv:2102.02686`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Chi-yu Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`,
2021), covering Sections 1–7.2 in 28 submodules (`Papers/arxiv_2102_02686/*.lean`) and the root
umbrella `Papers/arxiv_2102_02686.lean`.

## Formalization Notes

Summary of statement discrepancies, line references in `main.tex`, amended theorems, and public
counterexample witnesses (detailed below):

1. **Lemma 2.4 (`main.tex:274`–`280`)**: requires nonzero orthogonal projections (or positive
   proportionality); repaired in `lem_for_indexing_projections` and
   `exists_pos_smul_orthProj_iff_eq`, with counterexample
   `not_lem_for_indexing_projections_unrestricted`.
2. **Proposition 2.6 (`main.tex:338`–`343`)**: when $W_1 \subseteq W_2$, the equidistant locus is
   $W_1 \oplus W_2^\perp$ rather than $W_1$; repaired in `equidistantLocus_eq_sup_orthogonal_of_le`,
   with counterexample `equidistantLocus_ne_left_of_lt_example`.
3. **Theorem 4.7 (`main.tex:823`–`828`)**: Cox's quotient theorem `[CLS11, Theorem 5.1.11]` requires
   no torus factors (`HasSpanningRays`); repaired in `coxQuotientMap_surjective` and
   `coxQuotientMap_existsUnique_desc`, with 1D torus counterexample
   `not_surjective_coxQuotientMap_oneDimTorusFan`.
4. **Definition 4.9 (`main.tex:912`–`919`)**: the primitive relation entry on
   $\sigma(1) \setminus C$ is $-b_\rho$ rather than $+b_\rho$; repaired in `primitiveRelation`, with
   counterexample `hirzebruchOne_unnegatedPrimitiveRelation_sum_ne_zero`.
5. **Section 7.1.5 (`main.tex:2383`–`2384`)**: dividing
   $-\frac{1}{3} a_2^2 + \frac{2}{3} a_2 a_3 - \frac{2}{3} a_2 a_4 = 0$ by $\frac{1}{3} a_2$ gives
   $-a_2 + 2 a_3 - 2 a_4 = 0$ rather than $-a_2 + 2 a_3 - a_4 = 0$; repaired in
   `bl1F1Z01_02_eq_set` and `bl1F1W0_03_eq_Z01_02`, with sample-point witness
   `bl1F1_printed_Z01_02_linear_factor_false_at_D0`.

---

The subsections below record statement discrepancies and minor typographical notes observed while
formalizing Chi-yu Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`,
2021) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). None of
the paper's main theorems is affected: each mathematical discrepancy below is resolved by an
explicit hypothesis or sign/factor correction matching the paper's proofs and standard references,
accompanied by a public counterexample theorem witnessing sharpness of the unadjusted reading.

---

### 1. Statement Discrepancies with Formal Counterexamples and Repairs

### 1.1 Lemma 2.4 (`main.tex:274`–`280`) — Nonvanishing Orthogonal Projection Hypothesis

- **Source location**: Section 2.2, Lemma 2.4 (`main.tex:274`–`280`).
- **Note**: For linear subspaces $W_1, W_2 \subseteq V$ and $v \in V$, the printed statement
  asserts without nonvanishing hypotheses that if $\operatorname{Proj}_{W_1} v$ and
  $\operatorname{Proj}_{W_2} v$ are linearly dependent, then
  $\operatorname{Proj}_{W_1} v = \operatorname{Proj}_{W_2} v = \operatorname{Proj}_{W_1 \cap W_2} v$.
  When one orthogonal projection vanishes and the other does not (for instance on $V = \mathbb{R}^2$
  with $v = (1, 0)$, $W_1 = \mathbb{R} \cdot (1, 0)$, and $W_2 = \mathbb{R} \cdot (0, 1)$), the pair
  $\{(1, 0), (0, 0)\}$ is linearly dependent over $\mathbb{R}$ while
  $\operatorname{Proj}_{W_1} v \neq \operatorname{Proj}_{W_2} v$.
- **Formal counterexample**:
  `Papers.arxiv_2102_02686.not_lem_for_indexing_projections_unrestricted`
  (`ConeMinimization.lean`).
- **Amended theorems**:
  - `Papers.arxiv_2102_02686.lem_for_indexing_projections` (`ConeMinimization.lean`), adding the
    hypotheses $\operatorname{Proj}_{W_1} v \neq 0$ and $\operatorname{Proj}_{W_2} v \neq 0$;
  - `Papers.arxiv_2102_02686.exists_pos_smul_orthProj_iff_eq` (`ConeMinimization.lean`), proving
    unconditionally that existence of $c > 0$ with
    $\operatorname{Proj}_{W_1} v = c \operatorname{Proj}_{W_2} v$ is equivalent to
    $\operatorname{Proj}_{W_1} v = \operatorname{Proj}_{W_2} v$ (the positive-ray form used in
    Section 5).

### 1.2 Proposition 2.6 (`main.tex:338`–`343`) — Containment Case of the Equidistant Locus

- **Source location**: Section 2.3, Proposition 2.6 (`main.tex:338`–`343`).
- **Note**: For linear subspaces $W_1, W_2 \subseteq V$, let
  $Z = \{v \in V \mid \operatorname{dist}(v, W_1) = \operatorname{dist}(v, W_2)\}$. When
  $W_1 \subseteq W_2$, the printed statement writes that $Z$ equals the linear subspace $W_1$ (and
  analogously $W_2$ when $W_2 \subseteq W_1$). By the Pythagorean decomposition along
  $W_1 \subseteq W_2 \subseteq V$, one has
  $\operatorname{dist}(v, W_1)^2 - \operatorname{dist}(v, W_2)^2 = \|\operatorname{Proj}_{W_2 \cap W_1^\perp} v\|^2$,
  so $Z = W_1 \oplus W_2^\perp$, which strictly contains $W_1$ whenever $W_2 \neq V$ (e.g.
  $W_1 = \{0\}$ and $W_2 = \mathbb{R} e_0$ in $\mathbb{R}^2$, where $e_1 \in Z \setminus W_1$).
- **Formal counterexample**:
  `Papers.arxiv_2102_02686.equidistantLocus_ne_left_of_lt_example`
  (`SubspaceDistanceAndWalls.lean`).
- **Amended theorems**:
  - `Papers.arxiv_2102_02686.equidistantLocus_eq_sup_orthogonal_of_le`
    (`SubspaceDistanceAndWalls.lean`), proving $Z = W_1 \sqcup W_2^\perp$ whenever
    $W_1 \le W_2$;
  - `Papers.arxiv_2102_02686.type_two_wall_is_codim_1` (`SubspaceDistanceAndWalls.lean`), proving
    the main smooth codimension-$1$ submanifold conclusion when $W_1 \not\subseteq W_2$ and
    $W_2 \not\subseteq W_1$ (the case used for type-two walls in Section 5).

### 1.3 Theorem 4.7 (`main.tex:823`–`828`) — No-Torus-Factors (`HasSpanningRays`) Hypothesis in Cox's Quotient Theorem

- **Source location**: Section 4.3, Theorem 4.7 (`main.tex:823`–`828`), citing
  Cox–Little–Schenck `[CLS11, Theorem 5.1.11]`.
- **Note**: `[CLS11, Theorem 5.1.11]` assumes that $X_\Sigma$ has no torus factors
  (equivalently, $\Sigma(1)$ spans $N_{\mathbb{R}}$, i.e. `Φ.HasSpanningRays`), a standing
  hypothesis omitted in the transcription of Theorem 4.7. For the 1-dimensional torus fan
  $\Sigma = \{0\}$ in $N_{\mathbb{R}} = \mathbb{R}$ (`oneDimTorusFan`), $\Sigma(1) = \emptyset$, so
  $\mathbb{C}^{\Sigma(1)} \setminus Z(\Sigma) = \operatorname{Spec} \mathbb{C}$ is a single point
  while $X_\Sigma = \operatorname{Spec} \mathbb{C}[t, t^{-1}] \cong \mathbb{C}^\times$, and the Cox
  morphism is not surjective. Every projective toric variety with $\dim N_{\mathbb{R}} \ge 1$ (or
  any complete fan) automatically satisfies `HasSpanningRays`.
- **Formal counterexample**:
  `Papers.arxiv_2102_02686.not_surjective_coxQuotientMap_oneDimTorusFan`
  (`PrimitiveRelations.lean`).
- **Amended theorems**:
  `Papers.arxiv_2102_02686.coxQuotientMap_surjective` and
  `Papers.arxiv_2102_02686.coxQuotientMap_existsUnique_desc` (`ToricAmpleAndCox.lean`,
  formulated under `Φ.HasSpanningRays` for arbitrary target schemes $Y$); closed-point geometric
  orbit separation `Papers.arxiv_2102_02686.coxQuotientMap_coxOpenPoint_eq_iff_orbit`
  (`PrimitiveRelations.lean`) holds under `Φ.IsSimplicial` (without requiring `HasSpanningRays`).

### 1.4 Definition 4.9 (`main.tex:912`–`919`) — Sign of $-b_\rho$ in the Primitive Relation

- **Source location**: Section 4.3, Definition 4.9 (`main.tex:912`–`919`).
- **Note**: Given a primitive collection $C \subseteq \Sigma(1)$ of a complete simplicial fan
  $\Sigma$ and the unique cone $\sigma \in \Sigma$ whose relative interior contains
  $\sum_{\rho \in C} u_\rho = \sum_{\rho \in \sigma(1)} b_\rho u_\rho$ ($b_\rho \in \mathbb{Q}_{>0}$),
  the linear relation $\sum_{\rho \in C} u_\rho - \sum_{\rho \in \sigma(1)} b_\rho u_\rho = 0$ has
  ray tuple $r(C)_\rho = 1$ ($\rho \in C \setminus \sigma(1)$), $1 - b_\rho$ ($\rho \in C \cap
  \sigma(1)$), $-b_\rho$ ($\rho \in \sigma(1) \setminus C$), and $0$ otherwise. Line 916 prints
  $+b_\rho$ instead of $-b_\rho$ in the third branch, although Section 7.1.7 (`main.tex:2463`) uses
  the standard Batyrev sign $-b_\rho$ when computing $(1, -1, 0, 1, 0)$ for $C = \{\rho_0, \rho_3\}$
  on $\operatorname{Bl}_1(\mathbb{F}_1)$. On the Hirzebruch surface $\mathbb{F}_1$ (`Bl₁(ℙ²)`), the
  printed $+b_\rho$ tuple fails to lie in the kernel of the ray-generator map (`≠ 0`).
- **Formal counterexample**:
  `Papers.arxiv_2102_02686.hirzebruchOne_unnegatedPrimitiveRelation_sum_ne_zero`
  (`PrimitiveRelations.lean`).
- **Amended definition and theorems**:
  `Papers.arxiv_2102_02686.primitiveRelation`,
  `Papers.arxiv_2102_02686.primitiveRelation_sum_eq_zero`, and
  `Papers.arxiv_2102_02686.primitiveRelation_bl1F1C03` (`PrimitiveRelations.lean`,
  `HirzebruchBlowupPhenomena.lean`).

### 1.5 Section 7.1.5 (`main.tex:2383`–`2384`) — Linear Factor of the Type-Two Wall $Z_{01,02}$

- **Source location**: Section 7.1.5 (`main.tex:2383`–`2384`).
- **Note**: Line 2383 correctly computes the quadratic norm-difference equation of
  $Z_{01,02}$ on $\operatorname{Bl}_1(\mathbb{F}_1)$ as
  $-\frac{1}{3} a_2^2 + \frac{2}{3} a_2 a_3 - \frac{2}{3} a_2 a_4 = 0$. Dividing by $\frac{1}{3} a_2$
  (with $a_2 > 0$ on $\operatorname{Amp}(\operatorname{Bl}_1(\mathbb{F}_1))$) yields
  $-a_2 + 2 a_3 - 2 a_4 = 0$, which indeed coincides with $W_{0,03}$ (`main.tex:2366`), whereas line
  2384 prints $-a_2 + 2 a_3 - a_4 = 0$. At the paper's own wall sample divisor
  $D^0 = 450 D_2 + 775 D_3 + 550 D_4 \in Z_{01,02}$ (`main.tex:2376`), the true linear factor
  $-a_2 + 2 a_3 - 2 a_4$ vanishes while $-a_2 + 2 a_3 - a_4 = 550 \neq 0$.
- **Formal counterexample and repair**:
  `Papers.arxiv_2102_02686.bl1F1_printed_Z01_02_linear_factor_false_at_D0`,
  `Papers.arxiv_2102_02686.bl1F1Z01_02_eq_set`, and
  `Papers.arxiv_2102_02686.bl1F1W0_03_eq_Z01_02` (`HirzebruchBlowupPhenomena.lean`).

---

### 2. Minor Typographical Notes in Prose and Displays

1. **Theorem 5.29 (`main.tex:1678`)**:
   In the displayed adjunction diagram of Theorem 5.29 (`main.tex:1678`), the symbols $\varphi$ and
   $\varphi^*$ are transposed ($\mathcal{S}^{\varphi(\chi_D)}_\lambda \mapsto
   \mathcal{S}^{\chi_D}_{\varphi^*(\lambda)}$) relative to Theorem C (`main.tex:181`,
   $\mathcal{S}^{\varphi^*(\chi_D)}_\lambda \mapsto \mathcal{S}^{\chi_D}_{\varphi(\lambda)}$) and
   the slope identity (`main.tex:1694`). Formalized in
   `Papers.arxiv_2102_02686.theorem_C`,
   `Papers.arxiv_2102_02686.toric_vsit_adjunction_rat`, and
   `Papers.arxiv_2102_02686.toric_vsit_adjunction_real` (`VSITAdjunctionAndTopology.lean`)
   following Theorem C and the proof.
2. **Section 7.1.2 (`main.tex:2264`)**:
   In the coordinate display for $-\operatorname{Proj}_{W_{23}} \chi_D^*$ on
   $\operatorname{Bl}_1(\mathbb{F}_1)$, the second entry prints $\frac{1}{3} a$ (omitting the
   subscript $4$) instead of $\frac{1}{3} a_4$; all subsequent norm and worst-cocharacter formulas
   use $\frac{1}{3} a_4$ (`Papers.arxiv_2102_02686.bl1F1_neg_orthProj_23` in
   `HirzebruchBlowupExamples.lean`).
3. **Section 7.1.6 (`main.tex:2407`)**:
   When introducing the type-two wall $Z_{1,4}$ on $\operatorname{Bl}_1(\mathbb{F}_1)$, the prose
   writes $W_1 + W_2 = \Gamma(G)_{\mathbb{R}}$ in place of $W_1 + W_4 = \Gamma(G)_{\mathbb{R}}$
   (`Papers.arxiv_2102_02686.bl1F1_W1_sup_W4_eq_top` in `HirzebruchBlowupPhenomena.lean`).

## Source & Attribution

- **Title**: *Variation of Stratifications From Toric GIT*
- **Author(s)**: Chi-yu Cheng
- **Copyright**: Copyright © 2021 Chi-yu Cheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.02686 (`arXiv:2102.02686v1`); arXiv math.AG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview

Given a diagonalizable algebraic group $G$ acting linearly on an affine space $\mathbb{C}^r$ and a
character $\chi \in X(G)$ together with a rational inner product on the cocharacter lattice
$\Gamma(G)$, Geometric Invariant Theory equips the unstable locus with a finite locally closed
Kirwan–Ness–Hesselink stratification ordered by worst-destabilizing 1-parameter subgroups. For a
projective toric variety $X_\Sigma$ presented via Cox's quotient
$\mathbb{C}^{\Sigma(1)} \setminus Z(\Sigma) \to X_\Sigma$ by
$G = \operatorname{Hom}_{\mathbb{Z}}(\operatorname{Cl}(X_\Sigma), \mathbb{C}^\times)$, each ample
divisor $D$ determines a linearization character $\chi_D$, and the unstable locus is uniformly the
irrelevant locus $Z(\Sigma)$ across the entire ample cone $\operatorname{Amp}(X_\Sigma)$
(Proposition 4.8 / Proposition 5.3).

This formalization develops the full Variation of Stratifications in Toric GIT (VSIT) program of the
paper:

1. **Convex-cone norm minimization and equidistant walls (§2)**:
   unique norm minimization on polyhedral cones via facial Riesz-dual orthogonal projections
   (Theorem 2.1, Corollary 2.2), rational steepest descent under rational inner products
   (Corollary 2.3), projection-equality indexing (Lemma 2.4), and the smooth codimension-$1$
   structure of equidistant loci between incomparable subspaces (Theorem 2.5, Proposition 2.6).
2. **Diagonalizable affine instability stratifications (§3)**:
   Hilbert–Mumford numerical criterion (Theorem 3.3), Kempf existence and uniqueness (Theorem 3.6,
   Lemma 3.7), Hesselink stratifications and the two types of stratification variation (Theorem 3.9,
   Definitions 3.10–3.12), and the Zariski locally closed / manifold structure and combinatorial
   absorption laws of individual strata (Proposition 3.13, Corollary 3.14, Lemmas 3.15–3.16,
   Theorem 3.17).
3. **Toric GIT, Cox quotient, and Batyrev primitive relations (§4, Theorem B)**:
   Cartier/Picard/Cox exact sequences, freeness of $\operatorname{Pic}(X_\Sigma)$, strict convexity
   and full dimensionality of $\operatorname{Nef}(X_\Sigma)$ and $\operatorname{Amp}(X_\Sigma)$
   (Proposition 4.1, Theorem 4.2, Corollary 4.3, Theorem 4.4), primary decomposition of the Cox
   irrelevant ideal into Batyrev primitive collections (Definition 4.5, Proposition 4.6), Cox's
   almost geometric quotient (Theorem 4.7), uniform instability of $Z(\Sigma)$ via
   primitive-collection destabilizing cocharacters proportional to Batyrev primitive relations
   (Proposition 4.8, Definition 4.9, Theorem B).
4. **Real-divisor $\mathbb{R}$-stability, walls, semi-chambers, `Bl₁(ℙ²)`, and VSIT adjunction
   (§5, Theorems A & C)**:
   extension of Kempf–Hesselink stratifications to $\operatorname{Amp}(X_\Sigma)_{\mathbb{R}}$
   (Proposition 5.3, Theorem 5.5, Proposition 5.7, Corollary 5.8), type-one rational hyperplane
   walls and type-two Lorentzian quadratic walls, finiteness of walls and semi-chambers, constancy
   on semi-chambers, and necessity of wall crossing for type-one and type-two variations
   (Definitions 5.9 & 5.13, Propositions 5.11–5.12, 5.14, 5.17, Theorems 5.18, 5.21–5.23,
   Theorem A), the complete 3-wall / 6-region VSIT classification of $\operatorname{Bl}_1(\mathbb{P}^2)$
   (§5.4, Table 1), the VSIT adjunction between amply equivalent fans together with the singular
   weighted-projective-plane non-isomorphism example (§5.5.1, Definition 5.24, Proposition 5.25,
   Corollary 5.26, Example 5.27, Proposition 5.28, Theorem C / Theorem 5.29), and strata
   codimension-one closure bijection with primitive collections (§5.5.2, Proposition 5.30,
   Theorem 5.31, Corollaries 5.32–5.33).
5. **Simplicial Picard algorithms, $\mathbb{P}^1 \times \mathbb{P}^1$, $\operatorname{Bl}_1(\mathbb{F}_1)$,
   and non-convex semi-chambers on $\operatorname{Bl}_2(\mathbb{P}^3)$ (§§6–7)**:
   off-cone prime divisor bases of $\operatorname{Pic}(X_\Sigma)_{\mathbb{Q}}$ for simplicial fans,
   matrix-kernel presentation of $W_Z$, algorithmic wall/cross-section criteria, and full two-chamber
   classification of $\mathbb{P}^1 \times \mathbb{P}^1$ (§6); on $\operatorname{Bl}_1(\mathbb{F}_1)$,
   a wall $W_{0,03} = Z_{01,02}$ that is simultaneously of type one and type two (§7.1.5), distinct
   semi-chambers separated by $Z_{3,24}$ and $Z_{1,4}$ within single SIT-equivalence classes plus
   Claim 7.1 (§7.1.6), and divisor-dependence / non-proportionality to the primitive relation for
   $C = \{\rho_0, \rho_3\}$ (§7.1.7); and on the smooth projective 3-fold
   $\operatorname{Bl}_2(\mathbb{P}^3)$, explicit ample divisors certifying a non-convex semi-chamber
   whose closure in $\operatorname{Pic}(X)_{\mathbb{R}}$ is neither convex nor a polyhedral cone
   (§7.2).

---

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2102_02686.lean` | Root umbrella re-exporting all 28 submodules |
| `ConeMinimization.lean` | §§2.1–2.2: `orthProj`, `rieszDual`, Theorem 2.1, Corollary 2.2, Lemma 2.4 |
| `RationalConeMinimization.lean` | §2.2: rational inner products, rational polyhedral cones, Corollary 2.3 |
| `SubspaceDistanceAndWalls.lean` | §§2.3, 6.4, 6.6: Theorem 2.5, Proposition 2.6, Propositions 6.7 & 6.8 |
| `InstabilityStratification.lean` | §§3.1–3.3: `Stratification`, diagonalizable actions, state cones, Lemma 3.7 |
| `InstabilityStrata.lean` | §§3.2–3.4: Hilbert–Mumford, Kempf uniqueness, Hesselink stratification, SIT equivalence |
| `StratumStructure.lean` | §3.5: combinatorial state absorption and Zariski locally closed / manifold structure |
| `ToricGITFoundations.lean` | §4.1: Cartier/Picard and Cox group/cocharacter exact sequences (Proposition 4.1) |
| `ToricAmpleCone.lean` | §4.2: numerical ampleness, free Picard group, strictly convex nef/ample cones |
| `ToricAmpleAndCox.lean` | §4.3: primitive-collection decomposition (Proposition 4.6) and Cox quotient (Theorem 4.7) |
| `ToricBadLocus.lean` | §4.3: combinatorial unstable states and uniform instability of $Z(\Sigma)$ |
| `PrimitiveRelations.lean` | §4.3: closed-point Cox orbits, 1D torus counterexample, Batyrev primitive relations |
| `AmplyEquivalentFans.lean` | §5.5.1: amply equivalent complete fans, fan isomorphisms, singular plane counterexample |
| `AmplyEquivalentCones.lean` | §§5.1, 5.5.1: `OneParamEuclidean`, `picardRieszDual`, ample-cone correspondence |
| `ToricRStability.lean` | §§1.1, 5.1: Theorem B, $\mathbb{R}$-ample Kempf minimization, Hesselink stratification |
| `ToricWalls.lean` | §5.2: type-one and type-two walls, codimension-$1$ submanifold structure, Sylvester signature |
| `ToricWallEquations.lean` | §5.2: rational Gram-matrix wall equations, sign cells, finiteness of walls and semi-chambers |
| `SemiChambersAndVariations.lean` | §§1.1, 5.3: constancy on semi-chambers, wall-crossing theorems, Theorem A |
| `VSITAdjunctionAndTopology.lean` | §§1.1, 5.5: Theorem C (VSIT adjunction) and topological properties of strata |
| `SimplicialPicard.lean` | §§6.1–6.2: simplicial Picard off-cone bases and ampleness via ray relations |
| `SurfaceVSITExamples.lean` | §§5.4, 6.3: Remark 6.6 matrix kernel, 4-ray planar helpers, and $\operatorname{Bl}_1(\mathbb{P}^2)$ setup |
| `Bl1P2Classification.lean` | §5.4: 3 walls and full 6-region VSIT classification (Table 1) on $\operatorname{Bl}_1(\mathbb{P}^2)$ |
| `P1ProdP1Setup.lean` | §6.3: fan, Picard basis, ample cone, projections, and absence of type-one walls on $\mathbb{P}^1 \times \mathbb{P}^1$ |
| `P1ProdP1Example.lean` | §§6.4–6.6: unique type-two wall $a_2 = a_3$ and two-chamber VSIT classification on $\mathbb{P}^1 \times \mathbb{P}^1$ |
| `HirzebruchBlowupExamples.lean` | §§7.1.1–7.1.2: 5-ray fan of $\operatorname{Bl}_1(\mathbb{F}_1)$, 21 unstable states, and all projections |
| `HirzebruchBlowupWalls.lean` | §§7.1.3–7.1.4: piecewise worst cocharacters across states and classification of the 4 type-one walls |
| `HirzebruchBlowupPhenomena.lean` | §§7.1.5–7.1.7: mixed wall $W_{0,03}=Z_{01,02}$, redundant walls $Z_{3,24}, Z_{1,4}$, Claim 7.1, primitive relation counterexample |
| `ThreefoldBlowupSetup.lean` | §7.2: 6-ray 3-fold fan of $\operatorname{Bl}_2(\mathbb{P}^3)$, regularity, Picard basis, and ample cone |
| `ThreefoldBlowupNonconvex.lean` | §7.2: curved wall $Z_{5,03}$, non-convex semi-chamber, and non-polyhedral closure on $\operatorname{Bl}_2(\mathbb{P}^3)$ |

---

## Theorem-by-Theorem Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem A (§1.1) | `Papers.arxiv_2102_02686.theorem_A_ample`, `Papers.arxiv_2102_02686.theorem_A` | `SemiChambersAndVariations.lean` |
| Theorem B (§1.1) | `Papers.arxiv_2102_02686.theorem_B` | `ToricRStability.lean` |
| Theorem C (§1.1) | `Papers.arxiv_2102_02686.theorem_C` | `VSITAdjunctionAndTopology.lean` |
| Theorem 2.1 (§2.2) | `Papers.arxiv_2102_02686.unique_cone_min` | `ConeMinimization.lean` |
| Corollary 2.2 (§2.2) | `Papers.arxiv_2102_02686.compute_cone_min` | `ConeMinimization.lean` |
| Corollary 2.3 (§2.2) | `Papers.arxiv_2102_02686.unique_cone_min_rational` | `RationalConeMinimization.lean` |
| Lemma 2.4 (§2.2) | `Papers.arxiv_2102_02686.lem_for_indexing_projections`, `Papers.arxiv_2102_02686.exists_pos_smul_orthProj_iff_eq` | `ConeMinimization.lean` |
| Theorem 2.5 (§2.3) | `Papers.arxiv_2102_02686.regularLevelSet_submanifold` | `SubspaceDistanceAndWalls.lean` |
| Proposition 2.6 (§2.3) | `Papers.arxiv_2102_02686.equidistantLocus_eq_sup_orthogonal_of_le`, `Papers.arxiv_2102_02686.type_two_wall_is_codim_1` | `SubspaceDistanceAndWalls.lean` |
| Theorem 3.3 (§3.2, Hilbert–Mumford) | `Papers.arxiv_2102_02686.hilbertMumford_affine_diag`, `Papers.arxiv_2102_02686.mem_diagUnstableLocus_iff_exists_neg` | `InstabilityStrata.lean` |
| Theorem 3.6 (§3.3, Kempf) | `Papers.arxiv_2102_02686.kempf_finiteness_theorem` | `InstabilityStrata.lean` |
| Lemma 3.7 (§3.3) | `Papers.arxiv_2102_02686.torusLP`, `Papers.arxiv_2102_02686.hull_image_limitCocharSet_eq_pointCone` | `InstabilityStratification.lean` |
| Theorem 3.9 (§3.4, Hesselink) | `Papers.arxiv_2102_02686.hesselink_affine_diag`, `Papers.arxiv_2102_02686.diagHesselinkStratification` | `InstabilityStrata.lean` |
| Definitions 3.10–3.12 (§3.4) | `Papers.arxiv_2102_02686.Stratification`, `Papers.arxiv_2102_02686.AreSITEquivalent` | `InstabilityStratification.lean`, `InstabilityStrata.lean` |
| Proposition 3.13 (§3.5) | `Papers.arxiv_2102_02686.stratum_structure_prelim` | `StratumStructure.lean` |
| Corollary 3.14 (§3.5) | `Papers.arxiv_2102_02686.stratum_structure_prelim_cor` | `StratumStructure.lean` |
| Lemma 3.15 (§3.5) | `Papers.arxiv_2102_02686.stratum_comb` | `StratumStructure.lean` |
| Lemma 3.16 (§3.5) | `Papers.arxiv_2102_02686.stratum_absorb` | `StratumStructure.lean` |
| Theorem 3.17 (§3.5) | `Papers.arxiv_2102_02686.strata_struct` | `StratumStructure.lean` |
| Proposition 4.1 (§4.1) | `Papers.arxiv_2102_02686.exact_principalCartierRangeHom_cartierRangeToPicardHom`, `Papers.arxiv_2102_02686.exact_oneParamToRayDivisor_rayRelationMap`, `Papers.arxiv_2102_02686.isShortExact_coxGroupHopf` | `ToricGITFoundations.lean` |
| Theorem 4.2 (§4.2) | `Papers.arxiv_2102_02686.isAmplePicardClass_tfae_of_isComplete` | `ToricAmpleCone.lean` |
| Corollary 4.3 (§4.2) | `Papers.arxiv_2102_02686.isComplete_module_free_toricPicardGroup` | `ToricAmpleCone.lean` |
| Theorem 4.4 (§4.2) | `Papers.arxiv_2102_02686.isToricCone_nefCone`, `Papers.arxiv_2102_02686.ampleCone_eq_convexConeHull_ample` | `ToricAmpleCone.lean` |
| Proposition 4.6 (§4.3) | `Papers.arxiv_2102_02686.coxIrrelevantIdeal_eq_iInf_primitiveCollection` | `ToricAmpleAndCox.lean` |
| Theorem 4.7 (§4.3) | `Papers.arxiv_2102_02686.coxQuotientMap_surjective`, `Papers.arxiv_2102_02686.coxQuotientMap_existsUnique_desc`, `Papers.arxiv_2102_02686.coxQuotientMap_coxOpenPoint_eq_iff_orbit` | `ToricAmpleAndCox.lean`, `PrimitiveRelations.lean` |
| Proposition 4.8 (§4.3) | `Papers.arxiv_2102_02686.bad_locus_ample` | `ToricBadLocus.lean` |
| Definition 4.9 (§4.3) | `Papers.arxiv_2102_02686.primitiveRelation`, `Papers.arxiv_2102_02686.primitiveRelation_sum_eq_zero` | `PrimitiveRelations.lean` |
| Proposition 5.3 (§5.1) | `Papers.arxiv_2102_02686.unstable_locus_ample_cone_extension` | `ToricRStability.lean` |
| Theorem 5.5 (§5.1) | `Papers.arxiv_2102_02686.kempf_ext_to_R_ample`, `Papers.arxiv_2102_02686.hesselink_r_ample`, `Papers.arxiv_2102_02686.rAmpleHesselinkStratification` | `ToricRStability.lean` |
| Proposition 5.7 (§5.1) | `Papers.arxiv_2102_02686.decision_making` | `ToricRStability.lean` |
| Corollary 5.8 (§5.1) | `Papers.arxiv_2102_02686.order_is_continuous` | `ToricRStability.lean` |
| Definition 5.9 (§5.2) | `Papers.arxiv_2102_02686.IsTypeOneWall`, `Papers.arxiv_2102_02686.IsTypeTwoWall` | `ToricWalls.lean` |
| Proposition 5.11 (§5.2) | `Papers.arxiv_2102_02686.walls_contain_all_critical_points` | `ToricWalls.lean` |
| Proposition 5.12 (§5.2) | `Papers.arxiv_2102_02686.struct_walls` | `ToricWalls.lean`, `ToricWallEquations.lean` |
| Proposition 5.14 (§5.2) | `Papers.arxiv_2102_02686.finite_wall_semi_chamber` | `ToricWallEquations.lean` |
| Lemma 5.15 (§5.3) | `Papers.arxiv_2102_02686.lemma_local_constant_WPS` | `SemiChambersAndVariations.lean` |
| Lemma 5.16 (§5.3) | `Papers.arxiv_2102_02686.local_constant_WPS` | `SemiChambersAndVariations.lean` |
| Proposition 5.17 (§5.3) | `Papers.arxiv_2102_02686.last_before_AffineVIIT` | `SemiChambersAndVariations.lean` |
| Theorem 5.18 (§5.3) | `Papers.arxiv_2102_02686.toric_vsit_decomposition_ample_cone` | `SemiChambersAndVariations.lean` |
| Lemma 5.19 (§5.3) | `Papers.arxiv_2102_02686.local_constant_for_a_segment` | `SemiChambersAndVariations.lean` |
| Lemma 5.20 (§5.3) | `Papers.arxiv_2102_02686.decision_making_involves_type_one_walls` | `SemiChambersAndVariations.lean` |
| Theorem 5.21 (§5.3) | `Papers.arxiv_2102_02686.type_one_wall_captures_type_one_variation` | `SemiChambersAndVariations.lean` |
| Theorem 5.22 (§5.3) | `Papers.arxiv_2102_02686.type_two_variation_crosses_type_two_walls` | `SemiChambersAndVariations.lean` |
| Theorem 5.23 (§5.3) | `Papers.arxiv_2102_02686.theorem_5_23` | `SemiChambersAndVariations.lean` |
| §5.4 ($\operatorname{Bl}_1(\mathbb{P}^2)$, Table 1) | `Papers.arxiv_2102_02686.isTypeOneWall_bl1P2Fan_iff`, `Papers.arxiv_2102_02686.isTypeTwoWall_bl1P2Fan_iff`, `Papers.arxiv_2102_02686.bl1P2_ampleCone_partition`, `Papers.arxiv_2102_02686.bl1P2_six_regions_classification` | `SurfaceVSITExamples.lean`, `Bl1P2Classification.lean` |
| Proposition 5.25 (§5.5.1) | `Papers.arxiv_2102_02686.amplyEquiv_shortExactSequence_rat`, `Papers.arxiv_2102_02686.amplyEquivConeOrderIso`, `Papers.arxiv_2102_02686.amplyEquivRatLatticeIso` | `AmplyEquivalentFans.lean` |
| Corollary 5.26 (§5.5.1) | `Papers.arxiv_2102_02686.amplyEquivFanEquiv`, `Papers.arxiv_2102_02686.amplyEquivToricSchemeIso`, `Papers.arxiv_2102_02686.amplyEquiv_isRegular_tfae` | `AmplyEquivalentFans.lean` |
| Example 5.27 (§5.5.1) | `Papers.arxiv_2102_02686.chengSingularProjPlane_counterexample` | `AmplyEquivalentFans.lean` |
| Proposition 5.28 (§5.5.1) | `Papers.arxiv_2102_02686.why_amply_equivalent`, `Papers.arxiv_2102_02686.amplyEquivPicardRatIso`, `Papers.arxiv_2102_02686.amplyEquivPicardRealIso` | `AmplyEquivalentCones.lean` |
| Theorem 5.29 (§5.5.1) | `Papers.arxiv_2102_02686.toric_vsit_adjunction_rat`, `Papers.arxiv_2102_02686.toric_vsit_adjunction_real` | `VSITAdjunctionAndTopology.lean` |
| Proposition 5.30 (§5.5.2) | `Papers.arxiv_2102_02686.toric_quotient_strata` | `VSITAdjunctionAndTopology.lean` |
| Theorem 5.31 (§5.5.2) | `Papers.arxiv_2102_02686.closure_strata_primitive_collection` | `VSITAdjunctionAndTopology.lean` |
| Corollaries 5.32–5.33 (§5.5.2) | `Papers.arxiv_2102_02686.toric_strata_intersection` | `VSITAdjunctionAndTopology.lean` |
| Proposition 6.1 (§6.1) | `Papers.arxiv_2102_02686.simplicial_picard_group` | `SimplicialPicard.lean` |
| Proposition 6.3 (§6.1) | `Papers.arxiv_2102_02686.cDiv_basis_isRegular` | `SimplicialPicard.lean` |
| Proposition 6.7 (§6.4) | `Papers.arxiv_2102_02686.type_one_critical_subset_reasoning` | `SubspaceDistanceAndWalls.lean` |
| Proposition 6.8 (§6.6) | `Papers.arxiv_2102_02686.cross_section_poly_cone` | `SubspaceDistanceAndWalls.lean` |
| §§6.3–6.6 ($\mathbb{P}^1 \times \mathbb{P}^1$) | `Papers.arxiv_2102_02686.not_isTypeOneWall_p1ProdP1Fan`, `Papers.arxiv_2102_02686.isTypeTwoWall_p1ProdP1Fan_iff`, `Papers.arxiv_2102_02686.p1ProdP1_regions_classification` | `P1ProdP1Setup.lean`, `P1ProdP1Example.lean` |
| §§7.1.1–7.1.4 ($\operatorname{Bl}_1(\mathbb{F}_1)$ setup, projections, worst cocharacters, type-one walls) | `Papers.arxiv_2102_02686.bl1F1_mem_ampleCone_iff`, `Papers.arxiv_2102_02686.bl1F1_neg_orthProj_eq_projVec`, `Papers.arxiv_2102_02686.isTypeOneWall_bl1F1Fan_iff` | `HirzebruchBlowupExamples.lean`, `HirzebruchBlowupWalls.lean` |
| §7.1.5 ($W_{0,03} = Z_{01,02}$ is both type one and type two) | `Papers.arxiv_2102_02686.bl1F1W0_03_eq_Z01_02`, `Papers.arxiv_2102_02686.isTypeOneWall_and_isTypeTwoWall_bl1F1W0_03`, `Papers.arxiv_2102_02686.bl1F1_W0_03_behavior`, `Papers.arxiv_2102_02686.bl1F1_W0_03_sample_variations` | `HirzebruchBlowupPhenomena.lean` |
| §7.1.6 & Claim 7.1 ($Z_{3,24}$ and $Z_{1,4}$ redundancy) | `Papers.arxiv_2102_02686.distinct_semiChamber_of_opposite_typeTwo_sign`, `Papers.arxiv_2102_02686.bl1F1_Z3_24_redundant`, `Papers.arxiv_2102_02686.bl1F1_Z1_4_redundant`, `Papers.arxiv_2102_02686.bl1F1_claim_7_1` | `HirzebruchBlowupPhenomena.lean` |
| §7.1.7 (Primitive-relation counterexample on $C = \{\rho_0, \rho_3\}$) | `Papers.arxiv_2102_02686.primitiveRelation_bl1F1C03`, `Papers.arxiv_2102_02686.rAmplePrimCollectionWorstCochar_bl1F1C03`, `Papers.arxiv_2102_02686.bl1F1C03_not_smul_primitiveRelation`, `Papers.arxiv_2102_02686.bl1F1C03_worstCochar_depends_on_divisor` | `HirzebruchBlowupPhenomena.lean` |
| §7.2 (Non-convex semi-chamber on 3-fold $\operatorname{Bl}_2(\mathbb{P}^3)$) | `Papers.arxiv_2102_02686.bl2P3_mem_ampleCone_iff`, `Papers.arxiv_2102_02686.isTypeTwoWall_bl2P3_Z5_03`, `Papers.arxiv_2102_02686.bl2P3_same_semiChamber_witness`, `Papers.arxiv_2102_02686.exists_isSemiChamber_not_convex_bl2P3Fan`, `Papers.arxiv_2102_02686.exists_isSemiChamber_closure_not_polyhedralCone_bl2P3Fan` | `ThreefoldBlowupSetup.lean`, `ThreefoldBlowupNonconvex.lean` |

---
