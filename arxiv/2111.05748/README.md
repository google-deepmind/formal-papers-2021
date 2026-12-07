# Subgroup Sum Graphs of Finite Abelian Groups (`arXiv:2111.05748`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter J. Cameron, R. Raveendra Prathap, and T. Tamizh Chelvam, *Subgroup sum graphs of finite abelian groups*.

## Formalization Notes

Formalization notes for `main.tex` (`arXiv:2111.05748`; P. J. Cameron, R. Raveendra Prathap, T. Tamizh Chelvam, *Subgroup sum graphs of finite abelian groups*, *Graphs and Combinatorics*, 2022). Every discrepancy below concerns a claim whose literal hypotheses in the compiled source admit a finite abelian counterexample satisfying the paper's standing assumptions; each item is accompanied by a compiling Lean counterexample theorem and an amended statement proved under standard Lean axioms.

1. **Corollary 4.2 — Diameter and eccentricity of $\overline{\Gamma}^+_{G,\{0\}}$ (`main.tex`, lines 151–162)**
   - *Source statement*: Assumes $|G| > 2$ and $H \neq G$, stating that $\overline{\Gamma}^+_{G,H}$ and $\overline{\Gamma}_{G,H}$ have diameter at most $2$, "with equality except for $\overline{\Gamma}_{G,\{0\}}$ (which is complete)"; the proof (line 160) also asserts that a vertex of eccentricity $1$ can only occur when $|H| = 2$.
   - *Note*: While $\overline{\Gamma}_{G,\{0\}}$ is always complete (`ediam = 1`), $\overline{\Gamma}^+_{G,\{0\}}$ is complete (`ediam = 1`) iff $2G = \{0\}$ (an elementary abelian $2$-group), and has `ediam = 2` whenever $2G \neq \{0\}$. Moreover, at $H = \{0\}$ ($|H| = 1$) with $2G \neq \{0\}$, the identity $0$ is isolated in $\Gamma^+_{G,\{0\}}$ and thus has eccentricity $1$ in $\overline{\Gamma}^+_{G,\{0\}}$ (giving radius $1$ and diameter $2$).
   - *Counterexamples & repairs* ([`ConnectednessGirthPerfect.lean`](Papers/arxiv_2111_05748/ConnectednessGirthPerfect.lean)):
     - `ediam_compl_extendedSubgroupSumGraph_zmod2_prod_bot` exhibits $G = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ ($|G| = 4 > 2$), $H = \{0\} \neq G$ with `(extendedSubgroupSumGraph _ ⊥)ᶜ.ediam = 1`.
     - `radius_compl_extendedSubgroupSumGraph_zmod4_bot` exhibits $G = \mathbb{Z}/4\mathbb{Z}$ ($|G| = 4 > 2$), $H = \{0\} \neq G$ with `radius = 1` and `ediam = 2`.
     - Repaired characterizations: `ediam_compl_extendedSubgroupSumGraph_eq_two_iff` ($H \neq \bot \lor 2G \neq \bot$) and `ediam_compl_extendedSubgroupSumGraph_eq_one_iff` ($H = \bot \land 2G = \bot$); self-centredness (`radius = ediam = 2`) holds as stated when $|H| > 2$ and $H \neq G$ (`radius_compl_extendedSubgroupSumGraph_eq_ediam`).

2. **Corollary 4.3(b) — Girth of $\Gamma_{G,H}$ when $|H| = 3$ (`main.tex`, lines 169–172)**
   - *Source statement*: States unconditionally (under the standing assumption $1 < |H| < |G|$ from line 79) that $\Gamma_{G,H}$ has girth $6$ if $|H| = 3$.
   - *Note*: Girth $6$ comes from Type 1 components `crownGraph 3`, which exist iff $2(G / H) \neq \{0\}$ ($m_1 > 0$). When $|H| = 3$ and $G / H$ is an elementary abelian $2$-group ($2(G / H) = \{0\}$), every component is a Type 3 path $P_3$, so $\Gamma_{G,H}$ is acyclic (`egirth = ⊤`, `girth = 0`).
   - *Counterexample & repairs* ([`ConnectednessGirthPerfect.lean`](Papers/arxiv_2111_05748/ConnectednessGirthPerfect.lean)):
     - `egirth_subgroupSumGraph_zmod3_prod_zmod2` exhibits $G = \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ ($|G| = 6$) and $H = \ker(\mathrm{snd}) \cong \mathbb{Z}/3\mathbb{Z}$ ($1 < |H| = 3 < |G|$) with `IsAcyclic`, `egirth = ⊤`, and `girth = 0`.
     - Amended statements: `egirth_subgroupSumGraph_of_card_eq_three` and `girth_subgroupSumGraph_of_card_eq_three` add $2(G / H) \neq \{0\}$, and `isAcyclic_subgroupSumGraph_iff` gives the exact acyclicity characterization (`|H| ≤ 2 ∨ (|H| = 3 ∧ 2(G / H) = ⊥)`).

3. **Section 6 — Distance-regularity of $K_{k,k}$ minus a perfect matching (`main.tex`, line 309)**
   - *Source statement*: Describes Type 1 components $K_{k,k} \setminus M$ (`crownGraph k`) as distance-regular graphs without excluding $k = |H| = 2$ (which satisfies the standing assumption $1 < |H| < |G|$ whenever $|G| \ge 4$ is even).
   - *Note*: For $k = 2$, `crownGraph 2` is isomorphic to $2 K_2$, which is disconnected and hence not distance-regular. Distance-regularity holds iff $k \ge 3$ (while the stated eigenvalues $k-1, -(k-1), 1, -1$ hold for all $k \ge 1$).
   - *Counterexample & repair* ([`Spectrum.lean`](Papers/arxiv_2111_05748/Spectrum.lean)):
     - `exists_type1Pair_crownGraph_two_not_isDistanceRegular` exhibits $G = \mathbb{Z}/6\mathbb{Z}$, $H = \langle 3 \rangle$ ($1 < |H| = 2 < |G| = 6$), and a Type 1 coset pair whose induced component is `crownGraph 2`, proving `¬ (crownGraph 2).Connected` and `∀ val ρ arr, ¬ (crownGraph 2).IsDistanceRegular val ρ arr`.
     - Amended theorem: `isDistanceRegular_crownGraph` proves distance-regularity with intersection array $\{k - 1, k - 2, 1; 1, k - 2, k - 1\}$ for all $k \ge 3$ (`connected_crownGraph_iff`).

4. **Section 7 — Domination number of $\overline{\Gamma}_{G,H}$ when $|H| = 2$ (`main.tex`, lines 339–340)**
   - *Source statement*: Asserts that for $H < G$ (under $1 < |H| < |G|$), both $\overline{\Gamma}^+_{G,H}$ and $\overline{\Gamma}_{G,H}$ have domination number $2$.
   - *Note*: As Section 3 (line 114) notes, when $|H| = 2$, any Type 2 coset decomposes into two isolated vertices in $\Gamma_{G,H}$ (`cocktailPartyGraph 1`), each of which becomes universal in $\overline{\Gamma}_{G,H}$, giving $\gamma(\overline{\Gamma}_{G,H}) = 1$.
   - *Counterexample & repairs* ([`Domination.lean`](Papers/arxiv_2111_05748/Domination.lean)):
     - `dominationNumber_compl_subgroupSumGraph_zmod4` exhibits $G = \mathbb{Z}/4\mathbb{Z}$ and $H = \langle 2 \rangle$ ($1 < |H| = 2 < |G| = 4$) with `(subgroupSumGraph (ZMod 4) H)ᶜ.dominationNumber = 1`.
     - Amended statements: `dominationNumber_compl_subgroupSumGraph_of_two_lt` ($2 < |H|$ and $H \neq \top$), `dominationNumber_compl_subgroupSumGraph_eq_ite`, and `dominationNumber_compl_subgroupSumGraph_eq_two_iff` ($\neg(|H| = 2 \land 0 < m_2)$).

5. **Section 8 — Parameter reconstruction and graph isomorphism criteria (`main.tex`, lines 347–350)**
   - *Source statements*:
     - (a) Lines 347–348 state that "two pairs $(G_1, H_1)$ and $(G_2, H_2)$ with $s(G_1 / H_1) = s(G_2 / H_2)$ have isomorphic subgroup sum graphs."
     - (b) Lines 349–350 state that $\Gamma_{G,H}$ distinguishes Type 2 and Type 3 components of size $k = |H|$ and thereby determines $m_2$, $m_3$, $s(H)$, and $s(G) = m_3 s(H)$.
   - *Notes*:
     - In (a), isomorphism of $\Gamma^+_{G_i, H_i}$ requires $|G_1| = |G_2|$ and $|H_1| = |H_2|$ in addition to $s(G_1 / H_1) = s(G_2 / H_2)$, and applies to the *extended* subgroup sum graph $\Gamma^+_{G,H}$ rather than $\Gamma_{G,H}$.
     - In (b), when $|H| = 2$ (which satisfies $1 < |H| < |G|$), Type 1 components `crownGraph 2 ≅ 2 K_2` and Type 3 components `K_2` are both unions of $K_2$, so $\Gamma_{G,H}$ determines $|G|$, $|H| = 2$, $s(H) = 2$, and $m_2$, but does not determine $m_3$, $s(G / H)$, or $s(G)$. Reconstruction of all stated parameters holds for $|H| \ge 3$.
   - *Counterexamples & repairs* ([`Reconstruction.lean`](Papers/arxiv_2111_05748/Reconstruction.lean)):
     - `quotient_twoTorsionCard_eq_not_iso_zmod6_zmod9` ($G_1 = \mathbb{Z}/6\mathbb{Z}, H_1 = \langle 3 \rangle$ vs. $G_2 = \mathbb{Z}/9\mathbb{Z}, H_2 = \langle 3 \rangle$): equal $s(G_i / H_i) = 1$, non-isomorphic $\Gamma^+$ and $\Gamma$.
     - `extendedIso_not_subgroupIso_zmod4_zmod2_prod` ($G_1 = \mathbb{Z}/4\mathbb{Z}, H_1 = \langle 2 \rangle$ vs. $G_2 = (\mathbb{Z}/2\mathbb{Z})^2, H_2 = \mathbb{Z}/2\mathbb{Z} \times \{0\}$): equal $|G_i| = 4$, $|H_i| = 2$, $s(G_i / H_i) = 2$, isomorphic $\Gamma^+_1 \cong \Gamma^+_2$, yet $\Gamma_1 \not\cong \Gamma_2$.
     - `subgroupIso_twoTorsionCard_ne_zmod2_zmod4` ($G_1 = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}, H_1 = \langle (1, 0) \rangle$ vs. $G_2 = (\mathbb{Z}/2\mathbb{Z})^3, H_2 = \langle (1, 0, 0) \rangle$): both have $1 < |H_i| = 2 < |G_i| = 8$ and isomorphic $\Gamma_1 \cong \Gamma_2 \cong 4 K_2$, yet $s(G_1 / H_1) = 2 \neq 4 = s(G_2 / H_2)$ and $s(G_1) = 4 \neq 8 = s(G_2)$.
     - Repaired characterizations: `nonempty_extendedSubgroupSumGraphIso_iff` ($\Gamma^+_1 \cong \Gamma^+_2 \iff |G_1| = |G_2| \land |H_1| = |H_2| \land s(G_1/H_1) = s(G_2/H_2)$), `nonempty_subgroupSumGraphIso_of_two_lt_iff` (full 5-invariant characterization for $3 \le |H_1|$), and `nonempty_subgroupSumGraphIso_of_card_eq_two_iff` ($|H_1| = 2$ characterization via $|G|, |H|, m_2$).

## Source & Attribution

- **Title**: *Subgroup sum graphs of finite abelian groups*
- **Author(s)**: Peter J. Cameron, R. Raveendra Prathap, T. Tamizh Chelvam
- **Copyright**: Copyright © 2022 Peter J. Cameron, R. Raveendra Prathap, T. Tamizh Chelvam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05748 (`arXiv:2111.05748v1`); DOI: https://doi.org/10.1007/s00373-022-02515-w; *Graphs and Combinatorics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and boundary-case counterexamples from Sections 1–9 of `main.tex` (`arXiv:2111.05748`) are formalized inside `namespace Papers.arxiv_2111_05748` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero conjecture assumptions.

Where literal statements in the preprint omit boundary restrictions (`|H| = 1, 2, 3`, `2G = {0}`, or `2(G / H) = {0}`), the formalization supplies both compiling counterexamples satisfying the paper's standing assumptions and sharp amended theorems; see `## Formalization Notes` for the exact inventory.

## Module Structure

- [`Papers/arxiv_2111_05748.lean`](Papers/arxiv_2111_05748/) — Public root module re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2111_05748/Defs.lean) — Definitions and basic adjacency APIs for `extendedSubgroupSumGraph` ($\Gamma^+_{G,H}$), `subgroupSumGraph` ($\Gamma_{G,H}$), `generalizedSubgroupSumGraph` ($\Gamma_{G;H,K}$, Section 9), `generalizedSumGraph`, `primeSumGraph`, `squareGraph`, `cubicPowerGraph`, $2$-torsion subgroup `twoTorsionSubgroup` ($S(G)$) and cardinality `twoTorsionCard` ($s(G)$), prime-multiple triviality characterizations, Theorem 3.1, and Type 1/2/3 coset predicates.
- [`Cosets.lean`](Papers/arxiv_2111_05748/Cosets.lean) — Fixed-point-free involution pairing, `Type1CosetPair`, coset count equations ($m_1 + m_2 + m_3 = |G / H|$, $m_2 + m_3 = s(G / H)$, $m_3 s(H) = s(G)$), evenness of $|H|$ when $m_2 > 0$, and Type 2 / Type 3 coordinate bijections.
- [`Structure.lean`](Papers/arxiv_2111_05748/Structure.lean) — Theorem 3.2 structural decompositions `extendedSubgroupSumGraphIso`, `subgroupSumGraphIso`, `extendedSubgroupSumGraphFinIso`, `subgroupSumGraphFinIso`, canonical component graph `type3ComponentGraph`, and exact component count $(|G / H| + s(G / H)) / 2$.
- [`ConnectednessGirthPerfect.lean`](Papers/arxiv_2111_05748/ConnectednessGirthPerfect.lean) — Section 4: Proposition 4.1 (connectedness equivalence), Corollary 4.2 (complement connectedness, radius, diameter, and self-centredness), Corollary 4.3 (extended and finite girths and acyclicity characterizations), and Corollaries 4.4–4.6 (perfectness of $\Gamma^+_{G,H}$, $\Gamma_{G,H}$, their complements, $\Gamma_{cpg}(G)$, and $\overline{\Gamma}_{sq}(G)$ via cographs and Dilworth's theorem).
- [`CliquesCocliques.lean`](Papers/arxiv_2111_05748/CliquesCocliques.lean) — Section 5.1: Theorem 5.1 (clique, chromatic, independence, and clique cover numbers of $\Gamma^+_{G,H}$ and $\Gamma_{G,H}$) and Corollary 5.2 (clique and chromatic numbers of the cubic power graph $\Gamma_{cpg}(G)$).
- [`PrimeSumCliques.lean`](Papers/arxiv_2111_05748/PrimeSumCliques.lean) — Section 5.2: specializations to prime sum graphs $\Gamma^+_{G, pG}$ and $\Gamma_{G, pG}$ for odd primes $p$ (Section 5.2.1) and $p = 2$ (Section 5.2.2, square graph $\Gamma_{sq}(G)$ via primary decomposition and Ulm invariants), including exact characterizations of $s(pG) = |pG|$ and $s(2G) = |2G|$.
- [`Spectrum.lean`](Papers/arxiv_2111_05748/Spectrum.lean) — Section 6: real adjacency characteristic polynomials and eigenvalue multiplicities of $\Gamma^+_{G,H}$ and $\Gamma_{G,H}$, distance-regularity of `crownGraph k` ($k \ge 3$), Turán graph isomorphism and Turán maximality of $K_{2d+b} \setminus M_{2d}$, equitable quotient matrix, orthogonal eigenspace decomposition, and multiplicity $(a/2) - 1$ of the smallest eigenvalue $-2$.
- [`Domination.lean`](Papers/arxiv_2111_05748/Domination.lean) — Section 7: domination numbers $\gamma(\Gamma^+_{G,H})$, $\gamma(\Gamma_{G,H}) = |G / H| + m_2$, $\gamma(\overline{\Gamma}^+_{G,H})$, and $\gamma(\overline{\Gamma}_{G,H})$.
- [`Reconstruction.lean`](Papers/arxiv_2111_05748/Reconstruction.lean) — Section 8: parameter reconstruction and sharp isomorphism criteria for $\Gamma^+_{G,H}$ (`(|G|, |H|, s(G/H))`) and $\Gamma_{G,H}$ (`(|G|, |H|, s(G/H), s(H), s(G))` for $|H| \ge 3$; `(|G|, |H|, m_2)` for $|H| = 2$), plus non-isomorphic group pairs sharing isomorphic subgroup sum graphs.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2111_05748
lake exe axioms --module Papers.arxiv_2111_05748
```
