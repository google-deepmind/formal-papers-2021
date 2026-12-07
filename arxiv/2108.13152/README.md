# On the Smallest Non-trivial Action of $\operatorname{SAut}(F_n)$ for Small $n$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Reemon Spector, *"On the Smallest Non-trivial Action of $\operatorname{SAut}(F_n)$ for Small $n$"* (`arXiv:2108.13152v2`, submitted `2021-08-30`; source file `main.tex`).

## Formalization Notes

The notes below record mathematical discrepancies between the compiled LaTeX source (`main.tex`, `arXiv:2108.13152v2`, Reemon Spector, 2021-08-30) and the formalized Lean 4 statements. Each discrepancy is accompanied by a compiling counterexample on canonical carriers in [`Papers/arxiv_2108_13152/Counterexamples.lean`](Papers/arxiv_2108_13152/Counterexamples.lean) and a verified repair.

### 1. Proposition 3.2 Proof (``, `main.tex:135, 143`): Abelianization Kernel at $n = 2$

- **Compiled text**: The proof of Proposition 3.2 states that for $n = 2$ the canonical abelianization map $\operatorname{Aut}(F_2) \twoheadrightarrow \operatorname{GL}_2(\mathbb{Z})$ is an isomorphism (attributing this to Nielsen), and concludes that $\operatorname{SAut}(F_2) \cong \operatorname{SL}_2(\mathbb{Z})$.
- **Mathematical note**: Nielsen's classical theorem shows that $\operatorname{Out}(F_2) \to \operatorname{GL}_2(\mathbb{Z})$ is an isomorphism, whereas both $\operatorname{Aut}(F_2) \twoheadrightarrow \operatorname{GL}_2(\mathbb{Z})$ and $\operatorname{ab}_+ : \operatorname{SAut}(F_2) \twoheadrightarrow \operatorname{SL}_2(\mathbb{Z})$ have the nontrivial inner automorphism group $\operatorname{Inn}(F_2) \cong F_2$ as their kernel.
- **Counterexample (`Counterexamples.lean`)**: `innerZeroTwo` (conjugation by the first free-group basis generator `FreeGroup.of 0`) is a nontrivial element of $\operatorname{SAut}(F_2)$ (`innerZeroTwo_ne_one`) satisfying `FreeGroup.specialAutToSL 2 innerZeroTwo = 1` (`specialAutToSL_innerZeroTwo`), witnessing `not_injective_specialAutToSL_two` and `not_injective_abGLHom_two`.
- **Formalized proof (`SmallRanks.lean`)**: The surjection `FreeGroup.specialAutToSL 2 : SAut(F_2) ↠ SL_2(ℤ)` suffices directly to pull back Conrad's character and its mod-$2$ quotient, yielding `conradSpecialAutTwoPerm_ne_one` and `smallestActionCard_two : smallestActionCard 2 = 2` without assuming injectivity.

### 2. Lemma 3.4 (``, `main.tex:157-170`): Missing $n \ge 3$ Guard and $A_3$ Ordered-Pair Orbit Gap

- **Compiled text**: Lemma 3.4 states unconditionally in $n$ that any homomorphism $\psi : \operatorname{SAut}(F_n) \to S_m$ is uniquely determined by $\psi|_{D_n'}$ and $\psi(\rho_{12})$. Its proof (`main.tex:167`) states that $A_n$ acts transitively on ordered pairs $(i, j)$ of distinct indices.
- **Mathematical notes**:
  1. **Rank $n = 2$**: When $n = 2$, $A_2 = 1$ and $D_2' = E_2 \cong \mathbb{Z}/2\mathbb{Z}$ maps trivially into $\operatorname{SL}_2(\mathbb{F}_2)$, so $\langle D_2', \rho_{01} \rangle$ is contained in the subgroup of matrices fixing $[1,0]^T$ mod $2$ and is strictly smaller than $\operatorname{SAut}(F_2)$ (missing $\rho_{10}$). Thus a homomorphism out of $\operatorname{SAut}(F_2)$ is not determined by $(D_2', \rho_{01})$.
  2. **Rank $n = 3$**: For $n = 3$, $A_3$ has order $3$ and acts on the $6$ ordered pairs $(i, j)$ ($i \ne j$) in two disjoint orbits of size $3$; no element of $A_3$ maps $(0, 1)$ to $(1, 0)$.
- **Counterexamples (`Counterexamples.lean`)**:
  - `sup_evenSignedPerm_rho_ne_top_two`: $\langle D_2', \rho_{01} \rangle \ne \operatorname{SAut}(F_2)$.
  - `exists_ne_perm_hom_eq_on_evenSignedPerm_and_rho_two`: two distinct homomorphisms $\psi_1 \ne \psi_2 : \operatorname{SAut}(F_2) \to S_3$ agreeing on both $D_2'$ and $\rho_{01}$.
  - `not_exists_alt_three_swap_zero_one`: no $\sigma \in A_3$ satisfies $\sigma(0) = 1$ and $\sigma(1) = 0$.
- **Repair (`SubgroupRestrictions.lean`)**: `sup_evenSignedPerm_rho_eq_top`, `unique_hom_of_restrict_evenSignedPerm_rho`, and `unique_perm_hom_of_restrict_evenSignedPerm_rho` include the explicit hypothesis `3 ≤ n`. In the proof, $(0\,1\,2) \in A_n$ and Gersten's relation $(r_2)$ generate $\rho_{10} = \rho_{01}^{\text{opp}}$ from $\rho_{01}$, after which transitivity of $A_n$ ($n \ge 3$) on unordered pairs (`exists_alt_map_pair_or_swap`) reaches every $\rho_{ij}$.

### 3. Corollary 3.12 (``, `main.tex:257-260`): Missing Rank Bound $n \ge 5$

- **Compiled text**: Corollary 3.12 states without an explicit bound on $n$ that any action of $\operatorname{SAut}(F_n)$ on a set containing fewer than $18$ elements is trivial (its `` indicates the intended range $n \ge 5$).
- **Counterexamples (`Counterexamples.lean`)**: `nontrivial_small_rank_actions_lt_eighteen` and `not_forall_rank_action_lt_eighteen_trivial` witness nontrivial finite actions of $\operatorname{SAut}(F_2)$, $\operatorname{SAut}(F_3)$, and $\operatorname{SAut}(F_4)$ on $2$, $7$, and $8$ points respectively (each $< 18$).
- **Repair (`MainResults.lean`)**: Every formalization of Corollary 3.12 (`eighteen_le_smallestActionCard`, `not_nontrivialActionCard_of_lt_eighteen`, `hom_specialAut_fin_eq_one_of_lt_eighteen`, `hom_specialAut_eq_one_of_card_lt_eighteen`, `smul_eq_self_of_specialAut_of_card_lt_eighteen`, `smul_eq_self_of_specialAut_of_enatCard_lt_eighteen`) carries the explicit rank hypothesis `5 ≤ n`.

## Source & Attribution

- **Title**: *On the Smallest Non-trivial Action of SAut(Fn) for Small n*
- **Author(s)**: Reemon Spector
- **Copyright**: Copyright © 2021 Reemon Spector (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.13152 (`arXiv:2108.13152`); arXiv math.GR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and the rank-$5$ resolution of Closing Question 4.1 in `arXiv:2108.13152v2` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or `sorry`s.

- **Background theory (`PaperLib/`)**: Paper-independent free-group automorphism constructions (`abMatrix`, `abGLHom`, `specialAut`, `toSLModTwo`, `B_n`, `K_n`, `E_n`, `D_n'`, `A_n`, `A_{n+1}`, Gersten transvections and relations $(r_1)$--$(r_4)$, perfection of $\operatorname{SAut}(F_n)$ for $n \ge 3$, and stabilization embeddings) live in `PaperLib.GroupTheory.Automorphism.SpecialAut`, and the presentation and order divisibility properties of $\operatorname{St}_n(\mathbb{F}_2) \simeq^* \operatorname{SL}_n(\mathbb{F}_2)$ live in `PaperLib.GroupTheory.SpecificGroups.SteinbergModTwo`.
- **Direct Lean proofs of external computational/literature ingredients**:
  - **Proposition 3.2 (`n = 2`)**: Conrad's character $\chi : \operatorname{SL}_2(\mathbb{Z}) \twoheadrightarrow \mathbb{Z}/12\mathbb{Z}$ and its mod-$2$ quotient are verified directly in Lean without relying on external tables.
  - **Proposition 3.3 (`n = 3, 4`)**: Baumeister--Kielak--Pierro Lemmas 3.1 and 3.3 are proved directly via centralizer analysis in $A_6$ and subgroup-order analysis in $D_4' \le \operatorname{SAut}(F_4)$.
  - **Theorem 3.10 (`n = 5`)**: Rather than calling an external GAP computation, the lower bound $x_5 \ge 18$ is proved purely inside Lean by classifying $E_5$-, $D_5'$-, and $A_6$-orbits on `Fin 17` and applying Gersten's relations $(r_1)$ and $(r_2)$ together with $C_{D_5'}(\rho_{01})$.
  - **Proposition 3.11 (monotonicity)**: Baumeister--Kielak--Pierro Lemma 2.5(3) is proved directly for all $n \ge 3$ (`eq_one_of_alt_central_in_range`).
- **Notes on compiled-text hypotheses (`## Formalization Notes`)**: Three minor omissions/slips in `arXiv:2108.13152v2` (Proposition 3.2's abelianization injectivity remark at $n = 2$, the missing $n \ge 3$ hypothesis and ordered-pair $A_3$ transitivity claim in Lemma 3.4, and the missing $n \ge 5$ condition in the displayed statement of Corollary 3.12) are repaired and accompanied by compiling counterexamples in `Counterexamples.lean` and `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2108_13152.lean`: Root umbrella module importing and re-exporting all paper modules.
- `Papers/arxiv_2108_13152/Defs.lean`: Nontrivial action predicates (`HasNontrivialAction`, `NontrivialActionCard`), minimum nontrivial permutation degree `smallestActionCard` ($x_n$), mod-$2$ vector action `slModTwoNonzeroAction`, upper bound $x_n \le 2^n - 1$, inclusions `altToSignedSpecial`/`altToAltNext`, and `QuestionFourOne`.
- `Papers/arxiv_2108_13152/SmallRanks.lean`: Section 2.1/2.2 matrix, signed-point, and Gersten presentation identities; Proposition 3.1 ($n = 1$, $\operatorname{SAut}(F_1) = 1$); Proposition 3.2 ($n = 2$, $x_2 = 2$ via Conrad's character).
- `Papers/arxiv_2108_13152/SubgroupRestrictions.lean`: Perfection reduction to alternating groups, `evenSignedPermProj : D_n' →* A_n`, transvection generation from $(D_n', \rho_{01})$ (Lemma 3.4), $S = C_{D_n'}(\rho_{01})$ (Lemma 3.5 and Corollary 3.6), `HomClass` (Definition 3.7), and $A_n$-conjugacy extension obstruction (Remark 3.8).
- `Papers/arxiv_2108_13152/RankThree.lean`: Proposition 3.3 for $n = 3$ ($x_3 = 7$).
- `Papers/arxiv_2108_13152/RankFour.lean`: Proposition 3.3 for $n = 4$ ($x_4 = 8$).
- `Papers/arxiv_2108_13152/RankFiveMonomorphism.lean`: $A_5$-irreducibility of $E_5$ and Lemma 3.9 ($m < 31$ monomorphism criterion for $D_5'$ and $A_6$).
- `Papers/arxiv_2108_13152/RankFiveOrbits.lean`: $D_5'$-orbit dichotomy on $\le 17$ points and elimination of $16$-element regular $E_5$-orbits.
- `Papers/arxiv_2108_13152/RankFiveSignedOrbit.lean`: Classification of $10$-element signed $D_5'$-orbits on `Fin 17`.
- `Papers/arxiv_2108_13152/RankFiveAltSixOrbit.lean`: Extension of the signed $10$-orbit to disjoint $6$-element $A_6$-orbits (`exists_alt_six_embedding_pair`).
- `Papers/arxiv_2108_13152/RankFiveBound.lean`: Elimination of $\psi(\rho_{01})$ on `Fin 17`, completing Theorem 3.10 ($x_5 \ge 18$).
- `Papers/arxiv_2108_13152/Monotonicity.lean`: Proposition 3.11 ($x_m \le x_n$ for $2 \le m \le n$) and explicit embeddings $A_6 \hookrightarrow A_{14}$ and $K_5 \hookrightarrow A_{14}$ agreeing on $A_5$.
- `Papers/arxiv_2108_13152/Counterexamples.lean`: Genuine-carrier counterexamples witnessing the compiled source notes for Proposition 3.2's proof, Lemma 3.4, and Corollary 3.12.
- `Papers/arxiv_2108_13152/MainResults.lean`: Corollary 3.12 (`18 ≤ smallestActionCard n` for $n \ge 5$), affirmative answer to Question 4.1 at $n = 5$ (`questionFourOne_five`), and small-rank summary bounds.
- `## Formalization Notes`: Mathematical discrepancy notes and counterexamples for `arXiv:2108.13152v2`.

## Verification

Verified on `Lean v4.36.0` via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2108_13152'
lake exe axioms --module 'Papers.arxiv_2108_13152'
```
