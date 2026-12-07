# Permutations of Counters on a Table (`arXiv:2112.04965v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel Korsky's paper *"Permutations of counters on a table"* (`arXiv:2112.04965v2`). All definitions, lemmas, claims, corollaries, and theorems from the compiled preprint (Sections 1–6) are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and Section 1 Footnote 1's unshifted reduction claim is documented in `## Formalization Notes` with compiling counterexamples and amended statements.

## Formalization Notes

### Section 1, Footnote 1 (`main.tex`, line 60, `arXiv:2112.04965v2`)

**Compiled source claim:** Section 1, Footnote 1 (`main.tex`, line 60) states that for a subset $S \subseteq S_n$, one may assume without loss of generality that $\mathbf{1} \in S$ by pretending a chosen permutation $t \in S$ occurs each turn followed by an element of the shifted set $t^{-1} \cdot S$.

**Mathematical discrepancy:** Both the equivalence between $(S, m)$ and $(t^{-1} \cdot S, m)$ and the claim that $\mathbf{1} \in S$ is unnecessary for Theorem 1.2 fail for general non-commuting subsets $S \subseteq S_n$. In turn-by-turn play, factoring out $t$ each step shifts the effective permutation set on turn $k$ by conjugation to $t^{-(k-1)} (t^{-1} \cdot S) t^{k-1}$ rather than leaving it as $t^{-1} \cdot S$ (unless $t$ commutes with $S$, e.g., when $S$ generates an abelian group such as $\mathbb{Z}_n$).

**Lean counterexamples (on genuine `Equiv.Perm (Fin 3)` carriers):**

1. **Failure of $(S, m) \leftrightarrow (t^{-1} \cdot S, m)$ (`Papers.arxiv_2112_04965.footnote_1_reduction_counterexample`):**
   Take $n = 3$, $m = 2$, $S = \{\mathrm{rotateStep}\; 3,\, \mathrm{swap}\; 0\; 1\} \subseteq S_3$, and $t = \mathrm{rotateStep}\; 3 \in S$. Then $t^{-1} \cdot S = \{1,\, \mathrm{swap}\; 1\; 2\}$ generates a subgroup of order $2 = 2^1$, so $(t^{-1} \cdot S, 2)$ is winnable (`CanWin 3 2 ((fun s ↦ t⁻¹ * s) '' S)`), whereas $(S, 2)$ is unwinnable (`¬ CanWin 3 2 S`).
2. **Failure of Theorem 1.2 without $\mathbf{1} \in S$ (`Papers.arxiv_2112_04965.footnote_1_no_id_counterexample`):**
   Take $n = 3$, $m = 3$, and $S = \{\mathrm{swap}\; 0\; 1,\, \mathrm{swap}\; 0\; 2\} \subseteq S_3$ (`1 ∉ S`). Then $\langle S \rangle = S_3$ has order $6$ (not $1$ and not a power of $3$), yet the $(S, 3)$-game is winnable (`CanWin 3 3 S`) by alternating the winning sequence for $(\mathbb{Z}_3, 3)$ with the involution $\mathrm{swap}\; 0\; 1$.

**Amended statements:**

- **Central / commuting shift (`Papers.arxiv_2112_04965.canWin_iff_leftInvMul_of_commute`):** If $t \in S_n$ commutes with every element of $S$ (`∀ s ∈ S, t * s = s * t`), then `CanWin n m S ↔ CanWin n m ((fun s ↦ t⁻¹ * s) '' S)`.
- **Characterization with $\mathbf{1} \in S$ (`Papers.arxiv_2112_04965.theorem_1_2`):** Keeping `1 ∈ S` explicit—as stated in the main prose of Sections 1 and 6—makes Theorem 1.2 and `lemma_6_2` (Lemma 6.1 in the November 2021 `main.tex` / Lemma 6.2 in `arXiv:2112.04965v2`) hold without exception.

## Source & Attribution

- **Title**: *Permutations of counters on a table*
- **Author(s)**: Samuel Korsky
- **Copyright**: Copyright © 2021 Samuel Korsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.04965 (`arXiv:2112.04965v2`); arXiv math.CO (2021, v2 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Conventions

- **Complete scope**: Covers the four-coin brainteaser, Theorems 1.1 and 1.2, Lemmas 2.1, 3.1, 3.2, 4.1, and the two Section 6 lemmas (`lemma_6_2` and `lemma_6_3`), Corollary 3.3, Claim 4.2, and Theorem 5.1 (both the general $m^n - 1$ move-count lower bound and exact optimality of the constructed move sequences), together with counterexamples and a commuting repair for Section 1 Footnote 1.
- **Positive integers**: The paper uses the convention $\mathbb{N} = \{1, 2, 3, \dots\}$; the Lean theorems state explicit positivity hypotheses (`0 < n`, `0 < m`, `0 < k`) where needed.
- **Section 6 numbering & conventions**: The Lean identifiers `lemma_6_2` and `lemma_6_3` follow the `arXiv:2112.04965v2` numbering (where Theorem 1.2 is restated as Theorem 6.1, followed by Lemma 6.2 and Lemma 6.3). In the earlier November 2021 `main.tex` (v1), Theorem 1.2 is not separately numbered as Theorem 6.1 and those two lemmas are numbered **Lemma 6.1** and **Lemma 6.2** respectively. In the proof of `lemma_6_2`, a prime-order element $c \in G$ acts nontrivially, so there exists a non-fixed coordinate $i_0$ with $c(i_0) \ne i_0$ (which the paper labels $1$); the formalization selects such a coordinate $i_0$ explicitly.
- **Identity in $S$**: As shown in `## Formalization Notes`, the condition `1 ∈ S` in Theorem 1.2 (`theorem_1_2`) and `lemma_6_2` cannot be dropped in general and is retained explicitly, while `canWin_iff_leftInvMul_of_commute` proves the left-shift equivalence when $t$ commutes with $S$.

## Module Structure

| Source Section | Module | Main Results |
|:--- |:--- |:--- |
| Sections 1–2 | `Papers.arxiv_2112_04965.Game` | `permAct`, `IsHomogeneous`, `WinsFrom`, `Wins`, `CanWin`, `rotationSubgroup`, `CanWinRotating`, base cases, `fourCoinMoves` |
| Sections 2, 3, 5 | `Papers.arxiv_2112_04965.Impossibility` | `isHomogeneous_of_forall_rotation_add`, `lemma_2_1`, `lemma_3_1`, `lemma_3_2`, `corollary_3_3`, `theorem_5_1_lower_bound` |
| Sections 4–6 | `Papers.arxiv_2112_04965.TriangularStrategy` | `padicBlock`, `padicBlock_eq_ofFn`, `wins_padicBlock_of_triangular`, `wins_padicOfFn_of_triangular`, `liftMoves`, `wins_liftMoves`, `exists_wins_pow_of_wins_prime` |
| Sections 1, 4, 5 | `Papers.arxiv_2112_04965.RotatingTable` | `binomialVec`, `span_binomialVec_eq_top`, `claim_4_2`, `lemma_4_1`, `wins_fourCoinMoves`, `theorem_1_1`, `theorem_5_1` |
| Sections 1, 6 | `Papers.arxiv_2112_04965.GroupGame` | `semiHomogeneous`, `lemma_6_2`, `exists_triangularBasis_of_isPGroup`, `lemma_6_3`, `theorem_1_2`, `canWin_dihedral4_mod4`, `not_canWin_sym3_mod2`, `canWin_iff_leftInvMul_of_commute`, `footnote_1_reduction_counterexample`, `footnote_1_no_id_counterexample` |
| Umbrella | `Papers.arxiv_2112_04965` | Re-exports all five modules |

## Concrete Witnesses

- **Four-coin brainteaser (`wins_fourCoinMoves`)**: Verifies the explicit 15-move sequence `fourCoinMoves` for $(n, m) = (4, 2)$ by identifying it with the `padicBlock` binomial construction for $p = 2, a = 2$.
- **Non-abelian $2$-group (`canWin_dihedral4_mod4`)**: Instantiates Theorem 1.2 on the dihedral subgroup $D_4 \le S_4$ of order $8 = 2^3$ (`dihedral4Subgroup`, shown non-abelian in `dihedral4_nonabelian`) modulo $m = 4$.
- **Unwinnable symmetric group (`not_canWin_sym3_mod2`)**: Shows the full symmetric group $(S_3, 2)$ of order $6$ cannot be won modulo $2$.
- **Footnote 1 counterexamples**: `footnote_1_reduction_counterexample` and `footnote_1_no_id_counterexample` witness the failure of unshifted $t^{-1} \cdot S$ reduction and `1 ∉ S` omission in $S_3$.
