# Switching for `2`-Designs (`arXiv:2108.02529v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dean Crnković and Andrea Švob, *"Switching for 2-designs"*
(`arXiv:2108.02529v2`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Source: Dean Crnković and Andrea Švob, *"Switching for 2-designs"*, `arXiv:2108.02529v2`
(`arXiv:2108.02529`, `main.tex`).

1. **Dual trade subdesign lower bound on switching-set size (`Remark 3`, ``, `main.tex` lines 154–157)**
   - **Source statement**: If $\mathcal{B}_1$ is a switching set of a symmetric $2$-design $\mathcal{D}$, then the incidence structure with point set $\mathcal{B}_1$ and block set $\mathcal{P} \setminus (\mathcal{P}_1 \cup \mathcal{P}_2)$ is a $2$-design which is a subdesign of the dual design of $\mathcal{D}$.
   - **Note**: By Remark 4 (`main.tex` line 160), every pair of distinct blocks $\mathcal{B}_1 = \{b_1, b_2\}$ of a symmetric $2$-design forms a switching set of size $2$. For $|\mathcal{B}_1| = 2$, the induced dual incidence structure has $v' = 2$ points and block size $k' = 1$, which cannot satisfy the standing parameter condition $1 < k' < v' - 1$ (`main.tex` line 75); on the Fano plane $2$-$(7, 3, 1)$, it additionally has pair-incidence count $\lambda - |\mathcal{P}_2| = 1 - 1 = 0$.
   - **Counterexample and formalization**: Disproved for $|\mathcal{B}_1| = 2$ on the Fano plane in `Papers.arxiv_2108_02529.not_isTwoDesign_tradeDualBlocks_fano_pair` (`TradeSubdesigns.lean`), and proved for all symmetric $2$-$(v, k, \lambda)$ designs under the sharp bound $4 \le |\mathcal{B}_1|$ (establishing a $2$-$(|\mathcal{B}_1|, |\mathcal{B}_1|/2, \lambda - |\mathcal{P}_2|)$ design with $\lambda - |\mathcal{P}_2| > 0$) in `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.isTwoDesign_tradeDualBlocksWith` and `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.isTwoDesign_tradeDualBlocks`.

2. **Even cardinality of switching sets (`Remark 4`, `main.tex` line 160)**
   - **Source statement**: "Clearly, the size of a switching set is an even number."
   - **Note**: Under Definition 1 (``, `main.tex` lines 107–115), every singleton block subset $\mathcal{B}_1 = \{b\}$ is a nonempty proper subset of $\mathcal{B}$ satisfying all three conditions with $\mathcal{P}_1 = \mathcal{P} \setminus b$, $\mathcal{P}_2 = b$, and empty active point set $\mathcal{P} \setminus (\mathcal{P}_1 \cup \mathcal{P}_2) = \emptyset$, while $|\mathcal{B}_1| = 1$ is odd. Even cardinality holds whenever $\mathcal{P} \setminus (\mathcal{P}_1 \cup \mathcal{P}_2)$ is nonempty (and hence, on any symmetric $2$-design, whenever $2 \le |\mathcal{B}_1|$).
   - **Counterexample and formalization**: Disproved for singleton switching sets on the Fano plane $2$-$(7, 3, 1)$ in `Papers.arxiv_2108_02529.not_even_card_isSwitchingSet_fano_singleton` (`TradeSubdesigns.lean`), and proved under existence of an active point in `Papers.arxiv_2108_02529.IsSwitchingSetWith.even_card_of_exists_active` and under $2 \le |\mathcal{B}_1|$ on symmetric $2$-designs in `Papers.arxiv_2108_02529.IsSymmetricTwoDesign.even_card_of_isSwitchingSet`.

3. **Parameter bound $2 \le u$ ($2 \le n$) for Menon designs from regular and Bush-type Hadamard matrices (`Section 3.1`, `main.tex` lines 177–178, and `Section 3.2`, lines 301–302)**
   - **Source statement**: Existence of a symmetric design with Menon parameters $(4u^2, 2u^2 - u, u^2 - u)$ is stated to be equivalent to existence of a regular Hadamard matrix of order $4u^2$, and replacing $1 \mapsto 0$ and $-1 \mapsto 1$ in a Bush-type Hadamard matrix of order $4n^2$ is stated to give the incidence matrix of a symmetric $(4n^2, 2n^2 - n, n^2 - n)$ design.
   - **Note**: Under the paper's standing definition of a $2$-$(v, k, \lambda)$ design (`main.tex` line 75), the strict inequality $1 < k < v - 1$ requires $2 \le u$ ($2 \le n$). For $u = n = 1$ (order $4$), regular and Bush-type Hadamard matrices of order $4$ exist, whereas $k = 2(1)^2 - 1 = 1$ does not satisfy $1 < k$.
   - **Counterexample and formalization**: Witnessed for $u = n = 1$ by the explicit $4 \times 4$ Bush-type and regular Hadamard matrix `blockNegacyclicBushFour` in `Papers.arxiv_2108_02529.not_exists_menonDesign_order_four` (`BushHadamard.lean`), and proved for all $2 \le u$ ($2 \le n$) in `Papers.arxiv_2108_02529.exists_isRegularHadamard_iff_exists_menonDesign` and `Papers.arxiv_2108_02529.IsBushHadamard.isSymmetricTwoDesign_menonBlocks`.

4. **Count of designs obtained by Bush-type diagonal-block switching (`Section 3.2`, ``, `main.tex` lines 304–305)**
   - **Source statement**: "Each of these $2n$ switching sets can be used for switching, producing $2^n - 1$ designs that are switching-equivalent with the starting design."
   - **Note**: Because there are $2n$ pairwise-disjoint diagonal-block switching sets and distinct subsets of block rows alter disjoint off-diagonal row strips, switching over nonempty subsets produces $2^{2n} - 1$ distinct switched Menon designs ($2^{2n}$ designs in total including the starting design) rather than $2^n - 1$. This agrees with the counts $2^6 = 64$ ($n = 3$) and $2^{10} = 1024$ ($n = 5$) stated in Examples 8–10 (`main.tex` lines 313, 326, 336). (In addition, Example 5 at `main.tex` line 224 contains a typographical repetition writing `${\cal D}_4, \dots, {\cal D}_{10}$` twice when contrasting the $2$-ranks $26$ of $\mathcal{D}_1, \mathcal{D}_2, \mathcal{D}_3$ and $27$ of $\mathcal{D}_4, \dots, \mathcal{D}_{10}$.)
   - **Counterexample and formalization**: Disproved at $n = 2$ on the order-$16$ Bush-type Menon design (`15 ≠ 2^2 - 1`) in `Papers.arxiv_2108_02529.bushSixteenWitness_nonempty_switch_count` (`BushHadamard.lean`), and proved for all $2 \le n$ with exact counts $2^{2n} - 1$ and $2^{2n}$ in `Papers.arxiv_2108_02529.IsBushHadamard.ncard_image_nonempty_menonBlocks_switchBushMatrix` and `Papers.arxiv_2108_02529.IsBushHadamard.ncard_range_menonBlocks_switchBushMatrix`.

## Source & Attribution

- **Title**: *Switching for 2-designs*
- **Author(s)**: Dean Crnković, Andrea Švob
- **Copyright**: Copyright © 2021 Dean Crnković, Andrea Švob (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.02529 (`arXiv:2108.02529v2`, `arXiv:2108.02529`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, theorems, remarks, explicit symmetric `(64, 28, 12)` orbit-matrix tables
(`M₁, M₂, M₃, M₃'`), Bush-type Hadamard switching constructions, and structural non-preservation
results of `arXiv:2108.02529v2` are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `megatheorem` or conditional hypothesis dependencies.

- **Formalized mathematical theory and explicit tables**:
  - Section 1 preliminaries on `2-(v, k, l)` designs (`1 < k < v - 1`), replication numbers,
    Fisher's inequality, symmetric `2`-designs, Ryser's block-intersection theorem, duality (`dual`
    is a `2`-design iff symmetric), self-duality, full automorphism groups, `p`-rank over fields of
    characteristic `p`, Hamada's `p`-rank divisibility lower bound, and combinatorial `2`-trades.
  - Section 2 switching sets (Definition 1, ``), uniqueness of the zero- and
    one-point partitions `P₁, P₂` for nonempty switching sets, preservation of `2-(v, k, l)` and
    symmetric `2-(v, k, l)` designs under switching (Theorem 2, ``), involution
    and switching equivalence, dual trade subdesigns (`4 ≤ |B₁|`, Remark 3), and size-`2`
    switching isomorphism (Remark 4).
  - Section 3.1 Hadamard equivalence, `4`-row dot-sum invariants, regular Hadamard matrices and
    Menon `2-(4u^2, 2u^2 - u, u^2 - u)` designs (`2 ≤ u`), direct orbit-matrix switching lifted
    along `BlockIncidence.IsOrbitMatrix`, tactical first- and second-moment equations and switching
    equivalences/non-isomorphisms on the explicit `(64, 28, 12)` orbit matrices `M₁, M₂, M₃, M₃'`
    (Examples 5–6), and Remark 7 derived `2-(k, l, l - 1)` designs and quasi-symmetry /
    automorphism-order non-isomorphism obstructions.
  - Section 3.2 Bush-type Hadamard matrices of order `4 * n ^ 2`, regularity, the `2 * n`
    diagonal-block switching sets, preservation of Bush-type structure under `switchBushMatrix`,
    exact count `2 ^ (2 * n)` (`2 ^ (2 * n) - 1` nonempty subsets) of distinct switching-equivalent
    Menon designs, preservation of block-negacyclicity when switching all `2 * n` block rows
    (Example 8), and Kharaghani-type Bush constructions.
  - Constructive non-preservation witnesses proving unconditionally on explicit symmetric designs
    that switching need not preserve design isomorphism (`2 < |B₁|`), `p`-rank when `p ∣ k - l`,
    Hadamard equivalence, the full automorphism group, self-duality, or quasi-symmetry of derived
    designs.
- **Computational MAGMA illustrations outside theorem scope**:
  In Examples 5–6 and Examples 8–10, the source paper reports computer-assisted MAGMA enumerations
  on specific unprinted `64 × 64`, `36 × 36`, and `100 × 100` incidence and Bush-type Hadamard
  matrices imported from external references `[7, 16, 17, 18]` (such as exact counts of design
  isomorphism classes, Hadamard equivalence classes, and `3`-/`5`-rank histograms). Because those
  starting matrices are not included in `main.tex`, the individual MAGMA census counts are outside
  theorem scope, while every general structural phenomenon demonstrated by those examples is proved
  constructively in `NonPreservation.lean` and `OrbitSwitching.lean`.
- **Statement discrepancies**: Four minor parameter/cardinality refinements (with compiling
  counterexamples) are recorded in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2108_02529.lean` | Umbrella export for `Papers.arxiv_2108_02529` |
| `Papers/arxiv_2108_02529/Designs.lean` | `IsTwoDesign`, `IsSymmetricTwoDesign`, `dualBlocks`, `IsSelfDual`, `pRank`, Hamada's `p`-rank lower bound, and Fano plane witnesses |
| `Papers/arxiv_2108_02529/Switching.lean` | `IsSwitchingSetWith`, `IsSwitchingSet`, `switchBlocks`, Theorem 2 (`IsTwoDesign.isTwoDesign_switchBlocks`), involution, and `IsSwitchingEquivalent` |
| `Papers/arxiv_2108_02529/TradeSubdesigns.lean` | `IsBlockTrade` (Section 1 trades), `tradeDualBlocks` (Remark 3), `isSwitchingSet_pair` and `switchBlocksPairIso` (Remark 4), and Fano counterexamples |
| `Papers/arxiv_2108_02529/RegularHadamard.lean` | `AreHadamardEquivalent`, `IsRegularHadamard`, `menonBlocksOfHadamard`, `hadamardOfBlocks`, and `exists_isRegularHadamard_iff_exists_menonDesign` |
| `Papers/arxiv_2108_02529/BushHadamard.lean` | `IsBushHadamard`, `bushBlockRow`, `switchBushMatrix`, `2 ^ (2 * n)` / `2 ^ (2 * n) - 1` switching counts, `IsBlockNegacyclic`, and Kharaghani witnesses |
| `Papers/arxiv_2108_02529/OrbitSwitching.lean` | `IsOrbitSwitchingSet`, `switchOrbitMatrix`, `(64, 28, 12)` orbit matrices `M₁, M₂, M₃, M₃'`, `derivedBlocks`, `IsQuasiSymmetric`, and Remark 7 obstructions |
| `Papers/arxiv_2108_02529/NonPreservation.lean` | Constructive non-preservation of isomorphism, `p`-rank (`2`-rank `6` vs. `7`), Hadamard equivalence, `Aut`, self-duality, and quasi-symmetric derived designs |
