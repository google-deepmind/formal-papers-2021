# On the Lie-Solvability of Novikov Algebras (`arXiv:2112.13457`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kaisar Tulenbaev, Ualbai Umirbaev, and Viktor Zhelyabin, *"On the Lie-solvability of Novikov algebras"* (`arXiv:2112.13457`). Every theorem, proposition, lemma, and counterexample is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Kaisar Tulenbaev, Ualbai Umirbaev, and Viktor Zhelyabin, *"On the Lie-solvability of Novikov algebras"* (`arXiv:2112.13457`, DOI `10.1142/s0219498823501177`), together with the repaired Lean statements and counterexamples proving the necessity of the missing hypothesis.

### 1. Corollary 2 (`main.tex` lines 382–385): Omitted Lie-Metabelian Hypothesis

#### Source Statement

In Section 3 of `main.tex` (lines 382–385), Corollary 2 is stated as:

> **Corollary 2.** *The ideals $(N, N, N)$ and $[N, N]$ of a Novikov algebra $N$ over a field $K$ of characteristic $\neq 2$ are associative and commutative and $(N, N, N) \subseteq [N, N]$.*

The proof immediately following (line 385) writes:

> *The identities $(\ref{g1})$ and $(\ref{g2})$ imply that $[N, N]$ is an associative and commutative algebra.*

#### Note

Identity $(\ref{g1})$, namely $[[x, y], [z, t]] = 0$, is the defining condition of a **Lie-metabelian** algebra introduced at the beginning of Section 3 (`main.tex` lines 354–357) and assumed explicitly in Lemma 3 (line 363), Lemma 4 (line 389), and Lemma 5 (line 423). In Corollary 2, the hypothesis that $N$ is Lie-metabelian was inadvertently omitted from the theorem statement.

While the inclusion $(N, N, N) \subseteq [N, N]$ holds unconditionally over any field of characteristic $\neq 2$ (from identity $(\ref{f12})$), neither $[N, N]$ nor $(N, N, N)$ is associative or commutative in general when $N$ is not Lie-metabelian.

#### Counterexample on `NovikovWitt ℚ`

Let $W = \mathrm{NovikovWitt}\ \mathbb{Q}$ be the infinite-dimensional Witt-type left Novikov algebra over $\mathbb{Q}$ with basis $\{e_i : i \ge -1\}$ (`wittBasis ℚ n` corresponding to $e_{n-1}$ for $n \in \mathbb{N}$) and multiplication $e_i e_j = (j + 1) e_{i + j}$ (defined in Section 4, lines 459–466 of `main.tex`, and formalized in `CharZeroCounterexample.lean`).

1. $W$ is not Lie-metabelian (`not_isLieMetabelian_novikovWitt` in `LieSolvable.lean`):
   $$[[e_{-1}, e_0], [e_0, e_1]] = [e_{-1}, e_1] = 2 e_0 \neq 0.$$
2. $(W, W, W)$ is neither commutative nor associative (`not_comm_associatorSubalgebra_novikovWitt`, `not_assoc_associatorSubalgebra_novikovWitt` in `LieSolvable.lean`): since
   $$(e_{-1}, e_{-1}, e_1) = (e_{-1} e_{-1}) e_1 - e_{-1} (e_{-1} e_1) = 0 - e_{-1} (2 e_0) = -2 e_{-1},$$
   $$(e_0, e_0, e_1) = (e_0 e_0) e_1 - e_0 (e_0 e_1) = e_0 e_1 - e_0 (2 e_1) = 2 e_1 - 4 e_1 = -2 e_1,$$
   both $e_{-1} = -\tfrac{1}{2}(e_{-1}, e_{-1}, e_1)$ and $e_1 = -\tfrac{1}{2}(e_0, e_0, e_1)$ belong to $(W, W, W)$, yet
   $$e_{-1} e_1 = 2 e_0 \neq 0 = e_1 e_{-1},$$
   $$(e_{-1} e_{-1}) e_1 = 0 \cdot e_1 = 0 \neq 2 e_{-1} = e_{-1} (2 e_0) = e_{-1} (e_{-1} e_1).$$
3. `[W, W]` is neither commutative nor associative (`not_comm_commSubalgebra_novikovWitt`, `not_assoc_commSubalgebra_novikovWitt` in `LieSolvable.lean`): because $(W, W, W) \subseteq [W, W]$ (`associatorSubalgebra_le_commSubalgebra`), the same elements $e_{-1}, e_1 \in [W, W]$ witness non-commutativity and non-associativity of `[W, W]`.

#### Repaired Lean Declarations (`Papers/arxiv_2112_13457/LieSolvable.lean`)

- **Unconditional inclusion**: `associatorSubalgebra_le_commSubalgebra` proves `(N, N, N) ≤ [N, N]` for any left Novikov algebra `N` over a field `K` with `(2 : K) ≠ 0`, without requiring `IsLieMetabelian N`.
- **Amended commutativity and associativity**: `commSubalgebra_mul_comm`, `commSubalgebra_mul_assoc`, `associatorSubalgebra_mul_comm`, and `associatorSubalgebra_mul_assoc` establish that `[N, N]` and `(N, N, N)` are commutative and associative under the added hypothesis `(hMeta : IsLieMetabelian N)`.

## Source & Attribution

- **Title**: *On the Lie-solvability of Novikov algebras*
- **Author(s)**: Kaisar Tulenbaev, Ualbai Umirbaev, Viktor Zhelyabin
- **Copyright**: Copyright © 2022 Kaisar Tulenbaev, Ualbai Umirbaev, Viktor Zhelyabin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.13457 (`arXiv:2112.13457v1`); DOI: https://doi.org/10.1142/s0219498823501177; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

A left Novikov algebra $N$ over a field $K$ is a left pre-Lie algebra satisfying $(xy)z = (xz)y$ for all $x, y, z \in N$. The paper investigates when the commutator Lie algebra $N^{(-)}$ is solvable:

1. **Main Characterization (Theorem 1 & Abstract/Introduction)**: Over any field $K$ of characteristic $\neq 2$, a left Novikov algebra $N$ is Lie-solvable if and only if its commutator ideal $[N, N]$ is right-nilpotent (`lie_isSolvable_iff_commSubalgebra_isRightNilpotent`, `commSubalgebra_isRightNilpotent_of_lie_isSolvable`, `commSubalgebra_isRightNilpotent_implies_lie_isSolvable`).
2. **Right-Nilpotency vs. Nilpotency (Example 1)**: Over any field $K$, a right-nilpotent left Novikov algebra need not be nilpotent, demonstrated on Zelmanov's 2-dimensional left Novikov algebra `ZelmanovTwoDim K` (`finrank_zelmanovTwoDim`, `rightPower_three_zelmanovTwoDim`, `zelmanovTwoDim_isRightNilpotent`, `zelmanovTwoDim_not_isNilpotent`).
3. **Counterexamples to Nilpotency of $[N, N]$ (Propositions 1 and 2)**: Even when $N$ is Lie-solvable, $[N, N]$ need not be nilpotent. Proposition 1 constructs a characteristic-$0$ split extension `CharZeroSplitExt K` of the infinite-dimensional Witt-type Novikov algebra (`charZeroSplitExt_lie_isSolvable`, `charZeroSplitExt_comm_ideal_not_isNilpotent`), and Proposition 2 constructs an arbitrary-characteristic divided-power analogue `DivSplitExt K` valid over any field $K$, including characteristic $2$ (`divSplitExt_lie_isSolvable`, `divSplitExt_commSubalgebra_not_isNilpotent`, `divSplitExt_comm_ideal_not_isNilpotent`).
4. **Statement Discrepancy in Corollary 2**: Corollary 2 in the source paper omits the hypothesis that $N$ is Lie-metabelian (`[[N, N], [N, N]] = 0`), which is invoked in its proof. Both the amended theorem under `IsLieMetabelian N` and compiling counterexamples on `NovikovWitt ℚ` without that hypothesis are formalized; see `## Formalization Notes`.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2112_13457` and are re-exported by [`Papers/arxiv_2112_13457.lean`](Papers/arxiv_2112_13457/):

- [`IdentitiesAndIdeals.lean`](Papers/arxiv_2112_13457/IdentitiesAndIdeals.lean) — Section 2: core non-associative and left Novikov identities (`jacobi_comm`, `comm_mul_cyclic`, `mul_comm_cyclic`, `associator_mul_left`, `associator_mul_mid`, `teichmuller_identity`, `associator_mul_right`), ideal closure of the associator ideal `(N, N, N)` (`isTwoSidedIdealSubmodule_associatorSubmodule`), characteristic $\neq 2$ commutator formulas (`associator_eq_half_sub_comm`, `comm_mul_eq_half_add_comm`, `mul_comm_eq_jacobi_add_half`), commutator ideal `commSubalgebra`, and Example 1 (`ZelmanovTwoDim`).
- [`SolvableRightNilpotent.lean`](Papers/arxiv_2112_13457/SolvableRightNilpotent.lean) — Equivalence of right-nilpotency and solvability for left Novikov algebras over arbitrary fields, including a self-contained proof of the Shestakov–Zhang theorem (`novikov_isRightNilpotent_of_isSolvable`, `novikov_isRightNilpotent_iff_isSolvable`), together with the converse direction `commSubalgebra_isRightNilpotent_implies_lie_isSolvable`.
- [`CharZeroCounterexample.lean`](Papers/arxiv_2112_13457/CharZeroCounterexample.lean) — Section 4 (lines 450–524): the Witt-type left Novikov algebra `NovikovWitt`, its bimodule `NovikovWittModule`, the split extension `CharZeroSplitExt`, and Proposition 1 (`charZeroSplitExt_lie_isSolvable`, `charZeroSplitExt_comm_ideal_not_isNilpotent`).
- [`LieSolvable.lean`](Papers/arxiv_2112_13457/LieSolvable.lean) — Section 3: Lie-metabelian predicate `IsLieMetabelian`, vanishing of commutator associators (`associator_lie_lie_eq_zero`), amended Corollary 2 (`commSubalgebra_mul_comm`, `commSubalgebra_mul_assoc`, `associatorSubalgebra_mul_comm`, `associatorSubalgebra_mul_assoc`) and counterexamples without `IsLieMetabelian`, nilpotency bounds `(N, N, N)^3 = 0` (`lowerPower_three_associatorSubalgebra`) and `[N, N]^4 = 0` (`lowerPower_four_commSubalgebra`), quotient left Novikov algebras (`NovikovQuotient`), and Theorem 1 (`commSubalgebra_isRightNilpotent_of_lie_isSolvable`, `lie_isSolvable_iff_commSubalgebra_isRightNilpotent`).
- [`ArbitraryCharCounterexample.lean`](Papers/arxiv_2112_13457/ArbitraryCharCounterexample.lean) — Section 4 (lines 526–603): divided-power Witt left Novikov algebra `WittDividedPower` over any commutative ring, characteristic-$0$ isomorphism `wittDivEquivNovikovWitt`, bimodule `WittDivModule`, split extension `DivSplitExt`, and Proposition 2 (`divSplitExt_lie_isSolvable`, `divSplitExt_commSubalgebra_not_isNilpotent`, `divSplitExt_comm_ideal_not_isNilpotent`).

## Correspondence with Source Paper (`arXiv:2112.13457`)

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 2 identities `(3)`–`(14)` | `jacobi_comm`, `comm_mul_cyclic`, `mul_comm_cyclic`, `mul_comm_eq_associator_sub`, `associator_eq_comm_mul_sub`, `associator_mul_left`, `associator_mul_mid`, `teichmuller_identity`, `associator_mul_right`, `two_nsmul_associator_eq`, `associator_eq_half_sub_comm`, `comm_mul_eq_half_add_comm`, `mul_comm_eq_jacobi_add_half` |
| Lemma 1 | `isTwoSidedIdealSubmodule_associatorSubmodule`, `associatorSubalgebra` |
| Lemma 2 & Corollary 1 | `commSubmodule_isRightIdeal`, `commSubmodule_isTwoSidedIdeal`, `commSubalgebra` |
| Example 1 (`main.tex` lines 331–333) | `ZelmanovTwoDim`, `finrank_zelmanovTwoDim`, `rightPower_three_zelmanovTwoDim`, `zelmanovTwoDim_isRightNilpotent`, `zelmanovTwoDim_not_isNilpotent` |
| Section 2 solvability vs. right-nilpotency (Shestakov–Zhang) | `isSolvable_of_isRightNilpotent`, `novikov_isRightNilpotent_of_isSolvable`, `novikov_isRightNilpotent_iff_isSolvable` |
| Lemma 3 | `associator_lie_lie_eq_zero`, `associator_eq_zero_of_mem_commSubmodule` |
| Corollary 2 (repaired) | `associatorSubalgebra_le_commSubalgebra`, `commSubalgebra_mul_comm`, `commSubalgebra_mul_assoc`, `associatorSubalgebra_mul_comm`, `associatorSubalgebra_mul_assoc` |
| Lemma 4 | `associator_mid_comm_mul_comm_eq_zero`, `associator_comm_mul_comm_left_eq_zero`, `comm_mul_comm_mul_associator_eq_zero` |
| Lemma 5 | `lowerPower_three_associatorSubalgebra`, `lowerPower_four_commSubalgebra` |
| Theorem 1 & Abstract/Intro equivalence | `lowerPower_four_commSubalgebra_le_comm_comm`, `commSubalgebra_isRightNilpotent_of_lie_isSolvable`, `commSubalgebra_isRightNilpotent_implies_lie_isSolvable`, `lie_isSolvable_iff_commSubalgebra_isRightNilpotent` |
| Section 4 Witt algebra & Proposition 1 | `NovikovWitt`, `NovikovWittModule`, `CharZeroSplitExt`, `charZeroSplitExt_lie_isSolvable`, `charZeroSplitExt_comm_ideal_not_isNilpotent` |
| Section 4 divided-power algebra & Proposition 2 | `WittDividedPower`, `wittDivEquivNovikovWitt`, `WittDivModule`, `DivSplitExt`, `divSplitExt_lie_isSolvable`, `divSplitExt_commSubalgebra_not_isNilpotent`, `divSplitExt_comm_ideal_not_isNilpotent` |
