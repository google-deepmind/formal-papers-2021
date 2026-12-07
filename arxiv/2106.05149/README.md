# On the Extraordinary Construction of Cycle Sets by Wolfgang Rump

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2106.05149v1`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2106_05149`.

All declarations and proofs are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems. Nine statement discrepancies in the source preprint are documented with compiling counterexamples and repaired theorems under [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *On the extraordinary construction of cycle sets by Wolfgang Rump*
- **Author(s)**: Pravin Bhandari, Miguel Córdoba, Jamie Henderson, Scott Warrander
- **Copyright**: Copyright © 2021 Pravin Bhandari, Miguel Córdoba, Jamie Henderson, Scott Warrander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.05149 (`arXiv:2106.05149v1`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Map

The umbrella [Papers/arxiv_2106_05149.lean](Papers/arxiv_2106_05149/) exports all nine modules covering Sections 1–5 of `arXiv:2106.05149v1` (`main.tex`, lines 64–1637):

1. **[RingTheory.lean](Papers/arxiv_2106_05149/RingTheory.lean)** (Section 1): nil, nilpotent, and Jacobson radical rings (`NonUnitalRing`, `TauCeti.nonUnitalJacobson`, `Unitization ℤ R`), strictly upper-triangular matrix and power-series examples, adjoint groups, and the semiring vs. ring note for `StrictUpperFinsuppNat` (Example 1.1.6).
2. **[BracesYBE.lean](Papers/arxiv_2106_05149/BracesYBE.lean)** (Section 2): linear and set-theoretic Yang–Baxter equations, Drinfeld's linear extension on `X →₀ k`, radical-ring YBE solutions, left/right/two-sided braces, ring multiplication, Jacobson radical ring equivalence, brace identities (including the corrected subtraction law in Lemma 2.2.6), and $\lambda$-maps.
3. **[QuantumYBECycleSets.lean](Papers/arxiv_2106_05149/QuantumYBECycleSets.lean)** (Sections 3.1–3.2): quantum vs. braid YBE correspondence, unitarity ($R_{21} R = \mathrm{id}$ vs. literal $(R_{21})^2 = \mathrm{id}$), Rump's cycle-set bijection, repaired single-equation QYBE/YBE criteria (Corollary 3.2.3 and Lemma 3.2.4), non-degenerate cycle sets, dual operation $\odot$, and dual solutions $R^{\odot}$, $r^{\odot}$.
4. **[CycleGroupsLinear.lean](Papers/arxiv_2106_05149/CycleGroupsLinear.lean)** (Section 3.3): permutation groups $G(X)$ (including the `Fin 4` separation between $\langle \lambda_x \rangle$ and $\langle \tau_x \rangle$), cycle groups `(G, X)`, $\mathbb{N}$- and $\mathbb{Z}$-extensions, linear cycle sets on $\mathbb{Z}^{(X)}$, retraction congruence, iterated retractions `IterRet`, irretractability/multipermutationality predicates, and the linear retraction $A(X)$.
5. **[RightBracesSocle.lean](Papers/arxiv_2106_05149/RightBracesSocle.lean)** (Sections 3.4–3.5): adjoint multiplication on linear cycle sets, equivalence with right braces, separated left/right ring-multiplication criteria (Proposition 3.5.1), sub-braces, ideals, brace modules, the socle series $\mathrm{Soc}_n(A)$, factor braces, and $A/\mathrm{Soc}(A) \cong \sigma(A)$.
6. **[StructureGroup.lean](Papers/arxiv_2106_05149/StructureGroup.lean)** (Section 4.1 & Section 4.2, part 1): cycle-set proof that left braces yield involutive non-degenerate YBE solutions, structure group presentation `StructureGroup r` via `PresentedGroup`, left/right actions on $X$, semidirect-product examples (including `DihedralGroup n`), and $\phi : G_X \to M_X$.
7. **[StructureGroupBrace.lean](Papers/arxiv_2106_05149/StructureGroupBrace.lean)** (Section 4.2, part 2): coordinate bijection $\pi : G_X \to \mathbb{Z}^{(X)}$, embedding and graph characterization in $M_X$, left-brace structure on `StructureGroupBrace` recovering $(X, r)$ on generators, and isomorphism with the opposite left brace and adjoint group of the linear extension `(linearExtLinearCycleSet X).toRightBrace`.
8. **[IndecomposableCycleSets.lean](Papers/arxiv_2106_05149/IndecomposableCycleSets.lean)** (Section 5.1 & Section 5.2, part 1): $G(X)$-invariant subsets, decomposability vs. transitivity, multipermutationality of finite indecomposable cycle sets with abelian $G(X)$, and cyclic prime-power divisibility and congruence lemmas.
9. **[PrimePowerConstruction.lean](Papers/arxiv_2106_05149/PrimePowerConstruction.lean)** (Section 5.2, part 2): disproof of literal congruence (5.4), full proof of the repaired prime-power cyclic construction (Theorem 5.2.5) with iterated retraction equivalences `IterRet X t ≃ cprBarCycleSet`, concrete prime-squared family `primePowerExampleTower p hp`, and the `Fin 4` refutation of Example 5.2.6 via `YangBaxter.CycleSet.rumpFour`.

## Shared Upstream Foundations

- `Mathlib`: `NonUnitalRing`, `Unitization ℤ R`, `PowerSeries ℝ`, `TensorProduct`, `Finsupp`, `PresentedGroup`, `SemidirectProduct`, `DihedralGroup`, `Equiv.Perm`, `ZMod`.
- `TauCeti`: `TauCeti.RingTheory.Jacobson.NonUnital` (`TauCeti.nonUnitalJacobson`).
- `PaperLib.Algebra.LeftBrace.*`: `LeftBrace`, `YangBaxter.CycleSet`, `YangBaxter.NondegenerateCycleSet`, `YangBaxter.CycleSet.Ret`, `YangBaxter.CycleSet.permGroup`, `YangBaxter.CycleSet.rumpFour`, `YangBaxter.Dihedral6LeftBrace`, `TrivialLeftBrace`, `TrivialRightBrace`.
- `PaperLib.Algebra.YangBaxter.*`: `SetTheoretic`, `Dual`, `JacobsonRadical`, `LinearCycleSet`, `RightBrace`, `RightBraceIdeal`, `SocleSeries`.

## Formalization Notes

Each note below records a compiled statement discrepancy in `arXiv:2106.05149v1` (`main.tex`) under the paper's standing assumptions, together with the compiling Lean counterexample and repaired theorem proved under standard Lean axioms inside `namespace Papers.arxiv_2106_05149`:

1. **Example 1.1.6 (`main.tex:143–145`, `arXiv:2106.05149v1`) — $\mathbb{N}$-valued strictly upper-triangular matrices form a semiring, not a ring**:
   - *Compiled claim*: Let $S$ be the finitely supported $\mathbb{N} \times \mathbb{N}$ matrices with entries in $\mathbb{N}$, and $R \subset S$ the strictly upper-triangular matrices; the text states *"Then $R$ is a ring"* and deduces an example of a nil, non-nilpotent ring.
   - *Note*: Under entrywise addition in $\mathbb{N}$, elements of $R$ lack additive inverses, so $R$ is only a non-unital semiring (`StrictUpperFinsuppNat`), not a ring. Replacing $\mathbb{N}$ by $\mathbb{Z}$ (or any nontrivial unital ring $A$) makes $R$ a nil, non-nilpotent non-unital ring.
   - *Lean counterexample & repair* ([RingTheory.lean](Papers/arxiv_2106_05149/RingTheory.lean)): `strictUpperE01Nat_no_add_inv` ($E_{0,1} \in \mathrm{StrictUpperFinsuppNat}$ has no additive inverse), `not_nonUnitalRing_strictUpperFinsuppNat`, and `isNil_strictUpperFinsupp`, `not_isNilpotentRing_strictUpperFinsupp`, `isNil_and_not_isNilpotentRing_strictUpperFinsupp_int` over any nontrivial unital ring $A$ (and specifically $\mathbb{Z}$).

2. **Lemma 2.2.6, eq. (2.11) (`main.tex:395`, `arXiv:2106.05149v1`) — sign in bracketed right-brace subtraction identity**:
   - *Compiled claim*: The bracketed right-brace counterpart of $a \circ (b - c) - a = a \circ b - a \circ c$ is printed as $(a - b) \circ c - c = a \circ c + b \circ c$.
   - *Note*: The right-hand side carries $+$ instead of $-$. On the trivial right brace $\mathbb{Z}$ (where $x \circ y = x + y$), $(0 - 1) \circ 0 - 0 = -1 \neq 1 = 0 \circ 0 + 1 \circ 0$.
   - *Lean counterexample & repair* ([BracesYBE.lean](Papers/arxiv_2106_05149/BracesYBE.lean)): `trivialRightBrace_int_sub_mul_add_ne`, `not_forall_rightBrace_sub_mul_add_typo`, and `rightBrace_sub_mul_sub` proving $(a - b) \circ c - c = a \circ c - b \circ c$ for every `RightBrace`.

3. **Definition 3.1.2 (`main.tex:480`, `arXiv:2106.05149v1`) — $(R_{21})^2 = \mathrm{id}$ vs. $R_{21} R = \mathrm{id}$ for unitarity**:
   - *Compiled claim*: A set-theoretic QYBE solution $(X, R)$ is defined to be *unitary* iff $(R_{21})^2 = \mathrm{id}$, where $R_{21} = p R p$ and $p(x, y) = (y, x)$.
   - *Note*: Because $p^2 = \mathrm{id}$, $(R_{21})^2 = p R^2 p = \mathrm{id}$ is equivalent to $R^2 = \mathrm{id}$ (`isLiteralR21SqId_iff_involutive`), whereas Proposition 3.1.3 and Lemma 3.1.4 require $(pR)^2 = R_{21} R = \mathrm{id}$ (`YangBaxter.IsUnitary R`). Both directions between $(R_{21})^2 = \mathrm{id}$ and $R_{21} R = \mathrm{id}$ fail on finite non-degenerate QYBE solutions.
   - *Lean counterexamples & repair* ([QuantumYBECycleSets.lean](Papers/arxiv_2106_05149/QuantumYBECycleSets.lean)): `zmod3_toQYBE_unitary_not_literalR21SqId`, `zmod2_shift_literalR21SqId_not_involutive_swap_comp`, `isUnitary_iff_map21_comp`, and `isUnitary_iff_involutive_swap_comp`.

4. **Corollary 3.2.3 (`main.tex:641–643`, `arXiv:2106.05149v1`) — right non-degeneracy needed for eq. (3.5)**:
   - *Compiled claim*: If $R(x, y) = (x^y, {}^x y)$ satisfies $R_{21} R = \mathrm{id}$ and $x \mapsto x^y$ is bijective, then any single one of (3.3), (3.4), or (3.5) suffices for $(X, R)$ to be a left non-degenerate unitary QYBE solution.
   - *Note*: Showing (3.5) implies (3.6) cancels left multiplication $z \mapsto {}^x z$, which requires right non-degeneracy and fails under left non-degeneracy alone.
   - *Lean counterexample & repairs* ([QuantumYBECycleSets.lean](Papers/arxiv_2106_05149/QuantumYBECycleSets.lean)): `exists_unitary_leftNondeg_eq3_not_qybe`, `qybe_of_unitary_leftNondeg_eq1`, `qybe_of_unitary_leftNondeg_finite_eq2`, and `qybe_of_unitary_nondeg_of_one_eq`.

5. **Lemma 3.2.4 (`main.tex:647–655`, `arXiv:2106.05149v1`) — missing non-degeneracy hypothesis for involutive single-equation YBE**:
   - *Compiled claim*: If $r(x, y) = (\lambda_x(y), \tau_y(x))$ is an involution ($r^2 = \mathrm{id}$), then only one of the three braid-YBE coordinate equations needs to hold for $(X, r)$ to solve the YBE.
   - *Note*: The statement omits non-degeneracy of $r$; without bijectivity of $\lambda_x$ and $\tau_y$, an involution on `Bool` can satisfy the middle coordinate equation while failing the braid YBE.
   - *Lean counterexample & repairs* ([QuantumYBECycleSets.lean](Papers/arxiv_2106_05149/QuantumYBECycleSets.lean)): `exists_involutive_middleEq_not_ybe`, `ybe_of_involutive_nondeg_of_one_eq`, `ybe_of_involutive_bijective_right_eq1`, and `ybe_of_involutive_bijective_left_eq3`.

6. **Section 3.3 Remark (`main.tex:741–742`, `arXiv:2106.05149v1`) — $\langle \lambda_x \rangle$ vs. $\langle \tau_x \rangle$ for involutive non-degenerate YBE solutions**:
   - *Compiled claim*: For a non-degenerate involutive solution $r(x, y) = (\lambda_x(y), \tau_y(x))$ of the braid YBE, the remark states that the subgroup generated by the $\lambda_x$'s is the same as the subgroup generated by the $\tau_x$'s.
   - *Note*: When $r = pR$ comes from a QYBE solution via Rump's cycle-set bijection, $\tau_x = \sigma_x^{-1}$, so $\langle \sigma_x^{-1} \rangle = \langle \sigma_x \rangle$ (`closure_range_sigma_inv_eq_permGroup`). For a general involutive non-degenerate braid-YBE solution, $\tau_x(y) = \lambda_{\lambda_y(x)}^{-1}(y)$ need not lie in $\langle \lambda_x \rangle$.
   - *Lean counterexample & comparison* ([CycleGroupsLinear.lean](Papers/arxiv_2106_05149/CycleGroupsLinear.lean)): `not_forall_closure_range_leftPerm_eq_closure_range_rightPerm` on `fin4CounterCS`, alongside `closure_range_leftPerm_eq_permGroup` and `closure_range_sigma_inv_eq_permGroup`.

7. **Proposition 3.5.1 (`main.tex:1100–1104`, `arXiv:2106.05149v1`) — bracketed left/right brace ring-multiplication conditions**:
   - *Compiled claim*: States simultaneously for a left [right] brace $(A, +, \circ)$ with $a \circ b = a + b + ab$ that $x \mapsto xa + x$ [$x \mapsto ax + x$] is bijective and satisfies eqs. (3.25)–(3.26): $(a+b)c = ac + bc$ $[a(b+c) = ab + ac]$ and $a(b+c+bc) = ab + ac + (ab)c$.
   - *Note*: The unbracketed bijection and associativity equations belong to *right* braces rather than *left* braces, the left/right bijection conditions $x \mapsto xa + x$ and $x \mapsto ax + x$ are swapped, and the bracketed left-brace part omits the left-brace associativity equation $(a+b+ab)c = ac + bc + a(bc)$.
   - *Lean counterexamples & repairs* ([RightBracesSocle.lean](Papers/arxiv_2106_05149/RightBracesSocle.lean)): `not_forall_leftBrace_ringMul_prop_3_5_1_literal` on `YangBaxter.Dihedral6LeftBrace`, `not_forall_rightBrace_ringMul_prop_3_5_1_bracketed` on `YangBaxter.Dihedral6LeftBraceᵐᵒᵖ`, `isRightBrace_circle_iff_paper`, and `isLeftBrace_circle_iff_paper`.

8. **Theorem 5.2.5, eq. (5.4) (`main.tex:1573`, `arXiv:2106.05149v1`) — literal congruence $x + 2\psi_1(y) \equiv y + 2\psi_1(x) \pmod{p^k}$ is unsatisfiable**:
   - *Compiled claim*: Theorem 5.2.5 assumes eq. (5.4), $x + 2\psi_1(y) \equiv y + 2\psi_1(x) \pmod{p^k}$ for all $x, y \in \{0, \dots, p^k - 1\}$, in constructing an indecomposable cycle set with $\sigma_x = \varphi^{\psi_1(x)}$.
   - *Note*: Since $\psi_1$ depends only on its argument modulo $p^{j_1}$, taking $x = p^{j_1}$ and $y = 0$ gives $\psi_1(x) = \psi_1(0)$, collapsing (5.4) to $p^{j_1} \equiv 0 \pmod{p^k}$, contradicting $j_1 < k$. In the proof (line 1580), $\sigma_{\sigma_x(y)} \sigma_x$ has exponent $\psi_1(y + \psi_1(x)) + \psi_1(x)$; the sharp cycle-set compatibility condition is $\psi_1(y + \psi_1(x)) + \psi_1(x) \equiv \psi_1(x + \psi_1(y)) + \psi_1(y) \pmod{p^k}$.
   - *Lean counterexample & repair* ([PrimePowerConstruction.lean](Papers/arxiv_2106_05149/PrimePowerConstruction.lean)): `not_literal_eq_5_4`, `not_exists_literal_eq_5_4`, `PrimePowerTower.IsCompatible`, `cpr_theorem_5_2_5_repaired`, `iterRet_cpr_equiv_bar`, and `natCard_iterRet_cpr`.

9. **Example 5.2.6 (`main.tex:1616–1636`, `arXiv:2106.05149v1`) — existence of an indecomposable cycle set of cardinality 4 and multipermutational level 2**:
   - *Compiled claim*: Checking both candidate maps $f_1, f_1' : \mathbb{Z}/2\mathbb{Z} \to \{0, 1\}$ against literal eq. (5.4) yields arithmetic failures ($6 \not\equiv 3 \pmod 4$ and $2 \not\equiv 7 \pmod 4$), and Example 5.2.6 concludes *"Thus there is no indecomposible cycle set of cardinality 4 and multipermutation level 2."*
   - *Note*: Under the repaired condition `PrimePowerTower.IsCompatible`, $f_1(x) = x \bmod 2$ satisfies compatibility at $(p, k, n) = (2, 2, 2)$ (and for every prime $p$ via `primePowerExampleTower p hp`), producing Rump's classical 4-element indecomposable cycle set `YangBaxter.CycleSet.rumpFour` of multipermutational level 2.
   - *Lean counterexample & concrete family* ([PrimePowerConstruction.lean](Papers/arxiv_2106_05149/PrimePowerConstruction.lean)): `example_5_2_6_literal_checks`, `cprPrimeTwoEquivRumpFour`, `exists_indecomposable_card_four_multipermutational_level_two`, `primePowerExampleTower_isCompatible`, and `primePowerExample_spec`.

## Verification

All checks run under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2106_05149
```
