# Product and Complex Structures on $3$-Bihom-Lie Algebras (`arXiv:2101.01113v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Juan Li, Ying Hou, and Liangyun Chen, *Product and complex structures on 3-Bihom-Lie algebras* (`arXiv:2101.01113v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the statement adjustments, explicit local hypotheses, and formal counterexamples proved in `Papers/arxiv_2101_01113/` under standard Lean axioms for Juan Li, Ying Hou, and Liangyun Chen, *Product and complex structures on 3-Bihom-Lie algebras* (`arXiv:2101.01113v1`, `main.tex`).

### 1. Omitted Surjectivity of $\alpha$ and $\beta$ in Corollary 3.18 (`arXiv:2101.01113v1`, `main.tex`, lines 384–386)

- **Source statement**: Corollary 3.18 states without hypotheses on $\alpha$ and $\beta$: *"A strict product structure on a $3$-Bihom-Lie algebra is a perfect product structure."* (By comparison, the analogous statement for complex structures in Corollary 4.21 at `main.tex` lines 874–877 assumes that $\alpha$ and $\beta$ are surjective.)
- **Counterexample**: Over any field $K$ with $\mathrm{char}(K) \neq 2$, equip $V = K^2$ with $\alpha = \beta = 0$ and the trilinear bracket defined on the standard basis $\{e_0, e_1\}$ by $[e_0, e_1, e_0] = e_0$ and $0$ on all other basis triples (`cor318Algebra` in `Papers/arxiv_2101_01113/ProductExamples.lean`). Since $\alpha = \beta = 0$, all $3$-Bihom-Lie identities hold. The diagonal involution $E = \mathrm{diag}(1, -1)$ (`cor318E`) satisfies $E[x, y, z] = [E x, y, z]$ (`cor318E_isStrictProductStructure`), whereas
  $$E[e_0, e_1, e_0] = e_0 \neq -e_0 = [E e_0, E e_1, E e_0],$$
  so $E$ is not a perfect product structure (`cor318E_not_isPerfectProductStructure`).
- **Adjusted statement**: `Bihom3LieAlgebra.IsStrictProductStructure.isPerfectProductStructure` in `Papers/arxiv_2101_01113/SpecialProductStructures.lean` includes `Function.Surjective L.alpha` and `Function.Surjective L.beta`.

### 2. Strictness of $E_3$ in Example 3.19 (`arXiv:2101.01113v1`, `main.tex`, lines 417–424)

- **Source statement**: Example 3.19 defines a $3$-dimensional $3$-Bihom-Lie algebra on $\{e_1, e_2, e_3\}$ with $[e_1, e_2, e_3] = [e_1, e_3, e_2] = [e_2, e_3, e_1] = e_2$, $[e_2, e_1, e_3] = [e_3, e_1, e_2] = [e_3, e_2, e_1] = -e_2$, $\alpha = \mathrm{Id}$, and $\beta = \mathrm{diag}(-1, 1, -1)$, and states that $E_3 = \mathrm{diag}(1, 1, -1)$ *"is a strong abelian product structure and a strict product structure."*
- **Counterexample**: Evaluating on $(e_3, e_1, e_2)$ (indexed $(e_2, e_0, e_1)$ on `Fin 3 → K`) gives
  $$E_3[e_3, e_1, e_2] = E_3(-e_2) = -e_2, \qquad [E_3 e_3, e_1, e_2] = [-e_3, e_1, e_2] = e_2.$$
  Over any field $K$ with $\mathrm{char}(K) \neq 2$, $-e_2 \neq e_2$, so $E_3$ does not satisfy $E_3[x, y, z] = [E_3 x, y, z]$.
- **Formalization**: `Papers/arxiv_2101_01113/ProductExamples.lean` proves that $E_3$ is a strong abelian product structure (`ex319E3_isStrongAbelianProductStructure`) and is not a strict product structure (`ex319E3_not_isStrictProductStructure`).

### 3. Untwisted Bracket in Example 3.20 (`arXiv:2101.01113v1`, `main.tex`, lines 427–452)

- **Source statement**: Example 3.20 starts from the $4$-dimensional $3$-Lie algebra on $\{e_1, e_2, e_3, e_4\}$ with $[e_1, e_2, e_3] = e_4$, $[e_2, e_3, e_4] = e_1$, $[e_1, e_3, e_4] = e_2$, $[e_1, e_2, e_4] = e_3$, sets $\alpha = \mathrm{diag}(-1, 1, 1, -1)$ and $\beta = \mathrm{diag}(-1, -1, 1, 1)$, and states *"Then $(L, [\cdot, \cdot, \cdot], \alpha, \beta)$ is a $3$-Bihom-Lie algebra."*
- **Counterexample**: Pairing the untwisted $3$-Lie bracket $[\cdot, \cdot, \cdot]$ directly with $(\alpha, \beta)$ does not satisfy right Bihom-skewsymmetry at $(e_1, e_2, e_3)$ when $\mathrm{char}(K) \neq 2$:
  $$[\beta(e_1), \beta(e_2), \alpha(e_3)] = [-e_1, -e_2, e_3] = e_4 \neq -e_4 = -[-e_1, e_3, e_2] = -[\beta(e_1), \beta(e_3), \alpha(e_2)],$$
  formalized as `ex320Untwisted_not_isBihom3LieBracket` in `Papers/arxiv_2101_01113/ProductExamples.lean`.
- **Adjusted construction**: Applying the Yau twist $[x, y, z]_{\alpha, \beta} = [\alpha(x), \alpha(y), \beta(z)]$ (`IsBihom3LieBracket.of_threeLie_yauTwist`, following the standard construction in Kitouni–Makhlouf–Silvestrov `arXiv:1812.00094` and Li–Chen, *Comm. Algebra* 48 (2020), 5374–5390, cited as `[9]` and `[10]` in `main.tex`) yields the $3$-Bihom-Lie algebra `ex320Algebra`, on which all three matrices $E_1, E_2, E_3$ are both perfect and abelian product structures (`ex320E1_isPerfectProductStructure`, `ex320E1_isAbelianProductStructure`, etc.). The product identities on the untwisted $3$-Lie algebra `ex320UntwistedAlgebra` are also proved alongside.

### 4. Scalar Multiples $\pm i\,\mathrm{Id}$ in Proposition 4.23 (`arXiv:2101.01113v1`, `main.tex`, lines 945–948)

- **Source statement**: Proposition 4.23 states for a complex $3$-Bihom-Lie algebra $L$: *"Then $E$ is a product structure on $L$ if and only if $J = i E$ is a complex structure on $L$."*
- **Counterexample**: Definition 3.1 requires $E \neq \pm \mathrm{Id}$ for an almost product structure, whereas Definition 4.1 places no exclusion $J \neq \pm i\,\mathrm{Id}$ on a $\mathbb{C}$-linear complex structure. On any nontrivial complex $3$-Bihom-Lie algebra $L$, $J = i\,\mathrm{Id}$ satisfies $J^2 = -\mathrm{Id}$, commutes with $\alpha$ and $\beta$, and satisfies equation (7), so $J = i\,\mathrm{Id}$ is a complex structure while $E = -i J = \mathrm{Id}$ violates $E \neq \mathrm{Id}$ and is not a product structure.
- **Adjusted statement**: In `Papers/arxiv_2101_01113/ComplexProductStructures.lean`, the forward implication `IsProductStructure.isComplexStructure_I_smul` holds unconditionally, while the converse `IsComplexStructure.isProductStructure_neg_I_smul` and equivalence `isProductStructure_iff_isComplexStructure_I_smul` include $E \neq \pm \mathrm{Id}$ (equivalently $J \neq \pm i\,\mathrm{Id}$). The counterexample for $J = i\,\mathrm{Id}$ on nontrivial complex $3$-Bihom-Lie algebras is proved in `Papers/arxiv_2101_01113/ComplexExamples.lean`.

### 5. Explicit Non-Scalar Guard $E \neq \pm \mathrm{Id}$ in Remark 3.2 (`arXiv:2101.01113v1`, `main.tex`, lines 140–142)

- **Source statement**: Remark 3.2 states that if $E$ is a Nijenhuis operator on a $3$-Bihom-Lie algebra with $E^2 = \mathrm{Id}$, then $E$ is a product structure, omitting the condition $E \neq \pm \mathrm{Id}$ required by Definition 3.1.
- **Adjusted statement**: `Bihom3LieAlgebra.IsNijenhuisOp.isProductStructure` and `Bihom3LieAlgebra.isProductStructure_iff_isNijenhuisOp` in `Papers/arxiv_2101_01113/ProductStructures.lean` explicitly assume `E ≠ 1` and `E ≠ -1` (and generalize to any commutative ring $R$).

### 6. Nontrivial Summands and $\mathrm{char}(K) \neq 2$ in Theorem 3.3 and Corollaries 3.6, 3.9, 3.13, 3.17

- **Source statements**: Theorem 3.3 and Corollaries 3.6, 3.9, 3.13, and 3.17 characterize the existence of product structures (and strict, abelian, strong abelian, and perfect product structures) via a direct-sum decomposition $L = L_+ \oplus L_-$ into Bihom subalgebras, without explicitly stating that $L_+$ and $L_-$ are nontrivial or that $\mathrm{char}(K) \neq 2$.
- **Why needed**: Because Definition 3.1 requires $E \neq \pm \mathrm{Id}$, the $+1$- and $-1$-eigenspaces $L_+$ and $L_-$ must both be nonzero (`L₁ ≠ ⊥ ∧ L₂ ≠ ⊥`). Furthermore, the eigenspace decompositions and scalar cancellations in Section 3 (including Propositions 3.4, 3.7, 3.10 and Remark 3.11) require $\mathrm{char}(K) \neq 2$ (`[NeZero (2 : K)]`).
- **Adjusted statements**: `exists_productStructure_iff` and `exists_strictProductStructure_iff` in `Papers/arxiv_2101_01113/ProductStructures.lean`, and `exists_abelianProductStructure_iff`, `exists_strongAbelianProductStructure_iff`, and `exists_perfectProductStructure_iff` in `Papers/arxiv_2101_01113/SpecialProductStructures.lean`, explicitly assume `[NeZero (2 : K)]` and include `L₁ ≠ ⊥ ∧ L₂ ≠ ⊥`.

### 7. Nontriviality Guard in Theorem 4.26 (`arXiv:2101.01113v1`, `main.tex`, lines 982–986)

- **Source statement**: Theorem 4.26 characterizes the existence of a complex product structure $(J, E)$ via a complex structure $J$ and a direct-sum decomposition $L = L_+ \oplus L_-$ into Bihom subalgebras with $J(L_+) = L_-$.
- **Why needed**: On the zero algebra (or when one summand is trivial), the map $E(x + y) = x - y$ equals $\pm \mathrm{Id}$, violating Definition 3.1. Whenever $L$ is nontrivial, $L = L_+ \oplus L_-$ together with $J(L_+) = L_-$ implies $L_+ \neq 0$ and $L_- \neq 0$.
- **Adjusted statements**: In `Papers/arxiv_2101_01113/ComplexProductStructures.lean`, `exists_complexProductStructure_iff` includes `L₁ ≠ ⊥ ∧ L₂ ≠ ⊥` (with `[NeZero (2 : K)]`), and `exists_complexProductStructure_iff_of_nontrivial` states the equivalence without explicit summand-nontriviality clauses under `[Nontrivial V]`.

## Source & Attribution

- **Title**: *Product and complex structures on 3-Bihom-Lie algebras*
- **Author(s)**: Juan Li, Ying Hou, Liangyun Chen
- **Copyright**: Copyright © 2020 Juan Li, Ying Hou, Liangyun Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01113 (`arXiv:2101.01113v1`); arXiv math.RA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every definition, remark, theorem, proposition, corollary, and example in Sections 2, 3, and 4 of `arXiv:2101.01113v1` is formalized inside `namespace Papers.arxiv_2101_01113` and exported by `Papers/arxiv_2101_01113.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or megatheorems. All statement adjustments, explicit local guards (Remark 3.2, Theorem 3.3, Corollaries 3.6, 3.9, 3.13, 3.17, 3.18, Proposition 4.23, and Theorem 4.26), and formal counterexamples (Corollary 3.18, Example 3.19, Example 3.20, and Proposition 4.23) are documented in `## Formalization Notes`. In Definition 3.1 (`main.tex` line 135), the typographical left-hand side `E[x, y, x]` is formalized as `E[x, y, z]` matching the proofs throughout Section 3.

## Module Overview

- `Papers/arxiv_2101_01113/Basic.lean` — Section 2: $3$-Bihom-Lie algebras (`IsBihom3LieBracket`, `Bihom3LieAlgebra`), regular and abelian algebras, Bihom subalgebras (`BihomSubalgebra`) and ideals (`BihomIdeal`), morphisms (`Bihom3LieHom`), equivalences (`Bihom3LieEquiv`), Nijenhuis operators (`Bihom3LieAlgebra.IsNijenhuisOp`), and basis verification criteria (`IsBihom3LieBracket.of_basis`).
- `Papers/arxiv_2101_01113/ProductStructures.lean` — Section 3 (product and strict product structures): almost product, product, and strict product structures (`IsAlmostProductStructure`, `IsProductStructure`, `IsStrictProductStructure`), Nijenhuis characterization (Remark 3.2), and `+1`/`-1` eigenspace decompositions via `Module.End.eigenspace` (Theorem 3.3, Proposition 3.4, Corollary 3.6).
- `Papers/arxiv_2101_01113/SpecialProductStructures.lean` — Section 3 (special product structures): abelian, strong abelian, and perfect product structures (`IsAbelianProductStructure`, `IsStrongAbelianProductStructure`, `IsPerfectProductStructure`), mixed-bracket inclusions (Propositions 3.7, 3.10, 3.14; Remarks 3.11, 3.15), direct-sum characterizations (Corollaries 3.9, 3.13, 3.17), and strict-to-perfect implication under surjective twisting maps (Corollary 3.18).
- `Papers/arxiv_2101_01113/ProductExamples.lean` — Section 3 examples and counterexamples: Corollary 3.18 counterexample (`cor318Algebra`, `cor318E`), Example 3.19 (`ex319Algebra`, `ex319E1`, `ex319E2`, `ex319E3`), Yau's twist (`IsBihom3LieBracket.of_threeLie_yauTwist`), and Example 3.20 (`ex320UntwistedBracket`, `ex320Algebra`, `ex320E1`, `ex320E2`, `ex320E3`).
- `Papers/arxiv_2101_01113/Complexification.lean` — Section 4 complexification infrastructure: complexification `Bihom3LieAlgebra.complexify` on `ℂ ⊗[ℝ] V`, complex conjugation `conjEquiv`, real embedding and real/imaginary projections (`realEmbed`, `rePart`, `imPart`, `restrictToReal`), `WithComplexAction`, and `±i`-eigenspace isomorphisms `phiEquiv` and `psiEquiv`.
- `Papers/arxiv_2101_01113/ComplexStructures.lean` — Section 4 (complex and strict complex structures): almost complex, complex, and strict complex structures (`IsAlmostComplexStructure`, `IsComplexStructure`, `IsStrictComplexStructure`), Nijenhuis characterization (Remark 4.2), complexification decomposition `L_ℂ = Q ⊕ σ(Q)` (Theorem 4.5, Corollary 4.8), induced complex $3$-Bihom-Lie algebra `toComplexBihom3LieAlgebra`, deformed bracket `deformedBracket`, and Propositions 4.9–4.10.
- `Papers/arxiv_2101_01113/SpecialComplexStructures.lean` — Section 4 (special complex structures): abelian, strong abelian, and perfect complex structures (`IsAbelianComplexStructure`, `IsStrongAbelianComplexStructure`, `IsPerfectComplexStructure`; Propositions 4.11, 4.15, 4.18; Remark 4.13; Corollaries 4.14, 4.17, 4.20, 4.21).
- `Papers/arxiv_2101_01113/ComplexProductStructures.lean` — Section 4 (complex product structures and correspondence over $\mathbb{C}$): correspondence between product and complex structures on complex $3$-Bihom-Lie algebras (Proposition 4.23) and complex product structures (`IsComplexProductStructure`, Remark 4.25, Theorem 4.26).
- `Papers/arxiv_2101_01113/ComplexExamples.lean` — Section 4 examples and Proposition 4.23 counterexample: Example 4.22 (`ex422Algebra`, `ex422J1`–`ex422J5`), Example 4.27 (`ex427E1`–`ex427E3`, complex product pairs), and scalar-multiple counterexample for Proposition 4.23.
