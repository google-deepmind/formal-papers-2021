# Twist Structures and Nelson Conuclei (`arXiv:2107.14198v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Twist structures and Nelson conuclei* by Manuela Busaniche, Nikolaos
Galatos, and Miguel Andrés Marcos (`arXiv:2107.14198v1`). All definitions, intermediate lemmas,
theorems, finite models, counterexamples, and categorical adjunctions/equivalences across Sections
1–5 are formalized in `namespace Papers.arxiv_2107_14198` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero assumed conjectures.

## Formalization Notes

The notes below record statement discrepancies observed while formalizing Manuela Busaniche, Nikolaos
Galatos, and Miguel Andrés Marcos, *Twist structures and Nelson conuclei* (`arXiv:2107.14198v1`,
https://arxiv.org/abs/2107.14198), together with the corresponding formalized repairs and
machine-checked counterexamples in Lean 4 under standard Lean axioms.

---

### 1. Lemma 10 (Section 2.3, Natural-Conucleus Lemma; `arXiv:2107.14198v1`)

- **Compiled source text**: In Lemma 10 (Section 2.3, `main.tex:848`) and the last line of its
  display proof (`main.tex:863`), item (2) is printed with a repeated first summand on the
  right-hand side:
  $$\mathbf{n}_{\mathrm{Tw}}((a, b) \vee (c, d)) = \mathbf{n}_{\mathrm{Tw}}(a, b) \vee \mathbf{n}_{\mathrm{Tw}}(a, b).$$
- **Discrepancy and repair**: As the immediately preceding step of the proof (`main.tex:862`)
  computes $(a \vee c, (a \backslash \imath) \wedge (c \backslash \imath)) =
  (a, a \backslash \imath) \vee (c, c \backslash \imath)$, the intended identity is join
  preservation `(T1)`:
  $$\mathbf{n}_{\mathrm{Tw}}((a, b) \vee (c, d)) = \mathbf{n}_{\mathrm{Tw}}(a, b) \vee \mathbf{n}_{\mathrm{Tw}}(c, d).$$
- **Lean formalization and counterexample**:
  - Amended theorem: `Papers.arxiv_2107_14198.twistConucleus_sup` in
    `Papers/arxiv_2107_14198/MotivatingTwist.lean`.
  - Counterexample to the literal printed equation:
    `Papers.arxiv_2107_14198.not_forall_twistConucleus_sup_eq_self` in
    `Papers/arxiv_2107_14198/MotivatingTwist.lean` shows on $\mathbf{Tw}(\mathbf{2}, 0)$ (with
    cyclic element $\imath = 0 \in \mathbf{2}$) that for $x = (0, 1)$ and $y = (1, 0)$,
    $\mathbf{n}_{\mathrm{Tw}}(x \vee y) = (1, 0) \ne (0, 1) = \mathbf{n}_{\mathrm{Tw}}(x) \vee
    \mathbf{n}_{\mathrm{Tw}}(x)$.

---

### 2. Theorem 23 and Theorem 24 (Section 3.3, Rasiowa-Type Algebras and Converse Embedding Theorem; `arXiv:2107.14198v1`)

- **Compiled source text**: Section 3.3 defines a Rasiowa-type algebra
  $\overline{\mathbf{A}} = (A, \vee, \wedge, \cdot, \mathbin{\searrow}, \mathbin{\swarrow}, {\sim}, e)$
  by axioms `(R1)`–`(R6)` (`main.tex:1731-1739`), where `(R3)` requires that the induced
  equivalence relation $\theta$ be a congruence and that the quotient $\overline{\mathbf{A}} / \theta$
  be a residuated lattice with identity $[e]$ (enforcing $e \cdot x \mathrel{\theta} x
  \mathrel{\theta} x \cdot e$, without requiring ${\sim}(e \cdot x) \mathrel{\theta} {\sim}x$ or
  ${\sim}(x \cdot e) \mathrel{\theta} {\sim}x$). Theorem 24 (`main.tex:1750-1756`) states that
  $(A, \vee, \wedge, \cdot, \backslash, /, {\sim}, e)$ is an involutive residuated lattice with
  identity $e$, and its proof (`main.tex:1770`) writes $[\sim x] = [\sim (e \cdot x)]$, tacitly
  using $e \cdot x = x$ (and $x \cdot e = x$) in $\overline{\mathbf{A}}$ itself.
- **Discrepancy and repair**: Axioms `(R1)`–`(R6)` alone do not entail $e \cdot x = x$ or
  $x \cdot e = x$ on $A$. Adding explicit two-sided multiplicative unitality $e \cdot x = x$ and
  $x \cdot e = x$ (which holds in every Nelson conucleus algebra, as verified in Theorem 23) yields
  the intended involutive residuated lattice structure and mutual term equivalence with
  $\mathcal{NCA}$.
- **Lean formalization and counterexample**:
  - Literal `(R1)`–`(R6)` class and quotient: `Papers.arxiv_2107_14198.RawRasiowaAlgebra` and
    `Papers.arxiv_2107_14198.RawRasiowaQuot` in `Papers/arxiv_2107_14198/Rasiowa.lean`.
  - Counterexample to unitality under `(R1)`–`(R6)` alone:
    `Papers.arxiv_2107_14198.fullTwistTwoRawRasiowa`,
    `Papers.arxiv_2107_14198.fullTwistTwoRawRasiowa_one_mul_counterexample`, and
    `Papers.arxiv_2107_14198.not_monoid_of_rawRasiowaAlgebra` in
    `Papers/arxiv_2107_14198/Rasiowa.lean` equip the four-element full twist lattice
    $\mathbf{Tw}(\mathbf{2})$ with $e = (1, 0)$, ${\sim}(a, b) = (b, a)$, and
    $(a, b) \mathbin{\searrow} (c, d) = (c, d) \mathbin{\swarrow} (a, b) = (a \Rightarrow c, a \wedge d)$,
    satisfying all of `(R1)`–`(R6)` (with $\overline{\mathbf{A}} / \theta \cong \mathbf{2}$) while
    $(1, 0) \cdot (1, 1) = (1, 0) \ne (1, 1)$.
  - Repaired unital Rasiowa-type algebra and mutual term equivalence with $\mathcal{NCA}$:
    `Papers.arxiv_2107_14198.RasiowaAlgebra`,
    `Papers.arxiv_2107_14198.NelsonConucleusAlgebra.toRasiowaAlgebra`,
    `Papers.arxiv_2107_14198.RasiowaAlgebra.toNelsonConucleusAlgebra`,
    `Papers.arxiv_2107_14198.rasiowaEmbed`, and
    `Papers.arxiv_2107_14198.rasiowaAlgebraEquivNelsonConucleusAlgebra` in
    `Papers/arxiv_2107_14198/Rasiowa.lean`.

---

### 3. Lemma 42 (Section 5.2, Filter Characterization Lemma; `arXiv:2107.14198v1`)

- **Compiled source text**: Immediately after rewriting the filter set in terms of $\bot$ as
  $F_A = \{\mathbf{n}(\mathbf{n}(\mathbf{n}(x) \to \bot) \to {\sim}x) : x \in A\}$
  (`main.tex:2200-2202`), Lemma 42 (`main.tex:2205-2206`) states that if an arbitrary
  $(\mathbf{A}, \mathbf{n}) \in \mathcal{NCA}$ has a lower bound $\bot$, then with the previous
  notation $F_A = \{\mathbf{n}({\sim}z) : \mathbf{n}(z) = 0,\, z \in A\}$ (where
  $0 = \mathbf{n}(\bot)$). In the proof (`main.tex:2209`), the reverse inclusion writes
  $\mathbf{n}({\sim}z) = \mathbf{n}(z) \oplus \mathbf{n}({\sim}z) \in F_A$, treating $0$ as a left
  identity for $\oplus$ on $A_{\mathbf{n}}$ (equivalently assuming $\mathbf{n}(\bot \to \bot) = 1$,
  i.e., integrality of the conucleus image $A_{\mathbf{n}}$).
- **Discrepancy and repair**: In an arbitrary lower-bounded $(\mathbf{A}, \mathbf{n}) \in
  \mathcal{NCA}$, the top element $\top = \bot \backslash \bot$ need not satisfy
  $\mathbf{n}(\top) = 1$; when $\mathbf{n}(\top) > 1$, evaluating the $\bot$-formula at $\mathbf{n}(z)
  = \bot$ gives $\mathbf{n}(\mathbf{n}(\top) \backslash {\sim}z)$ rather than $\mathbf{n}({\sim}z)$.
  Equality holds whenever $A_{\mathbf{n}}$ is integral ($\mathbf{n}(\bot \backslash \bot) = 1$), and
  in particular holds unconditionally for every $(\mathbf{A}, \mathbf{n}) \in \mathcal{INCA}$
  (where `(IT1)` at $x = 1$ forces $\mathbf{n}(\bot \backslash \bot) = 1$).
- **Lean formalization and counterexample**:
  - Unconditional forward inclusion and repaired integrality equality on lower-bounded
    $\mathcal{NCA}$: `Papers.arxiv_2107_14198.botFilterFormulaSet_subset_zeroConucleusInvSet` and
    `Papers.arxiv_2107_14198.botFilterFormulaSet_eq_zeroConucleusInvSet_of_isIntegral_image` in
    `Papers/arxiv_2107_14198/InvolutiveImage.lean`.
  - Unconditional theorem on $\mathcal{INCA}$ (used in the Section 5.2 representation theorem):
    `Papers.arxiv_2107_14198.incaFilterSet_eq` in
    `Papers/arxiv_2107_14198/InvolutiveImage.lean`.
  - Counterexample on a lower-bounded non-integral-image $\mathcal{NCA}$:
    `Papers.arxiv_2107_14198.not_botFilterFormulaSet_eq_zeroConucleusInvSet_sugihara` in
    `Papers/arxiv_2107_14198/InvolutiveImage.lean` shows that on the six-element bounded Nelson
    conucleus algebra $\mathbf{Tw}(\mathbf{S}_3, e)$ over the three-element Sugihara monoid
    $\mathbf{S}_3 = \{0 < e < \top\}$, the element $z_0 = (0, e)$ satisfies
    $\mathbf{n}_{\mathrm{Tw}}(z_0) = \bot$ while $\mathbf{n}_{\mathrm{Tw}}({\sim}z_0) = (e, e)$
    does not belong to $\{\mathbf{n}_{\mathrm{Tw}}(\mathbf{n}_{\mathrm{Tw}}(
    \mathbf{n}_{\mathrm{Tw}}(x) \backslash \bot) \backslash {\sim}x): x \in
    \mathrm{Tw}(\mathbf{S}_3, e)\}$.

## Source & Attribution

- **Title**: *Twist structures and Nelson conuclei*
- **Author(s)**: Manuela Busaniche, Nikolaos Galatos, Miguel Andrés Marcos
- **Copyright**: Copyright © 2021 Manuela Busaniche, Nikolaos Galatos, Miguel Andrés Marcos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.14198 (`arXiv:2107.14198v1`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers Sections 1–5 and Figures 1–4 of `arXiv:2107.14198v1` under standard Lean
axioms, building on shared residuated-semigroup, weak/unital conucleus, involutive residuated
lattice, and full/localized twist carriers in `PaperLib.Order.Lattice.ResiduatedTwist.{Basic,Involutive,Twist}`
together with `GeneralizedHeytingAlgebra`, `Order.PFilter`, and `CategoryTheory.{Adjunction,Equivalence}`
from `Mathlib`:

1. **Preliminaries & Twist Structures (Sections 1–2; `FiniteModels.lean`, `MotivatingTwist.lean`)**:
   - Interdefinability of divisions/multiplication with involution and De Morgan laws
     (`involution_properties`), and weak-conucleus absorption laws `(C6)`–`(C7)`
     (`weakConucleus_inf_and_div`).
   - Realization of localized twist structures $\mathbf{Tw}(L, \imath)$ via the double-division
     conucleus at the positive idempotent $(1, \imath) \in \mathbf{Tw}(L)$
     (`unitPair_positiveIdempotent_and_fixed_iff`, `Order.Twist.equivDoubleDivImage`), downset and
     maximal-locus decomposition $M_\imath$ (`twist_downset_and_maximal`), and finite twist
     cardinalities over $\mathbf{2}$, $\mathbf{\L}_3$, $\mathbf{G}_3$, and $\mathbf{S}_3$
     (`card_twist_twoRL`, `card_twist_wajsbergThree`, `card_twist_godelThree`,
     `card_twist_sugiharaThree`).
   - Varieties of Kalman, Nelson, and paraconsistent Nelson (`NPc`) residuated lattices and their
     twist models (`KalmanResiduatedLattice`, `NelsonResiduatedLattice`, `NPcLattice`), and the
     natural twist conucleus $\mathbf{n}_{\mathrm{Tw}}(a, b) = (a, (\imath / a) \sqcap
     (a \backslash \imath))$ (`twistConucleus`, `isWeakUnitalConucleus_twistConucleus`).
2. **Nelson Conucleus Algebras, Twist Adjunction & Rasiowa Presentation (Section 3; `Defs.lean`, `Representation.lean`, `Rasiowa.lean`)**:
   - Nelson conuclei (`IsNelsonConucleus`), equivalence of `(T3)` with `(T4)` and the four
     involutive division identities `(T5)` (`isNelsonConucleus_iff_mul_eq`,
     `mul_eq_conucleus_sup_iff_ldiv`), cyclicity of $\mathbf{n}({\sim}1)$ in $A_{\mathbf{n}}$
     (`isCyclicElement_conucleus_inv_one`), the order/injectivity quasiequation
     (`IsNelsonConucleus.eq_of_map_eq_and_map_inv_eq`), and the variety $\mathcal{NCA}$
     (`NelsonConucleusAlgebra`, `twistNelsonConucleusAlgebra`).
   - Categories $\mathcal{RL}_{\mathrm{cy}}$ (`CyclicRLObj`) and $\mathcal{NCA}$ (`NCAObj`),
     functors $\mathbf{T}$ (`twistFunctor`) and $\mathbf{R}$ (`conucleusFunctor`), natural
     isomorphism $\psi^{-1} : \mathbf{R}\mathbf{T} \cong \mathbf{1}$ (`conucleusTwistNatIso`),
     twist-product representation $\mathbf{A} \cong \phi_{\mathbf{A}}[A]$ (`TwistProduct`,
     `ncaEquivTwistProduct`), non-surjectivity on $\mathrm{Tw}(\mathbf{G}_3, 0) \setminus
     \{(0, 0)\}$ (`not_surjective_ncaPhi_godelSubTwistProduct`), and the adjunction
     $\mathbf{R} \dashv \mathbf{T}$ (`conucleusTwistAdjunction`, `not_isIso_phiNatTrans`).
   - Weak-division preorder $\preceq$, congruence $\theta$, quotient isomorphism
     $\overline{\mathbf{A}} / \theta \cong \mathbf{A}_{\mathbf{n}}$ (`quotientThetaEquivImage`),
     implicational characterization of $\preceq$ (`nelsonPreorder_iff_imp`), and mutual term
     equivalence between unital `RasiowaAlgebra` and `NelsonConucleusAlgebra`
     (`rasiowaAlgebraEquivNelsonConucleusAlgebra`).
3. **Term-Definable Conuclei & Nelson-Type Varieties (Section 4; `TermDefinable.lean`)**:
   - Non-term-definability of $\mathbf{n}_{\mathrm{Tw}}$ on $\mathbf{Tw}(\mathbf{\L}_3, 0)$ in the
     involutive residuated lattice signature via the 5-element subalgebra
     $\mathrm{Tw}(\mathbf{\L}_3, 0) \setminus \{(a, a)\}$ (`WajsbergChain`, `IRLTerm`,
     `not_exists_irlTerm_twistConucleus_wajsbergThree`).
   - Universal bound $(x \sqcap 1)^2 \le \mathbf{n}(x)$, integral-image cases $\mathbf{n}(x) =
     x \sqcap 1$ and $\mathbf{n}(x) = (x \sqcap 1)^2$ (`integral_conucleus_cases`), $3$-potency
     $x^3 = x^2$ (`pow_three_eq_sq_of_conucleus_sq`), and characterization of Kalman residuated
     lattices.
   - Variety $\mathcal{NT}$ (`NelsonTypeAlgebra`), bijection with idempotent integral-image
     $\mathcal{NCA}$ (`nelsonTypeAlgebraEquivIdempotentIntegralNCA`), mutual term equivalences with
     `NelsonResiduatedLattice` (deriving lattice distributivity) and `NPcLattice`, the separating
     model $\mathbf{Tw}(\mathbf{G}_3, a)$ (`twistGodelMidNelsonTypeAlgebra`), and Birkhoff
     subdirect representation of $\mathcal{NT}_0$ into integral and odd factors (`NT0Algebra`,
     `nt0Algebra_subdirect_representation`, `irlTerm_eq_in_nt0_iff_integral_and_odd`).
4. **Sendlewski-Style Representations & Categorical Equivalences (Section 5; `Sendlewski.lean`, `InvolutiveImage.lean`)**:
   - Boolean filters on Brouwerian algebras (`IsBooleanFilter`, `BooleanFilter`), Sendlewski
     twist-products $\mathbf{Tw}(H, \imath, F)$ (`sendlewskiTwistProduct`), canonical Boolean
     filter $F_A$ (`ntBooleanFilter`), isomorphism $\mathbf{A} \cong
     \mathbf{Tw}(\mathbf{H}_{\mathbf{A}}, \imath, F_A)$ (`ntEquivSendlewskiTwist`), and categorical
     equivalence $\mathcal{NT} \simeq \mathcal{BF}_{\mathrm{cy}}$ (`ntCyclicBFEquivalence`).
   - Dual-addition filter twist-products (`dualAddTwistProduct`, `integralDualAddTwistProduct`,
     `mem_pfilter_iff_exists_dualAddTwist`), involutive-image Nelson conucleus algebras
     $\mathcal{INCA}$ (`InvolutiveImageNCA`), filter formula $F_A = \{\mathbf{n}({\sim}z):
     \mathbf{n}(z) = \bot\}$ (`incaFilterSet_eq`), representation $\mathbf{A} \cong
     \mathbf{Tw}(\mathbf{L}_A, \imath, F_A)$ (`incaEquivDualAddTwist`), categorical equivalence
     (`incaCyclicIFEquivalence`), and $\mathbf{Tw}(\mathbf{\L}_3, 0) \in \mathcal{INCA}$ as a
     non-term-definable model (`exists_inca_conucleus_not_irlTerm_definable`).

## Module Layout

| File | Paper section(s) | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2107_14198/FiniteModels.lean` | Figures 1–4 | Finite residuated lattices $\mathbf{2}$, $\mathbf{\L}_3$, $\mathbf{G}_3$, $\mathbf{S}_3$ |
| `Papers/arxiv_2107_14198/MotivatingTwist.lean` | Sections 1–2 | Twist localization, Kalman/Nelson/`NPc` varieties, natural conucleus $\mathbf{n}_{\mathrm{Tw}}$ |
| `Papers/arxiv_2107_14198/Defs.lean` | Section 3.1 | `IsNelsonConucleus`, `(T4)`/`(T5)`, quasiequation, `NelsonConucleusAlgebra` |
| `Papers/arxiv_2107_14198/Representation.lean` | Section 3.2 | Twist-product representation and adjunction $\mathbf{R} \dashv \mathbf{T}$ |
| `Papers/arxiv_2107_14198/Rasiowa.lean` | Section 3.3 | Preorder $\preceq$, congruence $\theta$, `RawRasiowaAlgebra`, `RasiowaAlgebra` |
| `Papers/arxiv_2107_14198/TermDefinable.lean` | Section 4 | Non-term-definability on $\mathbf{Tw}(\mathbf{\L}_3, 0)$, $\mathcal{NT}$, $\mathcal{NT}_0$ |
| `Papers/arxiv_2107_14198/Sendlewski.lean` | Section 5.1 | Boolean filters, Sendlewski twist-products, $\mathcal{NT} \simeq \mathcal{BF}_{\mathrm{cy}}$ |
| `Papers/arxiv_2107_14198/InvolutiveImage.lean` | Section 5.2 | Variety $\mathcal{INCA}$, filter characterization, categorical equivalence |
