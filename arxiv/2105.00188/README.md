# Lean 4 Formalization: *$\ell r$-Multisemigroups and Modal Convolution Algebras* (`arXiv:2105.00188v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *lr-Multisemigroups and Modal Convolution Algebras*
- **Author(s)**: Uli Fahrenberg, Christian Johansen (listed as Christian Johnsen in arXiv metadata), Georg Struth, Krzysztof Ziemiański
- **Copyright**: Copyright © 2021 Uli Fahrenberg, Christian Johansen, Georg Struth, Krzysztof Ziemiański (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.00188 (`arXiv:2105.00188v1`); arXiv cs.LO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory provides a `sorry`-free Lean 4 formalization of the entire mathematical content of *$\ell r$-Multisemigroups and Modal Convolution Algebras* (`chantale.tex`, `arXiv:2105.00188v1`), covering Sections 1–11 and Appendices A–C (Section 12 consists of concluding remarks).

All declarations live strictly in `namespace Papers.arxiv_2105_00188`, use canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture axioms. Statement-level discrepancies found in the source preprint are repaired in the corresponding modules (or refuted in the case of Example 9.4(1)'s non-locality claim), with explicit zero-`sorry` standard-Lean-axioms counterexamples in `Errata.lean` and documented below under [`## Formalization Notes`](#formalization-notes).

## Module Map

| Module | Sections / Source Scope | Summary |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2105_00188/Defs.lean) | Sec. 2–5, 7, Appendix A | Multimagmas, $\ell r$-multisemigroups, quantales, modal quantales, modal semirings |
| [`Carriers.lean`](Papers/arxiv_2105_00188/Carriers.lean) | Sec. 4, 6–7 | Carriers `PowQuantale X`, `Conv X Q`, `FinConv X S` and lattice/algebraic ops |
| [`ValueQuantales.lean`](Papers/arxiv_2105_00188/ValueQuantales.lean) | Sec. 4 (Example 4.8) | `BoolQuantale`, `LawvereQuantale`, `ProbUnitQuantale`, `lawvereEquivProbUnit`, min/max variants |
| [`LRMultisemigroup.lean`](Papers/arxiv_2105_00188/LRMultisemigroup.lean) | Sec. 2–3, Appendix A | Units, morphisms, `LROp`, locality/twisted laws, `Multimonoid ≃ LRMultisemigroup`, Schweizer–Sklar systems |
| [`RelationalMagma.lean`](Papers/arxiv_2105_00188/RelationalMagma.lean) | Appendix B (Lemma B.1) | Ternary relational magmas/monoids and categorical isomorphisms/equivalences |
| [`ModalQuantale.lean`](Papers/arxiv_2105_00188/ModalQuantale.lean) | Sec. 5, Appendix A | Opposition duality (`QuantaleOp`), domain frames `DomElem`, Boolean adjunction, antidomain |
| [`PowersetQuantale.lean`](Papers/arxiv_2105_00188/PowersetQuantale.lean) | Sec. 4, 6, Appendix C | Powerset quantale & modal powerset liftings, `WalkingArrow`/pair counterexamples, functional graphs |
| [`Convolution.lean`](Papers/arxiv_2105_00188/Convolution.lean) | Sec. 4, 7 | `Conv X Q` delta calculus, quantale & modal convolution lifting, `PowQuantale X ≃ Conv X BoolQuantale` |
| [`FinitaryConvolution.lean`](Papers/arxiv_2105_00188/FinitaryConvolution.lean) | Sec. 7, 11 | `BooleanModalSemiring`, `SupSemiring`, `FinConv X S` semiring/idempotent/modal-semiring liftings |
| [`Correspondences.lean`](Papers/arxiv_2105_00188/Correspondences.lean) | Sec. 8 | Triangle correspondences between `X`, `Conv X Q`, and `Q` |
| [`Interchange.lean`](Papers/arxiv_2105_00188/Interchange.lean) | Sec. 10 | Concurrent interchange $\ell r$-multisemigroups, weak interchange, Eckmann–Hilton laws, weak automorphisms |
| [`ModalAlgebra.lean`](Papers/arxiv_2105_00188/ModalAlgebra.lean) | Sec. 11 | Quantitative diamonds/boxes, conjugation, demodulation, Boolean dualities, liberal domain |
| [`CategoryAlgebraExamples.lean`](Papers/arxiv_2105_00188/CategoryAlgebraExamples.lean) | Sec. 2–4, 6, 9 | `SmallCatMorphism ≃ LocalPartialCat`, `MonoidCarrier`, `BrokenMon`, `ElgotMatrix` |
| [`AlgebraExamples.lean`](Papers/arxiv_2105_00188/AlgebraExamples.lean) | Sec. 2–4, 6–7, 9, 11 | `RelSubtype`, pair groupoid, $2 \times 2$ matrices, `ShuffleWord`, `Heaplet`, Kripke/probabilistic modalities |
| [`PosetPathExamples.lean`](Papers/arxiv_2105_00188/PosetPathExamples.lean) | Sec. 9 (traces, segments & intervals), 11 | `PathCat V`, `VertexTrace V`, `PairGroupoid V`, `PosetSegment α ≃ IncidenceAlgebra`, weighted-path diamond |
| [`ComplexExamples.lean`](Papers/arxiv_2105_00188/ComplexExamples.lean) | Sec. 9 (`Δ`-sets, lines 2310–2351) | `PresimplicialSet`, `TotalSimplex K`, `truncatedPresimplicial`, `CategoryNerve C` |
| [`SimplicialInterfaceExamples.lean`](Papers/arxiv_2105_00188/SimplicialInterfaceExamples.lean) | Sec. 9 (`Int(K)`, lines 2353–2382) | `SimplexWithInterface K`, `embedInt`, counterexamples, category-nerve interfaces |
| [`PomsetExamples.lean`](Papers/arxiv_2105_00188/PomsetExamples.lean) | Sec. 9 (pomsets, lines 2193–2232) | `DisjointFinsetPoset`, `Pomset`, `InterfacePomset` |
| [`CubicalExamples.lean`](Papers/arxiv_2105_00188/CubicalExamples.lean) | Sec. 9 (Precubical sets, lines 2384–2422) | `PrecubicalSet`, `iterFace`, `TotalCube X`, counterexamples, isomorphism with `ShuffleWord` |
| [`TopologicalPathExamples.lean`](Papers/arxiv_2105_00188/TopologicalPathExamples.lean) | Sec. 9 (Example 9.4(1)–(2)) | `contConcat`, `FormalContPath X`, locality despite non-associativity, `PathCatHomotopy X`, `PathTrace X` |
| [`MoorePathExamples.lean`](Papers/arxiv_2105_00188/MoorePathExamples.lean) | Sec. 9 (Example 9.4(3)), 11 | `TauCeti.MoorePath X` (`MoorePathOps` scoped instances), modal liftings, continuous-path modal formulas |
| [`Errata.lean`](Papers/arxiv_2105_00188/Errata.lean) | Sec. 5, 7–11 | Zero-`sorry` counterexamples for all statement-level discrepancies documented in this README |

## Source Correspondence

| TeX Section | Line Range (`chantale.tex`) | Lean Module(s) |
| :--- | :--- | :--- |
| Sec. 1 Introduction & Figure 1 | 132–410 (257–293) | Realized across `PowersetQuantale.lean`, `Convolution.lean`, `Correspondences.lean` |
| Sec. 2 Multisemigroups | 411–663 | `Defs.lean`, `LRMultisemigroup.lean`, `CategoryAlgebraExamples.lean`, `AlgebraExamples.lean`, `PosetPathExamples.lean` |
| Sec. 3 $\ell r$-Multisemigroups | 664–930 | `Defs.lean`, `LRMultisemigroup.lean`, `CategoryAlgebraExamples.lean`, `AlgebraExamples.lean` |
| Sec. 4 Convolution Quantales | 931–1170 | `Carriers.lean`, `ValueQuantales.lean`, `PowersetQuantale.lean`, `Convolution.lean`, `CategoryAlgebraExamples.lean` |
| Sec. 5 Modal Quantales | 1171–1333 | `Defs.lean`, `ModalQuantale.lean`, `Errata.lean` |
| Sec. 6 Modal Powerset Quantales | 1334–1583 | `PowersetQuantale.lean`, `CategoryAlgebraExamples.lean`, `AlgebraExamples.lean` |
| Sec. 7 Modal Convolution Quantales | 1584–1863 | `Convolution.lean`, `FinitaryConvolution.lean`, `AlgebraExamples.lean`, `Errata.lean` |
| Sec. 8 Correspondences | 1864–2108 | `Correspondences.lean`, `Errata.lean` |
| Sec. 9 Examples | 2109–2452 | `PosetPathExamples.lean`, `PomsetExamples.lean`, `TopologicalPathExamples.lean`, `MoorePathExamples.lean`, `ComplexExamples.lean`, `SimplicialInterfaceExamples.lean`, `CubicalExamples.lean`, `AlgebraExamples.lean`, `Errata.lean` |
| Sec. 10 Modal Concurrent Convolution Quantales | 2453–2635 (TikZ 2474–2496) | `Interchange.lean`, `Errata.lean` |
| Sec. 11 Quantitative Modal Algebras (Figure 2) | 2636–3062 (2818–2830) | `FinitaryConvolution.lean`, `ModalAlgebra.lean`, `AlgebraExamples.lean`, `PosetPathExamples.lean`, `MoorePathExamples.lean`, `Errata.lean` |
| Appendix A Glossary | 3113–3244 | `Defs.lean`, `LRMultisemigroup.lean`, `ModalQuantale.lean` |
| Appendix B Ternary Relations | 3245–3338 | `RelationalMagma.lean` |
| Appendix C Powerset Liftings | 3339–3412 | `PowersetQuantale.lean` |

## Canonical Upstream Carriers Reused

- **Hyperoperations (`PaperLib.Algebra.Hyperstructure.Defs`)**: `Hyperop.hopSet`, `Hyperop.hopLeft`, `Hyperop.hopRight`, `Hyperop.IsAssoc`, `Hyperop.IsComm`, `Hyperop.IsTotal`, `Hyperop.IsInclusionHom`.
- **Algebraic & Order Structures (`Mathlib`)**: `IsQuantale`, `IdemSemiring`, `CompleteLattice`, `CompleteDistribLattice`, `CompleteBooleanAlgebra`, `CompleteAtomicBooleanAlgebra`, `GaloisConnection`, `Matrix`, `ENNReal`.
- **Categories, Quivers & Combinatorics (`Mathlib`)**: `CategoryTheory.{Category,Functor,Equivalence,Groupoid}`, `IncidenceAlgebra`, `Quiver`, `Quiver.Path`, `Finset.orderEmbOfFin`.
- **Topology & Paths (`Mathlib` & `TauCeti`)**: `unitInterval`, `Path.Homotopic.Quotient`, `Relation.EqvGen`, `TauCeti.MoorePath` (`TauCeti.Topology.PathSpace.Moore`, with scoped $\ell r$-multisemigroup instances in `MoorePathOps`).

## Formalization Notes

- **Verification**: All modules compile with zero `sorry`s, pass Lean linter and axiom audits, and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope of Notes**: This section documents all statement-level discrepancies, missing hypotheses, and typographical slips observed in `chantale.tex` (`arXiv:2105.00188v1`, *$\ell r$-Multisemigroups and Modal Convolution Algebras*, Uli Fahrenberg, Christian Johansen, Georg Struth, Krzysztof Ziemiański) during formalization in Lean 4. Almost every discrepancy below is repaired by formalizing the sharp corrected theorem in its respective module alongside an explicit standard-Lean-axioms counterexample to the un-repaired statement (primarily in `Papers/arxiv_2105_00188/Errata.lean`, [`ModalQuantale.lean`](Papers/arxiv_2105_00188/ModalQuantale.lean), [`LRMultisemigroup.lean`](Papers/arxiv_2105_00188/LRMultisemigroup.lean), and [`PowersetQuantale.lean`](Papers/arxiv_2105_00188/PowersetQuantale.lean)); in addition, Example 9.4(1)'s claim that locality fails on continuous paths due to non-associativity is directly refuted rather than repaired, as full domain and codomain locality hold despite non-associativity.

### 1. Finitary Domain Axioms vs. Arbitrary Suprema (`chantale.tex:1223–1225`, Section 5)

- **Source statement**: Section 5 suggests that defining domain quantales using only binary join preservation $\dom(a \sqcup b) = \dom(a) \sqcup \dom(b)$ (matching semiring axioms) suffices because arbitrary supremum preservation ($\dom(\bigsqcup S) = \bigsqcup_{a \in S} \dom(a)$) is automatic or interchangeable with the quantale axioms.
- **Discrepancy**: In general complete distributive quantales (outside Boolean quantales), binary join preservation does not imply arbitrary supremum preservation, and lifting a finitary domain operator to convolution algebras $Q^X$ fails domain locality and export.
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2105_00188.thresholdDom_sSup_ne`: on `UnitIntervalMinQuantale` $([0, 1], \le, \min, 1)$, the threshold operator `thresholdDom` satisfies all finitary domain quantale axioms (`unitIntervalMinFinitaryDomain`), yet fails `dom (sSup S) = ⨆ x ∈ S, dom x` at $S = [0, 1/2)$.
  - `Papers.arxiv_2105_00188.int_convDom_locality_and_export_counterexample`: over $(\mathbb{Z}, +)$ and `UnitIntervalMinQuantale`, lifting `thresholdDom` to `Conv ℤ UnitIntervalMinQuantale` violates both domain locality and domain export.
- **Repair (`ModalQuantale.lean`)**: Explicitly require arbitrary supremum preservation `dom_sSup` (`cod_sSup`) in `DomainQuantale`/`CodomainQuantale`/`ModalQuantale`, while proving `FinitaryDomainQuantale.toDomainQuantaleOfBoolean` when the underlying lattice is a `CompleteBooleanAlgebra`.

### 2. Boolean Adjunction Characterization of Domain Locality (`chantale.tex:1277–1284`, Section 5)

- **Source statement**: Section 5 (`chantale.tex:1277–1281`) writes that in a Boolean quantale, $\dom(\alpha) \le \rho \iff \alpha \le \rho \cdot \top$ (for subidentities $\rho \le 1$) together with weak locality $\dom(\alpha\beta) \le \dom(\alpha\dom(\beta))$ axiomatizes domain quantales (while noting at lines 1282–1284 that the adjunction alone yields only predomain/precodomain).
- **Discrepancy**: The adjunction itself already entails weak locality $\dom(\alpha\beta) \le \dom(\alpha\dom(\beta))$, whereas adding weak locality still fails to imply full domain locality $\dom(\alpha\dom(\beta)) \le \dom(\alpha\beta)$.
- **Verification & Counterexample (`ModalQuantale.lean`)**:
  - `Papers.arxiv_2105_00188.booleanPredomain_weakLocality` derives weak locality directly from the adjunction.
  - `Papers.arxiv_2105_00188.exists_booleanAdjunction_weakLocality_not_domainLocality` constructs a Boolean unital quantale satisfying the adjunction and weak locality while violating full domain locality.
- **Repair (`ModalQuantale.lean`)**: `DomainQuantale.ofBooleanAdjunction` assumes the reverse locality inequality `dom (a * dom b) ≤ dom (a * b)` (and is positively witnessed on `Set (Bool × Bool)` by `Papers.arxiv_2105_00188.domainQuantale_ofBooleanAdjunction_nondegenerate_witness`).

### 3. Trivial Modal Structure on Unital Quantales (`chantale.tex:1716–1722`, Section 7, Remark 7.2)

- **Source statement**: Remark 7.2 notes that any unital quantale $Q$ can be equipped with a trivial modal quantale structure by setting $\dom(\bot) = \cod(\bot) = \bot$ and $\dom(\alpha) = \cod(\alpha) = 1$ for $\alpha \neq \bot$.
- **Discrepancy**: When $Q$ has zero divisors—i.e., elements $\alpha, \beta \neq \bot$ with $\alpha \cdot \beta = \bot$, as in `PowQuantale (Bool × Bool)`—this trivial modal operator violates domain and codomain locality: $\dom(\alpha \cdot \dom(\beta)) = \dom(\alpha \cdot 1) = 1 \neq \bot = \dom(\alpha \cdot \beta)$.
- **Repair (`Convolution.lean`)**: `Papers.arxiv_2105_00188.trivialModalQuantaleOfNoZeroDivisors` adds the necessary zero-divisor-free hypothesis `hno_zd : ∀ a b : Q, a * b = ⊥ → a = ⊥ ∨ b = ⊥`, which holds for standard value quantales such as `BoolQuantale`, `LawvereQuantale`, `ProbUnitQuantale`, and `UnitIntervalMinQuantale`.

### 4. Non-Idempotent Semiring Convolution Associativity (`chantale.tex:1823–1826`, Section 7, Theorem 7.4)

- **Source statement**: Theorem 7.4 states that if $X$ is a finitely decomposable $\ell r$-multisemigroup and $S$ is an arbitrary semiring, then $(S^X, +, \ast, 0, \id_E)$ is a semiring.
- **Discrepancy**: When $X$ is non-partial ($|x \odot y| > 1$ occurs) and addition in $S$ is not idempotent, finitary convolution multiplication need not be associative because repeated decompositions count multiplicity differently across $(f \ast g) \ast h$ versus $f \ast (g \ast h)$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2105_00188.fin3_finMul_not_assoc` exhibits a 3-element commutative finitely decomposable $\ell r$-multisemigroup (`fin3NonPartialOp` on `Fin 3`, with $1 \odot 1 = \{1, 2\}$) and $S = \mathbb{N}$, where $((\delta_1 \ast \delta_1) \ast \delta_2)(2) = 2 \neq 1 = (\delta_1 \ast (\delta_1 \ast \delta_2))(2)$.
- **Repair (`FinitaryConvolution.lean`)**: Formalized both sound regimes: `FinConv.semiringOfPartial` (under `[IsPartialOp X]` or explicit `IsPartialOp X` + `[Semiring S]`) and `FinConv.idemSemiring` (under `[IdemSemiring S]` without partiality).

### 5. Infinite $\ell r$-Fibres in Finitary Modal Semiring Convolution (`chantale.tex:1849–1853`, Section 7, Proposition 7.5)

- **Source statement**: Proposition 7.5 assumes only that $X$ is a finitely decomposable local $\ell r$-multisemigroup and $S$ is a modal semiring to lift $\Dom$ and $\Cod$ via finite sums $\sum_{\ell(x)=e} \dom(f(x))$ to $S^X$.
- **Discrepancy**: Finite decomposability of $\odot$ does not force the $\ell$-fibres $\{y \mid \ell(y) = e\}$ or $r$-fibres $\{y \mid r(y) = e\}$ to be finite, so the finite sum defining $\Dom$ need not exist, and even when $S$ has arbitrary suprema on some subsets, no domain semiring operator need exist on finitary functions $S^X$.
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2105_00188.nat_isFinitelyDecomposable` and `nat_not_hasFiniteLRFibres` witness that $(\mathbb{N}, +)$ is finitely decomposable with infinite $\ell$-fibre at $0$.
  - `Papers.arxiv_2105_00188.finConv_nat_finCofinSet_no_domainSemiring` proves that over $(\mathbb{N}, +)$ and the Boolean modal semiring `FinCofinSet` (finite or cofinite subsets of $\mathbb{N}$), no map `Dom : FinConv ℕ FinCofinSet → FinConv ℕ FinCofinSet` satisfies the `DomainSemiring` axioms.
- **Repair (`Defs.lean`, `FinitaryConvolution.lean`)**: `FinConv.modalSemiring` adds the explicit finite-fibre predicate `HasFiniteLRFibres X`.

### 6. Unital Convolution vs. $\ell r$-Multimagmas (`chantale.tex:1880–1881`, Section 8, Proposition 8.1(1))

- **Source statement**: Proposition 8.1(1) states that if $\id_E$ is a multiplicative unit in $Q^X$ (with $1 \neq \bot$ in $Q$), then $(X, \odot, E)$ gives an $\ell r$-multimagma structure.
- **Discrepancy**: Having a unital subset $E \subseteq X$ (an identity $\id_E$ in $Q^X$) produces a `UnitalMultimagma`, not necessarily an `LRMultimagma` — a single element $a \in X$ can compose on the left with multiple distinct units $e \neq e' \in E$, obstructing a unique left-unit map $\ell(a)$.
- **Counterexample (`Errata.lean`)**: `ThreeUnitMagma` ($\{e, e', a\}$ with units $\{e, e'\}$) satisfies `threeUnitMagma_conv_has_id` ($\id_{\{e,e'\}}$ is a two-sided unit in `Conv ThreeUnitMagma BoolQuantale`) yet admits no compatible `LRMultimagma` (`threeUnitMagma_no_lrMultimagma`).
- **Repair (`Correspondences.lean`)**: `unitalMultimagmaOfConvUnit` extracts the exact `UnitalMultimagma`, and `LRMultimagma` correspondence adds unit uniqueness/compatibility (`lrMultimagma` or single-unit projections).

### 7. Missing `dom ⊥ = ⊥` and Idempotent $\ell, r$ in Auxiliary $\delta$-Identities (`chantale.tex:1923–1986`, Section 8, Lemma 8.2)

- **Source statement**: Lemma 8.2 omits the assumptions $\dom(\bot) = \bot$, $\cod(\bot) = \bot$ (when $Q^X$ uses non-unital prequantales without strictness) and idempotence $\ell(\ell(x)) = \ell(x)$, $r(r(x)) = r(x)$ on an arbitrary multimagma with maps $\ell, r$, and line 1959 writes $\delta_z$ instead of $\delta_{\ell(z)}$ (cf. line 1933).
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2105_00188.aux_lemma_part1_fails_without_dom_bot` refutes identity (1) on `Bool` when $\dom(\bot) = 1 \neq \bot$.
  - `Papers.arxiv_2105_00188.aux_lemma_part5_fails_for_non_idempotent_leftMap` refutes identity (5) on `Bool` when $\ell = \mathrm{not}$ satisfies $\ell \circ \ell \neq \ell$.
- **Repair (`Correspondences.lean`)**: `lrCorrespondenceAux_dom` and `lrCorrespondenceAux_cod` include strictness and idempotence hypotheses matching `chantale.tex:1933`.

### 8. Continuous Paths: Endpoint-Unit Obstruction and Locality Despite Non-Associativity (`chantale.tex:2254–2273`, Section 9, Example 9.4(1))

- **Source statement**: Example 9.4(1) writes that raw continuous paths $X^{[0,1]}$ with $\ell(f) = f(0)$, $r(f) = f(1)$, and midpoint concatenation form a local partial $\ell r$-magma (`chantale.tex:2254–2266`), and that "even weak locality fails due to the absence of associativity in $X^{[0,1]}$ and, accordingly, $\Pow(X^{[0,1]})$" as well as in $Q^{X^{[0,1]}}$ (`chantale.tex:2267–2273`).
- **Discrepancies**:
  1. Constant endpoint paths $t \mapsto f(0)$ do not act as left units for midpoint concatenation (which rescales $f$ onto $[1/2, 1]$), so raw $C([0,1], \mathbb{R})$ admits no `LRMultimagma` unless formal length-0 unit paths are adjoined (`FormalContPath X`).
  2. Associativity indeed fails for both `C([0,1], ℝ)` and `FormalContPath ℝ`, yet **full** domain and codomain locality still hold—both for `PowQuantale (FormalContPath X)` and `Conv (FormalContPath X) Q`, and even at set/convolution level on raw `C([0,1], X)` with constant endpoint maps. Thus the non-locality claim is directly refuted rather than repaired.
- **Refutations & Repairs (`TopologicalPathExamples.lean`, `Errata.lean`)**:
  - `Papers.arxiv_2105_00188.rawContPath_const_unit_fails_and_no_lrMultimagma` (`contConcatMcomp_no_lrMultimagma`) refutes the `LRMultimagma` claim on `C(unitInterval, ℝ)`.
  - `Papers.arxiv_2105_00188.rawContPath_powDom_powCod_locality`, `rawContPath_convDom_convCod_locality`, and `formalContPath_not_assoc_yet_local` (`formalContPath_powDom_locality`, `formalContPath_powCod_locality`, `formalContPath_convDom_locality`, `formalContPath_convCod_locality`) prove non-associativity together with full domain/codomain locality.

### 9. Fifth Eckmann–Hilton Inequality (`chantale.tex:2515`, Section 10)

- **Source statement**: Section 10 lists $(\alpha \cdot_0 (\beta \cdot_1 \gamma)) \le \beta \cdot_0 (\alpha \cdot_1 \gamma)$ as one of the weak interchange consequences when $1_0 = 1_1$.
- **Discrepancy**: The indices $\cdot_0$ and $\cdot_1$ on the right-hand side are transposed; the true inequality is $\alpha \cdot_0 (\beta \cdot_1 \gamma) \le \beta \cdot_1 (\alpha \cdot_0 \gamma)$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2105_00188.fifth_eckmann_hilton_counterexample` (using `word_weak_interchange` on `PowQuantale (List Bool)` with concatenation $\cdot_0$ and shuffle $\cdot_1$) proves $\{[1]\} \cdot_0 (\{[0]\} \cdot_1 \{[]\}) \not\le \{[0]\} \cdot_0 (\{[1]\} \cdot_1 \{[]\})$.
- **Repair (`Interchange.lean`)**: `InterchangeQuantale.mul₀_mul₁_swap_le` proves $\alpha \cdot_0 (\beta \cdot_1 \gamma) \le \beta \cdot_1 (\alpha \cdot_0 \gamma)$.

### 10. Boolean Box Conjugation Law (`chantale.tex:2794`, Section 11, Lemma 11.7)

- **Source statement**: Lemma 11.7 (`chantale.tex:2791–2796`) prints $\rho \sqcup |\alpha]\sigma = 1 \iff [\alpha|\sigma \sqcup \rho = 1$.
- **Discrepancy**: $\rho$ and $\sigma$ are swapped in the equivalence.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2105_00188.boolPair_box_conjugation_counterexample` refutes the printed formula on `PowQuantale (Bool × Bool)`.
- **Repair (`ModalAlgebra.lean`)**: Proves the corrected conjugation law `σ ⊔ bbox a ρ = 1 ↔ fbox a σ ⊔ ρ = 1`.

### 11. Convolution Backward-Box Formula (`chantale.tex:2842–2844`, Section 11)

- **Source statement**: Section 11 states the pointwise formula $(|f]g)(x) = \bigsqcap_{x \in \ell(y \odot z)} |f(y)]g(z)$ (and dually $([f|g)(x) = \bigsqcap_{x \in r(z \odot y)} [f(y)|g(z)$) over pairs $(y, z) \in X \times X$.
- **Discrepancy**: (1) Outside `leftUnits X`, $|f]g(x) = \bot$, whereas the index set $\{(y, z) \mid x \in \ell(y \odot z)\}$ is empty so the empty infimum equals $\top$. (2) Even at a unit $x \in \text{leftUnits } X$ with $g \in \text{domElements}$, indexing over all pairs $(y, z)$ with $x \in \ell(y \odot z)$ includes non-unit elements $z$ where $g(z) = \bot$, forcing $|f(y)]g(z) = \bot$ while $(|f]g)(x) = 1$.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2105_00188.conv_boolPair_bbox_formula_counterexample` refutes the printed formula at `x = (false, false) ∈ leftUnits (Bool × Bool)`, `f = Conv.delta (false, true)`, and `g = Conv.delta (true, true) ∈ domElements` on `Conv (Bool × Bool) BoolQuantale` (where `bbox f g x = 1` vs. infimum `= ⊥`).
- **Repair (`ModalAlgebra.lean`)**: Proves `Conv.bbox_apply_not_mem_leftUnits` (`bbox f g x = ⊥` off `leftUnits X`) and `Conv.bbox_apply_mem_leftUnits` (`⨅ w` with `leftMap w = e`, `bbox (f w) (g (rightMap w))` on `e ∈ leftUnits X`), together with `Conv.bbox_apply_mem_leftUnits_of_mem_domElements` and the dual `fbox` identities.

### 12. Weighted Path Forward Diamond Formula (`chantale.tex:2945–2946`, Section 11, Example 11.10(2))

- **Source statement**: Example 11.10(2) prints $(|f\rangle \bigvee_{v \in V} \delta^{g(v)}_v)(x) = \bigvee_v |f(v)\rangle g(r(v)) \cdot \delta_{\ell(v)}(x)$, summing over vertices $v \in V$ instead of paths $w$ in the path category.
- **Discrepancy**: Summing only over vertices misses all non-constant paths of positive length.
- **Counterexample (`Errata.lean`)**: `Papers.arxiv_2105_00188.weightedPath_fdia_vertex_only_counterexample` exhibits a 2-vertex digraph on `Bool` (`false ⟶ true`), `f := Conv.delta ⟨false, true, .nil.cons .edge⟩`, `g := fun _ ↦ 1`, and `x := PathCat.idPath false`, where the LHS equals $\top$ and the vertex-only RHS equals $\bot$.
- **Repair (`PosetPathExamples.lean`)**: `PathCat.conv_fdia_iSup_sdelta` sums over paths `w : PathCat V`: `⨆ w, ModalPrequantale.fdia (f w) (g w.tgt) * Conv.delta (leftMap w) x`.

### 13. Minor Scope Clarifications and Typographical Notes (Fixed In-Module)

- **`chantale.tex:534` (`LRMultisemigroup.lean`)**: `e ⊙ e = {e}` holds for units `e ∈ E`, not arbitrary elements (`units_mcomp_self`).
- **`chantale.tex:1572` (`PowersetQuantale.lean`)**: The codomain twisted identity $\cod(G(f)) \odot G(g) = G(g) \odot \cod(G(f) \odot G(g))$ on graphs of total functions holds when $g$ is injective (`powCod_mul_graphPow_of_injective`, matching line 1539) and fails without injectivity (`exists_graphPow_powCod_mul_ne`).
- **`chantale.tex:2614–2619` (`Interchange.lean`)**: Assuming $z \in \ell_0(x) \odot_1 \ell_0(y)$ does not guarantee $z \in \ell_0(x \odot_1 y)$ (weak interchange only yields $\ell_0(x \odot_1 y) \subseteq \ell_0(x) \odot_1 \ell_0(y)$), so $\Dom_0(\delta^\alpha_x \ast_1 \delta^\beta_y)(z) = \dom_0(\alpha \cdot_1 \beta)$ fails for arbitrary triples $(x, y, z)$; `dom_weakAutoQ_of_conv` and `cod_weakAutoQ_of_conv` avoid this by choosing canonical triples $(\ell_1(x), x, \ell_0(x))$ via `lr₁.leftMap_mcomp_self` and $(x, r_1(x), r_0(x))$ via `lr₁.self_mcomp_rightMap`.
- **`chantale.tex:3194–3196` (`LRMultisemigroup.lean`)**: `SchweizerSklarPreSystem` without axiom (3c) need not satisfy (D3) (`exists_schweizerSklarPreSystem_not_export`); repaired in `modalSemigroupEquivClosedPreSystem`.
- **`chantale.tex:3264, 3276, 3304` (`RelationalMagma.lean`)**: Minor bound-variable quantifier and subscript typos in Lemma B.1 (corrected to match line 3312).

## Related formalizations

- **gstruth/lr-multisemigroups (Isabelle/HOL formalization by Uli Fahrenberg, Christian Johansen, Georg Struth, and Krzysztof Ziemiański)** ([https://github.com/gstruth/lr-multisemigroups](https://github.com/gstruth/lr-multisemigroups)) — Authors' original Isabelle/HOL formalization accompanying arXiv:2105.00188 (2021); this Lean 4 package is an independent AI-generated formalization from the paper.
