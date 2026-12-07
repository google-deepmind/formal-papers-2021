# Instance Reducibility and Weihrauch Degrees

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Andrej Bauer**, *Instance reducibility and Weihrauch degrees*,
`arXiv:2106.01734v5` (*Logical Methods in Computer Science*, Vol. 18, Issue 3, Paper 20, 2022;
DOI: https://doi.org/10.46298/lmcs-18(3:20)2022).

## Formalization Notes

The notes below record mathematically substantive discrepancies identified in the compiled LaTeX source
of Andrej Bauer, *Instance reducibility and Weihrauch degrees* (`arXiv:2106.01734v5`).

### 1. Section 4.3, Item 2 (`examples.tex`, lines 93–96): Characterization of `(φ, ∇ℕ) ≤_I (ψ, N)`

- **Source location**: Section 4.3 (*Reductions to and from non-modest degrees*), item 2
  (``, `examples.tex`, lines 94–96 of `arXiv:2106.01734v5`).
- **Source statement**: After correctly characterizing `(φ, ∇ℕ) ≤_I (ψ, N)` by the existence of
  `ℓ₂ ∈ A'` and `n ∈ ℕ` such that `ℓ₂ ⊩ ψ(n) ⇒ φ(m)` for all `m ∈ ℕ`, line 96 states:
  > *"This case is somewhat pathological, as it happens precisely when `ψ ≡_I ⊤⊤` or `φ ≡_I ⊤_1`."*
- **Explanation**: Over a general relative realizability pair `(A, A')` with `A' ≠ A` (such as
  Kleene–Vesley realizability `(ℕ^ℕ, (ℕ^ℕ)_eff)`, the primary relative realizability setting of
  Sections 3–4), the condition `∃ ℓ₂ ∈ A', ∃ n ∈ ℕ, ∀ m ∈ ℕ, ℓ₂ ⊩ ψ(n) ⇒ φ(m)` (equivalently
  `∃ n ∈ ℕ, rzTruthEntails A' (ψ(n)) (⋂_m φ(m))`) does not imply `(ψ, N) ≡_I ⊤⊤` or
  `(φ, ∇ℕ) ≡_I ⊤_1`. Indeed, if `α₀ ∈ A \ A'` is any non-computable element and
  `φ(m) = ψ(m) = {α₀}` for all `m ∈ ℕ`, then:
  1. `(φ, ∇ℕ) ≤_I (ψ, N)` holds via `n = 0` and the identity combinator `ℓ₂ = [x] x ∈ A'`, which
     realizes `{α₀} ⇒ {α₀}` for every `m ∈ ℕ`;
  2. `(ψ, N) ≡_I ⊤⊤` fails because `ψ(n) = {α₀} ≠ ∅` for every `n ∈ ℕ`;
  3. `(φ, ∇ℕ) ≡_I ⊤_1` fails because any realizer `r ∈ A'` of `∀ m : ∇ℕ, φ(m)` must satisfy
     `r · k ∈ φ(0) = {α₀}` for `k ∈ A'`, which by application closure of `A'` would force
     `α₀ ∈ A'`.
- **Formal counterexample and amended theorems** (`Papers/arxiv_2106_01734/Examples.lean`):
  - **Counterexample**: `Papers.arxiv_2106_01734.diagConstPred_counterexample` instantiates the
    construction above on Kleene–Vesley realizability `(KleeneSecond, KleeneSecond.effectiveSubPCA)`
    using the diagonal non-computable sequence `diagConstPred _ = {KleeneSecond.ofSeq diagSeq}`,
    proving `(diagConstPred, ∇ℕ) ≤_I (diagConstPred, N)`,
    `¬ ((diagConstPred, N) ≡_I AsmPred.itop)`, and
    `¬ ((diagConstPred, ∇ℕ) ≡_I AsmPred.trueUnit)`.
  - **Repairs**:
    1. `Papers.arxiv_2106_01734.rzInstanceLe_natNabla_natModest_iff` proves the exact general
       characterization `∃ ℓ₂ ∈ A', ∃ n : ℕ, ∀ m : ℕ, ℓ₂ ∈ rzTruthImp (ψ n) (φ m)` for arbitrary
       `(A, A')` (`[Nontrivial A]`);
    2. `Papers.arxiv_2106_01734.rzInstanceLe_natNabla_natModest_of_equiv_itop_or_trueUnit` proves
       that `(ψ, N) ≡_I ⊤⊤ ∨ (φ, ∇ℕ) ≡_I ⊤_1` is unconditionally sufficient for all `(A, A')`;
    3. `Papers.arxiv_2106_01734.rzInstanceLe_natNabla_natModest_top_iff` proves that when
       `A' = ⊤` (`A' = A`, `[Nontrivial A]`), `(φ, ∇ℕ) ≤_I (ψ, N)` holds if and only if
       `(ψ, N) ≡_I ⊤⊤` or `(φ, ∇ℕ) ≡_I ⊤_1`.

## Source & Attribution

- **Title**: *Instance reducibility and Weihrauch degrees*
- **Author(s)**: Andrej Bauer
- **Copyright**: Copyright © 2022 Andrej Bauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.01734 (`arXiv:2106.01734v5`); DOI:
  https://doi.org/10.46298/lmcs-18(3:20)2022; *Logical Methods in Computer Science*, Vol. 18,
  Issue 3, Paper 20 (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, theorems, corollaries, and examples from
Sections 1–4 of `arXiv:2106.01734v5` (`introduction.tex`, `reducibility.tex`, `realizability.tex`,
and `examples.tex`) are formalized inside `namespace Papers.arxiv_2106_01734` and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no megatheorems or
unproved conjecture hypotheses. All core Section 1–2 constructions and theorems avoid
`Classical.choice` (`propext` and `Quot.sound` only), except for the introductory real-limit
example on `ℝ` (`Defs.lean`), the thin-category bridge `PreorderEquiv.*CategoryEquivalence`
(`Defs.lean`, via Mathlib `CategoryTheory`), and `exists_ne_three_degrees_upperSet_fin3`
(`TruthAndDensity.lean`, via Mathlib's `Fin` `PartialOrder`), keeping constructive distinctions in
`Prop` non-degenerate. One minor source discrepancy in Section 4.3, item 2 (`examples.tex`, line
96) is documented with a concrete Kleene–Vesley counterexample and repaired characterization in
`## Formalization Notes`.

## Shared Foundations (`PaperLib`)

Paper-independent realizability prerequisites reused by Sections 3–4 are formalized in
`PaperLib/Computability/Realizability/`:

- `Defs.lean`: partial combinatory algebras (`PartialCombinatoryAlgebra`), combinator completeness
  (`PCATerm`, `abst₁`, `abst₂`, `abst₃`, `etaExpand₂`), Curry numerals, and the complete lattice of
  elementary sub-PCAs (`ElementarySubPCA`).
- `Assembly.lean`: assemblies, modest and partitioned assemblies, tracked morphisms (`AssemblyHom`),
  the category `AsmCat`, codiscrete functor `∇`, natural-number assembly `N`, finite limits, indexed
  coproducts, binary sums, and exponentials `T^S`.
- `Kleene.lean`: Kleene's first PCA (`KleeneFirst`) and Kleene's second PCA on Baire space
  (`KleeneSecond`), computable sequences (`effectiveSubPCA`), diagonal non-computable sequence
  (`diagSeq`), and numeral/code translation combinators.
- `Logic.lean`: realizability truth implication (`rzTruthImp`, `rzTruthEntails`), realizability
  predicates (`RzPred`), Heyting connectives, quantifiers, equality, `¬¬`-density, and the Heyting
  algebra quotient `RzPredQuot`.
- `Topos.lean`, `Covers.lean`, `Projectivity.lean`: the relative realizability category `RT(A, A')`
  (`RTObj`, `RTHom`), subobject classifier `Ω` (`omegaRTObj`), canonical partitioned assembly covers,
  projectivity of partitioned assemblies, and exponential covers `Y^P → Y^X`.
- `PaperLib/Computability/Weihrauch/Multifunction.lean`: canonical multifunctions
  (`Weihrauch.Multifunction`), bridged to ordinary Weihrauch predicates via
  `OrdWeihrauchPred.equivMultifunction`.

## Module Map

- `Papers/arxiv_2106_01734.lean`: umbrella module re-exporting all paper modules.
- `Papers/arxiv_2106_01734/Defs.lean` (Sections 1 & 2.1–2.2): `InstancePred`, `InstanceDegree`,
  preorder equivalence with the Smyth powerdomain and order isomorphism with `UpperSet Prop`,
  pullbacks/quantifiers, and `lpoPred_le_realOrderPred`.
- `Papers/arxiv_2106_01734/Frame.lean` (Section 2.3): Heyting implication `iimply`, set-indexed joins
  and meets, and `InstanceDegree.instFrame` (`Order.Frame`).
- `Papers/arxiv_2106_01734/ProjectiveParam.lean` (Sections 2.4–2.5): projective bases under COSHEP
  (`PresentationAxiom`) and parameterizations `InstancePred.param` / `SmythSet.param`.
- `Papers/arxiv_2106_01734/TruthAndDensity.lean` (Sections 2.6–2.7): monotone (`monoTruth`) and
  anti-monotone (`truthDeg`) truth-value embeddings, Drinker's criterion, `ExcludedMiddleProp`
  three-degree characterization, and `¬¬`-dense degrees as `Set.Iic lem`.
- `Papers/arxiv_2106_01734/RealizabilityModel.lean` (Sections 3.1–3.2 & Proposition 3.3): assembly
  presentations, `Asm(A, A') ↪ RT(A, A')`, `N` vs `∇ℕ`, cartesian closedness, realizability clauses,
  partitioned projectivity, exponential covers, `RTPred` reduction to partitioned assemblies, and the
  cover `∇(𝒫(A)) → Ω`.
- `Papers/arxiv_2106_01734/RealizabilityPred.lean` (Section 3.3): `AsmPred`, `RzInstanceLeLogic` ↔
  `RzInstanceLe`, `AsmInstanceDegree`, realizability `LEM` on `∇(𝒫(A))`, `¬¬`-density
  characterizations, Heyting algebra structure, and assembly-indexed coproduct suprema.
- `Papers/arxiv_2106_01734/Weihrauch.lean` (Sections 3.4–3.5): `ExtWeihrauchPred`,
  `ExtWeihrauchDegree`, equivalence and `OrderIso` with `AsmInstanceDegree`, `OrdWeihrauchPred` and
  `OrdWeihrauchDegree`, `Weihrauch.Multifunction` bridge, equivalence with `¬¬`-dense modest
  extended Weihrauch predicates, and binary sublattice (`⊓`, `⊔`) closure.
- `Papers/arxiv_2106_01734/Examples.lean` (Section 4): collapse of non-`¬¬`-dense degrees when
  `A' = ⊤`, Church's thesis `CT` on `N^N` in `(KleeneFirst, ⊤)` and `(KleeneSecond, effectiveSubPCA)`,
  monotone and anti-monotone truth-value embeddings, the four `(N / ∇ℕ)` uniformity regimes (with
  counterexample and repair for Section 4.3 item 2), and `LPO <_W WLEM` in Kleene–Vesley
  realizability.
