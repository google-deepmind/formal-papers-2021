# Continuous `[0,1]`-Lattices and Injective `[0,1]`-Approach Spaces (`arXiv:2102.02939v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Continuous `[0,1]`-lattices and injective `[0,1]`-approach spaces* by Junche Yu and Dexue Zhang (`arXiv:2102.02939`, formalized from `arXiv:2102.02939v2`, 2021-02-04).

## Source & Attribution

- **Title**: *Continuous `[0,1]`-lattices and injective `[0,1]`-approach spaces*
- **Author(s)**: Junche Yu, Dexue Zhang
- **Copyright**: Copyright © 2021 Junche Yu, Dexue Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.02939 (`arXiv:2102.02939`, version `arXiv:2102.02939v2`, submitted 2021-02-04); arXiv math.GN (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, lemma, proposition, theorem, and corollary in Sections 2–6 of `arXiv:2102.02939v2` is formalized and verified solely under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero additional axioms or external megatheorems. All paper-specific declarations reside inside `namespace Papers.arxiv_2102_02939`. See [Formalization Notes](#formalization-notes) for a note on the reflexivity and transitivity hypotheses made explicit in Lemma 5.23 (``).

### Shared Mathematical Prerequisites (`PaperLib/Order/Lattice/`)

- `PaperLib/Order/Lattice/ContinuousTNorm.lean`: Bundled continuous triangular norms (`Order.ContinuousTNorm`), the unit-interval quantale carrier `Order.TNormQuantale`, idempotent elements (Klement–Mesiar–Pap Proposition 2.3), and binary ordinal gluing of triangular norms.
- `PaperLib/Order/Lattice/ArchimedeanTNorm.lean`: Order-monoid isomorphisms of triangular norms, conditional strict monotonicity, and classification of Archimedean continuous triangular norms up to order-monoid isomorphism as either the product t-norm or the Łukasiewicz t-norm.
- `PaperLib/Order/Lattice/MostertShields.lean`: Mostert–Shields ordinal sum decomposition of continuous triangular norms into Łukasiewicz and product components, and characterization of off-diagonal continuity of residuation (Lai–Zhang Condition (S)).

### Paper Modules (`Papers/arxiv_2102_02939/`)

- `QuantaleOrder.lean` (Section 2): Quantale-valued orders (`QOrder`), underlying preorders, functors $\iota$ and $\omega$ ($\omega \dashv \iota$), enriched adjunctions and Stubbe's characterization (``), weights and the enriched Yoneda lemma, weighted suprema, complete $\mathsf{Q}$-lattices, the Kock–Zöberlein weight monad $\mathbb{P}$, retracts (``), tensors, and cotensors.
- `ApproachSpace.lean` (Section 3): Quantale-valued approach spaces (`QApproachSpace`), initial density of $\mathbb{K} = (\mathsf{Q}, \delta_{\mathbb{K}})$ (``), the specialization-Alexandroff adjunction $\Gamma \dashv \Omega$, separated $\mathsf{Q}$-approach spaces, subspaces, and injective objects.
- `Cotopology.lean` (Section 4): $\mathsf{Q}$-cotopological spaces, closure-operator characterizations, the adjunction $\kappa \dashv \zeta$ ($\zeta \circ \kappa = \mathrm{id}$), strong $\mathsf{Q}$-cotopologies (``), level-cut closure representation (``), categorical equivalence between `[0,1]`-approach spaces and strong `[0,1]`-cotopological spaces (``), and characterization of separated injective `[0,1]`-approach spaces as retracts of powers $\mathbb{K}^I$ (``).
- `ForwardCauchy.lean` (Section 5, Part 1): Forward Cauchy nets and weights, equivalence with inhabited irreducible weights (``), the forward Cauchy submonad $\mathbb{D}$, `[0,1]`-Scott continuity and Yoneda limits (``), directed completeness of underlying orders (``), ideal representation on complete `[0,1]`-lattices (``), and equivalence of `[0,1]`-Scott continuity with classical Scott continuity (``).
- `UnitDomain.lean` (Section 5, Part 2): `[0,1]`-domains and continuous `[0,1]`-lattices, continuity of underlying lattices (``), characterizations of continuous `[0,1]`-lattices (``), continuity of $([0,1], \alpha_R)$ (``), the way-below `[0,1]`-relation (``, ``), interpolation (``), compact elements (``), and algebraic `[0,1]`-domains (``).
- `AlgebraicExamples.lean` (Sections 2 & 5): Paper-level continuous t-norm decomposition and Condition (S) (``, ``, ``), Condition-(S) characterization of continuity of $([0,1], \alpha_L)$ (``), the `[0,1]`-domain $[0,1] \cup \{\infty\}$ whose underlying poset is not a domain (``), and equivalence of Archimedeanity with algebraicity of $([0,1], \alpha_L)$ and $([0,1], \alpha_R)$ (``).
- `ContinuousLatticeCat.lean` (Section 5, Part 3): Completeness of the category `[0,1]`-$\mathsf{ConLat}$ (``), preservation and reflection of continuous `[0,1]`-lattices along surjective/injective `[0,1]`-Scott continuous right adjoints (``), kernel operators, congruence kernels (``), and creation of split coequalizers by the forgetful functor `[0,1]`-$\mathsf{ConLat} \to \mathsf{Set}$ (``).
- `Monadicity.lean` (Section 5, Part 4): Characterization of continuous `[0,1]`-lattices as retracts of powers of $([0,1], \alpha_L)$ under Condition (S) (``), completeness of $\mathcal{D}X$ under Condition (S), free continuous `[0,1]`-lattices $\mathcal{D}(([0,1], \alpha_R)^S)$, and Beck monadicity of `[0,1]`-$\mathsf{ConLat}$ over $\mathsf{Set}$ (``).
- `ScottApproach.lean` (Section 6, Part 1): Scott closed weights (``), the Scott strong `[0,1]`-cotopology and Scott `[0,1]`-approach functor $\Sigma$, full-embedding theorem (``), identification $\Sigma([0,1], \alpha_R) = \mathbb{K}$, Scott closure (``), sobriety of $\Sigma X$ for `[0,1]`-domains (``), and the way-below subbasis of $\Sigma X$ (``, ``).
- `InjectiveMain.lean` (Section 6, Part 2): Way-below relation on powers (``), product preservation $\Sigma(X^I) = (\Sigma X)^I$ and $\Sigma(([0,1], \alpha_R)^I) = \mathbb{K}^I$ (``), main theorem characterizing separated injective `[0,1]`-approach spaces via continuous `[0,1]`-lattices (``), retract characterization corollary, characterization of injectivity of $\Sigma([0,1], \alpha_L)$ (``), and main theorem characterizing the Łukasiewicz t-norm under Condition (S) (``).

## Formalization Notes

Source: Junche Yu and Dexue Zhang, *"Continuous `[0,1]`-lattices and injective `[0,1]`-approach spaces"*, `arXiv:2102.02939` (`arXiv:2102.02939v2`, 2021-02-04).

All main theorems, propositions, corollaries, and examples of the paper formalize faithfully as stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). One auxiliary lemma in Section 5 omits an implicit preorder (reflexivity and transitivity) hypothesis on a congruence relation; this hypothesis holds automatically at its sole call site in Proposition 5.24, so all downstream results (Proposition 5.24 and Theorem 5.22) hold unconditionally as stated.

### Section 5, Lemma 5.23 (``, `main.tex:737–743`)

- **Compiled statement (`arXiv:2102.02939v2`, `main.tex:737–743`)**: For a complete `[0,1]`-lattice $X$ and a binary relation $R$ on $X$ closed under (i) directed joins in $X_0 \times X_0$, (ii) arbitrary meets in $X_0 \times X_0$, and (iii) cotensors $(p \rightarrowtail x, p \rightarrowtail y)$ for all $p \in [0,1]$, the map $k(x) = \bigwedge \{y \mid (x, y) \in R\}$ is a `[0,1]`-Scott continuous kernel operator on $X$ (that is, $k$ preserves `[0,1]`-order, $k(x) \le x$ in $X_0$, and $k(k(x)) = k(x)$).
- **Statement note**: Conditions (i)–(iii) alone do not force $R$ to be reflexive or transitive:
  1. On the complete `[0,1]`-lattice $([0,1], \alpha_L)$ equipped with the Łukasiewicz continuous t-norm, the transitive relation $R_1 = \{(1, 1)\}$ satisfies (i)–(iii) (including the empty meet $(1, 1)$), yet $\{y \mid (0, y) \in R_1\} = \varnothing$, so $k(0) = 1 \not\le 0$ (`Papers.arxiv_2102_02939.lukasiewiczNonReflRel_counterexample` in `Papers/arxiv_2102_02939/ContinuousLatticeCat.lean`).
  2. On the same complete `[0,1]`-lattice $([0,1], \alpha_L)$ over the Łukasiewicz continuous t-norm, the reflexive relation $R_2 = \{(x, y) \in [0,1]^2 \mid x - y \le 1/2\}$ is topologically closed in $[0,1]^2$ and satisfies (i)–(iii), yet $k(x) = \max(0, x - 1/2)$ satisfies $k(1) = 1/2$ and $k(k(1)) = 0 \ne k(1)$, so $k$ is not idempotent (`Papers.arxiv_2102_02939.lukasiewiczNonTransRel_counterexample` in `Papers/arxiv_2102_02939/ContinuousLatticeCat.lean`).
- **Resolution**: Consistent with the label `` and its application to the kernel equivalence relation $R = \{(y_1, y_2) \mid h(y_1) = h(y_2)\}$ in Proposition 5.24 (``, `main.tex:751`), `Papers.arxiv_2102_02939.congruenceKernel_isKernelOperator` and `Papers.arxiv_2102_02939.congruenceKernel_isQScottContinuous` include `[Std.Refl R]` and `[IsTrans X R]`. Proposition 5.24 (`instCreatesColimitOfIsSplitPairForgetConLat`) and Theorem 5.22 (`monadicRightAdjoint_forgetConLat`) require no additional assumptions.
