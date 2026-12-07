# Category Theory with Examples in Probability Theory (`arXiv:2111.13837v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line references below refer to the compiled chapter
`Capitulos/03Categorias.tex` in `arXiv:2111.13837v2`.

1. **Order of composition in the deterministic stochastic function example**
   (`Capitulos/03Categorias.tex`, lines 262–304; displayed conclusion at line 302).
   - *Discrepancy*: For measurable functions $f : (X, \mathcal{F}_X) \to (Y, \mathcal{F}_Y)$ and
     $g : (Y, \mathcal{F}_Y) \to (Z, \mathcal{F}_Z)$, lines 264–299 compute
     $(\delta_g \circ \delta_f)(x, F_Z) = \delta_{g \circ f}(x, F_Z)$, but the concluding displayed
     equation at line 302 swaps the factors and writes $\delta_f \circ \delta_g = \delta_{g \circ f}$.
     For non-commuting measurable maps on the same space, the swapped equality does not hold.
   - *Counterexample*: `Papers.arxiv_2111_13837.StochasticKernel.deterministic_comp_order_counterexample`
     in `Papers/arxiv_2111_13837/StochCategory.lean` exhibits $f(b) = \mathrm{true}$ and
     $g(b) = \neg b$ on `Bool` for which
     `Kernel.deterministic f _ ∘ₖ Kernel.deterministic g _ ≠ Kernel.deterministic (g ∘ f) _`.
   - *Repair*: `Papers.arxiv_2111_13837.StochasticKernel.deterministic_comp_deterministic_eq`
     proves the composition law in the computed order
     `Kernel.deterministic g hg ∘ₖ Kernel.deterministic f hf = Kernel.deterministic (g ∘ f) (hg.comp hf)`.

2. **Domain of the canonical normalization functor $\mathcal{N} : \mathbf{CMS} \to \mathbf{CPS}$**
   (`Capitulos/03Categorias.tex`, lines 740–757).
   - *Discrepancy*: Item 1 defines $\mathcal{N}$ on all objects of $\mathbf{CMS}$ by
     $(X, \mathcal{F}_X, \mu) \mapsto (X, \mathcal{F}_X, \frac{1}{\mu(X)} \mu)$, while item 2
     assumes finite measured spaces and forms $M_1 = \frac{\nu(Y)}{\mu(X)} M > 0$. When $\mu$ is
     the zero measure (which is finite, yet $\mu(X) = 0$), $\frac{1}{\mu(X)}$ is undefined and no
     scalar multiple $c \cdot \mu$ ($c \in [0, \infty]$) is a probability measure. Likewise, for an
     infinite measured space in $\mathbf{CMS}$ (such as counting measure on $\mathbb{N}$, where
     $\mu(\mathbb{N}) = \infty$), no scalar multiple $c \cdot \mu$ ($c \in [0, \infty]$) has total
     mass $1$ (giving $0$ for $c = 0$ and $\infty$ for $c > 0$), and the rescaling constant $M_1$
     degenerates whenever $\mu(X) \in \{0, \infty\}$ or $\nu(Y) \in \{0, \infty\}$.
   - *Counterexamples*:
     `Papers.arxiv_2111_13837.zeroMeasure_normalization_not_isProbabilityMeasure` (proving that
     `(0 : Measure Bool)` is finite with total mass `0` and admits no scalar multiple
     `c • (0 : Measure Bool)` that is a probability measure) and
     `Papers.arxiv_2111_13837.countNat_normalization_not_isProbabilityMeasure` (proving that
     `Measure.count` on `ℕ` has total mass `⊤` and admits no scalar multiple
     `c • (Measure.count : Measure ℕ)` that is a probability measure) in
     `Papers/arxiv_2111_13837/ProbabilisticCategories.lean`.
   - *Repair*: Restricting the domain to the full subcategory of nonzero finite measured spaces
     `Papers.arxiv_2111_13837.isFinitePosMeasureProp.FullSubcategory` (`IsFiniteMeasure` and
     `NeZero`) yields a well-defined functor `Papers.arxiv_2111_13837.normalizationFunctor`.

3. **Binary products in Category 2**
   (`Capitulos/03Categorias.tex`, lines 1093–1102).
   - *Discrepancy*: The remark illustrates the non-existence of binary products using Category **2**
     (two objects $A, B$ with identity arrows and a single arrow $f : A \to B$, modeled by
     `Preorder.smallCategory (Fin 2)`), claiming that $A$ and $B$ have no product. However, $A$
     itself is a binary product of $A$ and $B$ with projections $\mathrm{id}_A : A \to A$ and
     $f : A \to B$ (in any preorder category, the binary product of two elements is their infimum,
     and $\min(0, 1) = 0$ exists in `Fin 2`).
   - *Counterexample*: `Papers.arxiv_2111_13837.fin2BinaryFanIsLimit` and
     `Papers.arxiv_2111_13837.hasBinaryProduct_fin2_zero_one` in
     `Papers/arxiv_2111_13837/Products.lean` construct an explicit limit binary fan at `(0 : Fin 2)`
     witnessing `HasBinaryProduct (0 : Fin 2) (1 : Fin 2)`.
   - *Repair*: Removing the arrow $A \to B$ yields the discrete two-object category
     (`Discrete Bool`), where `Discrete.mk false` and `Discrete.mk true` admit no binary fan and
     hence no binary product (`Papers.arxiv_2111_13837.isEmpty_binaryFan_discreteBool` and
     `Papers.arxiv_2111_13837.not_hasBinaryProduct_discreteBool`).

## Source & Attribution

- **Title**: *Category theory with examples in probability theory*
- **Author(s)**: Gabriel Granda (William Gabriel Granda Betancourt), Miguel Flores (Miguel Alfonso Flores Sánchez)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2111.13837 (`arXiv:2111.13837v2`); arXiv math.CT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled mathematical definitions, propositions, lemmas, examples,
observations, and diagram identities in `Capitulos/03Categorias.tex`
(the sole mathematical chapter shipped in the `arXiv:2111.13837v2` LaTeX archive; the master file
`0Tesis.tex` also lists `\include{Capitulos/01Introduccion}` and `\include{Capitulos/02Probabilidad}`,
neither of which is included in the arXiv source bundle).

All declarations are isolated inside `namespace Papers.arxiv_2111_13837` and proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional
axiomatized theorems. Three minor statement discrepancies in `Capitulos/03Categorias.tex` are
documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2111_13837.lean`: Umbrella module re-exporting all five submodules.
- `Papers/arxiv_2111_13837/BasicCategories.lean`: Category axioms, finite preorder categories **1**,
  **2**, **3**, **Set**, **Pre**, **Meas**, isomorphisms and uniqueness of inverses, opposite
  categories and dual triangles, subcategories and `Set₁`, small/locally small categories, `Cat`,
  initial and terminal objects in **Set**, covariant and contravariant functors, preorder functors
  as monotone maps, natural transformations, functor categories, whiskering, and monad coherence
  diagrams.
- `Papers/arxiv_2111_13837/ProbabilisticCategories.lean`: Adachi's preorder category $\chi(X, \mathcal{F}_X)$,
  Motoyama–Tanaka bounded measurable functions, the categories **CMS** (`MeasuredSpaceCat`) and
  **CPS** (`ProbSpaceCat`), positive scaling isomorphisms in **CMS**, the full embedding
  **CPS** $\hookrightarrow$ **CMS**, local smallness of **CPS**, the faithful (non-full) forgetful
  functor **CPS** $\to$ **Meas**, and the repaired canonical normalization functor on nonzero finite
  measured spaces (with counterexamples on zero and infinite measures).
- `Papers/arxiv_2111_13837/StochCategory.lean`: Equivalence between real-valued stochastic functions
  and Mathlib's Markov kernels (`ProbabilityTheory.Kernel`, `IsMarkovKernel`), characteristic and
  deterministic kernels, composition via Lebesgue and Bochner integrals, the category **Stoch**
  (`ProbabilityTheory.Stoch`), associativity and identity laws via iterated integrals, and concrete
  non-deterministic `Bool` witnesses.
- `Papers/arxiv_2111_13837/Products.lean`: Universal property of binary products, uniqueness up to
  unique isomorphism, existence of binary products in Category **2** vs. non-existence in the
  discrete two-object category `Discrete Bool`, and binary products in **Set** (`Type u`) and
  **Meas** (`MeasCat`).
- `Papers/arxiv_2111_13837/GiryMonad.lean`: Equivalence of Mathlib's Giry $\sigma$-algebra on
  `ProbabilityMeasure` with the evaluation-generated $\sigma$-algebra, the Giry functor
  $\mathcal{P} : \mathbf{Meas} \to \mathbf{Meas}$, the Dirac unit natural transformation $\alpha$
  with its four-case preimage calculation, the Giry multiplication $E$ (`barycenterProbMeasure`),
  Giry's integration lemma (in `ℝ≥0∞` `lintegral`, bounded-measurable `ℝ`, and $E(\pi')$-integrable
  `ℝ` forms), and the bundled Giry monad on `MeasCat` with functor-level coherence diagrams and a
  concrete `Bool` witness.
