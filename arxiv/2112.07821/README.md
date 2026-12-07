# The Stone's Representation Theorems and Compactifications of a Discrete Space (`arXiv:2112.07821v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hussain Rashed, *"The Stone's Representation Theorems and compactifications of a discrete space"* (`arXiv:2112.07821v2`, `main.tex`).

## Formalization Notes

The notes below record seven mathematical statement discrepancies encountered while formalizing Section 6 of Hussain Rashed, *"The Stone's Representation Theorems and compactifications of a discrete space"* (`arXiv:2112.07821v2`, `main.tex`). In each case, [`DiscreteCompactifications.lean`](Papers/arxiv_2112_07821/DiscreteCompactifications.lean) provides both a compiling Lean counterexample satisfying all standing assumptions of the paper and the sharp amended statement.

---

### 1. Lemma 6.1 (`main.tex` lines 633–638): Discreteness of the Point-Ultrafilter Subspace

- **Source statement (`arXiv:2112.07821v2`, lines 633–638)**: For any non-empty set $X$ and any sub-Boolean algebra $\mathcal{B} \subset \mathcal{P}(X)$, the family $\{F_x : x \in X\}$ (where $F_x := \{A \in \mathcal{B} : x \in A\}$) is a dense *discrete* subspace of $\mathcal{U}(\mathcal{B})$.
- **Note**: Density of $\{F_x : x \in X\}$ holds unconditionally, but discreteness fails in general: line 637 of the proof writes $\{F_x\} = U_{\{x\}}$, implicitly assuming $\{x\} \in \mathcal{B}$. Even if $\mathcal{B}$ separates points of $X$, $\{F_x : x \in X\}$ need not be discrete: taking $X = \{0, 1\}^{\mathbb{N}}$ and $\mathcal{B} = \mathrm{Clop}(\{0, 1\}^{\mathbb{N}})$, $\mathcal{B}$ separates points of $X$ yet contains no singletons, and $\{F_x : x \in X\} \cong \{0, 1\}^{\mathbb{N}}$ has no isolated points.
- **Formal counterexample**: `Papers.arxiv_2112_07821.counterexample_separatesPoints_not_discrete_and_not_compactification` in [`DiscreteCompactifications.lean`](Papers/arxiv_2112_07821/DiscreteCompactifications.lean).
- **Amended statements**: `Papers.arxiv_2112_07821.denseRange_pointUltrafilter` (unconditional density), `Papers.arxiv_2112_07821.discreteTopology_range_pointUltrafilter_of_singleton_mem` (discreteness when $\forall x,\, \{x\} \in \mathcal{B}$), and `Papers.arxiv_2112_07821.discreteTopology_range_pointUltrafilter_iff_singleton_mem` (under `SeparatesPoints ℬ`, discreteness holds if and only if $\forall x,\, \{x\} \in \mathcal{B}$).

---

### 2. Theorem 6.3 (`main.tex` lines 642–651): Compactification Criterion for Sub-Boolean Algebras

- **Source statement (`arXiv:2112.07821v2`, lines 642–651)**: For any non-empty discrete space $X$ and sub-Boolean algebra $\mathcal{B} \subset \mathcal{P}(X)$, if $\mathcal{B}$ separates points of $X$, then $\mathcal{U}(\mathcal{B})$ is a compactification of $X$ via $x \mapsto F_x$.
- **Note**: Separation of points makes $x \mapsto F_x$ injective (`injective_pointUltrafilter_iff_separatesPoints`), and `x ↦ F_x` has dense range and is continuous from discrete $X$. However, for $\mathcal{U}(\mathcal{B})$ to be a compactification of discrete $X$, the image $\{F_x : x \in X\}$ must be homeomorphic to discrete $X$, which requires $x \mapsto F_x$ to be an open map (line 649 again invokes $\{x\} \in \mathcal{B}$ from Lemma 6.1). For $X = \{0, 1\}^{\mathbb{N}}$ with the discrete topology and $\mathcal{B} = \mathrm{Clop}(\{0, 1\}^{\mathbb{N}})$ (using the Cantor topology to define $\mathcal{B}$), $\mathcal{B}$ separates points of $X$, yet $\mathcal{U}(\mathcal{B})$ is homeomorphic to the Cantor space and contains no isolated points, so it cannot embed discrete $X$ homeomorphically.
- **Formal counterexample**: `Papers.arxiv_2112_07821.counterexample_separatesPoints_not_discrete_and_not_compactification` in [`DiscreteCompactifications.lean`](Papers/arxiv_2112_07821/DiscreteCompactifications.lean).
- **Amended statements**: `Papers.arxiv_2112_07821.isHausdorffCompactification_pointUltrafilter_of_singleton_mem` and the sharp equivalence `Papers.arxiv_2112_07821.isHausdorffCompactification_pointUltrafilter_iff` ($\mathrm{IsHausdorffCompactification}(\text{pointUltrafilter } \mathcal{B}) \iff \forall x \in X,\, \{x\} \in \mathcal{B}$). Note that in Examples 6.4 and 6.5 ($G$-commensurated sets and finite–cofinite sets), every singleton belongs to $\mathcal{B}$, so both examples are valid compactifications (`isHausdorffCompactification_commensuratedSubalgebra`, `isHausdorffCompactification_finiteCofinite`).

---

### 3. Theorem 6.6 (Subsection 6.1, `main.tex` lines 660–665): One-Point Compactification of a Discrete Space

- **Source statement (`arXiv:2112.07821v2`, lines 660–665)**: Given a non-empty discrete space $X$, the finite–cofinite subalgebra $\mathcal{B}_0 = \{A \in \mathcal{P}(X) : A \text{ is finite or } X \setminus A \text{ is finite}\}$ separates points of $X$, and $\mathcal{U}(\mathcal{B}_0)$ is the one-point compactification $Y = X \cup \{\infty\}$ of $X$.
- **Note**: When $X$ is finite and non-empty, $X$ is already compact, so in the Alexandroff one-point extension $Y = X \cup \{\infty\}$ (`OnePoint X`), the adjoined point $\infty$ is isolated ($\{\infty\} = Y \setminus X$ is clopen), $X$ is not dense in $Y$, and the restriction map $\mathrm{Clop}(Y) \to \mathcal{B}_0 = \mathcal{P}(X)$ sending $A \mapsto A \setminus \{\infty\}$ is $2$-to-$1$ rather than injective ($|\mathrm{Clop}(Y)| = 2^{|X|+1}$ while $|\mathcal{B}_0| = 2^{|X|}$). Consequently, $\mathcal{U}(\mathcal{B}_0) \cong X$ has $|X|$ points whereas $X \cup \{\infty\}$ has $|X| + 1$ points.
- **Formal counterexample**: `Papers.arxiv_2112_07821.counterexample_onePoint_finite_not_compactification` in [`DiscreteCompactifications.lean`](Papers/arxiv_2112_07821/DiscreteCompactifications.lean) (on the non-empty finite discrete space `Unit`).
- **Amended statements**: `Papers.arxiv_2112_07821.isHausdorffCompactification_finiteCofinite` (valid for all discrete $X$), together with `Papers.arxiv_2112_07821.clopensOnePointOrderIsoFiniteCofinite` and `Papers.arxiv_2112_07821.stoneSpectrumFiniteCofiniteCompactificationEquivOnePoint` for infinite discrete spaces `[Infinite X]`.

---

### 4. Lemma 6.9 (`main.tex` lines 675–686): Pushforward of a Filter Along a Function

- **Source statement (`arXiv:2112.07821v2`, lines 676–680)**: For any function $f : X \to Y$ and any filter (respectively, ultrafilter) $F$ of $\mathcal{P}(X)$, the family $F_f := \{f(A) : A \in F\}$ is a filter (respectively, ultrafilter) of $\mathcal{P}(Y)$.
- **Note**: Line 682 of the proof asserts that $f(f^{-1}(B)) = B$ for every $B \in \mathcal{P}(Y)$, which holds only when $f$ is surjective. Whenever $f$ is not surjective, every set in $\{f(A) : A \in F\}$ is contained in $\mathrm{Im}(f) \subsetneq Y$, so $Y \notin \{f(A) : A \in F\}$ and $\{f(A) : A \in F\}$ fails upward closure in $\mathcal{P}(Y)$.
- **Formal counterexample**: `Papers.arxiv_2112_07821.counterexample_imageFilter_not_upwardClosed` in [`DiscreteCompactifications.lean`](Papers/arxiv_2112_07821/DiscreteCompactifications.lean).
- **Amended statements**: `Papers.arxiv_2112_07821.pushforwardPFilter` ($B \in F_f \iff f^{-1}(B) \in F$, equivalently the upward closure of $\{f(A) : A \in F\}$), `Papers.arxiv_2112_07821.isUltrafilter_pushforwardPFilter` (preserving ultrafilters for arbitrary $f : X \to Y$), and `Papers.arxiv_2112_07821.coe_pushforwardPFilter_eq_image_of_surjective` (recovering $\{f(A) : A \in F\}$ when $f$ is surjective). Note that in Claim 4 of Theorem 6.11 (line 707), replacing $V = g(B)$ with the preimage characterization $g^{-1}(V) \in F$ (giving $B = g^{-1}(V) \in F$ with $g(B) \subseteq V$ and $\mathrm{cl}(g(B)) \subseteq \mathrm{cl}(V) \subseteq O$) completes the continuity proof without surjectivity (`stoneSpectrumPowerset_universalProperty`).

---

### 5. Corollary 6.13 (`main.tex` lines 720–725): Total Disconnectedness of Compactifications of a Discrete Space

- **Source statement (`arXiv:2112.07821v2`, lines 720–725)**: If $X$ is a non-empty discrete space and $Y$ is a compactification of $X$, then $Y$ is totally disconnected (arguing on line 724 that $Y$ is a quotient of the totally disconnected space $\beta X$).
- **Note**: Quotients of compact Hausdorff totally disconnected spaces need not be totally disconnected (for instance, the binary expansion map $\{0, 1\}^{\mathbb{N}} \to [0, 1]$ is a continuous surjection onto a connected space). Concretely, embedding $\mathbb{N}$ into $[0, 1] \times [0, 1]$ via $n \mapsto (q_n, \frac{1}{n+2})$ (where $(q_n)$ repeats every point of a countable dense subset of $[0, 1]$ infinitely often) yields a compact Hausdorff closure $Y \subseteq [0, 1]^2$ in which $\mathbb{N}$ is an open dense discrete subspace, while the boundary $Y \setminus \mathbb{N} = [0, 1] \times \{0\}$ is homeomorphic to the connected unit interval $[0, 1]$.
- **Formal counterexample**: `Papers.arxiv_2112_07821.counterexample_discrete_compactification_not_totallyDisconnected` in [`DiscreteCompactifications.lean`](Papers/arxiv_2112_07821/DiscreteCompactifications.lean).
- **Formalized statement**: Total disconnectedness holds specifically for $\beta X$ (`Papers.arxiv_2112_07821.totallyDisconnectedSpace_stoneCech_of_discrete`) and characterizes the compactifications arising as Stone spaces $\mathcal{U}(\mathcal{B})$ (`Papers.arxiv_2112_07821.exists_isHausdorffCompactification_totallyDisconnected_iff`).

---

### 6. Theorem 6.15 & Corollary 6.16 (`main.tex` lines 734–745): Classification of Compactifications of a Discrete Space

- **Source statements (`arXiv:2112.07821v2`, lines 734–745)**: Theorem 6.15 claims that every compactification $Y$ of a discrete space $X$ is homeomorphic to $\mathcal{U}(\mathcal{B})$ for some sub-Boolean algebra $\mathcal{B} \subset \mathcal{P}(X)$ separating points of $X$ (applying Corollary 4.4(b) on line 738 to conclude $Y \cong \mathcal{U}(\mathcal{B})$ from $\mathrm{Clop}(Y) \cong \mathcal{B}$). Corollary 6.16 states that $Y$ is a compactification of discrete $X$ if and only if $Y$ is homeomorphic to $\mathcal{U}(\mathcal{B})$ for some point-separating sub-Boolean algebra $\mathcal{B} \subset \mathcal{P}(X)$.
- **Note**: Corollary 4.4(b) requires both spaces to be Stone spaces, i.e., *totally disconnected* compact Hausdorff spaces. As shown in Item 5 above, discrete $\mathbb{N}$ admits compactifications $Y$ that are not totally disconnected and therefore cannot be homeomorphic to $\mathcal{U}(\mathcal{B})$ for any Boolean algebra $\mathcal{B}$. Conversely, as shown in Item 2 above, the reverse implication requires $\forall x \in X,\, \{x\} \in \mathcal{B}$ rather than mere point separation.
- **Formal counterexamples**: `Papers.arxiv_2112_07821.counterexample_discrete_compactification_not_totallyDisconnected` and `Papers.arxiv_2112_07821.counterexample_separatesPoints_not_discrete_and_not_compactification` in [`DiscreteCompactifications.lean`](Papers/arxiv_2112_07821/DiscreteCompactifications.lean).
- **Amended statements**: `Papers.arxiv_2112_07821.exists_subalgebra_compactificationEquiv_of_totallyDisconnected` and `Papers.arxiv_2112_07821.exists_isHausdorffCompactification_totallyDisconnected_iff`: a topological space $Y$ is a *totally disconnected* Hausdorff compactification of discrete $X$ if and only if $Y \cong \mathcal{U}(\mathcal{B})$ for a sub-Boolean algebra $\mathcal{B} \subset \mathcal{P}(X)$ containing all singletons $\{x\}$ ($x \in X$).

---

### 7. Theorem 6.17 (`main.tex` lines 746–753): Domination Between Stone Compactifications

- **Source statement (`arXiv:2112.07821v2`, lines 747–753)**: For compactifications $Y := \mathcal{U}(\mathcal{B}_Y)$ and $Z := \mathcal{U}(\mathcal{B}_Z)$ of discrete $X$, $Y$ dominates $Z$ (there exists continuous $f : Y \to Z$ with $f|_X = \mathrm{id}_X$) if and only if $\mathcal{B}_Z$ is *isomorphic* to a sub-Boolean algebra of $\mathcal{B}_Y$.
- **Note**: Line 752 of the proof writes "we may assume that $\mathcal{B}_Z \subset \mathcal{B}_Y$", conflating an abstract Boolean-algebra embedding $\mathcal{B}_Z \hookrightarrow \mathcal{B}_Y$ with literal set-theoretic inclusion $\mathcal{B}_Z \subseteq \mathcal{B}_Y$. An abstract isomorphism $\mathcal{B}_Z \simeq \mathcal{B}_Y$ induces a homeomorphism $\mathcal{U}(\mathcal{B}_Y) \to \mathcal{U}(\mathcal{B}_Z)$, but it permutes $X$ unless the embedding commutes with point evaluations $A \mapsto \mathbf{1}_A(x)$, which forces $\mathcal{B}_Z \subseteq \mathcal{B}_Y$. On $X = \mathbb{N}$, taking $A = \{n : n \equiv 0 \pmod{2}\}$, $B = \{n : n \equiv 0 \text{ or } 1 \pmod{4}\}$, and $\mathcal{B}_T = \{S \subseteq \mathbb{N} : (S \cap T \text{ finite or } T \setminus S \text{ finite}) \land (S \cap T^c \text{ finite or } T^c \setminus S \text{ finite})\}$ for $T \in \{A, B\}$, both $\mathcal{B}_A$ and $\mathcal{B}_B$ contain all singletons and $\mathcal{B}_B \cong \mathcal{B}_A$ via the involution swapping $4k + 1 \leftrightarrow 4k + 2$, yet $B \in \mathcal{B}_B \setminus \mathcal{B}_A$, so $\mathcal{U}(\mathcal{B}_A)$ does not dominate $\mathcal{U}(\mathcal{B}_B)$.
- **Formal counterexample**: `Papers.arxiv_2112_07821.counterexample_isomorphic_subalgebras_not_dominates` in [`DiscreteCompactifications.lean`](Papers/arxiv_2112_07821/DiscreteCompactifications.lean).
- **Formalized statement**: `Papers.arxiv_2112_07821.dominates_stoneSpectrum_iff_le`: $\mathcal{U}(\mathcal{B}_Y)$ dominates $\mathcal{U}(\mathcal{B}_Z)$ (fixing $X$ via `pointUltrafilter`) if and only if $\mathcal{B}_Z \le \mathcal{B}_Y$ (i.e., $\mathcal{B}_Z \subseteq \mathcal{B}_Y$ as sub-Boolean algebras of $\mathcal{P}(X)$).

## Source & Attribution

- **Title**: *The Stone's Representation Theorems and compactifications of a discrete space*
- **Author**: Hussain Rashed (University of Tennessee, Knoxville)
- **Copyright**: Copyright © 2021 Hussain Rashed (retained under the Creative Commons Attribution 4.0 International License)
- **Source**: https://arxiv.org/abs/2112.07821 (formalized version: `arXiv:2112.07821v2`, submitted 2021-12-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary https://creativecommons.org/licenses/by/4.0/ and full legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original preprint is licensed "as-is" without warranties or representations of any kind, as set forth in Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2112_07821.lean` and `Papers/arxiv_2112_07821/*.lean`) together with `README.md` are an AI-generated formalization adapted from `arXiv:2112.07821v2`, translating the paper's definitions, lemmas, propositions, theorems, corollaries, and examples into machine-checked Lean 4 statements and proofs (and recording repaired statements with formal counterexamples where Section 6 statements require sharpened hypotheses; see `## Formalization Notes`). No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

- **Scope**: Every section (Sections 2–6, including Subsections 3.1–3.3 and 6.1–6.2) of `arXiv:2112.07821v2` is formalized on canonical `Mathlib` and `PaperLib` carriers (`BooleanAlgebra`, `BooleanSubalgebra`, `Order.PFilter`, `Order.Ideal`, `TopologicalSpace.Clopens`, `StoneSpectrum`, `BooleanRing`, `AsBoolRing`, `AsBoolAlg`, `PrimeSpectrum`, `OnePoint`, `StoneCech`, and `TopologicalSpace.IsHausdorffCompactification`), exported via [`Papers/arxiv_2112_07821.lean`](Papers/arxiv_2112_07821/) in `namespace Papers.arxiv_2112_07821`.
- **Statement discrepancies & repairs**: Seven statements in Section 6 (Lemma 6.1, Theorem 6.3, Theorem 6.6, Lemma 6.9, Corollary 6.13, Theorem 6.15 / Corollary 6.16, and Theorem 6.17) omit hypotheses needed for discreteness, compactification density, upward closure of pushforward filters, total disconnectedness, or point-fixing domination. Each discrepancy is documented in `## Formalization Notes` alongside both a compiling Lean counterexample and the sharp amended theorem in [`DiscreteCompactifications.lean`](Papers/arxiv_2112_07821/DiscreteCompactifications.lean).

## Section-to-Module Mapping

| Module | Source section (`main.tex`) | Mathematical contents |
|:--- |:--- |:--- |
| [`BooleanAlgebras.lean`](Papers/arxiv_2112_07821/BooleanAlgebras.lean) | Section 2 (lines 129–239) | Clopen Boolean subalgebra `clopenSubalgebra` (`≃o Clopens X`), $G$-commensurated subsets `IsCommensurated` and `commensuratedSubalgebra`, quotient ends algebra `CommensuratedEnds G X` modulo finite symmetric difference (with nontrivial witness on $\mathbb{Z}$), algebraic/complement/order laws of Boolean algebras, uniqueness of the two-element Boolean algebra `Bool`, contravariant clopen pullbacks `clopensComap` and `clopensOrderIsoOfHomeomorph`, and connectedness iff `Clopens X ≃o Bool`. |
| [`StoneSpaces.lean`](Papers/arxiv_2112_07821/StoneSpaces.lean) | Section 3 (lines 240–499) | `IsStoneSpace`, compactness via `HasFiniteInterProp`, equivalence of total disconnectedness and zero-dimensionality on locally compact Hausdorff spaces, `SatisfiesFPP` and generated filters `pfilterGenerated`, four-way `List.TFAE` for ultrafilters (`ultrafilter_tfae`) and `Bool`-homomorphism characterizations, Stone spectrum basis/clopen properties, closures of principal ultrafilters on $\mathcal{P}(X)$, contravariant functoriality `stoneSpectrumComap`, Cantor cube cylinders `zeroCyl`/`oneCyl`, closedness of `homSet B`, and the homeomorphism `homSetHomeomorphStoneSpectrum : homSet B ≃ₜ StoneSpectrum B`. |
| [`StoneRepresentations.lean`](Papers/arxiv_2112_07821/StoneRepresentations.lean) | Section 4 (lines 500–534) | Stone's representation theorem for Boolean algebras (`stoneRepresentationBooleanAlgebra : B ≃o Clopens (StoneSpectrum B)`), clopen point ultrafilters and singleton intersections (`sInter_clopenUltrafilter_eq_singleton`), Stone's representation theorem for Stone spaces (`stoneRepresentationStoneSpace : X ≃ₜ StoneSpectrum (Clopens X)`), isomorphism–homeomorphism equivalences (`nonempty_orderIso_iff_nonempty_stoneSpectrum_homeomorph`, `nonempty_homeomorph_iff_nonempty_clopens_orderIso`), and nontrivial witnesses on `Bool × Bool` and `ℕ → Bool`. |
| [`BooleanRingSpectrum.lean`](Papers/arxiv_2112_07821/BooleanRingSpectrum.lean) | Section 5 (lines 535–630) | Finite-sum description of `Ideal.span`, Krull's maximal-ideal theorem, Zariski basic opens and quasi-compactness of `PrimeSpectrum R`, characteristic-$2$ and commutativity of Boolean rings, clopen basic opens of idempotents, Stone-space structure of `PrimeSpectrum R`, operations on `AsBoolRing B` and `AsBoolAlg R`, order-to-ring ideal correspondence `idealOfOrderIdeal`, clopen exhaustion by basic opens, and the homeomorphism `primeSpectrumAsBoolRingHomeomorphStoneSpectrum : PrimeSpectrum (AsBoolRing B) ≃ₜ StoneSpectrum B`. |
| [`DiscreteCompactifications.lean`](Papers/arxiv_2112_07821/DiscreteCompactifications.lean) | Section 6 (lines 631–753) | Point ultrafilters `pointUltrafilter`, `SeparatesPoints`, sharp singleton-membership criteria (`∀ x, {x} ∈ ℬ`) for discreteness and `IsHausdorffCompactification`, end compactifications, finite–cofinite subalgebra `finiteCofiniteSubalgebra` and compactification equivalence with `OnePoint X` for infinite discrete $X$, filter convergence `PFilterConverges` and pushforward filters `pushforwardPFilter`, universal property of `StoneSpectrum (Set X)` and homeomorphisms of `StoneCech X` with `StoneSpectrum (Set X)`, `homSet (Set X)`, and `PrimeSpectrum (AsBoolRing (Set X))`, non-metrizability of `StoneCech X` for infinite discrete $X$, classification of totally disconnected compactifications, domination equivalence `ℬ_Z ≤ ℬ_Y`, and formal counterexamples for all seven Section 6 statement discrepancies. |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2112_07821'
lake exe axioms --module 'Papers.arxiv_2112_07821'
```
