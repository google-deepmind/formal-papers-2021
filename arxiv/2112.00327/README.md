# Well-Ordered Flag Spaces as Functors of Points

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Nathaniel Gallup**, *Well-Ordered Flag Spaces as Functors of Points* (`arXiv:2112.00327v1`, <https://arxiv.org/abs/2112.00327>).

## Formalization Notes

The notes below record six statement discrepancies and edge-case hypotheses in compiled `AG_Paper.tex` (`arXiv:2112.00327v1`), together with compiling counterexamples and sharp amended statements inside `namespace Papers.arxiv_2112_00327`.

---

### 1. Forward Implication in Filtered Colimits of Sets (Proposition 2)

- **Source location**: `AG_Paper.tex`, Section 2, Proposition 2, lines 371–397 (`arXiv:2112.00327v1`).
- **Note**: The proposition states without hypotheses on transition maps that a cocone $(X, \eta)$ over a small filtered diagram $\mathcal{D} : \mathbf{I} \to \mathbf{Set}$ is a colimit if and only if `(FC1)` every leg $\eta_i$ is injective and `(FC2)` the images of $\eta_i$ jointly cover $X$. As noted on line 385, only the reverse implication `(FC1) ∧ (FC2) ⇒ IsColimit` is proved and used later in the paper; the forward implication `IsColimit ⇒ (FC1)` requires injective transition maps $\mathcal{D}(f)$. Indeed, on the two-element poset $0 \le 1$ (`Fin 2`), the diagram sending $0 \mapsto \mathrm{Bool}$, $1 \mapsto \mathrm{Unit}$, and $(0 \to 1)$ to the constant map has colimit $\mathrm{Unit}$, whose leg at $0$ is not injective.
- **Lean counterexample**: `Papers.arxiv_2112_00327.CategoryTheory.Limits.Types.FilteredColimit.exists_filtered_isColimit_not_injective_ι` (`Papers/arxiv_2112_00327/Background/Algebra.lean`).
- **Amended statements**:
  - Unconditional reverse direction used in the paper: `Papers.arxiv_2112_00327.CategoryTheory.Limits.Types.FilteredColimit.nonempty_isColimit_of_injective_and_iUnion_range` (`Papers/arxiv_2112_00327/Background/Algebra.lean`).
  - Full equivalence under injective transition maps: `Papers.arxiv_2112_00327.CategoryTheory.Limits.Types.FilteredColimit.nonempty_isColimit_iff_of_injective_map` (`Papers/arxiv_2112_00327/Background/Algebra.lean`).

---

### 2. Greatest Element and Ring Nontriviality in $I$-Flag Relative-Position Theorems

- **Source location**: `AG_Paper.tex`, Subsection 7.3 (line 1849), Subsections 8.1–8.3 (the relative-position orbits theorem, its vector-space corollary, the Bruhat decomposition theorem, the general linear Bruhat decomposition theorem, and its ring corollary, lines 2027–2151), Lemma 17, Corollary 6, Proposition 25, and Main Theorem 2 / Theorem 20 (`arXiv:2112.00327v1`).
- **Note**:
  1. By Proposition 15 / Corollary 6 (`AG_Paper.tex`, line 1419; formalized as `Module.IFlag.exists_greatest_eq_top`), if $M \ne 0$ admits an $I$-flag, then $I$ must possess a greatest element $1_I$ (`[OrderTop I]`) with $F_{1_I} = M$. For a well-ordered set without a greatest element such as $I = \omega = \mathbb{N}$ over a nontrivial commutative ring $R$, the free module $R^{\oplus \mathbb{N}_s}$ has rank $|\mathbb{N}_s|$, yet $\mathrm{Fl}_{\mathbb{N}}(R^{\oplus \mathbb{N}_s})$ and $\mathrm{CRP}^{\mathrm{free}}_{\mathbb{N}}(R^{\oplus \mathbb{N}_s})$ are empty while $\mathrm{Perm}(\mathbb{N}_s)$ is nonempty (`1 ∈ Perm(ℕ_s)`), so the standard flag $E$ on line 1849 and the orbit bijection with $\mathrm{Perm}(I_s)$ on line 2028 require `[OrderTop I]`. This `[OrderTop I]` hypothesis also propagates to Main Theorem 2 / Theorem 20 (`functorialBruhatDecomposition`) and Proposition 25 (the quotient identification of Schubert cells) via the standard flag basepoint. (By contrast, the pure matrix Bruhat decompositions over fields and $k$-functors on lines 2155–2187 hold for arbitrary well-ordered $I$ without `[OrderTop I]`.)
  2. Over a zero ring (`Subsingleton R`) when $|I_s| \ge 2$ (e.g. $I = \mathrm{Fin}\,3$), every submodule of $R^{\oplus I_s} = 0$ is trivially rank-one free (empty prime spectrum), violating uniqueness of the relative-position match in $\mathrm{CRP}^{\mathrm{free}}_I$ and collapsing all flags and matrices to a single element while $|\mathrm{Perm}(I_s)| \ge 2$; thus Lemma 17, Corollary 6, and the bijections with $\mathrm{Perm}(I_s)$ require `[Nontrivial R]` when $|I_s| \ge 2$. (In addition, line 2117 writes "vector space of rank $|I_s|$" where Section 8.3's setup on line 2114 is a free $R$-module of rank $|I_s|$.)
- **Lean counterexamples**:
  - Empty $I$-flags and relative-position pairs for $I = \mathbb{N}$: `Papers.arxiv_2112_00327.Module.IFlag.isEmpty_nat` (`Papers/arxiv_2112_00327/Filtration/Basic.lean`) and `Papers.arxiv_2112_00327.isEmpty_crpFree_nat` (`Papers/arxiv_2112_00327/Bruhat/Decomposition.lean`).
  - Empty `CRPFree` / non-bijection over `Subsingleton R`: `Papers.arxiv_2112_00327.isEmpty_crpFree_of_subsingleton_ring` (`Papers/arxiv_2112_00327/Bruhat/Decomposition.lean`) and `Papers.arxiv_2112_00327.glMatrixRelativeSet_eq_empty_of_subsingleton` (`Papers/arxiv_2112_00327/Bruhat/Functorial.lean`).
- **Amended statements**: `Papers.arxiv_2112_00327.crpFreeOrbitEquivPerm`, `Papers.arxiv_2112_00327.bruhatDecompositionEquivPerm`, `Papers.arxiv_2112_00327.generalLinearBruhatEquivPerm` (`Papers/arxiv_2112_00327/Bruhat/Decomposition.lean`), `Papers.arxiv_2112_00327.generalLinearBruhatOverRing`, and `Papers.arxiv_2112_00327.AlgebraicGeometry.functorialBruhatDecomposition` (`Papers/arxiv_2112_00327/Bruhat/Functorial.lean`), together with `[OrderTop I]`-free `Papers.arxiv_2112_00327.generalLinearBruhatOverField` (`Papers/arxiv_2112_00327/Bruhat/Functorial.lean`).

---

### 3. Zero-Algebra Evaluation in Functorial Subfunctor Disjointness

- **Source location**: `AG_Paper.tex`, Subsection 8.4 (the functorial general linear Bruhat decomposition theorem and Main Theorem 2 / Theorem 20, lines 2182–2214) and Section 10 (lines 2721–2723 and 2749–2751, `arXiv:2112.00327v1`).
- **Note**: Line 2182 recalls subfunctor disjointness as $Y(R) \cap Z(R) = \emptyset$ for *every* commutative $k$-algebra $R$ (`CategoryTheory.Subfunctor.IsPointwiseDisjoint`). However, the terminal zero $k$-algebra $R = 0$ (`zeroAlg k`) is an object of $k\text{-}\mathbf{Alg}$ (needed in `(FP1)` for $n = 0$), and over $R = 0$ both $\mathrm{GL}_{I_s}(0)$ and $\mathrm{Fl}_I(0)$ are singletons with $(B \sigma B)(0) = \mathrm{sh}(B \sigma B)(0) = \mathrm{GL}_{I_s}(0)$ and $X^\circ_\sigma(0) = \mathrm{Fl}_I(0)$ for every $\sigma \in \mathrm{Perm}(I_s)$. The proof on lines 2190–2194 invokes disjointness of $B(S \otimes_R T) \sigma B(S \otimes_R T)$ and $B(S \otimes_R T) \tau B(S \otimes_R T)$ for fppf extensions $R \to S$ and $R \to T$, which holds precisely when $S \otimes_R T$ (equivalently $R$, by faithful flatness) is nontrivial (`CategoryTheory.Subfunctor.IsSheafDisjoint`, equivalent to $Y \sqcap Z$ sheafifying to the empty fppf sheaf).
- **Lean counterexamples**: `Papers.arxiv_2112_00327.AlgebraicGeometry.exists_ne_not_isPointwiseDisjoint_fppfBruhatDoubleCosetSubfunctor` and `Papers.arxiv_2112_00327.AlgebraicGeometry.exists_ne_not_isPointwiseDisjoint_schubertCellSubfunctor` (`Papers/arxiv_2112_00327/Bruhat/Functorial.lean`).
- **Amended statements**: `Papers.arxiv_2112_00327.AlgebraicGeometry.functorialGeneralLinearBruhatDecomposition` and `Papers.arxiv_2112_00327.AlgebraicGeometry.functorialBruhatDecomposition` (`Papers/arxiv_2112_00327/Bruhat/Functorial.lean`), and `Papers.arxiv_2112_00327.AlgebraicGeometry.bruhatClosureNat_covered_by_disjoint_bruhatCellNat` and `Papers.arxiv_2112_00327.AlgebraicGeometry.schubertSubfunctorNat_covered_by_disjoint_schubertQuotientCellNat` (`Papers/arxiv_2112_00327/Schubert/Closure.lean`).

---

### 4. Row and Column Intervals in the Definition of $Y_\sigma$

- **Source location**: `AG_Paper.tex`, Section 10, line 2654 vs. the lemma on stability of $Y_\sigma$ under $B$-multiplication (line 2682) and the proposition that $Y_\sigma$ contains the closure of the Schubert cell (lines 2694–2700, `arXiv:2112.00327v1`).
- **Note**: On line 2654, the determinantal subfunctor $Y_\sigma \subseteq \mathrm{GL}_{\mathbb{N}}$ is written with row/column subsets $P \subseteq [1, p]$ and $Q \subseteq [q, \infty)$ alongside $\ell > r_{\ge p, q}(\sigma)$. However, $r_{\ge p, q}(\sigma) = |\{ j \le q \mid \sigma(j) \ge p \}|$ (defined in Section 9, line 2304) counts entries in the **lower-left** region $[p, \infty) \times [1, q]$, and the immediately following proofs on lines 2682 and 2698–2700 identify these minors with the $\ell$-th exterior power of $\pi_p \circ g \circ \iota_q : \mathrm{Span}(e_j \mid j \le q) \to \mathrm{Span}(e_i \mid i \ge p)$, i.e. $P \subseteq [p, \infty)$ and $Q \subseteq [1, q]$ ($P \subseteq [p, \infty)$ and $Q \subseteq [0, q]$ in `0`-indexed `ℕ`). Under the literal swapped bounds $P \subseteq [0, p]$ and $Q \subseteq [q, \infty)$ over any nontrivial commutative ring $k$, taking $\sigma = 1$, $p = 1$, $q = 0$, $\ell = 1 > 0 = r_{\ge 1, 0}(1)$, and $P = Q = \{0\}$ forces the $(0, 0)$-entry of every $g \in Y_1(k)$ to vanish, so $1 \notin Y_1(k)$ (contradicting $\sigma \in Y_\sigma$ on line 2698 and $B 1 B \subseteq Y_1 \iff 1 \le 1$ on line 2694).
- **Lean counterexample**: `Papers.arxiv_2112_00327.AlgebraicGeometry.one_notMem_ySubfunctorLiteralSwapped` (`Papers/arxiv_2112_00327/Schubert/Determinantal.lean`).
- **Amended definition and theorems**: `Papers.arxiv_2112_00327.AlgebraicGeometry.ySubfunctor`, `Papers.arxiv_2112_00327.AlgebraicGeometry.mul_mem_ySubfunctor` (`Papers/arxiv_2112_00327/Schubert/Determinantal.lean`), and `Papers.arxiv_2112_00327.AlgebraicGeometry.bruhatCellNat_le_ySubfunctor_iff` (`Papers/arxiv_2112_00327/Schubert/Closure.lean`).

---

### 5. Nonemptiness of $I$ in Main Theorem 1 / Theorem 15 ($\mathrm{Fl}_I$ is an fppf Sheaf)

- **Source location**: `AG_Paper.tex`, Section 1 (Main Theorem 1) and Section 6 (Theorem 15, `arXiv:2112.00327v1`).
- **Note**: The theorem states that $\mathrm{Fl}_I$ is an fppf sheaf for an arbitrary well-ordered set $I$. However, an $I$-flag requires $I$ to be nonempty (`Nonempty I`, since a poset filtration has a least element), so for $I = \emptyset$ we have $\mathrm{Fl}_\emptyset(R) = \emptyset$ for every $k$-algebra $R$—including the terminal zero $k$-algebra $R = 0$ (`zeroAlg k`), where `(FP1)` for $n = 0$ requires $\mathrm{Fl}_I(0)$ to be a singleton. Thus `(FP1)` and the fppf sheaf property fail for $I = \emptyset$, and the formalization adds `[Nonempty I]`.
- **Lean counterexample**: `Papers.arxiv_2112_00327.AlgebraicGeometry.not_satisfiesFP1_flagFunctor_of_isEmpty` (`Papers/arxiv_2112_00327/FlagFunctor/Sheaf.lean`).
- **Amended statements**: `Papers.arxiv_2112_00327.AlgebraicGeometry.satisfiesFP1_flagFunctor`, `Papers.arxiv_2112_00327.AlgebraicGeometry.satisfiesFP2_flagFunctor`, and `Papers.arxiv_2112_00327.AlgebraicGeometry.isFppfSheaf_flagFunctor` (`Papers/arxiv_2112_00327/FlagFunctor/Sheaf.lean`).

---

### 6. Ring Nontriviality in Corollary 1 (Extension of Scalars Preserves Free Rank)

- **Source location**: `AG_Paper.tex`, Section 2, Corollary 1 (`arXiv:2112.00327v1`).
- **Note**: Corollary 1 states that for any ring homomorphism $\varphi : R \to S$ and free $R$-module $F$, $\varphi_! F = S \otimes_R F$ is a free $S$-module of the same rank as $F$. Over the zero ring (`Subsingleton S`), however, `Module.rank S (S ⊗[R] F)` collapses to `0` regardless of the rank of $F$ over $R$ (e.g. for $R = \mathbb{Z}$, $F = \mathbb{Z}$, and $S = 0$, $\mathrm{rank}_R(F) = 1 \ne 0 = \mathrm{rank}_S(S \otimes_R F)$). The formalization adds `[Nontrivial S]`.
- **Amended statements**: `Papers.arxiv_2112_00327.Module.Free.rank_baseChange_eq` and `Papers.arxiv_2112_00327.Module.Free.rank_baseChange_eq'` (`Papers/arxiv_2112_00327/Background/Algebra.lean`).

## Source & Attribution

- **Title**: *Well-Ordered Flag Spaces as Functors of Points*
- **Author(s)**: Nathaniel Gallup
- **Copyright**: Copyright © 2021 Nathaniel Gallup (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2112.00327> (`arXiv:2112.00327v1`); arXiv math.AG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled sections of `arXiv:2112.00327v1` (`AG_Paper.tex`, Sections 2–10) are formalized inside `namespace Papers.arxiv_2112_00327` and exported through `Papers/arxiv_2112_00327.lean` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture hypotheses.

General ring- and module-theoretic prerequisites cited in Section 2 — Kaplansky's theorem on projective modules over local rings and Raynaud–Gruson / Perry descent of projectivity along faithfully flat ring homomorphisms — are imported from `PaperLib/LinearAlgebra/Projective/Kaplansky.lean`, `PaperLib/RingTheory/ProjectiveDescent/MittagLeffler.lean`, and `PaperLib/RingTheory/ProjectiveDescent/FaithfullyFlat.lean`, each proved under standard Lean axioms on canonical `Mathlib` and `TauCeti` carriers (`CommAlgCat`, `Submodule`, `Finsupp`, `Module.Projective`, `Module.FaithfullyFlat`, `IsBaseChange`, `Module.Basis.exteriorPower`, and `AlgebraicGeometry.Spec`).

Six statement hypotheses and index conventions in `arXiv:2112.00327v1` that require adjustment are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`AG_Paper.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2112_00327.lean` | Public re-export of all paper modules |
| §2.1–2.18 (Algebraic & categorical preliminaries) | `Papers/arxiv_2112_00327/Background/Algebra.lean` | Limits, filtered colimits in `Type`, equalizers, adjoints, adapted linear/ring maps, direct summands, projective descent, prime localizations, faithful flatness |
| §2.19–2.20 (Descent & Amitsur complex) | `Papers/arxiv_2112_00327/Background/Descent.lean` | Demazure–Gabriel Lemma 3.14 (`isBaseChange_ker_sub_of_isAdapted`) and exactness of the Grothendieck Amitsur complex (`amitsurComplex_exact`) |
| §2.21–2.24 & §5 ($k$-functors & subfunctors) | `Papers/arxiv_2112_00327/Background/Functors.lean` | $k$-functors (`KFunctor`), coordinate algebras (`coyonedaAlg`), fiber products, open/closed subfunctors, Zariski closures, subfunctor disjointness, field coverings |
| §2.25–2.26 (Zariski & fppf sheaves) | `Papers/arxiv_2112_00327/Background/Sheaves.lean` | Zariski sheaves, fppf coverings, `(FP1)`/`(FP2)` characterization (`isFppfSheaf_iff_satisfiesFP1_and_satisfiesFP2`), scheme representability |
| §2.27–2.28 ($\mathrm{GL}_n$, quotients & ind-schemes) | `Papers/arxiv_2112_00327/Background/Quotients.lean` | Finite $\mathrm{GL}_n$, explicit fppf sheafification of subfunctors, fppf images and group quotients, Orbit–Stabilizer (`orbitStabilizerIso`), right-stabilizer suborbits, ind-schemes (`IsIndScheme.isFppfSheaf`) |
| §3 (The Grassmannian $k$-functor) | `Papers/arxiv_2112_00327/Grassmannian/Sheaf.lean` | $\mathrm{Gr}_I$ for an arbitrary set $I$ (`grassmannianFunctor`) and its direct fppf sheaf proof (`isFppfSheaf_grassmannianFunctor`) |
| §4–5 (Filtrations, almost gradations & $I$-flags) | `Papers/arxiv_2112_00327/Filtration/Basic.lean` | Successor and limit elements, poset filtrations, gradations vs. almost gradations, Examples 8 & 9, intersection filtrations, well-ordered $I$-flags (`Module.IFlag`) |
| §6 (The full flag $k$-functor) | `Papers/arxiv_2112_00327/FlagFunctor/Sheaf.lean` | $\mathrm{Fl}_I$ for a well-ordered set $I$ (`flagFunctor`) and its direct fppf sheaf proof (`isFppfSheaf_flagFunctor`) |
| §7.1–7.2 (Column-finite matrices & $\mathrm{GL}_I$) | `Papers/arxiv_2112_00327/GeneralLinear/Basic.lean` | `ColFiniteMatrix`, ring equivalence with $\mathrm{End}_R(R^{\oplus I})$, ind-affine ind-scheme structures on $\mathrm{Hom}_{I, J}$ and $\mathrm{GL}_I$ |
| §7.3 (General linear actions & standard flag orbit) | `Papers/arxiv_2112_00327/GeneralLinear/Action.lean` | Left $\mathrm{GL}$ actions on $\mathbb{A}^I$, $\mathrm{Gr}_I$, and $\mathrm{Fl}_I$, upper-triangular subgroup functor $B_J$, standard flag stabilizer $B_{I_s}$, fppf orbit isomorphism $\mathcal{F}_I \cong \mathrm{GL}_{I_s} / B_{I_s}$ |
| §8.0 (Relative position of filtrations & flags) | `Papers/arxiv_2112_00327/Bruhat/RelativePosition.lean` | Intersection gradations, constant and constant free relative position, relative-position permutation $w_{F, G} \in \mathrm{Perm}(I_s)$, successively free flags |
| §8.1–8.3 (Module-level Bruhat decompositions) | `Papers/arxiv_2112_00327/Bruhat/Decomposition.lean` | $\mathrm{GL}(M)$-orbits on $\mathrm{CRP}^{\mathrm{free}}_I(M)$, flag Bruhat decomposition (`bruhatDecompositionEquivPerm`), general linear Bruhat decomposition (`generalLinearBruhatEquivPerm`) |
| §8.3–8.4 (Functorial Bruhat decompositions) | `Papers/arxiv_2112_00327/Bruhat/Functorial.lean` | Matrix Bruhat corollaries over rings and fields, functorial Bruhat decompositions for $\mathrm{GL}_{I_s}$ and $\mathrm{Fl}_I$, Schubert cells $X^\circ_\sigma$, quotient identification $X^\circ_\sigma \cong \mathrm{sh}(B \sigma B)/B$ |
| §9 (The infinite Bruhat order) | `Papers/arxiv_2112_00327/BruhatOrder/Basic.lean` | Pointwise/compact-open topology on $\mathrm{Perm}(I)$, infinite-support permutation $\rho$, subset dominance, tableau and upper-left/lower-left region criteria on $\mathrm{Perm}(\mathbb{N})$, finite-or-convergent descending transposition chains |
| §10 (Index specialization & Schubert abbreviations) | `Papers/arxiv_2112_00327/Schubert/Defs.lean` | Canonical order isomorphism $(\omega + 1)_s \simeq \mathbb{N}$ (`0`-indexed) and Section 10 subfunctor abbreviations |
| §10 (Basic open closures & exterior-power minors) | `Papers/arxiv_2112_00327/Schubert/Minors.lean` | Density of nonzero basic opens on domains, flat pullback of Zariski closures, exterior-power minor criterion (`finToNatMinor_eq_zero_iff_exteriorPower_map_eq_zero`), coface ideal descent |
| §10 (Affine representability & Bruhat containment) | `Papers/arxiv_2112_00327/Schubert/AffineClosure.lean` | Adapted support bounds for permutations, affine representability and $B$-bi-invariance of $\overline{B \sigma B}$, flatness of $B$, Bruhat containment $\overline{B \tau B} \subseteq \overline{B \sigma B}$ |
| §10–10.1 (Determinantal subfunctors $Y_\sigma$ & $Y_\sigma / B$) | `Papers/arxiv_2112_00327/Schubert/Determinantal.lean` | Determinantal subfunctors $Y_\sigma$, fppf sheaf and $B$-bi-invariance properties, permutation-matrix Bruhat criterion, closedness of $Y_\sigma / B \subseteq \mathrm{GL}_{\mathbb{N}} / B$ |
| §10–10.1 (Closures of Schubert cells) | `Papers/arxiv_2112_00327/Schubert/Closure.lean` | Equivalence $B \tau B \subseteq Y_\sigma \iff \tau \le \sigma$, field coverings of $Y_\sigma$, $\overline{B \sigma B}$, $Y_\sigma / B$, and $\overline{\mathrm{sh}(B \sigma B) / B}$ by pairwise sheaf-disjoint Bruhat/Schubert cells, non-vacuity over $\mathbb{Z}$ |
