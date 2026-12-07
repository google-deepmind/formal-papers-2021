# Causality in Higher Order Process Theories (`arXiv:2107.14581v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matt Wilson and Giulio Chiribella, *Causality in Higher Order Process
Theories*, under standard Lean axioms.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source of Matt Wilson
and Giulio Chiribella, *Causality in Higher Order Process Theories*, `arXiv:2107.14581v2`
(`main_matt_29072021.tex`), together with the corresponding
counterexamples and amended theorems formalized under standard Lean axioms in
`Papers/arxiv_2107_14581/`.

---

### 1. Section 4.1, Theorem 2 (`main_matt_29072021.tex`, lines 470–474): Injective Dualisation and Triviality

- **Compiled statement**: *"A HOPT $\mathcal{C}$ with injective dualisation is causal if and only
  if it is trivial, that is, if and only if $|\mathcal{C}(A, B)| = 1$ for all objects
  $A, B \in o(\mathcal{C})$."*
- **Issue**: The forward proof shows that for any two states $\rho, \sigma \in \mathcal{C}(I, A)$,
  causality of $A \Rightarrow I$ implies $d_A \circ \rho = d_A \circ \sigma$, and injectivity of
  $d_A$ implies $\rho = \sigma$. This establishes *at most one* morphism in each hom-set
  (`Subsingleton (A ⟶ B)`), not *existence* of a morphism (`Nonempty (A ⟶ B)`).
- **Counterexample (`Papers/arxiv_2107_14581/Causality.lean`)**:
  `Papers.arxiv_2107_14581.theorem2_counterexample` constructs `SubsingletonTypeCat` (the full
  monoidal closed subcategory of `Type` on subsingleton types). Every object has a unique morphism
  to `PUnit` (`IsCausalCategory SubsingletonTypeCat`), enough effects hold, and dualisation is
  injective (`HasInjectiveDualisation SubsingletonTypeCat`), yet
  `SubsingletonTypeCat.of PUnit ⟶ SubsingletonTypeCat.of PEmpty` is empty. Conversely,
  `Papers.arxiv_2107_14581.discreteZ_subsingleton_hom` and
  `Papers.arxiv_2107_14581.discreteZ_not_isCausalCategory` show on `DiscreteZObj` that
  `∀ A B, Subsingleton (A ⟶ B)` alone does not imply `IsCausalCategory C` unless effects exist.
- **Amended theorems (`Papers/arxiv_2107_14581/Causality.lean`)**:
  - `Papers.arxiv_2107_14581.subsingleton_hom_of_isCausalCategory`: under
    `HasInjectiveDualisation C` and `IsCausalCategory C`, `Subsingleton (A ⟶ B)` holds for all
    `A, B`.
  - `Papers.arxiv_2107_14581.isCausalCategory_iff_subsingleton_hom`: under
    `HasInjectiveDualisation C`,
    `IsCausalCategory C ↔ (∀ A, Nonempty (A ⟶ 𝟙_ C)) ∧ ∀ A B, Subsingleton (A ⟶ B)`.
  - `Papers.arxiv_2107_14581.isCausalCategory_iff_unique_hom_of_isStarAutonomous`: under the
    stronger hypothesis `IsStarAutonomous C` (noted in line 476), the literal equivalence
    `IsCausalCategory C ↔ ∀ A B, Nonempty (Unique (A ⟶ B))` holds, because invertible $d_A$
    transports the unique effect on $A \Rightarrow I$ back to a state of $A$.

---

### 2. Section 4.1, Enough-States Causality Proposition (`main_matt_29072021.tex`, lines 485–486)

- **Compiled statement**: *"In any deterministic HOPT if an object $A$ has enough states then it
  must be causal, i.e. there can be only one effect $A \rightarrow I$."*
- **Issue**: For any two effects $e_1, e_2 \in \mathcal{C}(A, I)$, determinism gives
  $e_1 \circ \rho = 1 = e_2 \circ \rho$ for every state $\rho \in \mathcal{C}(I, A)$, so the
  enough-states implication yields $e_1 = e_2$ (`Subsingleton (A ⟶ 𝟙_ C)`). However, if
  $\mathcal{C}(I, A)$ and $\mathcal{C}(A, I)$ are both empty, `HasEnoughStates A` can hold while
  `A` has zero effects rather than one.
- **Counterexample (`Papers/arxiv_2107_14581/Causality.lean`)**:
  `Papers.arxiv_2107_14581.enoughStates_causal_counterexample` uses the thin $\mathbb{Z}$-graded
  closed symmetric monoidal category `DiscreteZObj` (objects $n \in \mathbb{Z}$, a single morphism
  $m \to n$ iff $m = n$, unit $0$, tensor $m + n$, internal hom $n - m$). `DiscreteZObj` is
  deterministic, $*$-autonomous, and has no correlations with single-state objects, and every
  object satisfies `HasEnoughStates`, yet for $A = \langle 1 \rangle$ the effect set
  $\mathcal{C}(\langle 1 \rangle, \langle 0 \rangle)$ is empty (`¬ IsCausalObj ⟨1⟩`).
- **Amended theorems (`Papers/arxiv_2107_14581/Causality.lean`)**:
  - `Papers.arxiv_2107_14581.subsingleton_effect_of_hasEnoughStates`: under `IsDeterministic C`
    and `HasEnoughStates A`, `Subsingleton (A ⟶ 𝟙_ C)`.
  - `Papers.arxiv_2107_14581.isCausalObj_of_hasEnoughStates`: adding `Nonempty (A ⟶ 𝟙_ C)` gives
    `IsCausalObj A`.

---

### 3. Section 4.3 & Appendix G, Tensor Product vs. Bipartite Processes (`main_matt_29072021.tex`, lines 554–560 and 810–823)

- **Compiled statement**: *"Let $\mathcal{C}$ be a deterministic HOPT with no interaction with
  single-state objects. If $A$ and $B$ are causal and
  $(A \Rightarrow B) \otimes (B \Rightarrow A) \rightarrow (A \otimes B) \Rightarrow (B \otimes A)$
  is an isomorphism, then $A$ and $B$ are single-state objects."*
- **Issue**: In Appendix G (`figs/trivial1_a.tikz`, lines 818–822), constructing the constant
  state $\kappa' \in \mathcal{C}(I, A)$ to which every state $\rho \in \mathcal{C}(I, A)$ is equal
  requires plugging an auxiliary state $\kappa \in \mathcal{C}(I, B)$ into the swapped identity.
  Moreover, even when $\mathcal{C}(I, B)$ is inhabited, the argument shows `Subsingleton (I ⟶ A)`
  rather than `Nonempty (I ⟶ A)` unless $\mathcal{C}(I, A)$ is also inhabited.
- **Counterexample (`Papers/arxiv_2107_14581/NoSignalling.lean`)**:
  `Papers.arxiv_2107_14581.swapTriviality_counterexample` takes $A = B = \mathrm{PEmpty}$ in
  `SubsingletonTypeCat`: `SubsingletonTypeCat` is deterministic, causal, and has no correlations
  with single-state objects, and `parManipCSMC A B B A` is an isomorphism between singleton objects,
  while $\mathcal{C}(I, A) = \mathcal{C}(I, B) = \emptyset$.
- **Amended theorems (`Papers/arxiv_2107_14581/NoSignalling.lean`)**:
  - `Papers.arxiv_2107_14581.subsingleton_state_of_isIso_parManip_swap`: adding
    `Nonempty (𝟙_ C ⟶ B)` yields `Subsingleton (𝟙_ C ⟶ A)`.
  - `Papers.arxiv_2107_14581.unique_state_of_isIso_parManip_swap`: adding both
    `Nonempty (𝟙_ C ⟶ A)` and `Nonempty (𝟙_ C ⟶ B)` yields
    `Nonempty (Unique (𝟙_ C ⟶ A)) ∧ Nonempty (Unique (𝟙_ C ⟶ B))`.

---

### 4. Section 5, Theorem 8 (`main_matt_29072021.tex`, lines 627–634): Double-Dual Codomain Typo

- **Compiled statement**: *"Let $(\mathcal{C}, \mathcal{C}_1)$ be a tight HOPT. If (1) for all
  objects $A \in \mathcal{C}_1$ the canonical morphism $d_A: A \rightarrow [I \Rightarrow (I
  \Rightarrow A)]$ is an isomorphism, and (2) the monoidal product $\otimes: \mathcal{C} \times
  \mathcal{C} \rightarrow \mathcal{C}$ preserves equivalence of double duals, then $\mathcal{C}$ is
  $*$-autonomous with dualising object $I$."*
- **Issue**: Item (1) writes $[I \Rightarrow (I \Rightarrow A)]$ in place of the double dual
  $[(A \Rightarrow I) \Rightarrow I]$ defined in Definition 14 (lines 592–594) and summarized in
  Section 1 (line 184) and line 626. In every closed symmetric monoidal category, the canonical
  double unit-hom map $A \to (I \Rightarrow (I \Rightarrow A))$ is automatically an isomorphism.
- **Counterexample (`Papers/arxiv_2107_14581/StarAutonomy.lean`)**:
  `Papers.arxiv_2107_14581.theorem8_literal_counterexample` considers $(\mathsf{Type}, \top)$:
  it is a tight CSMC, `unitDoubleIhomMap A : A ⟶ (𝟙_ Type ⟶[Type] (𝟙_ Type ⟶[Type] A))` is an
  isomorphism for every type $A$, and the Cartesian product $\times$ preserves equivalence with
  double duals (`IsDoubleDualEquiv X ↔ Nonempty (Unique X)` in `Type`), yet `Type` is not
  $*$-autonomous (`Bool` is not isomorphic to `((Bool → PUnit) → PUnit)`).
- **Amended theorems (`Papers/arxiv_2107_14581/StarAutonomy.lean`)**:
  - `Papers.arxiv_2107_14581.isStarAutonomous_of_isTightCSMC` and
    `Papers.arxiv_2107_14581.isStarAutonomous_of_isEssentiallyTightCSMC`: replacing item (1) with
    `∀ A, P A → IsDoubleDualEquiv A` ($d_A : A \to ((A \Rightarrow I) \Rightarrow I)$ invertible)
    yields `IsStarAutonomous C`.

---

### 5. Appendix J, Enough-States Restatement of Theorem 9 (`main_matt_29072021.tex`, lines 903–910)

- **Compiled statement**: Whereas Theorem 9 in Section 6 (lines 648–655) assumes $A$ and $A'$ are
  *causal* and canonically equivalent to their double duals (and holds unconditionally as stated),
  the restatement in Appendix J (lines 903–910) replaces causality of $A$ and $A'$ with *"A and
  A' each have enough states and are canonically equivalent to their double duals"*.
- **Issue**: As in Item 2 above, `HasEnoughStates` in a deterministic CSMC does not ensure that
  effects on $A$ or $A'$ exist (`Nonempty (A ⟶ 𝟙_ C)`, `Nonempty (A' ⟶ 𝟙_ C)`), which the proof in
  Appendix J uses so that $A' \Rightarrow I$ and $A \Rightarrow I$ are single-state objects.
- **Counterexample (`Papers/arxiv_2107_14581/StrongNoSignalling.lean`)**:
  `Papers.arxiv_2107_14581.appendixJ_literal_counterexample` instantiates `DiscreteZObj` with
  $A = \langle 1 \rangle$ and $A' = \langle 2 \rangle$: `DiscreteZObj` is deterministic,
  $*$-autonomous (so $\otimes$ preserves double-dual equivalence and $A, A'$ satisfy
  `IsDoubleDualEquiv`), and has no correlations with single-state objects, and $A, A'$ satisfy
  `HasEnoughStates`. Yet for $X = \langle -1 \rangle$, $(A \Rightarrow A') \otimes X$ has grade
  $(2 - 1) + (-1) = 0 = I$ (admitting a bipartite state $m : I \to (A \Rightarrow A') \otimes X$),
  whereas $\mathcal{C}(I, X) = \mathcal{C}(\langle 0 \rangle, \langle -1 \rangle) = \emptyset$, so
  no marginal state $m' : I \to X$ exists (`¬ HasNoSignallingStates (A ⟶[DiscreteZObj] A')`).
- **Amended theorems (`Papers/arxiv_2107_14581/StrongNoSignalling.lean`)**:
  - `Papers.arxiv_2107_14581.hasNoSignallingStates_ihom`: Section 6 Theorem 9 proved directly as
    stated for causal $A, A'$.
  - `Papers.arxiv_2107_14581.hasNoSignallingStates_ihom_of_hasEnoughStates`: Appendix J theorem
    proved with `HasEnoughStates A`, `HasEnoughStates A'`, `Nonempty (A ⟶ 𝟙_ C)`, and
    `Nonempty (A' ⟶ 𝟙_ C)`.

## Source & Attribution

- **Title**: *Causality in Higher Order Process Theories*
- **Author(s)**: Matt Wilson, Giulio Chiribella
- **Copyright**: Copyright © 2021 Matt Wilson, Giulio Chiribella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.14581 (`arXiv:2107.14581v2`); DOI: https://doi.org/10.4204/EPTCS.343.12; EPTCS 343, 2021, pp. 265-300
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, theorems, corollaries, diagrammatic identities, and counterexamples
  from Sections 1–6 and Appendices A–J of `arXiv:2107.14581v2` (`main_matt_29072021.tex` and
  `figs/*.tikz`) are formalized under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with no `sorry`s and no additional axiomatized pillars.
- Five discrepancies in the compiled preprint—concerning missing nonemptiness hypotheses in
  Theorem 2, the Section 4.1 enough-states proposition, Theorem 5 (`SWAP` triviality), and the
  Appendix J restatement of Theorem 9, as well as the codomain typo `[I ⇒ (I ⇒ A)]` in Theorem 8—are
  witnessed by concrete counterexamples (`SubsingletonTypeCat`, `DiscreteZObj`, `(Type, ⊤)`) and
  resolved by sharp amended theorems; see `## Formalization Notes`.
- Every theorem is additionally instantiated jointly on a concrete higher-order causal category
  `Caus ℚ (FinMatCat ℚ)` and its tight subcategory `TightCausCat` over positive-dimensional
  rational matrices (`FinMatCat.lean`).

## Module Map

- Root umbrella: [`Papers/arxiv_2107_14581.lean`](Papers/arxiv_2107_14581/)
- [`HOPT.lean`](Papers/arxiv_2107_14581/HOPT.lean): Section 2.2 (`HigherOrderProcessTheory`, `insertMap`,
  `staticStateEquiv`), Appendix A (`staticState_comp`, `staticState_tensor`, `compManip_assoc`,
  `compManip3`, `compManip_id_right`/`left`, `homMap`, `isIso_homMap`), Theorem 1 & Appendix B
  (`partialInsert`, `curry`, `toMonoidalClosed`, `ofMonoidalClosed`, `hopt_iff_monoidalClosed`),
  and concrete models `typeHOPT` and `zmod2ActionHOPT`.
- [`Causality.lean`](Papers/arxiv_2107_14581/Causality.lean): Section 4.1 (`IsDeterministic`, `IsCausalObj`,
  `IsCausalCategory`, `HasEnoughEffects`, `HasEnoughStates`, `HasInjectiveDualisation`,
  `IsStarAutonomous`, `HasNoCorrelationsWithSingleState`), Appendix D
  (`injectiveDualisation_of_hasEnoughEffects`), and Formalization notes 1–2 (`SubsingletonTypeCat`,
  `DiscreteZObj`, `theorem2_counterexample`, `isCausalCategory_iff_subsingleton_hom`,
  `isCausalCategory_iff_unique_hom_of_isStarAutonomous`, `enoughStates_causal_counterexample`,
  `isCausalObj_of_hasEnoughStates`).
- [`NoSignalling.lean`](Papers/arxiv_2107_14581/NoSignalling.lean): Section 4.2 (`IsNonSignalling`, `sigDotBox`,
  `nonSignalling_sigDotBox` [Theorem 4], `bipartiteDynamic`, `bipartite_nonSignalling`), Section 4.3
  & Appendix G (`parManipCSMC`), and Note 3 (`swapTriviality_counterexample`,
  `subsingleton_state_of_isIso_parManip_swap`, `unique_state_of_isIso_parManip_swap` [Theorem 5]).
- [`Toolbox.lean`](Papers/arxiv_2107_14581/Toolbox.lean): Section 2.3 (`GeneratedByHOPT`, `IsTightCSMC`,
  `IsEssentiallyTightCSMC`, `HigherOrderProcessTheory.IsTight`), Section 3 (`dynamicComb`,
  `combSupermap`, `CircuitSkeleton`, `GeneralCircuitSkeleton`, `dagSkeleton5`), Appendix C
  (`existsUnique_doubleDualMap`, `liftingMap`, `existsUnique_liftingMap`, `staticCurry`,
  `existsUnique_staticCurry`), Appendix E (`curryDelta`, `staticCurryIso`, `staticCurrySwap`), and
  Section 5 definitions (`IsDoubleDualEquiv`, `HasAdjointDynamics`, `PreservesDoubleDualEquiv`).
- [`HOCC.lean`](Papers/arxiv_2107_14581/HOCC.lean): Section 4.2 Theorem 3 & Appendix F (`dualEffects`, `biDualStates`,
  `PrecausalCategory`, `IsFirstOrderCausal`, `IsFlatStateSet`, `Caus`, `causHOPT`,
  `caus_isDeterministic`, `caus_isStarAutonomous`, `Caus.singleState_eq_smul_coDiscard`,
  `caus_causal_process_mem_dualEffects_prodRaw`, `causal_dual_factor`,
  `caus_hasNoCorrelationsWithSingleState`, `caus_hopt_and_noCorrelations`).
- [`StarAutonomy.lean`](Papers/arxiv_2107_14581/StarAutonomy.lean): Section 5 & Appendix H (`unitIhomIso`,
  `liftingMap_eq_of_doubleDualMap`, `doubleDualMap_eq_of_liftingMap_unit`,
  `hasAdjointDynamics_forall_iff_unit`, `hasAdjointDynamics_unit_iff_isDoubleDualEquiv`,
  `hasAdjointDynamics_forall_iff_isDoubleDualEquiv`, `hasAdjointDynamics_forall_iff_isStarAutonomous`
  [Theorem 6]), Theorem 7 & Appendix I (`isDoubleDualEquiv_dual`, `mMap`, `mIso`,
  `doubleDualMap_ihom_eq`, `preservesDoubleDualEquiv_ihom_of_tensor`), and Theorem 8 & Note 4
  (`unitDoubleIhomMap`, `theorem8_literal_counterexample`, `isDoubleDualEquiv_of_generatedByHOPT`,
  `isStarAutonomous_of_isTightCSMC`, `isStarAutonomous_of_isEssentiallyTightCSMC`).
- [`StrongNoSignalling.lean`](Papers/arxiv_2107_14581/StrongNoSignalling.lean): Section 6 & Appendix J (`HasNoSignallingStates`,
  `alphaMap`, `isIso_alphaMap`, `alphaMap_csmcEps`, `exists_state_effect_ihom`,
  `hasNoSignallingStates_ihom` [Theorem 9], `supermap_marginal_eq`), Section 1 tight-HOPT
  corollaries (`tight_nonSignalling_sigDotBox`, `IsTightCSMC.nonSignalling_sigDotBox`,
  `tight_hasNoSignallingStates_ihom`, `IsTightCSMC.hasNoSignallingStates_ihom`,
  `tight_supermap_marginal_eq`, `IsTightCSMC.supermap_marginal_eq`), and Note 5
  (`appendixJ_literal_counterexample`, `hasNoSignallingStates_ihom_of_hasEnoughStates`,
  `supermap_marginal_eq_of_hasEnoughStates`).
- [`FinMatCat.lean`](Papers/arxiv_2107_14581/FinMatCat.lean): Positive-dimensional matrix category `FinMatCat k`,
  `instPrecausalCategoryFinMatCat`, classical bit witness `bitCausObj` and `bitChannelObj`, tight
  subcategory `TightCausCat` (`tightCausCat_joint_benchmark`), and
  `caus_finMatCat_joint_benchmark`.
- `## Formalization Notes`: Detailed log of formalization notes, counterexamples, and amended theorems.
