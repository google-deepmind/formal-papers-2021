# A Wells Type Exact Sequence for Non-Degenerate Unitary Solutions of the Yang--Baxter Equation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Valeriy Bardakov and Mahender Singh, *A Wells type exact sequence for
non-degenerate unitary solutions of the Yang--Baxter equation* (`arXiv:2102.12709`; *Homology,
Homotopy and Applications* 24(2) (2022), 401--421).

## Scope

All formalizable definitions, lemmas, propositions, theorems, and corollaries in the compiled
source (`cohomology-extensions-cycle-sets-12July2021.tex`, Sections
1--7) are formalized in `namespace Papers.arxiv_2102_12709` and proved strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom
axioms.

- Two minor source discrepancies — decoupled stabilizer notation in Corollary 4.7 and the omitted
  abelian group requirement on $(X \times S, +)$ in Proposition 7.3 and Corollary 7.4 — are
  documented with formalized counterexamples and repaired statements in
  [Formalization Notes](#formalization-notes).
- Question 2.8 (Section 2.2, line 321: *"What can we say about the homomorphism $\Lambda$ for
  non-trivial linear cycle sets?"*) is an open-ended research question rather than a theorem. As a
  concrete illustration on a nontrivial linear cycle set, `Comparison.lean` constructs explicit
  non-split 2-cocycles on `ZMod4LinearCycleSet` both inside $\ker(\Lambda)$ and outside
  $\ker(\Lambda)$.

## Module Overview

Root module: [`Papers/arxiv_2102_12709.lean`](Papers/arxiv_2102_12709/).

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| `BiGroupoidRack.lean` | §2 (Lemma 2.1, Prop. 2.2) | `biGroupoidMap`, `isYBESolution_biGroupoidMap_iff`, `isYBESolution_biGroupoidMap_snd_iff`, `isNondegenerateYBESolution_biGroupoidMap_iff_exists_rack`, `IsAbelianInnRack`, `isAbelianInnRack_iff_comm_innerAutSubgroup`, `rackToCycleSetOfCommInn` |
| `LinearCycleSet.lean` | §1, §2.1 | `LinearCycleSet`, `LinearCycleSet.toLeftBrace`, `LeftBrace.toLinearCycleSet`, `TrivialLinearCycleSet`, `ZMod4LinearCycleSet`, `LinearCycleSetHom`, `LinearCycleSetEquiv`, `Aut`, `IsCentralSubset`, `CentralExtension`, `Ext` |
| `DynamicalCocycle.lean` | §7 (Prop. 7.1, Cor. 7.2, Rump redundancy, repaired Prop. 7.3 & Cor. 7.4) | `LinearCycleSet.ofAddCommGroup`, `biGroupoidProdOp`, `isCycleSetMul_biGroupoidProdOp_iff`, `isCycleSetMul_dynamicalOp_iff`, `dynamicalCycleSet`, `isLinearCycleSetProd_iff`, `isLinearCycleSetDynamical_iff`, `dynamicalLinearCycleSet`, `not_isLinearCycleSetProd_zeroAdd_counterexample` |
| `Cocycle.lean` | §2.1 (Lemmas 2.3--2.4) | `IsTwoCocycle`, `IsNormalizedTwoCocycle`, `Z2N`, `B2N`, `H2N`, `Z1N`, `CocycleExt`, `isLinearCycleSet_cocycleExt_iff`, `braceBarF`, `isLeftBrace_braceExt_iff` |
| `Cohomology.lean` | §2.1--2.2 (Lemma 2.5, eq. (2.11), Props. 2.6--2.7) | `CocycleExt.centralExtension`, `isTwoCocycle_section`, `isNormalizedTwoCocycle_section_iff`, `sectionCocycleExtEquiv`, `section_sub_isTwoCoboundary`, `extEquivH2N`, `SymGroupH2`, `symGroupH2AddEquivGroupCohomology`, `lambdaHom`, `lambdaGroupCohomologyHom`, `trivialH2NEquiv`, `trivialH2NEquivGroupCohomology` |
| `CohomologyAction.lean` | §3 (Prop. 3.1, Cors. 3.2--3.3), §4 ($\Theta$), §5 (Prop. 5.1) | `AddGroupAut`, `instDistribMulActionH2N`, `h2nMulAutHom`, `card_stabilizer_mul_card_h2n_ge`, `card_h2n_ge_div_card_stabilizer`, `card_bilin_mul_card_stabilizer_mul_card_symGroupH2_ge`, `card_symGroupH2_ge_div_card_bilin_mul_stabilizer`, `wellsMap`, `H2NSemidirect`, `instMulActionH2NSemidirect` |
| `WellsSequence.lean` | §4 (Props. 4.1--4.4, Thm. 4.5, Cor. 4.6, repaired Cor. 4.7), §5 (Lemma 5.2, Thm. 5.3) | `AutA`, `mem_autA_iff_range_inl_invariant`, `exists_aut_eq_cocycleExtMap_iff`, `wellsPsi`, `range_wellsPsi_eq_preimage_zero`, `wellsIota`, `wellsIotaKerEquiv`, `wells_exact_sequence`, `wellsPsi_surjective_of_subsingleton_h2n`, `mem_range_wellsPsi_of_mem_aut_stabilizer`, `mem_range_wellsPsi_of_mem_addGroupAut_stabilizer`, `cocycle1EquivComplement`, `wellsMap_isCocycle₁`, `wellsMap_sub_isCoboundary₁` |
| `GroupWells.lean` | §6 (eq. (6.4), $\mathcal{F} : \mathcal{L} \to \mathcal{A}$) | `instDistribMulActionGroupH2`, `instDistribMulActionSymGroupH2`, `groupWellsMap`, `groupWellsMap_isCocycle₁`, `AddCocycleExt`, `AddAutA`, `groupWellsJ`, `groupWellsPhi`, `group_wells_exact_sequence`, `LinearCycleSetCat`, `forgetfulFunctor` |
| `Comparison.lean` | §6 (Thm. 6.1), §7 specialization, Cor. 4.7 counterexamples, witnesses | `cocycleExtToAddCocycleExt`, `forgetfulCocycleExtIso`, `z1nToAddMonoidHom`, `autAToAddAutA`, `autProdToAddGroupAutProd`, `lambdaHom_smul`, `comparison_wells_diagram`, `cocycleExtEquivDynamicalLinearCycleSet`, `not_mem_range_wellsPsi_of_stabilizing_g_only`, `not_mem_range_wellsPsi_of_stabilizing_f_only`, `exists_nonsplit_comparison_witness_zmod4` |

## Upstream Carrier Reuse

This formalization builds directly on canonical shared carriers from `Mathlib` and `PaperLib`:
- `YangBaxter.CycleSet`, `YangBaxter.IsCycleSetMul`, `YangBaxter.IsYBESolution`, and `LeftBrace`
  (`PaperLib.Algebra.LeftBrace.CycleSet`, `PaperLib.Algebra.LeftBrace.CycleSetBridge`,
  `PaperLib.Algebra.YangBaxter.LeftQuasigroup`),
- `Rack`, `Quandle`, `Rack.innerAutSubgroup`, `Quandle.Dihedral`, and `Quandle.Conj`
  (`Mathlib.Algebra.Quandle`, `PaperLib.Algebra.Quandle.Basic`,
  `PaperLib.Algebra.Quandle.YangBaxter`),
- `GroupExtension`, `SemidirectProduct`, `Subgroup.IsComplement'`, `LinearMap.BilinMap`,
  `AddCommGrpCat`, and `groupCohomology.{H2, IsCocycle₁, IsCoboundary₁}` (`Mathlib`).

## Source & Attribution

- **Title**: *A Wells type exact sequence for non-degenerate unitary solutions of the Yang--Baxter equation*
- **Author(s)**: Valeriy Bardakov, Mahender Singh
- **Copyright**: Copyright © 2021 Valeriy Bardakov, Mahender Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.12709 (`arXiv:2102.12709v2`); Homology Homotopy and Applications 24(2) (2022), 401--421
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The following items record discrepancies found in the compiled source
`cohomology-extensions-cycle-sets-12July2021.tex` (`arXiv:2102.12709`,
Valeriy Bardakov and Mahender Singh, *A Wells type exact sequence for non-degenerate unitary
solutions of the Yang--Baxter equation*, *Homology, Homotopy and Applications* 24(2) (2022),
401--421). Each item includes a Lean 4 counterexample theorem proved under standard Lean axioms and
the corresponding repaired theorem.

### 1. Corollary 4.7 — Decoupled stabilizer notation `Aut(X)_{[f]}` and `Aut(A)_{[g]}`

- **Source location**: `cohomology-extensions-cycle-sets-12July2021.tex:533-535` (`arXiv:2102.12709`,
  Section 4, second corollary following Theorem 4.5 ``).
- **Discrepancy**: The corollary states:
  > Every automorphism in $\mathrm{Aut}(X)_{[f]}$ and $\mathbf{Aut}(A)_{[g]}$ can be extended to an
  > automorphism in $\mathrm{Aut}_A(E)$.

  For a normalized 2-cocycle $(f, g) \in \mathrm{Z}_N^2(X; A)$, the cohomology class $[f, g] \in
  \mathrm{H}_N^2(X; A)$ does not decouple into separate classes $[f]$ and $[g]$ whose individual
  stabilizers guarantee extensibility. Restricting the action of $\mathrm{Aut}(X) \times
  \mathbf{Aut}(A)$ on $\mathrm{H}_N^2(X; A)$ to its subgroups $\mathrm{Aut}(X) \times \{1\}$ and
  $\{1\} \times \mathbf{Aut}(A)$ yields the stabilizers of the full joint class $[f, g] \in
  \mathrm{H}_N^2(X; A)$, namely $\mathrm{Aut}(X)_{[f, g]}$ and $\mathbf{Aut}(A)_{[f, g]}$.
  Stabilizing only $[g]$ (or only $f$) does not suffice for extending an automorphism to
  $\mathrm{Aut}_A(E)$.
- **Formalized counterexamples** (proved under standard Lean axioms in
  `Papers/arxiv_2102_12709/Comparison.lean`):
  - `Papers.arxiv_2102_12709.not_mem_range_wellsPsi_of_stabilizing_g_only`: on the nontrivial
    trivial linear cycle set $X = \mathrm{TrivialLinearCycleSet}(\mathbb{Z}/3\mathbb{Z})$ and
    $A = \mathbb{Z}/3\mathbb{Z}$ with normalized 2-cocycle $f(x, y) = xy$ and $g = 0$, the
    automorphism $\theta = -\mathrm{id}_A \in \mathbf{Aut}(A)$ fixes $[g] = 0 \in
    \mathbf{H}_{\mathrm{sym}}^2(X; A)$ (and fixes $g$ pointwise), yet no $\psi \in \mathrm{Aut}_A(E)$
    satisfies $\Psi(\psi)_2 = \theta$.
  - `Papers.arxiv_2102_12709.not_mem_range_wellsPsi_of_stabilizing_f_only`: on
    $X = \mathrm{TrivialLinearCycleSet}(\mathbb{Z}/3\mathbb{Z})$ and $A = \mathbb{Z}/3\mathbb{Z}$
    with $f = 0$ and $g$ the carry 2-cocycle of
    $0 \to \mathbb{Z}/3\mathbb{Z} \to \mathbb{Z}/9\mathbb{Z} \to \mathbb{Z}/3\mathbb{Z} \to 0$,
    the automorphism $\phi = -\mathrm{id}_X \in \mathrm{Aut}(X)$ fixes $f = 0$ pointwise, yet
    $(\phi, 1) \notin \mathrm{im}(\Psi)$.
- **Repaired statements** (proved in `Papers/arxiv_2102_12709/WellsSequence.lean`):
  - `Papers.arxiv_2102_12709.mem_range_wellsPsi_of_mem_aut_stabilizer`: every
    $\phi \in \mathrm{Aut}(X)$ with $(\phi, 1) \cdot [f, g] = [f, g]$ in $\mathrm{H}_N^2(X; A)$
    lifts to $\psi \in \mathrm{Aut}_A(E)$ with $\Psi(\psi) = (\phi, 1)$.
  - `Papers.arxiv_2102_12709.mem_range_wellsPsi_of_mem_addGroupAut_stabilizer`: every
    $\theta \in \mathbf{Aut}(A)$ with $(1, \theta) \cdot [f, g] = [f, g]$ in $\mathrm{H}_N^2(X; A)$
    lifts to $\psi \in \mathrm{Aut}_A(E)$ with $\Psi(\psi) = (1, \theta)$.

### 2. Proposition 7.3 and Corollary 7.4 — Omitted abelian group condition on `(X × S, +)`

- **Source location**: `cohomology-extensions-cycle-sets-12July2021.tex:684-725` (`arXiv:2102.12709`,
  Section 7 ``, second proposition and second corollary).
- **Discrepancy**: Proposition 7.3 and Corollary 7.4 assert that the binary operations
  $(x, s) \cdot (y, t) = (\beta_{s, t}(x, y), \alpha_{x, y}(s, t))$ and
  $(x, s) + (y, t) = (\beta'_{s, t}(x, y), \alpha'_{x, y}(s, t))$ (with $\beta_{s, t}(x, y) =
  x \cdot y$ and $\beta'_{s, t}(x, y) = x + y$ in Corollary 7.4) make $X \times S$ a linear cycle
  set if and only if left translations are bijective and the coupled distributivity/cycle
  identities (2)--(3) hold. However, those conditions do not imply that $(X \times S, +)$ is an
  abelian group (associativity, commutativity, identity, and inverses for $+$).
- **Formalized counterexample** (proved under standard Lean axioms in
  `Papers/arxiv_2102_12709/DynamicalCocycle.lean`):
  - `Papers.arxiv_2102_12709.not_isLinearCycleSetProd_zeroAdd_counterexample`: on
    $X = \mathrm{TrivialLinearCycleSet}(\mathbb{Z}/2\mathbb{Z})$ and $S = \mathbb{Z}/2\mathbb{Z}$,
    taking $\alpha_{(x, y)}(s, t) = t$ and $\alpha'_{(x, y)}(s, t) = 0$ satisfies bijectivity of
    every left translation $(y, t) \mapsto (x \cdot y, \alpha_{(x, y)}(s, t))$ and all linear cycle
    set dynamical cocycle equations of Corollary 7.4 (and hence Proposition 7.3), yet the induced
    addition $(x, s) + (y, t) = (x + y, 0)$ has no additive identity element on $X \times S$ and
    therefore admits no `LinearCycleSet` structure.
- **Repaired statements** (proved in `Papers/arxiv_2102_12709/DynamicalCocycle.lean`):
  - `Papers.arxiv_2102_12709.isLinearCycleSetProd_iff` and
    `Papers.arxiv_2102_12709.isLinearCycleSetDynamical_iff` add the exact missing hypothesis that
    the addition operation on $X \times S$ defines an `AddCommGroup (X × S)` structure, and
    `Papers.arxiv_2102_12709.dynamicalLinearCycleSet` constructs the resulting `LinearCycleSet`
    instance (specialized to $X \oplus_{f, g} A$ in `Papers/arxiv_2102_12709/Comparison.lean`).
