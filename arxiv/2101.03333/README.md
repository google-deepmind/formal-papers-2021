# Free Hom-groups, Hom-rings and Semisimple modules (`arXiv:2101.03333v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, and Esmael Peyghan,
*Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
Sections 1–8).

## Scope

- Every compiled definition, construction, lemma, proposition, theorem, and corollary across
  Sections 1–8 of `arXiv:2101.03333v1` is formalized in
  `namespace Papers.arxiv_2101_03333` with zero `sorry`s under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero external megatheorems or conjecture axioms.
- Where a literal claim in `arXiv:2101.03333v1` omits regularity, twist-surjectivity,
  cancellation, zero-closure, Artinian, or finiteness hypotheses—or states an equality that fails
  in general—both a public counterexample theorem under standard Lean axioms and a sharp repaired
  theorem (used to complete all downstream sections) are formalized and documented in
  [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Free Hom-groups, Hom-rings and Semisimple modules*
- **Author(s)**: Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan
- **Copyright**: Copyright © 2021 Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03333 (`arXiv:2101.03333`, formalized from `arXiv:2101.03333v1`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Section | Primary Content |
| :--- | :--- | :--- |
| `Papers/arxiv-2101.03333.lean` | §1–8 | Umbrella module re-exporting all 19 formalization modules |
| [`HomGroup.lean`](Papers/arxiv_2101_03333/HomGroup.lean) | §1.1–1.2 | `HomGroup`, `AddHomGroup`, regularity, twist groups, `q`-additive `ℤ`, Proposition 1.7, Lemma 1.9, Proposition 1.11, Proposition 1.13, Remarks 1.2 counterexample |
| [`HomGroupHom.lean`](Papers/arxiv_2101_03333/HomGroupHom.lean) | §1.3–1.4 | `HomGroupHom`, `Hom(G, H)` (Proposition 1.18), `RegularCompatGroup`, `HomSubgroup`, centers `Z(G)` & `Z_α(G)`, non-regular preimage counterexample (Example 1.23) |
| [`SuperLeafTree.lean`](Papers/arxiv_2101_03333/SuperLeafTree.lean) | §2.1–2.2 | `PlanarBinTree`, `BicoloredTree`, `SuperLeafTree`, `ElemStep` (Definition 2.9), `mirrorInv`, `digamma`, raw-tree confluence & Hom-assoc counterexamples |
| [`FreeHomGroup.lean`](Papers/arxiv_2101_03333/FreeHomGroup.lean) | §2.1–2.2 | `ShiftedFreeHomGroup`, `SuperLeafCong`, repaired confluence (Lemma 2.13, Proposition 2.14), `FreeRegularHomGroup X` (Theorem 2.18), universal property, `OneGenFreeRegularHomGroup` |
| [`NormalHomSubgroup.lean`](Papers/arxiv_2101_03333/NormalHomSubgroup.lean) | §3.1 | `HomSubgroup.IsNormal`, `IsTwistSurjective`, Lemma 3.2, `Z(G) ⊴ G`, centralizers, normalizers, `C_G(H) ⊴ N_G(H)` (Lemma 3.5) |
| [`NormalHomExamples.lean`](Papers/arxiv_2101_03333/NormalHomExamples.lean) | §3.1 | Counterexamples for Lemma 3.2, `C_G(H)`, `N_G(H)`, Corollary 3.9; abelian/product/kernel/`Ker(α)`/`map`/`comap` (Proposition 3.10) normality |
| [`QuotientHomGroup.lean`](Papers/arxiv_2101_03333/QuotientHomGroup.lean) | §3.2 | Left coset criterion, `QuotientHomGroup` (Theorem 3.13), universal property, first isomorphism theorem, `ShiftZMod8HomGroup` counterexample |
| [`CommutatorSimple.lean`](Papers/arxiv_2101_03333/CommutatorSimple.lean) | §3.3, §4 | Plücker counterexample to raw Definition 3.14, `commutatorSubgroup`, `Group.Abelianization`, `IsSimpleHomGroup`, 4 simplicity-regularity counterexamples & sharp repairs (Theorem 4.2), `IsMaximalNormal` |
| [`TensorHomGroup.lean`](Papers/arxiv_2101_03333/TensorHomGroup.lean) | §5 | `HomGroupBilinear`, Lemma 5.3, Lemma 5.5, Lemma 5.6, `HomGroupTensorProduct`, uniqueness, symmetry, Proposition 5.10 counterexample & repair |
| [`HomRingDefs.lean`](Papers/arxiv_2101_03333/HomRingDefs.lean) | §6.1 | `HomRingType1`, `HomRingType2`, unitary/commutative/`α`/regular Hom-rings, Lemma 6.8, Lemma 6.9, type (1)/(2) equivalence |
| [`HomRingBridge.lean`](Papers/arxiv_2101_03333/HomRingBridge.lean) | §6.1 | `TwistHomRingType1`/`2`, `CompatRingType1`/`2`, zero annihilation & sign laws (Proposition 6.15) |
| [`HomRingExamples.lean`](Papers/arxiv_2101_03333/HomRingExamples.lean) | §6.1–6.2 | Hom-ring homomorphisms & subrings, centers `Z(A)` & `Z'(A)`, `EndComp` obstruction & conjugation repairs (Proposition 6.20), `MvPolyHomRing`, `TwistedGroupHomRing` |
| [`HomModule.lean`](Papers/arxiv_2101_03333/HomModule.lean) | §7.1–7.2 | `LeftHomModule`, `RightHomModule`, `HomBimodule`, zero/neg laws, compatible module Proposition 7.8 (`MM1`–`MM5` repair & counterexample), Theorem 7.9 |
| [`HomModuleTensor.lean`](Papers/arxiv_2101_03333/HomModuleTensor.lean) | §7.3 | `HomRBilinear`, saturated `HomTensorProduct` (`A ⊗_R B`), `defL2766_nonRegularCodomain_counterexample` (Definition 7.11), repaired universal property, `HomTensorProduct.propL2775_counterexample` & repaired left action (Proposition 7.12) |
| [`HomSubmodule.lean`](Papers/arxiv_2101_03333/HomSubmodule.lean) | §8 | `HomModuleHom` (Definition 8.1 typo counterexample), `HomModuleEquiv`, `LeftHomSubmodule`, lattice ops, `{0}` counterexample & zero-closed repair (Remark 8.2) |
| [`HomModuleDirectSum.lean`](Papers/arxiv_2101_03333/HomModuleDirectSum.lean) | §8 | Product modules, `HomModuleHom.addCompat`, `HomModuleDirectSum`, `IsSimpleHomModule`, `IsSemisimpleHomModule`, `IsSimpleHomRing`, `IsSemisimpleHomRing` |
| [`SemisimpleHomModule.lean`](Papers/arxiv_2101_03333/SemisimpleHomModule.lean) | §8 | Lemma 8.5 & counterexample, Theorem 8.6 counterexamples & 4 sharp repairs, Proposition 8.7 |
| [`PolyShiftHomRing.lean`](Papers/arxiv_2101_03333/PolyShiftHomRing.lean) | §8 | `PolyShiftHomRing = ℚ[X]_{σ, σ}` counterexample and Artinian/finite/exists-simple repairs for Theorem 8.8 |
| [`SemisimpleHomRing.lean`](Papers/arxiv_2101_03333/SemisimpleHomRing.lean) | §8 | `FiveElemSimpleNonRegHomRing` counterexample & sharp repairs for Theorem 8.10; `ℤ_{id, id}` and `PolyShiftHomRing` counterexamples & repairs for Theorem 8.11 |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2101_03333'
lake exe axioms --module 'Papers.arxiv_2101_03333'
```

## Formalization Notes

This document records typographical corrections, omitted standing hypotheses, and statement
discrepancies observed while formalizing Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, and
Esmael Peyghan, *Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every literal discrepancy
below is accompanied by a formally verified counterexample theorem and a repaired statement in
`namespace Papers.arxiv_2101_03333`.

### Section 1: Hom-Groups, Subgroups, and Homomorphisms

- **Remarks 1.2 (3)–(4) (`arXiv:2101.03333v1`)**: The remark
  states unconditionally that $1^{-1} = 1$, $\alpha(g^{-1}) = \alpha(g)^{-1}$, and that
  $\alpha(g)$ has invertibility index $k - 1$ whenever $g$ has invertibility index $k$. On the
  2-element non-regular Hom-group `TwoElemBadHomGroup` (`HomGroup.lean`), $1^{-1} \neq 1$
  (`twoElemBad_inv_one_ne`), $\alpha(1^{-1}) \neq (\alpha(1))^{-1}$
  (`twoElemBad_twist_inv_ne_inv_twist`), and at $k = 0$ the index remains $0$ rather than $-1$
  (`twoElemBad_invIndex_twist_one_ne_sub_one_int`). Unconditionally, `HomGroup.twist_inv_one`
  gives $\alpha(1^{-1}) = 1$ and `HomGroup.invIndex_twist_of_pos` gives index $k - 1$ for
  $k \ge 1$; all identities hold in every regular Hom-group (`HomGroup.inv_one`,
  `HomGroup.twist_inv`).
- **Example 1.23 (`arXiv:2101.03333v1`)**: Claims that for every
  Hom-group homomorphism $f : G \to H$ with $f(1_G) = 1_H$, the preimage $f^{-1}(K)$ of a
  Hom-subgroup $K \le H$ is a Hom-subgroup of $G$. Every `HomGroupHom` satisfies $f(1_G) = 1_H$
  unconditionally (`HomGroupHom.map_one`), yet when $H$ is non-regular, $f$ need not commute with
  inversion and $f^{-1}(K)$ need not be closed under inversion, as witnessed by
  `twoElemBadToZeroInv : TwoElemBadHomGroup →ₕ TwoElemZeroInvHomGroup` and $K = \{0\}$
  (`nonRegular_preimage_not_homSubgroup` in `HomGroupHom.lean`). Adding regularity of $H$ yields
  `HomSubgroup.comap` via `HomGroupHom.map_inv`.

### Section 2: Free Regular Hom-Groups via Super-Leaf Weighted Trees

- **Lemma 2.13 and Proposition 2.14 (`arXiv:2101.03333v1`)**: Lemma 2.13 asserts raw syntactic local confluence of
  elementary reductions on Super-Leaf weighted trees, and Proposition 2.14
  deduces uniqueness of the reduced form for every tree $\varphi$. Case 2 of the source proof
  introduces an inverse-leaf cherry expansion corresponding to
  Hom-associativity rather than a forward reduction step. On raw unquotiented trees over `Unit`,
  `confluenceCounterexampleSource` reduces in one step to two distinct already-reduced trees
  `confluenceCounterexampleLeft` and `confluenceCounterexampleRight` (`not_raw_local_confluence`,
  `not_raw_unique_reduced_form` in `SuperLeafTree.lean`).
- **Theorem 2.18 (`arXiv:2101.03333v1`)**: Multiplication of
  reduced trees by sole forward reduction fails Hom-associativity on raw trees because
  $\alpha(b_0) \vee (b_0 \vee b_0)$ and $(b_0 \vee b_0) \vee \alpha(b_0)$ are distinct
  already-reduced monochromatic 3-trees (`homAssocCounterexample_lhs_ne_rhs` in
  `SuperLeafTree.lean`). Quotienting `SuperLeafTree X` by the congruence `SuperLeafCong`
  generated by `ElemStep` and Hom-associativity restores confluence modulo Hom-associativity
  (`reducesTo_confluent_mod_homAssoc`) and yields `FreeRegularHomGroup X` with its universal
  property (`FreeHomGroup.lean`).

### Sections 3–4: Normal Hom-Subgroups, Quotients, Commutators, and Simple Hom-Groups

- **Lemma 3.2 (`arXiv:2101.03333v1`)**: Claims that a Hom-subgroup
  $H$ of a regular Hom-group $G$ is normal iff $(g h)\alpha(g^{-1}) \in H$ for all $g \in G$ and
  $h \in H$. The forward direction holds unconditionally, while the converse requires $\alpha(H)
  = H$: `ab2CounterSubgroup_conj_mem_not_isNormal` (`NormalHomExamples.lean`) constructs a
  conjugation-invariant Hom-subgroup with $\alpha(H) \subsetneq H$ that is not normal. The sharp
  equivalence without $\alpha(H) = H$ is `HomSubgroup.isNormal_iff_conj_eq_twist_sq`
  (`NormalHomSubgroup.lean`), and `HomSubgroup.isNormal_iff_conj_mem` holds under
  `IsTwistSurjectiveHomSubgroup H`.
- **Lemma 3.5 (`arXiv:2101.03333v1`)**: Claims $C_G(H)$ and $N_G(H)$ are
  Hom-subgroups of $G$ and $C_G(H) \unrhd N_G(H)$. First, both subsets fail to satisfy
  $1 \cdot g = \alpha(g) \in S$ unless $\alpha(H) = H$ (`centralizerCounter_not_homSubgroup`,
  `normalizerCounter_not_homSubgroup` in `NormalHomExamples.lean`). Second, on infinite $H$ the
  one-sided normalizer condition $(g H)\alpha(g^{-1}) \subseteq H$ need not be closed under
  $g \mapsto g^{-1}$ (`infinitePermNormalizerSet_not_inv_closed`). Third, the containment reads
  $C_G(H) \unlhd N_G(H)$ rather than $C_G(H) \unrhd N_G(H)$. Requiring $\alpha(H) = H$ and
  two-sided normalization yields `HomSubgroup.centralizer`, `HomSubgroup.normalizer`, and
  `HomSubgroup.centralizerInNormalizer_isNormal` (`NormalHomSubgroup.lean`).
- **Corollary 3.9 (`arXiv:2101.03333v1`)**: Claims
  $\mathrm{Ker}(\alpha) \unlhd G$ in an arbitrary Hom-group. On the 3-element non-regular
  Hom-group `NonNormalKerTwistHomGroup` (`NormalHomExamples.lean`), $1^{-1} = 1$ and
  $\mathrm{Ker}(\alpha)$ is a Hom-subgroup, yet left and right cosets disagree
  (`nonNormalKerTwist_not_isNormal`). Under regularity of $G$ (or $f : G \to H$ with $H$
  regular), $\mathrm{Ker}(\alpha)$ and $\mathrm{Ker}(f)$ are normal
  (`TwistHomGroup.kerTwist_isNormal`, `HomGroupHom.ker_isNormal`).
- **Theorem 3.13 (`arXiv:2101.03333v1`)**: Claims the left cosets $G/H$ of any
  normal Hom-subgroup $H$ of a regular Hom-group carry a quotient Hom-group structure with
  $\widetilde{\alpha}(gH) = \alpha(g)H$ and $(g_1 H)(g_2 H) = (g_1 g_2)H$. On
  `ShiftZMod8HomGroup`, the normal Hom-subgroup `quotientCounterSubgroup` with
  $\alpha(H) \subsetneq H$ admits $g'$ with $1 \cdot H = g' \cdot H$ while both $\alpha(1) \cdot
  H \neq \alpha(g') \cdot H$ and $(1 \cdot 1) \cdot H \neq (g' \cdot 1) \cdot H$
  (`quotientCounterSubgroup_not_wellDefined` in `QuotientHomGroup.lean`). Under the hypothesis
  $\alpha(H) = H$ (`IsTwistSurjectiveHomSubgroup H`), `QuotientHomGroup` is a well-defined
  regular Hom-group with universal property and first isomorphism theorem.
- **Definition 3.14 (`arXiv:2101.03333v1`)**: Defines $[G, G]$ as
  the bare set of single commutators $\{[g, h] \mid g, h \in G\}$. On the free 2-step nilpotent
  group `PluckerNilpotentGroup` of rank 4 ($\alpha = \mathrm{id}$), single commutators satisfy
  the Plücker relation (`plucker_commutator_relation`) and fail to be closed under multiplication
  (`plucker_commutatorSet_not_closed` in `CommutatorSimple.lean`). Taking `[G, G]` to be the
  Hom-subgroup `HomGroup.commutatorSubgroup G` generated by all `[g, h]` restores normality,
  abelianization, and the universal property.
- **Theorem 4.2 (`arXiv:2101.03333v1`)**: Claims that all nontrivial simple
  Hom-groups are regular. Four counterexamples in `CommutatorSimple.lean` isolate the exact
  obstructions:
  1. `simpleTrivialTwist_isSimple_not_regular` has $\alpha = 0$ on $\mathbb{Z}/2\mathbb{Z}$.
  2. `threeElemKerTrivial_ker_bot_not_injective` has $1^{-1} = 1$ and $\mathrm{Ker}(\alpha) =
     \{1\} \unlhd G$, yet $\alpha(1) = \alpha(2)$ because right cancellation $a b^{-1} = 1 \to a
     = b$ fails.
  3. `fiveElemSimpleNonReg_isSimple_kerNormal_not_regular` has $1^{-1} = 1$, $\mathrm{Ker}(\alpha)
     = \{1\} \unlhd G$, and $\alpha \neq 1$, yet $\alpha$ is not injective.
  4. `altInfShift_isSimple_ker_bot_not_surjective` on $A_\infty$ is simple with $1^{-1} = 1$,
     $\mathrm{Ker}(\alpha) = \{1\}$, and injective $\alpha$, yet $\alpha$ is not surjective.
  Adding $1^{-1} = 1$, normality of $\mathrm{Ker}(\alpha)$, $\exists g,\, \alpha(g) \neq 1$, right
  cancellation $a b^{-1} = 1 \to a = b$, and surjectivity of $\alpha$ (or finiteness) yields
  regularity (`HomGroup.isRegular_of_isSimple_of_eq_of_mul_inv_eq_one`,
  `HomGroup.isRegular_of_isSimple_of_eq_of_mul_inv_eq_one_of_finite`,
  `TwistHomGroup.isRegular_of_isSimple_of_finite`).

### Section 5: Tensor Product of Regular Hom-Groups

- **Lemma 5.5 (`arXiv:2101.03333v1`)**: The proof displays additive
  notation $+$ inside the multiplicative Hom-groups $A$ and $B$; the statement itself holds as
  printed (`HomGroupBilinear.image_comm` in `TensorHomGroup.lean`).
- **Lemma 5.6 (`arXiv:2101.03333v1`)**: The proof omits using
  Lemma 5.5 (`image_comm`) when inverting sums in a potentially non-commutative codomain $C$,
  and proves only single-commutator vanishing; `HomGroupBilinear.map_commutator_left` and
  `HomGroupBilinear.commutatorSubgroup_le_leftAnnSubgroup` (`TensorHomGroup.lean`) prove full
  vanishing on $[A, A]$ and $[B, B]$.
- **Proposition 5.10 (`arXiv:2101.03333v1`)**: Claims $A \otimes B \cong A^{ab}
  \times B^{ab}$ for all regular Hom-groups $A, B$. For $A = (\mathbb{Z}/2\mathbb{Z})_{\mathrm{id}}$
  and $B = (\mathbb{Z}/3\mathbb{Z})_{\mathrm{id}}$, $A \otimes B$ is trivial whereas $A^{ab}
  \times B^{ab}$ has cardinality $6$ (`propL2329_counterexample` in `TensorHomGroup.lean`). The
  sharp conclusions yielded by Lemma 5.6 are `HomGroupTensorProduct.abelianizationEquiv`
  ($A \otimes B \simeq_{ah} A^{ab} \otimes B^{ab}$) and `isAddCommHomGroup_of_universal`.

### Section 6: Hom-Rings and Endomorphism Rings

- **Proposition 6.20 (`arXiv:2101.03333v1`)**: Claims that for every
  regular abelian Hom-group $(A, +, \alpha_A)$, $\mathrm{End}(A)$ with pointwise addition,
  composition $f \circ g$, and $\alpha_{\mathrm{End}}(f) = \alpha_A \circ f$ is a Hom-ring of
  type (1) with $\beta = \mathrm{id}$. Because $f$ commutes with $\alpha_A$,
  $\alpha_{\mathrm{End}}(f) \circ \alpha_{\mathrm{End}}(g) = \alpha_A^2 \circ f \circ g$, which
  differs from $\alpha_{\mathrm{End}}(f \circ g) = \alpha_A \circ f \circ g$ whenever
  $\alpha_A^2 \neq \alpha_A$. On `ZMod3NegHomGroup` ($\alpha_A = -\mathrm{id}$),
  `zmod3Neg_endComp_twist_mul_ne` (`HomRingExamples.lean`) refutes multiplicativity of
  $\alpha_{\mathrm{End}}$ for composition, and `zmod3Neg_end_mul_eq_zero` shows any `HomRingType1`
  product extending the pointwise additive Hom-group vanishes identically. Exactly, `EndComp A` is
  a Hom-ring of type (1) iff $\alpha_A = \mathrm{id}$ (`endComp_homRingType1_iff`), while
  conjugating $\mathrm{End}(A, +')$ by $\alpha'$ gives unitary regular Hom-rings
  `CompatEndIdHomRing A` and `CompatEndAlphaHomRing A`.
- **Section 6.2 Polynomial and Twisted Group Hom-Rings (`arXiv:2101.03333v1`)**: Formalized with ring-homomorphism twisting `mvPolyEnd α p` on
  `MvPolynomial (Fin n) R` and group-homomorphism twisting `groupRingEnd K α` on
  `MonoidAlgebra K G` (`MvPolyHomRing`, `TwistedGroupHomRing` in `HomRingExamples.lean`),
  replacing the typographical subscript `a_g b_g` in the twisted group product with the group
  product `g * h`.

### Section 7: Hom-Modules and Module Tensor Products

- **Definition 7.1 (`arXiv:2101.03333v1`)**: Typographical misprint on
  the right-hand side (`λ_l(a ⊗ m₁) +_M λ_l(a ⊗ m₁)` instead of `λ_l(a ⊗ m₁) +_M λ_l(a ⊗ m₂)`);
  formalized cleanly in `LeftHomModule.left_smul_add` (`HomModule.lean`).
- **Proposition 7.8 Proof (`arXiv:2101.03333v1`)**: The printed equations `(MM1)` and `(MM2)` omit the inner twist inverse
  $\beta^{-1}$ inside $+_M'$ and $\alpha^{-1}$ inside $+_A'$, which fails whenever $\alpha \neq
  \mathrm{id}$ or $\beta \neq \mathrm{id}$ (`mm1_mm2_source_counterexample` in `HomModule.lean`).
  The repaired identities `(MM1)'` and `(MM2)'` (`compatModule_mm1_to_mm5`) match `smul_add` and
  `add_smul` on `RegularCompatAddGroup M`.
- **Definition 7.11 (`arXiv:2101.03333v1`)**: States the universal property of the
  regular abelian Hom-group $A \otimes_R B$ over arbitrary (not necessarily regular) abelian
  Hom-group codomains $C$ for any Hom-ring $R$. Over the non-regular unitary $\alpha$-Hom-ring
  $\mathbb{Z}[X]$ with $\alpha(p(X)) = p(X^2)$ and the regular bimodule on $\mathbb{Q} \to_0
  \mathbb{Z}$ with $\beta(e_q) = e_{2q}$ and $X \cdot e_q = e_{2(q+1)}$,
  `defL2766_nonRegularCodomain_counterexample` (`HomModuleTensor.lean`) proves that no regular
  abelian Hom-group $T$ with a Hom-$R$-bilinear map $\tau$ can factor every Hom-$R$-bilinear map
  into non-regular abelian Hom-groups $C$. Defining `HomTensorProduct.relSubgroup` saturated under
  `HomTensorProduct.twistTensor` constructs the regular abelian Hom-group
  `HomTensorProduct R A B` without regularity on $R$ (`HomTensorProduct.instIsRegularAddHomGroup`,
  `homTensorProduct_nonRegularRing_nonvacuous`), and adding `[IsRegularAddHomGroup C]` (matching
  Section 5) proves `HomTensorProduct.lift`,
  `HomTensorProduct.existsUnique_lift`, and `HomTensorProduct.unique_equiv` for arbitrary
  unitary $\alpha$-Hom-rings $R$.
- **Proposition 7.12 (`arXiv:2101.03333v1`)**: Claims the tensor product $A
  \otimes_S B$ of a regular $R$-$S$-bimodule $A$ and a regular left $S$-module $B$ is a left
  $R$-module under $r \cdot (a \otimes b) = (r \cdot a) \otimes b$. For $R = S = A =
  \mathbb{Z}_{\mathrm{id}}$ and $B = \mathbb{Z}_{-\mathrm{id}}$, $(1 \cdot 1) \otimes_{th} 1 \neq
  \text{twist}(1 \otimes_{th} 1)$ (`HomTensorProduct.propL2775_counterexample` in
  `HomModuleTensor.lean`). The sharp repair uses the action $r \cdot (a \otimes_{th} b) = (r \cdot
  a) \otimes_{th} \beta_B(b)$ (`HomTensorProduct.instLeftHomModule`, `HomTensorProduct.smul_tmap`),
  holding without regularity on $R$ or $S$.

### Section 8: Semisimple Modules and Hom-Rings

- **Definition 8.1 and Remark 8.2 (`arXiv:2101.03333v1`)**: Definition 8.1
  misprints $f(n) = \alpha_A(a) f(n)$ (missing $a$ and twisting $a$ by $\alpha_A$;
  `homModuleHom_source_typo_counterexample` in `HomSubmodule.lean`), while Remark 8.2 asserts
  $\{0\}$ is always a submodule of $M$; on non-regular modules with $-(0) \neq 0$, $\{0\}$ fails to
  be closed under negation (`nonRegular_zero_not_submodule`), and zero-closure yields
  `LeftHomSubmodule.botOfZeroClosed`.
- **Lemma 8.5 (`arXiv:2101.03333v1`)**: Claims
  $\mathrm{Ker}(\beta)$ is a left $A$-submodule of any left $A$-module $M$. When $-(0) \neq 0$,
  $\mathrm{Ker}(\beta)$ need not be closed under negation (`simple1_counterexample` in
  `SemisimpleHomModule.lean`). Under $-(0) = 0$ and $\forall a,\, \beta_A(a) \cdot 0 = 0$,
  $\mathrm{Ker}(\beta)$ is a left $A$-Hom-submodule (`kerTwistSubmoduleOfZeroClosed`).
- **Theorem 8.6 (`arXiv:2101.03333v1`)**: Claims every
  simple left module over a unitary Hom-ring $A$ is regular. Two counterexamples in
  `SemisimpleHomModule.lean` separate the omitted hypotheses:
  1. `simple2_zero_twist_counterexample` gives a finite simple zero-closed module over
     $(\mathbb{Z}/2\mathbb{Z})_{\mathrm{id}, \mathrm{id}}$ with $\beta = 0$.
  2. `simple2_infinite_shift_counterexample` gives an infinite zero-closed cancellative simple
     module over a non-regular unitary $\alpha$-Hom-ring with $\beta \neq 0$ injective yet not
     surjective.
  Adding regularity of $A$ (`isRegular_of_isSimple_of_regularRing`) or finiteness / surjectivity
  (`isRegular_of_isSimple_of_zeroClosed_finite`, `isRegular_of_isSimple_of_surjective`) or
  restricting to twisted modules (`twistHomModule_isRegular_of_isSimple`) yields regularity.
- **Theorem 8.8 (`arXiv:2101.03333v1`)**: Claims that for
  every simple regular left $A$-module $M$, the compatible module $(M, +_M')$ is semisimple over
  $(A, +_A', \cdot_A')$. The proof assumes $\beta$ has finite order and $A \rhd
  m$ is simple. On `PolyShiftHomRing` $= \mathbb{Q}[X]_{\sigma, \sigma}$ with $\sigma(p(X)) =
  p(X + 1)$, the ring itself is a simple regular left Hom-module
  (`polyShiftHomRing_isSimpleHomRing`), yet its compatible module over
  `CompatRingType1 PolyShiftHomRing ≃+* ℚ[X]` is not semisimple (`modmod1_module_counterexample` in
  `PolyShiftHomRing.lean`). Semisimplicity holds iff `RegularCompatAddGroup M` has a simple
  submodule (`isSemisimpleModule_compat_iff_exists_simple`), in particular when it is Artinian or
  $M$ is finite (`isSemisimpleModule_compat_of_isSimple_of_isArtinian`,
  `isSemisimpleModule_compat_of_isSimple_of_finite`).
- **Theorem 8.10 (`arXiv:2101.03333v1`)**: Claims simple unitary Hom-rings are
  regular. On `FiveElemSimpleNonRegHomRing` (`SemisimpleHomRing.lean`), a finite simple zero-closed
  unitary $\alpha$-Hom-ring fails to be regular because $x + (-y) = 0$ does not imply $x = y$
  (`fiveElemSimpleNonRegHomRing_counterexample`). Under cancellation + zero-closure + finiteness or
  surjectivity, or for `TwistHomRingType1 α α`, simplicity implies regularity
  (`TwistHomRingType1.isRegular_of_isSimpleHomRing`,
  `HomRingType1.isRegularHomRing_of_isSimple_of_finite`,
  `HomRingType1.isRegularHomRing_of_isSimple_of_surjective`).
- **Theorem 8.11 (`arXiv:2101.03333v1`)**: Claims without further hypotheses that the compatible ring of a
  unitary Hom-ring is semisimple. Both $\mathbb{Z}_{\mathrm{id}, \mathrm{id}}$
  (`modmod1_ring_literal_counterexample`) and the simple regular Hom-ring `PolyShiftHomRing`
  (`modmod1_ring_simple_counterexample` in `SemisimpleHomRing.lean`) fail semisimplicity of
  `CompatRingType1 A`. Adding `IsArtinianRing (CompatRingType1 A)` or `[Finite A]` to a
  semisimple regular unitary $\alpha$-Hom-ring yields `IsSemisimpleRing (CompatRingType1 A)`
  (`isSemisimpleRing_compat_of_isSemisimple_of_isArtinian`,
  `isSemisimpleRing_compat_of_isSemisimple_of_finite`), and `TwistHomRingType1.isSemisimpleHomRing_id_iff`
  shows that `R_{id, id}` is a semisimple Hom-ring iff `R` is semisimple.
