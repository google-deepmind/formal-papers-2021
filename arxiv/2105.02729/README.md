# Formalization of `arXiv:2105.02729`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Unified dynamical systems on coarse spaces*
- **Author(s)**: Najmeh Khajoei
- **Copyright**: Copyright © 2021 Najmeh Khajoei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02729 (`arXiv:2105.02729`, version `v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, remarks, and theorems in `main.tex` (`arXiv:2105.02729v1`), including the cited Dranishnikov–Smith asymptotic dimension theorem for abelian groups (Theorem 2.17), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

Two mathematical discrepancies in the source preprint are formally documented with counterexamples and sharp repairs in [Formalization Notes](#formalization-notes):
1. In Remark 3.8 and Theorems 3.9–3.10 (`main.tex:300–336`), the coproduct coarse structure on a disjoint union `G₁ ⊕ G₂` of two left coarse groups need not admit any left coarse group structure (`Papers.arxiv_2105_02729.not_exists_isLeftGroupCoarse_sum_mul_zmod2_unit`); pairing the coproduct state space `(M₁ ⊕ M₂, CoarseSpace.sum)` with the direct product coarse time group `(G₁ × G₂, Prod.instCoarseSpace)` (using Remark 3.8's componentwise group operation) repairs both Theorems 3.9 and 3.10 cleanly.
2. In the prose after Definition 3.5 (`main.tex:287`), the claimed orbit binary operation `φ^g(m) * φ^{g̃⁻¹}(m) = φ^{g * g̃⁻¹}(m)` is well-defined if and only if the stabilizer of `m` is normal in `G` (`Papers.arxiv_2105_02729.CoarseDynamicalSystem.orbit_div_wellDefined_iff_normal`, counterexample `Papers.arxiv_2105_02729.not_exists_orbitDiv_sym3`).

## Module Layout

### Reusable Coarse Geometry Modules (`PaperLib/Topology/Coarse/`)
Built on top of existing `PaperLib.Topology.Coarse.{Basic,Maps,Hyperballean,AsymptoticDimension,Invariance,EuclideanDimension}`:
- `PaperLib.Topology.Coarse.Coproduct`: binary coproduct coarse structure (`CoarseSpace.sum`) and functoriality for `Sum.map`, `Equiv.sumCongr`, and `Equiv.prodCongr`.
- `PaperLib.Topology.Coarse.PowerHyperspace`: `CoarseSpace.IsEffectivelyProper`, `CoarseSpace.IsAsymorphicEmbedding`, the full-powerset coarse hyperspace (`CoarseSpace.powerset`), and complete `iff` functoriality of `Set.image f` for bornologous, effectively proper, coarse embedding, asymorphism, and coarse equivalence maps.
- `PaperLib.Topology.Coarse.CoarseGroup`: left/right group coarse structures (`CoarseSpace.IsLeftGroupCoarse`, `CoarseSpace.IsRightGroupCoarse`), group ideals (`CoarseSpace.GroupIdeal`), inversion asymorphism, Nicas–Rosenthal characterization, standard ideals (discrete, bounded, finitary, left-invariant pseudometric), product/subgroup closure, and additive counterparts.
- `PaperLib.Topology.Coarse.AbelianGroupDimension`: torsion-free rank `CoarseSpace.torsionFreeRank` and a complete proof of the Dranishnikov–Smith theorem (`asdim(G, finitary) = r_0(G)`) for all abelian groups, plus `asdim(ℤ, finitary) = 1`, `asdim(ℝ, finitary) = ⊤`, and their non-equivalence.

### Paper Modules (`Papers/arxiv_2105_02729/`, `namespace Papers.arxiv_2105_02729`)
- `Papers.arxiv_2105_02729.Preliminaries`: Section 2 preliminaries (coarse spaces, products, coproducts, subspaces, morphisms, coarse groups, group ideals, asymptotic dimension, Dranishnikov–Smith), finitary non-equivalence of `ℤ` and `ℝ` (Remark 3.2(i)), and coarse hyperspace Propositions 3.13–3.14.
- `Papers.arxiv_2105_02729.CoarseDynamicalSystem`: Definition 3.1 (coarse dynamical systems), Remark 3.2 (unified systems on `ℤ`/`ℝ`, metric coarse equivalence via `Int.cast` and `Int.floor`, and sub-coarse dynamical systems), Definition 3.3 and Theorem 3.4 (coarse conjugacy equivalence relation), Definition 3.5 and Theorem 3.6 (coarse orbits and invariance under conjugacy), and the orbit-group counterexample/characterization.
- `Papers.arxiv_2105_02729.Constructions`: disjoint-union coarse-group obstruction counterexample, repaired coproduct coarse dynamical systems and conjugacy (Definition 3.7, Remark 3.8, Theorems 3.9–3.10), product systems and conjugacy (Remark 3.11), induced set-valued coarse dynamical systems and conjugacy (Definition 3.16, Theorem 3.17), and concrete non-trivial dynamical-system examples.
- `Papers.arxiv_2105_02729` (`Papers/arxiv_2105_02729.lean`): umbrella module re-exporting the paper modules.

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2105_02729.*` / `CoarseSpace.*`) |
| --- | --- |
| Def. 2.1 (L81–104), Def. 2.2 (L105–109), Def. 2.3 (L111–113), Def. 2.4 (L116–118) | `CoarseSpace`, `Pi.instCoarseSpace`, `CoarseSpace.sum`, `Subtype.instCoarseSpace`; `def2_1_metricCoarse_base`, `def2_2_product_base`, `def2_3_coproduct_controlled_iff`, `def2_4_subspace_controlled_iff` |
| Def. 2.5 (L120–136) | `CoarseSpace.{IsBornologous,IsEffectivelyProper,IsAsymorphism,IsAsymorphicEmbedding,IsCoarseEquiv}`; `def2_5_asymorphism_equiv`, `def2_5_asymorphicEmbedding_equiv`, `def2_5_coarseEquiv_equiv`, `asymorphism_iff_bijective_coarseEquiv` |
| Prop. 2.6 (L153–156), Def. 2.7 (L157–159), Def. 2.8 (L162–168), Def. 2.9 (L169–177) | `CoarseSpace.{IsLeftGroupCoarse,GroupIdeal,leftGroupEntourage,rightGroupEntourage,ofGroupIdealLeft,ofGroupIdealRight}`; `prop2_6_leftGroupCoarse_iff`, `def2_8_groupIdeal_iUnion_isSubgroup` |
| Prop. 2.10 (L179–181), Prop. 2.11 (L183–187), Rem. 2.12 (L191–196) | `prop2_10_inv_isAsymorphism`, `prop2_11_leftCoarseGroup_iff`, `remark2_12_discrete_and_bounded`, `remark2_12_finitary`, `remark2_12_leftInvariantPseudoMetric` |
| Defs. 2.13–2.16 (L205–219), Thm. 2.17 (L221–227) | `CoarseSpace.{IsUniformlyBoundedFamily,HasAsymptoticDimLE,asymptoticDim,torsionFreeRank}`; `def2_13_uniformlyBounded_iff`, `def2_15_uniformlyBounded_groupIdeal_iff`, `thm2_17_dranishnikovSmith_addCommGroup`, `thm2_17_dranishnikovSmith_commGroup` |
| Def. 3.1 (L236–242) | `CoarseDynamicalSystem`, `UnifiedDynamicalSystemInt`, `UnifiedDynamicalSystemReal` |
| Rem. 3.2(i)–(ii) (L243–254) | `isCoarseEquiv_intCast_metricGroup`, `isCoarselyEquivalent_int_real_metricGroup`, `remark3_2_finitary_int_real_not_coarselyEquivalent`, `CoarseDynamicalSystem.restrict` |
| Def. 3.3 (L256–266), Thm. 3.4 (L271–282) | `IsCoarseConjugate`, `CoarseConjugate`, `IsCoarseConjugate.{refl,symm,trans}`, `CoarseConjugate.{refl,symm,trans}` |
| Def. 3.5 (L284–286), Prose L287, Thm. 3.6 (L289–294) | `CoarseDynamicalSystem.coarseOrbit`, `IsCoarseConjugate.image_coarseOrbit`, `CoarseDynamicalSystem.orbit_div_wellDefined_iff_normal`, `not_exists_orbitDiv_sym3` |
| Def. 3.7 (L297–299), Rem. 3.8 (L301–306), Thm. 3.9 (L308–318), Thm. 3.10 (L320–336) | `not_exists_isLeftGroupCoarse_sum_mul_zmod2_unit` (counterexample), `CoarseDynamicalSystem.coprod`, `IsCoarseConjugate.coprod`, `CoarseConjugate.coprod` |
| Rem. 3.11 (L337–340) | `CoarseDynamicalSystem.prod`, `IsCoarseConjugate.prod`, `CoarseConjugate.prod` |
| Def. 3.12 (L345–347), Prop. 3.13 (L348–350), Prop. 3.14 (L351–357), Rem. 3.15 (L358–360) | `CoarseSpace.{powerExpRel,powerset,powersetEquiv}`; `prop3_13_powerset_coarseSpace`, `prop3_14_powerset_functoriality` |
| Def. 3.16 (L362–369), Thm. 3.17 (L371–378) | `CoarseDynamicalSystem.setValued`, `intertwining_powerset_iff`, `IsCoarseConjugate.setValued`, `CoarseConjugate.setValued` |

## Formalization Notes

Reference source: Najmeh Khajoei, *Unified dynamical systems on coarse spaces*, `arXiv:2105.02729` (version `v1`, `main.tex`).

### 1. Coproduct coarse structure on the time group in Remark 3.8 and Theorems 3.9–3.10 (`main.tex:300–336`)

- **Compiled statement**: Following Definition 3.7 (`main.tex:297–299`), line 300 writes the elements of the disjoint union as pairs `M ⊔ M̃ = {((1, m)(2, m̃)) : m ∈ M, m̃ ∈ M̃}` (a Cartesian product rather than a disjoint union), Remark 3.8 (`main.tex:301–306`) defines the group operation componentwise on such pairs, and the proof of Theorem 3.9 (`main.tex:313`) states that *both* `M ⊔ M̃` and `G ⊔ G̃` are equipped with the coproduct coarse structure of Definition 2.3 (`main.tex:111–113`).
- **Discrepancy**: On a genuine disjoint union `G₁ ⊕ G₂` equipped with the coproduct coarse structure `CoarseSpace.sum` of Definition 2.3, there need not exist *any* group structure making `(G₁ ⊕ G₂, CoarseSpace.sum)` a left coarse group, because left-multiplication maps must be asymorphisms and hence all coarse connected components of a left coarse group must have the same size.
- **Formal counterexample**:
  - `Papers.arxiv_2105_02729.isLeftGroupCoarse_zmod2_top_and_unit_bot` verifies that `(Multiplicative (ZMod 2), ⊤)` and `(Unit, ⊥)` are genuine left coarse groups.
  - `Papers.arxiv_2105_02729.not_exists_isLeftGroupCoarse_sum_mul_zmod2_unit` (and `Papers.arxiv_2105_02729.not_exists_isLeftGroupCoarse_sum_of_nontrivial_top_bot`) proves under standard Lean axioms that no `Group` structure on `Multiplicative (ZMod 2) ⊕ Unit` makes the coproduct coarse structure `CoarseSpace.sum ⊤ ⊥` a left group coarse structure.
- **Sharp repair**: Keep the genuine disjoint union state space `(M₁ ⊕ M₂, CoarseSpace.sum)` (Definition 2.3) and genuine coproduct maps `φ^g ⊔ φ̃^{g̃}` (`Equiv.sumCongr`, Definition 3.7), paired with the direct product coarse time group `(G₁ × G₂, Prod.instCoarseSpace)` carrying the exact componentwise multiplication of Remark 3.8 (`CoarseSpace.IsLeftGroupCoarse.prod`). Under this repair, both Theorem 3.9 (`Papers.arxiv_2105_02729.CoarseDynamicalSystem.coprod`) and Theorem 3.10 (`Papers.arxiv_2105_02729.IsCoarseConjugate.coprod`) hold in full generality; Remark 3.11 for product state spaces `(M₁ × M₂, Prod.instCoarseSpace)` is likewise formalized in `Papers.arxiv_2105_02729.CoarseDynamicalSystem.prod` and `Papers.arxiv_2105_02729.IsCoarseConjugate.prod`.

### 2. Prose claim that every coarse orbit `O^G(m)` is a coarse group (`main.tex:287`)

- **Compiled statement**: Immediately after Definition 3.5 (`main.tex:287`), the paper states that `O^G(m)` is a coarse group via the operation `φ^g(m) * φ^{g̃⁻¹}(m) = φ^{g * g̃⁻¹}(m)`.
- **Discrepancy**: This binary operation on `O^G(m)` is well-defined if and only if the stabilizer `Stab_G(m)` is a normal subgroup of `G`. When `Stab_G(m)` is not normal, two group elements `g₁, g₂` with `φ^{g₁}(m) = φ^{g₂}(m)` can yield distinct images `φ^{g₁ * g̃⁻¹}(m) ≠ φ^{g₂ * g̃⁻¹}(m)`.
- **Formal counterexample and characterization**:
  - `Papers.arxiv_2105_02729.exists_coarseDynamicalSystem_orbit_op_not_wellDefined` and `Papers.arxiv_2105_02729.not_exists_orbitDiv_sym3` exhibit the natural action of `Equiv.Perm (Fin 3)` on `Fin 3` (both with the bounded coarse structure `⊤`) at `m = 0`, where no operation `op : O^G(0) → O^G(0) → O^G(0)` satisfies `op (φ^g(0)) (φ^{g̃}(0)) = φ^{g * g̃⁻¹}(0)`.
  - `Papers.arxiv_2105_02729.CoarseDynamicalSystem.orbit_div_wellDefined_iff_normal` proves the sharp necessary and sufficient condition: the operation is well-defined if and only if `S.stabilizer m` is normal in `G` (in particular, whenever the action is free, `CoarseDynamicalSystem.orbit_div_wellDefined_of_free`).

### 3. Additional hypotheses for sub-coarse dynamical systems in Remark 3.2(ii) (`main.tex:252–254`)

- **Compiled statement**: Remark 3.2(ii) states that for a coarse dynamical system `[(M, E_M), φ, (G, E_G, *)]`, a subset `N ⊂ M`, and a subgroup `H ≤ G`, one obtains a sub-coarse dynamical system `[(N, E_N), φ|_N, (H, E_H, *)]` using the subspace coarse structures on `N` and `H`.
- **Formalization note**: For the restricted triple to satisfy Definition 3.1, two standard implicit assumptions are made explicit in `Papers.arxiv_2105_02729.CoarseDynamicalSystem.restrict`:
  1. `hNne : N.Nonempty`, because Definition 3.1 requires the underlying coarse space of a coarse dynamical system to be non-empty;
  2. `hinv : ∀ h ∈ H, ∀ m ∈ N, S.evol h m ∈ N`, so that each restricted evolution operator `φ^h|_N` (`h ∈ H`) maps `N` into `N` (and, since `H` is closed under inverses, forms an asymorphism `N ≃ N` with inverse `φ^{h⁻¹}|_N`).

### 4. Minor typographical slips corrected in formalization

- `main.tex:177`: writes `E_H^l := ({e} × H)G` where `E_H^r` is intended for the right `I`-group coarse structure (`CoarseSpace.rightGroupEntourage`).
- `main.tex:274`: Theorem 3.4(ii) concludes that `(k ∘ f, l ∘ h)` is a coarse conjugacy into `[(M̃, E_{M̃}), φ̃, (G̃, E_{G̃}, *̃)]` instead of `[(M̄, E_{M̄}), φ̄, (Ḡ, E_{Ḡ}, *̄)]`, as confirmed by the proof at `main.tex:280–281` (`IsCoarseConjugate.trans`).
- `main.tex:373`: Theorem 3.17 writes `φ, φ̃` on the powersets `P(M), P(M̃)` where `exp φ, exp φ̃` are intended, as confirmed by Definition 3.16 (`main.tex:362–368`) and the proof at `main.tex:376–377` (`IsCoarseConjugate.setValued`).
