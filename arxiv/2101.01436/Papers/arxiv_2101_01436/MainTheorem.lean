module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Ygouf, "Isoperiodic Dynamics in
   Rank 1 Affine Invariant Orbifolds", arXiv:2101.01436v1, https://arxiv.org/abs/2101.01436v1, DOI:
   https://doi.org/10.1093/imrn/rnab153. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi
public import Papers.arxiv_2101_01436.LeafSpaceMeasure

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.FiniteCovolumeSubgroup
import PaperLib.MeasureTheory.Constructions.OpenSection

/-!
# Theorem A: Dichotomy and Ergodicity of the $\mathcal{M}$-Isoperiodic Foliation in Rank $1$

Formalization of Section 3 and Theorem A of Florent Ygouf,
*Isoperiodic dynamics in rank 1 affine invariant orbifolds*
(`isoperiodic_in_rank_1.tex`, `arXiv:2101.01436v1`):

- `rankOne_isoperiodic_dichotomy` (under standard Lean axioms on
  `IsRankOneIsoperiodicOrbifold SL(2, ℝ) leaf`): either all leaves are closed in $\mathcal{M}_1$,
  or all leaves are dense in $\mathcal{M}_1$ and the foliation is ergodic with respect to $m$.
- `rankOne_isoperiodic_dichotomy_of_isRankOnePeriodSubmanifold` and
  `rankOne_isoperiodic_dichotomy_of_isAffineInvariantMeasure` (both under standard Lean axioms):
  specializations to multi-branch rank-$1$ period-chart orbifolds and affine invariant measures.
- `rankOne_isoperiodic_dichotomy_of_orbitClosure`: specialization to $\mathrm{SL}_2(\mathbb{R})$-
  orbit closures in Abelian differential strata via the upstream allowlisted megatheorem
  `Dynamics.eskinMirzakhaniMohammadi_orbitClosure`.

## Main declarations

- `Papers.arxiv_2101_01436.rankOne_isoperiodic_dichotomy`,
  `Papers.arxiv_2101_01436.rankOne_isoperiodic_dichotomy_of_isRankOnePeriodSubmanifold`,
  `Papers.arxiv_2101_01436.rankOne_isoperiodic_dichotomy_of_isAffineInvariantMeasure`,
  `Papers.arxiv_2101_01436.rankOne_isoperiodic_dichotomy_of_orbitClosure`.

## Source correspondence

- `isoperiodic_in_rank_1.tex`:
  - Theorem A (`lines 48–50, 138–149`):
    `rankOne_isoperiodic_dichotomy`,
    `rankOne_isoperiodic_dichotomy_of_isRankOnePeriodSubmanifold`,
    `rankOne_isoperiodic_dichotomy_of_isAffineInvariantMeasure`,
    `rankOne_isoperiodic_dichotomy_of_orbitClosure`.

## Formalization notes

None.
-/

public section

noncomputable section

open Dynamics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Dynamics ENNReal Manifold MatrixGroups Pointwise

namespace Papers.arxiv_2101_01436

section MainTheorem

private lemma isFoliationErgodic_of_ae_leafCondExpProba_eq {M₁ : Type*}
    [m₁ : MeasurableSpace M₁] [StandardBorelSpace M₁]
    (leaf : M₁ → Set M₁) (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x)
    (m : Measure M₁) [IsFiniteMeasure m] (ν : ProbabilityMeasure M₁)
    (hπ_ae : ∀ᵐ z ∂m, leafCondExpProba leaf hself heq m z = ν) :
    IsFoliationErgodic leaf m := by
  refine isFoliationErgodic_of_ae_const hself heq fun f hf hconst ↦ ?_
  obtain ⟨𝔣, -, h𝔣_ae⟩ := exists_measurable_comp_leafCondExpProba_ae_eq leaf hself heq m hf hconst
  refine ⟨𝔣 ν, ?_⟩
  filter_upwards [hπ_ae, h𝔣_ae] with z hzπ hz𝔣
  rw [hz𝔣, Function.comp_apply, hzπ]

private lemma forall_dense_leaf_of_isFoliationErgodic {M₁ : Type*} [TopologicalSpace M₁]
    [SecondCountableTopology M₁] [MulAction SL(2, ℝ) M₁]
    [MeasurableSpace M₁] [BorelSpace M₁]
    (leaf : M₁ → Set M₁) [hR : IsRankOneIsoperiodicOrbifold SL(2, ℝ) leaf]
    (m : Measure M₁) [IsProbabilityMeasure m] [SMulInvariantMeasure SL(2, ℝ) M₁ m]
    (hErg : IsFoliationErgodic leaf m) :
    ∀ y : M₁, Dense (leaf y) := by
  let _ : ContinuousSMul SL(2, ℝ) M₁ := hR.continuousSMul
  have _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have _ : SecondCountableTopology SL(2, ℝ) :=
    TopologicalSpace.secondCountableTopology_induced SL(2, ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ) Subtype.val
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense SL(2, ℝ)
  have hsat_conull : ∀ U : Set M₁, IsOpen U → U.Nonempty → m (leafSaturation leaf U)ᶜ = 0 := by
    intro U hUo hUne
    let S : Set M₁ := leafSaturation leaf U
    have hSo : IsOpen S := isOpen_leafSaturation (G := SL(2, ℝ)) leaf hUo
    have hSsat : Dynamics.IsLeafSaturated (fun u v ↦ v ∈ leaf u) S :=
      isLeafSaturated_leafSaturation hR.leaf_eq_of_mem U
    have hSne : S.Nonempty := hUne.mono (subset_leafSaturation hR.mem_leaf_self U)
    obtain ⟨s₀, hs₀S⟩ := hSne
    have hcov : (⋃ d ∈ D, (d • ·) ⁻¹' S) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
      obtain ⟨g₀, hg₀⟩ := IsRankOneIsoperiodicOrbifold.exists_smul_mem_leaf SL(2, ℝ) leaf z s₀
      have hg₀S : g₀ • z ∈ S := hSsat s₀ hs₀S (g₀ • z) hg₀
      have hV_open : IsOpen ((fun g : SL(2, ℝ) ↦ g • z) ⁻¹' S) :=
        hSo.preimage (continuous_smul.comp (continuous_id.prodMk continuous_const))
      obtain ⟨d, hdV, hdD⟩ :=
        hD_dense.inter_open_nonempty ((fun g : SL(2, ℝ) ↦ g • z) ⁻¹' S) hV_open ⟨g₀, hg₀S⟩
      exact Set.mem_biUnion hdD hdV
    rcases hErg S hSo.measurableSet hSsat with h0 | hc
    · exfalso
      have huniv0 : m Set.univ = 0 := by
        rw [← hcov, measure_biUnion_null_iff hD_count]
        intro d _
        rw [MeasureTheory.measure_preimage_smul m d S]
        exact h0
      rw [measure_univ] at huniv0
      exact one_ne_zero huniv0
    · exact hc
  let ℬ : Set (Set M₁) := TopologicalSpace.countableBasis M₁
  have hℬ_null : m (⋃ U ∈ ℬ, (leafSaturation leaf U)ᶜ) = 0 := by
    rw [measure_biUnion_null_iff (TopologicalSpace.countable_countableBasis M₁)]
    intro U hU
    exact hsat_conull U (TopologicalSpace.isOpen_of_mem_countableBasis hU)
      (TopologicalSpace.nonempty_of_mem_countableBasis hU)
  have hinter_ne : (⋃ U ∈ ℬ, (leafSaturation leaf U)ᶜ)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp, measure_univ] at hℬ_null
    exact one_ne_zero hℬ_null
  obtain ⟨x₀, hx₀⟩ := hinter_ne
  have hx₀_all : ∀ U ∈ ℬ, x₀ ∈ leafSaturation leaf U := by
    intro U hU
    by_contra hnot
    exact hx₀ (Set.mem_biUnion hU hnot)
  have hx₀_dense : Dense (leaf x₀) := by
    rw [dense_iff_inter_open]
    intro V hVo ⟨v, hvV⟩
    obtain ⟨U, hUℬ, hvU, hUV⟩ :=
      (TopologicalSpace.isBasis_countableBasis M₁).exists_subset_of_mem_open hvV hVo
    obtain ⟨u, huU, hx₀u⟩ := mem_leafSaturation_iff.mp (hx₀_all U hUℬ)
    exact ⟨u, hUV huU, (leafSetoid leaf hR.mem_leaf_self hR.leaf_eq_of_mem).symm hx₀u⟩
  intro y
  obtain ⟨g, hg⟩ := IsRankOneIsoperiodicOrbifold.exists_smul_mem_leaf SL(2, ℝ) leaf x₀ y
  have hleaf_eq : leaf y = (Homeomorph.smul g) '' leaf x₀ := by
    rw [← hR.leaf_eq_of_mem hg, hR.leaf_smul g x₀]
    rfl
  rw [hleaf_eq, dense_iff_inter_open]
  intro W hWo ⟨w, hwW⟩
  obtain ⟨z, hz_pre, hz_leaf⟩ := dense_iff_inter_open.mp hx₀_dense ((Homeomorph.smul g) ⁻¹' W)
    (hWo.preimage (Homeomorph.smul g).continuous) ⟨(Homeomorph.smul g).symm w, by simpa using hwW⟩
  exact ⟨g • z, hz_pre, ⟨z, hz_leaf, rfl⟩⟩

/-- **Theorem A (rank-$1$ isoperiodic orbifold dichotomy)**: on a second-countable
standard Borel rank-$1$ isoperiodic orbifold `(M₁, leaf)` equipped with an
$\mathrm{SL}_2(\mathbb{R})$-invariant Borel probability measure `m`, either all leaves of `leaf`
are closed in `M₁` or all leaves are dense in `M₁` and `leaf` is ergodic with respect to `m`. -/
theorem rankOne_isoperiodic_dichotomy {M₁ : Type*} [TopologicalSpace M₁]
    [SecondCountableTopology M₁] [MulAction SL(2, ℝ) M₁]
    [m₁ : MeasurableSpace M₁] [BorelSpace M₁] [StandardBorelSpace M₁]
    (leaf : M₁ → Set M₁) [hR : IsRankOneIsoperiodicOrbifold SL(2, ℝ) leaf]
    (m : Measure M₁) [IsProbabilityMeasure m] [SMulInvariantMeasure SL(2, ℝ) M₁ m] :
    (∀ y : M₁, IsClosed (leaf y)) ∨ ((∀ y : M₁, Dense (leaf y)) ∧ IsFoliationErgodic leaf m) := by
  have _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) := Pi.locallyCompactSpace_of_finite
  have _ : LocallyCompactSpace SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  have _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have _ : SecondCountableTopology SL(2, ℝ) :=
    TopologicalSpace.secondCountableTopology_induced SL(2, ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ) Subtype.val
  let _ : ContinuousSMul SL(2, ℝ) M₁ := hR.continuousSMul
  have _ : MeasurableSMul₂ SL(2, ℝ) M₁ := ⟨continuous_smul.measurable⟩
  let _ : MulAction SL(2, ℝ) (ProbabilityMeasure M₁) :=
    ProbabilityTheory.probPushforwardMulAction SL(2, ℝ) M₁
  have _ : StandardBorelSpace (ProbabilityMeasure M₁) :=
    ProbabilityTheory.standardBorelSpace_probabilityMeasure_of_standardBorel M₁
  have _ : MeasurableSMul₂ SL(2, ℝ) (ProbabilityMeasure M₁) :=
    ⟨ProbabilityTheory.measurable_uncurry_mapSMulProb⟩
  have _ : IsTransitiveFoliation SL(2, ℝ) leaf := hR.toIsTransitiveFoliation
  obtain ⟨π', x₀, hπ'_meas, hπ'_equiv, hπ'_ae, -, horb_null⟩ :=
    exists_equivariant_leafCondExpProba_orbit_conull SL(2, ℝ) leaf m
  let ν : ProbabilityMeasure M₁ := π' x₀
  let H : Subgroup SL(2, ℝ) := MulAction.stabilizer SL(2, ℝ) ν
  have hH_closed : IsClosed (H : Set SL(2, ℝ)) :=
    PaperLib.MeasureTheory.isClosed_stabilizer_of_measurableSMul₂ ν
  have hBorel_quot : BorelSpace (SL(2, ℝ) ⧸ H) :=
    PaperLib.MeasureTheory.borelSpace_quotientGroup_of_isClosed H hH_closed
  have _ : SMulInvariantMeasure SL(2, ℝ) (ProbabilityMeasure M₁)
      (Measure.map (leafCondExpProba leaf hR.mem_leaf_self hR.leaf_eq_of_mem m) m) :=
    smulInvariantMeasure_map_leafCondExpProba SL(2, ℝ) leaf hR.mem_leaf_self hR.leaf_eq_of_mem
      hR.leaf_smul m
  have hν_meas_smul : Measurable fun g : SL(2, ℝ) ↦ g • ν :=
    measurable_smul.comp (measurable_id.prodMk measurable_const)
  obtain ⟨μ₀, hμ₀_prob, hμ₀_inv, -⟩ :=
    PaperLib.MeasureTheory.exists_smulInvariant_probMeasure_quotient_of_orbit_conull hν_meas_smul
      (Measure.map (leafCondExpProba leaf hR.mem_leaf_self hR.leaf_eq_of_mem m) m) horb_null
  rcases @discrete_or_eq_top_of_closed_smulInvariant_probMeasure_sl2 H hH_closed
      (QuotientGroup.measurableSpace H) hBorel_quot μ₀ hμ₀_prob hμ₀_inv with hdisc | htop
  · left
    let Γ := leafStabilizer SL(2, ℝ) leaf hR.mem_leaf_self hR.leaf_eq_of_mem hR.leaf_smul x₀
    have hΓ_le : Γ ≤ H := by
      intro g hg
      rw [mem_leafStabilizer_iff] at hg
      rw [MulAction.mem_stabilizer_iff]
      change ProbabilityTheory.mapSMulProb g (π' x₀) = π' x₀
      rw [← hπ'_equiv g x₀]
      exact const_of_measurable_leafSaturated_of_standardBorel hπ'_meas hg
    have hΓ_disc : DiscreteTopology Γ := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro γ
      obtain ⟨U, hUo, hU_eq⟩ := isOpen_induced_iff.mp
        (isOpen_discrete ({⟨γ.1, hΓ_le γ.2⟩} : Set H))
      rw [isOpen_induced_iff]
      refine ⟨U, hUo, ?_⟩
      ext γ'
      have h1 : (⟨γ'.1, hΓ_le γ'.2⟩ : H) ∈ Subtype.val ⁻¹' U ↔
          (⟨γ'.1, hΓ_le γ'.2⟩ : H) ∈ ({⟨γ.1, hΓ_le γ.2⟩} : Set H) := by
        rw [hU_eq]
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq,
        SetLike.coe_eq_coe] using h1
    exact fun y ↦ isClosed_leaf_of_discreteTopology_leafStabilizer SL(2, ℝ) leaf hΓ_disc y
  · right
    have horb_eq : MulAction.orbit SL(2, ℝ) ν = {ν} := by
      ext ω
      simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ ⟨1, by rw [one_smul, h]⟩⟩
      rintro ⟨g, rfl⟩
      have hgH : g ∈ H := htop ▸ Subgroup.mem_top g
      exact MulAction.mem_stabilizer_iff.mp hgH
    rw [horb_eq] at horb_null
    rw [Measure.map_apply (measurable_leafCondExpProba_ambient leaf hR.mem_leaf_self
      hR.leaf_eq_of_mem m) (measurableSet_singleton ν).compl] at horb_null
    have hπ_ae : ∀ᵐ z ∂m, leafCondExpProba leaf hR.mem_leaf_self hR.leaf_eq_of_mem m z = ν :=
      ae_iff.mpr horb_null
    have hErg : IsFoliationErgodic leaf m :=
      isFoliationErgodic_of_ae_leafCondExpProba_eq leaf hR.mem_leaf_self hR.leaf_eq_of_mem m ν hπ_ae
    exact ⟨forall_dense_leaf_of_isFoliationErgodic leaf m hErg, hErg⟩

/-- **Theorem A (rank-$1$ period-chart orbifold specialization)**: dichotomy under
standard Lean axioms for any closed connected rank-$1$ affine invariant period orbifold
`M ⊆ unitAreaLocus A` equipped with an $\mathrm{SL}_2(\mathbb{R})$-invariant Borel probability
measure `m`. -/
theorem rankOne_isoperiodic_dichotomy_of_isRankOnePeriodSubmanifold {g d : ℕ} {hgd : 2 * g ≤ d}
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [StandardBorelSpace X] [ChartedSpace (PeriodSpace d) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]
    {F : unitAreaLocus A → Set (unitAreaLocus A)} {M : Set (unitAreaLocus A)}
    [hRO : IsRankOnePeriodSubmanifold g d hgd A F M] (m : Measure M)
    [IsProbabilityMeasure m]
    (hm_inv :
      let _ := unitAreaSpecialLinearAct A hpm.area_sl2_invariant
      let _ : MulAction SL(2, ℝ) M :=
        { smul := fun B y ↦ ⟨B • y.1, hRO.sl2_invariant_M B y.1 y.2⟩
          one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
          mul_smul := fun B₁ B₂ y ↦ Subtype.ext (mul_smul B₁ B₂ y.1) }
      SMulInvariantMeasure SL(2, ℝ) M m) :
    (∀ y : M, IsClosed (mIsoperiodicLeaf F M y)) ∨
      ((∀ y : M, Dense (mIsoperiodicLeaf F M y)) ∧
        IsFoliationErgodic (mIsoperiodicLeaf F M) m) := by
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hpm.area_sl2_invariant
  let _ : MulAction SL(2, ℝ) M :=
    { smul := fun B y ↦ ⟨B • y.1, hRO.sl2_invariant_M B y.1 y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
      mul_smul := fun B₁ B₂ y ↦ Subtype.ext (mul_smul B₁ B₂ y.1) }
  have _ : IsQuadraticConeScaling A := hpm.isQuadraticConeScaling
  have _ : StandardBorelSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).measurableSet.standardBorel
  have _ : StandardBorelSpace M := hRO.isClosed_M.measurableSet.standardBorel
  have _ : BorelSpace (unitAreaLocus A) := Subtype.borelSpace _
  have _ : BorelSpace M := Subtype.borelSpace _
  have _ : IsRankOneIsoperiodicOrbifold SL(2, ℝ) (mIsoperiodicLeaf F M) :=
    hRO.toIsRankOneIsoperiodicOrbifold
  exact rankOne_isoperiodic_dichotomy (mIsoperiodicLeaf F M) m

/-- **Theorem A (affine invariant measure specialization)**: dichotomy under
standard Lean axioms for an affine invariant measure `ν` (`IsAffineInvariantMeasure d A ν`) whose
topological support `ν.support` carries a rank-$1$ period-chart structure. -/
theorem rankOne_isoperiodic_dichotomy_of_isAffineInvariantMeasure {g d : ℕ} {hgd : 2 * g ≤ d}
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [StandardBorelSpace X] [ChartedSpace (PeriodSpace d) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    {A : X → ℝ} [hpm : IsIntegralPeriodManifold d X A]
    {F : unitAreaLocus A → Set (unitAreaLocus A)}
    (ν : Measure (unitAreaLocus A)) (hν : IsAffineInvariantMeasure d A ν)
    [hRO : IsRankOnePeriodSubmanifold g d hgd A F ν.support] :
    let _ := unitAreaSpecialLinearAct A hpm.area_sl2_invariant
    let _ : MulAction SL(2, ℝ) ν.support :=
      { smul := fun B y ↦ ⟨B • y.1, hRO.sl2_invariant_M B y.1 y.2⟩
        one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
        mul_smul := fun B₁ B₂ y ↦ Subtype.ext (mul_smul B₁ B₂ y.1) }
    let m : Measure ν.support := Measure.comap Subtype.val ν
    IsProbabilityMeasure m ∧
      SMulInvariantMeasure SL(2, ℝ) ν.support m ∧
      ((∀ y : ν.support, IsClosed (mIsoperiodicLeaf F ν.support y)) ∨
        ((∀ y : ν.support, Dense (mIsoperiodicLeaf F ν.support y)) ∧
          IsFoliationErgodic (mIsoperiodicLeaf F ν.support) m)) := by
  dsimp only
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hpm.area_sl2_invariant
  let _ : MulAction SL(2, ℝ) ν.support :=
    { smul := fun B y ↦ ⟨B • y.1, hRO.sl2_invariant_M B y.1 y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
      mul_smul := fun B₁ B₂ y ↦ Subtype.ext (mul_smul B₁ B₂ y.1) }
  have _ : BorelSpace (unitAreaLocus A) := hν.1
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have _ : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν := hν.smulInvariantMeasure_sl2
  have _ : ContinuousSMul SL(2, ℝ) X := hpm.continuousSMul_sl2
  have _ : ContinuousSMul SL(2, ℝ) (unitAreaLocus A) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hι : MeasurableEmbedding (Subtype.val : ν.support → unitAreaLocus A) :=
    MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet
  let m : Measure ν.support := Measure.comap Subtype.val ν
  have hsupp_compl : ν ν.supportᶜ = 0 := ae_iff.mp Measure.support_mem_ae
  have hm_prob : IsProbabilityMeasure m := ⟨by
    rw [hι.comap_apply, Subtype.coe_image_univ,
      (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).mp hsupp_compl]⟩
  have hm_inv : SMulInvariantMeasure SL(2, ℝ) ν.support m := ⟨fun B s hs ↦ by
    rw [hι.comap_apply, hι.comap_apply]
    have himg : Subtype.val '' ((B • · : ν.support → ν.support) ⁻¹' s) =
        (B • · : unitAreaLocus A → unitAreaLocus A) ⁻¹' (Subtype.val '' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨B • y, hy, rfl⟩
      · rintro ⟨z, hz, hxz⟩
        have hx_supp : x ∈ ν.support := by
          have h1 : B⁻¹ • z.1 ∈ ν.support := hRO.sl2_invariant_M B⁻¹ z.1 z.2
          rwa [hxz, inv_smul_smul] at h1
        have hsub : (⟨x, hx_supp⟩ : ν.support) = B⁻¹ • z :=
          Subtype.ext (by change x = B⁻¹ • z.1; rw [hxz, inv_smul_smul])
        have hmem : B • (⟨x, hx_supp⟩ : ν.support) ∈ s := by
          rw [hsub, smul_inv_smul]
          exact hz
        exact ⟨⟨x, hx_supp⟩, hmem, rfl⟩
    rw [himg]
    exact SMulInvariantMeasure.measure_preimage_smul B (hι.measurableSet_image.mpr hs)⟩
  exact ⟨hm_prob, hm_inv,
    rankOne_isoperiodic_dichotomy_of_isRankOnePeriodSubmanifold (g := g) (d := d) (hgd := hgd)
      (A := A) (F := F) (M := ν.support) (hRO := hRO) m hm_inv⟩

/-- **Theorem A (Eskin–Mirzakhani–Mohammadi orbit-closure specialization)**:
on an Abelian differential stratum `(X, A)` (`IsAbelianStratum g κ A`), for any point
`x : unitAreaLocus A` whose $\mathrm{SL}_2(\mathbb{R})$-orbit closure
`M := closure (MulAction.orbit SL(2, ℝ) x)` carries a rank-$1$ period-chart structure
`IsRankOnePeriodSubmanifold g (abelianPeriodDim g m) hgd A F M`,
`Dynamics.eskinMirzakhaniMohammadi_orbitClosure` provides the canonical affine invariant measure
`ν` supported on `M`, and either all $\mathcal{M}$-isoperiodic leaves in `M` are closed or all
are dense in `M` and the foliation is ergodic with respect to `ν`. -/
theorem rankOne_isoperiodic_dichotomy_of_orbitClosure (g : ℕ) {m : ℕ} (κ : Fin m → ℕ)
    (hgd : 2 * g ≤ abelianPeriodDim g m) {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X]
    (A : X → ℝ) [hS : IsAbelianStratum g κ A] (x : unitAreaLocus A)
    (F : unitAreaLocus A → Set (unitAreaLocus A))
    [hRO :
      let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
      let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
        unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
      IsRankOnePeriodSubmanifold g (abelianPeriodDim g m) hgd A F
        (closure (MulAction.orbit SL(2, ℝ) x))] :
    let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
    let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
      unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
    ∃ ν : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A ν ∧
      ν.support = closure (MulAction.orbit SL(2, ℝ) x) ∧
      let _ : MulAction SL(2, ℝ) (closure (MulAction.orbit SL(2, ℝ) x)) :=
        { smul := fun B y ↦ ⟨B • y.1, hRO.sl2_invariant_M B y.1 y.2⟩
          one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
          mul_smul := fun B₁ B₂ y ↦ Subtype.ext (mul_smul B₁ B₂ y.1) }
      let mM : Measure (closure (MulAction.orbit SL(2, ℝ) x)) := Measure.comap Subtype.val ν
      IsProbabilityMeasure mM ∧
      SMulInvariantMeasure SL(2, ℝ) (closure (MulAction.orbit SL(2, ℝ) x)) mM ∧
      ((∀ y : closure (MulAction.orbit SL(2, ℝ) x),
          IsClosed (mIsoperiodicLeaf F (closure (MulAction.orbit SL(2, ℝ) x)) y)) ∨
        ((∀ y : closure (MulAction.orbit SL(2, ℝ) x),
            Dense (mIsoperiodicLeaf F (closure (MulAction.orbit SL(2, ℝ) x)) y)) ∧
          IsFoliationErgodic (mIsoperiodicLeaf F (closure (MulAction.orbit SL(2, ℝ) x))) mM)) := by
  dsimp only
  let _ : IsIntegralPeriodManifold (abelianPeriodDim g m) X A := hS.periodManifold
  let _ : MulAction SL(2, ℝ) (unitAreaLocus A) :=
    unitAreaSpecialLinearAct A hS.periodManifold.area_sl2_invariant
  have _ : PolishSpace X := TopologicalSpace.polishSpace_of_locallyCompact_secondCountable X
  have _ : StandardBorelSpace X := standardBorel_of_polish
  obtain ⟨-, -, ν, hν, hsupp⟩ := eskinMirzakhaniMohammadi_orbitClosure g κ A x
  let M : Set (unitAreaLocus A) := closure (MulAction.orbit SL(2, ℝ) x)
  let _ : MulAction SL(2, ℝ) M :=
    { smul := fun B y ↦ ⟨B • y.1, hRO.sl2_invariant_M B y.1 y.2⟩
      one_smul := fun y ↦ Subtype.ext (one_smul _ y.1)
      mul_smul := fun B₁ B₂ y ↦ Subtype.ext (mul_smul B₁ B₂ y.1) }
  have _ : BorelSpace (unitAreaLocus A) := hν.1
  have _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have _ : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus A) ν := hν.smulInvariantMeasure_sl2
  have _ : ContinuousSMul SL(2, ℝ) X := hS.periodManifold.continuousSMul_sl2
  have _ : ContinuousSMul SL(2, ℝ) (unitAreaLocus A) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hM_closed : IsClosed M := isClosed_closure
  have hι : MeasurableEmbedding (Subtype.val : M → unitAreaLocus A) :=
    MeasurableEmbedding.subtype_coe hM_closed.measurableSet
  let mM : Measure M := Measure.comap Subtype.val ν
  have hM_compl : ν Mᶜ = 0 := by
    change ν (closure (MulAction.orbit SL(2, ℝ) x))ᶜ = 0
    rw [← hsupp]
    exact ae_iff.mp Measure.support_mem_ae
  have hmM_prob : IsProbabilityMeasure mM := ⟨by
    rw [hι.comap_apply, Subtype.coe_image_univ,
      (prob_compl_eq_zero_iff hM_closed.measurableSet).mp hM_compl]⟩
  have hmM_inv : SMulInvariantMeasure SL(2, ℝ) M mM := ⟨fun B s hs ↦ by
    rw [hι.comap_apply, hι.comap_apply]
    have himg : Subtype.val '' ((B • · : M → M) ⁻¹' s) =
        (B • · : unitAreaLocus A → unitAreaLocus A) ⁻¹' (Subtype.val '' s) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨B • y, hy, rfl⟩
      · rintro ⟨w, hw, hzw⟩
        have hz_M : z ∈ M := by
          have h1 : B⁻¹ • w.1 ∈ M := hRO.sl2_invariant_M B⁻¹ w.1 w.2
          rwa [hzw, inv_smul_smul] at h1
        have hsub : (⟨z, hz_M⟩ : M) = B⁻¹ • w :=
          Subtype.ext (by change z = B⁻¹ • w.1; rw [hzw, inv_smul_smul])
        have hmem : B • (⟨z, hz_M⟩ : M) ∈ s := by
          rw [hsub, smul_inv_smul]
          exact hw
        exact ⟨⟨z, hz_M⟩, hmem, rfl⟩
    rw [himg]
    exact SMulInvariantMeasure.measure_preimage_smul B (hι.measurableSet_image.mpr hs)⟩
  exact ⟨ν, hν, hsupp, hmM_prob, hmM_inv,
    rankOne_isoperiodic_dichotomy_of_isRankOnePeriodSubmanifold (g := g)
      (d := abelianPeriodDim g m) (hgd := hgd) (A := A) (F := F)
      (M := closure (MulAction.orbit SL(2, ℝ) x)) (hRO := hRO) mM hmM_inv⟩

end MainTheorem

end Papers.arxiv_2101_01436
end
