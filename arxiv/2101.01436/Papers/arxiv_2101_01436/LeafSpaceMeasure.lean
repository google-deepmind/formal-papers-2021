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

public import PaperLib.MeasureTheory.Group.MeasurableOrbit
public import PaperLib.Probability.Kernel.EquivariantCondExp
public import Papers.arxiv_2101_01436.RankOneIsoperiodic

/-!
# Measure-Theoretic Leaf Space $\mathcal{P}(\mathcal{M}_1)$ and Propositions 2, 3, 4

Formalization under standard Lean axioms of Section 2 (`lines 62–133`) of Florent Ygouf,
*Isoperiodic dynamics in rank 1 affine invariant orbifolds*
(`isoperiodic_in_rank_1.tex`, `arXiv:2101.01436v1`):

1. **Leaf-saturated sets, $\mathcal{A}_{\mathrm{sat}}$, and foliation ergodicity
   (`lines 52–53, 70, 80`)**: openness of saturations of open sets in a rank-$1$ isoperiodic
   orbifold (`isOpen_leafSaturation`), characterization of saturation via leaf containment
   (`isLeafSaturated_leaf_iff_inter`), $G$-invariance of $\mathcal{A}_{\mathrm{sat}}$
   (`comap_smul_leafSaturatedMeasurableSpace`), equivalence of $\mathcal{A}_{\mathrm{sat}}$-
   measurability and leaf constancy (`const_of_measurable_leafSaturated`,
   `measurable_leafSaturated_of_const`), and ergodicity criteria
   (`isFoliationErgodic_iff_zero_or_one`, `isFoliationErgodic_of_ae_const`).
2. **Conditional probability map $\pi$ and Proposition 2 (`lines 72–98`)**:
   `leafCondExpProba`, `measurable_leafCondExpProba`, `leafCondExpProba_eq_of_mem`, and universal
   standard-Borel factorization (`exists_measurable_comp_leafCondExpProba_ae_eq`).
3. **Pushforward invariance (`lines 100–101`) and Proposition 3 (`lines 102–122`)**:
   `smulInvariantMeasure_map_leafCondExpProba` and construction of a globally $G$-equivariant,
   $\mathcal{A}_{\mathrm{sat}}$-measurable modification $\pi'$ agreeing $m$-almost everywhere with
   $\pi$ (`exists_equivariant_leafCondExpProba`).
4. **Orbit measurability (`line 124`) and Proposition 4 (`lines 126–132`)**:
   `measurableSet_orbit_mapSMulProb`, `exists_equivariant_leafCondExpProba_orbit_conull`, and
   `isEssentiallyTransitive_map_leafCondExpProba`.

## Main declarations

- `Papers.arxiv_2101_01436.subset_leafSaturation`,
  `Papers.arxiv_2101_01436.isLeafSaturated_leafSaturation`,
  `Papers.arxiv_2101_01436.isOpen_leafSaturation`,
  `Papers.arxiv_2101_01436.isLeafSaturated_leaf_iff_inter`,
  `Papers.arxiv_2101_01436.comap_smul_leafSaturatedMeasurableSpace`,
  `Papers.arxiv_2101_01436.const_of_measurable_leafSaturated`,
  `Papers.arxiv_2101_01436.measurable_leafSaturated_of_const`,
  `Papers.arxiv_2101_01436.isFoliationErgodic_iff_zero_or_one`,
  `Papers.arxiv_2101_01436.isFoliationErgodic_of_ae_const`.
- `Papers.arxiv_2101_01436.leafCondExpProba`,
  `Papers.arxiv_2101_01436.measurable_leafCondExpProba`,
  `Papers.arxiv_2101_01436.measurable_leafCondExpProba_ambient`,
  `Papers.arxiv_2101_01436.leafCondExpProba_eq_of_mem`,
  `Papers.arxiv_2101_01436.exists_measurable_comp_leafCondExpProba_ae_eq`,
  `Papers.arxiv_2101_01436.smulInvariantMeasure_map_leafCondExpProba`,
  `Papers.arxiv_2101_01436.exists_equivariant_leafCondExpProba`,
  `Papers.arxiv_2101_01436.measurableSet_orbit_mapSMulProb`,
  `Papers.arxiv_2101_01436.exists_equivariant_leafCondExpProba_orbit_conull`,
  `Papers.arxiv_2101_01436.isEssentiallyTransitive_map_leafCondExpProba`.

## Source correspondence

- `isoperiodic_in_rank_1.tex`:
  - Leaf saturation & foliation ergodicity (`lines 52–53, 70, 80`):
    `isOpen_leafSaturation`, `isLeafSaturated_leaf_iff_inter`,
    `comap_smul_leafSaturatedMeasurableSpace`, `isFoliationErgodic_of_ae_const`.
  - Conditional probability map $\pi$ (`lines 72–80`): `leafCondExpProba`,
    `measurable_leafCondExpProba`, `leafCondExpProba_eq_of_mem`.
  - Proposition 2 (`lines 82–98`):
    `exists_measurable_comp_leafCondExpProba_ae_eq`.
  - Pushforward invariance (`lines 100–101`): `smulInvariantMeasure_map_leafCondExpProba`.
  - Proposition 3 (`lines 102–122`):
    `exists_equivariant_leafCondExpProba`.
  - Orbit measurability (`line 124`) & Proposition 4 (`lines 126–132`):
    `measurableSet_orbit_mapSMulProb`,
    `exists_equivariant_leafCondExpProba_orbit_conull`,
    `isEssentiallyTransitive_map_leafCondExpProba`.

## Formalization notes

None.
-/

public section

noncomputable section

open Dynamics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Dynamics ENNReal Manifold MatrixGroups Pointwise

namespace Papers.arxiv_2101_01436

/-! ### 1. Leaf-Saturated Sets, $\mathcal{A}_{\mathrm{sat}}$, and Ergodicity Criteria -/

section LeafSaturatedSigmaAlgebra

/-- Every subset `U ⊆ M₁` is contained in its leaf saturation when `x ∈ leaf x`. -/
theorem subset_leafSaturation {M₁ : Type*} {leaf : M₁ → Set M₁} (hself : ∀ x : M₁, x ∈ leaf x)
    (U : Set M₁) : U ⊆ leafSaturation leaf U :=
  fun y hy ↦ mem_leafSaturation_iff.mpr ⟨y, hy, hself y⟩

/-- The leaf saturation of any subset `U ⊆ M₁` is leaf-saturated when leaves form a partition. -/
theorem isLeafSaturated_leafSaturation {M₁ : Type*} {leaf : M₁ → Set M₁}
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x) (U : Set M₁) :
    Dynamics.IsLeafSaturated (fun x y ↦ y ∈ leaf x) (leafSaturation leaf U) := by
  rintro x hx z hxz
  obtain ⟨y, hyU, hxy⟩ := mem_leafSaturation_iff.mp hx
  refine mem_leafSaturation_iff.mpr ⟨y, hyU, ?_⟩
  rwa [← heq hxy]

/-- A leaf-saturated set equals its own leaf saturation. -/
theorem leafSaturation_eq_self_of_isLeafSaturated {M₁ : Type*} {leaf : M₁ → Set M₁}
    (hself : ∀ x : M₁, x ∈ leaf x) {S : Set M₁}
    (hS : Dynamics.IsLeafSaturated (fun x y ↦ y ∈ leaf x) S) :
    leafSaturation leaf S = S :=
  Subset.antisymm (by
    rintro z hz
    obtain ⟨y, hyS, hzy⟩ := mem_leafSaturation_iff.mp hz
    exact hS y hyS z hzy) (subset_leafSaturation hself S)

/-- In a rank-$1$ isoperiodic orbifold, the leaf saturation of any open set `U` is open. -/
theorem isOpen_leafSaturation {G M₁ : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace M₁] [MulAction G M₁] (leaf : M₁ → Set M₁)
    [hR : IsRankOneIsoperiodicOrbifold G leaf] {U : Set M₁} (hUo : IsOpen U) :
    IsOpen (leafSaturation leaf U) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨y, hyU, hzy⟩ := mem_leafSaturation_iff.mp hz
  let _ : ContinuousSMul G M₁ := hR.continuousSMul
  let W : Set G := (· • y) ⁻¹' U
  have hW_nhds : W ∈ 𝓝 (1 : G) :=
    (hUo.preimage (continuous_id.smul continuous_const)).mem_nhds (by simpa [W] using hyU)
  filter_upwards [hR.local_transverse z hW_nhds] with w ⟨h, hhW, hhw⟩
  refine mem_leafSaturation_iff.mpr ⟨h • y, hhW, ?_⟩
  have hhz_hy : h • z ∈ leaf (h • y) := by
    rw [hR.leaf_smul h y]
    exact ⟨z, hzy, rfl⟩
  have hw_self : w ∈ leaf w := hR.mem_leaf_self w
  rwa [← hR.leaf_eq_of_mem hhw, hR.leaf_eq_of_mem hhz_hy] at hw_self

/-- A subset `S ⊆ M₁` is leaf-saturated iff it contains every leaf `leaf x` that it intersects. -/
theorem isLeafSaturated_leaf_iff_inter {M₁ : Type*} {leaf : M₁ → Set M₁}
    (hself : ∀ x : M₁, x ∈ leaf x) (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x)
    {S : Set M₁} :
    Dynamics.IsLeafSaturated (fun x y ↦ y ∈ leaf x) S ↔
      ∀ x : M₁, (S ∩ leaf x).Nonempty → leaf x ⊆ S := by
  constructor
  · rintro hS x ⟨y, hyS, hyx⟩ z hzx
    apply hS y hyS z
    rwa [heq hyx]
  · intro h x hxS y hyx
    exact h x ⟨x, hxS, hself x⟩ hyx

/-- Group translations `(g • ·)` leave `leafSaturatedMeasurableSpace` invariant when `G` acts
measurably and permutes leaves. -/
theorem comap_smul_leafSaturatedMeasurableSpace {G M₁ : Type*} [Group G] [MulAction G M₁]
    (m₁ : MeasurableSpace M₁) [MeasurableConstSMul G M₁] (leaf : M₁ → Set M₁)
    (hself : ∀ x : M₁, x ∈ leaf x) (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x)
    (hsmul : ∀ (g : G) (x : M₁), leaf (g • x) = (g • ·) '' leaf x) (g : G) :
    (leafSaturatedMeasurableSpace m₁ leaf hself heq).comap (g • ·) =
      leafSaturatedMeasurableSpace m₁ leaf hself heq := by
  let _ := m₁
  have hpre : ∀ (h : G) {B : Set M₁},
      MeasurableSet[leafSaturatedMeasurableSpace m₁ leaf hself heq] B →
      MeasurableSet[leafSaturatedMeasurableSpace m₁ leaf hself heq] ((h • ·) ⁻¹' B) := by
    intro h B hB
    refine ⟨hB.1.preimage (measurable_const_smul h), ?_⟩
    intro x hx y hyx
    have hgy : h • y ∈ leaf (h • x) := by rw [hsmul h x]; exact ⟨y, hyx, rfl⟩
    exact hB.2 (h • x) hx (h • y) hgy
  refine le_antisymm ?_ ?_
  · rintro _ ⟨B, hB, rfl⟩
    exact hpre g hB
  · intro A hA
    refine ⟨(g⁻¹ • ·) ⁻¹' A, hpre g⁻¹ hA, ?_⟩
    ext x
    simp

/-- Any `leafSaturatedMeasurableSpace`-measurable map into a space with measurable singletons is
constant along leaves. -/
theorem const_of_measurable_leafSaturated {M₁ X : Type*} {m₁ : MeasurableSpace M₁}
    {leaf : M₁ → Set M₁} {hself : ∀ x : M₁, x ∈ leaf x}
    {heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x}
    [MeasurableSpace X] [MeasurableSingletonClass X] {f : M₁ → X}
    (hf : Measurable[leafSaturatedMeasurableSpace m₁ leaf hself heq] f)
    {x y : M₁} (hy : y ∈ leaf x) :
    f y = f x := by
  have hpre := (measurableSet_leafSaturatedMeasurableSpace_iff.mp
    (hf (measurableSet_singleton (f x)))).2
  exact hpre x rfl y hy

/-- Any `leafSaturatedMeasurableSpace`-measurable map into a standard Borel space is constant
along leaves. -/
theorem const_of_measurable_leafSaturated_of_standardBorel {M₁ X : Type*}
    {m₁ : MeasurableSpace M₁} {leaf : M₁ → Set M₁} {hself : ∀ x : M₁, x ∈ leaf x}
    {heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x}
    [MeasurableSpace X] [StandardBorelSpace X] {f : M₁ → X}
    (hf : Measurable[leafSaturatedMeasurableSpace m₁ leaf hself heq] f)
    {x y : M₁} (hy : y ∈ leaf x) :
    f y = f x :=
  const_of_measurable_leafSaturated hf hy

/-- Conversely, any `m₁`-measurable map constant along leaves is
`leafSaturatedMeasurableSpace`-measurable. -/
theorem measurable_leafSaturated_of_const {M₁ X : Type*} {m₁ : MeasurableSpace M₁}
    {leaf : M₁ → Set M₁} {hself : ∀ x : M₁, x ∈ leaf x}
    {heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x}
    [MeasurableSpace X] {f : M₁ → X} (hf : Measurable[m₁] f)
    (hconst : ∀ {x y : M₁}, y ∈ leaf x → f y = f x) :
    Measurable[leafSaturatedMeasurableSpace m₁ leaf hself heq] f := by
  intro s hs
  refine ⟨hf hs, fun x hx y hyx ↦ ?_⟩
  change f y ∈ s
  rw [hconst hyx]
  exact hx

/-- For a probability measure `m`, `IsFoliationErgodic leaf m` is equivalent to every measurable
leaf-saturated set having measure `0` or `1`. -/
theorem isFoliationErgodic_iff_zero_or_one {M₁ : Type*} [MeasurableSpace M₁]
    {leaf : M₁ → Set M₁} {m : Measure M₁} [IsProbabilityMeasure m] :
    IsFoliationErgodic leaf m ↔
      ∀ S : Set M₁, MeasurableSet S →
        Dynamics.IsLeafSaturated (fun x y ↦ y ∈ leaf x) S →
        m S = 0 ∨ m S = 1 := by
  simp only [isFoliationErgodic_iff]
  refine ⟨fun h S hSm hSsat ↦ ?_, fun h S hSm hSsat ↦ ?_⟩
  · rcases h S hSm hSsat with h0 | hc
    · exact Or.inl h0
    · exact Or.inr ((prob_compl_eq_zero_iff hSm).mp hc)
  · rcases h S hSm hSsat with h0 | h1
    · exact Or.inl h0
    · exact Or.inr ((prob_compl_eq_zero_iff hSm).mpr h1)

/-- Characterization of `IsFoliationErgodic` in terms of `leafSaturatedMeasurableSpace`. -/
theorem isFoliationErgodic_iff_measurableSet_leafSaturated {M₁ : Type*}
    [m₁ : MeasurableSpace M₁] {leaf : M₁ → Set M₁} {hself : ∀ x : M₁, x ∈ leaf x}
    {heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x} {m : Measure M₁} :
    IsFoliationErgodic leaf m ↔
      ∀ S : Set M₁, MeasurableSet[leafSaturatedMeasurableSpace m₁ leaf hself heq] S →
        m S = 0 ∨ m Sᶜ = 0 :=
  ⟨fun h S hS ↦ h S hS.1 hS.2, fun h S hSm hSsat ↦ h S ⟨hSm, hSsat⟩⟩

/-- If every measurable leaf-constant real-valued function is `m`-a.e. constant, then `leaf` is
ergodic with respect to `m`. -/
theorem isFoliationErgodic_of_ae_const {M₁ : Type*} [MeasurableSpace M₁]
    {leaf : M₁ → Set M₁} (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x) {m : Measure M₁}
    (hconst : ∀ f : M₁ → ℝ, Measurable f → (∀ {x y : M₁}, y ∈ leaf x → f y = f x) →
      ∃ c : ℝ, f =ᵐ[m] fun _ ↦ c) :
    IsFoliationErgodic leaf m := by
  intro S hSm hSsat
  have hf_const : ∀ {x y : M₁}, y ∈ leaf x →
      S.indicator (1 : M₁ → ℝ) y = S.indicator (1 : M₁ → ℝ) x := by
    intro x y hyx
    by_cases hx : x ∈ S
    · have hy : y ∈ S := hSsat x hx y hyx
      simp [hx, hy]
    · have hy : y ∉ S := fun hyS ↦
        hx (hSsat y hyS x ((leafSetoid leaf hself heq).symm hyx))
      simp [hx, hy]
  obtain ⟨c, hc⟩ := hconst (S.indicator 1) (measurable_const.indicator hSm) hf_const
  by_cases hc0 : c = 0
  · left
    have hae : ∀ᵐ z ∂m, z ∉ S := by
      filter_upwards [hc] with z hz hzS
      simp [hzS, hc0] at hz
    simpa using ae_iff.mp hae
  · right
    have hae : ∀ᵐ z ∂m, z ∈ S := by
      filter_upwards [hc] with z hz
      by_contra hzS
      simp [hzS] at hz
      exact hc0 hz.symm
    exact ae_iff.mp hae

end LeafSaturatedSigmaAlgebra

/-! ### 2. Measure-Theoretic Leaf Space $\mathcal{P}(\mathcal{M}_1)$ and Propositions 2, 3, 4 -/

section MeasureTheoreticLeafSpace

/-- The regular conditional probability map $\pi : \mathcal{M}_1 \to \mathcal{P}(\mathcal{M}_1)$,
$x \mapsto m_x$, associated with $\mathcal{A}_{\mathrm{sat}}$. -/
@[expose]
noncomputable def leafCondExpProba {M₁ : Type*} [m₁ : MeasurableSpace M₁]
    [StandardBorelSpace M₁] (leaf : M₁ → Set M₁) (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x) (m : Measure M₁)
    [IsFiniteMeasure m] :
    M₁ → ProbabilityMeasure M₁ :=
  ProbabilityTheory.condExpProba m (leafSaturatedMeasurableSpace m₁ leaf hself heq)

/-- Definitional formula for `leafCondExpProba`. -/
lemma leafCondExpProba_def {M₁ : Type*} [m₁ : MeasurableSpace M₁]
    [StandardBorelSpace M₁] (leaf : M₁ → Set M₁) (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x) (m : Measure M₁)
    [IsFiniteMeasure m] :
    leafCondExpProba leaf hself heq m =
      ProbabilityTheory.condExpProba m (leafSaturatedMeasurableSpace m₁ leaf hself heq) := rfl

/-- `leafCondExpProba` is $\mathcal{A}_{\mathrm{sat}}$-measurable into `ProbabilityMeasure M₁`. -/
theorem measurable_leafCondExpProba {M₁ : Type*} [m₁ : MeasurableSpace M₁]
    [StandardBorelSpace M₁] (leaf : M₁ → Set M₁) (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x) (m : Measure M₁)
    [IsFiniteMeasure m] :
    Measurable[leafSaturatedMeasurableSpace m₁ leaf hself heq]
      (leafCondExpProba leaf hself heq m) :=
  ProbabilityTheory.measurable_condExpProba m

/-- `leafCondExpProba` is measurable with respect to the ambient Borel $\sigma$-algebra
on `M₁`. -/
@[fun_prop] theorem measurable_leafCondExpProba_ambient {M₁ : Type*} [m₁ : MeasurableSpace M₁]
    [StandardBorelSpace M₁] (leaf : M₁ → Set M₁) (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x) (m : Measure M₁)
    [IsFiniteMeasure m] :
    Measurable (leafCondExpProba leaf hself heq m) :=
  ProbabilityTheory.measurable_condExpProba_ambient m
    (leafSaturatedMeasurableSpace_le m₁ leaf hself heq)

/-- `leafCondExpProba` is constant on the leaves of `leaf`. -/
theorem leafCondExpProba_eq_of_mem {M₁ : Type*} [m₁ : MeasurableSpace M₁]
    [StandardBorelSpace M₁] {leaf : M₁ → Set M₁} {hself : ∀ x : M₁, x ∈ leaf x}
    {heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x} (m : Measure M₁)
    [IsFiniteMeasure m] {x y : M₁} (hy : y ∈ leaf x) :
    leafCondExpProba leaf hself heq m y = leafCondExpProba leaf hself heq m x := by
  have _ : StandardBorelSpace (ProbabilityMeasure M₁) :=
    ProbabilityTheory.standardBorelSpace_probabilityMeasure_of_standardBorel M₁
  exact const_of_measurable_leafSaturated_of_standardBorel
    (measurable_leafCondExpProba leaf hself heq m) hy

/-- **Proposition 2**: for any standard Borel space `X` and any measurable
map `f : M₁ → X` that is constant on the leaves of `leaf`, there exists a measurable map
`𝔣 : ProbabilityMeasure M₁ → X` such that
`f =ᵐ[m] 𝔣 ∘ leafCondExpProba leaf hself heq m`. -/
theorem exists_measurable_comp_leafCondExpProba_ae_eq {M₁ X : Type*} [m₁ : MeasurableSpace M₁]
    [StandardBorelSpace M₁] (leaf : M₁ → Set M₁) (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x) (m : Measure M₁) [IsFiniteMeasure m]
    [MeasurableSpace X] [StandardBorelSpace X] {f : M₁ → X} (hf : Measurable f)
    (hconst : ∀ {x y : M₁}, y ∈ leaf x → f y = f x) :
    ∃ 𝔣 : ProbabilityMeasure M₁ → X,
      Measurable 𝔣 ∧ f =ᵐ[m] 𝔣 ∘ leafCondExpProba leaf hself heq m :=
  ProbabilityTheory.exists_measurable_comp_condExpProba_ae_eq
    (leafSaturatedMeasurableSpace_le m₁ leaf hself heq)
    (measurable_leafSaturated_of_const hf hconst)

/-- Pushforward invariance of $\mu = \pi_* m$ on `ProbabilityMeasure M₁` under the induced
group action `ProbabilityTheory.probPushforwardMulAction G M₁`. -/
theorem smulInvariantMeasure_map_leafCondExpProba (G : Type*) {M₁ : Type*} [Group G]
    [MulAction G M₁] [m₁ : MeasurableSpace M₁] [StandardBorelSpace M₁] [MeasurableConstSMul G M₁]
    (leaf : M₁ → Set M₁) (hself : ∀ x : M₁, x ∈ leaf x)
    (heq : ∀ {x y : M₁}, y ∈ leaf x → leaf y = leaf x)
    (hsmul : ∀ (g : G) (x : M₁), leaf (g • x) = (g • ·) '' leaf x)
    (m : Measure M₁) [IsFiniteMeasure m] [SMulInvariantMeasure G M₁ m] :
    let _ := ProbabilityTheory.probPushforwardMulAction G M₁
    SMulInvariantMeasure G (ProbabilityMeasure M₁)
      (Measure.map (leafCondExpProba leaf hself heq m) m) := by
  let _ := ProbabilityTheory.probPushforwardMulAction G M₁
  refine ⟨fun g s hs ↦ ?_⟩
  exact ProbabilityTheory.map_condExpProba_mapSMulProb_invariant
    (leafSaturatedMeasurableSpace_le m₁ leaf hself heq)
    (comap_smul_leafSaturatedMeasurableSpace m₁ leaf hself heq hsmul) g s hs

/-- **Proposition 3**: there exists a globally $G$-equivariant,
$\mathcal{A}_{\mathrm{sat}}$-measurable map `π' : M₁ → ProbabilityMeasure M₁` that agrees
`m`-almost everywhere with `leafCondExpProba leaf hself heq m`. -/
theorem exists_equivariant_leafCondExpProba (G : Type*) {M₁ : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [TopologicalSpace M₁]
    [MulAction G M₁] [m₁ : MeasurableSpace M₁] [StandardBorelSpace M₁] [MeasurableSMul₂ G M₁]
    (leaf : M₁ → Set M₁) [hT : IsTransitiveFoliation G leaf]
    (m : Measure M₁) [IsProbabilityMeasure m] [SMulInvariantMeasure G M₁ m] :
    ∃ π' : M₁ → ProbabilityMeasure M₁,
      Measurable[leafSaturatedMeasurableSpace m₁ leaf hT.mem_leaf_self hT.leaf_eq_of_mem] π' ∧
      (∀ (g : G) (x : M₁), π' (g • x) = ProbabilityTheory.mapSMulProb g (π' x)) ∧
      π' =ᵐ[m] leafCondExpProba leaf hT.mem_leaf_self hT.leaf_eq_of_mem m := by
  let _ : MeasurableConstSMul G M₁ := inferInstance
  obtain ⟨π', E, hπ'_meas, hπ'_ae, hEc_null, hE_equiv, hE_orb⟩ :=
    ProbabilityTheory.exists_equivariant_condExpProba_of_haar (Measure.haar : Measure G)
      (mΩ := m₁) (μ := m)
      (leafSaturatedMeasurableSpace_le m₁ leaf hT.mem_leaf_self hT.leaf_eq_of_mem)
      (comap_smul_leafSaturatedMeasurableSpace m₁ leaf hT.mem_leaf_self hT.leaf_eq_of_mem
        hT.leaf_smul)
  have hE_ne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, compl_empty, measure_univ] at hEc_null
    exact one_ne_zero hEc_null
  obtain ⟨x₀, hx₀E⟩ := hE_ne
  have horb_leaf : ∀ {u v : M₁}, v ∈ leaf u →
      ∀ g : G, leafCondExpProba leaf hT.mem_leaf_self hT.leaf_eq_of_mem m (g • u) =
        leafCondExpProba leaf hT.mem_leaf_self hT.leaf_eq_of_mem m (g • v) := by
    intro u v huv g
    have hgv : g • v ∈ leaf (g • u) := by
      rw [hT.leaf_smul g u]
      exact ⟨v, huv, rfl⟩
    exact (leafCondExpProba_eq_of_mem m hgv).symm
  have hE_univ : ∀ y : M₁, y ∈ E := by
    intro y
    obtain ⟨g₀, hg₀⟩ := hT.exists_smul_mem_leaf x₀ y
    have hz₀E : g₀ • x₀ ∈ E := (hE_equiv x₀ hx₀E g₀).1
    have hy_mem : y ∈ leaf (g₀ • x₀) :=
      (leafSetoid leaf hT.mem_leaf_self hT.leaf_eq_of_mem).symm hg₀
    exact (hE_orb (g₀ • x₀) y (horb_leaf hy_mem)).1.mp hz₀E
  have hπ'_const : ∀ {u v : M₁}, v ∈ leaf u → π' v = π' u :=
    fun huv ↦ (hE_orb _ _ (horb_leaf huv)).2.symm
  exact ⟨π', measurable_leafSaturated_of_const hπ'_meas hπ'_const,
    fun g x ↦ (hE_equiv x (hE_univ x) g).2, hπ'_ae⟩

/-- Every $G$-orbit in `ProbabilityMeasure M₁` under `probPushforwardMulAction G M₁` is Borel
measurable whenever `G` is locally compact, second-countable, Hausdorff Borel and `M₁` is
standard Borel with jointly measurable $G$-action. -/
theorem measurableSet_orbit_mapSMulProb (G : Type*) {M₁ : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace M₁] [StandardBorelSpace M₁]
    [MulAction G M₁] [MeasurableSMul₂ G M₁] (ν : ProbabilityMeasure M₁) :
    let _ := ProbabilityTheory.probPushforwardMulAction G M₁
    MeasurableSet (MulAction.orbit G ν) := by
  let _ := ProbabilityTheory.probPushforwardMulAction G M₁
  have _ : StandardBorelSpace (ProbabilityMeasure M₁) :=
    ProbabilityTheory.standardBorelSpace_probabilityMeasure_of_standardBorel M₁
  have _ : MeasurableSMul₂ G (ProbabilityMeasure M₁) :=
    ⟨ProbabilityTheory.measurable_uncurry_mapSMulProb⟩
  exact PaperLib.MeasureTheory.measurableSet_orbit_of_measurableSMul₂ ν

/-- Combined witness of Proposition 3 and Proposition 4: there exist an equivariant
$\mathcal{A}_{\mathrm{sat}}$-measurable modification `π'` of $\pi$ and a basepoint `x₀ : M₁`
whose image `π' x₀` has measurable conull $G$-orbit under $\mu = \pi_* m$. -/
theorem exists_equivariant_leafCondExpProba_orbit_conull (G : Type*) {M₁ : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace M₁] [MulAction G M₁] [m₁ : MeasurableSpace M₁]
    [StandardBorelSpace M₁] [MeasurableSMul₂ G M₁]
    (leaf : M₁ → Set M₁) [hT : IsTransitiveFoliation G leaf]
    (m : Measure M₁) [IsProbabilityMeasure m] [SMulInvariantMeasure G M₁ m] :
    let _ := ProbabilityTheory.probPushforwardMulAction G M₁
    ∃ (π' : M₁ → ProbabilityMeasure M₁) (x₀ : M₁),
      Measurable[leafSaturatedMeasurableSpace m₁ leaf hT.mem_leaf_self hT.leaf_eq_of_mem] π' ∧
      (∀ (g : G) (x : M₁), π' (g • x) = ProbabilityTheory.mapSMulProb g (π' x)) ∧
      π' =ᵐ[m] leafCondExpProba leaf hT.mem_leaf_self hT.leaf_eq_of_mem m ∧
      MeasurableSet (MulAction.orbit G (π' x₀)) ∧
      (Measure.map (leafCondExpProba leaf hT.mem_leaf_self hT.leaf_eq_of_mem m) m)
        (MulAction.orbit G (π' x₀))ᶜ = 0 := by
  let _ : MulAction G (ProbabilityMeasure M₁) := ProbabilityTheory.probPushforwardMulAction G M₁
  have _ : StandardBorelSpace (ProbabilityMeasure M₁) :=
    ProbabilityTheory.standardBorelSpace_probabilityMeasure_of_standardBorel M₁
  obtain ⟨π', hπ'_meas, hπ'_equiv, hπ'_ae⟩ :=
    exists_equivariant_leafCondExpProba G leaf m
  have hM₁_ne : Nonempty M₁ := Measure.nonempty_of_neZero m
  obtain ⟨x₀⟩ := hM₁_ne
  let ν : ProbabilityMeasure M₁ := π' x₀
  have hmeas_orb : MeasurableSet (MulAction.orbit G ν) := measurableSet_orbit_mapSMulProb G ν
  have hπ'_mem : ∀ y : M₁, π' y ∈ MulAction.orbit G ν := by
    intro y
    obtain ⟨g, hg⟩ := hT.exists_smul_mem_leaf x₀ y
    refine ⟨g, ?_⟩
    change ProbabilityTheory.mapSMulProb g (π' x₀) = π' y
    rw [← hπ'_equiv g x₀]
    exact const_of_measurable_leafSaturated_of_standardBorel hπ'_meas hg
  have hae_mem : ∀ᵐ y ∂m,
      leafCondExpProba leaf hT.mem_leaf_self hT.leaf_eq_of_mem m y ∈ MulAction.orbit G ν := by
    filter_upwards [hπ'_ae] with y hy
    rw [← hy]
    exact hπ'_mem y
  have hcompl_null :
      (Measure.map (leafCondExpProba leaf hT.mem_leaf_self hT.leaf_eq_of_mem m) m)
        (MulAction.orbit G ν)ᶜ = 0 := by
    rw [Measure.map_apply (measurable_leafCondExpProba_ambient leaf hT.mem_leaf_self
      hT.leaf_eq_of_mem m) hmeas_orb.compl]
    exact ae_iff.mp hae_mem
  exact ⟨π', x₀, hπ'_meas, hπ'_equiv, hπ'_ae, hmeas_orb, hcompl_null⟩

/-- **Proposition 4**: the pushforward measure
$\mu = \pi_* m$ on `ProbabilityMeasure M₁` is $G$-essentially transitive under the pushforward
action `ProbabilityTheory.probPushforwardMulAction G M₁`. -/
theorem isEssentiallyTransitive_map_leafCondExpProba (G : Type*) {M₁ : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace M₁] [MulAction G M₁] [m₁ : MeasurableSpace M₁]
    [StandardBorelSpace M₁] [MeasurableSMul₂ G M₁]
    (leaf : M₁ → Set M₁) [hT : IsTransitiveFoliation G leaf]
    (m : Measure M₁) [IsProbabilityMeasure m] [SMulInvariantMeasure G M₁ m] :
    let _ := ProbabilityTheory.probPushforwardMulAction G M₁
    PaperLib.MeasureTheory.IsEssentiallyTransitive G
      (Measure.map (leafCondExpProba leaf hT.mem_leaf_self hT.leaf_eq_of_mem m) m) := by
  let _ := ProbabilityTheory.probPushforwardMulAction G M₁
  obtain ⟨π', x₀, -, -, -, hmeas_orb, hcompl_null⟩ :=
    exists_equivariant_leafCondExpProba_orbit_conull G leaf m
  exact ⟨π' x₀, hmeas_orb, hcompl_null⟩

end MeasureTheoreticLeafSpace

end Papers.arxiv_2101_01436
end
