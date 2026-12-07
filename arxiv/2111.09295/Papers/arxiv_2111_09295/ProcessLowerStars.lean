module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09295.LowerStarMatching

import Mathlib.Tactic

/-!
# The `ProcessLowerStars` Algorithm, Gradient Acyclicity, and Uniform `1`-Locality

This module formalizes the `ProcessLowerStars` algorithm of Robins, Wood, and Sheppard (2011)
on finite-dimensional cubical complexes, together with the gradient and `1`-locality properties
established in Lenseth and Goldfarb, *"Merging discrete Morse vector fields: a case of stubborn
geometric parallelization"*, `arXiv:2111.09295v2` (Definition `klocal` and Example `mki`).

## Main declarations

- **The `ProcessLowerStars` discrete vector field and critical set**:
  `processLowerStars`, `processLowerStarsCritical`, `mem_lowerStar_of_mem_processLowerStars`,
  `processLowerStars_partition`, and `processLowerStarsVectorField`.
- **Gradient acyclicity and `1`-locality (`ExRefName{mki}`)**:
  `exists_discreteMorseFunction_processLowerStars` and `processLowerStars_uniformlyLocal_one`.

## Source correspondence

- Definition `klocal` and Example `mki` (`stubbornly.tex`):
  `processLowerStars`, `processLowerStarsCritical`, `processLowerStars_partition`,
  `exists_discreteMorseFunction_processLowerStars`, `processLowerStars_uniformlyLocal_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_09295

section ProcessLowerStarsAlgorithm
variable {ι : Type*}

/-- The discrete vector field `V_PLS(K, g)` produced by the `ProcessLowerStars` algorithm on a
cubical complex `K` with vertex function `g`. -/
noncomputable def processLowerStars (K : CubicalComplex ι) (g : (ι → Bool) → ℝ) :
    Set (CubicalCellPair ι) :=
  ⋃ x ∈ K.vertexSet, lowerStarPairs K g x

/-- The set of critical cells `C_PLS(K, g)` produced by the `ProcessLowerStars` algorithm on `K`
with vertex function `g`. -/
noncomputable def processLowerStarsCritical (K : CubicalComplex ι) (g : (ι → Bool) → ℝ) :
    Set (Subcube ι) :=
  ⋃ x ∈ K.vertexSet, lowerStarCrits K g x

@[simp]
theorem mem_processLowerStars_iff {K : CubicalComplex ι} {g : (ι → Bool) → ℝ}
    {p : CubicalCellPair ι} :
    p ∈ processLowerStars K g ↔ ∃ x ∈ K.vertexSet, p ∈ lowerStarPairs K g x := by
  simp [processLowerStars]

@[simp]
theorem mem_processLowerStarsCritical_iff {K : CubicalComplex ι} {g : (ι → Bool) → ℝ}
    {σ : Subcube ι} :
    σ ∈ processLowerStarsCritical K g ↔ ∃ x ∈ K.vertexSet, σ ∈ lowerStarCrits K g x := by
  simp [processLowerStarsCritical]

/-- Every pair `p = (σ ≤ τ)` produced by `processLowerStars K g` lies inside the lower star of a
single vertex `x ∈ K.vertexSet`. -/
theorem mem_lowerStar_of_mem_processLowerStars {K : CubicalComplex ι} (hK : K.cells.Finite)
    {g : (ι → Bool) → ℝ} (_ : Set.InjOn g K.vertexSet) {p : CubicalCellPair ι}
    (hp : p ∈ processLowerStars K g) :
    ∃ x ∈ K.vertexSet, p.face ∈ lowerStar K g x ∧ p.coface ∈ lowerStar K g x := by
  obtain ⟨x, hxK, hpx⟩ := mem_processLowerStars_iff.mp hp
  exact ⟨x, hxK, (lowerStarPairs_spec hK g hxK).1 p hpx⟩

/-- **Partition Property of `ProcessLowerStars` (`ExRefName{mki}`)**: for any finite cubical
complex `K` and injective vertex function `g`, `processLowerStars K g` and
`processLowerStarsCritical K g` partition `K` into mutually disjoint paired faces, paired cofaces,
and critical cells. -/
theorem processLowerStars_partition {K : CubicalComplex ι} (hK : K.cells.Finite)
    {g : (ι → Bool) → ℝ} (hg : Set.InjOn g K.vertexSet) :
    (∀ σ ∈ K.cells,
      (∃ p ∈ processLowerStars K g, σ = p.face) ∨
      (∃ p ∈ processLowerStars K g, σ = p.coface) ∨
      σ ∈ processLowerStarsCritical K g) ∧
    (∀ p ∈ processLowerStars K g, p.coface ∈ K) ∧
    (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ processLowerStars K g → p₂ ∈ processLowerStars K g →
      p₁.face = p₂.face → p₁ = p₂) ∧
    (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ processLowerStars K g → p₂ ∈ processLowerStars K g →
      p₁.coface = p₂.coface → p₁ = p₂) ∧
    (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ processLowerStars K g → p₂ ∈ processLowerStars K g →
      p₁.face ≠ p₂.coface) ∧
    (∀ σ ∈ processLowerStarsCritical K g, σ ∈ K.cells ∧
      ∀ p ∈ processLowerStars K g, σ ≠ p.face ∧ σ ≠ p.coface) := by
  have huniq_x : ∀ {x₁ x₂ : ι → Bool}, x₁ ∈ K.vertexSet → x₂ ∈ K.vertexSet →
      ∀ {σ : Subcube ι}, σ ∈ lowerStar K g x₁ → σ ∈ lowerStar K g x₂ → x₁ = x₂ := by
    intro x₁ x₂ hx₁ hx₂ σ h₁ h₂
    obtain ⟨x, _, hunq⟩ := exists_unique_mem_lowerStar hg h₁.1
    exact (hunq x₁ ⟨hx₁, h₁⟩).trans (hunq x₂ ⟨hx₂, h₂⟩).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ hσK
    obtain ⟨x, hxK, hσlow⟩ := (exists_unique_mem_lowerStar hg hσK).exists
    rcases ((lowerStarPairs_spec hK g hxK).2.2.1 σ).mp hσlow with ⟨p, hp, rfl | rfl⟩ | hc
    · exact Or.inl ⟨p, mem_processLowerStars_iff.mpr ⟨x, hxK, hp⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨p, mem_processLowerStars_iff.mpr ⟨x, hxK, hp⟩, rfl⟩)
    · exact Or.inr (Or.inr (mem_processLowerStarsCritical_iff.mpr ⟨x, hxK, hc⟩))
  · intro p hp
    obtain ⟨x, hxK, _, hco⟩ := mem_lowerStar_of_mem_processLowerStars hK hg hp
    exact hco.1
  · intro p₁ p₂ hp₁ hp₂ heq
    obtain ⟨x₁, hx₁K, hp₁x⟩ := mem_processLowerStars_iff.mp hp₁
    obtain ⟨x₂, hx₂K, hp₂x⟩ := mem_processLowerStars_iff.mp hp₂
    obtain rfl : x₁ = x₂ := huniq_x hx₁K hx₂K
      ((lowerStarPairs_spec hK g hx₁K).1 p₁ hp₁x).1
      (heq ▸ ((lowerStarPairs_spec hK g hx₂K).1 p₂ hp₂x).1)
    exact (lowerStarPairs_spec hK g hx₁K).2.2.2.2.1 hp₁x hp₂x heq
  · intro p₁ p₂ hp₁ hp₂ heq
    obtain ⟨x₁, hx₁K, hp₁x⟩ := mem_processLowerStars_iff.mp hp₁
    obtain ⟨x₂, hx₂K, hp₂x⟩ := mem_processLowerStars_iff.mp hp₂
    obtain rfl : x₁ = x₂ := huniq_x hx₁K hx₂K
      ((lowerStarPairs_spec hK g hx₁K).1 p₁ hp₁x).2
      (heq ▸ ((lowerStarPairs_spec hK g hx₂K).1 p₂ hp₂x).2)
    exact (lowerStarPairs_spec hK g hx₁K).2.2.2.2.2.1 hp₁x hp₂x heq
  · intro p₁ p₂ hp₁ hp₂ heq
    obtain ⟨x₁, hx₁K, hp₁x⟩ := mem_processLowerStars_iff.mp hp₁
    obtain ⟨x₂, hx₂K, hp₂x⟩ := mem_processLowerStars_iff.mp hp₂
    obtain rfl : x₁ = x₂ := huniq_x hx₁K hx₂K
      ((lowerStarPairs_spec hK g hx₁K).1 p₁ hp₁x).1
      (heq ▸ ((lowerStarPairs_spec hK g hx₂K).1 p₂ hp₂x).2)
    exact (lowerStarPairs_spec hK g hx₁K).2.2.2.2.2.2.1 hp₁x hp₂x heq
  · intro σ hσ
    obtain ⟨x₁, hx₁K, hσx⟩ := mem_processLowerStarsCritical_iff.mp hσ
    have h1 := (lowerStarPairs_spec hK g hx₁K).2.1 σ hσx
    refine ⟨h1.1, fun p hp ↦ ⟨?_, ?_⟩⟩
    · rintro rfl
      obtain ⟨x₂, hx₂K, hpx⟩ := mem_processLowerStars_iff.mp hp
      obtain rfl : x₁ = x₂ := huniq_x hx₁K hx₂K h1 ((lowerStarPairs_spec hK g hx₂K).1 p hpx).1
      exact ((lowerStarPairs_spec hK g hx₁K).2.2.2.1 p.face hσx p hpx).1 rfl
    · rintro rfl
      obtain ⟨x₂, hx₂K, hpx⟩ := mem_processLowerStars_iff.mp hp
      obtain rfl : x₁ = x₂ := huniq_x hx₁K hx₂K h1 ((lowerStarPairs_spec hK g hx₂K).1 p hpx).2
      exact ((lowerStarPairs_spec hK g hx₁K).2.2.2.1 p.coface hσx p hpx).2 rfl

/-- Bundled discrete vector field structure for `processLowerStars K g` on a finite complex `K`. -/
noncomputable def processLowerStarsVectorField {K : CubicalComplex ι} (hK : K.cells.Finite)
    {g : (ι → Bool) → ℝ} (hg : Set.InjOn g K.vertexSet) :
    CubicalDiscreteVectorField K :=
  let hpart := processLowerStars_partition hK hg
  ⟨processLowerStars K g, hpart.2.1, hpart.2.2.1, hpart.2.2.2.1, hpart.2.2.2.2.1⟩

/-- **Gradient Acyclicity & Discrete Morse Realization (`ExRefName{mki}`)**: for any finite
cubical complex `K` and injective vertex grayscale function `g`, `processLowerStars K g` is an
acyclic discrete gradient vector field realized as `f.vectorField` for a genuine
`CubicalDiscreteMorseFunction K`. -/
theorem exists_discreteMorseFunction_processLowerStars {K : CubicalComplex ι} (hK : K.cells.Finite)
    {g : (ι → Bool) → ℝ} (hg : Set.InjOn g K.vertexSet) :
    ∃ f : CubicalDiscreteMorseFunction K,
      f.vectorField.pairs = processLowerStars K g ∧
      f.criticalCells = processLowerStarsCritical K g := by
  classical
  let V := processLowerStarsVectorField hK hg
  have hmax_spec : ∀ σ ∈ K.cells, ∃! x : ι → Bool, x ∈ K.vertexSet ∧ σ ∈ lowerStar K g x :=
    fun _ hσK ↦ exists_unique_mem_lowerStar hg hσK
  let maxV : Subcube ι → ι → Bool := fun σ ↦
    if hσ : σ ∈ K.cells then Classical.choose (hmax_spec σ hσ).exists else fun _ ↦ false
  have hmax_mem : ∀ {σ : Subcube ι} (hσ : σ ∈ K.cells),
      maxV σ ∈ K.vertexSet ∧ σ ∈ lowerStar K g (maxV σ) := fun hσ ↦ by
    simp only [maxV, dite_eq_left hσ]
    exact Classical.choose_spec (hmax_spec _ hσ).exists
  have hmax_eq : ∀ {σ : Subcube ι} {x : ι → Bool},
      x ∈ K.vertexSet → σ ∈ lowerStar K g x → maxV σ = x := fun hx hlow ↦
    (hmax_spec _ hlow.1).unique (hmax_mem hlow.1) ⟨hx, hlow⟩
  have hstep_drop : ∀ (a b : K.Cell), V.VStep a b →
      g (maxV b.1) < g (maxV a.1) ∨
      (maxV b.1 = maxV a.1 ∧ ∃ p ∈ lowerStarPairs K g (maxV a.1),
        (a : Subcube ι) = p.face ∧ (b : Subcube ι) ≤ p.coface ∧
        p.coface.dim = (b : Subcube ι).dim + 1 ∧ (b : Subcube ι) ≠ p.face) := by
    intro a b ⟨p, hpV, ha, hble, hbdim, hbne⟩
    obtain ⟨x, hxK, hpx⟩ := mem_processLowerStars_iff.mp hpV
    have hplow := (lowerStarPairs_spec hK g hxK).1 p hpx
    have hmax_a : maxV a.1 = x := hmax_eq hxK (ha ▸ hplow.1)
    have hle_gx : g (maxV b.1) ≤ g x :=
      hplow.2.2.2 (maxV b.1) ((Subcube.le_iff_verts_subset.mp hble) (hmax_mem b.2).2.2.1)
    by_cases hbx : maxV b.1 = x
    · exact Or.inr ⟨hbx.trans hmax_a.symm, p, hmax_a ▸ hpx, ha, hble, hbdim, hbne⟩
    · exact Or.inl (hmax_a ▸ lt_of_le_of_ne hle_gx fun heq ↦ hbx (hg (hmax_mem b.2).1 hxK heq))
  have hV_acyc : V.IsAcyclic := by
    intro a haa
    let SameStar : Subcube ι → Subcube ι → Prop := fun u v ↦
      maxV v = maxV u ∧ ∃ p ∈ lowerStarPairs K g (maxV u), u = p.face ∧ v ≤ p.coface ∧
        p.coface.dim = v.dim + 1 ∧ v ≠ p.face
    have htg : ∀ u v : K.Cell, Relation.TransGen V.VStep u v →
        g (maxV v.1) < g (maxV u.1) ∨
        (maxV v.1 = maxV u.1 ∧ Relation.TransGen SameStar u.1 v.1) := by
      intro u v huv
      induction huv with
      | @single v h =>
        rcases hstep_drop u v h with hlt | ⟨heq, hs⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, Relation.TransGen.single ⟨heq, hs⟩⟩
      | @tail b c _ hbc ih =>
        rcases ih with hlt | ⟨heq, hpath⟩
        · rcases hstep_drop b c hbc with hlt2 | ⟨heq2, _⟩
          · exact Or.inl (hlt2.trans hlt)
          · exact Or.inl (heq2 ▸ hlt)
        · rcases hstep_drop b c hbc with hlt2 | ⟨heq2, hs2⟩
          · exact Or.inl (heq ▸ hlt2)
          · have hs2' : SameStar b.1 c.1 := ⟨heq2, by simpa [heq] using hs2⟩
            exact Or.inr ⟨heq2.trans heq, hpath.tail hs2'⟩
    rcases htg a a haa with hlt | ⟨_, hloop⟩
    · exact lt_irrefl _ hlt
    · set x : ι → Bool := maxV a.1
      have hxK : x ∈ K.vertexSet := (hmax_mem a.2).1
      let Sx : Subcube ι → Subcube ι → Prop := fun u v ↦
        ∃ p ∈ lowerStarPairs K g x,
          u = p.face ∧ v ≤ p.coface ∧ p.coface.dim = v.dim + 1 ∧ v ≠ p.face
      have htg_sx : ∀ u v : Subcube ι, maxV u = x → Relation.TransGen SameStar u v →
          Relation.TransGen Sx u v ∧ maxV v = x := by
        intro u v hu huv
        induction huv with
        | @single v h1 =>
          obtain ⟨heq, p, hp, hfa, hble, hbdim, hbne⟩ := h1
          exact ⟨Relation.TransGen.single ⟨p, hu ▸ hp, hfa, hble, hbdim, hbne⟩,
            heq.trans hu⟩
        | @tail b c _ hbc ih =>
          obtain ⟨hab, hb⟩ := ih
          obtain ⟨heq, p, hp, hfa, hble, hbdim, hbne⟩ := hbc
          exact ⟨hab.tail ⟨p, hb ▸ hp, hfa, hble, hbdim, hbne⟩, heq.trans hb⟩
      exact (lowerStarPairs_spec hK g hxK).2.2.2.2.2.2.2 a.1 (htg_sx a.1 a.1 rfl hloop).1
  obtain ⟨f, hfV⟩ := exists_cubicalDiscreteMorseFunction_of_acyclic hK V hV_acyc
  refine ⟨f, by rw [hfV]; rfl, ?_⟩
  ext σ
  simp only [CubicalDiscreteMorseFunction.mem_criticalCells_iff, hfV, V,
    processLowerStarsVectorField]
  have hpart := processLowerStars_partition hK hg
  refine ⟨fun ⟨hσK, hnot⟩ ↦ ?_, fun hc ↦ hpart.2.2.2.2.2 σ hc⟩
  rcases hpart.1 σ hσK with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | hc
  · exact ((hnot p hp).1 rfl).elim
  · exact ((hnot p hp).2 rfl).elim
  · exact hc

/-- **Uniform `1`-Locality of `ProcessLowerStars` (`ExRefName{mki}`)**: whether a codimension-`1`
pair `p = (σ ≤ τ)` is produced by `ProcessLowerStars` on `K` depends solely on the cubical
`1`-star of `σ` in `K` and the restriction of `g` to the vertices of that `1`-star. -/
theorem processLowerStars_uniformlyLocal_one {K₁ K₂ : CubicalComplex ι}
    {g₁ g₂ : (ι → Bool) → ℝ} (hg₁ : Set.InjOn g₁ K₁.vertexSet)
    (hg₂ : Set.InjOn g₂ K₂.vertexSet) {p : CubicalCellPair ι}
    (hstar : cubicalStar K₁ (CubicalComplex.cube p.face p.isFiniteDim_face) =
      cubicalStar K₂ (CubicalComplex.cube p.face p.isFiniteDim_face))
    (hagree : ∀ v ∈ (cubicalStar K₁ (CubicalComplex.cube p.face p.isFiniteDim_face)).vertexSet,
      g₁ v = g₂ v) :
    p ∈ processLowerStars K₁ g₁ ↔ p ∈ processLowerStars K₂ g₂ := by
  classical
  have hdir : ∀ {A B : CubicalComplex ι} {f₁ f₂ : (ι → Bool) → ℝ},
      Set.InjOn f₁ A.vertexSet →
      cubicalStar A (CubicalComplex.cube p.face p.isFiniteDim_face) =
        cubicalStar B (CubicalComplex.cube p.face p.isFiniteDim_face) →
      (∀ v ∈ (cubicalStar A (CubicalComplex.cube p.face p.isFiniteDim_face)).vertexSet,
        f₁ v = f₂ v) →
      p ∈ processLowerStars A f₁ → p ∈ processLowerStars B f₂ := by
    intro A B f₁ f₂ hf₁ hst hag hpA
    obtain ⟨x, hxA, hpxA⟩ := mem_processLowerStars_iff.mp hpA
    have hplow := (mem_lowerStar_of_mem_lowerStarPairs hxA hpxA).1
    have hpt_le : CubicalComplex.point x ≤ CubicalComplex.cube p.face p.isFiniteDim_face := by
      intro c hc
      rw [CubicalComplex.mem_point_iff.mp hc]
      exact CubicalComplex.mem_cube_iff.mpr (Subcube.vertex_le_iff.mpr hplow.2.1)
    have hst_sub₁ := cubicalStar_mono_right A hpt_le
    have hst_sub₂ := cubicalStar_mono_right B hpt_le
    have hpt_star : cubicalStar A (CubicalComplex.point x) =
        cubicalStar B (CubicalComplex.point x) := by
      ext c
      rw [mem_cubicalStar_iff, mem_cubicalStar_iff]
      constructor
      · rintro ⟨hcA, σ, hσA, ⟨v, hvpt, hvσ⟩, hcσ⟩
        exact ⟨cubicalStar_le_left B _ (hst ▸ hst_sub₁ ⟨hcA, σ, hσA, ⟨v, hvpt, hvσ⟩, hcσ⟩),
          σ, cubicalStar_le_left B _ (hst ▸ hst_sub₁ ⟨hσA, σ, hσA, ⟨v, hvpt, hvσ⟩, le_rfl⟩),
          ⟨v, hvpt, hvσ⟩, hcσ⟩
      · rintro ⟨hcB, σ, hσB, ⟨v, hvpt, hvσ⟩, hcσ⟩
        exact ⟨cubicalStar_le_left A _ (hst.symm ▸ hst_sub₂ ⟨hcB, σ, hσB, ⟨v, hvpt, hvσ⟩, hcσ⟩),
          σ, cubicalStar_le_left A _ (hst.symm ▸ hst_sub₂ ⟨hσB, σ, hσB, ⟨v, hvpt, hvσ⟩, le_rfl⟩),
          ⟨v, hvpt, hvσ⟩, hcσ⟩
    have hxst : Subcube.vertex x ∈ cubicalStar A (CubicalComplex.point x) :=
      mem_cubicalStar_iff.mpr ⟨hxA, Subcube.vertex x, hxA, ⟨x, by simp, by simp⟩, le_rfl⟩
    have hxB : x ∈ B.vertexSet := cubicalStar_le_left B _ (hpt_star ▸ hxst)
    have heq_pairs := lowerStarPairs_eq_of_star_eq hf₁ hpt_star fun v hv ↦ hag v (hst_sub₁ hv)
    exact mem_processLowerStars_iff.mpr ⟨x, hxB, heq_pairs ▸ hpxA⟩
  exact ⟨hdir hg₁ hstar hagree, hdir hg₂ hstar.symm fun v hv ↦ (hagree v (hstar ▸ hv)).symm⟩

end ProcessLowerStarsAlgorithm

end Papers.arxiv_2111_09295
