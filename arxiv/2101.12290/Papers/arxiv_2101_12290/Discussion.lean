module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamar Chidiac, Winfried Hochstättler,
   "Independent Hyperplanes in Oriented Paving Matroids", arXiv:2101.12290v1,
   https://arxiv.org/abs/2101.12290. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12290.Defs
public import Papers.arxiv_2101_12290.K4Matroid
public import Papers.arxiv_2101_12290.NearGeneralPosition


/-!
# Discussion, Sparse Paving Duality, and Open Problems (`arXiv:2101.12290v1` §4)

This module formalizes the Section 4 statements of Lamar Chidiac and
Winfried Hochstättler's *Independent Hyperplanes in Oriented Paving Matroids*
(`arXiv:2101.12290v1`):

1. **Rank-3 simplicity equivalence vs. rank-4 separation**: in rank `3`, simplicity and pavingness
   coincide (`rank_three_simple_iff_isPaving`), whereas in rank `4` Hansen's configuration
   `hansenMatroid` is orientable and simple yet non-paving
   (`exists_rank_four_simple_not_isPaving`).
2. **Sparse paving matroids**: non-closure of paving matroids under duality
   (`exists_isPaving_not_dual_isPaving`) and the circuit-intersection criterion
   (`isSparsePaving_iff_circuit_inter`).
3. **Open problems and the $M(K_4)$ rank-3 counterexample**: formalizations of Problem 1
   (`ProblemOneSubcubicRankFourSparsePaving`) and universe-polymorphic Problem 2
   (`ProblemTwoSimpleVsMultiplePoints.{u}`), together with the $M(K_4)$ rank-3 counterexample
   showing every edge belongs to `1` simple hyperplane and `2` multiple hyperplanes
   (`k4Matroid_refutes_rank_three_problemTwo`,
   `not_forall_rank_three_simple_vs_multiple_points.{u}`).

## Axioms

All results in this module are proved purely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

In `Independent_hyperplanes_in_oriented_paving_matroids.tex`,
Section 4:

- Rank-3 simple vs. paving remark: `rank_three_simple_iff_isPaving`,
  `exists_rank_four_simple_not_isPaving`.
- Sparse paving characterization and non-duality: `exists_isPaving_not_dual_isPaving`,
  `isSparsePaving_iff_circuit_inter`, `isSparsePaving_iff_circuit_inter_of_two_le_rank`,
  `isSparsePaving_iff_and_circuit_inter`.
- Problem 1 and Problem 2: `ProblemOneSubcubicRankFourSparsePaving`,
  `HasAtLeastSimpleAsMultipleHyperplanes`, `ProblemTwoSimpleVsMultiplePoints`.
- Rank-3 counterexample $M(K_4)$: `k4Matroid_not_hasAtLeastSimpleAsMultipleHyperplanes`,
  `k4Matroid_refutes_rank_three_problemTwo`, `not_forall_rank_three_simple_vs_multiple_points`.
-/

public section

open Set Matroid

namespace Papers.arxiv_2101_12290

/-! ### 1. Rank-3 Simplicity Equivalence vs. Rank-4 Separation -/

section RankThreeSimplePaving

/-- In rank `3`, a finite-rank matroid is simple if and only if it is paving. -/
theorem rank_three_simple_iff_isPaving {α : Type*} {M : Matroid α} [RankFinite M]
    (hr : M.rank = 3) : M.Simple ↔ M.IsPaving :=
  ⟨fun _ ↦ Matroid.Simple.isPaving_of_rank_le_three hr.le,
    fun hP ↦ hP.simple_of_three_le_rank hr.symm.le⟩

/-- In rank `4`, being paving is a genuine restriction even among finite orientable simple
matroids, as witnessed by `hansenMatroid`. -/
theorem exists_rank_four_simple_not_isPaving :
    ∃ M : Matroid (Fin 6),
      M.Finite ∧ M.IsOrientable ∧ M.rank = 4 ∧ M.Simple ∧ ¬ M.IsPaving :=
  ⟨hansenMatroid, instFiniteHansenMatroid, hansenMatroid_isOrientable, hansenMatroid_rank,
    hansenMatroid_simple, not_isPaving_hansenMatroid⟩

end RankThreeSimplePaving

/-! ### 2. Sparse Paving Matroids and Non-Closure Under Duality -/

section SparsePavingDiscussion

/-- Paving matroids are not closed under taking duals. -/
theorem exists_isPaving_not_dual_isPaving :
    ∃ M : Matroid (Fin 5),
      M.Finite ∧ M.Nonempty ∧ M.Loopless ∧ M.rank = 3 ∧ M.IsPaving ∧ ¬ M✶.IsPaving :=
  Matroid.exists_isPaving_and_not_dual_isPaving

/-- A finite paving matroid `M` is sparse paving if and only if every two distinct circuits
`C₁ ≠ C₂` of cardinality `M.rank` satisfy `(C₁ ∩ C₂).ncard + 2 ≤ M.rank`. Note that `C₁ ≠ C₂`
is essential (since `(C ∩ C).ncard = M.rank`) and adding `2` on the left avoids `ℕ` subtraction
underflow at `M.rank = 1`. -/
theorem isSparsePaving_iff_circuit_inter {α : Type*} {M : Matroid α} [M.Finite]
    (hP : M.IsPaving) :
    M.IsSparsePaving ↔ ∀ C₁ C₂, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ →
      C₁.ncard = M.rank → C₂.ncard = M.rank → (C₁ ∩ C₂).ncard + 2 ≤ M.rank := by
  rw [Matroid.isSparsePaving_iff, and_iff_right hP,
    hP.dual_isPaving_iff_forall_isCircuit_ncard_inter]

/-- Rank-at-least-`2` form of `isSparsePaving_iff_circuit_inter`, matching `|C₁ ∩ C₂| ≤ r - 2`. -/
theorem isSparsePaving_iff_circuit_inter_of_two_le_rank {α : Type*} {M : Matroid α} [M.Finite]
    (hP : M.IsPaving) (hr : 2 ≤ M.rank) :
    M.IsSparsePaving ↔ ∀ C₁ C₂, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ →
      C₁.ncard = M.rank → C₂.ncard = M.rank → (C₁ ∩ C₂).ncard ≤ M.rank - 2 := by
  rw [isSparsePaving_iff_circuit_inter hP]
  refine forall₅_congr fun _ _ _ _ _ ↦ forall₂_congr fun _ _ ↦ ?_
  omega

/-- Full sparse-paving circuit-intersection characterization without assuming `M.IsPaving`. -/
theorem isSparsePaving_iff_and_circuit_inter {α : Type*} {M : Matroid α} [M.Finite] :
    M.IsSparsePaving ↔ M.IsPaving ∧ ∀ C₁ C₂, M.IsCircuit C₁ → M.IsCircuit C₂ → C₁ ≠ C₂ →
      C₁.ncard = M.rank → C₂.ncard = M.rank → (C₁ ∩ C₂).ncard + 2 ≤ M.rank :=
  Matroid.isSparsePaving_iff_forall_isCircuit_ncard_inter

end SparsePavingDiscussion

/-! ### 3. Problem 1, Problem 2, and the `M(K_4)` Rank-3 Counterexample -/

section OpenProblemsAndK4

/-- **Problem 1 (Section 4)**: Existence of a class of rank-`4` sparse paving
matroids on arbitrarily large ground sets having only a subcubic (`o(n^3)`) number of
independent hyperplanes. -/
def ProblemOneSubcubicRankFourSparsePaving : Prop :=
  ∃ (𝒞 : ∀ n : ℕ, Set (Matroid (Fin n))),
    (∀ n, ∀ M ∈ 𝒞 n, M.E = Set.univ ∧ M.IsSparsePaving ∧ M.rank = 4) ∧
    (∀ N, ∃ n ≥ N, (𝒞 n).Nonempty) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ M ∈ 𝒞 n,
      ({H : Set (Fin n) | IsIndepHyperplane M H}.ncard : ℝ) ≤ ε * (n : ℝ) ^ 3

/-- Unfolded definition of `ProblemOneSubcubicRankFourSparsePaving`. -/
theorem problemOneSubcubicRankFourSparsePaving_def :
    ProblemOneSubcubicRankFourSparsePaving =
      (∃ (𝒞 : ∀ n : ℕ, Set (Matroid (Fin n))),
        (∀ n, ∀ M ∈ 𝒞 n, M.E = Set.univ ∧ M.IsSparsePaving ∧ M.rank = 4) ∧
        (∀ N, ∃ n ≥ N, (𝒞 n).Nonempty) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ M ∈ 𝒞 n,
          ({H : Set (Fin n) | IsIndepHyperplane M H}.ncard : ℝ) ≤ ε * (n : ℝ) ^ 3) := by rfl

/-- Characterization of `ProblemOneSubcubicRankFourSparsePaving`. -/
@[simp]
theorem problemOneSubcubicRankFourSparsePaving_iff :
    ProblemOneSubcubicRankFourSparsePaving ↔
      ∃ (𝒞 : ∀ n : ℕ, Set (Matroid (Fin n))),
        (∀ n, ∀ M ∈ 𝒞 n, M.E = Set.univ ∧ M.IsSparsePaving ∧ M.rank = 4) ∧
        (∀ N, ∃ n ≥ N, (𝒞 n).Nonempty) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ M ∈ 𝒞 n,
          ({H : Set (Fin n) | IsIndepHyperplane M H}.ncard : ℝ) ≤ ε * (n : ℝ) ^ 3 := by rfl

/-- An element `e` belongs to at least as many simple hyperplanes of `M` as multiple hyperplanes
of `M`. -/
def HasAtLeastSimpleAsMultipleHyperplanes {α : Type*} (M : Matroid α) (e : α) : Prop :=
  {H : Set α | IsMultipleHyperplane M H ∧ e ∈ H}.ncard ≤
    {H : Set α | IsSimpleHyperplane M H ∧ e ∈ H}.ncard

/-- Unfolded definition of `HasAtLeastSimpleAsMultipleHyperplanes`. -/
theorem hasAtLeastSimpleAsMultipleHyperplanes_def {α : Type*} (M : Matroid α) (e : α) :
    HasAtLeastSimpleAsMultipleHyperplanes M e =
      ({H : Set α | IsMultipleHyperplane M H ∧ e ∈ H}.ncard ≤
        {H : Set α | IsSimpleHyperplane M H ∧ e ∈ H}.ncard) := by rfl

/-- Characterization of `HasAtLeastSimpleAsMultipleHyperplanes`. -/
@[simp]
theorem hasAtLeastSimpleAsMultipleHyperplanes_iff {α : Type*} (M : Matroid α) (e : α) :
    HasAtLeastSimpleAsMultipleHyperplanes M e ↔
      {H : Set α | IsMultipleHyperplane M H ∧ e ∈ H}.ncard ≤
        {H : Set α | IsSimpleHyperplane M H ∧ e ∈ H}.ncard := by rfl

/-- **Problem 2 (Section 4)**: Does every finite paving matroid `M` of rank
`r ≥ 4` possess at least `r - 2` ground-set elements belonging to at least as many simple
hyperplanes as multiple hyperplanes? -/
def ProblemTwoSimpleVsMultiplePoints.{u} : Prop :=
  ∀ ⦃α : Type u⦄ (M : Matroid α) [M.Finite],
    M.IsPaving → 4 ≤ M.rank →
      M.rank - 2 ≤ {e ∈ M.E | HasAtLeastSimpleAsMultipleHyperplanes M e}.ncard

/-- Unfolded definition of `ProblemTwoSimpleVsMultiplePoints`. -/
theorem problemTwoSimpleVsMultiplePoints_def.{u} :
    ProblemTwoSimpleVsMultiplePoints.{u} =
      (∀ ⦃α : Type u⦄ (M : Matroid α) [M.Finite],
        M.IsPaving → 4 ≤ M.rank →
          M.rank - 2 ≤ {e ∈ M.E | HasAtLeastSimpleAsMultipleHyperplanes M e}.ncard) := by rfl

/-- Characterization of `ProblemTwoSimpleVsMultiplePoints`. -/
@[simp]
theorem problemTwoSimpleVsMultiplePoints_iff.{u} :
    ProblemTwoSimpleVsMultiplePoints.{u} ↔
      ∀ ⦃α : Type u⦄ (M : Matroid α) [M.Finite],
        M.IsPaving → 4 ≤ M.rank →
          M.rank - 2 ≤ {e ∈ M.E | HasAtLeastSimpleAsMultipleHyperplanes M e}.ncard := by rfl

/-- No edge of `k4Matroid` belongs to at least as many simple as multiple hyperplanes. -/
theorem k4Matroid_not_hasAtLeastSimpleAsMultipleHyperplanes {e : Sym2 (Fin 4)}
    (he : e ∈ k4Matroid.E) : ¬ HasAtLeastSimpleAsMultipleHyperplanes k4Matroid e := by
  rw [hasAtLeastSimpleAsMultipleHyperplanes_iff, k4Matroid_multipleHyperplane_through_ncard he,
    k4Matroid_simpleHyperplane_through_ncard he]
  decide

/-- **Rank-3 counterexample to Problem 2 (Section 4)**: `k4Matroid` is a rank-`3`
paving matroid in which *no* point belongs to at least as many simple as multiple hyperplanes
(`0 < 3 - 2 = 1`). -/
theorem k4Matroid_refutes_rank_three_problemTwo :
    k4Matroid.IsPaving ∧
    k4Matroid.rank = 3 ∧
    {e ∈ k4Matroid.E | HasAtLeastSimpleAsMultipleHyperplanes k4Matroid e} = ∅ ∧
    {e ∈ k4Matroid.E | HasAtLeastSimpleAsMultipleHyperplanes k4Matroid e}.ncard <
      k4Matroid.rank - 2 := by
  have hempty : {e ∈ k4Matroid.E | HasAtLeastSimpleAsMultipleHyperplanes k4Matroid e} = ∅ := by
    ext e; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun he ↦ k4Matroid_not_hasAtLeastSimpleAsMultipleHyperplanes he
  refine ⟨k4Matroid_isPaving, k4Matroid_rank, hempty, ?_⟩
  rw [hempty, ncard_empty, k4Matroid_rank]
  decide

private lemma mapEquiv_isFlat_iff {α β : Type*} {M : Matroid α} (e : α ≃ β) {F : Set β} :
    (M.mapEquiv e).IsFlat F ↔ M.IsFlat (e.symm '' F) := by
  rw [Matroid.isFlat_iff_closure_eq, Matroid.isFlat_iff_closure_eq, Matroid.mapEquiv_eq_map,
    Matroid.map_closure_eq]
  have hpre : e ⁻¹' F = e.symm '' F := by ext x; simp
  rw [hpre]
  constructor
  · intro h
    have h1 := congrArg (fun S : Set β ↦ e.symm '' S) h
    simpa [Set.image_image] using h1
  · intro h
    have h1 := congrArg (fun S : Set α ↦ e '' S) h
    simpa [Set.image_image] using h1

private lemma mapEquiv_isHyperplane_iff {α β : Type*} {M : Matroid α} (e : α ≃ β) {H : Set β} :
    (M.mapEquiv e).IsHyperplane H ↔ M.IsHyperplane (e.symm '' H) := by
  rw [Matroid.isHyperplane_def, Matroid.isHyperplane_def]
  have hE : ∀ {F : Set β}, F ⊂ (M.mapEquiv e).E ↔ e.symm '' F ⊂ M.E := fun {F} ↦ by
    rw [Matroid.mapEquiv_ground_eq, ssubset_iff_subset_ne, ssubset_iff_subset_ne]
    constructor
    · rintro ⟨hsub, hne⟩
      refine ⟨fun x hx ↦ ?_, fun hEq ↦ hne ?_⟩
      · rcases hx with ⟨y, hy, rfl⟩
        rcases hsub hy with ⟨z, hz, hzy⟩
        simpa [← hzy] using hz
      · have h1 := congrArg (fun S : Set α ↦ e '' S) hEq
        simpa [Set.image_image] using h1
    · rintro ⟨hsub, hne⟩
      refine ⟨fun y hy ↦ ⟨e.symm y, hsub ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩, fun hEq ↦ hne ?_⟩
      have h1 := congrArg (fun S : Set β ↦ e.symm '' S) hEq
      simpa [Set.image_image] using h1
  constructor
  · rintro ⟨⟨hF, hss⟩, hmax⟩
    refine ⟨⟨(mapEquiv_isFlat_iff e).mp hF, hE.mp hss⟩, fun F' ⟨hF', hss'⟩ hle ↦ ?_⟩
    have hF'' : (M.mapEquiv e).IsFlat (e '' F') := by
      rwa [mapEquiv_isFlat_iff, show e.symm '' (e '' F') = F' by simp]
    have hss'' : e '' F' ⊂ (M.mapEquiv e).E := by
      rw [hE, show e.symm '' (e '' F') = F' by simp]; exact hss'
    have hsub : H ⊆ e '' F' := fun y hy ↦ ⟨e.symm y, hle ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
    have hback := hmax ⟨hF'', hss''⟩ hsub
    intro x hx
    exact ⟨e x, hback ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  · rintro ⟨⟨hF, hss⟩, hmax⟩
    refine ⟨⟨(mapEquiv_isFlat_iff e).mpr hF, hE.mpr hss⟩, fun F' ⟨hF', hss'⟩ hle ↦ ?_⟩
    have hback := hmax ⟨(mapEquiv_isFlat_iff e).mp hF', hE.mp hss'⟩ (image_mono hle)
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hback ⟨y, hy, rfl⟩
    rwa [← e.symm.injective hzy]

private lemma mapEquiv_isSimpleHyperplane_iff {α β : Type*} {M : Matroid α} (e : α ≃ β)
    {H : Set β} :
    IsSimpleHyperplane (M.mapEquiv e) H ↔ IsSimpleHyperplane M (e.symm '' H) := by
  rw [isSimpleHyperplane_iff, isSimpleHyperplane_iff, mapEquiv_isHyperplane_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨y, hy, hflat⟩
    refine ⟨e.symm y, ⟨y, hy, rfl⟩, ?_⟩
    have himg : e.symm '' (H \ {y}) = (e.symm '' H) \ {e.symm y} := by
      ext x; simp [e.eq_symm_apply]
    exact himg ▸ (mapEquiv_isFlat_iff e).mp hflat
  · rintro ⟨x, ⟨y, hy, rfl⟩, hflat⟩
    refine ⟨y, hy, (mapEquiv_isFlat_iff e).mpr ?_⟩
    have himg : e.symm '' (H \ {y}) = (e.symm '' H) \ {e.symm y} := by
      ext z; simp [e.eq_symm_apply]
    rwa [himg]

private lemma mapEquiv_isMultipleHyperplane_iff {α β : Type*} {M : Matroid α} (e : α ≃ β)
    {H : Set β} :
    IsMultipleHyperplane (M.mapEquiv e) H ↔ IsMultipleHyperplane M (e.symm '' H) := by
  simp only [isMultipleHyperplane_iff, mapEquiv_isHyperplane_iff, mapEquiv_isSimpleHyperplane_iff]

private lemma mapEquiv_hasAtLeastSimpleAsMultipleHyperplanes_iff {α β : Type*}
    {M : Matroid α} (e : α ≃ β) (x : α) :
    HasAtLeastSimpleAsMultipleHyperplanes (M.mapEquiv e) (e x) ↔
      HasAtLeastSimpleAsMultipleHyperplanes M x := by
  simp only [hasAtLeastSimpleAsMultipleHyperplanes_iff]
  have himg_inj : Function.Injective (fun H : Set β ↦ e.symm '' H) :=
    Set.image_injective.mpr e.symm.injective
  have him_mult :
      (fun H : Set β ↦ e.symm '' H) ''
        {H : Set β | IsMultipleHyperplane (M.mapEquiv e) H ∧ e x ∈ H} =
      {H₀ : Set α | IsMultipleHyperplane M H₀ ∧ x ∈ H₀} := by
    ext H₀; simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨H, ⟨hM, hxH⟩, rfl⟩
      exact ⟨(mapEquiv_isMultipleHyperplane_iff e).mp hM, ⟨e x, hxH, e.symm_apply_apply x⟩⟩
    · rintro ⟨hM₀, hxH₀⟩
      have him : e.symm '' (e '' H₀) = H₀ := by simp
      refine ⟨e '' H₀, ⟨(mapEquiv_isMultipleHyperplane_iff e).mpr ?_, ⟨x, hxH₀, rfl⟩⟩, him⟩
      rwa [him]
  have him_simp :
      (fun H : Set β ↦ e.symm '' H) ''
        {H : Set β | IsSimpleHyperplane (M.mapEquiv e) H ∧ e x ∈ H} =
      {H₀ : Set α | IsSimpleHyperplane M H₀ ∧ x ∈ H₀} := by
    ext H₀; simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨H, ⟨hS, hxH⟩, rfl⟩
      exact ⟨(mapEquiv_isSimpleHyperplane_iff e).mp hS, ⟨e x, hxH, e.symm_apply_apply x⟩⟩
    · rintro ⟨hS₀, hxH₀⟩
      have him : e.symm '' (e '' H₀) = H₀ := by simp
      refine ⟨e '' H₀, ⟨(mapEquiv_isSimpleHyperplane_iff e).mpr ?_, ⟨x, hxH₀, rfl⟩⟩, him⟩
      rwa [him]
  rw [← him_mult, ← him_simp, ncard_image_of_injective _ himg_inj,
    ncard_image_of_injective _ himg_inj]

/-- The Problem 2 lower bound fails in rank `3` in every universe `u`, as witnessed by the
universe-lifted matroid `k4Matroid.mapEquiv Equiv.ulift.{u}.symm`. -/
theorem not_forall_rank_three_simple_vs_multiple_points.{u} :
    ¬ (∀ ⦃α : Type u⦄ (M : Matroid α) [M.Finite],
      M.IsPaving → 3 ≤ M.rank →
        M.rank - 2 ≤ {e ∈ M.E | HasAtLeastSimpleAsMultipleHyperplanes M e}.ncard) := by
  intro h
  let e : Sym2 (Fin 4) ≃ ULift.{u} (Sym2 (Fin 4)) := Equiv.ulift.{u}.symm
  let M' : Matroid (ULift.{u} (Sym2 (Fin 4))) := k4Matroid.mapEquiv e
  have hP' : M'.IsPaving :=
    k4Matroid_isPaving.iso (Matroid.Iso.ofEquiv (M := k4Matroid) (f := e) rfl)
  have hr' : M'.rank = 3 :=
    (Matroid.Iso.ofEquiv (M := k4Matroid) (f := e) rfl).rank_eq.symm.trans k4Matroid_rank
  have hempty : {y ∈ M'.E | HasAtLeastSimpleAsMultipleHyperplanes M' y} = ∅ := by
    ext y
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hy has
    rw [Matroid.mapEquiv_ground_eq] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact k4Matroid_not_hasAtLeastSimpleAsMultipleHyperplanes hx
      ((mapEquiv_hasAtLeastSimpleAsMultipleHyperplanes_iff e x).mp has)
  have hle := h M' hP' (by omega)
  rw [hempty, ncard_empty, hr'] at hle
  omega

end OpenProblemsAndK4

end Papers.arxiv_2101_12290
