module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Akrami, P. G. Casazza, M. A. Hasankhani
   Fard, A. Rahimi, "A note on phase (norm) retrievable Real Hilbert space (fusion) frames",
   arXiv:2107.09606, https://arxiv.org/abs/2107.09606. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09606.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Norm-Retrievable Fusion Frame Properties and Signed-Incidence Subspaces

Formalization of the unitary invariance, orthogonal subspace splitting, orthogonal-complement
property, two-plane counterexample, tight fusion frame norm retrieval, and signed-incidence
coordinate subspaces (with `ℝ⁴` converse counterexample) from Section 2 (lines 285–393) of
`main.tex` (`arXiv:2107.09606v2`), under standard Lean axioms.

## Main declarations

- Unitary invariance (``, Theorem 2.7):
  `isFusionFrame_map_linearIsometryEquiv_iff`,
  `subspacesDoPhaseRetrieval_map_linearIsometryEquiv_iff`,
  `subspacesDoNormRetrieval_map_linearIsometryEquiv_iff`,
  `isFusionFrame_map_unitary_iff`, `subspacesDoPhaseRetrieval_map_unitary_iff`,
  `subspacesDoNormRetrieval_map_unitary_iff`, `hasOrthogonalProjection_map_of_unitary`,
  `exists_map_of_unitary_iff`.
- Orthogonal splitting (``, Theorem 2.8):
  `hasOrthogonalProjection_map_subtype`, `starProjection_map_subtype_apply`,
  `norm_sq_starProjection_eq_add_orthogonal_split`,
  `exists_isFusionFrame_and_subspacesDoNormRetrieval_split`,
  `exists_isFusionFrame_and_subspacesDoNormRetrieval_of_projections`.
- Orthogonal-complement property, Example 2.11, and tight fusion frames
  (``, ``,
  Theorems 2.10, 2.12): `SubspacesDoNormRetrieval.inner_eq_zero_of_mem_orthogonal`,
  `starProjection_span_orthonormalBasis_image`,
  `norm_sq_starProjection_span_orthonormalBasis_image`, `twoPlanesCounterexample`,
  `isFusionFrame_twoPlanesCounterexample`, `twoPlanesCounterexample_orthogonal_property`,
  `not_subspacesDoNormRetrieval_twoPlanesCounterexample`,
  `IsTightFusionFrame.subspacesDoNormRetrieval`.
- Signed-incidence coordinate subspaces (``, Theorem 2.13) & converse counterexample
  (lines 386–392): `subspacesDoNormRetrieval_of_signed_incidence`,
  `exists_isFusionFrame_of_signed_incidence`, `converseFourSets`, `converseFourSubspaces`,
  `subspacesDoNormRetrieval_converseFourSubspaces`, `isFusionFrame_converseFourSubspaces`,
  `not_exists_signed_incidence_converseFourSubspaces`.

## Source correspondence

From `main.tex` (`arXiv:2107.09606v2`, lines 285–393):
- Theorem 2.7 (``):
  `isFusionFrame_map_unitary_iff`, `subspacesDoPhaseRetrieval_map_unitary_iff`,
  `subspacesDoNormRetrieval_map_unitary_iff`, `exists_map_of_unitary_iff`.
- Theorem 2.8 (``):
  `exists_isFusionFrame_and_subspacesDoNormRetrieval_split`,
  `exists_isFusionFrame_and_subspacesDoNormRetrieval_of_projections`.
- Theorem 2.10 (``):
  `SubspacesDoNormRetrieval.inner_eq_zero_of_mem_orthogonal`.
- Example 2.11 (lines 344–358): `twoPlanesCounterexample`,
  `isFusionFrame_twoPlanesCounterexample`, `twoPlanesCounterexample_orthogonal_property`,
  `not_subspacesDoNormRetrieval_twoPlanesCounterexample`.
- Theorem 2.12 (``):
  `IsTightFusionFrame.subspacesDoNormRetrieval`.
- Theorem 2.13 (``) & converse counterexample (lines 386–392):
  `subspacesDoNormRetrieval_of_signed_incidence`, `exists_isFusionFrame_of_signed_incidence`,
  `subspacesDoNormRetrieval_converseFourSubspaces`,
  `not_exists_signed_incidence_converseFourSubspaces`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2107_09606

/-! ### Unitary invariance of fusion frames and retrieval -/

section UnitaryInvariance

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_starProjection_map_equiv (U : Submodule ℝ H) [U.HasOrthogonalProjection]
    (e : H ≃ₗᵢ[ℝ] H) (x : H) :
    ‖(U.map e.toLinearMap).starProjection x‖ = ‖U.starProjection (e.symm x)‖ := by
  rw [Submodule.starProjection_map_apply e U x, e.norm_map]

/-- A linear isometry equivalence `e : H ≃ₗᵢ[ℝ] H` preserves `(A, B)`-fusion frames. -/
theorem isFusionFrame_map_linearIsometryEquiv_iff
    (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection]
    (e : H ≃ₗᵢ[ℝ] H) (v : ι → ℝ) (A B : ℝ) :
    IsFusionFrame (fun i ↦ (W i).map e.toLinearMap) v A B ↔ IsFusionFrame W v A B := by
  simp only [isFusionFrame_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · simpa only [norm_starProjection_map_equiv, e.symm_apply_apply, e.norm_map] using h (e x)
  · simpa only [norm_starProjection_map_equiv, e.symm.norm_map] using h (e.symm x)

/-- `SubspacesDoPhaseRetrieval` is invariant under mapping by `e : H ≃ₗᵢ[ℝ] H`. -/
theorem subspacesDoPhaseRetrieval_map_linearIsometryEquiv_iff
    (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection] (e : H ≃ₗᵢ[ℝ] H) :
    SubspacesDoPhaseRetrieval (fun i ↦ (W i).map e.toLinearMap) ↔ SubspacesDoPhaseRetrieval W := by
  simp only [subspacesDoPhaseRetrieval_iff, norm_starProjection_map_equiv]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · rcases h (e x) (e y) fun i ↦ by simpa [e.symm_apply_apply] using hxy i with heq | heq
    · exact Or.inl (e.injective heq)
    · exact Or.inr (e.injective (by simpa [map_neg] using heq))
  · rcases h (e.symm x) (e.symm y) hxy with heq | heq
    · exact Or.inl (e.symm.injective heq)
    · exact Or.inr (e.symm.injective (by simpa [map_neg] using heq))

/-- `SubspacesDoNormRetrieval` is invariant under mapping by `e : H ≃ₗᵢ[ℝ] H`. -/
theorem subspacesDoNormRetrieval_map_linearIsometryEquiv_iff
    (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection] (e : H ≃ₗᵢ[ℝ] H) :
    SubspacesDoNormRetrieval (fun i ↦ (W i).map e.toLinearMap) ↔ SubspacesDoNormRetrieval W := by
  simp only [subspacesDoNormRetrieval_iff, norm_starProjection_map_equiv]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · simpa [e.norm_map] using h (e x) (e y) fun i ↦ by simpa [e.symm_apply_apply] using hxy i
  · simpa [e.symm.norm_map] using h (e.symm x) (e.symm y) hxy

/-- A unitary operator `U : unitary (H →L[ℝ] H)` preserves `(A, B)`-fusion frames. -/
theorem isFusionFrame_map_unitary_iff [CompleteSpace H] (U : unitary (H →L[ℝ] H))
    (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection] (v : ι → ℝ) (A B : ℝ) :
    IsFusionFrame (fun i ↦ (W i).map (Unitary.linearIsometryEquiv U).toLinearMap) v A B ↔
      IsFusionFrame W v A B :=
  isFusionFrame_map_linearIsometryEquiv_iff W (Unitary.linearIsometryEquiv U) v A B

/-- A unitary operator `U : unitary (H →L[ℝ] H)` preserves subspace phase retrieval. -/
theorem subspacesDoPhaseRetrieval_map_unitary_iff [CompleteSpace H] (U : unitary (H →L[ℝ] H))
    (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection] :
    SubspacesDoPhaseRetrieval (fun i ↦ (W i).map (Unitary.linearIsometryEquiv U).toLinearMap) ↔
      SubspacesDoPhaseRetrieval W :=
  subspacesDoPhaseRetrieval_map_linearIsometryEquiv_iff W (Unitary.linearIsometryEquiv U)

/-- A unitary operator `U : unitary (H →L[ℝ] H)` preserves subspace norm retrieval. -/
theorem subspacesDoNormRetrieval_map_unitary_iff [CompleteSpace H] (U : unitary (H →L[ℝ] H))
    (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection] :
    SubspacesDoNormRetrieval (fun i ↦ (W i).map (Unitary.linearIsometryEquiv U).toLinearMap) ↔
      SubspacesDoNormRetrieval W :=
  subspacesDoNormRetrieval_map_linearIsometryEquiv_iff W (Unitary.linearIsometryEquiv U)

/-- Image of a subspace with orthogonal projection under a unitary operator `T : H →L[ℝ] H`
has an orthogonal projection. -/
theorem hasOrthogonalProjection_map_of_unitary [CompleteSpace H] {T : H →L[ℝ] H}
    (hL : T.adjoint.comp T = 1) (hR : T.comp T.adjoint = 1)
    (U : Submodule ℝ H) [U.HasOrthogonalProjection] :
    (U.map T.toLinearMap).HasOrthogonalProjection := by
  let u : unitary (H →L[ℝ] H) := ⟨T, Unitary.mem_iff.mpr ⟨hL, hR⟩⟩
  have heq : T.toLinearMap = (Unitary.linearIsometryEquiv u).toLinearMap := by
    ext x
    exact (DFunLike.congr_fun (Unitary.coe_linearIsometryEquiv_apply u) x).symm
  rw [heq]
  infer_instance

/-- Operator-level unitary invariance of fusion frames and subspace phase/norm retrieval,
bundling `HasOrthogonalProjection` on the mapped subspaces `(W i).map T.toLinearMap`. -/
theorem exists_map_of_unitary_iff [CompleteSpace H] {T : H →L[ℝ] H}
    (hL : T.adjoint.comp T = 1) (hR : T.comp T.adjoint = 1)
    (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection] :
    ∃ (_ : ∀ i, ((W i).map T.toLinearMap).HasOrthogonalProjection),
      (∀ v A B, IsFusionFrame (fun i ↦ (W i).map T.toLinearMap) v A B ↔
        IsFusionFrame W v A B) ∧
      (SubspacesDoPhaseRetrieval (fun i ↦ (W i).map T.toLinearMap) ↔
        SubspacesDoPhaseRetrieval W) ∧
      (SubspacesDoNormRetrieval (fun i ↦ (W i).map T.toLinearMap) ↔
        SubspacesDoNormRetrieval W) := by
  let u : unitary (H →L[ℝ] H) := ⟨T, Unitary.mem_iff.mpr ⟨hL, hR⟩⟩
  have heq : T.toLinearMap = (Unitary.linearIsometryEquiv u).toLinearMap := by
    ext x
    exact (DFunLike.congr_fun (Unitary.coe_linearIsometryEquiv_apply u) x).symm
  simp_rw [heq]
  exact ⟨inferInstance,
    fun v A B ↦ isFusionFrame_map_unitary_iff u W v A B,
    subspacesDoPhaseRetrieval_map_unitary_iff u W,
    subspacesDoNormRetrieval_map_unitary_iff u W⟩

end UnitaryInvariance

/-! ### Splitting norm-retrievable fusion frames by subspace projections -/

section OrthogonalSplitting

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_sub_starProjection_map_subtype (K : Submodule ℝ H)
    [K.HasOrthogonalProjection] (U : Submodule ℝ K) [U.HasOrthogonalProjection] (x : H) :
    ∀ z ∈ U.map K.subtype,
      ⟪x - (U.starProjection (K.orthogonalProjectionOnto x) : H), z⟫_ℝ = 0 := by
  intro z hz; rcases Submodule.mem_map.mp hz with ⟨z', hz', rfl⟩
  let w : K := K.orthogonalProjectionOnto x; let u : K := U.starProjection w
  have h1 : ⟪x - (w : H), (z' : H)⟫_ℝ = 0 := K.starProjection_inner_eq_zero x (z' : H) z'.2
  have h2 : ⟪(w : H) - (u : H), (z' : H)⟫_ℝ = 0 := U.starProjection_inner_eq_zero w z' hz'
  rw [K.coe_subtype, show x - (u : H) = (x - (w : H)) + ((w : H) - (u : H)) by abel,
    inner_add_left, h1, h2, add_zero]

/-- A closed subspace `U` of a closed subspace `K` admits orthogonal projection in `H`. -/
theorem hasOrthogonalProjection_map_subtype (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (U : Submodule ℝ K) [U.HasOrthogonalProjection] : (U.map K.subtype).HasOrthogonalProjection :=
  ⟨fun x ↦ ⟨(U.starProjection (K.orthogonalProjectionOnto x) : H),
    Submodule.mem_map_of_mem (U.starProjection_apply_mem _), fun z hz ↦ by
      rw [real_inner_comm]; exact inner_sub_starProjection_map_subtype K U x z hz⟩⟩

/-- Orthogonal projection onto `U.map K.subtype` factors through `K.orthogonalProjectionOnto`. -/
theorem starProjection_map_subtype_apply (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (U : Submodule ℝ K) [U.HasOrthogonalProjection] [(U.map K.subtype).HasOrthogonalProjection]
    (x : H) : (U.map K.subtype).starProjection x =
      (U.starProjection (K.orthogonalProjectionOnto x) : H) :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_map_of_mem (U.starProjection_apply_mem _))
    (inner_sub_starProjection_map_subtype K U x)

/-- Pythagorean decomposition `‖P_K x‖ ^ 2 = ‖P_{U} x‖ ^ 2 + ‖P_{Uᗮ} x‖ ^ 2`. -/
theorem norm_sq_starProjection_eq_add_orthogonal_split
    (K : Submodule ℝ H) [K.HasOrthogonalProjection] (U : Submodule ℝ K) [U.HasOrthogonalProjection]
    [(U.map K.subtype).HasOrthogonalProjection] [(Uᗮ.map K.subtype).HasOrthogonalProjection]
    (x : H) : ‖K.starProjection x‖ ^ 2 =
      ‖(U.map K.subtype).starProjection x‖ ^ 2 + ‖(Uᗮ.map K.subtype).starProjection x‖ ^ 2 := by
  rw [starProjection_map_subtype_apply K U x, starProjection_map_subtype_apply K Uᗮ x,
    Submodule.norm_coe, Submodule.norm_coe, ← K.coe_orthogonalProjectionOnto_apply x,
    Submodule.norm_coe]
  exact Submodule.norm_sq_eq_add_norm_sq_starProjection (K.orthogonalProjectionOnto x) U

/-- Splitting every subspace `W i` into `U i` and `(U i)ᗮ` preserves `(A, B)`-fusion frames and
subspace norm retrieval. -/
theorem exists_isFusionFrame_and_subspacesDoNormRetrieval_split
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    {v : ι → ℝ} {A B : ℝ} (hff : IsFusionFrame W v A B) (hnr : SubspacesDoNormRetrieval W)
    (U : ∀ i, Submodule ℝ (W i)) [∀ i, (U i).HasOrthogonalProjection] :
    ∃ (_ : ∀ s : ι ⊕ ι, (Sum.elim (fun i ↦ (U i).map (W i).subtype)
        (fun i ↦ (U i)ᗮ.map (W i).subtype) s).HasOrthogonalProjection),
      IsFusionFrame (Sum.elim (fun i ↦ (U i).map (W i).subtype)
          (fun i ↦ (U i)ᗮ.map (W i).subtype)) (Sum.elim v v) A B ∧
      SubspacesDoNormRetrieval (Sum.elim (fun i ↦ (U i).map (W i).subtype)
          (fun i ↦ (U i)ᗮ.map (W i).subtype)) := by
  let W' : ι → Submodule ℝ H := fun i ↦ (U i).map (W i).subtype
  let W'' : ι → Submodule ℝ H := fun i ↦ (U i)ᗮ.map (W i).subtype
  have hproj' : ∀ i, (W' i).HasOrthogonalProjection :=
    fun i ↦ hasOrthogonalProjection_map_subtype (W i) (U i)
  have hproj'' : ∀ i, (W'' i).HasOrthogonalProjection :=
    fun i ↦ hasOrthogonalProjection_map_subtype (W i) (U i)ᗮ
  let instSum : ∀ s : ι ⊕ ι, (Sum.elim W' W'' s).HasOrthogonalProjection := fun s ↦ by
    cases s with | inl i => exact hproj' i | inr i => exact hproj'' i
  refine ⟨instSum, ?_, ?_⟩
  · obtain ⟨hA, hAB, hvpos, hxf⟩ := isFusionFrame_iff.mp hff
    refine isFusionFrame_iff.mpr ⟨hA, hAB, Sum.rec hvpos hvpos, fun x ↦ ?_⟩
    obtain ⟨hsumW, hlowW, hhighW⟩ := hxf x
    have hpyth : ∀ i, v i ^ 2 * ‖(W' i).starProjection x‖ ^ 2 +
        v i ^ 2 * ‖(W'' i).starProjection x‖ ^ 2 = v i ^ 2 * ‖(W i).starProjection x‖ ^ 2 :=
      fun i ↦ by rw [norm_sq_starProjection_eq_add_orthogonal_split (W i) (U i) x]; ring
    have hsum' : Summable (fun i ↦ v i ^ 2 * ‖(W' i).starProjection x‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ by
        linarith [hpyth i, show 0 ≤ v i ^ 2 * ‖(W'' i).starProjection x‖ ^ 2 by positivity]) hsumW
    have hsum'' : Summable (fun i ↦ v i ^ 2 * ‖(W'' i).starProjection x‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ by
        linarith [hpyth i, show 0 ≤ v i ^ 2 * ‖(W' i).starProjection x‖ ^ 2 by positivity]) hsumW
    let g : (ι ⊕ ι) → ℝ := fun s ↦ (Sum.elim v v s) ^ 2 * ‖(Sum.elim W' W'' s).starProjection x‖ ^ 2
    have hhas : HasSum g ((∑' i, v i ^ 2 * ‖(W' i).starProjection x‖ ^ 2) +
        (∑' i, v i ^ 2 * ‖(W'' i).starProjection x‖ ^ 2)) := HasSum.sum hsum'.hasSum hsum''.hasSum
    have htsum_eq : (∑' s, g s) = ∑' i, v i ^ 2 * ‖(W i).starProjection x‖ ^ 2 := by
      rw [hhas.tsum_eq, ← hsum'.tsum_add hsum'']; exact tsum_congr hpyth
    exact ⟨hhas.summable, htsum_eq ▸ hlowW, htsum_eq ▸ hhighW⟩
  · rw [subspacesDoNormRetrieval_iff]; intro x y hxy
    refine (subspacesDoNormRetrieval_iff.mp hnr) x y fun i ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_starProjection_eq_add_orthogonal_split (W i) (U i) x,
      norm_sq_starProjection_eq_add_orthogonal_split (W i) (U i) y,
      show ‖(W' i).starProjection x‖ = ‖(W' i).starProjection y‖ from hxy (Sum.inl i),
      show ‖(W'' i).starProjection x‖ = ‖(W'' i).starProjection y‖ from hxy (Sum.inr i)]

/-- Orthogonal splitting via symmetric idempotent projections `Q : ∀ i, W i →L[ℝ] W i`, splitting
`W i` into `Q_i W_i` and `(I - Q_i) W_i`. -/
theorem exists_isFusionFrame_and_subspacesDoNormRetrieval_of_projections
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    {v : ι → ℝ} {A B : ℝ} (hff : IsFusionFrame W v A B) (hnr : SubspacesDoNormRetrieval W)
    (Q : ∀ i, W i →L[ℝ] W i) (hQ : ∀ i, (Q i : W i →ₗ[ℝ] W i).IsSymmetricProjection) :
    ∃ (_ : ∀ s : ι ⊕ ι, (Sum.elim
        (fun i ↦ (LinearMap.range (Q i : W i →ₗ[ℝ] W i)).map (W i).subtype)
        (fun i ↦ (LinearMap.range ((1 - Q i : W i →L[ℝ] W i) : W i →ₗ[ℝ] W i)).map
          (W i).subtype) s).HasOrthogonalProjection),
      IsFusionFrame (Sum.elim (fun i ↦ (LinearMap.range (Q i : W i →ₗ[ℝ] W i)).map (W i).subtype)
        (fun i ↦ (LinearMap.range ((1 - Q i : W i →L[ℝ] W i) : W i →ₗ[ℝ] W i)).map
          (W i).subtype)) (Sum.elim v v) A B ∧
      SubspacesDoNormRetrieval (Sum.elim
        (fun i ↦ (LinearMap.range (Q i : W i →ₗ[ℝ] W i)).map (W i).subtype)
        (fun i ↦ (LinearMap.range ((1 - Q i : W i →L[ℝ] W i) : W i →ₗ[ℝ] W i)).map
          (W i).subtype)) := by
  let U : ∀ i, Submodule ℝ (W i) := fun i ↦ LinearMap.range (Q i : W i →ₗ[ℝ] W i)
  have hU_proj : ∀ i, (U i).HasOrthogonalProjection := fun i ↦ (hQ i).hasOrthogonalProjection_range
  have hU_orth : ∀ i, (U i)ᗮ = LinearMap.range ((1 - Q i : W i →L[ℝ] W i) : W i →ₗ[ℝ] W i) :=
    fun i ↦ by
      obtain ⟨_, hq_eq⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp (hQ i)
      have hq_clm : Q i = (U i).starProjection :=
        ContinuousLinearMap.ext fun w ↦ LinearMap.congr_fun hq_eq w
      have hsub_clm : (1 - Q i : W i →L[ℝ] W i) = (U i)ᗮ.starProjection := by
        rw [hq_clm, Submodule.starProjection_orthogonal']
      rw [← (U i)ᗮ.range_starProjection]
      exact congrArg LinearMap.range (congrArg ContinuousLinearMap.toLinearMap hsub_clm.symm)
  obtain ⟨inst, h1, h2⟩ := exists_isFusionFrame_and_subspacesDoNormRetrieval_split hff hnr U
  have hW_eq : (fun i ↦ (U i)ᗮ.map (W i).subtype) = fun i ↦
      (LinearMap.range ((1 - Q i : W i →L[ℝ] W i) : W i →ₗ[ℝ] W i)).map (W i).subtype :=
    funext fun i ↦ by rw [hU_orth i]
  simp only [← hW_eq]; exact ⟨inst, h1, h2⟩

end OrthogonalSplitting

/-! ### Orthogonal-complement property, two-plane counterexample, and tight fusion frames -/

section FusionFrameProperties

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `{W_i}` does norm retrieval, then for every `J : Set ι`, any `x` orthogonal to `W_j` for
`j ∈ J` and `y` orthogonal to `W_j` for `j ∈ Jᶜ` are orthogonal (`⟪x, y⟫_ℝ = 0`). -/
theorem SubspacesDoNormRetrieval.inner_eq_zero_of_mem_orthogonal
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    (hW : SubspacesDoNormRetrieval W) (J : Set ι) {x y : H}
    (hx : ∀ j ∈ J, x ∈ (W j)ᗮ) (hy : ∀ j ∈ Jᶜ, y ∈ (W j)ᗮ) : ⟪x, y⟫_ℝ = 0 := by
  have heq : ∀ i : ι, ‖(W i).starProjection (x + y)‖ = ‖(W i).starProjection (x - y)‖ := fun i ↦ by
    by_cases hi : i ∈ J
    · rw [map_add, map_sub, (W i).starProjection_apply_eq_zero_iff.mpr (hx i hi),
        zero_add, zero_sub, norm_neg]
    · rw [map_add, map_sub, (W i).starProjection_apply_eq_zero_iff.mpr (hy i hi),
        add_zero, sub_zero]
  have hsq : ‖x + y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [(subspacesDoNormRetrieval_iff.mp hW) (x + y) (x - y) heq]
  rw [norm_add_sq_real, norm_sub_sq_real] at hsq; linarith

/-- Orthogonal projection of `x` onto `span (e '' I)` for `e : OrthonormalBasis (Fin n) ℝ H`. -/
theorem starProjection_span_orthonormalBasis_image {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ H) (I : Finset (Fin n))
    [(Submodule.span ℝ (e '' (I : Set (Fin n)))).HasOrthogonalProjection] (x : H) :
    (Submodule.span ℝ (e '' (I : Set (Fin n)))).starProjection x =
      ∑ j ∈ I, ⟪x, e j⟫_ℝ • e j := by
  let S := Submodule.span ℝ (e '' (I : Set (Fin n)))
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.sum_mem S fun j hj ↦ Submodule.smul_mem S _ (Submodule.subset_span ⟨j, hj, rfl⟩)) ?_
  rw [Submodule.mem_orthogonal']; intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨k, hk, rfl⟩; rw [inner_sub_left, sum_inner]
    have hterm : ∀ j ∈ I, ⟪⟪x, e j⟫_ℝ • e j, e k⟫_ℝ = if j = k then ⟪x, e k⟫_ℝ else 0 :=
      fun j _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.mp e.orthonormal j k]
        split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [Finset.mem_coe.mp hk]
  | zero => simp
  | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul _ _ _ ha => rw [inner_smul_right, ha, mul_zero]

/-- Squared norm of the orthogonal projection onto `span (e '' I)`. -/
theorem norm_sq_starProjection_span_orthonormalBasis_image {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ H) (I : Finset (Fin n))
    [(Submodule.span ℝ (e '' (I : Set (Fin n)))).HasOrthogonalProjection] (x : H) :
    ‖(Submodule.span ℝ (e '' (I : Set (Fin n)))).starProjection x‖ ^ 2 =
      ∑ j ∈ I, ⟪x, e j⟫_ℝ ^ 2 := by
  rw [starProjection_span_orthonormalBasis_image e I x, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [inner_sum, Finset.sum_eq_single j (fun k _ hkj ↦ by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, e.orthonormal.2 hkj.symm,
        mul_zero, mul_zero]) (fun h ↦ absurd hj h),
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    e.orthonormal.1 j, one_pow, mul_one, sq]

private noncomputable def stdThreeVec : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.basisFun (Fin 3) ℝ

/-- Two-plane fusion frame `W₀ = [e₁, e₂]`, `W₁ = [e₀, e₂]` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def twoPlanesCounterexample : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ![Submodule.span ℝ {stdThreeVec 1, stdThreeVec 2},
    Submodule.span ℝ {stdThreeVec 0, stdThreeVec 2}]

/-- Definitional equation for `twoPlanesCounterexample`. -/
theorem twoPlanesCounterexample_def :
    twoPlanesCounterexample =
      ![Submodule.span ℝ {EuclideanSpace.basisFun (Fin 3) ℝ 1,
          EuclideanSpace.basisFun (Fin 3) ℝ 2},
        Submodule.span ℝ {EuclideanSpace.basisFun (Fin 3) ℝ 0,
          EuclideanSpace.basisFun (Fin 3) ℝ 2}] := by rfl

private lemma twoPlanes_proj_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(twoPlanesCounterexample 0).starProjection x‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 ∧
    ‖(twoPlanesCounterexample 1).starProjection x‖ ^ 2 = x 0 ^ 2 + x 2 ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcoord : ∀ j : Fin 3, ⟪x, e j⟫_ℝ = x j := fun j ↦ by
    simpa [e, real_inner_comm] using (e.repr_apply_apply x j).symm
  have h0 : twoPlanesCounterexample 0 =
      Submodule.span ℝ (e '' (({1, 2} : Finset (Fin 3)) : Set (Fin 3))) := by
    simp [twoPlanesCounterexample, stdThreeVec, e, Set.image_insert_eq, Set.image_singleton]
  have h1 : twoPlanesCounterexample 1 =
      Submodule.span ℝ (e '' (({0, 2} : Finset (Fin 3)) : Set (Fin 3))) := by
    simp [twoPlanesCounterexample, stdThreeVec, e, Set.image_insert_eq, Set.image_singleton]
  exact ⟨by rw [h0, norm_sq_starProjection_span_orthonormalBasis_image e {1, 2} x,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hcoord 1, hcoord 2],
    by rw [h1, norm_sq_starProjection_span_orthonormalBasis_image e {0, 2} x,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hcoord 0, hcoord 2]⟩

/-- `twoPlanesCounterexample` is a `(1, 2)`-fusion frame with unit weights in `ℝ³`. -/
theorem isFusionFrame_twoPlanesCounterexample :
    IsFusionFrame twoPlanesCounterexample (fun _ ↦ 1) 1 2 := by
  refine isFusionFrame_iff.mpr ⟨one_pos, by norm_num, fun _ ↦ one_pos, fun x ↦ ?_⟩
  have hsum_norm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  obtain ⟨h0_sq, h1_sq⟩ := twoPlanes_proj_sq x
  refine ⟨(hasSum_fintype _).summable, ?_, ?_⟩ <;>
    (rw [tsum_fintype, Fin.sum_univ_two]; simp only [one_pow, one_mul, h0_sq, h1_sq])
  · linarith [sq_nonneg (x 2)]
  · linarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `twoPlanesCounterexample` satisfies the partitioned orthogonal-complement property. -/
theorem twoPlanesCounterexample_orthogonal_property :
    ∀ J : Set (Fin 2), ∀ x y : EuclideanSpace ℝ (Fin 3),
      (∀ j ∈ J, x ∈ (twoPlanesCounterexample j)ᗮ) →
      (∀ j ∈ Jᶜ, y ∈ (twoPlanesCounterexample j)ᗮ) → ⟪x, y⟫_ℝ = 0 := by
  intro J x y hx hy
  have hcoord : ∀ (z : EuclideanSpace ℝ (Fin 3)) (k : Fin 3), z k = ⟪z, stdThreeVec k⟫_ℝ :=
    fun z k ↦ by
      simpa [stdThreeVec, real_inner_comm] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).repr_apply_apply z k
  have hmem0 : ∀ z, z ∈ (twoPlanesCounterexample 0)ᗮ → z 1 = 0 ∧ z 2 = 0 := fun z hz ↦
    ⟨(hcoord z 1).trans ((Submodule.mem_orthogonal' _ _).mp hz _ (Submodule.subset_span (by simp))),
     (hcoord z 2).trans ((Submodule.mem_orthogonal' _ _).mp hz _ (Submodule.subset_span (by simp)))⟩
  have hmem1 : ∀ z, z ∈ (twoPlanesCounterexample 1)ᗮ → z 0 = 0 ∧ z 2 = 0 := fun z hz ↦
    ⟨(hcoord z 0).trans ((Submodule.mem_orthogonal' _ _).mp hz _ (Submodule.subset_span (by simp))),
     (hcoord z 2).trans ((Submodule.mem_orthogonal' _ _).mp hz _ (Submodule.subset_span (by simp)))⟩
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
  · obtain ⟨hx1, hx2⟩ := hmem0 x (hx 0 h0); obtain ⟨hx0, _⟩ := hmem1 x (hx 1 h1)
    simp [hx0, hx1, hx2]
  · obtain ⟨hx1, hx2⟩ := hmem0 x (hx 0 h0); obtain ⟨hy0, hy2⟩ := hmem1 y (hy 1 h1)
    simp [hx1, hx2, hy0, hy2]
  · obtain ⟨hx0, hx2⟩ := hmem1 x (hx 1 h1); obtain ⟨hy1, hy2⟩ := hmem0 y (hy 0 h0)
    simp [hx0, hx2, hy1, hy2]
  · obtain ⟨hy1, hy2⟩ := hmem0 y (hy 0 h0); obtain ⟨hy0, _⟩ := hmem1 y (hy 1 h1)
    simp [hy0, hy1, hy2]

/-- `twoPlanesCounterexample` fails `SubspacesDoNormRetrieval`, witnessed by `x = (2, 2, 1)`
and `y = (1, 1, 2)`. -/
theorem not_subspacesDoNormRetrieval_twoPlanesCounterexample :
    ¬ SubspacesDoNormRetrieval twoPlanesCounterexample := by
  rw [subspacesDoNormRetrieval_iff]; intro hnr
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 1]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 2]
  have heq : ∀ i : Fin 2, ‖(twoPlanesCounterexample i).starProjection x‖ =
      ‖(twoPlanesCounterexample i).starProjection y‖ := fun i ↦ by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp; fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, (twoPlanes_proj_sq x).1,
        (twoPlanes_proj_sq y).1]; norm_num [x, y]
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, (twoPlanes_proj_sq x).2,
        (twoPlanes_proj_sq y).2]; norm_num [x, y]
  have hnorm_sq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by rw [hnr x y heq]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_three] at hnorm_sq; simp [x, y] at hnorm_sq; norm_num at hnorm_sq

/-- Every `A`-tight fusion frame `(W, v)` does norm retrieval. -/
theorem IsTightFusionFrame.subspacesDoNormRetrieval
    {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    {v : ι → ℝ} {A : ℝ} (hW : IsTightFusionFrame W v A) : SubspacesDoNormRetrieval W := by
  obtain ⟨hA, _, _, hxf⟩ := isFusionFrame_iff.mp (isTightFusionFrame_iff.mp hW)
  rw [subspacesDoNormRetrieval_iff]; intro x y hxy
  have hx_eq := le_antisymm (hxf x).2.2 (hxf x).2.1
  have hy_eq := le_antisymm (hxf y).2.2 (hxf y).2.1
  have htsum : (∑' i, v i ^ 2 * ‖(W i).starProjection x‖ ^ 2) =
      ∑' i, v i ^ 2 * ‖(W i).starProjection y‖ ^ 2 := tsum_congr fun i ↦ by rw [hxy i]
  exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp
    (mul_left_cancel₀ hA.ne' (hx_eq.symm.trans (htsum.trans hy_eq)))

end FusionFrameProperties

/-! ### Coordinate subspaces with signed incidence balance -/

section SignedIncidenceSubspaces

private lemma exists_pos_bounds_fin {m : ℕ} (hm : 0 < m)
    {v : Fin m → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ i, c ≤ v i ∧ v i ≤ C := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  let c := Finset.univ.inf' hne v
  let C := Finset.univ.sup' hne v
  have hc : 0 < c := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hv i
  have hb : ∀ i, c ≤ v i ∧ v i ≤ C := fun i ↦
    ⟨Finset.inf'_le v (Finset.mem_univ i), Finset.le_sup' v (Finset.mem_univ i)⟩
  exact ⟨c, C, hc, (hb ⟨0, hm⟩).1.trans (hb ⟨0, hm⟩).2, hb⟩

private lemma signed_incidence_sum_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n m : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ H) (I : Fin m → Finset (Fin n))
    [∀ i, (Submodule.span ℝ (e '' (I i : Set (Fin n)))).HasOrthogonalProjection]
    {K : ℕ} {ε : Fin m → ℝ} (hsum : ∀ j : Fin n, (∑ i with j ∈ I i, ε i) = K) (z : H) :
    ∑ i : Fin m, ε i * ‖(Submodule.span ℝ (e '' (I i : Set (Fin n)))).starProjection z‖ ^ 2 =
      (K : ℝ) * ‖z‖ ^ 2 := by
  have hlhs : ∑ i : Fin m, ε i *
      ‖(Submodule.span ℝ (e '' (I i : Set (Fin n)))).starProjection z‖ ^ 2 =
      ∑ i : Fin m, ∑ j ∈ I i, ε i * ⟪z, e j⟫_ℝ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
    rw [norm_sq_starProjection_span_orthonormalBasis_image e (I i) z, Finset.mul_sum]
  have hswap : (∑ i : Fin m, ∑ j ∈ I i, ε i * ⟪z, e j⟫_ℝ ^ 2) =
      ∑ j : Fin n, (∑ i with j ∈ I i, ε i) * ⟪z, e j⟫_ℝ ^ 2 := by
    have h1 : ∀ i : Fin m, ∑ j ∈ I i, ε i * ⟪z, e j⟫_ℝ ^ 2 =
        ∑ j : Fin n, if j ∈ I i then ε i * ⟪z, e j⟫_ℝ ^ 2 else 0 := fun i ↦ by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    simp_rw [h1]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul, Finset.sum_filter]
  have hnorm : ‖z‖ ^ 2 = ∑ j : Fin n, ⟪z, e j⟫_ℝ ^ 2 := by
    rw [← e.repr.norm_map z, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [e.repr_apply_apply, Real.norm_eq_abs, sq_abs, real_inner_comm]
  rw [hlhs, hswap]; simp_rw [hsum]; rw [← Finset.mul_sum, ← hnorm]

/-- If `W_i = span {e_j : j ∈ I_i}` for `e : OrthonormalBasis (Fin n) ℝ H` and there exist `K > 0`
and `ε_i ∈ {±1}` with `∑_{i : j ∈ I_i} ε_i = K` for all `j`, then `{W_i}` does norm retrieval. -/
theorem subspacesDoNormRetrieval_of_signed_incidence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n m : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ H) (I : Fin m → Finset (Fin n))
    [∀ i, (Submodule.span ℝ (e '' (I i : Set (Fin n)))).HasOrthogonalProjection]
    (hbal : ∃ (K : ℕ) (ε : Fin m → ℝ), 0 < K ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ j : Fin n, (∑ i with j ∈ I i, ε i) = K) :
    SubspacesDoNormRetrieval (fun i : Fin m ↦ Submodule.span ℝ (e '' (I i : Set (Fin n)))) := by
  obtain ⟨K, ε, hK, _, hsum⟩ := hbal; rw [subspacesDoNormRetrieval_iff]; intro x y hxy
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hsum_eq : ∑ i : Fin m, ε i *
      ‖(Submodule.span ℝ (e '' (I i : Set (Fin n)))).starProjection x‖ ^ 2 =
      ∑ i : Fin m, ε i *
        ‖(Submodule.span ℝ (e '' (I i : Set (Fin n)))).starProjection y‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hxy i]
  exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp (mul_left_cancel₀ hKpos.ne'
    ((signed_incidence_sum_eq e I hsum x).symm.trans
      (hsum_eq.trans (signed_incidence_sum_eq e I hsum y))))

/-- Under signed-incidence balance, `(W, v)` is a fusion frame for any positive weights `v`. -/
theorem exists_isFusionFrame_of_signed_incidence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n m : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ H) (I : Fin m → Finset (Fin n))
    [∀ i, (Submodule.span ℝ (e '' (I i : Set (Fin n)))).HasOrthogonalProjection]
    (hbal : ∃ (K : ℕ) (ε : Fin m → ℝ), 0 < K ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ j : Fin n, (∑ i with j ∈ I i, ε i) = K) {v : Fin m → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ A B : ℝ, IsFusionFrame
      (fun i : Fin m ↦ Submodule.span ℝ (e '' (I i : Set (Fin n)))) v A B := by
  obtain ⟨K, ε, hK, hε, hsum⟩ := hbal
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1, 1, isFusionFrame_iff.mpr ⟨one_pos, le_rfl, hv, fun x ↦ ?_⟩⟩
      have hx0 : x = 0 := e.repr.injective (by ext j; exact Fin.elim0 j)
      subst hx0
      exact ⟨(hasSum_fintype _).summable, by simp, by simp⟩
    · have h0 := hsum ⟨0, hn⟩
      simp at h0
      exact absurd (by exact_mod_cast h0.symm : (K : ℝ) = 0) (by positivity)
  obtain ⟨c, C, hc, hcC, hvcC⟩ := exists_pos_bounds_fin hm hv
  let W : Fin m → Submodule ℝ H := fun i ↦ Submodule.span ℝ (e '' (I i : Set (Fin n)))
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨c ^ 2 * K, max (c ^ 2 * K) (C ^ 2 * m), isFusionFrame_iff.mpr
    ⟨mul_pos (sq_pos_of_pos hc) hKpos, le_max_left _ _, hv, fun x ↦ ?_⟩⟩
  refine ⟨(hasSum_fintype _).summable, ?_, ?_⟩
  · rw [tsum_fintype, mul_assoc, ← signed_incidence_sum_eq e I hsum x, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      have hle1 : c ^ 2 * ε i ≤ v i ^ 2 := by
        have hci : c ^ 2 ≤ v i ^ 2 := by nlinarith [(hvcC i).1]
        rcases hε i with h | h <;> nlinarith [sq_nonneg c]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
  · rw [tsum_fintype]
    calc ∑ i : Fin m, v i ^ 2 * ‖(W i).starProjection x‖ ^ 2
        ≤ ∑ i : Fin m, C ^ 2 * ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hviC : v i ^ 2 ≤ C ^ 2 := by nlinarith [hc.le.trans (hvcC i).1, (hvcC i).2]
          have hproj_le : ‖(W i).starProjection x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
            linarith [Submodule.norm_sq_eq_add_norm_sq_starProjection x (W i),
              sq_nonneg ‖(W i)ᗮ.starProjection x‖]
          exact mul_le_mul hviC hproj_le (sq_nonneg _) (sq_nonneg C)
      _ = C ^ 2 * m * ‖x‖ ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      _ ≤ max (c ^ 2 * K) (C ^ 2 * m) * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Index sets `I₀ = {0, 3}`, `I₁ = {1, 3}`, `I₂ = {2, 3}`, `I₃ = {3}` in `Fin 4`. -/
def converseFourSets : Fin 4 → Finset (Fin 4) := ![{0, 3}, {1, 3}, {2, 3}, {3}]

/-- Definitional equation for `converseFourSets`. -/
theorem converseFourSets_def :
    converseFourSets = ![{0, 3}, {1, 3}, {2, 3}, {3}] := by rfl

/-- Four-subspace family `W₀ = [e₀, e₃], W₁ = [e₁, e₃], W₂ = [e₂, e₃], W₃ = [e₃]` in `ℝ⁴`. -/
noncomputable def converseFourSubspaces : Fin 4 → Submodule ℝ (EuclideanSpace ℝ (Fin 4)) :=
  fun i ↦ Submodule.span ℝ ((EuclideanSpace.basisFun (Fin 4) ℝ :
    Fin 4 → EuclideanSpace ℝ (Fin 4)) '' (converseFourSets i : Set (Fin 4)))

/-- Definitional equation for `converseFourSubspaces`. -/
theorem converseFourSubspaces_def :
    converseFourSubspaces = fun i ↦ Submodule.span ℝ ((EuclideanSpace.basisFun (Fin 4) ℝ :
      Fin 4 → EuclideanSpace ℝ (Fin 4)) '' (converseFourSets i : Set (Fin 4))) := by rfl

private lemma norm_sq_converseFourSubspaces (i : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) :
    ‖(converseFourSubspaces i).starProjection z‖ ^ 2 = ∑ j ∈ converseFourSets i, (z j) ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [converseFourSubspaces, norm_sq_starProjection_span_orthonormalBasis_image e]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa [e, real_inner_comm] using congrArg (· ^ 2) (e.repr_apply_apply z j).symm

/-- `converseFourSubspaces` does norm retrieval in `EuclideanSpace ℝ (Fin 4)`. -/
theorem subspacesDoNormRetrieval_converseFourSubspaces :
    SubspacesDoNormRetrieval converseFourSubspaces := by
  rw [subspacesDoNormRetrieval_iff]; intro x y hxy
  have hsq : ∀ i : Fin 4, ∑ j ∈ converseFourSets i, (x j) ^ 2 =
      ∑ j ∈ converseFourSets i, (y j) ^ 2 := fun i ↦ by
    rw [← norm_sq_converseFourSubspaces i x, ← norm_sq_converseFourSubspaces i y, hxy i]
  have h3 : (x 3) ^ 2 = (y 3) ^ 2 := by simpa [converseFourSets] using hsq 3
  have h0 : (x 0) ^ 2 + (x 3) ^ 2 = (y 0) ^ 2 + (y 3) ^ 2 := by
    simpa [converseFourSets, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3)] using hsq 0
  have h1 : (x 1) ^ 2 + (x 3) ^ 2 = (y 1) ^ 2 + (y 3) ^ 2 := by
    simpa [converseFourSets, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)] using hsq 1
  have h2 : (x 2) ^ 2 + (x 3) ^ 2 = (y 2) ^ 2 + (y 3) ^ 2 := by
    simpa [converseFourSets, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] using hsq 2
  have hnorm_sq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]; linarith
  exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).mp hnorm_sq

/-- `converseFourSubspaces` with unit weights is a `(1, 4)`-fusion frame in `ℝ⁴`. -/
theorem isFusionFrame_converseFourSubspaces :
    IsFusionFrame converseFourSubspaces (fun _ ↦ 1) 1 4 := by
  refine isFusionFrame_iff.mpr ⟨one_pos, by norm_num, fun _ ↦ one_pos, fun x ↦ ?_⟩
  have hsum_val : ∑ i : Fin 4, ‖(converseFourSubspaces i).starProjection x‖ ^ 2 =
      (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + 4 * (x 3) ^ 2 := by
    rw [Fin.sum_univ_four]; simp only [norm_sq_converseFourSubspaces]; dsimp [converseFourSets]
    rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.sum_singleton]; ring
  have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
  refine ⟨(hasSum_fintype _).summable, ?_, ?_⟩ <;>
    (rw [tsum_fintype]; simp only [one_pow, one_mul, hsum_val])
  · linarith [sq_nonneg (x 3)]
  · linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- `converseFourSets` fails signed-incidence balance for every `S, ε, K > 0`. -/
theorem not_exists_signed_incidence_converseFourSubspaces :
    ¬ ∃ (S : Finset (Fin 4)) (ε : Fin 4 → ℝ) (K : ℕ),
      0 < K ∧ (∀ i ∈ S, ε i = 1 ∨ ε i = -1) ∧
      ∀ j : Fin 4, (∑ i ∈ S with j ∈ converseFourSets i, ε i) = K := by
  rintro ⟨S, ε, K, hK, hε, hsum⟩
  have hmem : ∀ j : Fin 4, j ≠ 3 → ∀ i : Fin 4, j ∈ converseFourSets i ↔ i = j := by
    intro j hj i; fin_cases j <;> fin_cases i <;> simp_all [converseFourSets]
  have hs : ∀ j : Fin 4, j ≠ 3 → j ∈ S ∧ ε j = K := fun j hj ↦ by
    have h1 := hsum j; simp only [Finset.sum_filter, hmem j hj] at h1
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    by_cases hjs : j ∈ S
    · exact ⟨hjs, by simpa [Finset.sum_ite_eq', hjs] using h1⟩
    · exfalso; simp [Finset.sum_ite_eq', hjs] at h1; linarith
  have h0s := (hs 0 (by decide)).1; have h1s := (hs 1 (by decide)).1
  have h2s := (hs 2 (by decide)).1
  have hK1 : (K : ℝ) = 1 := by rcases hε 0 h0s with h | h <;> linarith [(hs 0 (by decide)).2]
  have h3 : ∑ i ∈ S, ε i = K := by
    simpa [show ∀ i : Fin 4, (3 : Fin 4) ∈ converseFourSets i by decide] using hsum 3
  by_cases h3s : (3 : Fin 4) ∈ S
  · have hS : S = Finset.univ := by ext i; fin_cases i <;> simp [h0s, h1s, h2s, h3s]
    rw [hS, Fin.sum_univ_four, (hs 0 (by decide)).2, (hs 1 (by decide)).2,
      (hs 2 (by decide)).2, hK1] at h3; rcases hε 3 h3s with h | h <;> linarith
  · have hS : S = {0, 1, 2} := by ext i; fin_cases i <;> simp [h0s, h1s, h2s, h3s]
    rw [hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      (hs 0 (by decide)).2, (hs 1 (by decide)).2, (hs 2 (by decide)).2, hK1] at h3; linarith

end SignedIncidenceSubspaces

end Papers.arxiv_2107_09606
