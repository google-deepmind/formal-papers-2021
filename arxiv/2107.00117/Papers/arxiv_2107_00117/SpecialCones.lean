module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_00117.Scalarization

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Convexity with Respect to Subspaces, Half-Spaces, and Polyhedral Cones

This module formalizes Sections 3.2 and 3.3 (lines 792–875) of
`arXiv:2107.00117v1` under standard Lean axioms:

1. **Subspace convexity** (Section 3.2, Lemma 20 and Proposition 21):
   orthogonal-complement duality `polarCone U = dualCone U = Uᗮ`, scalarization characterization
   via `{0}`-convexity along `Uᗮ` and along any basis of `Uᗮ`, and additive decomposition `G + H`
   into an affine map `G : affineSpan ℝ D → E₂` and a `U`-valued map `H : affineSpan ℝ D → U`.
2. **Half-space and polyhedral cones** (Section 3.3, Proposition 22 and Corollary 23):
   `halfSpaceCone`, ray characterization of its dual cone, and scalarization characterizations of
   $H$- and $P$-convexity and sufficient conditions for $H$- and $P$-closedness.

## Main declarations

- Subspace convexity: `polarCone_submodule_eq_orthogonal`, `dualCone_submodule_eq_orthogonal`,
  `isCone_submodule`, `isKConvex_submodule_iff_forall_orthogonal`,
  `isKConvex_submodule_iff_forall_basis`, `isKConvex_submodule_iff_exists_affine_add`.
- Half-space and polyhedral cones: `halfSpaceCone`, `isCone_halfSpaceCone`,
  `isClosed_halfSpaceCone`, `convex_halfSpaceCone`, `halfSpaceCone_ne_univ`,
  `dualCone_halfSpaceCone_eq`, `isKConvex_halfSpaceCone_iff`,
  `isKClosed_halfSpaceCone_of_lowerSemicontinuous`, `isKConvex_iInter_halfSpaceCone_iff`,
  `isKClosed_iInter_halfSpaceCone_of_lowerSemicontinuous`.

## Source correspondence

- Lemma 20 and Proposition 21 (Section 3.2, lines 792–836 of
  `arXiv:2107.00117v1`).
- Proposition 22 and Corollary 23 (Section 3.3, lines 839–875 of `arXiv:2107.00117v1`).

## Formalization Notes

None in this module.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2107_00117

/-! ### Convexity with respect to a subspace (Section 3.2) -/

section SubspaceConvexity
variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The polar cone of a linear subspace `U` equals its orthogonal complement `Uᗮ`. -/
@[simp]
theorem polarCone_submodule_eq_orthogonal (U : Submodule ℝ E₂) :
    polarCone (U : Set E₂) = (Uᗮ : Set E₂) := by
  ext v
  simp only [mem_polarCone_iff, SetLike.mem_coe, Submodule.mem_orthogonal]
  refine ⟨fun h u hu ↦ le_antisymm (h u hu) ?_, fun h u hu ↦ (h u hu).le⟩
  have hneg := h (-u) (U.neg_mem hu)
  rwa [inner_neg_left, neg_nonpos] at hneg

/-- The dual cone of a linear subspace `U` equals its orthogonal complement `Uᗮ`. -/
@[simp]
theorem dualCone_submodule_eq_orthogonal (U : Submodule ℝ E₂) :
    dualCone (U : Set E₂) = (Uᗮ : Set E₂) := by
  ext v
  rw [mem_dualCone_iff]
  simp only [SetLike.mem_coe, Submodule.mem_orthogonal]
  refine ⟨fun h u hu ↦ le_antisymm ?_ (h u hu), fun h u hu ↦ (h u hu).ge⟩
  have hneg := h (-u) (U.neg_mem hu)
  rwa [inner_neg_left, Left.nonneg_neg_iff] at hneg

/-- Every submodule of a real vector space is a cone. -/
theorem isCone_submodule (U : Submodule ℝ E₂) : IsCone (U : Set E₂) :=
  isCone_iff.mpr ⟨⟨0, U.zero_mem⟩, fun _ hx _ _ ↦ U.smul_mem _ hx⟩

omit [AddCommGroup E₁] [Module ℝ E₁] in
private lemma kEpigraph_extendFromDom_empty {G : Type*} [AddCommGroup G] (K : Set G)
    (g : (∅ : Set E₁) → G) : kEpigraph K (extendFromDom (∅ : Set E₁) g) = ∅ := by
  ext p
  rw [mem_kEpigraph_extendFromDom_iff]
  simp

variable [FiniteDimensional ℝ E₂]

/-- Lemma 20 (i ↔ ii): for a subspace `U ⊆ E₂` and a map
`F : D → E₂` on a convex set `D`, `F` is `U`-convex iff `x ↦ inner ℝ u (F x)` is `{0}`-convex on
`D` for every `u ∈ Uᗮ`. -/
theorem isKConvex_submodule_iff_forall_orthogonal {D : Set E₁} (hD : Convex ℝ D)
    (U : Submodule ℝ E₂) {F : D → E₂} :
    IsKConvex (U : Set E₂) (extendFromDom D F) ↔
      ∀ u ∈ Uᗮ, IsKConvex ({0} : Set ℝ) (extendFromDom D (fun x ↦ inner ℝ u (F x))) := by
  by_cases hne : D.Nonempty
  · rw [isKConvex_extendFromDom_iff hD hne (isCone_submodule U)]
    simp only [U.convex, true_and, isKConvex_extendFromDom_iff hD hne isCone_singleton_zero,
      convex_singleton (0 : ℝ), coneLE_iff, Set.mem_singleton_iff, sub_eq_zero]
    constructor
    · intro hF u hu x y α hα
      set z : D := ⟨α • (x : E₁) + (1 - α) • (y : E₁),
        hD x.2 y.2 hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)⟩
      have hmem : (α • F x + (1 - α) • F y) - F z ∈ U := hF x y α hα
      have horth := (Submodule.mem_orthogonal U u).mp hu _ hmem
      rw [real_inner_comm] at horth
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at horth
      change α * inner ℝ u (F x) + (1 - α) * inner ℝ u (F y) = inner ℝ u (F z)
      linarith
    · intro horth x y α hα
      set z : D := ⟨α • (x : E₁) + (1 - α) • (y : E₁),
        hD x.2 y.2 hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)⟩
      change (α • F x + (1 - α) • F y) - F z ∈ U
      rw [← U.orthogonal_orthogonal]
      refine (Submodule.mem_orthogonal Uᗮ _).mpr fun u hu ↦ ?_
      have heq : α * inner ℝ u (F x) + (1 - α) * inner ℝ u (F y) = inner ℝ u (F z) :=
        horth u hu x y α hα
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith
  · have hD_empty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst hD_empty
    simp only [isKConvex_iff, kEpigraph_extendFromDom_empty, convex_empty, implies_true]

/-- Lemma 20 (i ↔ iii): given any basis `b` of `Uᗮ`, `F` is
`U`-convex on convex `D` iff `x ↦ inner ℝ (b i) (F x)` is `{0}`-convex on `D` for every `i`. -/
theorem isKConvex_submodule_iff_forall_basis {D : Set E₁} (hD : Convex ℝ D)
    (U : Submodule ℝ E₂) {ι : Type*} (b : Module.Basis ι ℝ Uᗮ) {F : D → E₂} :
    IsKConvex (U : Set E₂) (extendFromDom D F) ↔
      ∀ i : ι, IsKConvex ({0} : Set ℝ) (extendFromDom D (fun x ↦ inner ℝ (b i : E₂) (F x))) := by
  classical
  have : Finite ι := Module.Finite.finite_basis b
  cases nonempty_fintype ι
  rw [isKConvex_submodule_iff_forall_orthogonal hD U]
  refine ⟨fun h i ↦ h (b i) (b i).2, fun hb u hu ↦ ?_⟩
  by_cases hne : D.Nonempty
  · rw [isKConvex_extendFromDom_iff hD hne isCone_singleton_zero]
    refine ⟨convex_singleton 0, fun x y α hα ↦ ?_⟩
    rw [coneLE_iff, Set.mem_singleton_iff, sub_eq_zero]
    set z : D := ⟨α • (x : E₁) + (1 - α) • (y : E₁),
      hD x.2 y.2 hα.1.le (sub_nonneg.mpr hα.2.le) (add_sub_cancel α 1)⟩
    have hu_sum : (⟨u, hu⟩ : Uᗮ) = ∑ i, b.repr ⟨u, hu⟩ i • b i :=
      (b.sum_repr ⟨u, hu⟩).symm
    have hu_coe : u = ∑ i, b.repr ⟨u, hu⟩ i • (b i : E₂) := by
      calc u = ((⟨u, hu⟩ : Uᗮ) : E₂) := rfl
        _ = ((∑ i, b.repr ⟨u, hu⟩ i • b i : Uᗮ) : E₂) := congrArg Subtype.val hu_sum
        _ = ∑ i, b.repr ⟨u, hu⟩ i • (b i : E₂) := map_sum Uᗮ.subtype _ _
    have hbi : ∀ i : ι, inner ℝ (b i : E₂) (F z) =
        α * inner ℝ (b i : E₂) (F x) + (1 - α) * inner ℝ (b i : E₂) (F y) :=
      fun i ↦ by
        have hsec := ((isKConvex_extendFromDom_iff hD hne isCone_singleton_zero).mp (hb i)).2
          x y α hα
        rw [coneLE_iff, Set.mem_singleton_iff, sub_eq_zero] at hsec
        simpa [smul_eq_mul, z] using hsec.symm
    change α * inner ℝ u (F x) + (1 - α) * inner ℝ u (F y) = inner ℝ u (F z)
    rw [hu_coe, sum_inner, sum_inner, sum_inner, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    symm
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hbi i]
    ring
  · have hD_empty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst hD_empty
    rw [isKConvex_iff, kEpigraph_extendFromDom_empty]
    exact convex_empty

/-- Proposition 21 (Section 3.2, lines 818–836): for a subspace `U ⊆ E₂` and convex `D ⊆ E₁`,
`F : D → E₂` is `U`-convex iff `F` is the restriction to `D` of `G + H` for an affine map
`G : affineSpan ℝ D → E₂` and a map `H : affineSpan ℝ D → U`. -/
theorem isKConvex_submodule_iff_exists_affine_add {D : Set E₁} (hD : Convex ℝ D)
    (U : Submodule ℝ E₂) {F : D → E₂} :
    IsKConvex (U : Set E₂) (extendFromDom D F) ↔
      ∃ (G : affineSpan ℝ D → E₂) (H : affineSpan ℝ D → U),
        IsAffineOn (affineSpan ℝ D) G ∧
          ∀ x : D, F x = G ⟨x.1, subset_affineSpan ℝ D x.2⟩ +
            (H ⟨x.1, subset_affineSpan ℝ D x.2⟩ : E₂) := by
  classical
  constructor
  · intro hF
    by_cases hne : D.Nonempty
    · let H : affineSpan ℝ D → U := fun z ↦
        if hz : (z : E₁) ∈ D then U.orthogonalProjectionOnto (F ⟨z.1, hz⟩) else 0
      let e := stdOrthonormalBasis ℝ Uᗮ
      have horth := (isKConvex_submodule_iff_forall_orthogonal hD U).mp hF
      have hex_f : ∀ i, ∃ f : affineSpan ℝ D → ℝ, IsAffineOn (affineSpan ℝ D) f ∧
          ∀ x : D, inner ℝ (e i : E₂) (F x) = f ⟨x.1, subset_affineSpan ℝ D x.2⟩ := fun i ↦
        (isKConvex_zero_extendFromDom_iff hD hne).mp (horth (e i) (e i).2)
      choose f hf_aff hf_eq using hex_f
      let G : affineSpan ℝ D → E₂ := fun z ↦ ∑ i, f i z • (e i : E₂)
      have hG_aff : IsAffineOn (affineSpan ℝ D) G := by
        rw [isAffineOn_iff_combo]
        intro z₁ z₂ t ht
        dsimp only [G]
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(isAffineOn_iff_combo.mp (hf_aff i)) z₁ z₂ t ht, add_smul, smul_smul, smul_smul,
          smul_eq_mul, smul_eq_mul]
      refine ⟨G, H, hG_aff, fun x ↦ ?_⟩
      have hHx : (H ⟨x.1, subset_affineSpan ℝ D x.2⟩ : E₂) = U.starProjection (F x) := by
        have hif : H ⟨x.1, subset_affineSpan ℝ D x.2⟩ = U.orthogonalProjectionOnto (F x) :=
          dite_eq_left x.2
        rw [hif]; rfl
      have hproj_orth : F x - U.starProjection (F x) ∈ Uᗮ :=
        U.sub_starProjection_mem_orthogonal (F x)
      have hrepr : (⟨F x - U.starProjection (F x), hproj_orth⟩ : Uᗮ) =
          ∑ i, inner ℝ (e i) ⟨F x - U.starProjection (F x), hproj_orth⟩ • e i :=
        (e.sum_repr' ⟨F x - U.starProjection (F x), hproj_orth⟩).symm
      have hrepr_coe : F x - U.starProjection (F x) =
          ∑ i, inner ℝ (e i : E₂) (F x - U.starProjection (F x)) • (e i : E₂) := by
        simpa using congrArg Subtype.val hrepr
      have hGx : G ⟨x.1, subset_affineSpan ℝ D x.2⟩ = F x - U.starProjection (F x) := by
        rw [hrepr_coe]
        dsimp only [G]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmem_U : U.starProjection (F x) ∈ U := (U.orthogonalProjectionOnto (F x)).2
        have hzero : inner ℝ (e i : E₂) (U.starProjection (F x)) = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal U (e i : E₂)).mp (e i).2 _ hmem_U
        rw [inner_sub_right, hzero, sub_zero, hf_eq i x]
      rw [hHx, hGx, sub_add_cancel]
    · have hD_empty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst hD_empty
      refine ⟨fun _ ↦ 0, fun _ ↦ 0, ?_, fun x ↦ False.elim x.2⟩
      rw [isAffineOn_iff_combo]
      intro _ _ _ _
      simp
  · rintro ⟨G, H, hG_aff, hFGH⟩
    rw [isKConvex_submodule_iff_forall_orthogonal hD U]
    intro u hu
    by_cases hne : D.Nonempty
    · rw [isKConvex_zero_extendFromDom_iff hD hne]
      refine ⟨fun z ↦ inner ℝ u (G z), ?_, fun x ↦ ?_⟩
      · rw [isAffineOn_iff_combo]
        intro z₁ z₂ t ht
        rw [(isAffineOn_iff_combo.mp hG_aff) z₁ z₂ t ht, inner_add_right, real_inner_smul_right,
          real_inner_smul_right]
        rfl
      · set z₀ : affineSpan ℝ D := ⟨x.1, subset_affineSpan ℝ D x.2⟩
        have horth_H : inner ℝ u (H z₀ : E₂) = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal U u).mp hu _ (H z₀).2
        change inner ℝ u (F x) = inner ℝ u (G z₀)
        rw [hFGH x, inner_add_right, horth_H, add_zero]
    · have hD_empty : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst hD_empty
      rw [isKConvex_iff, kEpigraph_extendFromDom_empty]
      exact convex_empty

end SubspaceConvexity

/-! ### Convexity with respect to half-spaces and polyhedral cones (Section 3.3) -/

section HalfSpaceAndPolyhedral
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The homogeneous closed *half-space cone* $H_w = \{x \in E_2 \mid \langle w, x \rangle \ge 0\}$
associated to `w : E₂`. -/
def halfSpaceCone (w : E₂) : Set E₂ := {x | 0 ≤ inner ℝ w x}

lemma halfSpaceCone_def (w : E₂) : halfSpaceCone w = {x | 0 ≤ inner ℝ w x} := by rfl

@[simp, grind =]
lemma mem_halfSpaceCone_iff {w x : E₂} : x ∈ halfSpaceCone w ↔ 0 ≤ inner ℝ w x := by rfl

/-- `halfSpaceCone w` is a cone. -/
theorem isCone_halfSpaceCone (w : E₂) : IsCone (halfSpaceCone w) :=
  isCone_iff.mpr ⟨⟨0, by simp⟩, fun x hx t ht ↦ by
    rw [mem_halfSpaceCone_iff, real_inner_smul_right]
    exact mul_nonneg ht hx⟩

/-- `halfSpaceCone w` is closed. -/
theorem isClosed_halfSpaceCone (w : E₂) : IsClosed (halfSpaceCone w) :=
  isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- `halfSpaceCone w` is convex. -/
theorem convex_halfSpaceCone (w : E₂) : Convex ℝ (halfSpaceCone w) := fun x hx y hy a b ha hb _ ↦ by
  rw [mem_halfSpaceCone_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- For `w ≠ 0`, `halfSpaceCone w` is a proper subset of `E₂`. -/
theorem halfSpaceCone_ne_univ {w : E₂} (hw : w ≠ 0) : halfSpaceCone w ≠ Set.univ := by
  intro hEq
  have hmem : -w ∈ halfSpaceCone w := hEq ▸ Set.mem_univ (-w)
  rw [mem_halfSpaceCone_iff, inner_neg_right, Left.nonneg_neg_iff, real_inner_self_nonpos] at hmem
  exact hw hmem

/-- In a complete real inner product space, the dual cone of `halfSpaceCone w` equals the ray
`{u | ∃ t ≥ 0, u = t • w}`. -/
theorem dualCone_halfSpaceCone_eq [CompleteSpace E₂] (w : E₂) :
    dualCone (halfSpaceCone w) = {u : E₂ | ∃ t : ℝ, 0 ≤ t ∧ u = t • w} := by
  set R : Set E₂ := {u : E₂ | ∃ t : ℝ, 0 ≤ t ∧ u = t • w}
  have hR_cone : IsCone R := isCone_iff.mpr ⟨⟨0, 0, le_rfl, (zero_smul ℝ w).symm⟩,
    fun _ ⟨s, hs, hx⟩ t ht ↦ ⟨t * s, mul_nonneg ht hs, by rw [hx, mul_smul]⟩⟩
  have hR_conv : Convex ℝ R := fun _ ⟨s₁, hs₁, hx₁⟩ _ ⟨s₂, hs₂, hx₂⟩ a b ha hb _ ↦
    ⟨a * s₁ + b * s₂, add_nonneg (mul_nonneg ha hs₁) (mul_nonneg hb hs₂),
      by rw [hx₁, hx₂]; module⟩
  have hR_cl : IsClosed R := by
    by_cases hw : w = 0
    · subst hw
      have h0 : R = {0} := by
        ext u
        simp only [R, Set.mem_ofPred_eq, smul_zero, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨0, le_rfl, h⟩⟩
      rw [h0]; exact isClosed_singleton
    · have hEq : R = {u : E₂ | 0 ≤ inner ℝ w u} ∩
          {u : E₂ | u = (inner ℝ w u / ‖w‖ ^ 2) • w} := by
        ext u
        simp only [R, Set.mem_ofPred_eq, Set.mem_inter_iff]
        refine ⟨fun ⟨t, ht, hu⟩ ↦ ?_, fun ⟨hinn, hu⟩ ↦
          ⟨inner ℝ w u / ‖w‖ ^ 2, div_nonneg hinn (sq_nonneg _), hu⟩⟩
        subst hu
        have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        exact ⟨mul_nonneg ht hw_pos.le, by rw [mul_div_cancel_right₀ t hw_pos.ne']⟩
      rw [hEq]
      exact (isClosed_le continuous_const (continuous_const.inner continuous_id)).inter
        (isClosed_eq continuous_id
          (((continuous_const.inner continuous_id).div_const (‖w‖ ^ 2)).smul continuous_const))
  have hdual_R : dualCone R = halfSpaceCone w := by
    ext x
    simp only [mem_dualCone_iff, R, Set.mem_ofPred_eq, forall_exists_index, and_imp,
      mem_halfSpaceCone_iff]
    refine ⟨fun h ↦ by simpa using h w 1 zero_le_one (one_smul ℝ w).symm,
      fun hx u t ht hu ↦ ?_⟩
    rw [hu, real_inner_smul_left]
    exact mul_nonneg ht hx
  rw [← hdual_R, dualCone_dualCone_eq_self hR_cone hR_cl hR_conv]

/-- Proposition 22a: for any `w : E₂` and map `F : E₁ → WithTop E₂`, `F` is
`(halfSpaceCone w)`-convex iff `scalarize w F` is convex. -/
theorem isKConvex_halfSpaceCone_iff [CompleteSpace E₂] [AddCommGroup E₁] [Module ℝ E₁]
    (w : E₂) {F : E₁ → WithTop E₂} :
    IsKConvex (halfSpaceCone w) F ↔ IsConvexFun (scalarize w F) := by
  rw [isKConvex_iff_forall_dualCone (isCone_halfSpaceCone w) (isClosed_halfSpaceCone w)
      (convex_halfSpaceCone w), dualCone_halfSpaceCone_eq]
  refine ⟨fun h ↦ h w ⟨1, zero_le_one, (one_smul ℝ w).symm⟩, fun hw_conv u ⟨t, ht, hu⟩ ↦ ?_⟩
  subst hu
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [zero_smul, scalarize_zero, isConvexFun_iff, epigraph_def,
      VariationalAnalysis.convex_epigraph_charIndicator_iff]
    have hdom := ((isConvexFun_iff_secant (scalarize_ne_bot w F)).mp hw_conv).1
    rwa [effDom_scalarize] at hdom
  · exact isConvexFun_scalarize_smul_pos ht_pos hw_conv

/-- Proposition 22b: for `w ≠ 0`, if `scalarize w F` is lower semicontinuous,
then `F` is `(halfSpaceCone w)`-closed. -/
theorem isKClosed_halfSpaceCone_of_lowerSemicontinuous [CompleteSpace E₂] [TopologicalSpace E₁]
    {w : E₂} (hw : w ≠ 0) {F : E₁ → WithTop E₂} (hlsc : LowerSemicontinuous (scalarize w F)) :
    IsKClosed (halfSpaceCone w) F := by
  refine isKClosed_of_lowerSemicontinuous_scalarize (isCone_halfSpaceCone w)
    (isClosed_halfSpaceCone w) (convex_halfSpaceCone w) (halfSpaceCone_ne_univ hw) ?_
  rintro u ⟨hu_dual, hu_ne⟩
  rw [Set.mem_singleton_iff] at hu_ne
  rw [dualCone_halfSpaceCone_eq] at hu_dual
  obtain ⟨t, ht, rfl⟩ := hu_dual
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h0 ↦ hu_ne (by rw [← h0, zero_smul])
  rw [← isClosedFun_iff_lowerSemicontinuous] at hlsc ⊢
  let g : E₁ × ℝ → E₁ × ℝ := fun p ↦ (p.1, p.2 / t)
  have hg_cont : Continuous g := continuous_fst.prodMk (continuous_snd.div_const t)
  have hpre : epigraph (scalarize (t • w) F) = g ⁻¹' epigraph (scalarize w F) := by
    ext ⟨x, r⟩
    simp only [mem_epigraph_iff, Set.mem_preimage, g]
    rw [scalarize_smul_pos ht_pos]
    cases hFx : scalarize w F x with
    | top => simp [EReal.coe_mul_top_of_pos ht_pos]
    | bot => exact absurd hFx (scalarize_ne_bot w F x)
    | coe s =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_div_iff₀' ht_pos]
  rw [isClosedFun_iff] at hlsc ⊢
  rw [hpre]
  exact hlsc.preimage hg_cont

/-- Corollary 23a (Section 3.3, lines 869–872): for a nonempty family `w : ι → E₂` of vectors and
`P = ⋂ i, halfSpaceCone (w i)`, `F` is `P`-convex iff `scalarize (w i) F` is convex for every
`i`. -/
theorem isKConvex_iInter_halfSpaceCone_iff [CompleteSpace E₂] [AddCommGroup E₁] [Module ℝ E₁]
    {ι : Sort*} [Nonempty ι] (w : ι → E₂) {F : E₁ → WithTop E₂} :
    IsKConvex (⋂ i, halfSpaceCone (w i)) F ↔ ∀ i, IsConvexFun (scalarize (w i) F) := by
  rw [isKConvex_iInter_iff (fun i ↦ isCone_halfSpaceCone (w i))
    (fun i ↦ convex_halfSpaceCone (w i))]
  exact forall_congr' fun i ↦ isKConvex_halfSpaceCone_iff (w i)

/-- Corollary 23b (Section 3.3, lines 869–874): for a nonempty family `w : ι → E₂` of nonzero
vectors and `P = ⋂ i, halfSpaceCone (w i)`, if `scalarize (w i) F` is lower semicontinuous for every
`i`, then `F` is `P`-closed. -/
theorem isKClosed_iInter_halfSpaceCone_of_lowerSemicontinuous [CompleteSpace E₂]
    [TopologicalSpace E₁] {ι : Sort*} [Nonempty ι] {w : ι → E₂} (hw : ∀ i, w i ≠ 0)
    {F : E₁ → WithTop E₂} (hlsc : ∀ i, LowerSemicontinuous (scalarize (w i) F)) :
    IsKClosed (⋂ i, halfSpaceCone (w i)) F :=
  isKClosed_iInter fun i ↦ isKClosed_halfSpaceCone_of_lowerSemicontinuous (hw i) (hlsc i)

end HalfSpaceAndPolyhedral

end Papers.arxiv_2107_00117

end
