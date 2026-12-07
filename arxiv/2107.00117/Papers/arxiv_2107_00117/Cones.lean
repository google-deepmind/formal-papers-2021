module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

import Mathlib.Analysis.Convex.Combination
import PaperLib.Optimization.Conic.FinitelyGenerated
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Convex Sets, Cones, Pre-Cones, Pointed Cones, and Cone Orderings

This module formalizes the affine-geometric and cone-theoretic preliminaries from Section 2 and
Section 3.5 of `arXiv:2107.00117v1` under standard Lean axioms:

1. **Affine hull, parallel subspace, relative interior, and affine balls**: signed convex-difference
   representation of the affine hull of a convex set, translation representation of its parallel
   subspace, closure and relative-interior identities in finite dimension, and inclusion of an
   affine Euclidean ball of radius $r / n$ inside a translated cross-polytope of radius $r$.
2. **Cones, pre-cones, pointed cones, conical hulls, and cone preorders**: `IsPreCone`, `IsCone`,
   `IsPointedCone`, `coneHull`, `coneLE`, antisymmetry for pointed cones, finite-dimensional
   closedness of finitely generated conical hulls, pre-cone preservation by `intrinsicInterior`,
   and $\mathrm{cl}\, K + \mathrm{ri}\, K \subseteq \mathrm{ri}\, K$.

## Main declarations

- Affine geometry and relative interior: `affineSpan_eq_sub_combo`, `direction_affineSpan_eq_sub`,
  `affineSpan_closure_eq`, `closure_intrinsicInterior_eq_closure`,
  `intrinsicInterior_closure_eq_intrinsicInterior`, `closedBall_inter_affine_subset_convexHull`,
  `ball_inter_affine_subset_convexHull`.
- Cones, conical hulls, and cone orderings: `IsPreCone`, `isPreCone_def`, `isPreCone_iff`,
  `IsPreCone.nonempty`, `IsPreCone.smul_mem`, `IsCone`, `isCone_def`, `isCone_iff`,
  `IsCone.nonempty`, `IsCone.smul_mem`, `IsCone.zero_mem`, `IsCone.isPreCone`, `IsCone.neg`,
  `IsCone.closure`, `IsCone.add_mem`, `IsCone.add_eq_right_of_subset`, `IsCone.toPointedCone`,
  `IsCone.coe_toPointedCone`, `IsCone.mem_toPointedCone_iff`, `IsCone.toProperCone`,
  `IsCone.coe_toProperCone`, `IsCone.mem_toProperCone_iff`, `IsPointedCone`, `isPointedCone_def`,
  `isPointedCone_iff`, `IsPointedCone.isCone`, `IsPointedCone.eq_zero_of_mem_of_neg_mem`,
  `coneHull`, `coneHull_def`, `subset_coneHull`, `coneHull_mono`, `zero_mem_coneHull`,
  `isCone_coneHull`, `convex_coneHull`, `coneHull_le_iff`, `coneLE`, `coneLE_def`, `coneLE_iff`,
  `coneLE_refl`, `coneLE_trans`, `eq_iff_coneLE_and_coneLE`, `isClosed_coneHull_of_finite`,
  `isPreCone_intrinsicInterior_of_isCone`, `closure_add_intrinsicInterior_subset`.

## Source correspondence

- Section 2 (lines 338–468 of `arXiv:2107.00117v1`):
  - Lemma 1: `affineSpan_eq_sub_combo`,
    `direction_affineSpan_eq_sub`, `affineSpan_closure_eq`, `closure_intrinsicInterior_eq_closure`,
    `intrinsicInterior_closure_eq_intrinsicInterior`.
  - Lemma 5: `IsPreCone`, `IsCone`, `coneHull`,
    `isClosed_coneHull_of_finite`, `isPreCone_intrinsicInterior_of_isCone`,
    `closure_add_intrinsicInterior_subset`.
  - Cone ordering display (line 438) and Lemma 7: `coneLE`, `IsPointedCone`,
    `eq_iff_coneLE_and_coneLE`.
- Lemma 28 (Section 3.5, lines 1006–1030 of `arXiv:2107.00117v1`):
  `closedBall_inter_affine_subset_convexHull`, `ball_inter_affine_subset_convexHull`.

## Formalization Notes

None in this module (see `PolarityHorizon.lean` and `README.md#formalization-notes` for Section 2
horizon and dual-order
notes).
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2107_00117

/-! ### Affine hull, parallel subspace, relative interior, and affine balls -/

section AffineModule
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The affine span of a convex set `C` consists of all differences `α • x - β • y` with
`x, y ∈ C`, `0 ≤ α`, `0 ≤ β`, and `α - β = 1`. -/
theorem affineSpan_eq_sub_combo {C : Set E} (hC : Convex ℝ C) :
    (affineSpan ℝ C : Set E) =
      {z | ∃ α β : ℝ, ∃ x ∈ C, ∃ y ∈ C, 0 ≤ α ∧ 0 ≤ β ∧ α - β = 1 ∧ z = α • x - β • y} := by
  classical
  ext z
  constructor
  · intro hz
    have hz' : z ∈ affineSpan ℝ (Set.range (Subtype.val : C → E)) := by
      rw [Subtype.range_coe]
      exact SetLike.mem_coe.mp hz
    obtain ⟨s, w, hw1, rfl⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ E).mp hz'
    rw [Finset.affineCombination_eq_linear_combination s Subtype.val w hw1]
    let sp := s.filter fun p : C ↦ 0 ≤ w p
    let sn := s.filter fun p : C ↦ ¬ 0 ≤ w p
    let α : ℝ := ∑ p ∈ sp, w p
    let β : ℝ := ∑ p ∈ sn, -w p
    have hα_nonneg : 0 ≤ α := Finset.sum_nonneg fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hβ_nonneg : 0 ≤ β := Finset.sum_nonneg fun p hp ↦ by
      linarith [(Finset.mem_filter.mp hp).2]
    have hαβ : α - β = 1 := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun p : C ↦ 0 ≤ w p) w).symm
      dsimp only [α, β, sp, sn]
      rw [Finset.sum_neg_distrib, sub_neg_eq_add, ← hsplit, hw1]
    have hα_pos : 0 < α := by linarith
    let x : E := ∑ p ∈ sp, (w p / α) • (p : E)
    have hxC : x ∈ C := hC.sum_mem
      (fun p hp ↦ div_nonneg (Finset.mem_filter.mp hp).2 hα_pos.le)
      (by rw [← Finset.sum_div]; exact div_self hα_pos.ne')
      (fun p _ ↦ p.2)
    have hαx : α • x = ∑ p ∈ sp, w p • (p : E) := by
      dsimp only [x]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hα_pos.ne']
    have hsum_eq : ∑ p ∈ s, w p • (p : E) =
        (∑ p ∈ sp, w p • (p : E)) - ∑ p ∈ sn, (-w p) • (p : E) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun p : C ↦ 0 ≤ w p)
        (fun p ↦ w p • (p : E))).symm
      rw [hsplit]
      simp only [sp, sn, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]
    rcases hβ_nonneg.eq_or_lt with hβ0 | hβ_pos
    · have hsn0 : ∀ p ∈ sn, -w p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦ by
          linarith [(Finset.mem_filter.mp hp).2]).mp hβ0.symm
      have hsn_sum : ∑ p ∈ sn, (-w p) • (p : E) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by rw [hsn0 p hp, zero_smul]
      refine ⟨α, 0, x, hxC, x, hxC, hα_nonneg, le_rfl, by linarith, ?_⟩
      simp only [hsum_eq, hsn_sum, sub_zero, zero_smul, hαx]
    · let y : E := ∑ p ∈ sn, (-w p / β) • (p : E)
      have hyC : y ∈ C := hC.sum_mem
        (fun p hp ↦ div_nonneg (by linarith [(Finset.mem_filter.mp hp).2]) hβ_pos.le)
        (by rw [← Finset.sum_div]; exact div_self hβ_pos.ne')
        (fun p _ ↦ p.2)
      have hβy : β • y = ∑ p ∈ sn, (-w p) • (p : E) := by
        dsimp only [y]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hβ_pos.ne']
      refine ⟨α, β, x, hxC, y, hyC, hα_nonneg, hβ_nonneg, hαβ, ?_⟩
      simp only [hsum_eq, hαx, hβy]
  · rintro ⟨α, β, x, hx, y, hy, -, -, hαβ, rfl⟩
    have hline : α • x - β • y = AffineMap.lineMap y x α := by
      rw [AffineMap.lineMap_apply_module]
      have hβ : -β = 1 - α := by linarith
      rw [sub_eq_add_neg, ← neg_smul, hβ, add_comm]
    rw [hline]
    exact AffineMap.lineMap_mem α (subset_affineSpan ℝ C hy) (subset_affineSpan ℝ C hx)

/-- For any basepoint `x₀ ∈ C`, the direction of `affineSpan ℝ C` is the translate
`(· - x₀) '' affineSpan ℝ C`. -/
theorem direction_affineSpan_eq_sub {C : Set E} {x₀ : E} (hx₀ : x₀ ∈ C) :
    ((affineSpan ℝ C).direction : Set E) = (fun x ↦ x - x₀) '' (affineSpan ℝ C : Set E) := by
  have hx₀A : x₀ ∈ affineSpan ℝ C := subset_affineSpan ℝ C hx₀
  ext v
  simp only [SetLike.mem_coe, Set.mem_image]
  refine ⟨fun hv ↦ ⟨v + x₀, ?_, add_sub_cancel_right v x₀⟩, ?_⟩
  · simpa only [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hv hx₀A
  · rintro ⟨x, hx, rfl⟩
    simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hx₀A

end AffineModule

section RelativeInteriorFiniteDim
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, taking the topological closure preserves the affine
span of any subset. -/
@[simp]
theorem affineSpan_closure_eq (C : Set E) :
    affineSpan ℝ (closure C) = affineSpan ℝ C := by
  rw [← intrinsicClosure_eq_closure ℝ C, affineSpan_intrinsicClosure]

/-- For a convex set `C` in a finite-dimensional real normed space, the closure of the relative
interior of `C` equals the closure of `C`. -/
theorem closure_intrinsicInterior_eq_closure {C : Set E} (hC : Convex ℝ C) :
    closure (intrinsicInterior ℝ C) = closure C := by
  refine (closure_mono intrinsicInterior_subset).antisymm ?_
  by_cases hne : C.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne.intrinsicInterior hC
    intro y hy
    have hy' : y ∈ intrinsicClosure ℝ C := by rwa [intrinsicClosure_eq_closure]
    let seq : ℕ → E := fun k ↦
      (1 / ((k : ℝ) + 2)) • x₀ + (1 - 1 / ((k : ℝ) + 2)) • y
    have hmem : ∀ k, seq k ∈ intrinsicInterior ℝ C := fun k ↦ by
      have ht_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
      have ht_lt : 1 / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      exact hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx₀ hy'
        ⟨1 / ((k : ℝ) + 2), 1 - 1 / ((k : ℝ) + 2), ht_pos, sub_pos.mpr ht_lt, add_sub_cancel _ _,
          rfl⟩
    have ht0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim : Tendsto seq atTop (𝓝 y) := by
      have hlim' : Tendsto seq atTop (𝓝 ((0 : ℝ) • x₀ + (1 - 0 : ℝ) • y)) :=
        (ht0.smul_const x₀).add ((tendsto_const_nhds.sub ht0).smul_const y)
      simpa using hlim'
    exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hmem)
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- For a convex set `C` in a finite-dimensional real normed space, the relative interior of
`closure C` equals the relative interior of `C`. -/
theorem intrinsicInterior_closure_eq_intrinsicInterior {C : Set E} (hC : Convex ℝ C) :
    intrinsicInterior ℝ (closure C) = intrinsicInterior ℝ C := by
  refine Set.Subset.antisymm ?_
    (TauCeti.intrinsicInterior_mono_of_affineSpan_eq subset_closure (affineSpan_closure_eq C).symm)
  intro x hx
  have hne : C.Nonempty := closure_nonempty_iff.mp ⟨x, intrinsicInterior_subset hx⟩
  obtain ⟨x₀, hx₀⟩ := hne.intrinsicInterior hC
  have hv : x - x₀ ∈ (affineSpan ℝ (closure C)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hx)
      (subset_closure (intrinsicInterior_subset hx₀))
  obtain ⟨ε, hε, hε_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  replace hε_pos : 0 < ε := Set.mem_Ioi.mp hε_pos
  have hy : x + ε • (x - x₀) ∈ intrinsicClosure ℝ C := by rwa [intrinsicClosure_eq_closure]
  refine hC.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx₀ hy
    ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity, by field_simp; ring, ?_⟩
  match_scalars <;> field_simp; ring

end RelativeInteriorFiniteDim

section AffineBall
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `e : Fin n → E` (`0 < n`) is orthonormal and the direction of an affine subspace `A` is
spanned by `Set.range e`, then around any `x ∈ A` the affine closed ball of radius `r / n` (`r > 0`)
is contained in the convex hull of `{x ± r • e i | i}`. -/
theorem closedBall_inter_affine_subset_convexHull {n : ℕ} (hn : 0 < n) {e : Fin n → E}
    (he : Orthonormal ℝ e) {A : AffineSubspace ℝ E}
    (hA : A.direction = Submodule.span ℝ (Set.range e)) {r : ℝ} (hr : 0 < r) {x : E} (hx : x ∈ A) :
    Metric.closedBall x (r / n) ∩ (A : Set E) ⊆
      convexHull ℝ {y | ∃ i : Fin n, y = x + r • e i ∨ y = x - r • e i} := by
  classical
  rintro y ⟨hy_ball, hyA⟩
  have hyx_dir : y - x ∈ Submodule.span ℝ (Set.range e) := by
    rw [← hA]
    simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hyA hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hyx_dir
  have hnorm : ‖y - x‖ ≤ r / n := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy_ball
  have hci : ∀ i : Fin n, |c i| ≤ r / n := fun i ↦ by
    have hinner : inner ℝ (e i) (y - x) = c i := by
      rw [← hc, he.inner_right_fintype]
    rw [← hinner]
    calc
      |inner ℝ (e i) (y - x)| ≤ ‖e i‖ * ‖y - x‖ := abs_real_inner_le_norm (e i) (y - x)
      _ = ‖y - x‖ := by rw [he.1 i, one_mul]
      _ ≤ r / n := hnorm
  let s : ℝ := ∑ i : Fin n, |c i| / r
  have hs_le : s ≤ 1 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    calc
      s ≤ ∑ _i : Fin n, (r / n) / r :=
        Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right (hci i) hr.le
      _ = (n : ℝ) * ((r / n) / r) := by simp
      _ = 1 := by field_simp
  let S : Set E := {z | ∃ i : Fin n, z = x + r • e i ∨ z = x - r • e i}
  let i₀ : Fin n := ⟨0, hn⟩
  let w : Fin 2 ⊕ Fin n → ℝ :=
    Sum.elim (fun _ ↦ (1 - s) / 2) (fun i ↦ |c i| / r)
  let pts : Fin 2 ⊕ Fin n → E :=
    Sum.elim (fun k ↦ if k = 0 then x + r • e i₀ else x - r • e i₀)
      (fun i ↦ if 0 ≤ c i then x + r • e i else x - r • e i)
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin 2 ⊕ Fin n)), 0 ≤ w j := by
    rintro (k | i) _
    · dsimp only [w, Sum.elim_inl]; linarith
    · dsimp only [w, Sum.elim_inr]; exact div_nonneg (abs_nonneg _) hr.le
  have hw1 : ∑ j : Fin 2 ⊕ Fin n, w j = 1 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    dsimp only [w, Sum.elim_inl, Sum.elim_inr]
    change (1 - s) / 2 + (1 - s) / 2 + s = 1
    ring
  have hpts : ∀ j ∈ (Finset.univ : Finset (Fin 2 ⊕ Fin n)), pts j ∈ convexHull ℝ S := by
    rintro (k | i) _
    · apply subset_convexHull ℝ S
      dsimp only [pts, Sum.elim_inl]
      split_ifs with hk
      · exact ⟨i₀, .inl rfl⟩
      · exact ⟨i₀, .inr rfl⟩
    · apply subset_convexHull ℝ S
      dsimp only [pts, Sum.elim_inr]
      split_ifs with hci0
      · exact ⟨i, .inl rfl⟩
      · exact ⟨i, .inr rfl⟩
  have hsum : ∑ j : Fin 2 ⊕ Fin n, w j • pts j = y := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    dsimp only [w, pts, Sum.elim_inl, Sum.elim_inr]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    have hleft : ((1 - s) / 2) • (x + r • e i₀) + ((1 - s) / 2) • (x - r • e i₀) =
        (1 - s) • x := by module
    have hright : ∀ i : Fin n,
        (|c i| / r) • (if 0 ≤ c i then x + r • e i else x - r • e i) =
          (|c i| / r) • x + c i • e i := fun i ↦ by
      split_ifs with hci0
      · rw [abs_of_nonneg hci0, smul_add, smul_smul, div_mul_cancel₀ _ hr.ne']
      · rw [abs_of_neg (lt_of_not_ge hci0), smul_sub, smul_smul,
          div_mul_cancel₀ _ hr.ne', neg_smul, sub_neg_eq_add, ← abs_of_neg (lt_of_not_ge hci0)]
    simp_rw [hleft, hright, Finset.sum_add_distrib, ← Finset.sum_smul]
    change (1 - s) • x + (s • x + ∑ i : Fin n, c i • e i) = y
    rw [hc, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, add_sub_cancel]
  rw [← hsum]
  exact (convex_convexHull ℝ S).sum_mem hw0 hw1 hpts

/-- Open-ball corollary of `closedBall_inter_affine_subset_convexHull`: around any `x ∈ A`, the
affine open ball of radius `r / n` is contained in the convex hull of `{x ± r • e i | i}`. -/
theorem ball_inter_affine_subset_convexHull {n : ℕ} (hn : 0 < n) {e : Fin n → E}
    (he : Orthonormal ℝ e) {A : AffineSubspace ℝ E}
    (hA : A.direction = Submodule.span ℝ (Set.range e)) {r : ℝ} (hr : 0 < r) {x : E} (hx : x ∈ A) :
    Metric.ball x (r / n) ∩ (A : Set E) ⊆
      convexHull ℝ {y | ∃ i : Fin n, y = x + r • e i ∨ y = x - r • e i} :=
  (Set.inter_subset_inter_left _ Metric.ball_subset_closedBall).trans
    (closedBall_inter_affine_subset_convexHull hn he hA hr hx)

end AffineBall

/-! ### Cones, pre-cones, pointed cones, conical hulls, and cone orderings -/

section ConeOrderAddGroup
variable {E : Type*} [AddCommGroup E]

/-- Cone preorder `x ≤_K y` (written $y \ge_K x$ in the source), defined by `y - x ∈ K`. -/
def coneLE (K : Set E) (x y : E) : Prop := y - x ∈ K

/-- Definitional equality for `coneLE`. -/
lemma coneLE_def (K : Set E) (x y : E) : coneLE K x y = (y - x ∈ K) := by rfl

@[simp, grind =]
lemma coneLE_iff {K : Set E} {x y : E} : coneLE K x y ↔ y - x ∈ K := by rfl

end ConeOrderAddGroup

section ConesModule
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `K` of a real module is a *pre-cone* if it is nonempty and closed under strictly
positive scalar multiplication. -/
def IsPreCone (K : Set E) : Prop :=
  K.Nonempty ∧ ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K

/-- Definitional equality for `IsPreCone`. -/
lemma isPreCone_def (K : Set E) :
    IsPreCone K = (K.Nonempty ∧ ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K) := by rfl

@[simp, grind =]
lemma isPreCone_iff {K : Set E} :
    IsPreCone K ↔ K.Nonempty ∧ ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 < t → t • x ∈ K := by rfl

/-- A pre-cone is nonempty. -/
theorem IsPreCone.nonempty {K : Set E} (hK : IsPreCone K) : K.Nonempty := hK.1

/-- Positive scalar multiples stay inside a pre-cone. -/
theorem IsPreCone.smul_mem {K : Set E} (hK : IsPreCone K) {x : E} (hx : x ∈ K) {t : ℝ}
    (ht : 0 < t) : t • x ∈ K := hK.2 hx ht

/-- A subset `K` of a real module is a *cone* if it is nonempty and closed under nonnegative scalar
multiplication. -/
def IsCone (K : Set E) : Prop :=
  K.Nonempty ∧ ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 ≤ t → t • x ∈ K

/-- Definitional equality for `IsCone`. -/
lemma isCone_def (K : Set E) :
    IsCone K = (K.Nonempty ∧ ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 ≤ t → t • x ∈ K) := by rfl

@[simp, grind =]
lemma isCone_iff {K : Set E} :
    IsCone K ↔ K.Nonempty ∧ ∀ ⦃x : E⦄, x ∈ K → ∀ ⦃t : ℝ⦄, 0 ≤ t → t • x ∈ K := by rfl

/-- A cone is nonempty. -/
theorem IsCone.nonempty {K : Set E} (hK : IsCone K) : K.Nonempty := hK.1

/-- Nonnegative scalar multiples stay inside a cone. -/
theorem IsCone.smul_mem {K : Set E} (hK : IsCone K) {x : E} (hx : x ∈ K) {t : ℝ}
    (ht : 0 ≤ t) : t • x ∈ K := hK.2 hx ht

/-- Every cone contains `0`. -/
theorem IsCone.zero_mem {K : Set E} (hK : IsCone K) : (0 : E) ∈ K := by
  obtain ⟨x, hx⟩ := hK.1
  simpa using hK.2 hx le_rfl

/-- Every cone is a pre-cone. -/
theorem IsCone.isPreCone {K : Set E} (hK : IsCone K) : IsPreCone K :=
  ⟨hK.1, fun _ hx _ ht ↦ hK.2 hx ht.le⟩

/-- Negating a cone produces a cone. -/
theorem IsCone.neg {K : Set E} (hK : IsCone K) : IsCone (-K) :=
  ⟨hK.1.neg, fun x hx t ht ↦ Set.mem_neg.mpr <| by
    rw [← smul_neg]
    exact hK.2 (Set.mem_neg.mp hx) ht⟩

/-- A convex cone is closed under addition. -/
theorem IsCone.add_mem {K : Set E} (hK : IsCone K) (hconv : Convex ℝ K) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) : x + y ∈ K := by
  have h2x : (2 : ℝ) • x ∈ K := hK.smul_mem hx zero_le_two
  have h2y : (2 : ℝ) • y ∈ K := hK.smul_mem hy zero_le_two
  have hmid : (1 / 2 : ℝ) • ((2 : ℝ) • x) + (1 / 2 : ℝ) • ((2 : ℝ) • y) ∈ K :=
    hconv h2x h2y (by positivity) (by positivity) (by norm_num)
  simpa [smul_smul] using hmid

/-- If `K₁ ⊆ K₂` for a cone `K₁` and a convex cone `K₂`, then `K₁ + K₂ = K₂`. -/
theorem IsCone.add_eq_right_of_subset {K₁ K₂ : Set E} (hK₁ : IsCone K₁) (hK₂ : IsCone K₂)
    (hconv₂ : Convex ℝ K₂) (hsub : K₁ ⊆ K₂) : K₁ + K₂ = K₂ := by
  refine Set.Subset.antisymm ?_ fun y hy ↦ ⟨0, hK₁.zero_mem, y, hy, zero_add y⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact hK₂.add_mem hconv₂ (hsub hx) hy

/-- Bundles a convex cone `K : Set E` as a `PointedCone ℝ E`. -/
def IsCone.toPointedCone {K : Set E} (hK : IsCone K) (hconv : Convex ℝ K) : PointedCone ℝ E where
  carrier := K
  zero_mem' := hK.zero_mem
  add_mem' ha hb := hK.add_mem hconv ha hb
  smul_mem' c _ ha := hK.smul_mem ha c.2

@[simp]
lemma IsCone.coe_toPointedCone {K : Set E} (hK : IsCone K) (hconv : Convex ℝ K) :
    (hK.toPointedCone hconv : Set E) = K := by rfl

@[simp, grind =]
lemma IsCone.mem_toPointedCone_iff {K : Set E} {hK : IsCone K} {hconv : Convex ℝ K} {x : E} :
    x ∈ hK.toPointedCone hconv ↔ x ∈ K := by rfl

/-- A cone `K` is *pointed* if `K ∩ -K = {0}`. -/
def IsPointedCone (K : Set E) : Prop :=
  IsCone K ∧ K ∩ -K = {0}

/-- Definitional equality for `IsPointedCone`. -/
lemma isPointedCone_def (K : Set E) : IsPointedCone K = (IsCone K ∧ K ∩ -K = {0}) := by rfl

@[simp, grind =]
lemma isPointedCone_iff {K : Set E} : IsPointedCone K ↔ IsCone K ∧ K ∩ -K = {0} := by rfl

/-- Every pointed cone is a cone. -/
theorem IsPointedCone.isCone {K : Set E} (hK : IsPointedCone K) : IsCone K := hK.1

/-- In a pointed cone `K`, if both `x ∈ K` and `-x ∈ K`, then `x = 0`. -/
theorem IsPointedCone.eq_zero_of_mem_of_neg_mem {K : Set E} (hK : IsPointedCone K) {x : E}
    (hx : x ∈ K) (hnx : -x ∈ K) : x = 0 := by
  have hmem : x ∈ K ∩ -K := ⟨hx, Set.mem_neg.mpr hnx⟩
  rwa [hK.2, Set.mem_singleton_iff] at hmem

/-- The convex conical hull `cone S` of `S ⊆ E`, realized as `(PointedCone.hull ℝ S : Set E)`. -/
def coneHull (S : Set E) : Set E := (PointedCone.hull ℝ S : Set E)

/-- Definitional equality for `coneHull`. -/
lemma coneHull_def (S : Set E) : coneHull S = (PointedCone.hull ℝ S : Set E) := by rfl

/-- Every subset is contained in its convex conical hull. -/
theorem subset_coneHull (S : Set E) : S ⊆ coneHull S := PointedCone.subset_hull

/-- Monotonicity of `coneHull` under set inclusion. -/
theorem coneHull_mono {S₁ S₂ : Set E} (h : S₁ ⊆ S₂) : coneHull S₁ ⊆ coneHull S₂ :=
  Submodule.span_mono h

/-- `0` always belongs to `coneHull S`. -/
@[simp]
theorem zero_mem_coneHull (S : Set E) : (0 : E) ∈ coneHull S := (PointedCone.hull ℝ S).zero_mem

/-- `coneHull S` is a cone. -/
theorem isCone_coneHull (S : Set E) : IsCone (coneHull S) :=
  ⟨⟨0, zero_mem_coneHull S⟩, fun _ hx _ ht ↦ PointedCone.smul_mem (PointedCone.hull ℝ S) ht hx⟩

/-- `coneHull S` is convex. -/
theorem convex_coneHull (S : Set E) : Convex ℝ (coneHull S) := (PointedCone.hull ℝ S).convex

/-- Universal property of `coneHull`: for any convex cone `K`, `coneHull S ⊆ K` iff `S ⊆ K`. -/
theorem coneHull_le_iff {S K : Set E} (hK : IsCone K) (hconv : Convex ℝ K) :
    coneHull S ⊆ K ↔ S ⊆ K :=
  Submodule.span_le (p := hK.toPointedCone hconv)

/-- Reflexivity of `coneLE` for any cone `K`. -/
theorem coneLE_refl {K : Set E} (hK : IsCone K) (x : E) : coneLE K x x := by
  rw [coneLE_iff, sub_self]
  exact hK.zero_mem

/-- Transitivity of `coneLE` for any convex cone `K`. -/
theorem coneLE_trans {K : Set E} (hK : IsCone K) (hconv : Convex ℝ K) {x y z : E}
    (hxy : coneLE K x y) (hyz : coneLE K y z) : coneLE K x z := by
  rw [coneLE_iff] at hxy hyz ⊢
  rw [show z - x = (z - y) + (y - x) by abel]
  exact hK.add_mem hconv hyz hxy

/-- Antisymmetry characterization of the ordering induced by a pointed cone `K`:
`x = y ↔ coneLE K y x ∧ coneLE K x y`. -/
theorem eq_iff_coneLE_and_coneLE {K : Set E} (hK : IsPointedCone K) {x y : E} :
    x = y ↔ coneLE K y x ∧ coneLE K x y := by
  refine ⟨?_, fun ⟨hyx, hxy⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨coneLE_refl hK.isCone x, coneLE_refl hK.isCone x⟩
  · rw [coneLE_iff] at hyx hxy
    have hsub : x - y = 0 :=
      hK.eq_zero_of_mem_of_neg_mem hyx (by simpa only [neg_sub] using hxy)
    exact sub_eq_zero.mp hsub

end ConesModule

section ConesTopology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bundles a closed convex cone `K : Set E` as a `ProperCone ℝ E`. -/
def IsCone.toProperCone {K : Set E} (hK : IsCone K) (hcl : IsClosed K) (hconv : Convex ℝ K) :
    ProperCone ℝ E where
  toSubmodule := hK.toPointedCone hconv
  isClosed' := hcl

@[simp]
lemma IsCone.coe_toProperCone {K : Set E} (hK : IsCone K) (hcl : IsClosed K)
    (hconv : Convex ℝ K) : (hK.toProperCone hcl hconv : Set E) = K := by rfl

@[simp, grind =]
lemma IsCone.mem_toProperCone_iff {K : Set E} {hK : IsCone K} {hcl : IsClosed K}
    {hconv : Convex ℝ K} {x : E} : x ∈ hK.toProperCone hcl hconv ↔ x ∈ K := by rfl

/-- The topological closure of a cone is a cone. -/
theorem IsCone.closure {K : Set E} (hK : IsCone K) : IsCone (closure K) := by
  refine ⟨hK.1.closure, fun x hx t ht ↦ ?_⟩
  have hcont : Continuous (fun z : E ↦ t • z) := continuous_const_smul t
  exact hcont.closure_preimage_subset K (closure_mono (fun z hz ↦ hK.smul_mem hz ht) hx)

end ConesTopology

section ConesFiniteDim
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, the convex conical hull of a finite set is closed. -/
theorem isClosed_coneHull_of_finite {S : Set E} (hS : S.Finite) : IsClosed (coneHull S) := by
  rw [coneHull_def]
  exact PointedCone.isClosed_of_fg (Submodule.fg_span hS)

/-- In a finite-dimensional real normed space, the relative interior of a convex cone is a
pre-cone. -/
theorem isPreCone_intrinsicInterior_of_isCone {K : Set E} (hK : IsCone K) (hconv : Convex ℝ K) :
    IsPreCone (intrinsicInterior ℝ K) := by
  refine ⟨hK.nonempty.intrinsicInterior hconv, fun x hx t ht ↦ ?_⟩
  let φ : E ≃ᵃ[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E t ht.ne').toAffineEquiv
  have hφ_apply : ∀ z : E, φ z = t • z := fun _ ↦ by simp [φ]
  have hφK : φ '' K = K := by
    ext z
    simp only [Set.mem_image, hφ_apply]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hK.smul_mem hy ht.le,
      fun hz ↦ ⟨t⁻¹ • z, hK.smul_mem hz (inv_pos.mpr ht).le, smul_inv_smul₀ ht.ne' z⟩⟩
  have himg := φ.intrinsicInterior_image K
  rw [hφK] at himg
  rw [himg]
  exact ⟨x, hx, hφ_apply x⟩

/-- For a convex cone `K` in a finite-dimensional real normed space,
`closure K + intrinsicInterior ℝ K ⊆ intrinsicInterior ℝ K`. -/
theorem closure_add_intrinsicInterior_subset {K : Set E} (hK : IsCone K) (hconv : Convex ℝ K) :
    closure K + intrinsicInterior ℝ K ⊆ intrinsicInterior ℝ K := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have h2x : (2 : ℝ) • x ∈ intrinsicClosure ℝ K := by
    rw [intrinsicClosure_eq_closure]
    exact hK.closure.smul_mem hx zero_le_two
  have h2y : (2 : ℝ) • y ∈ intrinsicInterior ℝ K :=
    (isPreCone_intrinsicInterior_of_isCone hK hconv).smul_mem hy zero_lt_two
  exact hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior h2y h2x
    ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, by module⟩

end ConesFiniteDim

end Papers.arxiv_2107_00117

end
