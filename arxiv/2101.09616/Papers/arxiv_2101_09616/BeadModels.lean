module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay B. Harish, Vijay Nandurdikar, Shubham
   Deshpande, Stephanie Andress, "Mathematics of stable tensegrity structures",
   arXiv:2101.09616, https://arxiv.org/abs/2101.09616, DOI: https://doi.org/10.46298/jtcam.7337.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Bead-Based Cable and Elastic Frameworks

This module formalizes Section 3 (*Bead-based models*, including Subsection 3.1 *Rubber vs. cables*)
of Harish, Nandurdikar, Deshpande, and Andress, *Mathematics of stable tensegrity structures*
(`arXiv:2101.09616v4`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_09616.BeadCableFramework`, `beadFeasibleSet`, `beadLinearCone`,
  `BeadCableFramework.IsTautAt`: Euclidean bead-and-cable geometry in `EuclideanSpace ℝ (Fin d)`,
  its closed convex feasible set of nonlinear cable-length bounds, its linearized first-order
  constraint cone, and global trapping theorems
  (`beadFeasibleSet_eq_singleton_of_beadLinearCone_eq_zero` and
  `beadFeasibleSet_eq_singleton_of_nonneg_tension_balance`).
* `Papers.arxiv_2101_09616.exists_ne_zero_mem_beadLinearCone_of_le_dim`,
  `infinite_beadFeasibleSet_of_pos_cableLen`, `two_collinear_cables_tight_with_perp_soft_mode`:
  first-order looseness when `N ≤ d` (covering `N = 1` in `ℝ^2` and `N = 3` in `ℝ^3`), infinite
  feasible set of a positive-length single cable, and the perpendicular first-order soft mode of
  two taut collinear planar cables.
* `Papers.arxiv_2101_09616.existsUnique_planar_force_decomp`,
  `planar_three_cable_neg_coeffs_iff_pos_tension`, `planar_cable_ray_scaling_invariance`,
  `planar_three_cable_neg_coeffs_iff_strict_barycentric`,
  `planar_three_cable_neg_coeffs_iff_beadLinearCone_eq_zero`,
  `two_le_finrank_planar_four_cable_equilibria`, `planar_four_cable_tighten_makes_slack`:
  unique negative force-balance scalars `a₀, a₁ < 0` for three planar cables, invariance under
  anchor rescaling along cable rays, and failure of uniqueness plus tightening-induced slackness
  for four planar cables.
* `Papers.arxiv_2101_09616.four_cables_in_3d_trapping`, `euclideanPlane`, `planeProj`,
  `mem_plane_cable_constraint_iff_disk`, `plane_three_cables_trapping`,
  `section3PlaneExampleFramework`, `section3PlaneExampleFramework_traps_origin`,
  `section3_plane_example_iff`, `sphericalStickSurface`, `sphericalTangentSpace`,
  `spherical_stick_linearized_trapping`, `spherical_stick_nonlinear_trapping`:
  four-cable 3D trapping, plane-confined three-cable reduction to 2D disks centered at nearest
  plane points, verification that the concrete `Z = 0` three-cable system traps `(0, 0, 0)`
  uniquely, and spherical-stick tangent-plane and nonlinear trapping.
* `Papers.arxiv_2101_09616.ElasticBeadFramework`, `stretchedSet`, `elasticEnergy`,
  `strictConvexOn_elasticEnergy`, `exists_isMinOn_univ_elasticEnergy`,
  `elasticEnergy_strict_min_on_convex_stretched`, `hasFDerivAt_elasticEnergy`,
  `elasticRestoringForce_eq_zero_of_isLocalMin`, `hookeanEquilibrium`,
  `hookeanEquilibrium_lipschitz_anchor`, `hookeanEquilibrium_perturbation_bound`:
  strict convexity of stretched-rubber cable energy, global minimizer existence and uniqueness,
  Fréchet gradient equilibrium with strictly positive tensions, and Lipschitz structural stability.

## Source correspondence

* Section 3, opening analysis (`Section3/section3.tex`, L2–11, Fig. 1): single-bead systems in
  `ℝ^d`, tabletop `N = 1, 2, 3, 4` cable behavior.
* Section 3, three-string force balance (`Section3/section3.tex`, L12–24, Fig. 2, Eq. (20)):
  `(t₂ - b) = a₀ (t₀ - b) + a₁ (t₁ - b)` with unique `a₀, a₁ < 0`, ray-length invariance, and
  non-uniqueness for four planar cables.
* Section 3, 3D bead systems (`Section3/section3.tex`, L25–44, Fig. 3, Eq. (21)): four
  non-coplanar 3D cables, plane-confined three-cable disk reduction and concrete `(X, Y, Z)`
  benchmark, and bead on a spherical stick `‖b - Q‖ = R`.
* Subsection 3.1, *Rubber vs. cables* (`Section3/section3.tex`, L45–50): strict convexity of
  stretched elastic potential energy `E(P)`, unique minimum-energy equilibrium `P₀`, elastic and
  structural stability, and stretching requirement for positive cable tension.

## Formalization Notes

No mathematical errors occur in Section 3; four minor typographical slips in prose notation in
`Section3/section3.tex` (`arXiv:2101.09616v4`) are noted factually:
* Line 10 writes "the cable from `\overline{p_0 p_3}` goes slack" where `\overline{b p_3}` (the
  cable from the bead `b` to anchor `p_3`) is meant.
* Line 19 writes "considering the force vectors `t_1, t_2` and `t_3`" immediately before the
  displayed equation `(t_2 - b) = a_0 (t_0 - b) + a_1 (t_1 - b)` (and Figure 2 caption) indexed by
  `t_0, t_1, t_2`.
* Line 32 writes "centered at the nearest `T`-point to `p_i`" where `S`-point (on the constraining
  plane `S`) is meant, and writes "`t_0 = (-2, -1, 1)`, `t_1 = (1, 0, 2)` and `t_0 = (-1, 1, -1)`"
  where the third anchor in `(X + 1)^2 + (Y - 1)^2 + (Z + 1)^2 ≤ 3` is `t_2 = (-1, 1, -1)`.
-/

public section

open scoped RealInnerProductSpace
open Set Finset

namespace Papers.arxiv_2101_09616

/-! ### Part 1: Euclidean Bead-and-Cable Geometry and First-Order Trapping -/

/-- A single-bead rigid-cable framework in `d`-dimensional Euclidean space with `N` anchored cables
of prescribed maximum lengths. -/
@[ext]
structure BeadCableFramework (d N : ℕ) where
  /-- Fixed anchor positions in `EuclideanSpace ℝ (Fin d)`. -/
  anchor : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Upper bounds on Euclidean distances from the bead to each anchor. -/
  cableLen : Fin N → ℝ

/-- The nonlinear feasible region of bead positions satisfying all cable length bounds
`‖p - anchor j‖ ≤ cableLen j`. -/
def beadFeasibleSet {d N : ℕ} (M : BeadCableFramework d N) : Set (EuclideanSpace ℝ (Fin d)) :=
  {p | ∀ j, ‖p - M.anchor j‖ ≤ M.cableLen j}

/-- Unfolding equation for `beadFeasibleSet`. -/
theorem beadFeasibleSet_def {d N : ℕ} (M : BeadCableFramework d N) :
    beadFeasibleSet M = {p | ∀ j, ‖p - M.anchor j‖ ≤ M.cableLen j} := by rfl

/-- Membership characterization for `beadFeasibleSet`. -/
@[simp, grind =]
theorem mem_beadFeasibleSet_iff {d N : ℕ} {M : BeadCableFramework d N}
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ beadFeasibleSet M ↔ ∀ j, ‖p - M.anchor j‖ ≤ M.cableLen j := by rfl

/-- The nonlinear feasible set is the intersection of closed Euclidean balls around the anchors. -/
theorem beadFeasibleSet_eq_iInter_closedBall {d N : ℕ} (M : BeadCableFramework d N) :
    beadFeasibleSet M = ⋂ j, Metric.closedBall (M.anchor j) (M.cableLen j) := by
  ext p; simp [Metric.mem_closedBall, dist_eq_norm]

/-- The feasible set of a rigid-cable bead framework is convex. -/
theorem convex_beadFeasibleSet {d N : ℕ} (M : BeadCableFramework d N) :
    Convex ℝ (beadFeasibleSet M) := by
  rw [beadFeasibleSet_eq_iInter_closedBall]
  exact convex_iInter fun j => convex_closedBall (M.anchor j) (M.cableLen j)

/-- The feasible set of a rigid-cable bead framework is closed. -/
theorem isClosed_beadFeasibleSet {d N : ℕ} (M : BeadCableFramework d N) :
    IsClosed (beadFeasibleSet M) := by
  rw [beadFeasibleSet_eq_iInter_closedBall]
  exact isClosed_iInter fun _ => Metric.isClosed_closedBall

/-- When at least one cable is present, the feasible set is compact. -/
theorem isCompact_beadFeasibleSet {d N : ℕ} (hN : 0 < N) (M : BeadCableFramework d N) :
    IsCompact (beadFeasibleSet M) := by
  refine (isCompact_closedBall (M.anchor ⟨0, hN⟩) (M.cableLen ⟨0, hN⟩)).of_isClosed_subset
    (isClosed_beadFeasibleSet M) fun p hp => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]; exact (mem_beadFeasibleSet_iff.mp hp) ⟨0, hN⟩

/-- The first-order linearized cable constraint cone at bead position `b`, consisting of
infinitesimal displacements `v` that do not lengthen any cable to first order. -/
def beadLinearCone {d N : ℕ} (M : BeadCableFramework d N) (b : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ j, ⟪b - M.anchor j, v⟫ ≤ 0}

/-- Unfolding equation for `beadLinearCone`. -/
theorem beadLinearCone_def {d N : ℕ} (M : BeadCableFramework d N)
    (b : EuclideanSpace ℝ (Fin d)) :
    beadLinearCone M b = {v | ∀ j, ⟪b - M.anchor j, v⟫ ≤ 0} := by rfl

/-- Membership characterization for `beadLinearCone`. -/
@[simp, grind =]
theorem mem_beadLinearCone_iff {d N : ℕ} {M : BeadCableFramework d N}
    {b v : EuclideanSpace ℝ (Fin d)} :
    v ∈ beadLinearCone M b ↔ ∀ j, ⟪b - M.anchor j, v⟫ ≤ 0 := by rfl

/-- Zero belongs to every linearized cable constraint cone. -/
theorem zero_mem_beadLinearCone {d N : ℕ} (M : BeadCableFramework d N)
    (b : EuclideanSpace ℝ (Fin d)) : (0 : EuclideanSpace ℝ (Fin d)) ∈ beadLinearCone M b := by simp

/-- The linearized cable constraint cone is closed under nonnegative scalar multiplication. -/
theorem smul_mem_beadLinearCone {d N : ℕ} {M : BeadCableFramework d N}
    {b v : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : 0 ≤ c) (hv : v ∈ beadLinearCone M b) :
    c • v ∈ beadLinearCone M b := by
  intro j; rw [inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos hc (hv j)

/-- The linearized cable constraint cone is convex. -/
theorem convex_beadLinearCone {d N : ℕ} (M : BeadCableFramework d N)
    (b : EuclideanSpace ℝ (Fin d)) : Convex ℝ (beadLinearCone M b) := by
  intro u hu v hv s t hs ht _ j; rw [inner_add_right, inner_smul_right, inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (hu j))
    (mul_nonpos_of_nonneg_of_nonpos ht (hv j))

/-- Predicate asserting that every cable of `M` is taut at bead position `b`. -/
def BeadCableFramework.IsTautAt {d N : ℕ} (M : BeadCableFramework d N)
    (b : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j, ‖b - M.anchor j‖ = M.cableLen j

/-- Unfolding equivalence for `BeadCableFramework.IsTautAt`. -/
theorem BeadCableFramework.isTautAt_def {d N : ℕ} (M : BeadCableFramework d N)
    (b : EuclideanSpace ℝ (Fin d)) : M.IsTautAt b ↔ ∀ j, ‖b - M.anchor j‖ = M.cableLen j := by rfl

/-- Characterization of `BeadCableFramework.IsTautAt`. -/
@[simp, grind =]
theorem BeadCableFramework.isTautAt_iff {d N : ℕ} {M : BeadCableFramework d N}
    {b : EuclideanSpace ℝ (Fin d)} : M.IsTautAt b ↔ ∀ j, ‖b - M.anchor j‖ = M.cableLen j := by rfl

/-- A taut bead position belongs to the feasible set. -/
theorem BeadCableFramework.IsTautAt.mem_beadFeasibleSet {d N : ℕ} {M : BeadCableFramework d N}
    {b : EuclideanSpace ℝ (Fin d)} (hTaut : M.IsTautAt b) : b ∈ beadFeasibleSet M :=
  fun j => (BeadCableFramework.isTautAt_iff.mp hTaut j).le

/-- At a taut configuration, every cable length is nonnegative. -/
theorem BeadCableFramework.IsTautAt.cableLen_nonneg {d N : ℕ} {M : BeadCableFramework d N}
    {b : EuclideanSpace ℝ (Fin d)} (hTaut : M.IsTautAt b) (j : Fin N) : 0 ≤ M.cableLen j := by
  rw [← BeadCableFramework.isTautAt_iff.mp hTaut j]; exact norm_nonneg _

/-- Exact polarization identity decomposing the change in squared distance to an anchor `a`
into a quadratic displacement term and the first-order inner product term. -/
private theorem norm_sub_anchor_sq_eq {d : ℕ} (a b p : EuclideanSpace ℝ (Fin d)) :
    ‖p - a‖ ^ 2 - ‖b - a‖ ^ 2 = ‖p - b‖ ^ 2 + 2 * ⟪b - a, p - b⟫ := by
  rw [show p - a = (p - b) + (b - a) by abel, norm_add_sq_real, real_inner_comm]; ring

/-- When all cables are taut at `b`, every feasible bead position `p` satisfies the exact quadratic
strengthening `2 * ⟪b - anchor j, p - b⟫ ≤ -‖p - b‖ ^ 2` of the linearized inequality. -/
theorem two_mul_inner_le_neg_norm_sq_of_mem_beadFeasibleSet {d N : ℕ}
    {M : BeadCableFramework d N} {b p : EuclideanSpace ℝ (Fin d)}
    (hTaut : M.IsTautAt b) (hp : p ∈ beadFeasibleSet M) (j : Fin N) :
    2 * ⟪b - M.anchor j, p - b⟫ ≤ -‖p - b‖ ^ 2 := by
  have hlen : ‖p - M.anchor j‖ ≤ ‖b - M.anchor j‖ := by simpa [hTaut j] using hp j
  have hsq : ‖p - M.anchor j‖ ^ 2 ≤ ‖b - M.anchor j‖ ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg _)] using hlen)
  linarith [norm_sub_anchor_sq_eq (M.anchor j) b p]

/-- Every finite displacement from a taut configuration `b` to another feasible point `p` lies in
the first-order linearized constraint cone `beadLinearCone M b`. -/
theorem sub_mem_beadLinearCone_of_mem_beadFeasibleSet {d N : ℕ}
    {M : BeadCableFramework d N} {b p : EuclideanSpace ℝ (Fin d)}
    (hTaut : M.IsTautAt b) (hp : p ∈ beadFeasibleSet M) : p - b ∈ beadLinearCone M b := by
  intro j
  linarith [two_mul_inner_le_neg_norm_sq_of_mem_beadFeasibleSet hTaut hp j, sq_nonneg ‖p - b‖]

/-- If all cables are taut at `b` and the linearized constraint cone at `b` is `{0}`, then `b` is
the globally unique point of the nonlinear feasible set `beadFeasibleSet M`. -/
theorem beadFeasibleSet_eq_singleton_of_beadLinearCone_eq_zero {d N : ℕ}
    {M : BeadCableFramework d N} {b : EuclideanSpace ℝ (Fin d)}
    (hTaut : M.IsTautAt b) (hCone : beadLinearCone M b = {0}) :
    beadFeasibleSet M = {b} := by
  ext p; simp only [mem_singleton_iff]
  refine ⟨fun hp => ?_, fun hp => hp ▸ hTaut.mem_beadFeasibleSet⟩
  have hmem := sub_mem_beadLinearCone_of_mem_beadFeasibleSet hTaut hp
  rw [hCone, mem_singleton_iff] at hmem; exact sub_eq_zero.mp hmem

/-- Even when `beadLinearCone M b` is nontrivial (as for two collinear cables), any nonnegative
tension equilibrium `∑ j, w j • (b - anchor j) = 0` with at least one strictly positive tension
weight forces `beadFeasibleSet M = {b}` globally at second order. -/
theorem beadFeasibleSet_eq_singleton_of_nonneg_tension_balance {d N : ℕ}
    {M : BeadCableFramework d N} {b : EuclideanSpace ℝ (Fin d)} (hTaut : M.IsTautAt b)
    {w : Fin N → ℝ} (hw : ∀ j, 0 ≤ w j) (hpos : ∃ j, 0 < w j)
    (hbal : ∑ j, w j • (b - M.anchor j) = 0) :
    beadFeasibleSet M = {b} := by
  ext p; simp only [mem_singleton_iff]
  refine ⟨fun hp => ?_, fun hp => hp ▸ hTaut.mem_beadFeasibleSet⟩
  rcases hpos with ⟨j₀, hj₀⟩
  have hsum_pos : 0 < ∑ j, w j := sum_pos' (fun j _ => hw j) ⟨j₀, mem_univ j₀, hj₀⟩
  have hsum_le : ∑ j, w j * (2 * ⟪b - M.anchor j, p - b⟫) ≤ ∑ j, w j * (-‖p - b‖ ^ 2) :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (two_mul_inner_le_neg_norm_sq_of_mem_beadFeasibleSet hTaut hp j) (hw j)
  have hzero : ∑ j, w j * (2 * ⟪b - M.anchor j, p - b⟫) = 0 := by
    have h1 : ∑ j, w j * (2 * ⟪b - M.anchor j, p - b⟫) =
        2 * ⟪∑ j, w j • (b - M.anchor j), p - b⟫ := by
      rw [sum_inner, mul_sum]; refine sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, RCLike.conj_to_real]; ring
    simp [h1, hbal]
  rw [hzero, ← sum_mul] at hsum_le
  have hsq_le : (∑ i, w i) * ‖p - b‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : ‖p - b‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_le hsum_pos
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p - b)]))

/-- Positive-span trapping criterion: if strictly positive cable tensions balance at `b` and the
cable vectors `b - anchor j` span `EuclideanSpace ℝ (Fin d)`, then `beadLinearCone M b = {0}`. -/
theorem beadLinearCone_eq_zero_of_pos_tension_span {d N : ℕ}
    {M : BeadCableFramework d N} {b : EuclideanSpace ℝ (Fin d)}
    {w : Fin N → ℝ} (hw : ∀ j, 0 < w j) (hbal : ∑ j, w j • (b - M.anchor j) = 0)
    (hspan : Submodule.span ℝ (Set.range fun j => b - M.anchor j) = ⊤) :
    beadLinearCone M b = {0} := by
  ext v; simp only [mem_beadLinearCone_iff, mem_singleton_iff]
  refine ⟨fun hv => ?_, fun hv => by simp [hv]⟩
  have hnonpos : ∀ j ∈ (univ : Finset (Fin N)), w j * ⟪b - M.anchor j, v⟫ ≤ 0 := fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw j).le (hv j)
  have hsum_zero : ∑ j, w j * ⟪b - M.anchor j, v⟫ = 0 := by
    have h1 : ∑ j, w j * ⟪b - M.anchor j, v⟫ = ⟪∑ j, w j • (b - M.anchor j), v⟫ := by
      simp [sum_inner, inner_smul_left]
    simp [h1, hbal]
  have hall_zero : ∀ j, ⟪b - M.anchor j, v⟫ = 0 := fun j =>
    (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos hnonpos).mp hsum_zero j (mem_univ j))).resolve_left
      (hw j).ne'
  have horth : ∀ u ∈ Submodule.span ℝ (Set.range fun j => b - M.anchor j), ⟪u, v⟫ = 0 := by
    intro u hu; refine Submodule.span_induction ?_ (by simp) ?_ ?_ hu
    · rintro _ ⟨j, rfl⟩; exact hall_zero j
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
  exact inner_self_eq_zero.mp (horth v (hspan ▸ Submodule.mem_top))

/-- Dimension obstruction to first-order trapping: whenever `N ≤ d` in dimension `d ≥ 1`,
`N` cables can never trap a bead at first order (`beadLinearCone M b` contains a nonzero ray). -/
theorem exists_ne_zero_mem_beadLinearCone_of_le_dim {d N : ℕ} (hd : 1 ≤ d) (hNd : N ≤ d)
    (M : BeadCableFramework d N) (b : EuclideanSpace ℝ (Fin d)) :
    ∃ v : EuclideanSpace ℝ (Fin d), v ≠ 0 ∧ v ∈ beadLinearCone M b := by
  let u : Fin N → EuclideanSpace ℝ (Fin d) := fun j => b - M.anchor j
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range u)
  by_cases hS : S = ⊤
  · let G : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := fun c => ∑ j, c j • u j
        map_add' := fun x y => by simp [add_smul, sum_add_distrib]
        map_smul' := fun c x => by simp [mul_smul, smul_sum] }
    have hGrange : LinearMap.range G = ⊤ := by
      rw [eq_top_iff, ← hS, Submodule.span_le]; rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by simp [G, Pi.single_apply]⟩
    have hNeq : N = d := by
      have hle := LinearMap.finrank_range_le G
      rw [hGrange, finrank_top, finrank_euclideanSpace, Module.finrank_pi, Fintype.card_fin,
        Fintype.card_fin] at hle
      exact le_antisymm hNd hle
    let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin N → ℝ) :=
      { toFun := fun v j => ⟪u j, v⟫
        map_add' := fun x y => by ext j; simp [inner_add_right]
        map_smul' := fun c x => by ext j; simp [inner_smul_right] }
    have hInj : Function.Injective L := by
      intro x y hxy
      have hdiff : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have horth : ∀ w ∈ S, ⟪w, x - y⟫ = 0 := by
        intro w hw; refine Submodule.span_induction ?_ (by simp) ?_ ?_ hw
        · rintro _ ⟨j, rfl⟩; exact congr_fun hdiff j
        · intro a c _ _ ha hc; rw [inner_add_left, ha, hc, add_zero]
        · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (x - y) (hS ▸ Submodule.mem_top)))
    have hSurj : Function.Surjective L := by
      rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
      have hfr : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ (Fin N → ℝ) := by
        rw [LinearMap.finrank_range_of_inj hInj, finrank_euclideanSpace, Fintype.card_fin,
          Module.finrank_pi, Fintype.card_fin, hNeq]
      intro y; exact (Submodule.eq_top_of_finrank_eq hfr) ▸ Submodule.mem_top
    obtain ⟨v, hv⟩ := hSurj (fun _ => (-1 : ℝ))
    refine ⟨v, fun hv0 => ?_, fun j => ?_⟩
    · have h0 : L v ⟨0, hNeq.symm ▸ hd⟩ = 0 := by simp [hv0]
      linarith [congr_fun hv ⟨0, hNeq.symm ▸ hd⟩]
    · have hj : ⟪u j, v⟫ = -1 := congr_fun hv j; linarith
  · have horth_ne : Sᗮ ≠ ⊥ := fun hbot => hS ((Submodule.orthogonal_eq_bot_iff).mp hbot)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    refine ⟨v, hv_ne, fun j => ?_⟩
    exact ((Submodule.mem_orthogonal S v).mp hv_mem (u j) (Submodule.subset_span ⟨j, rfl⟩)).le

/-- With a single cable of positive length in dimension `d ≥ 1`, the bead lies loose: its feasible
set contains infinitely many positions. -/
theorem infinite_beadFeasibleSet_of_pos_cableLen {d : ℕ} (hd : 1 ≤ d)
    (M : BeadCableFramework d 1) (hc : 0 < M.cableLen 0) :
    (beadFeasibleSet M).Infinite := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun t => M.anchor 0 + (t * M.cableLen 0) • e₀
  have hg_inj : Set.InjOn g (Set.Icc 0 1) := by
    intro s _ t _ hst
    have hsub : ((s - t) * M.cableLen 0) • e₀ = 0 := by
      rw [sub_mul, sub_smul, add_left_cancel hst, sub_self]
    have hmul : (s - t) * M.cableLen 0 = 0 := by simpa [norm_smul, he₀] using congr_arg norm hsub
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hc.ne')
  have hg_sub : g '' Set.Icc 0 1 ⊆ beadFeasibleSet M := by
    rintro _ ⟨t, ⟨ht₀, ht₁⟩, rfl⟩; rw [mem_beadFeasibleSet_iff]; intro j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [add_sub_cancel_left, norm_smul, he₀, mul_one, Real.norm_of_nonneg (mul_nonneg ht₀ hc.le)]
    nlinarith
  exact ((Set.Icc_infinite zero_lt_one).image hg_inj).mono hg_sub

/-- Ninety-degree counterclockwise rotation `!₂[-v 1, v 0]` in the tabletop plane `ℝ^2`. -/
def perp2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-v 1, v 0]

/-- Unfolding equation for `perp2`. -/
theorem perp2_def (v : EuclideanSpace ℝ (Fin 2)) : perp2 v = !₂[-v 1, v 0] := by rfl

/-- `perp2 v` is orthogonal to `v`. -/
@[simp, grind =]
theorem inner_perp2_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, perp2 v⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [perp2]; ring

/-- `perp2` is an isometry of `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem norm_perp2 (v : EuclideanSpace ℝ (Fin 2)) : ‖perp2 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp [perp2, Fin.sum_univ_two]; ring

/-- `perp2` preserves nonzeroness. -/
theorem perp2_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : perp2 v ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_perp2]; exact norm_ne_zero_iff.mpr hv

/-- Two taut planar cables anchored at `p₀ ≠ p₁` with `b = (1 - t) • p₀ + t • p₁` (`0 < t < 1`)
hold the bead globally at `b` (`beadFeasibleSet M = {b}`), yet leave an entire perpendicular line
of first-order soft motions in `beadLinearCone M b`. -/
theorem two_collinear_cables_tight_with_perp_soft_mode
    (M : BeadCableFramework 2 2) (b : EuclideanSpace ℝ (Fin 2)) (hne : M.anchor 0 ≠ M.anchor 1)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (hb : b = (1 - t) • M.anchor 0 + t • M.anchor 1)
    (hTaut : M.IsTautAt b) :
    M.cableLen 0 + M.cableLen 1 = ‖M.anchor 1 - M.anchor 0‖ ∧
      beadFeasibleSet M = {b} ∧
      beadLinearCone M b = {v | ⟪M.anchor 1 - M.anchor 0, v⟫ = 0} ∧
      perp2 (M.anchor 1 - M.anchor 0) ≠ 0 ∧
      ∀ s : ℝ, s • perp2 (M.anchor 1 - M.anchor 0) ∈ beadLinearCone M b := by
  have hb0 : b - M.anchor 0 = t • (M.anchor 1 - M.anchor 0) := by rw [hb]; ext i; simp; ring
  have hb1 : b - M.anchor 1 = -(1 - t) • (M.anchor 1 - M.anchor 0) := by rw [hb]; ext i; simp; ring
  have h1mt : 0 < 1 - t := sub_pos.mpr ht₁
  refine ⟨?_, ?_, ?_, perp2_ne_zero (sub_ne_zero.mpr hne.symm), ?_⟩
  · rw [← BeadCableFramework.isTautAt_iff.mp hTaut 0, ← BeadCableFramework.isTautAt_iff.mp hTaut 1,
      hb0, hb1, neg_smul, norm_neg, norm_smul, norm_smul,
      Real.norm_of_nonneg ht₀.le, Real.norm_of_nonneg h1mt.le]; ring
  · refine beadFeasibleSet_eq_singleton_of_nonneg_tension_balance hTaut (w := ![1 - t, t])
      (fun j => by fin_cases j <;> simp [h1mt.le, ht₀.le]) ⟨0, h1mt⟩ ?_
    rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hb0, hb1]
    ext i; simp; ring
  · ext v
    rw [mem_beadLinearCone_iff, Set.mem_ofPred, Fin.forall_fin_two, hb0, hb1, neg_smul,
      inner_neg_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    exact ⟨fun ⟨h0, h1⟩ => by nlinarith, fun h => by simp [h]⟩
  · intro s; rw [mem_beadLinearCone_iff]; intro j
    fin_cases j <;> simp [hb0, hb1, inner_smul_left, inner_smul_right, inner_perp2_self]

/-! ### Part 2: Three Planar Strings Force Balance vs Four Planar Strings -/

/-- Linear map sending cable tension weights `w : Fin N → ℝ` to the net force
`∑ j, w j • (t j - b)` exerted at bead position `b`. -/
def tensionForceLinearMap (d N : ℕ) (t : Fin N → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) : (Fin N → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun w := ∑ j, w j • (t j - b)
  map_add' u v := by simp [add_smul, sum_add_distrib]
  map_smul' c u := by simp [mul_smul, smul_sum]

/-- Evaluation formula for `tensionForceLinearMap`. -/
@[simp, grind =]
theorem tensionForceLinearMap_apply {d N : ℕ} (t : Fin N → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (w : Fin N → ℝ) :
    tensionForceLinearMap d N t b w = ∑ j, w j • (t j - b) := by rfl

/-- Subspace of cable tension weights `w : Fin N → ℝ` whose force vectors `w j • (t j - b)` sum
to zero at bead position `b`. -/
def tensionEquilibriumSubspace (d N : ℕ) (t : Fin N → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) : Submodule ℝ (Fin N → ℝ) :=
  LinearMap.ker (tensionForceLinearMap d N t b)

/-- Unfolding equation for `tensionEquilibriumSubspace`. -/
theorem tensionEquilibriumSubspace_def (d N : ℕ) (t : Fin N → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    tensionEquilibriumSubspace d N t b = LinearMap.ker (tensionForceLinearMap d N t b) := by rfl

/-- Membership characterization for `tensionEquilibriumSubspace`. -/
@[simp, grind =]
theorem mem_tensionEquilibriumSubspace_iff {d N : ℕ} {t : Fin N → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d)} {w : Fin N → ℝ} :
    w ∈ tensionEquilibriumSubspace d N t b ↔ ∑ j, w j • (t j - b) = 0 := by
  rw [tensionEquilibriumSubspace_def, LinearMap.mem_ker, tensionForceLinearMap_apply]

/-- If two planar cable vectors `t₀ - b` and `t₁ - b` are linearly independent, any third vector
`t₂ - b` admits unique real scalars `(a₀, a₁)` with `t₂ - b = a₀ • (t₀ - b) + a₁ • (t₁ - b)`. -/
theorem existsUnique_planar_force_decomp (t : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin 2)) (hLI : LinearIndependent ℝ ![t 0 - b, t 1 - b]) :
    ∃! a : ℝ × ℝ, t 2 - b = a.1 • (t 0 - b) + a.2 • (t 1 - b) := by
  let B : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hLI (by simp [finrank_euclideanSpace])
  have hB0 : B 0 = t 0 - b := by simp [B]
  have hB1 : B 1 = t 1 - b := by simp [B]
  refine ⟨(B.repr (t 2 - b) 0, B.repr (t 2 - b) 1), ?_, ?_⟩
  · have hsum := (B.sum_repr (t 2 - b)).symm; rwa [Fin.sum_univ_two, hB0, hB1] at hsum
  · rintro ⟨a₀, a₁⟩ ha
    have hsum := (B.sum_repr (t 2 - b)).symm; rw [Fin.sum_univ_two, hB0, hB1] at hsum
    have hdiff : (a₀ - B.repr (t 2 - b) 0) • (t 0 - b) +
        (a₁ - B.repr (t 2 - b) 1) • (t 1 - b) = 0 := by
      ext i; have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v i) ha
      have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v i) hsum
      simp at h1 h2 ⊢; linarith
    have hlin := Fintype.linearIndependent_iff.mp hLI
      ![a₀ - B.repr (t 2 - b) 0, a₁ - B.repr (t 2 - b) 1] (by simpa [Fin.sum_univ_two] using hdiff)
    ext <;> [exact sub_eq_zero.mp (by simpa using hlin 0);
      exact sub_eq_zero.mp (by simpa using hlin 1)]

/-- For three planar cables with `t₀ - b` and `t₁ - b` linearly independent and
`t₂ - b = a₀ • (t₀ - b) + a₁ • (t₁ - b)`, every tension equilibrium `w` is uniquely determined up
to scale by `w 0 = -a₀ * w 2` and `w 1 = -a₁ * w 2`. -/
theorem planar_three_cable_tension_unique_up_to_scale
    {t : Fin 3 → EuclideanSpace ℝ (Fin 2)} {b : EuclideanSpace ℝ (Fin 2)}
    (hLI : LinearIndependent ℝ ![t 0 - b, t 1 - b])
    {a₀ a₁ : ℝ} (ha : t 2 - b = a₀ • (t 0 - b) + a₁ • (t 1 - b))
    {w : Fin 3 → ℝ} (hw : w ∈ tensionEquilibriumSubspace 2 3 t b) :
    w 0 = -a₀ * w 2 ∧ w 1 = -a₁ * w 2 := by
  rw [mem_tensionEquilibriumSubspace_iff, Fin.sum_univ_three, ha] at hw
  have hcomb : (w 0 + a₀ * w 2) • (t 0 - b) + (w 1 + a₁ * w 2) • (t 1 - b) = 0 := by
    ext i; have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v i) hw; simp at hi ⊢; linarith
  have hlin := Fintype.linearIndependent_iff.mp hLI ![w 0 + a₀ * w 2, w 1 + a₁ * w 2]
    (by simpa [Fin.sum_univ_two] using hcomb)
  exact ⟨by linarith [show w 0 + a₀ * w 2 = 0 by simpa using hlin 0],
    by linarith [show w 1 + a₁ * w 2 = 0 by simpa using hlin 1]⟩

/-- In the three-cable planar force decomposition `t₂ - b = a₀ • (t₀ - b) + a₁ • (t₁ - b)`, the
coefficients satisfy `a₀ < 0 ∧ a₁ < 0` if and only if there exist strictly positive cable tension
weights balancing at `b`. -/
theorem planar_three_cable_neg_coeffs_iff_pos_tension
    {t : Fin 3 → EuclideanSpace ℝ (Fin 2)} {b : EuclideanSpace ℝ (Fin 2)}
    (hLI : LinearIndependent ℝ ![t 0 - b, t 1 - b])
    {a₀ a₁ : ℝ} (ha : t 2 - b = a₀ • (t 0 - b) + a₁ • (t 1 - b)) :
    (a₀ < 0 ∧ a₁ < 0) ↔
      ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ w ∈ tensionEquilibriumSubspace 2 3 t b := by
  constructor
  · rintro ⟨ha₀, ha₁⟩
    refine ⟨![-a₀, -a₁, 1], fun i => by fin_cases i <;> simp <;> linarith, ?_⟩
    rw [mem_tensionEquilibriumSubspace_iff, Fin.sum_univ_three, ha]; ext i; simp; ring
  · rintro ⟨w, hw_pos, hw_eq⟩
    obtain ⟨h0, h1⟩ := planar_three_cable_tension_unique_up_to_scale hLI ha hw_eq
    exact ⟨by nlinarith [hw_pos 0, hw_pos 2], by nlinarith [hw_pos 1, hw_pos 2]⟩

/-- Rescaling cable anchor distances along their rays from `b` (`t' i = b + lam i • (t i - b)` with
`lam i > 0`, such as moving `t₀` twice as far from `b`) preserves cable unit directions and
preserves positive tension balance with rescaled weights `w i / lam i`. -/
theorem planar_cable_ray_scaling_invariance {d N : ℕ}
    (t : Fin N → EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d))
    {lam : Fin N → ℝ} (hlam : ∀ i, 0 < lam i) :
    let t' : Fin N → EuclideanSpace ℝ (Fin d) := fun i => b + lam i • (t i - b)
    (∀ i, (‖t' i - b‖)⁻¹ • (t' i - b) = (‖t i - b‖)⁻¹ • (t i - b)) ∧
      ((∃ w : Fin N → ℝ, (∀ i, 0 < w i) ∧ w ∈ tensionEquilibriumSubspace d N t b) ↔
        ∃ w' : Fin N → ℝ, (∀ i, 0 < w' i) ∧ w' ∈ tensionEquilibriumSubspace d N t' b) := by
  intro t'; refine ⟨fun i => ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hlam i).le]
    ext j; simp only [PiLp.smul_apply, smul_eq_mul]
    have hne : lam i ≠ 0 := (hlam i).ne'; field_simp [hne]
  · constructor
    · rintro ⟨w, hw_pos, hw_eq⟩
      refine ⟨fun i => w i / lam i, fun i => div_pos (hw_pos i) (hlam i), ?_⟩
      rw [mem_tensionEquilibriumSubspace_iff] at hw_eq ⊢
      have ht : ∀ i, (w i / lam i) • (t' i - b) = w i • (t i - b) := fun i => by
        simp [t', smul_smul, div_mul_cancel₀ _ (hlam i).ne']
      simpa [ht] using hw_eq
    · rintro ⟨w', hw'_pos, hw'_eq⟩
      refine ⟨fun i => w' i * lam i, fun i => mul_pos (hw'_pos i) (hlam i), ?_⟩
      rw [mem_tensionEquilibriumSubspace_iff] at hw'_eq ⊢
      have ht : ∀ i, (w' i * lam i) • (t i - b) = w' i • (t' i - b) := fun i => by
        simp [t', mul_smul]
      simpa [ht] using hw'_eq

/-- Equivalence between strictly negative planar decomposition coefficients `a₀ < 0 ∧ a₁ < 0`,
strict barycentric containment of `b` inside the non-degenerate anchor triangle `t₀, t₁, t₂`, and
topological containment `b ∈ interior (convexHull ℝ (Set.range t))`. -/
theorem planar_three_cable_neg_coeffs_iff_strict_barycentric
    {t : Fin 3 → EuclideanSpace ℝ (Fin 2)} {b : EuclideanSpace ℝ (Fin 2)}
    (hLI : LinearIndependent ℝ ![t 0 - b, t 1 - b])
    {a₀ a₁ : ℝ} (ha : t 2 - b = a₀ • (t 0 - b) + a₁ • (t 1 - b)) :
    (a₀ < 0 ∧ a₁ < 0) ↔
      (AffineIndependent ℝ t ∧
        (∃ μ : Fin 3 → ℝ, (∀ i, 0 < μ i) ∧ ∑ i, μ i = 1 ∧ b = ∑ i, μ i • t i) ∧
        b ∈ interior (convexHull ℝ (Set.range t))) := by
  constructor
  · rintro ⟨ha₀, ha₁⟩
    have hS : 0 < 1 - a₀ - a₁ := by linarith
    let S := 1 - a₀ - a₁; have hSne : S ≠ 0 := hS.ne'
    refine ⟨?_, ?_, ?_⟩
    · rw [affineIndependent_iff_linearIndependent_vsub ℝ t 0, Fintype.linearIndependent_iff]
      intro c hc ⟨j, hj⟩
      have hsub1 : t 1 -ᵥ t 0 = -(t 0 - b) + (t 1 - b) := by ext i; simp
      have hsub2 : t 2 -ᵥ t 0 = (a₀ - 1) • (t 0 - b) + a₁ • (t 1 - b) := by
        ext i; have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v i) ha
        simp at hi ⊢; linarith
      have huniv : (univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
      have hc' : c ⟨1, by decide⟩ • (t 1 -ᵥ t 0) + c ⟨2, by decide⟩ • (t 2 -ᵥ t 0) = 0 := by
        simpa [huniv] using hc
      rw [hsub1, hsub2] at hc'
      have hcomb : (-c ⟨1, by decide⟩ + c ⟨2, by decide⟩ * (a₀ - 1)) • (t 0 - b) +
          (c ⟨1, by decide⟩ + c ⟨2, by decide⟩ * a₁) • (t 1 - b) = 0 := by
        ext i; have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v i) hc'
        simp at hi ⊢; linarith
      have hlin := Fintype.linearIndependent_iff.mp hLI
        ![-c ⟨1, by decide⟩ + c ⟨2, by decide⟩ * (a₀ - 1),
          c ⟨1, by decide⟩ + c ⟨2, by decide⟩ * a₁] (by simpa [Fin.sum_univ_two] using hcomb)
      have h0 : -c ⟨1, by decide⟩ + c ⟨2, by decide⟩ * (a₀ - 1) = 0 := by simpa using hlin 0
      have h1 : c ⟨1, by decide⟩ + c ⟨2, by decide⟩ * a₁ = 0 := by simpa using hlin 1
      have hc2 : c ⟨2, by decide⟩ = 0 := by
        have hmul : c ⟨2, by decide⟩ * (a₀ + a₁ - 1) = 0 := by
          calc c ⟨2, by decide⟩ * (a₀ + a₁ - 1) =
              (-c ⟨1, by decide⟩ + c ⟨2, by decide⟩ * (a₀ - 1)) +
                (c ⟨1, by decide⟩ + c ⟨2, by decide⟩ * a₁) := by ring
            _ = 0 := by rw [h0, h1, add_zero]
        exact (mul_eq_zero.mp hmul).resolve_right (by linarith)
      have hc1 : c ⟨1, by decide⟩ = 0 := by rw [hc2] at h1; linarith
      fin_cases j <;> [contradiction; exact hc1; exact hc2]
    · refine ⟨![-a₀ / S, -a₁ / S, 1 / S],
        fun i => by fin_cases i <;> exact div_pos (by linarith) hS, ?_, ?_⟩
      · rw [Fin.sum_univ_three]; change -a₀ / S + -a₁ / S + 1 / S = 1
        simp only [S] at hSne ⊢; field_simp [hSne]; ring
      · rw [Fin.sum_univ_three]; change b = (-a₀ / S) • t 0 + (-a₁ / S) • t 1 + (1 / S) • t 2
        ext i; have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v i) ha
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
        have ht2 : t 2 i = b i + a₀ * (t 0 i - b i) + a₁ * (t 1 i - b i) := by linarith
        rw [ht2]; simp only [S] at hSne ⊢; field_simp [hSne]; ring
    · let B : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
        basisOfLinearIndependentOfCardEqFinrank hLI (by simp [finrank_euclideanSpace])
      have hB0 : B 0 = t 0 - b := by simp [B]
      have hB1 : B 1 = t 1 - b := by simp [B]
      let e : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j x => B.repr (x - b) j
      let μ2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => (1 - e 0 x - e 1 x) / S
      let μ0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => e 0 x - a₀ * μ2 x
      let μ1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => e 1 x - a₁ * μ2 x
      have hce : ∀ j, Continuous (e j) := fun j => (continuous_apply j).comp
        (B.equivFun.toContinuousLinearEquiv.continuous.comp (continuous_id.sub continuous_const))
      have hcμ2 : Continuous μ2 := ((continuous_const.sub (hce 0)).sub (hce 1)).div_const S
      let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < μ0 x ∧ 0 < μ1 x ∧ 0 < μ2 x}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const ((hce 0).sub (continuous_const.mul hcμ2))).inter
          ((isOpen_lt continuous_const ((hce 1).sub (continuous_const.mul hcμ2))).inter
            (isOpen_lt continuous_const hcμ2))
      have hb_mem : b ∈ U := by
        have he0 : e 0 b = 0 := by simp [e]
        have he1 : e 1 b = 0 := by simp [e]
        have hμ2b : μ2 b = 1 / S := by simp [μ2, he0, he1]
        have h1S : 0 < 1 / S := div_pos zero_lt_one hS
        exact ⟨by change 0 < e 0 b - a₀ * μ2 b; rw [he0, hμ2b]; nlinarith,
          by change 0 < e 1 b - a₁ * μ2 b; rw [he1, hμ2b]; nlinarith, hμ2b ▸ h1S⟩
      refine mem_interior.mpr ⟨U, ?_, hU_open, hb_mem⟩
      intro x ⟨h0, h1, h2⟩
      let w : Fin 3 → ℝ := ![μ0 x, μ1 x, μ2 x]
      have hw_nonneg : ∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ w i := fun i _ => by
        fin_cases i <;> [exact h0.le; exact h1.le; exact h2.le]
      have hw_sum : ∑ i, w i = 1 := by
        rw [Fin.sum_univ_three]; change μ0 x + μ1 x + μ2 x = 1
        simp only [μ0, μ1, μ2, S] at hSne ⊢; field_simp [hSne]; ring
      have hx_eq : ∑ i, w i • t i = x := by
        have hrepr : x - b = e 0 x • (t 0 - b) + e 1 x • (t 1 - b) := by
          have hs := (B.sum_repr (x - b)).symm; rwa [Fin.sum_univ_two, hB0, hB1] at hs
        have hcomb : ∑ i, w i • (t i - b) = x - b := by
          rw [Fin.sum_univ_three]
          change μ0 x • (t 0 - b) + μ1 x • (t 1 - b) + μ2 x • (t 2 - b) = x - b
          ext k; have hk_ha := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v k) ha
          have hk_rep := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v k) hrepr
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, μ0, μ1]
            at hk_ha hk_rep ⊢
          rw [hk_ha]; linarith
        calc ∑ i, w i • t i = ∑ i, w i • (t i - b) + (∑ i, w i) • b := by
              simp [smul_sub, sum_sub_distrib, ← sum_smul]
          _ = x := by rw [hcomb, hw_sum, one_smul, sub_add_cancel]
      rw [← hx_eq]
      exact (convex_convexHull ℝ (Set.range t)).sum_mem hw_nonneg hw_sum fun i _ =>
        subset_convexHull ℝ (Set.range t) ⟨i, rfl⟩
  · rintro ⟨_, ⟨μ, hμ_pos, hμ_sum, hb_eq⟩, _⟩
    refine (planar_three_cable_neg_coeffs_iff_pos_tension hLI ha).mpr ⟨μ, hμ_pos, ?_⟩
    rw [mem_tensionEquilibriumSubspace_iff]
    simp [smul_sub, sum_sub_distrib, ← sum_smul, ← hb_eq, hμ_sum]

/-- Equivalence between strictly negative planar decomposition coefficients `a₀ < 0 ∧ a₁ < 0` and
first-order trapping `beadLinearCone M b = {0}`. -/
theorem planar_three_cable_neg_coeffs_iff_beadLinearCone_eq_zero
    (M : BeadCableFramework 2 3) (b : EuclideanSpace ℝ (Fin 2))
    (hLI : LinearIndependent ℝ ![M.anchor 0 - b, M.anchor 1 - b])
    {a₀ a₁ : ℝ} (ha : M.anchor 2 - b = a₀ • (M.anchor 0 - b) + a₁ • (M.anchor 1 - b)) :
    (a₀ < 0 ∧ a₁ < 0) ↔ beadLinearCone M b = {0} := by
  constructor
  · rintro hneg
    obtain ⟨w, hw_pos, hw_eq⟩ := (planar_three_cable_neg_coeffs_iff_pos_tension hLI ha).mp hneg
    refine beadLinearCone_eq_zero_of_pos_tension_span hw_pos ?_ ?_
    · rw [mem_tensionEquilibriumSubspace_iff] at hw_eq
      rw [← neg_zero, ← hw_eq, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [← smul_neg, neg_sub]
    · let B : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
        basisOfLinearIndependentOfCardEqFinrank hLI (by simp [finrank_euclideanSpace])
      rw [eq_top_iff]; intro v _
      have hv := (B.sum_repr v).symm; rw [Fin.sum_univ_two] at hv
      rw [show B 0 = -(b - M.anchor 0) by simp [B],
        show B 1 = -(b - M.anchor 1) by simp [B]] at hv
      rw [hv]; refine Submodule.add_mem _ ?_ ?_
      · rw [smul_neg, ← neg_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · rw [smul_neg, ← neg_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · intro hCone
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun v j => ⟪![M.anchor 0 - b, M.anchor 1 - b] j, v⟫
        map_add' := fun x y => by ext j; simp [inner_add_right]
        map_smul' := fun c x => by ext j; simp [inner_smul_right] }
    have hInj : Function.Injective L := by
      let B : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
        basisOfLinearIndependentOfCardEqFinrank hLI (by simp [finrank_euclideanSpace])
      intro x y hxy
      have hdiff : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have h0 : ⟪B 0, x - y⟫ = 0 := by simpa [B, L] using congr_fun hdiff 0
      have h1 : ⟪B 1, x - y⟫ = 0 := by simpa [B, L] using congr_fun hdiff 1
      have hrep : x - y = B.repr (x - y) 0 • B 0 + B.repr (x - y) 1 • B 1 := by
        simpa [Fin.sum_univ_two] using (B.sum_repr (x - y)).symm
      have hself : ⟪x - y, x - y⟫ = 0 := by
        rw [congr_arg (fun z => ⟪z, x - y⟫) hrep]; simp [inner_add_left, inner_smul_left, h0, h1]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
    have hSurj : Function.Surjective L := by
      rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
      have hfr : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ (Fin 2 → ℝ) := by
        rw [LinearMap.finrank_range_of_inj hInj, finrank_euclideanSpace, Fintype.card_fin,
          Module.finrank_pi, Fintype.card_fin]
      intro y; exact (Submodule.eq_top_of_finrank_eq hfr) ▸ Submodule.mem_top
    have hnonneg : ∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪M.anchor 0 - b, v⟫ →
        0 ≤ ⟪M.anchor 1 - b, v⟫ → 0 ≤ ⟪M.anchor 2 - b, v⟫ → v = 0 := by
      intro v h0 h1 h2
      have hv : v ∈ beadLinearCone M b := by
        rw [mem_beadLinearCone_iff]; intro j
        rw [show b - M.anchor j = -(M.anchor j - b) by abel, inner_neg_left]
        fin_cases j <;> [exact neg_nonpos.mpr h0; exact neg_nonpos.mpr h1; exact neg_nonpos.mpr h2]
      rwa [hCone, mem_singleton_iff] at hv
    constructor
    · by_contra ha₀_nlt; push Not at ha₀_nlt
      obtain ⟨v₀, hv₀⟩ := hSurj ![1, 0]
      have hv0 : ⟪M.anchor 0 - b, v₀⟫ = 1 := by simpa [L] using congr_fun hv₀ 0
      have hv1 : ⟪M.anchor 1 - b, v₀⟫ = 0 := by simpa [L] using congr_fun hv₀ 1
      have hv2 : ⟪M.anchor 2 - b, v₀⟫ = a₀ := by
        rw [ha, inner_add_left, inner_smul_left, inner_smul_left, hv0, hv1]; simp
      have hv0_z := hnonneg v₀ (by linarith) (by linarith) (by linarith)
      rw [hv0_z, inner_zero_right] at hv0; norm_num at hv0
    · by_contra ha₁_nlt; push Not at ha₁_nlt
      obtain ⟨v₁, hv₁⟩ := hSurj ![0, 1]
      have hv0 : ⟪M.anchor 0 - b, v₁⟫ = 0 := by simpa [L] using congr_fun hv₁ 0
      have hv1 : ⟪M.anchor 1 - b, v₁⟫ = 1 := by simpa [L] using congr_fun hv₁ 1
      have hv2 : ⟪M.anchor 2 - b, v₁⟫ = a₁ := by
        rw [ha, inner_add_left, inner_smul_left, inner_smul_left, hv0, hv1]; simp
      have hv1_z := hnonneg v₁ (by linarith) (by linarith) (by linarith)
      rw [hv1_z, inner_zero_right] at hv1; norm_num at hv1

/-- Failure of tension-ratio uniqueness for four planar cables: the tension-equilibrium subspace of
any four planar cables has dimension at least `2`. -/
theorem two_le_finrank_planar_four_cable_equilibria
    (t : Fin 4 → EuclideanSpace ℝ (Fin 2)) (b : EuclideanSpace ℝ (Fin 2)) :
    2 ≤ Module.finrank ℝ (tensionEquilibriumSubspace 2 4 t b) := by
  rw [tensionEquilibriumSubspace_def]
  have hrn := LinearMap.finrank_range_add_finrank_ker (tensionForceLinearMap 2 4 t b)
  have hdom : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  have hcod : Module.finrank ℝ (LinearMap.range (tensionForceLinearMap 2 4 t b)) ≤ 2 :=
    (Submodule.finrank_le _).trans_eq (by simp [finrank_euclideanSpace])
  omega

/-- Whenever four planar cables admit one strictly positive tension equilibrium `w`, they admit
another strictly positive tension equilibrium `w'` that is not proportional to `w`. -/
theorem exists_nonproportional_pos_tension_planar_four_cables
    (t : Fin 4 → EuclideanSpace ℝ (Fin 2)) (b : EuclideanSpace ℝ (Fin 2))
    {w : Fin 4 → ℝ} (hw_pos : ∀ j, 0 < w j)
    (hw_eq : w ∈ tensionEquilibriumSubspace 2 4 t b) :
    ∃ w' : Fin 4 → ℝ, (∀ j, 0 < w' j) ∧ w' ∈ tensionEquilibriumSubspace 2 4 t b ∧
      ∀ c : ℝ, w' ≠ c • w := by
  let K := tensionEquilibriumSubspace 2 4 t b
  have hdimK : 2 ≤ Module.finrank ℝ K := two_le_finrank_planar_four_cable_equilibria t b
  let wK : K := ⟨w, hw_eq⟩; let L1 : Submodule ℝ K := Submodule.span ℝ {wK}
  have hdimL1 : Module.finrank ℝ L1 ≤ 1 := by simpa using finrank_span_le_card ({wK} : Set K)
  have hne_top : L1 ≠ ⊤ := fun htop => by
    have : Module.finrank ℝ L1 = Module.finrank ℝ K := by rw [htop]; simp
    omega
  obtain ⟨⟨η, hη_mem⟩, hη_not_span⟩ : ∃ η : K, η ∉ L1 := by
    by_contra hall; push Not at hall; exact hne_top (eq_top_iff.mpr fun x _ => hall x)
  let B : ℝ := 1 + ∑ j : Fin 4, |η j|; have hB_pos : 0 < B := by positivity
  let m : ℝ := univ.inf' univ_nonempty w
  have hm_pos : 0 < m := (Finset.lt_inf'_iff univ_nonempty).mpr fun j _ => hw_pos j
  let ε : ℝ := m / (2 * B); have hε_pos : 0 < ε := div_pos hm_pos (mul_pos zero_lt_two hB_pos)
  refine ⟨w + ε • η, fun j => ?_, K.add_mem hw_eq (K.smul_mem ε hη_mem), fun c hc => ?_⟩
  · have hmj : m ≤ w j := Finset.inf'_le w (mem_univ j)
    have hηj : |η j| < B := by linarith [single_le_sum (fun i _ => abs_nonneg (η i)) (mem_univ j)]
    have hbound : ε * |η j| < m / 2 := by
      have hεB : ε * B = m / 2 := by simp only [ε]; field_simp [hB_pos.ne']
      linarith [mul_lt_mul_of_pos_left hηj hε_pos]
    have hneg : -(m / 2) < ε * η j := neg_lt_of_abs_lt (by rwa [abs_mul, abs_of_pos hε_pos])
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · apply hη_not_span; rw [Submodule.mem_span_singleton]
    refine ⟨(c - 1) / ε, Subtype.ext ?_⟩
    ext j; have hj := congr_fun hc j; change ((c - 1) / ε) * w j = η j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    field_simp [hε_pos.ne']; linarith

/-- Concrete non-degenerate four-anchor planar benchmark `p₀ = (2, 1)`, `p₁ = (-1, 2)`,
`p₂ = (-1, -2)`, `p₃ = (2, -1)` around `b = (0, 0)` (taut cable length `√5`):
`b` is strictly trapped, yet tightening cable `0` by moving the bead slightly toward `p₀` (`b' =
ε • p₀` for `0 < ε < 1`) makes cable `3` go strictly slack (`‖b' - p₃‖ < √5`), and symmetrically
moving toward `p₃` makes cable `0` go strictly slack. -/
theorem planar_four_cable_tighten_makes_slack :
    let p : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[2, 1], !₂[-1, 2], !₂[-1, -2], !₂[2, -1]]
    let M : BeadCableFramework 2 4 := ⟨p, fun _ => √5⟩
    M.IsTautAt 0 ∧
      beadLinearCone M 0 = {0} ∧
      beadFeasibleSet M = {0} ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        ‖ε • p 0 - p 0‖ < M.cableLen 0 ∧ ‖ε • p 0 - p 3‖ < M.cableLen 3) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        ‖ε • p 3 - p 3‖ < M.cableLen 3 ∧ ‖ε • p 3 - p 0‖ < M.cableLen 0) := by
  intro p M
  have hTaut : M.IsTautAt 0 := by
    rw [BeadCableFramework.isTautAt_iff]; intro j; fin_cases j <;>
      · rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
          EuclideanSpace.norm_sq_eq]; simp [M, p, Fin.sum_univ_two]; norm_num
  have hCone : beadLinearCone M 0 = {0} := by
    refine beadLinearCone_eq_zero_of_pos_tension_span
      (w := (![1, 2, 2, 1] : Fin 4 → ℝ)) (fun j => by fin_cases j <;> norm_num) ?_ ?_
    · rw [Fin.sum_univ_four]; ext i; fin_cases i <;> simp [M, p]
    · rw [eq_top_iff]; intro v _
      have hv : v = ((2 * v 0 - v 1) / 4) • (0 - M.anchor 1) +
          ((2 * v 0 + v 1) / 4) • (0 - M.anchor 2) := by
        ext i; fin_cases i <;> simp [M, p] <;> ring
      rw [hv]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hlt : ∀ q r : EuclideanSpace ℝ (Fin 2),
      (q 0 - r 0) ^ 2 + (q 1 - r 1) ^ 2 < 5 → ‖q - r‖ < √5 := by
    intro q r hqr
    rw [← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [Real.norm_eq_abs, sq_abs] using hqr
  refine ⟨hTaut, hCone, beadFeasibleSet_eq_singleton_of_beadLinearCone_eq_zero hTaut hCone, ?_, ?_⟩
  · intro ε hε0 hε1; exact ⟨hlt _ _ (by simp [p]; nlinarith), hlt _ _ (by simp [p]; nlinarith)⟩
  · intro ε hε0 hε1; exact ⟨hlt _ _ (by simp [p]; nlinarith), hlt _ _ (by simp [p]; nlinarith)⟩

/-! ### Part 3: Three-Dimensional Bead Frameworks, Plane Confinement, and Spherical Stick -/

/-- Three cables in unconstrained 3D space can never trap a bead at first order:
`beadLinearCone M b` always contains a nonzero displacement vector. -/
theorem exists_ne_zero_mem_beadLinearCone_three_in_3d
    (M : BeadCableFramework 3 3) (b : EuclideanSpace ℝ (Fin 3)) :
    ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ v ∈ beadLinearCone M b :=
  exists_ne_zero_mem_beadLinearCone_of_le_dim (by decide) le_rfl M b

/-- Four non-coplanar anchors `p₀, p₁, p₂, p₃` in `ℝ^3` (`AffineIndependent ℝ M.anchor`) with `b`
strictly inside their tetrahedron trap `b` both at first order (`beadLinearCone M b = {0}`) and
globally (`beadFeasibleSet M = {b}`) when the cables are taut. -/
theorem four_cables_in_3d_trapping
    (M : BeadCableFramework 3 4) (b : EuclideanSpace ℝ (Fin 3))
    (hAff : AffineIndependent ℝ M.anchor)
    {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (hb : b = ∑ i, w i • M.anchor i)
    (hTaut : M.IsTautAt b) :
    beadLinearCone M b = {0} ∧ beadFeasibleSet M = {b} := by
  have hbal : ∑ i, w i • (b - M.anchor i) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hw1, one_smul, ← hb, sub_self]
  let idx : Fin 3 → {x : Fin 4 // x ≠ 0} := ![⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  have hLI : LinearIndependent ℝ (fun k : Fin 3 => M.anchor (idx k) - M.anchor 0) :=
    ((affineIndependent_iff_linearIndependent_vsub ℝ M.anchor 0).mp hAff).comp idx (by decide)
  let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hLI (by simp [finrank_euclideanSpace])
  have hspan : Submodule.span ℝ (Set.range fun j => b - M.anchor j) = ⊤ := by
    rw [eq_top_iff]; intro v _; rw [← B.sum_repr v]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
    have hBdef : B k = M.anchor (idx k) - M.anchor 0 := by
      change basisOfLinearIndependentOfCardEqFinrank hLI _ k = _
      rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [show B k = (b - M.anchor 0) - (b - M.anchor (idx k)) by rw [hBdef]; abel]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨0, rfl⟩)
      (Submodule.subset_span ⟨idx k, rfl⟩)
  have hCone := beadLinearCone_eq_zero_of_pos_tension_span hw hbal hspan
  exact ⟨hCone, beadFeasibleSet_eq_singleton_of_beadLinearCone_eq_zero hTaut hCone⟩

/-- An affine plane `S = {p ∈ ℝ^3 | ⟪n, p - pS⟫ = 0}` with normal vector `n` through `pS`. -/
def euclideanPlane (n pS : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ⟪n, p - pS⟫ = 0}

/-- Unfolding equation for `euclideanPlane`. -/
theorem euclideanPlane_def (n pS : EuclideanSpace ℝ (Fin 3)) :
    euclideanPlane n pS = {p | ⟪n, p - pS⟫ = 0} := by rfl

/-- Membership characterization for `euclideanPlane`. -/
@[simp, grind =]
theorem mem_euclideanPlane_iff {n pS p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ euclideanPlane n pS ↔ ⟪n, p - pS⟫ = 0 := by rfl

/-- Orthogonal projection of a point `p ∈ ℝ^3` onto the affine plane `euclideanPlane n pS`. -/
noncomputable def planeProj (n pS p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p - (⟪n, p - pS⟫ / ⟪n, n⟫) • n

/-- Unfolding equation for `planeProj`. -/
theorem planeProj_def (n pS p : EuclideanSpace ℝ (Fin 3)) :
    planeProj n pS p = p - (⟪n, p - pS⟫ / ⟪n, n⟫) • n := by rfl

/-- When `n ≠ 0`, the orthogonal projection `planeProj n pS p` lies in `euclideanPlane n pS`. -/
theorem planeProj_mem_euclideanPlane {n pS : EuclideanSpace ℝ (Fin 3)} (hn : n ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    planeProj n pS p ∈ euclideanPlane n pS := by
  rw [mem_euclideanPlane_iff, planeProj_def]
  have hnn : (⟪n, n⟫ : ℝ) ≠ 0 := inner_self_ne_zero.mpr hn
  rw [show p - (⟪n, p - pS⟫ / ⟪n, n⟫) • n - pS = (p - pS) - (⟪n, p - pS⟫ / ⟪n, n⟫) • n by abel,
    inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hnn, sub_self]

/-- Exact Pythagorean decomposition of squared distance from any point `q ∈ S` to an anchor `p`
into in-plane squared distance to `planeProj n pS p` plus perpendicular squared distance. -/
theorem norm_sub_sq_eq_planeProj_add_perp {n pS q : EuclideanSpace ℝ (Fin 3)}
    (hn : n ≠ 0) (hq : q ∈ euclideanPlane n pS) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖q - p‖ ^ 2 = ‖q - planeProj n pS p‖ ^ 2 + ‖p - planeProj n pS p‖ ^ 2 := by
  let q₀ := planeProj n pS p
  have hq₀ : q₀ ∈ euclideanPlane n pS := planeProj_mem_euclideanPlane hn p
  have hdiff_perp : p - q₀ = (⟪n, p - pS⟫ / ⟪n, n⟫) • n := by simp [q₀, planeProj_def]
  have horth : ⟪q - q₀, p - q₀⟫ = 0 := by
    have h1 : ⟪q - pS, n⟫ = 0 := by rw [real_inner_comm]; exact mem_euclideanPlane_iff.mp hq
    have h2 : ⟪q₀ - pS, n⟫ = 0 := by rw [real_inner_comm]; exact mem_euclideanPlane_iff.mp hq₀
    rw [hdiff_perp, show q - q₀ = (q - pS) - (q₀ - pS) by abel, inner_smul_right,
      inner_sub_left, h1, h2, sub_zero, mul_zero]
  rw [show q - p = (q - q₀) - (p - q₀) by abel, norm_sub_sq_real, horth]; ring

/-- `planeProj n pS p` is the unique nearest point in `euclideanPlane n pS` to `p`. -/
theorem planeProj_nearest {n pS q : EuclideanSpace ℝ (Fin 3)}
    (hn : n ≠ 0) (hq : q ∈ euclideanPlane n pS) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p - planeProj n pS p‖ ≤ ‖p - q‖ ∧
      (‖p - q‖ = ‖p - planeProj n pS p‖ ↔ q = planeProj n pS p) := by
  have hpyth := norm_sub_sq_eq_planeProj_add_perp hn hq p
  rw [norm_sub_rev q p] at hpyth
  refine ⟨?_, ⟨fun heq => ?_, fun h => h ▸ rfl⟩⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hpyth]
    linarith [sq_nonneg ‖q - planeProj n pS p‖]
  · have hsq0 : ‖q - planeProj n pS p‖ ^ 2 = 0 := by linarith [congr_arg (· ^ 2) heq]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (q - planeProj n pS p)]))

/-- Restricted to `S = euclideanPlane n pS`, each 3D cable inequality `‖q - pᵢ‖ ^ 2 ≤ cᵢ ^ 2`
is equivalent to a 2D closed disk in `S` centered at `planeProj n pS pᵢ` (the nearest `S`-point
to `pᵢ`). -/
theorem mem_plane_cable_constraint_iff_disk {n pS q : EuclideanSpace ℝ (Fin 3)}
    (hn : n ≠ 0) (hq : q ∈ euclideanPlane n pS) (pᵢ : EuclideanSpace ℝ (Fin 3)) (cᵢ : ℝ) :
    ‖q - pᵢ‖ ^ 2 ≤ cᵢ ^ 2 ↔
      ‖q - planeProj n pS pᵢ‖ ^ 2 ≤ cᵢ ^ 2 - ‖pᵢ - planeProj n pS pᵢ‖ ^ 2 := by
  rw [norm_sub_sq_eq_planeProj_add_perp hn hq pᵢ]; constructor <;> intro h <;> linarith

/-- Plane-confined three-cable trapping: when `b ∈ S`, three cables are taut at `b`, and strictly
positive cable tensions balance against the plane normal (`∑ i, w i • (b - anchor i) + mu • n = 0`)
while `{b - anchor i}` together with `n` span `ℝ^3`, the bead is trapped at `b` both at first order
and globally (`S ∩ beadFeasibleSet M = {b}`). -/
theorem plane_three_cables_trapping {n pS b : EuclideanSpace ℝ (Fin 3)}
    (hb : b ∈ euclideanPlane n pS) (M : BeadCableFramework 3 3) (hTaut : M.IsTautAt b)
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) {mu : ℝ}
    (hbal : ∑ i, w i • (b - M.anchor i) + mu • n = 0)
    (hspan : Submodule.span ℝ (insert n (Set.range fun i => b - M.anchor i)) = ⊤) :
    ({v : EuclideanSpace ℝ (Fin 3) | ⟪n, v⟫ = 0} ∩ beadLinearCone M b = {0}) ∧
      (euclideanPlane n pS ∩ beadFeasibleSet M = {b}) := by
  have hCone : {v : EuclideanSpace ℝ (Fin 3) | ⟪n, v⟫ = 0} ∩ beadLinearCone M b = {0} := by
    ext v; simp only [mem_inter_iff, Set.mem_ofPred, mem_beadLinearCone_iff, mem_singleton_iff]
    refine ⟨fun ⟨hnv, hv⟩ => ?_, fun hv => by simp [hv]⟩
    have hnonpos : ∀ i ∈ (univ : Finset (Fin 3)), w i * ⟪b - M.anchor i, v⟫ ≤ 0 := fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hw i).le (hv i)
    have hsum0 : ∑ i, w i * ⟪b - M.anchor i, v⟫ = 0 := by
      have h1 : ∑ i, w i * ⟪b - M.anchor i, v⟫ = ⟪∑ i, w i • (b - M.anchor i), v⟫ := by
        simp [sum_inner, inner_smul_left]
      rw [h1, eq_neg_of_add_eq_zero_left hbal, inner_neg_left, inner_smul_left, hnv, mul_zero,
        neg_zero]
    have hall0 : ∀ i, ⟪b - M.anchor i, v⟫ = 0 := fun i =>
      (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos hnonpos).mp hsum0 i (mem_univ i))).resolve_left
        (hw i).ne'
    have horth : ∀ u ∈ Submodule.span ℝ (insert n (Set.range fun i => b - M.anchor i)),
        ⟪u, v⟫ = 0 := by
      intro u hu; refine Submodule.span_induction ?_ (by simp) ?_ ?_ hu
      · rintro _ (rfl | ⟨i, rfl⟩) <;> [exact hnv; exact hall0 i]
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    exact inner_self_eq_zero.mp (horth v (hspan ▸ Submodule.mem_top))
  refine ⟨hCone, ?_⟩
  ext p; simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hpS, hpF⟩ => ?_, fun hp => hp ▸ ⟨hb, hTaut.mem_beadFeasibleSet⟩⟩
  have hnpb : ⟪n, p - b⟫ = 0 := by
    rw [show p - b = (p - pS) - (b - pS) by abel, inner_sub_right,
      mem_euclideanPlane_iff.mp hpS, mem_euclideanPlane_iff.mp hb, sub_self]
  have hv : p - b ∈ {v : EuclideanSpace ℝ (Fin 3) | ⟪n, v⟫ = 0} ∩ beadLinearCone M b :=
    ⟨hnpb, sub_mem_beadLinearCone_of_mem_beadFeasibleSet hTaut hpF⟩
  rw [hCone, mem_singleton_iff] at hv; exact sub_eq_zero.mp hv

/-- Concrete three-cable 3D bead framework anchored at `t₀ = (-2, -1, 1)`, `t₁ = (1, 0, 2)`, and
`t₂ = (-1, 1, -1)` with taut squared cable lengths `6, 5, 3` at `0`. -/
noncomputable def section3PlaneExampleFramework : BeadCableFramework 3 3 where
  anchor := ![!₂[-2, -1, 1], !₂[1, 0, 2], !₂[-1, 1, -1]]
  cableLen := ![√6, √5, √3]

/-- Unfolding equations for `section3PlaneExampleFramework`. -/
theorem section3PlaneExampleFramework_def :
    section3PlaneExampleFramework.anchor = ![!₂[-2, -1, 1], !₂[1, 0, 2], !₂[-1, 1, -1]] ∧
      section3PlaneExampleFramework.cableLen = ![√6, √5, √3] := ⟨by rfl, by rfl⟩

/-- Exact algebraic verification of the concrete plane-constrained three-cable system:
`(X, Y, Z)` satisfies `Z = 0`, `(X + 2)^2 + (Y + 1)^2 + (Z - 1)^2 ≤ 6`,
`(X - 1)^2 + Y^2 + (Z - 2)^2 ≤ 5`, and `(X + 1)^2 + (Y - 1)^2 + (Z + 1)^2 ≤ 3` if and only if
`(X, Y, Z) = (0, 0, 0)`. -/
theorem section3_plane_example_iff (X Y Z : ℝ) :
    (Z = 0 ∧
      (X + 2) ^ 2 + (Y + 1) ^ 2 + (Z - 1) ^ 2 ≤ 6 ∧
      (X - 1) ^ 2 + Y ^ 2 + (Z - 2) ^ 2 ≤ 5 ∧
      (X + 1) ^ 2 + (Y - 1) ^ 2 + (Z + 1) ^ 2 ≤ 3) ↔
      (X = 0 ∧ Y = 0 ∧ Z = 0) := by
  refine ⟨?_, fun ⟨hX, hY, hZ⟩ => by subst hX hY hZ; norm_num⟩
  rintro ⟨rfl, h0, h1, h2⟩
  have hsum : 5 * X ^ 2 + 5 * Y ^ 2 ≤ 0 := by linarith
  exact ⟨by nlinarith [sq_nonneg X, sq_nonneg Y], by nlinarith [sq_nonneg X, sq_nonneg Y], rfl⟩

/-- Geometric realization of `section3_plane_example_iff`: restricted to the plane `Z = 0`
(`euclideanPlane !₂[0, 0, 1] 0`), `section3PlaneExampleFramework` uniquely traps the bead at `0`. -/
theorem section3PlaneExampleFramework_traps_origin :
    section3PlaneExampleFramework.IsTautAt 0 ∧
      euclideanPlane !₂[0, 0, 1] 0 ∩ beadFeasibleSet section3PlaneExampleFramework = {0} := by
  have ht : ∀ (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ), 0 ≤ c →
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = c → ‖(0 : EuclideanSpace ℝ (Fin 3)) - v‖ = √c := by
    intro v c hc hv
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hc,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simpa using hv
  have hTaut : section3PlaneExampleFramework.IsTautAt 0 := fun j => by
    fin_cases j
    · exact ht !₂[-2, -1, 1] 6 (by norm_num) (by simp; norm_num)
    · exact ht !₂[1, 0, 2] 5 (by norm_num) (by simp; norm_num)
    · exact ht !₂[-1, 1, -1] 3 (by norm_num) (by simp; norm_num)
  refine ⟨hTaut, ?_⟩
  ext p
  simp only [mem_inter_iff, mem_euclideanPlane_iff, mem_beadFeasibleSet_iff, mem_singleton_iff]
  refine ⟨?_, fun h => h.symm ▸ ⟨by simp, hTaut.mem_beadFeasibleSet⟩⟩
  rintro ⟨hpZ, hpC⟩
  have hZ : p 2 = 0 := by simpa [PiLp.inner_apply, Fin.sum_univ_three] using hpZ
  have hsq : ∀ (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ), 0 ≤ c → ‖p - v‖ ≤ √c →
      (p 0 - v 0) ^ 2 + (p 1 - v 1) ^ 2 + (p 2 - v 2) ^ 2 ≤ c := by
    intro v c hc hle
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hc,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hle
    simpa [Real.norm_eq_abs, sq_abs] using hle
  obtain ⟨hX, hY, _⟩ := (section3_plane_example_iff (p 0) (p 1) (p 2)).mp ⟨hZ,
    by have := hsq !₂[-2, -1, 1] 6 (by norm_num) (hpC 0); simp at this; linarith,
    by have := hsq !₂[1, 0, 2] 5 (by norm_num) (hpC 1); simp at this; linarith,
    by have := hsq !₂[-1, 1, -1] 3 (by norm_num) (hpC 2); simp at this; linarith⟩
  ext i; fin_cases i <;> [exact hX; exact hY; exact hZ]

/-- Spherical surface `{p ∈ ℝ^3 | ‖p - Q‖ = R}` traced by a bead on the end of a free-turning
stick of length `R` pivoted at `Q`. -/
def sphericalStickSurface (Q : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) := {p | ‖p - Q‖ = R}

/-- Unfolding equation for `sphericalStickSurface`. -/
theorem sphericalStickSurface_def (Q : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    sphericalStickSurface Q R = {p | ‖p - Q‖ = R} := by rfl

/-- Membership characterization for `sphericalStickSurface`. -/
@[simp, grind =]
theorem mem_sphericalStickSurface_iff {Q p : EuclideanSpace ℝ (Fin 3)} {R : ℝ} :
    p ∈ sphericalStickSurface Q R ↔ ‖p - Q‖ = R := by rfl

/-- Tangent plane `{v ∈ ℝ^3 | ⟪b - Q, v⟫ = 0}` to the spherical stick surface at bead position
`b`. -/
def sphericalTangentSpace (Q b : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) := {v | ⟪b - Q, v⟫ = 0}

/-- Unfolding equation for `sphericalTangentSpace`. -/
theorem sphericalTangentSpace_def (Q b : EuclideanSpace ℝ (Fin 3)) :
    sphericalTangentSpace Q b = {v | ⟪b - Q, v⟫ = 0} := by rfl

/-- Membership characterization for `sphericalTangentSpace`. -/
@[simp, grind =]
theorem mem_sphericalTangentSpace_iff {Q b v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ sphericalTangentSpace Q b ↔ ⟪b - Q, v⟫ = 0 := by rfl

/-- Every differentiable trajectory `γ` on `sphericalStickSurface Q R` has velocity vector in
`sphericalTangentSpace Q (γ t₀)` (confirming that the tangent plane approximates the sphere to
first order near `b = γ t₀`). -/
theorem hasDerivAt_mem_sphericalTangentSpace {Q : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hγ : ∀ t, γ t ∈ sphericalStickSurface Q R) (hd : HasDerivAt γ v t₀) :
    v ∈ sphericalTangentSpace Q (γ t₀) := by
  rw [mem_sphericalTangentSpace_iff]
  have hd_sq : HasDerivAt (fun t => ‖γ t - Q‖ ^ 2) (2 * ⟪γ t₀ - Q, v⟫) t₀ :=
    (hd.sub_const Q).norm_sq
  have hconst : (fun t => ‖γ t - Q‖ ^ 2) = fun _ => R ^ 2 := by
    ext t; rw [mem_sphericalStickSurface_iff.mp (hγ t)]
  rw [hconst] at hd_sq; linarith [hd_sq.unique (hasDerivAt_const t₀ (R ^ 2))]

/-- Linearized spherical-stick trapping: if three cables at `b` balance with strictly positive
tensions against a radial stick force `ρ • (b - Q)` and `b - Q` together with `{b - anchor i}`
span `ℝ^3`, then `0` is the unique tangent-plane displacement satisfying the linearized cable
constraints. -/
theorem spherical_stick_linearized_trapping {Q b : EuclideanSpace ℝ (Fin 3)}
    (M : BeadCableFramework 3 3) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ}
    (hbal : ∑ i, w i • (b - M.anchor i) + ρ • (b - Q) = 0)
    (hspan : Submodule.span ℝ (insert (b - Q) (Set.range fun i => b - M.anchor i)) = ⊤) :
    sphericalTangentSpace Q b ∩ beadLinearCone M b = {0} := by
  ext v; simp only [mem_inter_iff, mem_sphericalTangentSpace_iff, mem_beadLinearCone_iff,
    mem_singleton_iff]
  refine ⟨fun ⟨hQv, hv⟩ => ?_, fun hv => by simp [hv]⟩
  have hnonpos : ∀ i ∈ (univ : Finset (Fin 3)), w i * ⟪b - M.anchor i, v⟫ ≤ 0 := fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw i).le (hv i)
  have hsum0 : ∑ i, w i * ⟪b - M.anchor i, v⟫ = 0 := by
    have h1 : ∑ i, w i * ⟪b - M.anchor i, v⟫ = ⟪∑ i, w i • (b - M.anchor i), v⟫ := by
      simp [sum_inner, inner_smul_left]
    rw [h1, eq_neg_of_add_eq_zero_left hbal, inner_neg_left, inner_smul_left, hQv, mul_zero,
      neg_zero]
  have hall0 : ∀ i, ⟪b - M.anchor i, v⟫ = 0 := fun i =>
    (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos hnonpos).mp hsum0 i (mem_univ i))).resolve_left
      (hw i).ne'
  have horth : ∀ u ∈ Submodule.span ℝ (insert (b - Q) (Set.range fun i => b - M.anchor i)),
      ⟪u, v⟫ = 0 := by
    intro u hu; refine Submodule.span_induction ?_ (by simp) ?_ ?_ hu
    · rintro _ (rfl | ⟨i, rfl⟩) <;> [exact hQv; exact hall0 i]
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
  exact inner_self_eq_zero.mp (horth v (hspan ▸ Submodule.mem_top))

/-- Exact nonlinear spherical-stick trapping: when `b` lies on `sphericalStickSurface Q R`, all
three cables are taut at `b`, and `∑ i, w i • (b - anchor i) + ρ • (b - Q) = 0` with `w i ≥ 0`
and `0 < (∑ i, w i) + ρ`, `b` is the unique point on the entire sphere satisfying the cable
constraints. -/
theorem spherical_stick_nonlinear_trapping {Q b : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hb : b ∈ sphericalStickSurface Q R) (M : BeadCableFramework 3 3) (hTaut : M.IsTautAt b)
    {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hsum_pos : 0 < (∑ i, w i) + ρ)
    (hbal : ∑ i, w i • (b - M.anchor i) + ρ • (b - Q) = 0) :
    sphericalStickSurface Q R ∩ beadFeasibleSet M = {b} := by
  ext p; simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hpS, hpF⟩ => ?_, fun hp => hp ▸ ⟨hb, hTaut.mem_beadFeasibleSet⟩⟩
  have hQeq : 2 * ⟪b - Q, p - b⟫ = -‖p - b‖ ^ 2 := by
    have hpol := norm_sub_anchor_sq_eq Q b p
    rw [mem_sphericalStickSurface_iff.mp hpS, mem_sphericalStickSurface_iff.mp hb, sub_self] at hpol
    linarith
  have hsum_le : ∑ i, w i * (2 * ⟪b - M.anchor i, p - b⟫) + ρ * (2 * ⟪b - Q, p - b⟫) ≤
      -((∑ i, w i) + ρ) * ‖p - b‖ ^ 2 := by
    have hs : ∑ i, w i * (2 * ⟪b - M.anchor i, p - b⟫) ≤ ∑ i, w i * (-‖p - b‖ ^ 2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (two_mul_inner_le_neg_norm_sq_of_mem_beadFeasibleSet hTaut hpF i) (hw i)
    rw [← sum_mul] at hs; rw [hQeq]; linarith
  have hzero : ∑ i, w i * (2 * ⟪b - M.anchor i, p - b⟫) + ρ * (2 * ⟪b - Q, p - b⟫) = 0 := by
    have h1 : ∑ i, w i * (2 * ⟪b - M.anchor i, p - b⟫) + ρ * (2 * ⟪b - Q, p - b⟫) =
        2 * ⟪∑ i, w i • (b - M.anchor i) + ρ • (b - Q), p - b⟫ := by
      rw [inner_add_left, sum_inner, inner_smul_left, RCLike.conj_to_real, mul_add, mul_sum]
      congr 1
      · refine sum_congr rfl fun i _ => ?_; rw [inner_smul_left, RCLike.conj_to_real]; ring
      · ring
    simp [h1, hbal]
  rw [hzero] at hsum_le
  have hsq_le : ((∑ i, w i) + ρ) * ‖p - b‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : ‖p - b‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq_le hsum_pos
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p - b)]))

/-! ### Part 4: Elastic / Rubber Cables, Strict Convexity, and Stability -/

/-- A single-bead elastic/rubber cable framework in `EuclideanSpace ℝ (Fin d)` with fixed anchors,
natural rest lengths `restLen`, and elastic spring constants `stiffness`. -/
@[ext]
structure ElasticBeadFramework (d N : ℕ) where
  /-- Fixed anchor positions in `EuclideanSpace ℝ (Fin d)`. -/
  anchor : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Unstretched natural lengths `ℓ₀ i` of the elastic bands. -/
  restLen : Fin N → ℝ
  /-- Elastic stiffness constants `k i` of the elastic bands. -/
  stiffness : Fin N → ℝ

/-- Open region `{P | ∀ i, restLen i < ‖P - anchor i‖}` on which all elastic cables remain
strictly stretched. -/
def stretchedSet {d N : ℕ} (M : ElasticBeadFramework d N) : Set (EuclideanSpace ℝ (Fin d)) :=
  {P | ∀ i, M.restLen i < ‖P - M.anchor i‖}

/-- Unfolding equation for `stretchedSet`. -/
theorem stretchedSet_def {d N : ℕ} (M : ElasticBeadFramework d N) :
    stretchedSet M = {P | ∀ i, M.restLen i < ‖P - M.anchor i‖} := by rfl

/-- Membership characterization for `stretchedSet`. -/
@[simp, grind =]
theorem mem_stretchedSet_iff {d N : ℕ} {M : ElasticBeadFramework d N}
    {P : EuclideanSpace ℝ (Fin d)} :
    P ∈ stretchedSet M ↔ ∀ i, M.restLen i < ‖P - M.anchor i‖ := by rfl

/-- The stretched-cable region `stretchedSet M` is open. -/
theorem isOpen_stretchedSet {d N : ℕ} (M : ElasticBeadFramework d N) : IsOpen (stretchedSet M) := by
  rw [show stretchedSet M = ⋂ i, {P | M.restLen i < ‖P - M.anchor i‖} by ext P; simp]
  exact isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm

/-- Stretched elastic potential energy `E(P) = ∑ i, (1 / 2) * k i * (‖P - p i‖ - ℓ₀ i) ^ 2`. -/
noncomputable def elasticEnergy {d N : ℕ} (M : ElasticBeadFramework d N)
    (P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, (1 / 2) * M.stiffness i * (‖P - M.anchor i‖ - M.restLen i) ^ 2

/-- Unfolding equation for `elasticEnergy`. -/
theorem elasticEnergy_def {d N : ℕ} (M : ElasticBeadFramework d N)
    (P : EuclideanSpace ℝ (Fin d)) :
    elasticEnergy M P = ∑ i, (1 / 2) * M.stiffness i * (‖P - M.anchor i‖ - M.restLen i) ^ 2 := by
  rfl

/-- Evaluation formula for `elasticEnergy`. -/
@[simp, grind =]
theorem elasticEnergy_apply {d N : ℕ} (M : ElasticBeadFramework d N)
    (P : EuclideanSpace ℝ (Fin d)) :
    elasticEnergy M P = ∑ i, (1 / 2) * M.stiffness i * (‖P - M.anchor i‖ - M.restLen i) ^ 2 := by
  rfl

/-- `elasticEnergy M` is continuous on all of `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_elasticEnergy {d N : ℕ} (M : ElasticBeadFramework d N) :
    Continuous (elasticEnergy M) := by rw [funext (elasticEnergy_apply M)]; fun_prop

/-- Single-cable strict convexity lemma: for any anchor `a` and rest length `ℓ ≥ 0`, the stretched
potential `(‖P - a‖ - ℓ) ^ 2` is strictly convex on every convex set `U` on which `ℓ < ‖P - a‖`. -/
private theorem strictConvexOn_single_cable_energy {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : Convex ℝ U) (hstr : ∀ P ∈ U, ℓ < ‖P - a‖) :
    StrictConvexOn ℝ U (fun P => (‖P - a‖ - ℓ) ^ 2) := by
  refine ⟨hU, fun x hx y hy hxy s t hs ht hst => ?_⟩
  let u := x - a; let v := y - a
  have huv : u ≠ v := fun h => hxy (sub_left_inj.mp h)
  have hcomb : (s • x + t • y) - a = s • u + t • v := by
    rw [← one_smul ℝ a, ← hst, add_smul]; simp [u, v, smul_sub]; abel
  have hc_gt : ℓ < ‖s • u + t • v‖ := hcomb ▸ hstr (s • x + t • y) (hU hx hy hs.le ht.le hst)
  have htri : ‖s • u + t • v‖ ≤ s * ‖u‖ + t * ‖v‖ := (norm_add_le _ _).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le])
  have hquad_id : s * (‖u‖ - ℓ) ^ 2 + t * (‖v‖ - ℓ) ^ 2 -
      (s * (‖u‖ - ℓ) + t * (‖v‖ - ℓ)) ^ 2 = s * t * (‖u‖ - ‖v‖) ^ 2 := by
    rw [show t = 1 - s by linarith]; ring
  have hlin_eq : s * (‖u‖ - ℓ) + t * (‖v‖ - ℓ) = s * ‖u‖ + t * ‖v‖ - ℓ := by
    calc s * (‖u‖ - ℓ) + t * (‖v‖ - ℓ) = s * ‖u‖ + t * ‖v‖ - (s + t) * ℓ := by ring
      _ = s * ‖u‖ + t * ‖v‖ - ℓ := by rw [hst, one_mul]
  change (‖(s • x + t • y) - a‖ - ℓ) ^ 2 < s * (‖x - a‖ - ℓ) ^ 2 + t * (‖y - a‖ - ℓ) ^ 2
  rw [hcomb]
  rcases lt_or_eq_of_le htri with hlt | heq
  · have hpos1 : 0 < ‖s • u + t • v‖ - ℓ := sub_pos.mpr hc_gt
    have hsq_lt : (‖s • u + t • v‖ - ℓ) ^ 2 < (s * (‖u‖ - ℓ) + t * (‖v‖ - ℓ)) ^ 2 := by
      nlinarith
    linarith [hquad_id, show 0 ≤ s * t * (‖u‖ - ‖v‖) ^ 2 by positivity]
  · by_cases hnorm_eq : ‖u‖ = ‖v‖
    · exfalso
      have hnorm_pos : 0 < ‖u‖ := lt_of_le_of_lt hℓ (hstr x hx)
      have heq_norm : ‖s • u + t • v‖ = ‖s • u‖ + ‖t • v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le]; exact heq
      have hcol := norm_add_eq_iff_real.mp heq_norm
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le,
        hnorm_eq, smul_smul, smul_smul, show s * ‖v‖ * t = t * ‖v‖ * s by ring] at hcol
      exact huv (smul_right_injective _ (mul_pos (mul_pos ht (hnorm_eq ▸ hnorm_pos)) hs).ne' hcol)
    · have hprod_pos : 0 < s * t * (‖u‖ - ‖v‖) ^ 2 :=
        mul_pos (mul_pos hs ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hnorm_eq))
      rw [show ‖s • u + t • v‖ - ℓ = s * (‖u‖ - ℓ) + t * (‖v‖ - ℓ) by linarith]
      linarith [hquad_id]

/-- Strict convexity of the elastic potential energy `E(P)`: whenever `N ≥ 1`, natural rest lengths
are nonnegative, and spring constants are strictly positive, `elasticEnergy M` is strictly convex on
every convex subset `U ⊆ stretchedSet M` on which all cables stay stretched. -/
theorem strictConvexOn_elasticEnergy {d N : ℕ} (hN : 0 < N) (M : ElasticBeadFramework d N)
    (hℓ : ∀ i, 0 ≤ M.restLen i) (hk : ∀ i, 0 < M.stiffness i)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : Convex ℝ U) (hUstr : U ⊆ stretchedSet M) :
    StrictConvexOn ℝ U (elasticEnergy M) := by
  refine ⟨hU, fun x hx y hy hxy s t hs ht hst => ?_⟩
  simp only [elasticEnergy_apply, smul_eq_mul]; rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, mem_univ _⟩ fun i _ => ?_
  have hlt := (strictConvexOn_single_cable_energy (M.anchor i) (hℓ i) hU fun P hP =>
    mem_stretchedSet_iff.mp (hUstr hP) i).2 hx hy hxy hs ht hst
  dsimp only at hlt; simp only [smul_eq_mul] at hlt
  linarith [mul_lt_mul_of_pos_left hlt (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (hk i))]

/-- Global existence of a minimum-energy configuration `P₀` for any anchored elastic cable system
with `N ≥ 1` and strictly positive spring constants. -/
theorem exists_isMinOn_univ_elasticEnergy {d N : ℕ} (hN : 0 < N)
    (M : ElasticBeadFramework d N) (hk : ∀ i, 0 < M.stiffness i) :
    ∃ P₀ : EuclideanSpace ℝ (Fin d), IsMinOn (elasticEnergy M) Set.univ P₀ := by
  let i₀ : Fin N := ⟨0, hN⟩; have hki₀ : 0 < M.stiffness i₀ := hk i₀
  let E₀ : ℝ := elasticEnergy M (M.anchor i₀)
  let R : ℝ := |M.restLen i₀| + √(2 * max E₀ 0 / M.stiffness i₀) + 1
  have hR_nn : 0 ≤ R := by positivity
  obtain ⟨P₀, _, hP₀_min⟩ := (isCompact_closedBall (M.anchor i₀) R).exists_isMinOn
    ⟨M.anchor i₀, Metric.mem_closedBall_self hR_nn⟩ (continuous_elasticEnergy M).continuousOn
  refine ⟨P₀, fun P _ => ?_⟩
  by_cases hP : P ∈ Metric.closedBall (M.anchor i₀) R
  · exact hP₀_min hP
  · have hP₀_le_E₀ : elasticEnergy M P₀ ≤ E₀ := hP₀_min (Metric.mem_closedBall_self hR_nn)
    have hdist_gt : R < ‖P - M.anchor i₀‖ := by
      rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hP
    have hsub_gt : √(2 * max E₀ 0 / M.stiffness i₀) < ‖P - M.anchor i₀‖ - M.restLen i₀ := by
      linarith [le_abs_self (M.restLen i₀)]
    have hsq_gt : 2 * max E₀ 0 / M.stiffness i₀ < (‖P - M.anchor i₀‖ - M.restLen i₀) ^ 2 := by
      have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) (le_trans (Real.sqrt_nonneg _) hsub_gt.le)).mpr
        hsub_gt
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hterm_gt : E₀ < (1 / 2) * M.stiffness i₀ * (‖P - M.anchor i₀‖ - M.restLen i₀) ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left hsq_gt hki₀
      rw [mul_div_cancel₀ _ hki₀.ne'] at h1; linarith [le_max_left E₀ 0]
    have hsingle_le : (1 / 2) * M.stiffness i₀ * (‖P - M.anchor i₀‖ - M.restLen i₀) ^ 2 ≤
        elasticEnergy M P := by
      rw [elasticEnergy_apply]
      exact single_le_sum (f := fun i =>
        (1 / 2) * M.stiffness i * (‖P - M.anchor i‖ - M.restLen i) ^ 2)
        (fun i _ => mul_nonneg (mul_nonneg (by norm_num) (hk i).le) (sq_nonneg _)) (mem_univ i₀)
    exact (hP₀_le_E₀.trans_lt hterm_gt).le.trans hsingle_le

/-- Elastic stability and uniqueness of equilibrium: on any convex stretched region
`U ⊆ stretchedSet M`, a minimizer `P₀ ∈ U` of `elasticEnergy M` is strictly minimal
(`elasticEnergy M P₀ < elasticEnergy M P` for all `P ∈ U` with `P ≠ P₀`), hence unique. -/
theorem elasticEnergy_strict_min_on_convex_stretched {d N : ℕ} (hN : 0 < N)
    (M : ElasticBeadFramework d N) (hℓ : ∀ i, 0 ≤ M.restLen i) (hk : ∀ i, 0 < M.stiffness i)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : Convex ℝ U) (hUstr : U ⊆ stretchedSet M)
    {P₀ P : EuclideanSpace ℝ (Fin d)} (hP₀ : P₀ ∈ U) (hmin : IsMinOn (elasticEnergy M) U P₀)
    (hP : P ∈ U) (hne : P ≠ P₀) :
    elasticEnergy M P₀ < elasticEnergy M P := by
  by_contra hnot_lt; push Not at hnot_lt
  have hsc2 := (strictConvexOn_elasticEnergy hN M hℓ hk hU hUstr).2
  have hmid_mem : (1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • P ∈ U :=
    hU hP₀ hP (by norm_num) (by norm_num) (by norm_num)
  have hmid_lt := hsc2 hP₀ hP hne.symm (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hle : elasticEnergy M P₀ ≤ elasticEnergy M ((1 / 2 : ℝ) • P₀ + (1 / 2 : ℝ) • P) :=
    hmin hmid_mem
  simp only [smul_eq_mul] at hmid_lt; linarith

/-- Magnitude of cable tension `k i * (1 - ℓ₀ i / ‖P - p i‖)` (force density) in cable `i` at
bead position `P`. -/
noncomputable def elasticForceDensity {d N : ℕ} (M : ElasticBeadFramework d N)
    (P : EuclideanSpace ℝ (Fin d)) (i : Fin N) : ℝ :=
  M.stiffness i * (1 - M.restLen i / ‖P - M.anchor i‖)

/-- Unfolding equation for `elasticForceDensity`. -/
theorem elasticForceDensity_def {d N : ℕ} (M : ElasticBeadFramework d N)
    (P : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    elasticForceDensity M P i = M.stiffness i * (1 - M.restLen i / ‖P - M.anchor i‖) := by rfl

/-- Evaluation formula for `elasticForceDensity`. -/
@[simp, grind =]
theorem elasticForceDensity_apply {d N : ℕ} (M : ElasticBeadFramework d N)
    (P : EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    elasticForceDensity M P i = M.stiffness i * (1 - M.restLen i / ‖P - M.anchor i‖) := by rfl

/-- Net elastic restoring force `∑ i, k i * (1 - ℓ₀ i / ‖P - p i‖) • (p i - P)` acting on the bead
at position `P`. -/
noncomputable def elasticRestoringForce {d N : ℕ} (M : ElasticBeadFramework d N)
    (P : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i, elasticForceDensity M P i • (M.anchor i - P)

/-- Unfolding equation for `elasticRestoringForce`. -/
theorem elasticRestoringForce_def {d N : ℕ} (M : ElasticBeadFramework d N)
    (P : EuclideanSpace ℝ (Fin d)) :
    elasticRestoringForce M P = ∑ i, elasticForceDensity M P i • (M.anchor i - P) := by rfl

/-- Stretch-for-tension equivalence: at any bead position `P` distinct from `anchor i` with
`stiffness i > 0`, the elastic force density in cable `i` is strictly positive if and only if the
band is stretched beyond its rest length (`restLen i < ‖P - anchor i‖`). -/
theorem elasticForceDensity_pos_iff_stretched {d N : ℕ} (M : ElasticBeadFramework d N)
    {P : EuclideanSpace ℝ (Fin d)} {i : Fin N}
    (hk : 0 < M.stiffness i) (hne : P ≠ M.anchor i) :
    0 < elasticForceDensity M P i ↔ M.restLen i < ‖P - M.anchor i‖ := by
  have hnorm_pos : 0 < ‖P - M.anchor i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [elasticForceDensity_apply, mul_pos_iff_of_pos_left hk, sub_pos, div_lt_one hnorm_pos]

/-- Exact Fréchet derivative of `elasticEnergy M` at any point `P₀` distinct from all anchors. -/
theorem hasFDerivAt_elasticEnergy {d N : ℕ} (M : ElasticBeadFramework d N)
    {P₀ : EuclideanSpace ℝ (Fin d)} (hne : ∀ i, P₀ ≠ M.anchor i) :
    HasFDerivAt (elasticEnergy M)
      (∑ i, elasticForceDensity M P₀ i • innerSL ℝ (P₀ - M.anchor i)) P₀ := by
  rw [funext (elasticEnergy_apply M)]; refine HasFDerivAt.fun_sum fun i _ => ?_
  have hnorm_pos : 0 < ‖P₀ - M.anchor i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne i))
  have hd_sq : HasFDerivAt (fun P => ‖P - M.anchor i‖ ^ 2)
      (2 • innerSL ℝ (P₀ - M.anchor i)) P₀ := by
    simpa using ((hasFDerivAt_id P₀).sub_const (M.anchor i)).norm_sq
  have hd_sqrt := hd_sq.sqrt (pow_ne_zero 2 hnorm_pos.ne')
  rw [show (fun P : EuclideanSpace ℝ (Fin d) => √(‖P - M.anchor i‖ ^ 2)) =
      fun P => ‖P - M.anchor i‖ by ext P; exact Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq hnorm_pos.le] at hd_sqrt
  have hd_quad : HasDerivAt (fun r : ℝ => (1 / 2) * M.stiffness i * (r - M.restLen i) ^ 2)
      (M.stiffness i * (‖P₀ - M.anchor i‖ - M.restLen i)) ‖P₀ - M.anchor i‖ := by
    convert HasDerivAt.const_mul ((1 / 2) * M.stiffness i)
      (((hasDerivAt_id ‖P₀ - M.anchor i‖).sub_const (M.restLen i)).pow 2) using 1
    · ext r; simp
    · simp; ring
  have hd_eq : (M.stiffness i * (‖P₀ - M.anchor i‖ - M.restLen i)) •
      ((1 / (2 * ‖P₀ - M.anchor i‖)) • (2 : ℕ) • innerSL ℝ (P₀ - M.anchor i)) =
      elasticForceDensity M P₀ i • innerSL ℝ (P₀ - M.anchor i) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul, smul_smul]
    congr 1; rw [elasticForceDensity_apply]; field_simp [hnorm_pos.ne']; simp
  rw [← hd_eq]
  change HasFDerivAt ((fun r : ℝ => (1 / 2) * M.stiffness i * (r - M.restLen i) ^ 2) ∘
    fun P => ‖P - M.anchor i‖) _ P₀
  exact hd_quad.comp_hasFDerivAt P₀ hd_sqrt

/-- Static tension balance at a minimum-energy equilibrium: at any local minimizer `P₀` of
`elasticEnergy M` in `stretchedSet M` (with `restLen i ≥ 0` and `stiffness i > 0`), every elastic
cable has strictly positive tension and the net restoring force vanishes. -/
theorem elasticRestoringForce_eq_zero_of_isLocalMin {d N : ℕ} (M : ElasticBeadFramework d N)
    (hℓ : ∀ i, 0 ≤ M.restLen i) (hk : ∀ i, 0 < M.stiffness i)
    {P₀ : EuclideanSpace ℝ (Fin d)} (hstr : P₀ ∈ stretchedSet M)
    (hmin : IsLocalMin (elasticEnergy M) P₀) :
    (∀ i, 0 < elasticForceDensity M P₀ i) ∧ elasticRestoringForce M P₀ = 0 := by
  have hne : ∀ i, P₀ ≠ M.anchor i := fun i h => by
    have hi := mem_stretchedSet_iff.mp hstr i; rw [h, sub_self, norm_zero] at hi; linarith [hℓ i]
  have hpos : ∀ i, 0 < elasticForceDensity M P₀ i := fun i =>
    (elasticForceDensity_pos_iff_stretched M (hk i) (hne i)).mpr (mem_stretchedSet_iff.mp hstr i)
  have hfderiv_zero := hmin.hasFDerivAt_eq_zero (hasFDerivAt_elasticEnergy M hne)
  refine ⟨hpos, ?_⟩
  let F := elasticRestoringForce M P₀
  have hinner : ⟪F, F⟫ = 0 := by
    have happ := ContinuousLinearMap.ext_iff.mp hfderiv_zero F
    simp only [sum_apply, smul_apply, zero_apply, innerSL_apply_apply, smul_eq_mul] at happ
    have h1 : ⟪F, F⟫ = ∑ i, elasticForceDensity M P₀ i * ⟪M.anchor i - P₀, F⟫ := by
      calc ⟪F, F⟫ = ⟪∑ i, elasticForceDensity M P₀ i • (M.anchor i - P₀), F⟫ := rfl
        _ = ∑ i, elasticForceDensity M P₀ i * ⟪M.anchor i - P₀, F⟫ := by
          simp [sum_inner, inner_smul_left]
    have hneg : ∑ i, elasticForceDensity M P₀ i * ⟪P₀ - M.anchor i, F⟫ = -⟪F, F⟫ := by
      rw [h1, ← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_
      rw [show P₀ - M.anchor i = -(M.anchor i - P₀) by abel, inner_neg_left]; ring
    linarith
  exact inner_self_eq_zero.mp hinner

/-- Closed-form stiffness-weighted equilibrium position `P₀ = (∑ i, k i)⁻¹ • ∑ i, k i • p i`
of a zero-rest-length Hookean rubber-band system (`restLen = 0`). -/
noncomputable def hookeanEquilibrium {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d))
    (k : Fin N → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (∑ i, k i)⁻¹ • ∑ i, k i • p i

/-- Unfolding equation for `hookeanEquilibrium`. -/
theorem hookeanEquilibrium_def {d N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin N → ℝ) :
    hookeanEquilibrium p k = (∑ i, k i)⁻¹ • ∑ i, k i • p i := by rfl

/-- Exact quadratic completion-of-squares identity around `hookeanEquilibrium p k`: for any `P`,
`E(P) = E(P₀) + (1 / 2) * (∑ i, k i) * ‖P - P₀‖ ^ 2`, showing directly that `P₀` is the unique
global minimizer and that moving `P` off `P₀` creates a strictly quadratic restoring well. -/
theorem hookean_elasticEnergy_eq_min_add_quad {d N : ℕ} (hN : 0 < N)
    (p : Fin N → EuclideanSpace ℝ (Fin d)) {k : Fin N → ℝ} (hk : ∀ i, 0 < k i)
    (P : EuclideanSpace ℝ (Fin d)) :
    let M : ElasticBeadFramework d N := ⟨p, 0, k⟩
    let P₀ := hookeanEquilibrium p k
    elasticEnergy M P = elasticEnergy M P₀ + (1 / 2) * (∑ i, k i) * ‖P - P₀‖ ^ 2 := by
  intro M P₀
  have hK : 0 < ∑ i, k i := sum_pos (fun i _ => hk i) ⟨⟨0, hN⟩, mem_univ _⟩
  have hbal : ∑ i, k i • (P₀ - p i) = 0 := by
    calc ∑ i, k i • (P₀ - p i) = (∑ i, k i) • P₀ - ∑ i, k i • p i := by
          simp [smul_sub, sum_sub_distrib, ← sum_smul]
      _ = 0 := by simp [P₀, hookeanEquilibrium_def, smul_inv_smul₀ hK.ne']
  have hcross : ∑ i, k i * ⟪P₀ - p i, P - P₀⟫ = 0 := by
    have h1 : ∑ i, k i * ⟪P₀ - p i, P - P₀⟫ = ⟪∑ i, k i • (P₀ - p i), P - P₀⟫ := by
      simp [sum_inner, inner_smul_left]
    simp [h1, hbal]
  simp only [elasticEnergy_apply, M, Pi.zero_apply, sub_zero]
  have hterm : ∀ i ∈ (univ : Finset (Fin N)),
      (1 / 2) * k i * ‖P - p i‖ ^ 2 = (1 / 2) * k i * ‖P₀ - p i‖ ^ 2 +
        (1 / 2) * k i * ‖P - P₀‖ ^ 2 + k i * ⟪P₀ - p i, P - P₀⟫ := fun i _ => by
    have hmul := congr_arg (fun r => (1 / 2) * k i * r) (norm_sub_anchor_sq_eq (p i) P₀ P)
    linarith
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, hcross, add_zero]
  congr 1; rw [← sum_mul]; congr 1; rw [mul_sum]

/-- Structural stability under anchor perturbations: moving any anchor `p i` by at most `δ` moves
the equilibrium `hookeanEquilibrium p k` by at most `δ` (`1`-Lipschitz in the supremum anchor
perturbation). -/
theorem hookeanEquilibrium_lipschitz_anchor {d N : ℕ} (hN : 0 < N)
    (p p' : Fin N → EuclideanSpace ℝ (Fin d)) {k : Fin N → ℝ} (hk : ∀ i, 0 < k i) :
    ‖hookeanEquilibrium p k - hookeanEquilibrium p' k‖ ≤
      univ.sup' ⟨⟨0, hN⟩, mem_univ _⟩ (fun i => ‖p i - p' i‖) := by
  have hK : 0 < ∑ i, k i := sum_pos (fun i _ => hk i) ⟨⟨0, hN⟩, mem_univ _⟩
  let Msup := univ.sup' ⟨⟨0, hN⟩, mem_univ _⟩ (fun i => ‖p i - p' i‖)
  rw [hookeanEquilibrium_def, hookeanEquilibrium_def, ← smul_sub, ← sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hK.le)]
  have hsum_norm : ‖∑ i, (k i • p i - k i • p' i)‖ ≤ (∑ i, k i) * Msup := by
    calc ‖∑ i, (k i • p i - k i • p' i)‖ ≤ ∑ i, ‖k i • (p i - p' i)‖ := by
          simpa [smul_sub] using norm_sum_le univ (fun i => k i • p i - k i • p' i)
      _ = ∑ i, k i * ‖p i - p' i‖ :=
          sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_of_nonneg (hk i).le]
      _ ≤ ∑ i, k i * Msup := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => ‖p j - p' j‖) hi) (hk i).le
      _ = (∑ i, k i) * Msup := (sum_mul _ _ _).symm
  exact (mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hK.le)).trans_eq
    (inv_mul_cancel_left₀ hK.ne' Msup)

/-- Structural stability under simultaneous anchor and elastic-constant perturbations: explicit
quantitative bound on `‖P₀(p, k) - P₀(p', k')‖` in terms of anchor shifts `‖p i - p' i‖` and
stiffness shifts `|k i - k' i|`. -/
theorem hookeanEquilibrium_perturbation_bound {d N : ℕ} (hN : 0 < N)
    (p p' : Fin N → EuclideanSpace ℝ (Fin d))
    {k k' : Fin N → ℝ} (hk : ∀ i, 0 < k i) (hk' : ∀ i, 0 < k' i) :
    ‖hookeanEquilibrium p k - hookeanEquilibrium p' k'‖ ≤
      univ.sup' ⟨⟨0, hN⟩, mem_univ _⟩ (fun i => ‖p i - p' i‖) +
        (∑ i, k' i)⁻¹ * ∑ i, |k i - k' i| * ‖p' i - hookeanEquilibrium p' k‖ := by
  have hK' : 0 < ∑ i, k' i := sum_pos (fun i _ => hk' i) ⟨⟨0, hN⟩, mem_univ _⟩
  let Q := hookeanEquilibrium p' k
  have hbalQ : ∑ i, k i • (p' i - Q) = 0 := by
    calc ∑ i, k i • (p' i - Q) = ∑ i, k i • p' i - (∑ i, k i) • Q := by
          simp [smul_sub, sum_sub_distrib, ← sum_smul]
      _ = 0 := by
          have hK : 0 < ∑ i, k i := sum_pos (fun i _ => hk i) ⟨⟨0, hN⟩, mem_univ _⟩
          simp [Q, hookeanEquilibrium_def, smul_inv_smul₀ hK.ne']
  have hstiff_diff : Q - hookeanEquilibrium p' k' =
      (∑ i, k' i)⁻¹ • ∑ i, (k' i - k i) • (Q - p' i) := by
    have h1 : (∑ i, k' i) • (Q - hookeanEquilibrium p' k') =
        ∑ i, (k' i - k i) • (Q - p' i) := by
      calc
        (∑ i, k' i) • (Q - hookeanEquilibrium p' k') = (∑ i, k' i) • Q - ∑ i, k' i • p' i := by
          rw [smul_sub, hookeanEquilibrium_def, smul_inv_smul₀ hK'.ne']
        _ = ∑ i, k' i • (Q - p' i) := by simp [smul_sub, sum_sub_distrib, ← sum_smul]
        _ = ∑ i, k' i • (Q - p' i) + ∑ i, k i • (p' i - Q) := by rw [hbalQ, add_zero]
        _ = ∑ i, (k' i - k i) • (Q - p' i) := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
          rw [show p' i - Q = -(Q - p' i) by abel, smul_neg, sub_smul]; abel
    rw [← h1, inv_smul_smul₀ hK'.ne']
  have hstiff_bound : ‖Q - hookeanEquilibrium p' k'‖ ≤
      (∑ i, k' i)⁻¹ * ∑ i, |k i - k' i| * ‖p' i - Q‖ := by
    rw [hstiff_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK'.le)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (inv_nonneg.mpr hK'.le)
    exact sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, norm_sub_rev]
  calc ‖hookeanEquilibrium p k - hookeanEquilibrium p' k'‖ =
        ‖(hookeanEquilibrium p k - Q) + (Q - hookeanEquilibrium p' k')‖ := by congr 1; abel
    _ ≤ ‖hookeanEquilibrium p k - Q‖ + ‖Q - hookeanEquilibrium p' k'‖ := norm_add_le _ _
    _ ≤ univ.sup' ⟨⟨0, hN⟩, mem_univ _⟩ (fun i => ‖p i - p' i‖) +
          (∑ i, k' i)⁻¹ * ∑ i, |k i - k' i| * ‖p' i - Q‖ :=
      add_le_add (hookeanEquilibrium_lipschitz_anchor hN p p' hk) hstiff_bound

end Papers.arxiv_2101_09616
