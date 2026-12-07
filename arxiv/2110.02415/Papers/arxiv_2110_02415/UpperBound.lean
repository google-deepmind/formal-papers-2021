module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Marinov, "Exponentially sized
   pointsets with angles less than 61 degrees", arXiv:2110.02415 (v2),
   https://arxiv.org/abs/2110.02415. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.RankinPacking
public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2110_02415.Defs

import PaperLib.Geometry.Convex.Jung
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Spherical Cap Packing, Jung Radial Projection, and the Exponential Upper Bound

This module formalizes Section 4 and the exponential upper bound for $\alpha = \pi / 3 + c$ from
Section 1 of Miroslav Marinov, *Exponentially sized pointsets with angles less than 61 degrees*
(`arXiv:2110.02415v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_02415.hypersphericalCap`,
  `Papers.arxiv_2110_02415.hypersphericalCap_eq_closedSphericalCap`: hyperspherical cap
  $C(P, \alpha) = \{Q \in \mathbb{S}^{d-1} \mid \angle P 0 Q \le \alpha\}$ on the unit sphere in
  $\mathbb{R}^d$ and its identification with `Metric.closedSphericalCap P (Real.cos α)` for
  $\alpha \in [0, \pi]$.
- `Papers.arxiv_2110_02415.card_le_rankinCapBound_of_disjoint_hypersphericalCap`,
  `Papers.arxiv_2110_02415.rankin_hypersphericalCap_packing`: Rankin's spherical cap packing
  upper bound and high-dimensional asymptotic equivalence for pairwise disjoint hyperspherical caps
  of angular radius $\alpha \in (0, \pi / 4)$.
- `Papers.arxiv_2110_02415.eventually_card_halfSqrtTwoSphere_le_div_sub_one`,
  `Papers.arxiv_2110_02415.eventually_card_halfSqrtTwoSphere_lt`,
  `Papers.arxiv_2110_02415.eventually_card_halfSqrtTwoSphere_le`: high-dimensional cardinality
  bounds $d^2 (1 - y)^{1 - d}$ and $d^2 (1 - y)^{-d}$ for pointsets on the sphere of radius
  $1 / \sqrt{2}$ with pairwise distances strictly exceeding $1 - y$.
- `Papers.arxiv_2110_02415.exists_closedBall_jung_of_diam_le`,
  `Papers.arxiv_2110_02415.exists_closedBall_jung`: Jung's enclosing-ball bound covering any
  subset of $\mathbb{R}^d$ of diameter $1$ by a closed ball of radius $\sqrt{d / (2(d + 1))}$.
- `Papers.arxiv_2110_02415.dist_lt_dist_of_isosceles_segment_of_ne`,
  `Papers.arxiv_2110_02415.dist_le_dist_of_isosceles_segment`,
  `Papers.arxiv_2110_02415.dist_lt_dist_of_isosceles_openSegment`,
  `Papers.arxiv_2110_02415.not_dist_lt_dist_of_isosceles_segment_at_endpoints`,
  `Papers.arxiv_2110_02415.exists_isosceles_openSegment_witness_finTwo`: the isosceles-triangle
  segment comparison inequality $|AB| > |MN|$ whenever $M \in AC$, $N \in BC$, and
  $|MN| > |AC| = |BC|$ (with the simultaneous-endpoint counterexample $M = A, N = B$ and the
  weak closed-segment inequality), together with a concrete planar witness.
- `Papers.arxiv_2110_02415.sin_pi_div_three_sub_two_div_ge`,
  `Papers.arxiv_2110_02415.dist_ge_sq_of_isMaxAngleLe_of_diam_eq_one`: the Sine-Law ratio bound
  $\sin(\pi / 3 - 2c) / \sin(\pi / 3 + c) \ge 1 - 1.744 c$ on $(0, 0.024)$ and the resulting
  minimum pairwise distance bound $(1 - 1.744 c)^2 > 1 - 3.488 c > 1 / \sqrt{2}$ in diameter-$1$
  bounded-angle pointsets.
- `Papers.arxiv_2110_02415.eventually_maxAngleCard_lt_upper`,
  `Papers.arxiv_2110_02415.eventually_strictMaxAngleCard_lt_upper`,
  `Papers.arxiv_2110_02415.pi_div_180_mem_Ioo_upper`,
  `Papers.arxiv_2110_02415.eventually_maxAngleCard_sixty_one_deg_lt`,
  `Papers.arxiv_2110_02415.eventually_strictMaxAngleCard_sixty_one_deg_lt`: the exponential upper
  bounds $g_{\pi / 3 + c}(d) < (1 + 3.75 c)^d$ and $f_{\pi / 3 + c}(d) < (1 + 3.75 c)^d$ for every
  $c \in (0, 0.02)$ and all sufficiently large $d$, together with the $61^\circ$ specialization
  $c = \pi / 180$.

## Source correspondence

- Section 1, `\label{theorem:exp-upper-bound}` (`main.tex:204–208`, proved at `main.tex:373–387`):
  `eventually_strictMaxAngleCard_lt_upper`, `eventually_maxAngleCard_lt_upper`,
  `sin_pi_div_three_sub_two_div_ge`, `dist_ge_sq_of_isMaxAngleLe_of_diam_eq_one`,
  `pi_div_180_mem_Ioo_upper`, `eventually_maxAngleCard_sixty_one_deg_lt`,
  `eventually_strictMaxAngleCard_sixty_one_deg_lt`.
- Section 4 (`main.tex:342`): `hypersphericalCap`, `hypersphericalCap_def`,
  `mem_hypersphericalCap`, `hypersphericalCap_eq_closedSphericalCap`.
- Section 4, `\label{theorem:Rankin-packing}` (`main.tex:344–347`):
  `card_le_rankinCapBound_of_disjoint_hypersphericalCap`, `rankin_hypersphericalCap_packing`.
- Section 4, `\label{corollary:kissing}` (`main.tex:348–355`):
  `eventually_card_halfSqrtTwoSphere_le_div_sub_one`, `eventually_card_halfSqrtTwoSphere_lt`,
  `eventually_card_halfSqrtTwoSphere_le`.
- Section 4, `\label{theorem:Jung}` (`main.tex:358–361`):
  `exists_closedBall_jung_of_diam_le`, `exists_closedBall_jung`.
- Section 4, `\label{lemma:triangle-sozopol}` (`main.tex:364–369`):
  `dist_lt_dist_of_isosceles_segment_of_ne`, `dist_le_dist_of_isosceles_segment`,
  `dist_lt_dist_of_isosceles_openSegment`,
  `not_dist_lt_dist_of_isosceles_segment_at_endpoints`,
  `exists_isosceles_openSegment_witness_finTwo`.

## Formalization Notes

See `README.md#formalization-notes`: Lemma 4.4 requires
strict interiority / non-coincidence (`M ≠ A ∨ N ≠ B`, satisfied in the paper's radial
projection) because the simultaneous-endpoint case $M = A, N = B$ yields $|MN| = |AB|$
(`not_dist_lt_dist_of_isosceles_segment_at_endpoints`).
-/

public section

namespace Papers.arxiv_2110_02415

open Filter Metric Set
open scoped Asymptotics EuclideanGeometry Finset RealInnerProductSpace Topology

/-! ### Hyperspherical Caps and Rankin's Packing Bound -/

/-- The hyperspherical cap $C(P, \alpha)$ on the unit sphere $\mathbb{S}^{d-1} \subseteq
\mathbb{R}^d$ with center $P$ and angular radius $\alpha$, consisting of all unit vectors $Q$
satisfying $\angle P 0 Q \le \alpha$. -/
def hypersphericalCap {d : ℕ} (P : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (α : ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {Q | ∠ (P : EuclideanSpace ℝ (Fin d)) 0 (Q : EuclideanSpace ℝ (Fin d)) ≤ α}

/-- Definitional unfolding of `hypersphericalCap`. -/
theorem hypersphericalCap_def {d : ℕ} (P : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (α : ℝ) :
    hypersphericalCap P α =
      {Q : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ∠ (P : EuclideanSpace ℝ (Fin d)) 0 (Q : EuclideanSpace ℝ (Fin d)) ≤ α} := by
  rfl

/-- Membership criterion for `hypersphericalCap`. -/
@[simp, grind =]
theorem mem_hypersphericalCap {d : ℕ} {P Q : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} {α : ℝ} :
    Q ∈ hypersphericalCap P α ↔
      ∠ (P : EuclideanSpace ℝ (Fin d)) 0 (Q : EuclideanSpace ℝ (Fin d)) ≤ α := by
  rfl

/-- For every angular radius $\alpha \in [0, \pi]$, the hyperspherical cap $C(P, \alpha)$ coincides
with the closed spherical cap `Metric.closedSphericalCap P (Real.cos α)` defined by inner-product
height $\cos \alpha$. -/
theorem hypersphericalCap_eq_closedSphericalCap {d : ℕ}
    (P : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {α : ℝ} (hα : α ∈ Icc 0 Real.pi) :
    hypersphericalCap P α =
      closedSphericalCap (P : EuclideanSpace ℝ (Fin d)) (Real.cos α) := by
  ext Q
  rw [mem_hypersphericalCap, mem_closedSphericalCap]
  have hangle_eq :
      ∠ (P : EuclideanSpace ℝ (Fin d)) 0 (Q : EuclideanSpace ℝ (Fin d)) =
        InnerProductGeometry.angle (P : EuclideanSpace ℝ (Fin d))
          (Q : EuclideanSpace ℝ (Fin d)) := by
    simp [EuclideanGeometry.angle]
  rw [hangle_eq]
  have hcos_eq :
      Real.cos (InnerProductGeometry.angle (P : EuclideanSpace ℝ (Fin d))
          (Q : EuclideanSpace ℝ (Fin d))) =
        ⟪(Q : EuclideanSpace ℝ (Fin d)), (P : EuclideanSpace ℝ (Fin d))⟫ := by
    rw [InnerProductGeometry.cos_angle, norm_eq_of_mem_sphere P, norm_eq_of_mem_sphere Q,
      mul_one, div_one, real_inner_comm]
  have hθ_mem :
      InnerProductGeometry.angle (P : EuclideanSpace ℝ (Fin d))
          (Q : EuclideanSpace ℝ (Fin d)) ∈ Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  rw [← hcos_eq]
  exact (Real.strictAntiOn_cos.le_iff_ge hα hθ_mem).symm

/-- For $\alpha \in (0, \pi / 4)$, any finite family of pairwise disjoint hyperspherical caps of
angular radius $\alpha$ on $\mathbb{S}^{d-1}$ has cardinality at most
`Metric.rankinCapBound α d`. -/
theorem card_le_rankinCapBound_of_disjoint_hypersphericalCap {α : ℝ}
    (hα : α ∈ Ioo 0 (Real.pi / 4)) {d : ℕ}
    (S : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (hS : (S : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).PairwiseDisjoint
      fun P ↦ hypersphericalCap P α) :
    (#S : ℝ) ≤ rankinCapBound α d := by
  have hα_Icc : α ∈ Icc 0 Real.pi := ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩
  refine card_le_rankinCapBound hα S ?_
  simpa only [← hypersphericalCap_eq_closedSphericalCap _ hα_Icc] using hS

/-- **Rankin's Hyperspherical Cap Packing Bound**: for fixed $\alpha \in (0, \pi / 4)$, every
finite family of pairwise disjoint hyperspherical caps of angular radius $\alpha$ on
$\mathbb{S}^{d-1}$ has cardinality at most `Metric.rankinCapBound α d`, where
`Metric.rankinCapBound α` is asymptotically equivalent as $d \to \infty$ to
$\sqrt{\pi d^3 \cos(2\alpha) / 2} / (\sqrt{2} \sin \alpha)^{d - 1}$. -/
theorem rankin_hypersphericalCap_packing {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 4)) :
    (rankinCapBound α ~[Filter.atTop] fun d : ℕ ↦
        Real.sqrt (Real.pi * (d : ℝ) ^ 3 * Real.cos (2 * α) / 2) /
          (Real.sqrt 2 * Real.sin α) ^ (d - 1)) ∧
      ∀ {d : ℕ} (S : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)),
        (S : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).PairwiseDisjoint
          (fun P ↦ hypersphericalCap P α) →
        (#S : ℝ) ≤ rankinCapBound α d :=
  ⟨rankinCapBound_isEquivalent hα,
    fun S hS ↦ card_le_rankinCapBound_of_disjoint_hypersphericalCap hα S hS⟩

/-! ### High-Dimensional Separation Bound on the Sphere of Radius $1 / \sqrt{2}$ -/

private lemma arcsin_one_sub_div_sqrt_two_spec {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    let α := Real.arcsin ((1 - y) / Real.sqrt 2)
    α ∈ Ioo 0 (Real.pi / 4) ∧
      Real.sqrt 2 * Real.sin α = 1 - y ∧
      Real.cos (2 * α) = 1 - (1 - y) ^ 2 := by
  dsimp only
  set α : ℝ := Real.arcsin ((1 - y) / Real.sqrt 2)
  have h1my_pos : 0 < 1 - y := sub_pos.mpr hy.2
  have h1my_lt : 1 - y < 1 := by linarith [hy.1]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have harg_pos : 0 < (1 - y) / Real.sqrt 2 := div_pos h1my_pos hsqrt2_pos
  have hsin_pi4 : Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.sin_pi_div_four]; field_simp [hsqrt2_pos.ne']; rw [Real.sq_sqrt two_pos.le]
  have harg_lt : (1 - y) / Real.sqrt 2 < Real.sin (Real.pi / 4) := by
    rw [hsin_pi4]; exact div_lt_div_of_pos_right h1my_lt hsqrt2_pos
  have harg_le_one : (1 - y) / Real.sqrt 2 ≤ 1 := by
    linarith [harg_lt, Real.sin_le_one (Real.pi / 4)]
  have hα : α ∈ Ioo 0 (Real.pi / 4) := ⟨Real.arcsin_pos.mpr harg_pos, by
    have hlt := Real.arcsin_lt_arcsin (by linarith) harg_lt (Real.sin_le_one _)
    rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hlt⟩
  have hsin_α : Real.sin α = (1 - y) / Real.sqrt 2 := Real.sin_arcsin (by linarith) harg_le_one
  refine ⟨hα, by rw [hsin_α, mul_div_cancel₀ _ hsqrt2_pos.ne'], ?_⟩
  have hsq := Real.sin_sq_add_cos_sq α
  have hsin_sq : Real.sin α ^ 2 = (1 - y) ^ 2 / 2 := by
    rw [hsin_α, div_pow, Real.sq_sqrt two_pos.le]
  rw [Real.cos_two_mul]
  linarith

private lemma card_halfSqrtTwoSphere_le_rankinCapBound {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS_sphere : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ sphere 0 (1 / Real.sqrt 2))
    (hS_dist : ∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ ≠ P₂ → 1 - y < dist P₁ P₂) :
    (#S : ℝ) ≤ rankinCapBound (Real.arcsin ((1 - y) / Real.sqrt 2)) d := by
  classical
  set α : ℝ := Real.arcsin ((1 - y) / Real.sqrt 2)
  obtain ⟨hα, -, hcos_2α⟩ := arcsin_one_sub_div_sqrt_two_spec hy
  have h1my_pos : 0 < 1 - y := sub_pos.mpr hy.2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  let q : {P // P ∈ S} → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun P ↦
    ⟨Real.sqrt 2 • (P : EuclideanSpace ℝ (Fin d)), by
      have hP : ‖(P : EuclideanSpace ℝ (Fin d))‖ = 1 / Real.sqrt 2 :=
        mem_sphere_zero_iff_norm.mp (hS_sphere P.2)
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hsqrt2_pos.le, hP,
        mul_one_div_cancel hsqrt2_pos.ne']⟩
  have hq_inj : Function.Injective q := fun P₁ P₂ h ↦
    Subtype.ext (smul_right_injective _ hsqrt2_pos.ne' (Subtype.ext_iff.mp h))
  let T : Finset (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := Finset.univ.map ⟨q, hq_inj⟩
  have hcard : #T = #S := by simp [T]
  rw [← hcard]
  refine card_le_rankinCapBound_of_disjoint_hypersphericalCap hα T ?_
  intro Q₁ hQ₁ Q₂ hQ₂ hne
  rw [Finset.mem_coe, Finset.mem_map] at hQ₁ hQ₂
  rcases hQ₁ with ⟨P₁, _, rfl⟩
  rcases hQ₂ with ⟨P₂, _, rfl⟩
  have hPne : (P₁ : EuclideanSpace ℝ (Fin d)) ≠ (P₂ : EuclideanSpace ℝ (Fin d)) :=
    fun h ↦ hne (congrArg q (Subtype.ext h))
  have hα_Icc : α ∈ Icc 0 Real.pi := ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩
  change Disjoint (hypersphericalCap (q P₁) α) (hypersphericalCap (q P₂) α)
  rw [hypersphericalCap_eq_closedSphericalCap _ hα_Icc,
    hypersphericalCap_eq_closedSphericalCap _ hα_Icc,
    disjoint_closedSphericalCap_cos_iff ⟨hα.1, by linarith [hα.2, Real.pi_pos]⟩]
  have hdist_Q : Real.sqrt 2 * (1 - y) < dist (q P₁) (q P₂) := by
    have hdist_eq : dist (q P₁) (q P₂) =
        Real.sqrt 2 * dist (P₁ : EuclideanSpace ℝ (Fin d)) (P₂ : EuclideanSpace ℝ (Fin d)) := by
      rw [Subtype.dist_eq, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hsqrt2_pos.le, ← dist_eq_norm]
    rw [hdist_eq]
    exact mul_lt_mul_of_pos_left (hS_dist P₁.1 P₁.2 P₂.1 P₂.2 hPne) hsqrt2_pos
  have hsq_Q : 2 * (1 - y) ^ 2 < dist (q P₁) (q P₂) ^ 2 := by
    have hlhs : (Real.sqrt 2 * (1 - y)) ^ 2 = 2 * (1 - y) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt two_pos.le]
    rw [← hlhs]
    exact pow_lt_pow_left₀ hdist_Q (by positivity) (by norm_num)
  rw [inner_unitSphere_eq_of_dist, hcos_2α]
  linarith

/-- Stronger exponent-$(d - 1)$ form of the sphere packing corollary: for every $y \in (0, 1)$ and
all sufficiently large $d$, every finite pointset $S$ on the sphere of radius $1 / \sqrt{2}$ in
$\mathbb{R}^d$ whose distinct pairs satisfy $|P_1 P_2| > 1 - y$ has cardinality at most
$d^2 / (1 - y)^{d - 1}$. -/
theorem eventually_card_halfSqrtTwoSphere_le_div_sub_one {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ d : ℕ in Filter.atTop,
      ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ sphere 0 (1 / Real.sqrt 2) →
        (∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ ≠ P₂ → 1 - y < dist P₁ P₂) →
        (#S : ℝ) ≤ (d : ℝ) ^ 2 / (1 - y) ^ (d - 1) := by
  set α : ℝ := Real.arcsin ((1 - y) / Real.sqrt 2)
  obtain ⟨hα, hsqrt2_sin, -⟩ := arcsin_one_sub_div_sqrt_two_spec hy
  have h1my_pos : 0 < 1 - y := sub_pos.mpr hy.2
  have hcos_pos : 0 < Real.cos (2 * α) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
  set g : ℕ → ℝ := fun d ↦
    Real.sqrt (Real.pi * (d : ℝ) ^ 3 * Real.cos (2 * α) / 2) / (1 - y) ^ (d - 1)
  have hequiv : rankinCapBound α ~[Filter.atTop] g := by
    simpa only [g, hsqrt2_sin] using (rankin_hypersphericalCap_packing hα).1
  have hev_two : ∀ᶠ d : ℕ in Filter.atTop, rankinCapBound α d ≤ 2 * g d := by
    filter_upwards [hequiv.isLittleO.bound one_pos] with d hd
    have hg_nn : 0 ≤ g d :=
      div_nonneg (Real.sqrt_nonneg _) (pow_nonneg h1my_pos.le _)
    rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg_nn, one_mul] at hd
    linarith [(le_abs_self (rankinCapBound α d - g d)).trans hd]
  let N₀ : ℕ := ⌈2 * Real.pi * Real.cos (2 * α)⌉₊ + 1
  filter_upwards [hev_two, eventually_ge_atTop N₀] with d hd_two hdN S hS_sph hS_dist
  have hd_gt : 2 * Real.pi * Real.cos (2 * α) < (d : ℝ) := by
    have hle : ⌈2 * Real.pi * Real.cos (2 * α)⌉₊ + 1 ≤ d := hdN
    have h1 : 2 * Real.pi * Real.cos (2 * α) ≤ (⌈2 * Real.pi * Real.cos (2 * α)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : ((⌈2 * Real.pi * Real.cos (2 * α)⌉₊ + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle
    push_cast at h2
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith [mul_pos (mul_pos two_pos Real.pi_pos) hcos_pos]
  have hnum_le : 2 * Real.sqrt (Real.pi * (d : ℝ) ^ 3 * Real.cos (2 * α) / 2) ≤ (d : ℝ) ^ 2 := by
    have hlhs_nn : 0 ≤ 2 * Real.sqrt (Real.pi * (d : ℝ) ^ 3 * Real.cos (2 * α) / 2) := by
      positivity
    rw [← sq_le_sq₀ hlhs_nn (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    have hring : 2 ^ 2 * (Real.pi * (d : ℝ) ^ 3 * Real.cos (2 * α) / 2) =
        (2 * Real.pi * Real.cos (2 * α)) * (d : ℝ) ^ 3 := by ring
    have hrhs : ((d : ℝ) ^ 2) ^ 2 = (d : ℝ) * (d : ℝ) ^ 3 := by ring
    rw [hring, hrhs]
    exact mul_le_mul_of_nonneg_right hd_gt.le (by positivity)
  have h2g_le : 2 * g d ≤ (d : ℝ) ^ 2 / (1 - y) ^ (d - 1) := by
    simp only [g, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum_le (pow_nonneg h1my_pos.le _)
  exact (card_halfSqrtTwoSphere_le_rankinCapBound hy hS_sph hS_dist).trans (hd_two.trans h2g_le)

/-- For every $y \in (0, 1)$ and all sufficiently large $d$, every finite pointset $S$ on the
sphere of radius $1 / \sqrt{2}$ in $\mathbb{R}^d$ whose distinct pairs satisfy $|P_1 P_2| > 1 - y$
has cardinality strictly less than $d^2 (1 - y)^{-d}$. -/
theorem eventually_card_halfSqrtTwoSphere_lt {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ d : ℕ in Filter.atTop,
      ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ sphere 0 (1 / Real.sqrt 2) →
        (∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ ≠ P₂ → 1 - y < dist P₁ P₂) →
        (#S : ℝ) < (d : ℝ) ^ 2 * (1 - y) ^ (-(d : ℝ)) := by
  have h1my_pos : 0 < 1 - y := sub_pos.mpr hy.2
  filter_upwards [eventually_card_halfSqrtTwoSphere_le_div_sub_one hy,
    eventually_ge_atTop (1 : ℕ)] with d hd hd1 S hS_sph hS_dist
  have hle := hd S hS_sph hS_dist
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    positivity
  have hpow_lt : (1 - y) ^ d < (1 - y) ^ (d - 1) := by
    have hsplit : d = (d - 1) + 1 := (Nat.sub_add_cancel hd1).symm
    conv_lhs => rw [hsplit, pow_succ]
    have hp_pos : 0 < (1 - y) ^ (d - 1) := pow_pos h1my_pos _
    have hlt1 : 1 - y < 1 := by linarith [hy.1]
    nlinarith
  have hrpow_eq : (d : ℝ) ^ 2 * (1 - y) ^ (-(d : ℝ)) = (d : ℝ) ^ 2 / (1 - y) ^ d := by
    rw [Real.rpow_neg h1my_pos.le, Real.rpow_natCast, div_eq_mul_inv]
  rw [hrpow_eq]
  exact hle.trans_lt (div_lt_div_of_pos_left hd_pos (pow_pos h1my_pos _) hpow_lt)

/-- For every $y \in (0, 1)$ and all sufficiently large $d$, every finite pointset $S$ on the
sphere of radius $1 / \sqrt{2}$ in $\mathbb{R}^d$ whose distinct pairs satisfy $|P_1 P_2| > 1 - y$
satisfies $|S| \le d^2 (1 - y)^{-d}$. -/
theorem eventually_card_halfSqrtTwoSphere_le {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ d : ℕ in Filter.atTop,
      ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ sphere 0 (1 / Real.sqrt 2) →
        (∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ ≠ P₂ → 1 - y < dist P₁ P₂) →
        (#S : ℝ) ≤ (d : ℝ) ^ 2 * (1 - y) ^ (-(d : ℝ)) := by
  filter_upwards [eventually_card_halfSqrtTwoSphere_lt hy] with d hd S hS_sph hS_dist
  exact (hd S hS_sph hS_dist).le

/-! ### Jung's Enclosing-Ball Bound and the Isosceles-Segment Comparison Lemma -/

/-- **Jung's Enclosing-Ball Bound** ($\mathrm{diam}(A) \le 1$ form): every bounded subset
$A \subseteq \mathbb{R}^d$ with $\mathrm{diam}(A) \le 1$ is contained in a closed ball of radius
$\sqrt{d / (2(d + 1))}$. -/
theorem exists_closedBall_jung_of_diam_le {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded A) (hdiam : diam A ≤ 1) :
    ∃ O : EuclideanSpace ℝ (Fin d),
      A ⊆ closedBall O (Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) + 1)))) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨0, empty_subset _⟩
  · refine ⟨circumcenter hA hbdd, ?_⟩
    have hsub := subset_closedBall_circumcenter_jung hA hbdd
    rw [finrank_euclideanSpace_fin] at hsub
    refine hsub.trans (closedBall_subset_closedBall ?_)
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hdiam

/-- **Jung's Enclosing-Ball Bound**: every subset $A \subseteq \mathbb{R}^d$ of diameter $1$ is
contained in a closed ball of radius $\sqrt{d / (2(d + 1))}$. -/
theorem exists_closedBall_jung {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))} (hdiam : diam A = 1) :
    ∃ O : EuclideanSpace ℝ (Fin d),
      A ⊆ closedBall O (Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) + 1)))) := by
  have hbdd : Bornology.IsBounded A := by
    rw [Metric.isBounded_iff_ediam_ne_top]
    intro htop
    have h0 : diam A = 0 := by simp [Metric.diam, htop]
    linarith
  exact exists_closedBall_jung_of_diam_le hbdd hdiam.le

/-- **Isosceles-Segment Comparison Inequality**: in any real inner product space, if $|AC| = |BC|$,
$M \in [A, C]$, $N \in [B, C]$, not both $M = A$ and $N = B$, and $|MN| > |AC|$, then
$|AB| > |MN|$. -/
theorem dist_lt_dist_of_isosceles_segment_of_ne {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A B C M N : V} (hiso : dist A C = dist B C)
    (hM : M ∈ segment ℝ A C) (hN : N ∈ segment ℝ B C) (hne : M ≠ A ∨ N ≠ B)
    (hgt : dist A C < dist M N) :
    dist M N < dist A B := by
  rcases hM with ⟨s, s', hs₀, hs'₀, hss', hM_eq⟩
  rcases hN with ⟨t, t', ht₀, ht'₀, htt', hN_eq⟩
  have hs₁ : s ≤ 1 := by linarith
  have ht₁ : t ≤ 1 := by linarith
  set u : V := A - C
  set v : V := B - C
  set R : ℝ := ‖u‖
  have hR_nn : 0 ≤ R := norm_nonneg u
  have hv_norm : ‖v‖ = R := by
    dsimp [u, v, R]; rw [← dist_eq_norm, ← dist_eq_norm, hiso]
  have hMC : M - C = s • u := by
    have hs' : s' = 1 - s := by linarith
    rw [← hM_eq, hs', sub_smul, one_smul, show u = A - C from rfl, smul_sub]; abel
  have hNC : N - C = t • v := by
    have ht' : t' = 1 - t := by linarith
    rw [← hN_eq, ht', sub_smul, one_smul, show v = B - C from rfl, smul_sub]; abel
  have hMN : dist M N = ‖s • u - t • v‖ := by
    rw [dist_eq_norm, show M - N = (M - C) - (N - C) by abel, hMC, hNC]
  have hAB : dist A B = ‖u - v‖ := by
    rw [dist_eq_norm]; dsimp [u, v]; congr 1; abel
  rw [show dist A C = R from dist_eq_norm A C, hMN] at hgt
  rw [hMN, hAB]
  have hs_pos : 0 < s := hs₀.lt_of_ne' fun hs_eq ↦ by
    subst hs_eq
    rw [zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg ht₀, hv_norm] at hgt
    nlinarith
  have ht_pos : 0 < t := ht₀.lt_of_ne' fun ht_eq ↦ by
    subst ht_eq
    rw [zero_smul, sub_zero, norm_smul, Real.norm_of_nonneg hs₀] at hgt
    nlinarith
  have hst_lt : s * t < 1 := by
    rcases hne with hMA | hNB
    · have hs_lt : s < 1 := hs₁.lt_of_ne fun hs_eq ↦ hMA <|
        sub_left_injective (show M - C = A - C by rw [hMC, hs_eq, one_smul])
      nlinarith
    · have ht_lt : t < 1 := ht₁.lt_of_ne fun ht_eq ↦ hNB <|
        sub_left_injective (show N - C = B - C by rw [hNC, ht_eq, one_smul])
      nlinarith
  have huv_sq : ‖u - v‖ ^ 2 = 2 * R ^ 2 - 2 * ⟪u, v⟫ := by
    rw [norm_sub_sq_real, hv_norm]; dsimp [R]; ring
  have hMN_sq : ‖s • u - t • v‖ ^ 2 = (s ^ 2 + t ^ 2) * R ^ 2 - 2 * s * t * ⟪u, v⟫ := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs₀, Real.norm_of_nonneg ht₀,
      real_inner_smul_left, real_inner_smul_right, hv_norm]; dsimp [R]; ring
  have hid : s * t * (‖u - v‖ ^ 2 - ‖s • u - t • v‖ ^ 2) =
      (1 - s * t) * (‖s • u - t • v‖ ^ 2 - R ^ 2) + (1 + s * t - s ^ 2 - t ^ 2) * R ^ 2 := by
    rw [huv_sq, hMN_sq]; ring
  have hpoly_nn : 0 ≤ 1 + s * t - s ^ 2 - t ^ 2 := by
    rcases le_total t s with hts | hst <;> nlinarith
  have hdiff_pos : 0 < ‖s • u - t • v‖ ^ 2 - R ^ 2 := by nlinarith
  have hprod_pos : 0 < s * t * (‖u - v‖ ^ 2 - ‖s • u - t • v‖ ^ 2) := by
    rw [hid]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hdiff_pos)
      (mul_nonneg hpoly_nn (sq_nonneg R))
  have hsq_lt : ‖s • u - t • v‖ ^ 2 < ‖u - v‖ ^ 2 := by
    have hst_pos : 0 < s * t := mul_pos hs_pos ht_pos
    nlinarith
  nlinarith [norm_nonneg (u - v)]

/-- Open-segment form of the isosceles-segment comparison inequality: if $|AC| = |BC|$, $M$ lies in
the open segment $(A, C)$, $N$ lies in the open segment $(B, C)$, and $|MN| > |AC|$, then
$|AB| > |MN|$. -/
theorem dist_lt_dist_of_isosceles_openSegment {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A B C M N : V} (hiso : dist A C = dist B C)
    (hM : M ∈ openSegment ℝ A C) (hN : N ∈ openSegment ℝ B C) (hgt : dist A C < dist M N) :
    dist M N < dist A B := by
  have hMA : M ≠ A := by
    rintro rfl
    have hAC : M = C := left_mem_openSegment_iff.mp hM
    subst hAC
    rw [dist_self] at hiso hgt
    have hBC : B = M := dist_eq_zero.mp hiso.symm
    subst hBC
    rw [openSegment_same, mem_singleton_iff] at hN
    subst hN
    simp at hgt
  exact dist_lt_dist_of_isosceles_segment_of_ne hiso (openSegment_subset_segment ℝ A C hM)
    (openSegment_subset_segment ℝ B C hN) (Or.inl hMA) hgt

/-- Unconditional closed-segment weak inequality: in any real inner product space, if
$|AC| = |BC|$, $M \in [A, C]$, $N \in [B, C]$, and $|MN| > |AC|$, then $|MN| \le |AB|$. -/
theorem dist_le_dist_of_isosceles_segment {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A B C M N : V} (hiso : dist A C = dist B C)
    (hM : M ∈ segment ℝ A C) (hN : N ∈ segment ℝ B C) (hgt : dist A C < dist M N) :
    dist M N ≤ dist A B := by
  by_cases hne : M ≠ A ∨ N ≠ B
  · exact (dist_lt_dist_of_isosceles_segment_of_ne hiso hM hN hne hgt).le
  · push Not at hne
    rw [hne.1, hne.2]

/-- Simultaneous-endpoint counterexample showing that strict inequality $|MN| < |AB|$ fails when
$M = A$ and $N = B$, even for a non-collinear isosceles triangle with $|AB| > |AC|$: at
$C = (0, 0)$, $A = (4, 3)$, $B = (-4, 3)$, $M = A$, and $N = B$, we have $|AC| = |BC| = 5$,
$|MN| = |AB| = 8 > 5$, and $\neg (|MN| < |AB|)$. -/
theorem not_dist_lt_dist_of_isosceles_segment_at_endpoints :
    ∃ A B C M N : EuclideanSpace ℝ (Fin 2),
      ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        dist A C = dist B C ∧ M ∈ segment ℝ A C ∧ N ∈ segment ℝ B C ∧
        dist A C < dist M N ∧ ¬ dist M N < dist A B := by
  let C : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let A : EuclideanSpace ℝ (Fin 2) := !₂[(4 : ℝ), 3]
  let B : EuclideanSpace ℝ (Fin 2) := !₂[(-4 : ℝ), 3]
  have hAC_sq : dist A C ^ 2 = 25 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp [A, C, Fin.sum_univ_two]
    norm_num
  have hBC_sq : dist B C ^ 2 = 25 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp [B, C, Fin.sum_univ_two]
    norm_num
  have hAB_sq : dist A B ^ 2 = 64 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp [A, B, Fin.sum_univ_two]
    norm_num
  have hAC : dist A C = 5 := by
    have hnn : 0 ≤ dist A C := dist_nonneg
    nlinarith
  have hBC : dist B C = 5 := by
    have hnn : 0 ≤ dist B C := dist_nonneg
    nlinarith
  have hAB : dist A B = 8 := by
    have hnn : 0 ≤ dist A B := dist_nonneg
    nlinarith
  have hnc : ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol
    rcases (EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi).mp hcol
      with h1 | h2 | h3 | h4
    · have : dist A B = 0 := by rw [h1, dist_self]
      linarith
    · have : dist C B = 0 := by rw [h2, dist_self]
      rw [dist_comm] at hBC; linarith
    · have h0 := EuclideanGeometry.dist_eq_abs_sub_dist_of_angle_eq_zero h3
      rw [dist_comm C B] at h0
      rw [hAC, hBC, hAB] at h0
      norm_num at h0
    · have hpi := EuclideanGeometry.dist_eq_add_dist_of_angle_eq_pi h4
      rw [dist_comm C B] at hpi
      rw [hAC, hBC, hAB] at hpi
      linarith
  refine ⟨A, B, C, A, B, hnc, by linarith, left_mem_segment ℝ A C, left_mem_segment ℝ B C,
    by linarith, not_lt.mpr le_rfl⟩

/-! ### Sine-Law Ratio Bound, Pairwise Distance Bound, and the Exponential Upper Bound -/

private lemma cos_le_taylor_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (-t + t ^ 3 / 6 + Real.sin t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 24) (t ^ 3 / 6) t := by
      convert (hasDerivAt_pow 4 t).div_const 24 using 1
      ring
    convert ((h1.sub h2).add h3).sub (Real.hasDerivAt_cos t) using 1
    ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (fun t _ ↦
      (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    linarith [Real.sin_ge_sub_cube (le_of_lt ht)]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  dsimp [f] at h0
  rw [Real.cos_zero] at h0
  linarith

private lemma sin_le_taylor_five {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (t ^ 2 / 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 6 using 1
      ring
    have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 120) (t ^ 4 / 24) t := by
      convert (hasDerivAt_pow 5 t).div_const 120 using 1
      ring
    exact ((h1.sub h2).add h3).sub (Real.hasDerivAt_sin t)
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (fun t _ ↦
      (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    linarith [cos_le_taylor_four (le_of_lt ht)]
  have h0 : f 0 ≤ f x := hmono (by simp) hx hx
  dsimp [f] at h0
  rw [Real.sin_zero] at h0
  linarith

/-- For every $c \in (0, 0.024)$, the trigonometric side-ratio bound
$\sin(\pi / 3 - 2 c) / \sin(\pi / 3 + c) \ge 1 - 1.744 c$ holds. -/
theorem sin_pi_div_three_sub_two_div_ge {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 0.024) :
    1 - 1.744 * c ≤ Real.sin (Real.pi / 3 - 2 * c) / Real.sin (Real.pi / 3 + c) := by
  have hc₀ : 0 < c := hc.1
  have hc₁ : c < 0.024 := hc.2
  have hsin_den_pos : 0 < Real.sin (Real.pi / 3 + c) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_gt_d4]) (by linarith [Real.pi_gt_d4])
  rw [le_div_iff₀ hsin_den_pos]
  have hexp_num :
      2 * Real.sin (Real.pi / 3 - 2 * c) =
        Real.sqrt 3 * Real.cos (2 * c) - Real.sin (2 * c) := by
    rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have hexp_den :
      2 * Real.sin (Real.pi / 3 + c) =
        Real.sqrt 3 * Real.cos c + Real.sin c := by
    rw [Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring
  have hsqrt3_ge : (1.7320508 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7320508)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hcos2c : 1 - 2 * c ^ 2 ≤ Real.cos (2 * c) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := 2 * c)
    linarith
  have hcosc : Real.cos c ≤ 1 - c ^ 2 / 2 + c ^ 4 / 24 := cos_le_taylor_four hc₀.le
  have hsin2c : Real.sin (2 * c) ≤ 2 * c - 4 / 3 * c ^ 3 + 4 / 15 * c ^ 5 := by
    have h := sin_le_taylor_five (show 0 ≤ 2 * c by positivity)
    linarith
  have hsinc : Real.sin c ≤ c - c ^ 3 / 6 + c ^ 5 / 120 := sin_le_taylor_five hc₀.le
  have h1m_pos : 0 < 1 - 1.744 * c := by linarith
  set A₀ : ℝ := 1 - 2 * c ^ 2 - (1 - 1.744 * c) * (1 - c ^ 2 / 2 + c ^ 4 / 24)
  set B₀ : ℝ := 2 * c - 4 / 3 * c ^ 3 + 4 / 15 * c ^ 5 +
    (1 - 1.744 * c) * (c - c ^ 3 / 6 + c ^ 5 / 120)
  have hA_low : A₀ ≤ Real.cos (2 * c) - (1 - 1.744 * c) * Real.cos c := by
    dsimp [A₀]; nlinarith
  have hc2 : c ^ 2 < 0.024 ^ 2 := pow_lt_pow_left₀ hc₁ hc₀.le (by norm_num)
  have hc3 : c ^ 3 < 0.024 ^ 3 := pow_lt_pow_left₀ hc₁ hc₀.le (by norm_num)
  have hc4 : c ^ 4 < 0.024 ^ 4 := pow_lt_pow_left₀ hc₁ hc₀.le (by norm_num)
  have hc5 : 0 < c ^ 5 := pow_pos hc₀ 5
  have hA_pos : 0 ≤ A₀ := by
    have hfactor : A₀ =
        c * (1.744 - 3 / 2 * c - 0.872 * c ^ 2 - 1 / 24 * c ^ 3 + 1.744 / 24 * c ^ 4) := by
      dsimp [A₀]; ring
    rw [hfactor]
    exact mul_nonneg hc₀.le (by nlinarith)
  have hsqrt_step :
      1.7320508 * A₀ ≤ Real.sqrt 3 * (Real.cos (2 * c) - (1 - 1.744 * c) * Real.cos c) :=
    (mul_le_mul_of_nonneg_right hsqrt3_ge hA_pos).trans
      (mul_le_mul_of_nonneg_left hA_low (Real.sqrt_nonneg 3))
  have hB_high : Real.sin (2 * c) + (1 - 1.744 * c) * Real.sin c ≤ B₀ := by
    dsimp [B₀]; nlinarith
  have hpoly_pos : 0 ≤ 1.7320508 * A₀ - B₀ := by
    have hfactor : 1.7320508 * A₀ - B₀ =
        c * ((1.744 * 1.7320508 - 3) + (1.744 - 1.5 * 1.7320508) * c +
          (1.5 - 0.872 * 1.7320508) * c ^ 2 + (-1.7320508 / 24 - 1.744 / 6) * c ^ 3 +
          (1.744 * 1.7320508 / 24 - 11 / 40) * c ^ 4 + (1.744 / 120) * c ^ 5) := by
      dsimp [A₀, B₀]; ring
    rw [hfactor]
    exact mul_nonneg hc₀.le (by linarith)
  have hdiff_eq :
      2 * (Real.sin (Real.pi / 3 - 2 * c) - (1 - 1.744 * c) * Real.sin (Real.pi / 3 + c)) =
        Real.sqrt 3 * (Real.cos (2 * c) - (1 - 1.744 * c) * Real.cos c) -
          (Real.sin (2 * c) + (1 - 1.744 * c) * Real.sin c) := by
    linear_combination hexp_num - (1 - 1.744 * c) * hexp_den
  linarith

private lemma dist_ge_mul_of_isMaxAngleLe {d : ℕ} {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 0.024)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsMaxAngleLe (Real.pi / 3 + c) S)
    {x y z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (1 - 1.744 * c) * dist x z ≤ dist x y := by
  have hpi : Real.pi / 3 + c < Real.pi := by linarith [hc.2, Real.pi_gt_d4]
  have hncol : ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin d))) :=
    hS.not_collinear hpi hx hy hz hxy hyz hxz
  have hlaw := EuclideanGeometry.dist_eq_dist_mul_sin_angle_div_sin_angle hncol
  rw [dist_comm z x] at hlaw
  have hS' := isMaxAngleLe_iff.mp hS
  have ha_xyz : ∠ x y z ≤ Real.pi / 3 + c := hS' hx hy hz hxy hyz hxz
  have ha_yzx : ∠ y z x ≤ Real.pi / 3 + c := hS' hy hz hx hyz hxz.symm hxy.symm
  have ha_zxy : ∠ z x y ≤ Real.pi / 3 + c := hS' hz hx hy hxz.symm hxy hyz.symm
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi z hxy.symm
  have hlow_yzx : Real.pi / 3 - 2 * c ≤ ∠ y z x := by linarith
  have hlow_xyz : Real.pi / 3 - 2 * c ≤ ∠ x y z := by linarith
  have hpi2 : Real.pi / 3 + c ≤ Real.pi / 2 := by linarith [hc.2, Real.pi_gt_d4]
  have hpos_low : 0 < Real.pi / 3 - 2 * c := by linarith [hc.2, Real.pi_gt_d4]
  have hsin_num : Real.sin (Real.pi / 3 - 2 * c) ≤ Real.sin (∠ y z x) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (ha_yzx.trans hpi2) hlow_yzx
  have hsin_den : Real.sin (∠ x y z) ≤ Real.sin (Real.pi / 3 + c) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hpi2 ha_xyz
  have hsin_xyz_pos : 0 < Real.sin (∠ x y z) :=
    Real.sin_pos_of_pos_of_lt_pi (hpos_low.trans_le hlow_xyz)
      (by linarith [ha_xyz, Real.pi_gt_d4])
  have hsin_top_pos : 0 < Real.sin (Real.pi / 3 + c) :=
    hsin_xyz_pos.trans_le hsin_den
  have hsin_low_nn : 0 ≤ Real.sin (Real.pi / 3 - 2 * c) :=
    (Real.sin_pos_of_pos_of_lt_pi hpos_low (by linarith [Real.pi_gt_d4])).le
  have hratio :
      1 - 1.744 * c ≤ Real.sin (∠ y z x) / Real.sin (∠ x y z) :=
    calc 1 - 1.744 * c
        ≤ Real.sin (Real.pi / 3 - 2 * c) / Real.sin (Real.pi / 3 + c) :=
          sin_pi_div_three_sub_two_div_ge hc
      _ ≤ Real.sin (∠ y z x) / Real.sin (Real.pi / 3 + c) :=
          div_le_div_of_nonneg_right hsin_num hsin_top_pos.le
      _ ≤ Real.sin (∠ y z x) / Real.sin (∠ x y z) :=
          div_le_div_of_nonneg_left (hsin_low_nn.trans hsin_num) hsin_xyz_pos hsin_den
  rw [hlaw, mul_div_assoc]
  have hmul := mul_le_mul_of_nonneg_left hratio (dist_nonneg : 0 ≤ dist x z)
  linarith

private lemma exists_pair_dist_eq_diam_finset {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hdiam : 0 < diam (S : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ dist p q = diam (S : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hne_S : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hdiam
  let P := S ×ˢ S
  have hne_P : P.Nonempty := hne_S.product hne_S
  obtain ⟨⟨p, q⟩, hpq_mem, hmax⟩ := P.exists_max_image (fun uv ↦ dist uv.1 uv.2) hne_P
  rcases Finset.mem_product.mp hpq_mem with ⟨hp, hq⟩
  have heq : dist p q = diam (S : Set (EuclideanSpace ℝ (Fin d))) := by
    refine le_antisymm (dist_le_diam_of_mem S.finite_toSet.isBounded hp hq) ?_
    refine diam_le_of_forall_dist_le dist_nonneg fun u hu v hv ↦ ?_
    exact hmax (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)
  have hpq_ne : p ≠ q := by
    rintro rfl
    rw [dist_self] at heq
    linarith
  exact ⟨p, hp, q, hq, hpq_ne, heq⟩

/-- In any finite subset $S \subseteq \mathbb{R}^d$ of diameter $1$ whose angles are at most
$\pi / 3 + c$ for $c \in (0, 0.024)$, every pair of distinct points $x, y \in S$ satisfies
$1 / \sqrt{2} < 1 - 3.488 c < (1 - 1.744 c)^2 \le \mathrm{dist}(x, y)$. -/
theorem dist_ge_sq_of_isMaxAngleLe_of_diam_eq_one {d : ℕ} {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 0.024)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : IsMaxAngleLe (Real.pi / 3 + c) (S : Set (EuclideanSpace ℝ (Fin d))))
    (hdiam : diam (S : Set (EuclideanSpace ℝ (Fin d))) = 1)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    1 / Real.sqrt 2 < 1 - 3.488 * c ∧
      1 - 3.488 * c < (1 - 1.744 * c) ^ 2 ∧
      (1 - 1.744 * c) ^ 2 ≤ dist x y := by
  have hc₀ : 0 < c := hc.1
  have hc₁ : c < 0.024 := hc.2
  have hsqrt_lt : 1 / Real.sqrt 2 < 1 - 3.488 * c := by
    have hpos : 0 < 1 - 3.488 * c := by linarith
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    rw [← sq_lt_sq₀ (by positivity) hpos.le, div_pow, one_pow, Real.sq_sqrt two_pos.le]
    nlinarith
  have hlin_lt_sq : 1 - 3.488 * c < (1 - 1.744 * c) ^ 2 := by
    have hexp : (1 - 1.744 * c) ^ 2 - (1 - 3.488 * c) = (1.744 * c) ^ 2 := by ring
    have hsq_pos : 0 < (1.744 * c) ^ 2 := sq_pos_of_pos (by positivity)
    linarith
  refine ⟨hsqrt_lt, hlin_lt_sq, ?_⟩
  obtain ⟨p, hp, q, hq, hpq, hdist_pq⟩ :=
    exists_pair_dist_eq_diam_finset (hdiam ▸ one_pos)
  rw [hdiam] at hdist_pq
  have h1m_pos : 0 < 1 - 1.744 * c := by linarith
  have h1m_lt : 1 - 1.744 * c < 1 := by linarith
  have hsq_le_one : (1 - 1.744 * c) ^ 2 ≤ 1 - 1.744 * c := by nlinarith
  have h_to_p : ∀ u ∈ S, u ≠ p → 1 - 1.744 * c ≤ dist u p := fun u hu hup ↦ by
    rcases eq_or_ne u q with rfl | huq
    · rw [dist_comm, hdist_pq]
      exact h1m_lt.le
    · have htri := dist_ge_mul_of_isMaxAngleLe hc hS hp hu hq hup.symm huq hpq
      rw [hdist_pq, mul_one, dist_comm] at htri
      exact htri
  rcases eq_or_ne x p with rfl | hxp
  · rw [dist_comm]
    exact hsq_le_one.trans (h_to_p y hy hxy.symm)
  · rcases eq_or_ne y p with rfl | hyp
    · exact hsq_le_one.trans (h_to_p x hx hxp)
    · have h1 := dist_ge_mul_of_isMaxAngleLe hc hS hx hy hp hxy hyp hxp
      have h2 := h_to_p x hx hxp
      calc (1 - 1.744 * c) ^ 2
          = (1 - 1.744 * c) * (1 - 1.744 * c) := sq _
        _ ≤ (1 - 1.744 * c) * dist x p := mul_le_mul_of_nonneg_left h2 h1m_pos.le
        _ ≤ dist x y := h1

private lemma diam_finset_image_smul_pos {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) {r : ℝ}
    (hr : 0 < r) :
    diam ((r • ·) '' (S : Set (EuclideanSpace ℝ (Fin d)))) =
      r * diam (S : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hbdd : Bornology.IsBounded (S : Set (EuclideanSpace ℝ (Fin d))) := S.finite_toSet.isBounded
  have hbdd_img : Bornology.IsBounded ((r • ·) '' (S : Set (EuclideanSpace ℝ (Fin d)))) :=
    (S.finite_toSet.image _).isBounded
  refine le_antisymm ?_ ?_
  · refine diam_le_of_forall_dist_le (mul_nonneg hr.le diam_nonneg) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hbdd hx hy) hr.le
  · rw [← le_div_iff₀' hr]
    refine diam_le_of_forall_dist_le (div_nonneg diam_nonneg hr.le) fun x hx y hy ↦ ?_
    rw [le_div_iff₀' hr]
    have hle := dist_le_diam_of_mem hbdd_img (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    rwa [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ← dist_eq_norm] at hle

private lemma exists_finset_halfSqrtTwoSphere_of_diam_eq_one {d : ℕ} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 0.024) {S₁ : Finset (EuclideanSpace ℝ (Fin d))}
    (hcard : 2 ≤ #S₁)
    (hS₁_angle : IsMaxAngleLe (Real.pi / 3 + c) (S₁ : Set (EuclideanSpace ℝ (Fin d))))
    (hS₁_diam : diam (S₁ : Set (EuclideanSpace ℝ (Fin d))) = 1) :
    ∃ Qset : Finset (EuclideanSpace ℝ (Fin d)),
      #Qset = #S₁ ∧
      (Qset : Set (EuclideanSpace ℝ (Fin d))) ⊆ sphere 0 (1 / Real.sqrt 2) ∧
      ∀ Q₁ ∈ Qset, ∀ Q₂ ∈ Qset, Q₁ ≠ Q₂ → 1 - 3.488 * c < dist Q₁ Q₂ := by
  classical
  obtain ⟨O, hO_ball⟩ := exists_closedBall_jung hS₁_diam
  set Rd : ℝ := Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) + 1)))
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hRd_lt : Rd < 1 / Real.sqrt 2 := by
    rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity), div_pow, one_pow,
      Real.sq_sqrt two_pos.le, Real.sq_sqrt (by positivity),
      div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have hP_ne_O : ∀ P ∈ S₁, P ≠ O := by
    intro P hP hPO
    obtain ⟨u₁, hu₁, v₁, hv₁, huv₁⟩ := Finset.one_lt_card.mp (by omega : 1 < #S₁)
    obtain ⟨P₂, hP₂, hne⟩ : ∃ P₂ ∈ S₁, P₂ ≠ P := by
      by_cases hPu : P = u₁
      · exact ⟨v₁, hv₁, fun h ↦ huv₁ (hPu.symm.trans h.symm)⟩
      · exact ⟨u₁, hu₁, Ne.symm hPu⟩
    have hmin := dist_ge_sq_of_isMaxAngleLe_of_diam_eq_one hc hS₁_angle hS₁_diam hP₂ hP hne
    have hgt_rad : 1 / Real.sqrt 2 < dist P₂ P := hmin.1.trans (hmin.2.1.trans_le hmin.2.2)
    have hle_Rd : dist P₂ O ≤ Rd := mem_closedBall.mp (hO_ball hP₂)
    rw [hPO] at hgt_rad
    linarith
  let proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun P ↦ ((1 / Real.sqrt 2) / ‖P - O‖) • (P - O)
  have hproj_sphere : ∀ P ∈ S₁, proj P ∈ sphere (0 : EuclideanSpace ℝ (Fin d))
      (1 / Real.sqrt 2) := fun P hP ↦ by
    have hnorm_pos : 0 < ‖P - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hP_ne_O P hP))
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hnorm_pos.ne']
  have hopen_seg : ∀ P ∈ S₁, P - O ∈ openSegment ℝ (proj P) 0 := fun P hP ↦ by
    have hnorm_pos : 0 < ‖P - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hP_ne_O P hP))
    have hlt : ‖P - O‖ < 1 / Real.sqrt 2 := by
      rw [← dist_eq_norm]; exact (mem_closedBall.mp (hO_ball hP)).trans_lt hRd_lt
    set s : ℝ := Real.sqrt 2 * ‖P - O‖
    have hs_lt : s < 1 := by
      simpa [s, mul_one_div_cancel hsqrt2_pos.ne'] using mul_lt_mul_of_pos_left hlt hsqrt2_pos
    refine ⟨s, 1 - s, mul_pos hsqrt2_pos hnorm_pos, sub_pos.mpr hs_lt, add_sub_cancel s 1, ?_⟩
    simp only [proj, smul_zero, add_zero, smul_smul]
    have h1 : s * (1 / Real.sqrt 2 / ‖P - O‖) = 1 := by
      dsimp [s]; field_simp [hsqrt2_pos.ne', hnorm_pos.ne']
    rw [h1, one_smul]
  have hproj_dist : ∀ P₁ ∈ S₁, ∀ P₂ ∈ S₁, P₁ ≠ P₂ →
      1 - 3.488 * c < dist (proj P₁) (proj P₂) := by
    intro P₁ hP₁ P₂ hP₂ hne
    have hmin := dist_ge_sq_of_isMaxAngleLe_of_diam_eq_one hc hS₁_angle hS₁_diam hP₁ hP₂ hne
    have hdist_sub : dist (P₁ - O) (P₂ - O) = dist P₁ P₂ := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    have hiso : dist (proj P₁) 0 = dist (proj P₂) 0 := by
      rw [mem_sphere.mp (hproj_sphere P₁ hP₁), mem_sphere.mp (hproj_sphere P₂ hP₂)]
    have hgt_rad : dist (proj P₁) 0 < dist (P₁ - O) (P₂ - O) := by
      rw [mem_sphere.mp (hproj_sphere P₁ hP₁), hdist_sub]
      exact hmin.1.trans (hmin.2.1.trans_le hmin.2.2)
    have hsoz := dist_lt_dist_of_isosceles_openSegment hiso (hopen_seg P₁ hP₁)
      (hopen_seg P₂ hP₂) hgt_rad
    rw [hdist_sub] at hsoz
    exact (hmin.2.1.trans_le hmin.2.2).trans hsoz
  have hinj_proj : Set.InjOn proj (S₁ : Set (EuclideanSpace ℝ (Fin d))) := by
    intro P₁ hP₁ P₂ hP₂ heq
    by_contra hne
    have hgt := hproj_dist P₁ hP₁ P₂ hP₂ hne
    rw [heq, dist_self] at hgt
    linarith [hc.2]
  refine ⟨S₁.image proj, Finset.card_image_of_injOn hinj_proj, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨P, hP, rfl⟩
    exact hproj_sphere P hP
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    rcases Finset.mem_image.mp hQ₁ with ⟨P₁, hP₁, rfl⟩
    rcases Finset.mem_image.mp hQ₂ with ⟨P₂, hP₂, rfl⟩
    exact hproj_dist P₁ hP₁ P₂ hP₂ fun h ↦ hne (congrArg proj h)

/-- **Exponential Upper Bound for Weak Bounded-Angle Pointsets**: for every $c \in (0, 0.02)$ and
all sufficiently large $d$, $g_{\pi / 3 + c}(d) < (1 + 3.75 c)^d$. -/
theorem eventually_maxAngleCard_lt_upper {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 0.02) :
    ∀ᶠ d : ℕ in Filter.atTop,
      (maxAngleCard (Real.pi / 3 + c) d : ℝ) < (1 + 3.75 * c) ^ d := by
  classical
  have hc₀ : 0 < c := hc.1
  have hc₁ : c < 0.02 := hc.2
  have hc_024 : c ∈ Ioo (0 : ℝ) 0.024 := ⟨hc₀, by linarith⟩
  set y : ℝ := 3.488 * c
  have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by dsimp [y]; linarith⟩
  have h1my_pos : 0 < 1 - y := sub_pos.mpr hy.2
  set q : ℝ := (1 + 3.75 * c) * (1 - y)
  have hq_gt_one : 1 < q := by
    have hdiff : q - 1 = c * (0.262 - 13.08 * c) := by dsimp [q, y]; ring
    linarith [mul_pos hc₀ (show 0 < 0.262 - 13.08 * c by linarith)]
  have hev_q : ∀ᶠ d : ℕ in Filter.atTop, (d : ℝ) ^ 2 / q ^ d < 1 :=
    (tendsto_pow_const_div_const_pow_of_one_lt 2 hq_gt_one).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [eventually_card_halfSqrtTwoSphere_le hy, hev_q,
    eventually_ge_atTop (1 : ℕ)] with d hd_kiss hd_q hd1
  have hpi : Real.pi / 3 + c < Real.pi := by linarith [Real.pi_gt_d4]
  obtain ⟨S, hS, hcard_S⟩ := exists_finset_card_eq_maxAngleCard hpi d
  rw [← hcard_S]
  have hd2_lt : (d : ℝ) ^ 2 * (1 - y) ^ (-(d : ℝ)) < (1 + 3.75 * c) ^ d := by
    have hd_sq_lt_q : (d : ℝ) ^ 2 < q ^ d :=
      (div_lt_one (pow_pos (zero_lt_one.trans hq_gt_one) d)).mp hd_q
    rw [Real.rpow_neg h1my_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
      div_lt_iff₀ (pow_pos h1my_pos d), ← mul_pow]
    exact hd_sq_lt_q
  by_cases hcard_le1 : #S ≤ 1
  · have hcast_le : (#S : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
    exact hcast_le.trans_lt (one_lt_pow₀ (by linarith) (by omega))
  · obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
    set D : ℝ := diam (S : Set (EuclideanSpace ℝ (Fin d)))
    have hD_pos : 0 < D :=
      (dist_pos.mpr huv₀).trans_le (dist_le_diam_of_mem S.finite_toSet.isBounded hu₀ hv₀)
    let S₁ : Finset (EuclideanSpace ℝ (Fin d)) := S.image (fun x ↦ D⁻¹ • x)
    have hcard_S₁ : #S₁ = #S :=
      Finset.card_image_of_injective S (smul_right_injective _ (inv_pos.mpr hD_pos).ne')
    have hcoe_S₁ : (S₁ : Set (EuclideanSpace ℝ (Fin d))) =
        (D⁻¹ • ·) '' (S : Set (EuclideanSpace ℝ (Fin d))) := Finset.coe_image
    have hS₁_angle : IsMaxAngleLe (Real.pi / 3 + c) (S₁ : Set (EuclideanSpace ℝ (Fin d))) := by
      rwa [hcoe_S₁, isMaxAngleLe_image_smul _ _ (inv_pos.mpr hD_pos).ne']
    have hS₁_diam : diam (S₁ : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
      rw [hcoe_S₁, diam_finset_image_smul_pos S (inv_pos.mpr hD_pos), inv_mul_cancel₀ hD_pos.ne']
    obtain ⟨Qset, hcard_Q, hQ_sph, hQ_dist⟩ :=
      exists_finset_halfSqrtTwoSphere_of_diam_eq_one hc_024 (by omega) hS₁_angle hS₁_diam
    have hle_kiss := hd_kiss Qset hQ_sph hQ_dist
    rw [hcard_Q, hcard_S₁] at hle_kiss
    exact hle_kiss.trans_lt hd2_lt

/-- **Exponential Upper Bound for Strict Bounded-Angle Pointsets**: for every $c \in (0, 0.02)$ and
all sufficiently large $d$, $f_{\pi / 3 + c}(d) < (1 + 3.75 c)^d$. -/
theorem eventually_strictMaxAngleCard_lt_upper {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 0.02) :
    ∀ᶠ d : ℕ in Filter.atTop,
      (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) < (1 + 3.75 * c) ^ d := by
  have hpi : Real.pi / 3 + c < Real.pi := by linarith [hc.2, Real.pi_gt_d4]
  filter_upwards [eventually_maxAngleCard_lt_upper hc] with d hd
  have hle : (strictMaxAngleCard (Real.pi / 3 + c) d : ℝ) ≤
      (maxAngleCard (Real.pi / 3 + c) d : ℝ) := by
    exact_mod_cast strictMaxAngleCard_le_maxAngleCard hpi d
  exact hle.trans_lt hd

/-! ### Intended-Domain Specializations ($61^\circ$ and Planar Isosceles Witness) -/

/-- One degree in radians, $c = \pi / 180$, lies in the admissible upper-bound interval
$(0, 0.02)$ corresponding to $61^\circ = \pi / 3 + \pi / 180$. -/
theorem pi_div_180_mem_Ioo_upper : Real.pi / 180 ∈ Ioo (0 : ℝ) 0.02 :=
  ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_lt_d4]⟩

/-- Specialization of the weak exponential upper bound to $61^\circ = 61 \pi / 180$: for all
sufficiently large $d$, $g_{61 \pi / 180}(d) < (1 + \pi / 48)^d$. -/
theorem eventually_maxAngleCard_sixty_one_deg_lt :
    ∀ᶠ d : ℕ in Filter.atTop,
      (maxAngleCard (61 * Real.pi / 180) d : ℝ) < (1 + Real.pi / 48) ^ d := by
  have hang : 61 * Real.pi / 180 = Real.pi / 3 + Real.pi / 180 := by ring
  have hbase : 1 + Real.pi / 48 = 1 + 3.75 * (Real.pi / 180) := by ring
  rw [hang, hbase]
  exact eventually_maxAngleCard_lt_upper pi_div_180_mem_Ioo_upper

/-- Specialization of the strict exponential upper bound to $61^\circ = 61 \pi / 180$: for all
sufficiently large $d$, $f_{61 \pi / 180}(d) < (1 + \pi / 48)^d$. -/
theorem eventually_strictMaxAngleCard_sixty_one_deg_lt :
    ∀ᶠ d : ℕ in Filter.atTop,
      (strictMaxAngleCard (61 * Real.pi / 180) d : ℝ) < (1 + Real.pi / 48) ^ d := by
  have hang : 61 * Real.pi / 180 = Real.pi / 3 + Real.pi / 180 := by ring
  have hbase : 1 + Real.pi / 48 = 1 + 3.75 * (Real.pi / 180) := by ring
  rw [hang, hbase]
  exact eventually_strictMaxAngleCard_lt_upper pi_div_180_mem_Ioo_upper

/-- Planar intended-domain witness for `dist_lt_dist_of_isosceles_openSegment`: in $\mathbb{R}^2$,
the unit basis endpoints $A = e_0$, $B = e_1$, apex $C = 0$, and interior points
$M = \frac{4}{5} e_0 \in (A, C)$, $N = \frac{4}{5} e_1 \in (B, C)$ jointly satisfy all hypotheses
and $1 < \frac{4\sqrt{2}}{5} < \sqrt{2}$. -/
theorem exists_isosceles_openSegment_witness_finTwo :
    ∃ A B C M N : EuclideanSpace ℝ (Fin 2),
      dist A C = dist B C ∧
      M ∈ openSegment ℝ A C ∧
      N ∈ openSegment ℝ B C ∧
      dist A C < dist M N ∧
      dist M N < dist A B := by
  let A : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let B : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let C : EuclideanSpace ℝ (Fin 2) := 0
  let M : EuclideanSpace ℝ (Fin 2) := (4 / 5 : ℝ) • A
  let N : EuclideanSpace ℝ (Fin 2) := (4 / 5 : ℝ) • B
  have hiso : dist A C = dist B C := by simp [A, B, C]
  have hM : M ∈ openSegment ℝ A C :=
    ⟨4 / 5, 1 / 5, by norm_num, by norm_num, by norm_num, by simp [M, C]⟩
  have hN : N ∈ openSegment ℝ B C :=
    ⟨4 / 5, 1 / 5, by norm_num, by norm_num, by norm_num, by simp [N, C]⟩
  have hgt : dist A C < dist M N := by
    have hAC : dist A C = 1 := by simp [A, C]
    rw [hAC, ← sq_lt_sq₀ zero_le_one dist_nonneg, one_pow, dist_eq_norm, norm_sub_sq_real]
    have hM_norm : ‖M‖ ^ 2 = (4 / 5 : ℝ) ^ 2 := by
      simp [M, A, norm_smul]
    have hN_norm : ‖N‖ ^ 2 = (4 / 5 : ℝ) ^ 2 := by
      simp [N, B, norm_smul]
    have hMN_in : ⟪M, N⟫ = 0 := by
      simp [M, N, A, B, real_inner_smul_left, real_inner_smul_right,
        EuclideanSpace.inner_single_left]
    rw [hM_norm, hN_norm, hMN_in]
    norm_num
  exact ⟨A, B, C, M, N, hiso, hM, hN, hgt,
    dist_lt_dist_of_isosceles_openSegment hiso hM hN hgt⟩

end Papers.arxiv_2110_02415
