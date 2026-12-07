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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import PaperLib.Geometry.Sphere.Covering
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Core Bounded-Angle Pointset Definitions and the Equilateral Threshold $\alpha = \pi / 3$

This module formalizes the core bounded-angle pointset definitions and extremal functions from
Section 1, the exact $\alpha \le \pi / 3$ evaluations from Section 2, and the shared combinatorial
and asymptotic definitions from Section 3 of Miroslav Marinov, *Exponentially sized pointsets with
angles less than 61 degrees* (`arXiv:2110.02415v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_02415.IsMaxAngleLe`, `Papers.arxiv_2110_02415.IsMaxAngleLt`: predicates on
  subsets $S \subseteq \mathbb{R}^d$ requiring every triple of pairwise distinct points to form an
  unoriented Euclidean angle at most $\alpha$ (respectively strictly less than $\alpha$).
- `Papers.arxiv_2110_02415.exists_card_bound_of_lt_pi`,
  `Papers.arxiv_2110_02415.IsMaxAngleLe.finite`: uniform finite cardinality bound and finiteness
  of bounded-angle pointsets for every $\alpha < \pi$, guarding `sSup` in `ℕ`.
- `Papers.arxiv_2110_02415.maxAngleCard`, `Papers.arxiv_2110_02415.strictMaxAngleCard`: the
  extremal pointset cardinalities $g_\alpha(d)$ and $f_\alpha(d)$ on `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2110_02415.strictMaxAngleCard_eq_two`,
  `Papers.arxiv_2110_02415.maxAngleCard_eq_two`: $f_\alpha(d) = 2$ for $\alpha \le \pi / 3$ and
  $g_\alpha(d) = 2$ for $\alpha < \pi / 3$ when $d \ge 1$.
- `Papers.arxiv_2110_02415.isMaxAngleLe_pi_div_three_iff_equilateral`,
  `Papers.arxiv_2110_02415.linearIndependent_of_norm_eq_one_and_inner_eq_half`,
  `Papers.arxiv_2110_02415.exists_equilateral_finset_card_succ`,
  `Papers.arxiv_2110_02415.maxAngleCard_pi_div_three`: equilateral characterization, linear
  independence of unit vectors at pairwise inner product $1 / 2$, regular $d$-simplex construction,
  and $g_{\pi / 3}(d) = d + 1$ for all $d \ge 1$.
- `Papers.arxiv_2110_02415.hypergraphDenom`, `Papers.arxiv_2110_02415.hypergraphBound`,
  `Papers.arxiv_2110_02415.LinearGeApprox`, `Papers.arxiv_2110_02415.LinearApprox`,
  `Papers.arxiv_2110_02415.entropyRate`: shared hypergraph intersection bound $A(d, k, c)$,
  linear-scale asymptotic relations $\gtrapprox$ and $\approx$, and exponent rate $H(a, b)$.

## Source correspondence

- Section 1 (`main.tex:190`): definitions of $g_\alpha(d)$, $f_\alpha(d)$, and
  $f_\alpha(d) \le g_\alpha(d)$.
- Section 2 (`main.tex:215`): $f_\alpha(d) = 2$ for $\alpha \le \pi / 3$ and $g_\alpha(d) = 2$ for
  $\alpha < \pi / 3$.
- Section 2, `\label{proposition:g-pi/3}` (`main.tex:217–247`): $g_{\pi / 3}(d) = d + 1$ for all
  $d \ge 1$.
- Section 3 (`main.tex:260, 279, 297, 310`): denominator sum, $A(d, k, c)$, $f \gtrapprox g$,
  $f \approx g$, and $H(a, b)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_02415

open Filter Metric Set
open scoped EuclideanGeometry Finset RealInnerProductSpace

/-! ### Bounded-Angle Pointset Predicates -/

/-- A subset $S \subseteq \mathbb{R}^d$ has maximum angle at most $\alpha$ if every triple of
pairwise distinct points $x, y, z \in S$ satisfies $\angle x y z \le \alpha$. -/
def IsMaxAngleLe (α : ℝ) {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x ≠ y → y ≠ z → x ≠ z → ∠ x y z ≤ α

/-- Definitional unfolding of `IsMaxAngleLe`. -/
theorem isMaxAngleLe_def (α : ℝ) {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsMaxAngleLe α S =
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x ≠ y → y ≠ z → x ≠ z → ∠ x y z ≤ α := by
  rfl

/-- Equivalence unfolding of `IsMaxAngleLe`. -/
@[simp, grind =]
theorem isMaxAngleLe_iff {α : ℝ} {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsMaxAngleLe α S ↔
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x ≠ y → y ≠ z → x ≠ z → ∠ x y z ≤ α := by
  rfl

/-- A subset $S \subseteq \mathbb{R}^d$ has maximum angle strictly less than $\alpha$ if every
triple of pairwise distinct points $x, y, z \in S$ satisfies $\angle x y z < \alpha$. -/
def IsMaxAngleLt (α : ℝ) {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x ≠ y → y ≠ z → x ≠ z → ∠ x y z < α

/-- Definitional unfolding of `IsMaxAngleLt`. -/
theorem isMaxAngleLt_def (α : ℝ) {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsMaxAngleLt α S =
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x ≠ y → y ≠ z → x ≠ z → ∠ x y z < α := by
  rfl

/-- Equivalence unfolding of `IsMaxAngleLt`. -/
@[simp, grind =]
theorem isMaxAngleLt_iff {α : ℝ} {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsMaxAngleLt α S ↔
      ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃z⦄, z ∈ S → x ≠ y → y ≠ z → x ≠ z → ∠ x y z < α := by
  rfl

/-- Monotonicity of `IsMaxAngleLe` in the angle threshold. -/
theorem IsMaxAngleLe.mono_angle {α β : ℝ} (hαβ : α ≤ β) {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsMaxAngleLe α S) : IsMaxAngleLe β S :=
  fun _ hx _ hy _ hz hxy hyz hxz ↦ (hS hx hy hz hxy hyz hxz).trans hαβ

/-- Monotonicity of `IsMaxAngleLt` in the angle threshold. -/
theorem IsMaxAngleLt.mono_angle {α β : ℝ} (hαβ : α ≤ β) {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsMaxAngleLt α S) : IsMaxAngleLt β S :=
  fun _ hx _ hy _ hz hxy hyz hxz ↦ (hS hx hy hz hxy hyz hxz).trans_le hαβ

/-- Restriction of `IsMaxAngleLe` to a subset. -/
theorem IsMaxAngleLe.subset {α : ℝ} {d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsMaxAngleLe α T) (hST : S ⊆ T) : IsMaxAngleLe α S :=
  fun _ hx _ hy _ hz ↦ hT (hST hx) (hST hy) (hST hz)

/-- Restriction of `IsMaxAngleLt` to a subset. -/
theorem IsMaxAngleLt.subset {α : ℝ} {d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsMaxAngleLt α T) (hST : S ⊆ T) : IsMaxAngleLt α S :=
  fun _ hx _ hy _ hz ↦ hT (hST hx) (hST hy) (hST hz)

/-- Strict angle bound `IsMaxAngleLt α S` implies weak angle bound `IsMaxAngleLe α S`. -/
theorem IsMaxAngleLt.isMaxAngleLe {α : ℝ} {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsMaxAngleLt α S) : IsMaxAngleLe α S :=
  fun _ hx _ hy _ hz hxy hyz hxz ↦ (hS hx hy hz hxy hyz hxz).le

/-- Weak angle bound at `α` implies strict angle bound at any `β > α`. -/
theorem IsMaxAngleLe.isMaxAngleLt_of_lt {α β : ℝ} (hαβ : α < β) {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsMaxAngleLe α S) : IsMaxAngleLt β S :=
  fun _ hx _ hy _ hz hxy hyz hxz ↦ (hS hx hy hz hxy hyz hxz).trans_lt hαβ

/-- The empty set vacuously satisfies `IsMaxAngleLt α`. -/
theorem isMaxAngleLt_empty (α : ℝ) (d : ℕ) :
    IsMaxAngleLt α (∅ : Set (EuclideanSpace ℝ (Fin d))) := by simp

/-- The empty set vacuously satisfies `IsMaxAngleLe α`. -/
theorem isMaxAngleLe_empty (α : ℝ) (d : ℕ) :
    IsMaxAngleLe α (∅ : Set (EuclideanSpace ℝ (Fin d))) := by simp

/-- Any singleton subset vacuously satisfies `IsMaxAngleLt α`. -/
theorem isMaxAngleLt_singleton (α : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsMaxAngleLt α ({x} : Set (EuclideanSpace ℝ (Fin d))) := by
  intro a ha b hb _ _ hab _ _
  simp only [mem_singleton_iff] at ha hb
  exact absurd (ha.trans hb.symm) hab

/-- Any singleton subset vacuously satisfies `IsMaxAngleLe α`. -/
theorem isMaxAngleLe_singleton (α : ℝ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    IsMaxAngleLe α ({x} : Set (EuclideanSpace ℝ (Fin d))) :=
  (isMaxAngleLt_singleton α x).isMaxAngleLe

/-- Any two-point subset of $\mathbb{R}^d$ vacuously satisfies `IsMaxAngleLt α` for every
$\alpha$. -/
theorem isMaxAngleLt_pair (α : ℝ) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    IsMaxAngleLt α ({x, y} : Set (EuclideanSpace ℝ (Fin d))) := by
  intro a ha b hb c hc hab hbc hac
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac

/-- Any two-point subset of $\mathbb{R}^d$ vacuously satisfies `IsMaxAngleLe α` for every
$\alpha$. -/
theorem isMaxAngleLe_pair (α : ℝ) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    IsMaxAngleLe α ({x, y} : Set (EuclideanSpace ℝ (Fin d))) :=
  (isMaxAngleLt_pair α x y).isMaxAngleLe

/-- In a pointset with all angles at most $\alpha < \pi$, no three pairwise distinct points are
collinear. -/
theorem IsMaxAngleLe.not_collinear {α : ℝ} (hα : α < Real.pi) {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsMaxAngleLe α S)
    {x y z : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  rintro (rfl | rfl | hzero | hpi)
  · exact hxy rfl
  · exact hyz rfl
  · rw [EuclideanGeometry.angle_eq_zero_iff_ne_and_wbtw] at hzero
    rcases hzero with ⟨_, hwbtw⟩ | ⟨_, hwbtw⟩
    · linarith [Sbtw.angle₁₂₃_eq_pi ⟨hwbtw, hxy, hxz⟩, hS hy hx hz hxy.symm hxz hyz]
    · linarith [Sbtw.angle₁₂₃_eq_pi ⟨hwbtw, hyz.symm, hxz.symm⟩,
        hS hy hz hx hyz hxz.symm hxy.symm]
  · linarith [hS hx hy hz hxy hyz hxz]

/-- Translation invariance of `IsMaxAngleLe`. -/
theorem isMaxAngleLe_image_add_right (α : ℝ) {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    IsMaxAngleLe α ((· + t) '' S) ↔ IsMaxAngleLe α S := by
  refine ⟨fun h x hx y hy z hz hxy hyz hxz ↦ ?_, ?_⟩
  · simpa [EuclideanGeometry.angle] using
      h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)
        (by simpa using hxy) (by simpa using hyz) (by simpa using hxz)
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz hxz
    simpa [EuclideanGeometry.angle] using
      h hx hy hz (by intro e; apply hxy; simp [e]) (by intro e; apply hyz; simp [e])
        (by intro e; apply hxz; simp [e])

/-- Translation invariance of `IsMaxAngleLt`. -/
theorem isMaxAngleLt_image_add_right (α : ℝ) {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    IsMaxAngleLt α ((· + t) '' S) ↔ IsMaxAngleLt α S := by
  refine ⟨fun h x hx y hy z hz hxy hyz hxz ↦ ?_, ?_⟩
  · simpa [EuclideanGeometry.angle] using
      h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)
        (by simpa using hxy) (by simpa using hyz) (by simpa using hxz)
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz hxz
    simpa [EuclideanGeometry.angle] using
      h hx hy hz (by intro e; apply hxy; simp [e]) (by intro e; apply hyz; simp [e])
        (by intro e; apply hxz; simp [e])

private lemma angle_smul_triple {d : ℕ} {r : ℝ} (hr : r ≠ 0)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    ∠ (r • x) (r • y) (r • z) = ∠ x y z := by
  simp only [EuclideanGeometry.angle, vsub_eq_sub, ← smul_sub,
    InnerProductGeometry.angle_smul_smul hr]

/-- Nonzero homothety invariance of `IsMaxAngleLe`. -/
theorem isMaxAngleLe_image_smul (α : ℝ) {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : r ≠ 0) :
    IsMaxAngleLe α ((r • ·) '' S) ↔ IsMaxAngleLe α S := by
  refine ⟨fun h x hx y hy z hz hxy hyz hxz ↦ ?_, ?_⟩
  · have h' := h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)
      (by simpa [hr] using hxy) (by simpa [hr] using hyz) (by simpa [hr] using hxz)
    rwa [angle_smul_triple hr] at h'
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz hxz
    rw [angle_smul_triple hr]
    exact h hx hy hz (by intro e; apply hxy; simp [e]) (by intro e; apply hyz; simp [e])
      (by intro e; apply hxz; simp [e])

/-- Nonzero homothety invariance of `IsMaxAngleLt`. -/
theorem isMaxAngleLt_image_smul (α : ℝ) {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : r ≠ 0) :
    IsMaxAngleLt α ((r • ·) '' S) ↔ IsMaxAngleLt α S := by
  refine ⟨fun h x hx y hy z hz hxy hyz hxz ↦ ?_, ?_⟩
  · have h' := h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)
      (by simpa [hr] using hxy) (by simpa [hr] using hyz) (by simpa [hr] using hxz)
    rwa [angle_smul_triple hr] at h'
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz hxz
    rw [angle_smul_triple hr]
    exact h hx hy hz (by intro e; apply hxy; simp [e]) (by intro e; apply hyz; simp [e])
      (by intro e; apply hxz; simp [e])

private lemma angle_linearIsometry_triple {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (x y z : EuclideanSpace ℝ (Fin d)) :
    ∠ (f x) (f y) (f z) = ∠ x y z := by
  simp only [EuclideanGeometry.angle, vsub_eq_sub, ← map_sub, f.angle_map]

/-- Linear-isometry invariance of `IsMaxAngleLe`. -/
theorem isMaxAngleLe_image_linearIsometry (α : ℝ) {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsMaxAngleLe α (f '' S) ↔ IsMaxAngleLe α S := by
  refine ⟨fun h x hx y hy z hz hxy hyz hxz ↦ ?_, ?_⟩
  · have h' := h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)
      (f.injective.ne hxy) (f.injective.ne hyz) (f.injective.ne hxz)
    rwa [angle_linearIsometry_triple] at h'
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz hxz
    rw [angle_linearIsometry_triple]
    exact h hx hy hz (ne_of_apply_ne f hxy) (ne_of_apply_ne f hyz) (ne_of_apply_ne f hxz)

/-- Linear-isometry invariance of `IsMaxAngleLt`. -/
theorem isMaxAngleLt_image_linearIsometry (α : ℝ) {d m : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsMaxAngleLt α (f '' S) ↔ IsMaxAngleLt α S := by
  refine ⟨fun h x hx y hy z hz hxy hyz hxz ↦ ?_, ?_⟩
  · have h' := h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)
      (f.injective.ne hxy) (f.injective.ne hyz) (f.injective.ne hxz)
    rwa [angle_linearIsometry_triple] at h'
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hxy hyz hxz
    rw [angle_linearIsometry_triple]
    exact h hx hy hz (ne_of_apply_ne f hxy) (ne_of_apply_ne f hyz) (ne_of_apply_ne f hxz)

/-! ### Uniform Finiteness Bound for $\alpha < \pi$ and Extremal Functions -/

private lemma angle_lt_of_dist_sphere_le {d : ℕ} {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ Real.pi / 2)
    {u ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hdist : dist u ω ≤ Real.sin (θ / 2)) :
    InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin d)) (ω : EuclideanSpace ℝ (Fin d)) <
      θ := by
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hnorm :
      2 * Real.sin (InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin d))
          (ω : EuclideanSpace ℝ (Fin d)) / 2) ≤ Real.sin (θ / 2) := by
    rw [← InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle
      (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere ω)]
    simpa [Subtype.dist_eq, dist_eq_norm] using hdist
  by_contra hge
  push Not at hge
  have hmono :
      Real.sin (θ / 2) ≤ Real.sin (InnerProductGeometry.angle (u : EuclideanSpace ℝ (Fin d))
          (ω : EuclideanSpace ℝ (Fin d)) / 2) := by
    refine Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ?_ (by linarith)
    linarith [InnerProductGeometry.angle_le_pi (u : EuclideanSpace ℝ (Fin d))
      (ω : EuclideanSpace ℝ (Fin d))]
  linarith

/-- For every $\alpha < \pi$ and dimension $d$, there is a uniform bound $B$ such that every finite
pointset $S \subseteq \mathbb{R}^d$ with `IsMaxAngleLe α S` has cardinality at most $B$. -/
theorem exists_card_bound_of_lt_pi {α : ℝ} (hα : α < Real.pi) (d : ℕ) :
    ∃ B : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
      IsMaxAngleLe α (S : Set (EuclideanSpace ℝ (Fin d))) → #S ≤ B := by
  let V := EuclideanSpace ℝ (Fin d)
  let α' : ℝ := max α 0
  have hα'₀ : 0 ≤ α' := le_max_right α 0
  have hα'₁ : α' < Real.pi := max_lt hα Real.pi_pos
  let θ : ℝ := (Real.pi - α') / 2
  have hθ₀ : 0 < θ := by dsimp [θ]; linarith
  have hθ₁ : θ ≤ Real.pi / 2 := by dsimp [θ]; linarith
  let ρ : ℝ := Real.sin (θ / 2)
  have hρ : 0 < ρ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  obtain ⟨C, -, hcov, -⟩ :=
    Metric.exists_finset_closedBall_sphere_cover (Set.univ : Set (sphere (0 : V) 1)) hρ
  refine ⟨2 ^ #C, fun S hS ↦ ?_⟩
  classical
  have hS' : IsMaxAngleLe α' (S : Set V) := hS.mono_angle (le_max_left α 0)
  let p : Fin #S ≃ S := S.equivFin.symm
  have hp_ne : ∀ {i j : Fin #S}, i ≠ j → (p j : V) - (p i : V) ≠ 0 :=
    fun hij ↦ sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (p.injective.ne hij.symm))
  let dirSphere : ∀ (i j : Fin #S), i < j → sphere (0 : V) 1 := fun i j hij ↦
    let v := (p j : V) - (p i : V)
    ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hp_ne hij.ne))),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hp_ne hij.ne))]⟩
  have hdir_cov : ∀ (i j : Fin #S) (hij : i < j),
      ∃ c : C, dirSphere i j hij ∈ closedBall (c : sphere (0 : V) 1) ρ := fun i j hij ↦ by
    obtain ⟨ω, hωC, hωball⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ (dirSphere i j hij)))
    exact ⟨⟨ω, hωC⟩, hωball⟩
  let color : ∀ (i j : Fin #S), i < j → C := fun i j hij ↦ Classical.choose (hdir_cov i j hij)
  have hcolor_angle : ∀ (i j : Fin #S) (hij : i < j),
      InnerProductGeometry.angle ((p j : V) - (p i : V)) ((color i j hij : sphere (0 : V) 1) : V) <
        θ := by
    intro i j hij
    have hball := Classical.choose_spec (hdir_cov i j hij)
    rw [mem_closedBall] at hball
    have hang := angle_lt_of_dist_sphere_le hθ₀ hθ₁ hball
    have hvpos : 0 < ‖(p j : V) - (p i : V)‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hp_ne hij.ne))
    dsimp only [color]
    simpa [dirSphere, InnerProductGeometry.angle_smul_left_of_pos _ _ hvpos] using hang
  have hno_chain : ∀ {i j k : Fin #S} (hij : i < j) (hjk : j < k),
      color i j hij ≠ color j k hjk := by
    intro i j k hij hjk heq
    let ω : V := ((color j k hjk : sphere (0 : V) 1) : V)
    have hω_ne : ω ≠ 0 := by
      have hω1 : ‖ω‖ = 1 := norm_eq_of_mem_sphere (color j k hjk).1
      exact norm_ne_zero_iff.mp (by linarith)
    have h1 : InnerProductGeometry.angle ω ((p k : V) - (p j : V)) < θ := by
      rw [InnerProductGeometry.angle_comm]; exact hcolor_angle j k hjk
    have h2 : InnerProductGeometry.angle ((p i : V) - (p j : V)) (-ω) < θ := by
      have hsub : (p i : V) - (p j : V) = -((p j : V) - (p i : V)) := by abel
      rw [hsub, InnerProductGeometry.angle_neg_neg]
      simpa [ω, heq] using hcolor_angle i j hij
    have hpi : Real.pi ≤
        InnerProductGeometry.angle ω ((p k : V) - (p j : V)) +
        ∠ (p k : V) (p j : V) (p i : V) +
        InnerProductGeometry.angle ((p i : V) - (p j : V)) (-ω) := by
      calc Real.pi = InnerProductGeometry.angle ω (-ω) :=
            (InnerProductGeometry.angle_self_neg_of_ne_zero hω_ne).symm
        _ ≤ InnerProductGeometry.angle ω ((p k : V) - (p j : V)) +
            InnerProductGeometry.angle ((p k : V) - (p j : V)) (-ω) :=
            InnerProductGeometry.angle_le_angle_add_angle _ _ _
        _ ≤ InnerProductGeometry.angle ω ((p k : V) - (p j : V)) +
            (InnerProductGeometry.angle ((p k : V) - (p j : V)) ((p i : V) - (p j : V)) +
            InnerProductGeometry.angle ((p i : V) - (p j : V)) (-ω)) := by
            linarith [InnerProductGeometry.angle_le_angle_add_angle
              ((p k : V) - (p j : V)) ((p i : V) - (p j : V)) (-ω)]
        _ = _ := by simp only [EuclideanGeometry.angle, vsub_eq_sub]; ring
    have hle : ∠ (p k : V) (p j : V) (p i : V) ≤ α' :=
      hS' (p k).2 (p j).2 (p i).2
        (Subtype.coe_ne_coe.mpr (p.injective.ne hjk.ne'))
        (Subtype.coe_ne_coe.mpr (p.injective.ne hij.ne'))
        (Subtype.coe_ne_coe.mpr (p.injective.ne (hij.trans hjk).ne'))
    dsimp [θ] at h1 h2
    linarith
  let outProfile : Fin #S → (C → Bool) := fun i c ↦
    decide (∃ (j : Fin #S) (hij : i < j), color i j hij = c)
  have hinj : Function.Injective outProfile := by
    intro i₁ i₂ hprof
    by_contra hne
    wlog hlt : i₁ < i₂ generalizing i₁ i₂
    · exact this hprof.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have htrue : outProfile i₁ (color i₁ i₂ hlt) = true := decide_eq_true ⟨i₂, hlt, rfl⟩
    rw [hprof] at htrue
    obtain ⟨k, h₂k, hk⟩ := of_decide_eq_true htrue
    exact hno_chain hlt h₂k hk.symm
  simpa [Fintype.card_fun, Fintype.card_bool] using Fintype.card_le_of_injective outProfile hinj

/-- Every subset $T \subseteq \mathbb{R}^d$ with maximum angle at most $\alpha < \pi$ is finite. -/
theorem IsMaxAngleLe.finite {α : ℝ} (hα : α < Real.pi) {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : IsMaxAngleLe α T) : T.Finite := by
  obtain ⟨B, hB⟩ := exists_card_bound_of_lt_pi hα d
  by_contra hinf
  obtain ⟨S, hST, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
  have hle := hB S (hT.subset hST)
  omega

/-- Every subset $T \subseteq \mathbb{R}^d$ with maximum angle strictly less than $\alpha < \pi$ is
finite. -/
theorem IsMaxAngleLt.finite {α : ℝ} (hα : α < Real.pi) {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : IsMaxAngleLt α T) : T.Finite :=
  hT.isMaxAngleLe.finite hα

/-- The extremal function $g_\alpha(d)$: the maximum cardinality of a finite subset of
$\mathbb{R}^d$ in which every three distinct points form an angle at most $\alpha$. -/
noncomputable def maxAngleCard (α : ℝ) (d : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
    IsMaxAngleLe α (S : Set (EuclideanSpace ℝ (Fin d))) ∧ #S = n}

/-- Definitional unfolding of `maxAngleCard`. -/
theorem maxAngleCard_def (α : ℝ) (d : ℕ) :
    maxAngleCard α d = sSup {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      IsMaxAngleLe α (S : Set (EuclideanSpace ℝ (Fin d))) ∧ #S = n} := by rfl

/-- The extremal function $f_\alpha(d)$: the maximum cardinality of a finite subset of
$\mathbb{R}^d$ in which every three distinct points form an angle strictly less than $\alpha$. -/
noncomputable def strictMaxAngleCard (α : ℝ) (d : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
    IsMaxAngleLt α (S : Set (EuclideanSpace ℝ (Fin d))) ∧ #S = n}

/-- Definitional unfolding of `strictMaxAngleCard`. -/
theorem strictMaxAngleCard_def (α : ℝ) (d : ℕ) :
    strictMaxAngleCard α d = sSup {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      IsMaxAngleLt α (S : Set (EuclideanSpace ℝ (Fin d))) ∧ #S = n} := by rfl

private lemma nonempty_maxAngleCard_set (α : ℝ) (d : ℕ) :
    {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      IsMaxAngleLe α (S : Set (EuclideanSpace ℝ (Fin d))) ∧ #S = n}.Nonempty :=
  ⟨0, ∅, by simp⟩

private lemma nonempty_strictMaxAngleCard_set (α : ℝ) (d : ℕ) :
    {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      IsMaxAngleLt α (S : Set (EuclideanSpace ℝ (Fin d))) ∧ #S = n}.Nonempty :=
  ⟨0, ∅, by simp⟩

/-- The set of achievable cardinalities under `IsMaxAngleLe α` is bounded above whenever
$\alpha < \pi$. -/
theorem bddAbove_maxAngleCard_set {α : ℝ} (hα : α < Real.pi) (d : ℕ) :
    BddAbove {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      IsMaxAngleLe α (S : Set (EuclideanSpace ℝ (Fin d))) ∧ #S = n} := by
  obtain ⟨B, hB⟩ := exists_card_bound_of_lt_pi hα d
  exact ⟨B, fun _ ⟨S, hS, hcard⟩ ↦ hcard ▸ hB S hS⟩

/-- The set of achievable cardinalities under `IsMaxAngleLt α` is bounded above whenever
$\alpha < \pi$. -/
theorem bddAbove_strictMaxAngleCard_set {α : ℝ} (hα : α < Real.pi) (d : ℕ) :
    BddAbove {n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      IsMaxAngleLt α (S : Set (EuclideanSpace ℝ (Fin d))) ∧ #S = n} := by
  obtain ⟨B, hB⟩ := exists_card_bound_of_lt_pi hα d
  exact ⟨B, fun _ ⟨S, hS, hcard⟩ ↦ hcard ▸ hB S hS.isMaxAngleLe⟩

/-- Every finite pointset with angles at most $\alpha < \pi$ has cardinality at most
`maxAngleCard α d`. -/
theorem card_le_maxAngleCard {α : ℝ} (hα : α < Real.pi) {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : IsMaxAngleLe α (S : Set (EuclideanSpace ℝ (Fin d)))) :
    #S ≤ maxAngleCard α d :=
  le_csSup (bddAbove_maxAngleCard_set hα d) ⟨S, hS, rfl⟩

/-- Lower-bound witness rule for `maxAngleCard`. -/
theorem le_maxAngleCard_of_exists {α : ℝ} (hα : α < Real.pi) {d m : ℕ}
    (h : ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      IsMaxAngleLe α (S : Set (EuclideanSpace ℝ (Fin d))) ∧ m ≤ #S) :
    m ≤ maxAngleCard α d := by
  obtain ⟨S, hS, hm⟩ := h
  exact hm.trans (card_le_maxAngleCard hα hS)

/-- Every subset $T \subseteq \mathbb{R}^d$ with angles at most $\alpha < \pi$ has `Set.ncard` at
most `maxAngleCard α d`. -/
theorem ncard_le_maxAngleCard {α : ℝ} (hα : α < Real.pi) {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : IsMaxAngleLe α T) :
    T.ncard ≤ maxAngleCard α d := by
  have hfin := hT.finite hα
  rw [Set.ncard_eq_toFinset_card T hfin]
  exact card_le_maxAngleCard hα (by simpa using hT)

/-- Every finite pointset with angles strictly less than $\alpha < \pi$ has cardinality at most
`strictMaxAngleCard α d`. -/
theorem card_le_strictMaxAngleCard {α : ℝ} (hα : α < Real.pi) {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : IsMaxAngleLt α (S : Set (EuclideanSpace ℝ (Fin d)))) :
    #S ≤ strictMaxAngleCard α d :=
  le_csSup (bddAbove_strictMaxAngleCard_set hα d) ⟨S, hS, rfl⟩

/-- Lower-bound witness rule for `strictMaxAngleCard`. -/
theorem le_strictMaxAngleCard_of_exists {α : ℝ} (hα : α < Real.pi) {d m : ℕ}
    (h : ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      IsMaxAngleLt α (S : Set (EuclideanSpace ℝ (Fin d))) ∧ m ≤ #S) :
    m ≤ strictMaxAngleCard α d := by
  obtain ⟨S, hS, hm⟩ := h
  exact hm.trans (card_le_strictMaxAngleCard hα hS)

/-- Every subset $T \subseteq \mathbb{R}^d$ with angles strictly less than $\alpha < \pi$ has
`Set.ncard` at most `strictMaxAngleCard α d`. -/
theorem ncard_le_strictMaxAngleCard {α : ℝ} (hα : α < Real.pi) {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT : IsMaxAngleLt α T) :
    T.ncard ≤ strictMaxAngleCard α d := by
  have hfin := hT.finite hα
  rw [Set.ncard_eq_toFinset_card T hfin]
  exact card_le_strictMaxAngleCard hα (by simpa using hT)

/-- For $\alpha < \pi$, the maximum `maxAngleCard α d` is attained by a finite pointset in
$\mathbb{R}^d$. -/
theorem exists_finset_card_eq_maxAngleCard {α : ℝ} (hα : α < Real.pi) (d : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      IsMaxAngleLe α (S : Set (EuclideanSpace ℝ (Fin d))) ∧ #S = maxAngleCard α d :=
  Nat.sSup_mem (nonempty_maxAngleCard_set α d) (bddAbove_maxAngleCard_set hα d)

/-- For $\alpha < \pi$, the maximum `strictMaxAngleCard α d` is attained by a finite pointset in
$\mathbb{R}^d$. -/
theorem exists_finset_card_eq_strictMaxAngleCard {α : ℝ} (hα : α < Real.pi) (d : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      IsMaxAngleLt α (S : Set (EuclideanSpace ℝ (Fin d))) ∧ #S = strictMaxAngleCard α d :=
  Nat.sSup_mem (nonempty_strictMaxAngleCard_set α d) (bddAbove_strictMaxAngleCard_set hα d)

/-- Upper-bound characterization of `maxAngleCard α d` for $\alpha < \pi$. -/
theorem maxAngleCard_le_iff {α : ℝ} (hα : α < Real.pi) {d m : ℕ} :
    maxAngleCard α d ≤ m ↔
      ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
        IsMaxAngleLe α (S : Set (EuclideanSpace ℝ (Fin d))) → #S ≤ m := by
  refine ⟨fun hm S hS ↦ (card_le_maxAngleCard hα hS).trans hm, fun hm ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_finset_card_eq_maxAngleCard hα d
  exact hcard ▸ hm S hS

/-- Upper-bound characterization of `strictMaxAngleCard α d` for $\alpha < \pi$. -/
theorem strictMaxAngleCard_le_iff {α : ℝ} (hα : α < Real.pi) {d m : ℕ} :
    strictMaxAngleCard α d ≤ m ↔
      ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
        IsMaxAngleLt α (S : Set (EuclideanSpace ℝ (Fin d))) → #S ≤ m := by
  refine ⟨fun hm S hS ↦ (card_le_strictMaxAngleCard hα hS).trans hm, fun hm ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_finset_card_eq_strictMaxAngleCard hα d
  exact hcard ▸ hm S hS

/-- For $\alpha < \pi$, $f_\alpha(d) \le g_\alpha(d)$. -/
theorem strictMaxAngleCard_le_maxAngleCard {α : ℝ} (hα : α < Real.pi) (d : ℕ) :
    strictMaxAngleCard α d ≤ maxAngleCard α d :=
  (strictMaxAngleCard_le_iff hα).mpr fun _ hS ↦ card_le_maxAngleCard hα hS.isMaxAngleLe

/-- Monotonicity of $g_\alpha(d)$ in $\alpha$ on $(-\infty, \pi)$. -/
theorem maxAngleCard_mono_angle {α β : ℝ} (hαβ : α ≤ β) (hβ : β < Real.pi) (d : ℕ) :
    maxAngleCard α d ≤ maxAngleCard β d :=
  (maxAngleCard_le_iff (hαβ.trans_lt hβ)).mpr fun _ hS ↦
    card_le_maxAngleCard hβ (hS.mono_angle hαβ)

/-- Monotonicity of $f_\alpha(d)$ in $\alpha$ on $(-\infty, \pi)$. -/
theorem strictMaxAngleCard_mono_angle {α β : ℝ} (hαβ : α ≤ β) (hβ : β < Real.pi) (d : ℕ) :
    strictMaxAngleCard α d ≤ strictMaxAngleCard β d :=
  (strictMaxAngleCard_le_iff (hαβ.trans_lt hβ)).mpr fun _ hS ↦
    card_le_strictMaxAngleCard hβ (hS.mono_angle hαβ)

/-- For $\alpha < \beta < \pi$, $g_\alpha(d) \le f_\beta(d)$. -/
theorem maxAngleCard_le_strictMaxAngleCard_of_lt {α β : ℝ} (hαβ : α < β) (hβ : β < Real.pi)
    (d : ℕ) : maxAngleCard α d ≤ strictMaxAngleCard β d :=
  (maxAngleCard_le_iff (hαβ.trans hβ)).mpr fun _ hS ↦
    card_le_strictMaxAngleCard hβ (hS.isMaxAngleLt_of_lt hαβ)

/-- In dimension $d \ge 1$, any two distinct points witness $2 \le f_\alpha(d)$ for
$\alpha < \pi$. -/
theorem two_le_strictMaxAngleCard {α : ℝ} (hα : α < Real.pi) {d : ℕ} (hd : 1 ≤ d) :
    2 ≤ strictMaxAngleCard α d := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hne : (0 : EuclideanSpace ℝ (Fin d)) ≠ e₀ := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) h
    simp [e₀] at h0
  refine le_strictMaxAngleCard_of_exists hα ⟨{0, e₀}, ?_, (Finset.card_pair hne).ge⟩
  rw [Finset.coe_pair]
  exact isMaxAngleLt_pair α 0 e₀

/-- In dimension $d \ge 1$, $2 \le g_\alpha(d)$ for $\alpha < \pi$. -/
theorem two_le_maxAngleCard {α : ℝ} (hα : α < Real.pi) {d : ℕ} (hd : 1 ≤ d) :
    2 ≤ maxAngleCard α d :=
  (two_le_strictMaxAngleCard hα hd).trans (strictMaxAngleCard_le_maxAngleCard hα d)

/-! ### Section 2: Exact Values for $\alpha \le \pi / 3$ and the Regular $d$-Simplex -/

/-- For $d \ge 1$ and $\alpha \le \pi / 3$, the angle-sum identity in a triangle forces
$f_\alpha(d) = 2$. -/
theorem strictMaxAngleCard_eq_two {α : ℝ} {d : ℕ} (hd : 1 ≤ d) (hα : α ≤ Real.pi / 3) :
    strictMaxAngleCard α d = 2 := by
  have hα_pi : α < Real.pi := by linarith [Real.pi_pos]
  refine le_antisymm ((strictMaxAngleCard_le_iff hα_pi).mpr fun S hS ↦ ?_)
    (two_le_strictMaxAngleCard hα_pi hd)
  by_contra hgt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (not_le.mp hgt)
  linarith [EuclideanGeometry.angle_add_angle_add_angle_eq_pi z hxy.symm,
    hS hx hy hz hxy hyz hxz, hS hy hz hx hyz hxz.symm hxy.symm,
    hS hz hx hy hxz.symm hxy hyz.symm]

/-- For $d \ge 1$ and $\alpha < \pi / 3$, the angle-sum identity in a triangle forces
$g_\alpha(d) = 2$. -/
theorem maxAngleCard_eq_two {α : ℝ} {d : ℕ} (hd : 1 ≤ d) (hα : α < Real.pi / 3) :
    maxAngleCard α d = 2 := by
  have hα_pi : α < Real.pi := by linarith [Real.pi_pos]
  refine le_antisymm ((maxAngleCard_le_iff hα_pi).mpr fun S hS ↦ ?_)
    (two_le_maxAngleCard hα_pi hd)
  by_contra hgt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (not_le.mp hgt)
  linarith [EuclideanGeometry.angle_add_angle_add_angle_eq_pi z hxy.symm,
    hS hx hy hz hxy hyz hxz, hS hy hz hx hyz hxz.symm hxy.symm,
    hS hz hx hy hxz.symm hxy hyz.symm]

private lemma equilateral_of_angles_le_pi_div_three {d : ℕ}
    {x y z : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y)
    (h1 : ∠ x y z ≤ Real.pi / 3) (h2 : ∠ y z x ≤ Real.pi / 3) (h3 : ∠ z x y ≤ Real.pi / 3) :
    dist x y = dist y z ∧ dist y z = dist z x := by
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi z hxy.symm
  have ha1 : ∠ x y z = Real.pi / 3 := by linarith
  have ha2 : ∠ y z x = Real.pi / 3 := by linarith
  have ha3 : ∠ z x y = Real.pi / 3 := by linarith
  have hc1 :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle x y z
  have hc2 :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle y z x
  have hc3 :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle z x y
  rw [ha1, Real.cos_pi_div_three, dist_comm x z, dist_comm z y] at hc1
  rw [ha2, Real.cos_pi_div_three, dist_comm y x, dist_comm x z] at hc2
  rw [ha3, Real.cos_pi_div_three, dist_comm z y, dist_comm y x] at hc3
  refine ⟨?_, ?_⟩ <;>
    nlinarith [sq_nonneg (dist x y - dist y z), sq_nonneg (dist y z - dist z x),
      sq_nonneg (dist z x - dist x y)]

private lemma angle_eq_pi_div_three_of_equilateral {d : ℕ}
    {x y z : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hxy : x ≠ y)
    (h1 : dist x y = r) (h2 : dist y z = r) (h3 : dist x z = r) :
    ∠ x y z = Real.pi / 3 := by
  have hr : 0 < r := h1 ▸ dist_pos.mpr hxy
  have hc :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle x y z
  rw [h3, h1, dist_comm z y, h2] at hc
  have hcos : Real.cos (∠ x y z) = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]
    have hr2 : 2 * r * r ≠ 0 := by positivity
    calc Real.cos (∠ x y z) = r * r / (2 * r * r) := by rw [eq_div_iff hr2]; linarith
      _ = 1 / 2 := by field_simp
  exact Real.injOn_cos
    ⟨EuclideanGeometry.angle_nonneg x y z, EuclideanGeometry.angle_le_pi x y z⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos

/-- A subset $S \subseteq \mathbb{R}^d$ has all angles at most $\pi / 3$ if and only if all
pairwise distances between distinct points of $S$ are equal. -/
theorem isMaxAngleLe_pi_div_three_iff_equilateral {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsMaxAngleLe (Real.pi / 3) S ↔
      ∃ r ≥ 0, ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → dist x y = r := by
  constructor
  · intro hS
    by_cases hpair : ∃ x₀ ∈ S, ∃ y₀ ∈ S, x₀ ≠ y₀
    · obtain ⟨x₀, hx₀, y₀, hy₀, hx₀y₀⟩ := hpair
      refine ⟨dist x₀ y₀, dist_nonneg, fun x hx y hy hxy ↦ ?_⟩
      have heq_base : ∀ z ∈ S, z ≠ x₀ → z ≠ y₀ →
          dist z x₀ = dist x₀ y₀ ∧ dist z y₀ = dist x₀ y₀ := fun z hz hzx₀ hzy₀ ↦ by
        have eq1 := equilateral_of_angles_le_pi_div_three hzx₀
          (hS hz hx₀ hy₀ hzx₀ hx₀y₀ hzy₀)
          (hS hx₀ hy₀ hz hx₀y₀ hzy₀.symm hzx₀.symm)
          (hS hy₀ hz hx₀ hzy₀.symm hzx₀ hx₀y₀.symm)
        exact ⟨eq1.1, by rw [dist_comm z y₀, ← eq1.2]⟩
      rcases eq_or_ne x x₀ with rfl | hxx₀
      · rcases eq_or_ne y y₀ with rfl | hyy₀
        · rfl
        · rw [dist_comm]; exact (heq_base y hy hxy.symm hyy₀).1
      · rcases eq_or_ne x y₀ with rfl | hxy₀
        · rcases eq_or_ne y x₀ with rfl | hyx₀
          · exact dist_comm x y
          · rw [dist_comm]; exact (heq_base y hy hyx₀ hxy.symm).2
        · have hx_eq := heq_base x hx hxx₀ hxy₀
          rcases eq_or_ne y x₀ with rfl | hyx₀
          · exact hx_eq.1
          · rcases eq_or_ne y y₀ with rfl | hyy₀
            · exact hx_eq.2
            · have htri := equilateral_of_angles_le_pi_div_three hxy
                (hS hx hy hx₀ hxy hyx₀ hxx₀)
                (hS hy hx₀ hx hyx₀ hxx₀.symm hxy.symm)
                (hS hx₀ hx hy hxx₀.symm hxy hyx₀.symm)
              rw [htri.1, htri.2, dist_comm x₀ x, hx_eq.1]
    · push Not at hpair
      exact ⟨0, le_rfl, fun x hx y hy hxy ↦ absurd (hpair x hx y hy) hxy⟩
  · rintro ⟨r, _, hr⟩ x hx y hy z hz hxy hyz hxz
    exact (angle_eq_pi_div_three_of_equilateral hxy
      (hr hx hy hxy) (hr hy hz hyz) (hr hx hz hxz)).le

/-- If $u$ and $v$ are unit vectors in $\mathbb{R}^d$ at distance $1$ from one another, then
$\langle u, v \rangle = 1 / 2$. -/
theorem inner_eq_half_of_norm_eq_one_of_dist_eq_one {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : dist u v = 1) :
    ⟪u, v⟫ = 1 / 2 := by
  have hsq : ‖u - v‖ ^ 2 = 1 := by rw [← dist_eq_norm, huv, one_pow]
  rw [norm_sub_sq_real, hu, hv] at hsq
  linarith

/-- Marinov's linear-dependence contradiction: no unit vector $w$ having inner product $1 / 2$ with
each of a finite family of unit vectors $v_i$ (themselves having pairwise inner product $1 / 2$)
can be expressed as a linear combination $\sum_i k_i v_i$, since taking inner products forces
$k_j = 1 / (m + 1)$ for all $j$, yielding $\|w\| \le m / (m + 1) < 1$. -/
theorem not_eq_sum_smul_of_norm_eq_one_and_inner_eq_half {ι : Type*} [Fintype ι] {d : ℕ}
    {v : ι → EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin d)}
    (hw : ‖w‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (hwv : ∀ i, ⟪w, v i⟫ = 1 / 2) (hvv : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 1 / 2)
    (k : ι → ℝ) : w ≠ ∑ i, k i • v i := by
  classical
  intro hsum
  have hinner_eq : ∀ j : ι, (1 / 2 : ℝ) = k j / 2 + (∑ i, k i) / 2 := fun j ↦ by
    have hj : ⟪w, v j⟫ = ∑ i, k i * ⟪v i, v j⟫ := by
      rw [hsum, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
    rw [hwv j, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hj
    have hdiag : ⟪v j, v j⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv j, one_pow]
    have hoff : ∑ i ∈ Finset.univ.erase j, k i * ⟪v i, v j⟫ =
        ∑ i ∈ Finset.univ.erase j, k i / 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hvv i j (Finset.ne_of_mem_erase hi)]; ring
    rw [hdiag, mul_one, hoff, ← Finset.sum_div] at hj
    linarith [(Finset.add_sum_erase Finset.univ k (Finset.mem_univ j)).symm]
  let M : ℝ := (∑ i, k i) / 2
  have hkj_const : ∀ j : ι, k j = 1 - 2 * M := fun j ↦ by
    have := hinner_eq j; dsimp [M]; linarith
  have hM_sum : 2 * M = (Fintype.card ι : ℝ) * (1 - 2 * M) := by
    calc 2 * M = ∑ i : ι, k i := by dsimp [M]; ring
      _ = ∑ _i : ι, (1 - 2 * M) := Finset.sum_congr rfl fun i _ ↦ hkj_const i
      _ = (Fintype.card ι : ℝ) * (1 - 2 * M) := by simp; ring
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
  have hkj_val : ∀ j : ι, k j = 1 / ((Fintype.card ι : ℝ) + 1) := fun j ↦ by
    rw [hkj_const j, eq_div_iff hcard_pos.ne']; linarith
  have hnorm_le : ‖w‖ ≤ (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) := by
    rw [hsum]
    calc ‖∑ i, k i • v i‖ ≤ ∑ i, ‖k i • v i‖ := norm_sum_le _ _
      _ = ∑ _i : ι, (1 / ((Fintype.card ι : ℝ) + 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, hv i, mul_one, hkj_val i, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) := by simp [div_eq_mul_inv]
  have hlt_one : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) < 1 := by
    rw [div_lt_one hcard_pos]; linarith
  linarith

/-- Any family of unit vectors in $\mathbb{R}^d$ whose distinct pairs all have inner product
$1 / 2$ is linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_of_norm_eq_one_and_inner_eq_half {ι : Type*} {d : ℕ}
    {v : ι → EuclideanSpace ℝ (Fin d)} (hv : ∀ i, ‖v i‖ = 1)
    (hvv : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 1 / 2) :
    LinearIndependent ℝ v := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum j₀ hj₀
  by_contra hgj₀
  let s' : Finset ι := s.erase j₀
  have hsplit : g j₀ • v j₀ + ∑ i ∈ s', g i • v i = 0 := by
    rwa [← Finset.add_sum_erase _ _ hj₀] at hsum
  have hexpr : v j₀ = ∑ i : s', (-(g i / g j₀)) • v i := by
    rw [Finset.univ_eq_attach, Finset.sum_attach s' fun i ↦ (-(g i / g j₀)) • v i]
    calc v j₀ = (g j₀)⁻¹ • (g j₀ • v j₀) := (inv_smul_smul₀ hgj₀ (v j₀)).symm
      _ = (g j₀)⁻¹ • (-∑ i ∈ s', g i • v i) := by rw [eq_neg_of_add_eq_zero_left hsplit]
      _ = ∑ i ∈ s', (-(g i / g j₀)) • v i := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, ← neg_smul]; congr 1; ring
  exact not_eq_sum_smul_of_norm_eq_one_and_inner_eq_half (hv j₀) (fun i : s' ↦ hv i)
    (fun i : s' ↦ hvv j₀ i (Finset.ne_of_mem_erase i.2).symm)
    (fun (i j : s') hij ↦ hvv i j (Subtype.coe_ne_coe.mpr hij))
    (fun i : s' ↦ -(g i / g j₀)) hexpr

/-- Construction of a regular $d$-simplex in $\mathbb{R}^d$ of cardinality $d + 1$ with all
pairwise distances equal to $1$, obtained by embedding the scaled basis vertices
$(0, \dots, 1 / \sqrt{2}, \dots, 0) \in \mathbb{R}^{d + 1}$ via the hyperplane
$\sum_{i=1}^{d+1} x_i = 1 / \sqrt{2}$. -/
theorem exists_equilateral_finset_card_succ (d : ℕ) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      #S = d + 1 ∧ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → dist x y = 1 := by
  classical
  let V := EuclideanSpace ℝ (Fin (d + 1))
  let r : ℝ := 1 / √2
  let e : Fin (d + 1) → V := fun i ↦ EuclideanSpace.single i r
  have he_norm_sq : ∀ i : Fin (d + 1), ‖e i‖ ^ 2 = 1 / 2 := fun i ↦ by
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have he_dist : ∀ {i j : Fin (d + 1)}, i ≠ j → dist (e i) (e j) = 1 := fun {i j} hij ↦ by
    have hsq : dist (e i) (e j) ^ 2 = 1 := by
      have hij0 : ⟪e i, e j⟫ = 0 := by
        dsimp [e]
        rw [EuclideanSpace.inner_single_left, PiLp.single_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        simp
      rw [dist_eq_norm, norm_sub_sq_real, he_norm_sq i, he_norm_sq j, hij0]; ring
    nlinarith [ (dist_nonneg : 0 ≤ dist (e i) (e j)) ]
  let ones : V := WithLp.toLp 2 (fun _ : Fin (d + 1) ↦ (1 : ℝ))
  have hones_ne : ones ≠ 0 := by
    intro h0
    have hval : ones.ofLp 0 = 0 := by rw [h0]; rfl
    norm_num [ones] at hval
  have he_mem : ∀ i : Fin (d + 1), e i - e 0 ∈ (ℝ ∙ ones)ᗮ := fun i ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hinner : ∀ j : Fin (d + 1), ⟪e j, ones⟫ = r := fun j ↦ by
      dsimp [e, ones]; rw [EuclideanSpace.inner_single_left]; simp
    rw [inner_sub_left, hinner i, hinner 0, sub_self]
  let hfact : Fact (Module.finrank ℝ V = d + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hfinrank : Module.finrank ℝ (ℝ ∙ ones)ᗮ = d :=
    @Submodule.finrank_orthogonal_span_singleton ℝ V _ _ _ d hfact ones hones_ne
  let b : OrthonormalBasis (Fin d) ℝ (ℝ ∙ ones)ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ ones)ᗮ).reindex (finCongr hfinrank)
  let p : Fin (d + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ b.repr ⟨e i - e 0, he_mem i⟩
  have hp_dist : ∀ {i j : Fin (d + 1)}, i ≠ j → dist (p i) (p j) = 1 := fun {i j} hij ↦ by
    calc dist (p i) (p j)
        = dist (⟨e i - e 0, he_mem i⟩ : (ℝ ∙ ones)ᗮ) ⟨e j - e 0, he_mem j⟩ := b.repr.dist_map _ _
      _ = dist (e i) (e j) := by rw [Subtype.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right,
          dist_eq_norm]
      _ = 1 := he_dist hij
  have hp_inj : Function.Injective p := fun i j hij ↦ by
    by_contra hne
    have hd1 := hp_dist hne
    rw [hij, dist_self] at hd1; norm_num at hd1
  refine ⟨Finset.univ.image p, ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact hp_dist (ne_of_apply_ne p hxy)

/-- For all $d \ge 1$, the maximum cardinality of a pointset in $\mathbb{R}^d$ with all angles at
most $\pi / 3$ is $g_{\pi / 3}(d) = d + 1$. -/
theorem maxAngleCard_pi_div_three {d : ℕ} (hd : 1 ≤ d) :
    maxAngleCard (Real.pi / 3) d = d + 1 := by
  classical
  let V := EuclideanSpace ℝ (Fin d)
  have hpi : Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
  refine le_antisymm ?_ ?_
  · rw [maxAngleCard_le_iff hpi]
    intro S hS
    by_cases hcard2 : #S ≤ 2
    · omega
    · obtain ⟨x₀, hx₀, y₀, hy₀, _, _, hx₀y₀, -, -⟩ :=
        Finset.two_lt_card.mp (not_le.mp hcard2)
      obtain ⟨r, -, hr⟩ := isMaxAngleLe_pi_div_three_iff_equilateral.mp hS
      have hr_pos : 0 < r := hr hx₀ hy₀ hx₀y₀ ▸ dist_pos.mpr hx₀y₀
      let S' : Finset V := S.erase x₀
      let v : S' → V := fun x ↦ r⁻¹ • ((x : V) - x₀)
      have hv_norm : ∀ x : S', ‖v x‖ = 1 := fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), ← dist_eq_norm,
          hr (Finset.mem_of_mem_erase x.2) hx₀ (Finset.ne_of_mem_erase x.2),
          inv_mul_cancel₀ hr_pos.ne']
      have hv_dist : ∀ x y : S', x ≠ y → dist (v x) (v y) = 1 := fun x y hxy ↦ by
        calc dist (v x) (v y) = ‖r⁻¹ • (((x : V) - x₀) - ((y : V) - x₀))‖ := by
              rw [dist_eq_norm, ← smul_sub]
          _ = r⁻¹ * dist (x : V) (y : V) := by
              rw [sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hr_pos), dist_eq_norm]
          _ = 1 := by
              rw [hr (Finset.mem_of_mem_erase x.2) (Finset.mem_of_mem_erase y.2)
                (Subtype.coe_ne_coe.mpr hxy), inv_mul_cancel₀ hr_pos.ne']
      have hli : LinearIndependent ℝ v :=
        linearIndependent_of_norm_eq_one_and_inner_eq_half hv_norm fun x y hxy ↦
          inner_eq_half_of_norm_eq_one_of_dist_eq_one (hv_norm x) (hv_norm y) (hv_dist x y hxy)
      have hcard_S' : #S' ≤ d := by
        simpa [V, finrank_euclideanSpace_fin] using hli.fintype_card_le_finrank
      have hcard_S : #S' + 1 = #S := Finset.card_erase_add_one hx₀
      omega
  · obtain ⟨S, hcard, heq⟩ := exists_equilateral_finset_card_succ d
    exact le_maxAngleCard_of_exists hpi
      ⟨S, isMaxAngleLe_pi_div_three_iff_equilateral.mpr ⟨1, zero_le_one, heq⟩, hcard.ge⟩

/-! ### Section 3 Shared Definitions: Hypergraph Bound, Linear-Scale Asymptotics, Entropy Rate -/

/-- The denominator $\sum_{j = \lceil c k \rceil}^{k} \binom{k}{j} \binom{d - k}{k - j}$ bounding
the number of $k$-subsets intersecting a given $k$-subset in at least $\lceil c k \rceil$
elements. -/
noncomputable def hypergraphDenom (d k : ℕ) (c : ℝ) : ℕ :=
  ∑ j ∈ Finset.Icc ⌈c * (k : ℝ)⌉₊ k, k.choose j * (d - k).choose (k - j)

/-- Definitional unfolding of `hypergraphDenom`. -/
theorem hypergraphDenom_def (d k : ℕ) (c : ℝ) :
    hypergraphDenom d k c =
      ∑ j ∈ Finset.Icc ⌈c * (k : ℝ)⌉₊ k, k.choose j * (d - k).choose (k - j) := by rfl

/-- For $c < 1$ and $k \ge 1$, the index $j = k$ belongs to $[\lceil c k \rceil, k]$ with summand
$\binom{k}{k} \binom{d - k}{0} = 1$, so `hypergraphDenom d k c > 0`. -/
theorem hypergraphDenom_pos {c : ℝ} (hc : c < 1) {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    0 < hypergraphDenom d k c := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hceil_le : ⌈c * (k : ℝ)⌉₊ ≤ k :=
    Nat.ceil_le.mpr (by linarith [mul_lt_mul_of_pos_right hc hk_pos])
  have hmem : k ∈ Finset.Icc ⌈c * (k : ℝ)⌉₊ k := Finset.mem_Icc.mpr ⟨hceil_le, le_rfl⟩
  rw [hypergraphDenom_def]
  have hle : k.choose k * (d - k).choose (k - k) ≤
      ∑ j ∈ Finset.Icc ⌈c * (k : ℝ)⌉₊ k, k.choose j * (d - k).choose (k - j) :=
    Finset.single_le_sum (f := fun j ↦ k.choose j * (d - k).choose (k - j))
      (fun _ _ ↦ Nat.zero_le _) hmem
  simp at hle
  omega

/-- The greedy uniform-hypergraph size lower bound
$A(d, k, c) = \binom{d}{k} / \sum_{j = \lceil c k \rceil}^{k} \binom{k}{j} \binom{d - k}{k - j}$
for $k$-uniform hypergraphs on $d$ vertices. -/
noncomputable def hypergraphBound (d k : ℕ) (c : ℝ) : ℝ :=
  (d.choose k : ℝ) / (hypergraphDenom d k c : ℝ)

/-- Definitional unfolding of `hypergraphBound`. -/
theorem hypergraphBound_def (d k : ℕ) (c : ℝ) :
    hypergraphBound d k c = (d.choose k : ℝ) / (hypergraphDenom d k c : ℝ) := by rfl

/-- Nonnegativity of `hypergraphBound`. -/
theorem hypergraphBound_nonneg (d k : ℕ) (c : ℝ) : 0 ≤ hypergraphBound d k c :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Strict positivity of `hypergraphBound d k c` when $c < 1$ and $1 \le k \le d$. -/
theorem hypergraphBound_pos {d k : ℕ} {c : ℝ} (hc : c < 1) (hk : 1 ≤ k) (hdk : k ≤ d) :
    0 < hypergraphBound d k c :=
  div_pos (Nat.cast_pos.mpr (Nat.choose_pos hdk)) (Nat.cast_pos.mpr (hypergraphDenom_pos hc hk d))

/-- Marinov's linear-scale asymptotic lower relation $f \gtrapprox g$: for every $\delta > 0$,
$f(d) - g(d) > -d \delta$ holds for all sufficiently large $d$. -/
def LinearGeApprox (f g : ℕ → ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ d : ℕ in Filter.atTop, f d - g d > -(d : ℝ) * δ

/-- Definitional unfolding of `LinearGeApprox`. -/
theorem linearGeApprox_def (f g : ℕ → ℝ) :
    LinearGeApprox f g = ∀ δ > 0, ∀ᶠ d : ℕ in Filter.atTop, f d - g d > -(d : ℝ) * δ := by rfl

/-- Equivalence unfolding of `LinearGeApprox`. -/
@[simp, grind =]
theorem linearGeApprox_iff {f g : ℕ → ℝ} :
    LinearGeApprox f g ↔ ∀ δ > 0, ∀ᶠ d : ℕ in Filter.atTop, -(d : ℝ) * δ < f d - g d := by rfl

/-- Reflexivity of `LinearGeApprox`. -/
@[refl]
theorem LinearGeApprox.refl (f : ℕ → ℝ) : LinearGeApprox f f := fun δ hδ ↦ by
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  nlinarith

/-- Transitivity of `LinearGeApprox`. -/
theorem LinearGeApprox.trans {f g h : ℕ → ℝ} (hfg : LinearGeApprox f g)
    (hgh : LinearGeApprox g h) : LinearGeApprox f h := fun δ hδ ↦ by
  filter_upwards [hfg (δ / 2) (half_pos hδ), hgh (δ / 2) (half_pos hδ)] with d hd1 hd2
  linarith

/-- Eventual pointwise inequality $g(d) \le f(d)$ implies $f \gtrapprox g$. -/
theorem LinearGeApprox.of_eventually_ge {f g : ℕ → ℝ}
    (h : ∀ᶠ d in Filter.atTop, g d ≤ f d) : LinearGeApprox f g := fun δ hδ ↦ by
  filter_upwards [h, Filter.eventually_ge_atTop 1] with d hle hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  nlinarith

/-- Addition of `LinearGeApprox` relations. -/
theorem LinearGeApprox.add {f₁ g₁ f₂ g₂ : ℕ → ℝ} (h₁ : LinearGeApprox f₁ g₁)
    (h₂ : LinearGeApprox f₂ g₂) :
    LinearGeApprox (fun d ↦ f₁ d + f₂ d) (fun d ↦ g₁ d + g₂ d) := fun δ hδ ↦ by
  filter_upwards [h₁ (δ / 2) (half_pos hδ), h₂ (δ / 2) (half_pos hδ)] with d hd1 hd2
  linarith

/-- Marinov's linear-scale asymptotic equivalence $f \approx g$, defined by $f \gtrapprox g$ and
$g \gtrapprox f$. -/
def LinearApprox (f g : ℕ → ℝ) : Prop :=
  LinearGeApprox f g ∧ LinearGeApprox g f

/-- Definitional unfolding of `LinearApprox`. -/
theorem linearApprox_def (f g : ℕ → ℝ) :
    LinearApprox f g = (LinearGeApprox f g ∧ LinearGeApprox g f) := by rfl

/-- Equivalence unfolding of `LinearApprox`. -/
@[simp, grind =]
theorem linearApprox_iff {f g : ℕ → ℝ} :
    LinearApprox f g ↔ LinearGeApprox f g ∧ LinearGeApprox g f := by rfl

/-- Reflexivity of `LinearApprox`. -/
@[refl]
theorem LinearApprox.refl (f : ℕ → ℝ) : LinearApprox f f :=
  ⟨LinearGeApprox.refl f, LinearGeApprox.refl f⟩

/-- Symmetry of `LinearApprox`. -/
@[symm]
theorem LinearApprox.symm {f g : ℕ → ℝ} (h : LinearApprox f g) : LinearApprox g f := ⟨h.2, h.1⟩

/-- Transitivity of `LinearApprox`. -/
theorem LinearApprox.trans {f g h : ℕ → ℝ} (hfg : LinearApprox f g) (hgh : LinearApprox g h) :
    LinearApprox f h :=
  ⟨hfg.1.trans hgh.1, hgh.2.trans hfg.2⟩

/-- Addition of `LinearApprox` equivalences. -/
theorem LinearApprox.add {f₁ g₁ f₂ g₂ : ℕ → ℝ} (h₁ : LinearApprox f₁ g₁)
    (h₂ : LinearApprox f₂ g₂) :
    LinearApprox (fun d ↦ f₁ d + f₂ d) (fun d ↦ g₁ d + g₂ d) :=
  ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

/-- Negation of a `LinearApprox` equivalence. -/
theorem LinearApprox.neg {f g : ℕ → ℝ} (h : LinearApprox f g) :
    LinearApprox (fun d ↦ -f d) (fun d ↦ -g d) := by
  refine ⟨fun δ hδ ↦ ?_, fun δ hδ ↦ ?_⟩
  · filter_upwards [h.2 δ hδ] with d hd; linarith
  · filter_upwards [h.1 δ hδ] with d hd; linarith

/-- Subtraction of `LinearApprox` equivalences. -/
theorem LinearApprox.sub {f₁ g₁ f₂ g₂ : ℕ → ℝ} (h₁ : LinearApprox f₁ g₁)
    (h₂ : LinearApprox f₂ g₂) :
    LinearApprox (fun d ↦ f₁ d - f₂ d) (fun d ↦ g₁ d - g₂ d) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Characterization of $f \approx g$ as $(f(d) - g(d)) / d \to 0$ as $d \to \infty$. -/
theorem linearApprox_iff_tendsto_div {f g : ℕ → ℝ} :
    LinearApprox f g ↔
      Filter.Tendsto (fun d : ℕ ↦ (f d - g d) / (d : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_nhds, linearApprox_iff, linearGeApprox_iff, linearGeApprox_iff]
  constructor
  · rintro ⟨h1, h2⟩ ε hε
    filter_upwards [h1 ε hε, h2 ε hε, Filter.eventually_ge_atTop 1] with d hd1 hd2 hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · intro h
    refine ⟨fun δ hδ ↦ ?_, fun δ hδ ↦ ?_⟩ <;>
      filter_upwards [h δ hδ, Filter.eventually_ge_atTop 1] with d hd hge <;>
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hge <;>
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hd_pos, div_lt_iff₀ hd_pos, abs_lt] at hd <;>
      linarith

/-- Logarithmic growth satisfies $\log d \approx 0$ on linear scale. -/
theorem linearApprox_log_zero :
    LinearApprox (fun d : ℕ ↦ Real.log (d : ℝ)) (fun _ ↦ 0) := by
  rw [linearApprox_iff_tendsto_div]
  have h :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

/-- Marinov's exponent rate function
$H(a, b) = -a b \log a - 2 (1 - a) \log (1 - a) + a b \log b + 2 a (1 - b) \log (1 - b)
+ (1 - 2 a + a b) \log (1 - 2 a + a b)$. -/
noncomputable def entropyRate (a b : ℝ) : ℝ :=
  -a * b * Real.log a - 2 * (1 - a) * Real.log (1 - a) + a * b * Real.log b +
    2 * a * (1 - b) * Real.log (1 - b) +
    (1 - 2 * a + a * b) * Real.log (1 - 2 * a + a * b)

/-- Definitional unfolding of `entropyRate`. -/
theorem entropyRate_def (a b : ℝ) :
    entropyRate a b =
      -a * b * Real.log a - 2 * (1 - a) * Real.log (1 - a) + a * b * Real.log b +
        2 * a * (1 - b) * Real.log (1 - b) +
        (1 - 2 * a + a * b) * Real.log (1 - 2 * a + a * b) := by rfl

end Papers.arxiv_2110_02415
