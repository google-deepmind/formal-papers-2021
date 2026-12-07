module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401 (v4), https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 Pertti Mattila, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Papers.arxiv_2103_16401.Space

import Mathlib.LinearAlgebra.PID
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Homogeneous Parabolic Subspaces, Projections, Compact Grassmannian, and Flat Measures

This module formalizes the geometry and measure theory of horizontal, vertical, and homogeneous
planes in $\mathbb{P}^n = \mathbb{R}^n \times \mathbb{R}$:

1. **Horizontal, vertical, and homogeneous subspaces** (`H(n, m)`, `V(n, m)`, `P(n, m)`), dimension
   bounds, disjointness, boundary cases $P(n, 1) = H(n, 1)$ and $P(n, n + 1) = V(n, n + 1)$,
   nonemptiness witnesses, dilation invariance, and vertical splitting $V = (V \cap H) \oplus T$.
2. **Orthogonal complements and projections** (`orthCompl`, `proj`), coordinate formulas, dilation
   commutation, the parabolic Pythagorean identity $\|p\|^2 = \|P_V(p)\|^2 + \|P_{V^\perp}(p)\|^2$,
   $1$-Lipschitz continuity, distance $d(p, V) = \|P_{V^\perp}(p)\|$, parabolic operator norm
   `homOpNorm`, and the compact metric space `HomogeneousPlane n m`.
3. **Classification of closed homogeneous additive subgroups** of $(\mathbb{P}^n, +)$: for $n \ge 1$
   (and for all $n \in \mathbb{N}$), they are precisely $\{0\}$, $\mathbb{P}^n$, and the homogeneous
   planes $V \in P(n, m)$.

## Main declarations

* `ParabolicSpace.horizontalHyperplane`, `ParabolicSpace.verticalAxis`,
  `ParabolicSpace.IsHorizontalPlane`, `ParabolicSpace.IsVerticalPlane`,
  `ParabolicSpace.IsHomogeneousPlane`: horizontal hyperplane $H = \{t = 0\}$, vertical axis
  $T = \{x = 0\}$, and horizontal, vertical, and homogeneous $m$-planes.
* `ParabolicSpace.orthCompl`, `ParabolicSpace.proj`,
  `ParabolicSpace.homNorm_sq_eq_proj_add_orthCompl`, `ParabolicSpace.lipschitzWith_proj`,
  `ParabolicSpace.infDist_eq_homNorm_proj_orthCompl`, `ParabolicSpace.homOpNorm`,
  `ParabolicSpace.HomogeneousPlane`: orthogonal complement, orthogonal projection, parabolic
  Pythagorean formula, distance formula, homogeneous operator norm, and compact Grassmannian.
* `ParabolicSpace.IsHomogeneousAddSubgroup`, `ParabolicSpace.isHomogeneousAddSubgroup_iff`:
  complete classification of closed dilation-invariant additive subgroups of $\mathbb{P}^n$.

## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`, Section 2 `\label{Preli}`,
  lines 207–241):
  * Lines 207–215: `ParabolicSpace.IsHorizontalPlane`, `ParabolicSpace.IsVerticalPlane`,
    `ParabolicSpace.IsHomogeneousPlane`,
    `ParabolicSpace.isVerticalPlane_iff_isHorizontalPlane_orthCompl`, `ParabolicSpace.orthCompl`,
    `ParabolicSpace.proj`, `ParabolicSpace.homNorm_sq_eq_proj_add_orthCompl`,
    `ParabolicSpace.lipschitzWith_proj`, `ParabolicSpace.infDist_eq_homNorm_proj_orthCompl`,
    `ParabolicSpace.homOpNorm`, `ParabolicSpace.HomogeneousPlane`,
    `ParabolicSpace.instCompactSpaceHomogeneousPlane`.
  * Line 218: `ParabolicSpace.IsHomogeneousAddSubgroup`,
    `ParabolicSpace.isHomogeneousAddSubgroup_iff`.

-/

@[expose] public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

/-! ### 1. Horizontal, Vertical, and Homogeneous Subspaces -/

section Subspaces
variable {n m : ℕ}

/-- Linear projection `(x, t) ↦ x` onto the spatial Euclidean factor. -/
noncomputable def fstLM (n : ℕ) : ParabolicSpace n →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  ⟨⟨ParabolicSpace.x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear projection `(x, t) ↦ t` onto the temporal axis. -/
noncomputable def sndLM (n : ℕ) : ParabolicSpace n →ₗ[ℝ] ℝ :=
  ⟨⟨ParabolicSpace.t, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear inclusion `x ↦ (x, 0)` of the spatial Euclidean space into `ParabolicSpace n`. -/
noncomputable def inlLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ParabolicSpace n :=
  ⟨⟨fun x ↦ ⟨x, 0⟩, fun x y ↦ by ext <;> simp⟩, fun r x ↦ by ext <;> simp⟩
/-- Linear inclusion `t ↦ (0, t)` of the temporal line into `ParabolicSpace n`. -/
noncomputable def inrLM (n : ℕ) : ℝ →ₗ[ℝ] ParabolicSpace n :=
  ⟨⟨fun t ↦ ⟨0, t⟩, fun s t ↦ by ext <;> simp⟩, fun r t ↦ by ext <;> simp⟩

@[simp] theorem fstLM_apply (p : ParabolicSpace n) : fstLM n p = p.x := rfl
@[simp] theorem sndLM_apply (p : ParabolicSpace n) : sndLM n p = p.t := rfl
@[simp] theorem inlLM_x (x : EuclideanSpace ℝ (Fin n)) : (inlLM n x).x = x := rfl
@[simp] theorem inlLM_t (x : EuclideanSpace ℝ (Fin n)) : (inlLM n x).t = 0 := rfl
@[simp] theorem inrLM_x (t : ℝ) : (inrLM n t).x = 0 := rfl
@[simp] theorem inrLM_t (t : ℝ) : (inrLM n t).t = t := rfl

/-- Every point `p : ParabolicSpace n` decomposes as `inlLM n p.x + inrLM n p.t`. -/
theorem inlLM_add_inrLM (p : ParabolicSpace n) : inlLM n p.x + inrLM n p.t = p := by ext <;> simp

/-- `inlLM n` is an isometric embedding from `EuclideanSpace ℝ (Fin n)` into `ParabolicSpace n`. -/
theorem isometry_inlLM (n : ℕ) : Isometry (inlLM n) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq, homNorm_def, sub_x, sub_t, inlLM_x, inlLM_x, inlLM_t, inlLM_t, sub_self, abs_zero,
      add_zero, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

/-- The horizontal hyperplane $H = \{(x, t) \in \mathbb{P}^n : t = 0\}$. -/
noncomputable def horizontalHyperplane (n : ℕ) : Submodule ℝ (ParabolicSpace n) :=
  LinearMap.ker (sndLM n)
/-- The vertical time axis $T = \{(x, t) \in \mathbb{P}^n : x = 0\}$. -/
noncomputable def verticalAxis (n : ℕ) : Submodule ℝ (ParabolicSpace n) :=
  LinearMap.ker (fstLM n)

theorem horizontalHyperplane_def (n : ℕ) : horizontalHyperplane n = LinearMap.ker (sndLM n) := rfl
theorem verticalAxis_def (n : ℕ) : verticalAxis n = LinearMap.ker (fstLM n) := rfl
@[simp, grind =] theorem mem_horizontalHyperplane {p : ParabolicSpace n} :
    p ∈ horizontalHyperplane n ↔ p.t = 0 := Iff.rfl
@[simp, grind =] theorem mem_verticalAxis {p : ParabolicSpace n} :
    p ∈ verticalAxis n ↔ p.x = 0 := Iff.rfl
theorem inlLM_mem_horizontalHyperplane (x : EuclideanSpace ℝ (Fin n)) :
    inlLM n x ∈ horizontalHyperplane n := rfl
theorem inrLM_mem_verticalAxis (t : ℝ) : inrLM n t ∈ verticalAxis n := rfl

/-- `horizontalHyperplane n` and `verticalAxis n` are complementary subspaces of
`ParabolicSpace n`. -/
theorem isCompl_horizontalHyperplane_verticalAxis (n : ℕ) :
    IsCompl (horizontalHyperplane n) (verticalAxis n) := by
  refine ⟨disjoint_iff.2 ((Submodule.eq_bot_iff _).2 fun p ⟨ht, hx⟩ ↦ ParabolicSpace.ext hx ht),
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun p ↦ ?_)⟩
  rw [← inlLM_add_inrLM p]
  exact Submodule.add_mem_sup (inlLM_mem_horizontalHyperplane p.x) (inrLM_mem_verticalAxis p.t)

@[simp] theorem inf_horizontalHyperplane_verticalAxis (n : ℕ) :
    horizontalHyperplane n ⊓ verticalAxis n = ⊥ :=
  (isCompl_horizontalHyperplane_verticalAxis n).inf_eq_bot
@[simp] theorem sup_horizontalHyperplane_verticalAxis (n : ℕ) :
    horizontalHyperplane n ⊔ verticalAxis n = ⊤ :=
  (isCompl_horizontalHyperplane_verticalAxis n).sup_eq_top

private noncomputable def horizontalEquiv (n : ℕ) :
    horizontalHyperplane n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.ofBijective ((fstLM n).comp (horizontalHyperplane n).subtype)
    ⟨fun p q h ↦ Subtype.ext (ParabolicSpace.ext h (p.2.trans q.2.symm)),
      fun x ↦ ⟨⟨inlLM n x, rfl⟩, rfl⟩⟩

private noncomputable def verticalAxisEquiv (n : ℕ) : verticalAxis n ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective ((sndLM n).comp (verticalAxis n).subtype)
    ⟨fun p q h ↦ Subtype.ext (ParabolicSpace.ext (p.2.trans q.2.symm) h),
      fun t ↦ ⟨⟨inrLM n t, rfl⟩, rfl⟩⟩

@[simp] theorem finrank_horizontalHyperplane (n : ℕ) : finrank ℝ (horizontalHyperplane n) = n :=
  (horizontalEquiv n).finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
@[simp] theorem finrank_verticalAxis (n : ℕ) : finrank ℝ (verticalAxis n) = 1 :=
  (verticalAxisEquiv n).finrank_eq.trans (Module.finrank_self ℝ)

/-- A subspace $V \le \mathbb{P}^n$ is a *horizontal $m$-plane* ($V \in H(n, m)$) if
$1 \le m \le n$, $V \le H$, and $\dim_{\mathbb{R}} V = m$. -/
def IsHorizontalPlane (n m : ℕ) (V : Submodule ℝ (ParabolicSpace n)) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ V ≤ horizontalHyperplane n ∧ finrank ℝ V = m
/-- A subspace $V \le \mathbb{P}^n$ is a *vertical $m$-plane* ($V \in V(n, m)$) if
$2 \le m \le n + 1$, $T \le V$, and $\dim_{\mathbb{R}} V = m - 1$. -/
def IsVerticalPlane (n m : ℕ) (V : Submodule ℝ (ParabolicSpace n)) : Prop :=
  2 ≤ m ∧ m ≤ n + 1 ∧ verticalAxis n ≤ V ∧ finrank ℝ V = m - 1
/-- A subspace $V \le \mathbb{P}^n$ is a *homogeneous $m$-plane* ($V \in P(n, m)$) if it is either a
horizontal $m$-plane or a vertical $m$-plane. -/
def IsHomogeneousPlane (n m : ℕ) (V : Submodule ℝ (ParabolicSpace n)) : Prop :=
  IsHorizontalPlane n m V ∨ IsVerticalPlane n m V

theorem isHorizontalPlane_def (n m : ℕ) (V : Submodule ℝ (ParabolicSpace n)) :
    IsHorizontalPlane n m V =
      (1 ≤ m ∧ m ≤ n ∧ V ≤ horizontalHyperplane n ∧ finrank ℝ V = m) := rfl
theorem isVerticalPlane_def (n m : ℕ) (V : Submodule ℝ (ParabolicSpace n)) :
    IsVerticalPlane n m V =
      (2 ≤ m ∧ m ≤ n + 1 ∧ verticalAxis n ≤ V ∧ finrank ℝ V = m - 1) := rfl
theorem isHomogeneousPlane_def (n m : ℕ) (V : Submodule ℝ (ParabolicSpace n)) :
    IsHomogeneousPlane n m V = (IsHorizontalPlane n m V ∨ IsVerticalPlane n m V) := rfl
@[simp, grind =] theorem isHorizontalPlane_iff {V : Submodule ℝ (ParabolicSpace n)} :
    IsHorizontalPlane n m V ↔ 1 ≤ m ∧ m ≤ n ∧ V ≤ horizontalHyperplane n ∧ finrank ℝ V = m :=
  Iff.rfl
@[simp, grind =] theorem isVerticalPlane_iff {V : Submodule ℝ (ParabolicSpace n)} :
    IsVerticalPlane n m V ↔ 2 ≤ m ∧ m ≤ n + 1 ∧ verticalAxis n ≤ V ∧ finrank ℝ V = m - 1 :=
  Iff.rfl
@[simp, grind =] theorem isHomogeneousPlane_iff {V : Submodule ℝ (ParabolicSpace n)} :
    IsHomogeneousPlane n m V ↔ IsHorizontalPlane n m V ∨ IsVerticalPlane n m V := Iff.rfl

/-- Horizontal and vertical planes are mutually disjoint. -/
theorem not_isHorizontalPlane_and_isVerticalPlane {m' : ℕ} {V : Submodule ℝ (ParabolicSpace n)} :
    ¬ (IsHorizontalPlane n m V ∧ IsVerticalPlane n m' V) := by
  rintro ⟨⟨_, _, hVH, _⟩, ⟨_, _, hTV, _⟩⟩
  exact one_ne_zero (hVH (hTV (inrLM_mem_verticalAxis 1)))

/-- Dimension range `1 ≤ m ∧ m ≤ n + 1` for any homogeneous $m$-plane. -/
theorem IsHomogeneousPlane.bounds {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) : 1 ≤ m ∧ m ≤ n + 1 := by
  rcases hV with ⟨hm1, hmn, _, _⟩ | ⟨hm2, hmn1, _, _⟩ <;> exact ⟨by omega, by omega⟩

/-- Every homogeneous $m$-plane forces $n \ge 1$. -/
theorem IsHomogeneousPlane.pos_n {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) : 1 ≤ n := by
  rcases hV with ⟨hm1, hmn, _, _⟩ | ⟨hm2, hmn1, _, _⟩ <;> omega

/-- Boundary case $m = 1$: $P(n, 1) = H(n, 1)$. -/
theorem isHomogeneousPlane_one_iff {V : Submodule ℝ (ParabolicSpace n)} :
    IsHomogeneousPlane n 1 V ↔ IsHorizontalPlane n 1 V :=
  ⟨fun h ↦ h.resolve_right fun hv ↦ by have := hv.1; omega, Or.inl⟩
/-- Boundary case $m = n + 1$: $P(n, n + 1) = V(n, n + 1)$. -/
theorem isHomogeneousPlane_succ_iff {V : Submodule ℝ (ParabolicSpace n)} :
    IsHomogeneousPlane n (n + 1) V ↔ IsVerticalPlane n (n + 1) V :=
  ⟨fun h ↦ h.resolve_left fun hh ↦ by have := hh.2.1; omega, Or.inr⟩

/-- Every subspace containing $T$ splits as $V = (V \cap H) \oplus T$. -/
theorem sup_inf_horizontalHyperplane_verticalAxis_of_verticalAxis_le
    {V : Submodule ℝ (ParabolicSpace n)} (hTV : verticalAxis n ≤ V) :
    (V ⊓ horizontalHyperplane n) ⊔ verticalAxis n = V := by
  refine le_antisymm (sup_le inf_le_left hTV) fun p hp ↦ ?_
  have ht : inrLM n p.t ∈ V := hTV (inrLM_mem_verticalAxis p.t)
  have hx : inlLM n p.x ∈ V ⊓ horizontalHyperplane n := by
    have heq : inlLM n p.x = p - inrLM n p.t := by ext <;> simp
    exact ⟨heq ▸ V.sub_mem hp ht, inlLM_mem_horizontalHyperplane p.x⟩
  rw [← inlLM_add_inrLM p]
  exact Submodule.add_mem_sup hx (inrLM_mem_verticalAxis p.t)

/-- If $V \in V(n, m)$, then $V = (V \cap H) + T$. -/
theorem IsVerticalPlane.eq_inf_horizontal_sup_verticalAxis {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsVerticalPlane n m V) : (V ⊓ horizontalHyperplane n) ⊔ verticalAxis n = V :=
  sup_inf_horizontalHyperplane_verticalAxis_of_verticalAxis_le hV.2.2.1

/-- If $V \in V(n, m)$, then $\dim_{\mathbb{R}}(V \cap H) = m - 2$. -/
theorem IsVerticalPlane.finrank_inf_horizontalHyperplane {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsVerticalPlane n m V) :
    finrank ℝ (V ⊓ horizontalHyperplane n : Submodule ℝ (ParabolicSpace n)) = m - 2 := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (V ⊓ horizontalHyperplane n) (verticalAxis n)
  have hinf : (V ⊓ horizontalHyperplane n) ⊓ verticalAxis n = ⊥ := by
    rw [inf_assoc, inf_horizontalHyperplane_verticalAxis, inf_bot_eq]
  rw [hV.eq_inf_horizontal_sup_verticalAxis, hinf, finrank_bot, add_zero, finrank_verticalAxis,
    hV.2.2.2] at hsup
  have := hV.1; omega

/-- A homogeneous $m$-plane is neither `⊥` nor `⊤`. -/
theorem IsHomogeneousPlane.ne_bot {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) : V ≠ ⊥ := by
  intro rfl
  rcases hV with ⟨hm1, _, _, hdim⟩ | ⟨hm2, _, _, hdim⟩ <;> { rw [finrank_bot] at hdim; omega }

theorem IsHomogeneousPlane.ne_top {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) : V ≠ ⊤ := by
  intro rfl
  rcases hV with ⟨_, _, hle, _⟩ | ⟨_, hmn1, _, hdim⟩
  · exact one_ne_zero (hle (Submodule.mem_top : inrLM n 1 ∈ ⊤))
  · rw [finrank_top, finrank_parabolicSpace] at hdim; omega

/-- Dilation invariance of any subspace splitting across $H$ and $T$. -/
theorem dilate_mem_of_split {V : Submodule ℝ (ParabolicSpace n)}
    (hsplit : ∀ p ∈ V, inlLM n p.x ∈ V) (r : ℝ) {p : ParabolicSpace n} (hp : p ∈ V) :
    dilate r p ∈ V := by
  have hx : inlLM n p.x ∈ V := hsplit p hp
  have ht : inrLM n p.t ∈ V := by
    have heq : inrLM n p.t = p - inlLM n p.x := by ext <;> simp
    exact heq ▸ V.sub_mem hp hx
  have hdil : dilate r p = r • inlLM n p.x + (r ^ 2) • inrLM n p.t := by ext <;> simp
  exact hdil ▸ V.add_mem (V.smul_mem r hx) (V.smul_mem (r ^ 2) ht)

/-- Every homogeneous plane is invariant under all parabolic dilations $\delta_r$. -/
theorem IsHomogeneousPlane.dilate_mem {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) (r : ℝ) {p : ParabolicSpace n} (hp : p ∈ V) :
    dilate r p ∈ V := by
  refine dilate_mem_of_split (fun q hq ↦ ?_) r hp
  rcases hV with ⟨_, _, hVH, _⟩ | ⟨_, _, hTV, _⟩
  · have hqt : q.t = 0 := hVH hq
    convert hq; ext <;> simp [hqt]
  · have heq : inlLM n q.x = q - inrLM n q.t := by ext <;> simp
    exact heq ▸ V.sub_mem hq (hTV (inrLM_mem_verticalAxis q.t))

/-- Nonemptiness of $H(n, m)$ for $1 \le m \le n$. -/
theorem exists_isHorizontalPlane (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    ∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let f : Fin m → ParabolicSpace n := fun i ↦ inlLM n (b (Fin.castLE hmn i))
  have hker : LinearMap.ker (inlLM n) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx ↦ congrArg ParabolicSpace.x hx
  have hli : LinearIndependent ℝ f :=
    (b.linearIndependent.comp (Fin.castLE hmn) (Fin.castLE_injective hmn)).map' (inlLM n) hker
  refine ⟨Submodule.span ℝ (range f), hm1, hmn, Submodule.span_le.2 ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact inlLM_mem_horizontalHyperplane _
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Nonemptiness of $V(n, m)$ for $2 \le m \le n + 1$. -/
theorem exists_isVerticalPlane (hm2 : 2 ≤ m) (hmn1 : m ≤ n + 1) :
    ∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V := by
  have hk_le : m - 2 ≤ n := by omega
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let f : Fin (m - 2) → ParabolicSpace n := fun i ↦ inlLM n (b (Fin.castLE hk_le i))
  have hker : LinearMap.ker (inlLM n) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx ↦ congrArg ParabolicSpace.x hx
  have hli : LinearIndependent ℝ f :=
    (b.linearIndependent.comp (Fin.castLE hk_le) (Fin.castLE_injective hk_le)).map' (inlLM n) hker
  let W : Submodule ℝ (ParabolicSpace n) := Submodule.span ℝ (range f)
  have hWH : W ≤ horizontalHyperplane n := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; rfl)
  have hWdim : finrank ℝ W = m - 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨W ⊔ verticalAxis n, hm2, hmn1, le_sup_right, ?_⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (verticalAxis n)
  have hinf : W ⊓ verticalAxis n = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf_right _ hWH).trans (inf_horizontalHyperplane_verticalAxis n).le)
  rw [hinf, finrank_bot, add_zero, hWdim, finrank_verticalAxis] at hsup
  change finrank ℝ (W ⊔ verticalAxis n : Submodule ℝ _) = m - 1; omega

/-- Nonemptiness of $P(n, m)$ for $1 \le n$ and $1 \le m \le n + 1$. -/
theorem exists_isHomogeneousPlane (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn1 : m ≤ n + 1) :
    ∃ V : Submodule ℝ (ParabolicSpace n), IsHomogeneousPlane n m V := by
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · obtain ⟨V, hV⟩ := exists_isHorizontalPlane (n := n) (m := 1) le_rfl hn
    exact ⟨V, Or.inl hV⟩
  · obtain ⟨V, hV⟩ := exists_isVerticalPlane (n := n) (Nat.succ_le_of_lt hm2) hmn1
    exact ⟨V, Or.inr hV⟩

end Subspaces

/-! ### 2. Orthogonal Complement, Projections, Pythagorean Formula, and Compact Metric -/

section ProjectionsAndGrassmannian
variable {n m : ℕ}

/-- Pushforward of a submodule of `ParabolicSpace n` to `ParabolicEuclidean n` via `toEuclidean`. -/
noncomputable def toEuclideanSubmodule (V : Submodule ℝ (ParabolicSpace n)) :
    Submodule ℝ (ParabolicEuclidean n) :=
  V.map toEuclidean.toLinearEquiv.toLinearMap

@[simp] theorem mem_toEuclideanSubmodule {V : Submodule ℝ (ParabolicSpace n)}
    {q : ParabolicEuclidean n} : q ∈ toEuclideanSubmodule V ↔ toEuclidean.symm q ∈ V := by
  rw [toEuclideanSubmodule, Submodule.mem_map_equiv]; rfl
@[simp] theorem finrank_toEuclideanSubmodule (V : Submodule ℝ (ParabolicSpace n)) :
    finrank ℝ (toEuclideanSubmodule V) = finrank ℝ V :=
  toEuclidean.toLinearEquiv.finrank_map_eq V

/-- Euclidean inner product formula on `ParabolicEuclidean n`. -/
theorem inner_toEuclidean (p q : ParabolicSpace n) :
    ⟪toEuclidean p, toEuclidean q⟫ = ⟪p.x, q.x⟫ + p.t * q.t := by
  rw [WithLp.prod_inner_apply]; simp [mul_comm]

/-- The orthogonal complement $V^\perp \le \mathbb{P}^n$ of $V \le \mathbb{P}^n$ with respect to the
Euclidean inner product of $\mathbb{R}^{n+1}$. -/
noncomputable def orthCompl (V : Submodule ℝ (ParabolicSpace n)) :
    Submodule ℝ (ParabolicSpace n) :=
  (toEuclideanSubmodule V)ᗮ.comap toEuclidean.toLinearEquiv.toLinearMap

theorem orthCompl_def (V : Submodule ℝ (ParabolicSpace n)) :
    orthCompl V = (toEuclideanSubmodule V)ᗮ.comap toEuclidean.toLinearEquiv.toLinearMap := rfl

/-- Characterization of membership in `orthCompl V` via Euclidean inner products. -/
theorem mem_orthCompl_iff {V : Submodule ℝ (ParabolicSpace n)} {p : ParabolicSpace n} :
    p ∈ orthCompl V ↔ ∀ q ∈ V, ⟪q.x, p.x⟫ + q.t * p.t = 0 := by
  rw [orthCompl_def, Submodule.mem_comap, Submodule.mem_orthogonal]
  refine ⟨fun h q hq ↦ ?_, fun h u hu ↦ ?_⟩
  · have h0 : ⟪toEuclidean q, toEuclidean p⟫ = 0 := h (toEuclidean q) ⟨q, hq, rfl⟩
    rwa [inner_toEuclidean] at h0
  · obtain ⟨q, hq, rfl⟩ := hu
    change ⟪toEuclidean q, toEuclidean p⟫ = 0
    rw [inner_toEuclidean]; exact h q hq

@[simp] theorem toEuclideanSubmodule_orthCompl (V : Submodule ℝ (ParabolicSpace n)) :
    toEuclideanSubmodule (orthCompl V) = (toEuclideanSubmodule V)ᗮ := by
  ext u; simp [orthCompl_def]

/-- Double orthogonal complement identity `(V⊥)⊥ = V`. -/
@[simp] theorem orthCompl_orthCompl (V : Submodule ℝ (ParabolicSpace n)) :
    orthCompl (orthCompl V) = V := by
  ext p
  change toEuclidean p ∈ (toEuclideanSubmodule (orthCompl V))ᗮ ↔ p ∈ V
  rw [toEuclideanSubmodule_orthCompl, Submodule.orthogonal_orthogonal, mem_toEuclideanSubmodule,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Dimension formula $\dim_{\mathbb{R}} V + \dim_{\mathbb{R}} V^\perp = n + 1$. -/
theorem finrank_add_finrank_orthCompl (V : Submodule ℝ (ParabolicSpace n)) :
    finrank ℝ V + finrank ℝ (orthCompl V) = n + 1 := by
  rw [← finrank_toEuclideanSubmodule V, ← finrank_toEuclideanSubmodule (orthCompl V),
    toEuclideanSubmodule_orthCompl, Submodule.finrank_add_finrank_orthogonal,
    finrank_parabolicEuclidean]

@[simp] theorem orthCompl_bot : orthCompl (⊥ : Submodule ℝ (ParabolicSpace n)) = ⊤ := by
  ext p; simp [mem_orthCompl_iff]
@[simp] theorem orthCompl_top : orthCompl (⊤ : Submodule ℝ (ParabolicSpace n)) = ⊥ := by
  rw [← orthCompl_bot, orthCompl_orthCompl]

/-- Antitonicity of `orthCompl`. -/
theorem orthCompl_anti {V W : Submodule ℝ (ParabolicSpace n)} (h : V ≤ W) :
    orthCompl W ≤ orthCompl V :=
  fun _ hp ↦ mem_orthCompl_iff.2 fun q hq ↦ mem_orthCompl_iff.1 hp q (h hq)

@[simp] theorem orthCompl_horizontalHyperplane :
    orthCompl (horizontalHyperplane n) = verticalAxis n := by
  ext p; rw [mem_orthCompl_iff, mem_verticalAxis]
  refine ⟨fun h ↦ inner_self_eq_zero (𝕜 := ℝ).1 ?_,
    fun h q hq ↦ by simp [h, mem_horizontalHyperplane.1 hq]⟩
  simpa using h (inlLM n p.x) (inlLM_mem_horizontalHyperplane p.x)
@[simp] theorem orthCompl_verticalAxis :
    orthCompl (verticalAxis n) = horizontalHyperplane n := by
  rw [← orthCompl_horizontalHyperplane, orthCompl_orthCompl]

/-- Orthogonal-complement duality $V \in V(n, m) \iff V^\perp \in H(n, n + 2 - m)$ for
$2 \le m \le n + 1$. -/
theorem isVerticalPlane_iff_isHorizontalPlane_orthCompl {V : Submodule ℝ (ParabolicSpace n)}
    (hm2 : 2 ≤ m) (hmn1 : m ≤ n + 1) :
    IsVerticalPlane n m V ↔ IsHorizontalPlane n (n + 2 - m) (orthCompl V) := by
  have hsum := finrank_add_finrank_orthCompl V
  constructor
  · rintro ⟨_, _, hTV, hdim⟩
    exact ⟨by omega, by omega, by simpa only [orthCompl_verticalAxis] using orthCompl_anti hTV,
      by omega⟩
  · rintro ⟨_, _, hOH, hdim⟩
    refine ⟨hm2, hmn1, ?_, by omega⟩
    have h := orthCompl_anti hOH
    rwa [orthCompl_horizontalHyperplane, orthCompl_orthCompl] at h

/-- If $V \in H(n, m)$, then $V^\perp \in V(n, n + 2 - m)$. -/
theorem IsHorizontalPlane.isVerticalPlane_orthCompl {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) : IsVerticalPlane n (n + 2 - m) (orthCompl V) := by
  have h1 := hV.1; have h2 := hV.2.1
  rw [isVerticalPlane_iff_isHorizontalPlane_orthCompl (by omega) (by omega), orthCompl_orthCompl]
  convert hV; omega

/-- If $V \in V(n, m)$, then $V^\perp \in H(n, n + 2 - m)$. -/
theorem IsVerticalPlane.isHorizontalPlane_orthCompl {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsVerticalPlane n m V) : IsHorizontalPlane n (n + 2 - m) (orthCompl V) :=
  (isVerticalPlane_iff_isHorizontalPlane_orthCompl hV.1 hV.2.1).1 hV

/-- If $V \in P(n, m)$, then $V^\perp \in P(n, n + 2 - m)$. -/
theorem IsHomogeneousPlane.orthCompl {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) : IsHomogeneousPlane n (n + 2 - m) (orthCompl V) :=
  hV.elim (fun h ↦ Or.inr h.isVerticalPlane_orthCompl)
    (fun h ↦ Or.inl h.isHorizontalPlane_orthCompl)

/-- The Euclidean orthogonal projection $P_V : \mathbb{P}^n \to \mathbb{P}^n$ onto $V$. -/
noncomputable def proj (V : Submodule ℝ (ParabolicSpace n)) :
    ParabolicSpace n →L[ℝ] ParabolicSpace n :=
  toEuclidean.symm.toContinuousLinearMap ∘L
    (toEuclideanSubmodule V).starProjection ∘L toEuclidean.toContinuousLinearMap

theorem proj_def (V : Submodule ℝ (ParabolicSpace n)) :
    proj V = toEuclidean.symm.toContinuousLinearMap ∘L
      (toEuclideanSubmodule V).starProjection ∘L toEuclidean.toContinuousLinearMap := rfl
@[simp] theorem toEuclidean_proj (V : Submodule ℝ (ParabolicSpace n)) (p : ParabolicSpace n) :
    toEuclidean (proj V p) = (toEuclideanSubmodule V).starProjection (toEuclidean p) := by
  simp [proj_def]
@[simp] theorem proj_mem (V : Submodule ℝ (ParabolicSpace n)) (p : ParabolicSpace n) :
    proj V p ∈ V := by
  have h := (toEuclideanSubmodule V).starProjection_apply_mem (toEuclidean p)
  rwa [mem_toEuclideanSubmodule] at h

theorem proj_eq_self_iff {V : Submodule ℝ (ParabolicSpace n)} {p : ParabolicSpace n} :
    proj V p = p ↔ p ∈ V := by
  rw [← toEuclidean.injective.eq_iff, toEuclidean_proj, Submodule.starProjection_eq_self_iff,
    mem_toEuclideanSubmodule, ContinuousLinearEquiv.symm_apply_apply]
@[simp] theorem proj_of_mem {V : Submodule ℝ (ParabolicSpace n)} {p : ParabolicSpace n}
    (hp : p ∈ V) : proj V p = p := proj_eq_self_iff.2 hp
theorem proj_idem (V : Submodule ℝ (ParabolicSpace n)) (p : ParabolicSpace n) :
    proj V (proj V p) = proj V p := proj_of_mem (proj_mem V p)

theorem proj_eq_zero_iff {V : Submodule ℝ (ParabolicSpace n)} {p : ParabolicSpace n} :
    proj V p = 0 ↔ p ∈ orthCompl V := by
  rw [← toEuclidean.injective.eq_iff, map_zero, toEuclidean_proj,
    Submodule.starProjection_apply_eq_zero_iff, orthCompl_def, Submodule.mem_comap]; rfl
@[simp] theorem range_proj (V : Submodule ℝ (ParabolicSpace n)) :
    LinearMap.range (proj V).toLinearMap = V :=
  le_antisymm (by rintro _ ⟨p, rfl⟩; exact proj_mem V p) fun p hp ↦ ⟨p, proj_of_mem hp⟩
@[simp] theorem ker_proj (V : Submodule ℝ (ParabolicSpace n)) :
    LinearMap.ker (proj V).toLinearMap = orthCompl V := by ext p; exact proj_eq_zero_iff

/-- Orthogonal decomposition `proj V p + proj (orthCompl V) p = p`. -/
@[simp] theorem proj_add_proj_orthCompl (V : Submodule ℝ (ParabolicSpace n))
    (p : ParabolicSpace n) : proj V p + proj (orthCompl V) p = p := by
  apply toEuclidean.injective
  rw [map_add, toEuclidean_proj, toEuclidean_proj, toEuclideanSubmodule_orthCompl,
    Submodule.starProjection_orthogonal_val, add_sub_cancel]

theorem proj_orthCompl_apply (V : Submodule ℝ (ParabolicSpace n)) (p : ParabolicSpace n) :
    proj (orthCompl V) p = p - proj V p := eq_sub_of_add_eq' (proj_add_proj_orthCompl V p)

/-- Spatial Euclidean subspace $V_x = (inlLM n)^{-1}(V) \le \mathbb{R}^n$. -/
noncomputable def spatialSubmodule (V : Submodule ℝ (ParabolicSpace n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) := V.comap (inlLM n)
@[simp] theorem mem_spatialSubmodule {V : Submodule ℝ (ParabolicSpace n)}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ spatialSubmodule V ↔ inlLM n x ∈ V := Iff.rfl
@[simp] theorem spatialSubmodule_inf_horizontalHyperplane (V : Submodule ℝ (ParabolicSpace n)) :
    spatialSubmodule (V ⊓ horizontalHyperplane n) = spatialSubmodule V := by ext x; simp

theorem finrank_spatialSubmodule_of_le_horizontal {V : Submodule ℝ (ParabolicSpace n)}
    (hVH : V ≤ horizontalHyperplane n) : finrank ℝ (spatialSubmodule V) = finrank ℝ V := by
  let e : V ≃ₗ[ℝ] spatialSubmodule V :=
    LinearEquiv.ofBijective
      { toFun := fun p ↦ ⟨p.1.x, by
          have ht : p.1.t = 0 := hVH p.2
          have heq : inlLM n p.1.x = p.1 := by ext <;> simp [ht]
          exact heq.symm ▸ p.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun p q h ↦ Subtype.ext (ParabolicSpace.ext (congrArg Subtype.val h)
          ((hVH p.2).trans (hVH q.2).symm)), fun x ↦ ⟨⟨inlLM n x.1, x.2⟩, rfl⟩⟩
  exact e.symm.finrank_eq

/-- Explicit coordinate formula for `proj V` when $V \le H$: $P_V(x, t) = (P_{V_x}(x), 0)$. -/
theorem proj_apply_of_le_horizontal {V : Submodule ℝ (ParabolicSpace n)}
    (hVH : V ≤ horizontalHyperplane n) (p : ParabolicSpace n) :
    proj V p = ⟨(spatialSubmodule V).starProjection p.x, 0⟩ := by
  let q : ParabolicSpace n := ⟨(spatialSubmodule V).starProjection p.x, 0⟩
  have hqV : q ∈ V := (spatialSubmodule V).starProjection_apply_mem p.x
  have hperp : p - q ∈ orthCompl V := mem_orthCompl_iff.2 fun u hu ↦ by
    have hut : u.t = 0 := hVH hu
    have hux : u.x ∈ spatialSubmodule V := by
      rw [mem_spatialSubmodule]; convert hu; ext <;> simp [hut]
    have hinner := (spatialSubmodule V).starProjection_inner_eq_zero p.x u.x hux
    rw [real_inner_comm] at hinner; simp [q, hut, hinner]
  apply toEuclidean.injective; rw [toEuclidean_proj]
  exact Submodule.eq_starProjection_of_mem_orthogonal (v := toEuclidean q) ⟨q, hqV, rfl⟩
    (by simpa [orthCompl_def, map_sub] using hperp)

/-- Explicit coordinate formula for `proj V` when $T \le V$: $P_V(x, t) = (P_{V_x}(x), t)$. -/
theorem proj_apply_of_verticalAxis_le {V : Submodule ℝ (ParabolicSpace n)}
    (hTV : verticalAxis n ≤ V) (p : ParabolicSpace n) :
    proj V p = ⟨(spatialSubmodule V).starProjection p.x, p.t⟩ := by
  have hOH : orthCompl V ≤ horizontalHyperplane n := by
    simpa only [orthCompl_verticalAxis] using orthCompl_anti hTV
  have hsp_orth : spatialSubmodule (orthCompl V) = (spatialSubmodule V)ᗮ := by
    ext x; rw [mem_spatialSubmodule, mem_orthCompl_iff, Submodule.mem_orthogonal']
    refine ⟨fun h y hy ↦ by simpa [real_inner_comm] using h (inlLM n y) hy, fun h q hq ↦ ?_⟩
    have hqx : q.x ∈ spatialSubmodule V := by
      rw [mem_spatialSubmodule, show inlLM n q.x = q - inrLM n q.t by ext <;> simp]
      exact V.sub_mem hq (hTV (inrLM_mem_verticalAxis q.t))
    simpa [real_inner_comm] using h q.x hqx
  have hsub := proj_orthCompl_apply V p
  rw [proj_apply_of_le_horizontal hOH, hsp_orth, Submodule.starProjection_orthogonal_val] at hsub
  refine ParabolicSpace.ext ?_ ?_
  · exact sub_right_inj.1 (congrArg ParabolicSpace.x hsub).symm
  · have ht := congrArg ParabolicSpace.t hsub; dsimp at ht; linarith

private lemma le_horizontal_or_verticalAxis_le_of_isHomogeneousPlane
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V) :
    V ≤ horizontalHyperplane n ∨ verticalAxis n ≤ V :=
  hV.elim (fun h ↦ Or.inl h.2.2.1) (fun h ↦ Or.inr h.2.2.1)

/-- `proj V` commutes with all parabolic dilations $\delta_r$ whenever $V \le H$ or $T \le V$. -/
theorem proj_dilate_of_le_horizontal_or_verticalAxis_le {V : Submodule ℝ (ParabolicSpace n)}
    (h : V ≤ horizontalHyperplane n ∨ verticalAxis n ≤ V) (r : ℝ) (p : ParabolicSpace n) :
    proj V (dilate r p) = dilate r (proj V p) := by
  rcases h with hVH | hTV
  · rw [proj_apply_of_le_horizontal hVH, proj_apply_of_le_horizontal hVH]; ext <;> simp [map_smul]
  · rw [proj_apply_of_verticalAxis_le hTV, proj_apply_of_verticalAxis_le hTV]
    ext <;> simp [map_smul]

/-- For every homogeneous plane $V \in P(n, m)$, $P_V(\delta_r p) = \delta_r(P_V p)$. -/
theorem proj_dilate_of_isHomogeneousPlane {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) (r : ℝ) (p : ParabolicSpace n) :
    proj V (dilate r p) = dilate r (proj V p) :=
  proj_dilate_of_le_horizontal_or_verticalAxis_le
    (le_horizontal_or_verticalAxis_le_of_isHomogeneousPlane hV) r p

/-- Parabolic Pythagorean identity when $V \le H$ or $T \le V$. -/
theorem homNorm_sq_eq_proj_add_orthCompl_of_split {V : Submodule ℝ (ParabolicSpace n)}
    (h : V ≤ horizontalHyperplane n ∨ verticalAxis n ≤ V) (p : ParabolicSpace n) :
    p.homNorm ^ 2 = (proj V p).homNorm ^ 2 + (proj (orthCompl V) p).homNorm ^ 2 := by
  have hpyth := (spatialSubmodule V).norm_sq_eq_add_norm_sq_starProjection p.x
  rcases h with hVH | hTV
  · have hTV' : verticalAxis n ≤ orthCompl V := by
      simpa only [orthCompl_horizontalHyperplane] using orthCompl_anti hVH
    have hsp : spatialSubmodule (orthCompl V) = (spatialSubmodule V)ᗮ := by
      ext x; rw [mem_spatialSubmodule, mem_orthCompl_iff, Submodule.mem_orthogonal']
      refine ⟨fun hx y hy ↦ by simpa [real_inner_comm] using hx (inlLM n y) hy, fun hx q hq ↦ ?_⟩
      have hqt : q.t = 0 := hVH hq
      have hqx : q.x ∈ spatialSubmodule V := by
        rw [mem_spatialSubmodule]; convert hq; ext <;> simp [hqt]
      simpa [hqt, real_inner_comm] using hx q.x hqx
    rw [proj_apply_of_le_horizontal hVH, proj_apply_of_verticalAxis_le hTV', hsp,
      homNorm_sq, homNorm_sq, homNorm_sq]
    dsimp; rw [abs_zero, add_zero]; linarith
  · have hOH : orthCompl V ≤ horizontalHyperplane n := by
      simpa only [orthCompl_verticalAxis] using orthCompl_anti hTV
    have hsp : spatialSubmodule (orthCompl V) = (spatialSubmodule V)ᗮ := by
      ext x; rw [mem_spatialSubmodule, mem_orthCompl_iff, Submodule.mem_orthogonal']
      refine ⟨fun hx y hy ↦ by simpa [real_inner_comm] using hx (inlLM n y) hy, fun hx q hq ↦ ?_⟩
      have hqx : q.x ∈ spatialSubmodule V := by
        rw [mem_spatialSubmodule, show inlLM n q.x = q - inrLM n q.t by ext <;> simp]
        exact V.sub_mem hq (hTV (inrLM_mem_verticalAxis q.t))
      simpa [real_inner_comm] using hx q.x hqx
    rw [proj_apply_of_verticalAxis_le hTV, proj_apply_of_le_horizontal hOH, hsp,
      homNorm_sq, homNorm_sq, homNorm_sq]
    dsimp; rw [abs_zero, add_zero]; linarith

/-- **Parabolic Pythagorean identity** (`\label{norm}`, equation `(2.1)`): for any homogeneous
plane $V \in P(n, m)$ and $p \in \mathbb{P}^n$,
$\|p\|^2 = \|P_V(p)\|^2 + \|P_{V^\perp}(p)\|^2$. -/
theorem homNorm_sq_eq_proj_add_orthCompl {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) (p : ParabolicSpace n) :
    p.homNorm ^ 2 = (proj V p).homNorm ^ 2 + (proj (orthCompl V) p).homNorm ^ 2 :=
  homNorm_sq_eq_proj_add_orthCompl_of_split
    (le_horizontal_or_verticalAxis_le_of_isHomogeneousPlane hV) p

theorem homNorm_proj_le_of_split {V : Submodule ℝ (ParabolicSpace n)}
    (h : V ≤ horizontalHyperplane n ∨ verticalAxis n ≤ V) (p : ParabolicSpace n) :
    (proj V p).homNorm ≤ p.homNorm := by
  rw [← Real.sqrt_sq (homNorm_nonneg _), ← Real.sqrt_sq (homNorm_nonneg p)]
  refine Real.sqrt_le_sqrt ?_
  rw [homNorm_sq_eq_proj_add_orthCompl_of_split h p]
  linarith [sq_nonneg (proj (orthCompl V) p).homNorm]

/-- For every homogeneous plane $V \in P(n, m)$, $P_V : \mathbb{P}^n \to \mathbb{P}^n$ is
$1$-Lipschitz. -/
theorem lipschitzWith_proj {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) : LipschitzWith 1 (proj V) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq, dist_eq, ← map_sub]
    exact homNorm_proj_le_of_split (le_horizontal_or_verticalAxis_le_of_isHomogeneousPlane hV) _

/-- For every homogeneous plane $V \in P(n, m)$, $P_{V^\perp} : \mathbb{P}^n \to \mathbb{P}^n$ is
$1$-Lipschitz. -/
theorem lipschitzWith_proj_orthCompl {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) : LipschitzWith 1 (proj (orthCompl V)) :=
  lipschitzWith_proj hV.orthCompl

/-- Exact parabolic distance from $p \in \mathbb{P}^n$ to a homogeneous plane $V \in P(n, m)$:
$d(p, V) = \mathrm{infDist}(p, V) = \|P_{V^\perp}(p)\|$. -/
theorem infDist_eq_homNorm_proj_orthCompl {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) (p : ParabolicSpace n) :
    Metric.infDist p (V : Set (ParabolicSpace n)) = (proj (orthCompl V) p).homNorm := by
  refine le_antisymm ?_ ((Metric.le_infDist ⟨0, V.zero_mem⟩).2 fun q hq ↦ ?_)
  · exact (Metric.infDist_le_dist_of_mem (proj_mem V p)).trans_eq
      (by rw [dist_eq, ← proj_orthCompl_apply])
  · have hlip := (lipschitzWith_proj_orthCompl hV).dist_le_mul p q
    have hq0 : proj (orthCompl V) q = 0 := proj_eq_zero_iff.2 (by rwa [orthCompl_orthCompl])
    simpa [hq0, ParabolicSpace.dist_zero_right] using hlip

/-- The parabolic operator norm $\|\Lambda\| = \sup_{p \ne 0} \|\Lambda(p)\| / \|p\|$ of a linear
map $\Lambda : \mathbb{P}^n \to \mathbb{P}^n$. -/
noncomputable def homOpNorm (Λ : ParabolicSpace n →ₗ[ℝ] ParabolicSpace n) : ℝ :=
  sSup ((fun p : ParabolicSpace n ↦ (Λ p).homNorm / p.homNorm) '' {p | p ≠ 0})

theorem homOpNorm_def (Λ : ParabolicSpace n →ₗ[ℝ] ParabolicSpace n) :
    homOpNorm Λ = sSup ((fun p : ParabolicSpace n ↦ (Λ p).homNorm / p.homNorm) '' {p | p ≠ 0}) :=
  rfl

/-- Lift of a spatial continuous linear map $T : \mathbb{R}^n \to \mathbb{R}^n$ to
$\mathbb{P}^n$ via $(x, t) \mapsto (T x, 0)$. -/
noncomputable def liftSpatialCLM (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ParabolicSpace n →ₗ[ℝ] ParabolicSpace n :=
  ⟨⟨fun p ↦ ⟨T p.x, 0⟩, fun p q ↦ by ext <;> simp [map_add]⟩,
    fun r p ↦ by ext <;> simp [map_smul]⟩

@[simp] theorem liftSpatialCLM_x (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (p : ParabolicSpace n) : (liftSpatialCLM T p).x = T p.x := rfl
@[simp] theorem liftSpatialCLM_t (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (p : ParabolicSpace n) : (liftSpatialCLM T p).t = 0 := rfl

theorem homNorm_liftSpatialCLM (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (p : ParabolicSpace n) : (liftSpatialCLM T p).homNorm = ‖T p.x‖ := by
  rw [homNorm_def, liftSpatialCLM_x, liftSpatialCLM_t, abs_zero, add_zero,
    Real.sqrt_sq (norm_nonneg _)]

/-- For any spatial continuous linear operator $T : \mathbb{R}^n \to \mathbb{R}^n$, the parabolic
operator norm of $(x, t) \mapsto (T x, 0)$ coincides with the Euclidean operator norm $\|T\|$. -/
theorem homOpNorm_liftSpatialCLM (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    homOpNorm (liftSpatialCLM T) = ‖T‖ := by
  let S : Set ℝ := (fun p : ParabolicSpace n ↦ (liftSpatialCLM T p).homNorm / p.homNorm) ''
    {p | p ≠ 0}
  have hp1 : (⟨0, 1⟩ : ParabolicSpace n) ≠ 0 :=
    fun h ↦ one_ne_zero (congrArg ParabolicSpace.t h : (1 : ℝ) = 0)
  have hne : S.Nonempty := ⟨_, ⟨⟨0, 1⟩, hp1, rfl⟩⟩
  have hle : ∀ y ∈ S, y ≤ ‖T‖ := by
    rintro _ ⟨p, hp0, rfl⟩
    rw [div_le_iff₀ (homNorm_pos.2 hp0), homNorm_liftSpatialCLM]
    exact (T.le_opNorm p.x).trans (mul_le_mul_of_nonneg_left (norm_x_le_homNorm p) (norm_nonneg T))
  have hbdd : BddAbove S := ⟨‖T‖, hle⟩
  refine le_antisymm (csSup_le hne hle) (ContinuousLinearMap.opNorm_le_bound T
    ((div_nonneg (homNorm_nonneg _) (homNorm_nonneg _)).trans (le_csSup hbdd ⟨⟨0, 1⟩, hp1, rfl⟩))
    fun x ↦ ?_)
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hp0 : inlLM n x ≠ 0 := fun h ↦ hx0 (by simpa using congrArg ParabolicSpace.x h)
    have hle_sup : (liftSpatialCLM T (inlLM n x)).homNorm / (inlLM n x).homNorm ≤
        homOpNorm (liftSpatialCLM T) := le_csSup hbdd ⟨inlLM n x, hp0, rfl⟩
    have hnorm_inl : (inlLM n x).homNorm = ‖x‖ := by
      rw [homNorm_def, inlLM_x, inlLM_t, abs_zero, add_zero, Real.sqrt_sq (norm_nonneg x)]
    rwa [homNorm_liftSpatialCLM, inlLM_x, hnorm_inl, div_le_iff₀ (norm_pos_iff.2 hx0)] at hle_sup

/-- Pointwise operator-norm bound $\|\Lambda(p)\| \le \|\Lambda\| \, \|p\|$. -/
theorem homNorm_le_homOpNorm_mul {Λ : ParabolicSpace n →ₗ[ℝ] ParabolicSpace n}
    (hbdd : BddAbove ((fun p : ParabolicSpace n ↦ (Λ p).homNorm / p.homNorm) '' {p | p ≠ 0}))
    (p : ParabolicSpace n) : (Λ p).homNorm ≤ homOpNorm Λ * p.homNorm := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · exact (div_le_iff₀ (homNorm_pos.2 hp0)).1 (le_csSup hbdd ⟨p, hp0, rfl⟩)

/-- The Grassmannian $P(n, m)$ of homogeneous $m$-planes in $\mathbb{P}^n$. -/
def HomogeneousPlane (n m : ℕ) : Type :=
  {V : Submodule ℝ (ParabolicSpace n) // IsHomogeneousPlane n m V}

/-- Spatial orthogonal projection $P_{V \cap H} : \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def spatialProj (V : Submodule ℝ (ParabolicSpace n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (spatialSubmodule V).starProjection

/-- Explicit unfolding formula for `ParabolicSpace.spatialProj`. -/
theorem spatialProj_def (V : Submodule ℝ (ParabolicSpace n)) :
    spatialProj V = (spatialSubmodule V).starProjection := rfl

@[simp] theorem spatialProj_apply (V : Submodule ℝ (ParabolicSpace n))
    (x : EuclideanSpace ℝ (Fin n)) :
    spatialProj V x = (spatialSubmodule V).starProjection x := rfl

theorem proj_inf_horizontal_eq_liftSpatialCLM (V : Submodule ℝ (ParabolicSpace n)) :
    (proj (V ⊓ horizontalHyperplane n)).toLinearMap = liftSpatialCLM (spatialProj V) := by
  ext p : 1
  rw [ContinuousLinearMap.coe_coe, proj_apply_of_le_horizontal inf_le_right,
    spatialSubmodule_inf_horizontalHyperplane]; rfl

/-- On homogeneous $m$-planes $V, W \in P(n, m)$, equality of $V \cap H$ implies $V = W$. -/
theorem eq_of_inf_horizontalHyperplane_eq {V W : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) (hW : IsHomogeneousPlane n m W)
    (heq : V ⊓ horizontalHyperplane n = W ⊓ horizontalHyperplane n) : V = W := by
  rcases hV with hhV | hvV <;> rcases hW with hhW | hvW
  · rw [← inf_eq_left.2 hhV.2.2.1, heq, inf_eq_left.2 hhW.2.2.1]
  · exfalso
    have h1 : finrank ℝ (V ⊓ horizontalHyperplane n : Submodule ℝ _) = m := by
      rw [inf_eq_left.2 hhV.2.2.1, hhV.2.2.2]
    rw [heq, hvW.finrank_inf_horizontalHyperplane] at h1; have := hvW.1; omega
  · exfalso
    have h1 := hvV.finrank_inf_horizontalHyperplane
    have h2 : finrank ℝ (W ⊓ horizontalHyperplane n : Submodule ℝ _) = m := by
      rw [inf_eq_left.2 hhW.2.2.1, hhW.2.2.2]
    rw [heq, h2] at h1; have := hvV.1; omega
  · rw [← hvV.eq_inf_horizontal_sup_verticalAxis, heq, hvW.eq_inf_horizontal_sup_verticalAxis]

/-- Injectivity of `spatialProj` on `HomogeneousPlane n m`. -/
theorem spatialProj_injective : Injective (fun V : HomogeneousPlane n m ↦ spatialProj V.1) := by
  intro V W h
  refine Subtype.ext (eq_of_inf_horizontalHyperplane_eq V.2 W.2 ?_)
  have hsp : spatialSubmodule V.1 = spatialSubmodule W.1 := by
    rw [← Submodule.range_starProjection (spatialSubmodule V.1),
      ← Submodule.range_starProjection (spatialSubmodule W.1)]
    exact congrArg LinearMap.range (congrArg ContinuousLinearMap.toLinearMap h)
  ext p; refine ⟨fun ⟨hpV, hpH⟩ ↦ ?_, fun ⟨hpW, hpH⟩ ↦ ?_⟩
  · have hp_inl : inlLM n p.x = p := by ext <;> simp [mem_horizontalHyperplane.1 hpH]
    exact ⟨hp_inl ▸ (hsp ▸ (hp_inl.symm ▸ hpV) : p.x ∈ spatialSubmodule W.1), hpH⟩
  · have hp_inl : inlLM n p.x = p := by ext <;> simp [mem_horizontalHyperplane.1 hpH]
    exact ⟨hp_inl ▸ (hsp.symm ▸ (hp_inl.symm ▸ hpW) : p.x ∈ spatialSubmodule V.1), hpH⟩

/-- Metric space structure on `HomogeneousPlane n m` given by
$d(V, W) = \|P_{V \cap H} - P_{W \cap H}\|$. -/
noncomputable instance instMetricSpaceHomogeneousPlane : MetricSpace (HomogeneousPlane n m) :=
  MetricSpace.induced (fun V : HomogeneousPlane n m ↦ spatialProj V.1) spatialProj_injective
    inferInstance

theorem dist_homogeneousPlane_eq_opNorm (V W : HomogeneousPlane n m) :
    dist V W = ‖spatialProj V.1 - spatialProj W.1‖ :=
  dist_eq_norm (spatialProj V.1) (spatialProj W.1)

/-- Distance on `HomogeneousPlane n m` equals `homOpNorm (proj (V ⊓ H) - proj (W ⊓ H))`. -/
theorem dist_homogeneousPlane_eq (V W : HomogeneousPlane n m) :
    dist V W =
      homOpNorm ((proj (V.1 ⊓ horizontalHyperplane n) -
        proj (W.1 ⊓ horizontalHyperplane n)).toLinearMap) := by
  rw [dist_homogeneousPlane_eq_opNorm]
  have hlin : (proj (V.1 ⊓ horizontalHyperplane n) -
      proj (W.1 ⊓ horizontalHyperplane n)).toLinearMap =
      liftSpatialCLM (spatialProj V.1 - spatialProj W.1) := by
    rw [ContinuousLinearMap.toLinearMap_sub, proj_inf_horizontal_eq_liftSpatialCLM,
      proj_inf_horizontal_eq_liftSpatialCLM]
    ext p <;> simp
  rw [hlin, homOpNorm_liftSpatialCLM]

private lemma isCompact_symmetricProjections_of_trace (d : ℕ) :
    IsCompact {P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) |
      IsIdempotentElem P ∧ (P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _).IsSymmetric ∧
      LinearMap.trace ℝ _ P.toLinearMap = (d : ℝ)} := by
  let E := EuclideanSpace ℝ (Fin n)
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hmul : Continuous fun P : E →L[ℝ] E ↦ P * P := continuous_id.clm_comp continuous_id
    have hc1 : IsClosed {P : E →L[ℝ] E | IsIdempotentElem P} := isClosed_eq hmul continuous_id
    have hc2 : IsClosed {P : E →L[ℝ] E | (P : E →ₗ[ℝ] E).IsSymmetric} := by
      simp only [LinearMap.IsSymmetric, Set.ofPred_forall]
      refine isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_eq ?_ ?_
      · exact Continuous.inner (ContinuousLinearMap.apply ℝ E u).continuous continuous_const
      · exact Continuous.inner continuous_const (ContinuousLinearMap.apply ℝ E v).continuous
    have hc3 : IsClosed {P : E →L[ℝ] E | LinearMap.trace ℝ E P.toLinearMap = (d : ℝ)} :=
      isClosed_eq ((TauCeti.traceCLM ℝ E).continuous.congr fun P ↦ TauCeti.traceCLM_apply P)
        continuous_const
    exact hc1.inter (hc2.inter hc3)
  · refine (Metric.isBounded_closedBall (x := (0 : E →L[ℝ] E)) (r := 1)).subset fun P hP ↦ ?_
    rw [mem_closedBall_zero_iff]
    have hidemL : IsIdempotentElem P.toLinearMap :=
      ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hP.1
    obtain ⟨K, _, hK⟩ :=
      LinearMap.isSymmetricProjection_iff_eq_coe_starProjection.1 ⟨hidemL, hP.2.1⟩
    rw [show P = K.starProjection from ContinuousLinearMap.coe_injective hK]
    exact K.starProjection_norm_le

/-- The Grassmannian `HomogeneousPlane n m` is a compact metric space. -/
instance instCompactSpaceHomogeneousPlane : CompactSpace (HomogeneousPlane n m) := by
  let E := EuclideanSpace ℝ (Fin n)
  let f : HomogeneousPlane n m → E →L[ℝ] E := fun V ↦ spatialProj V.1
  have hemb : Topology.IsInducing f := ⟨rfl⟩
  rw [← isCompact_univ_iff, hemb.isCompact_iff, image_univ]
  let S_H : Set (E →L[ℝ] E) :=
    if 1 ≤ m ∧ m ≤ n then
      {P | IsIdempotentElem P ∧ (P : E →ₗ[ℝ] E).IsSymmetric ∧
        LinearMap.trace ℝ E P.toLinearMap = (m : ℝ)}
    else ∅
  let S_V : Set (E →L[ℝ] E) :=
    if 2 ≤ m ∧ m ≤ n + 1 then
      {P | IsIdempotentElem P ∧ (P : E →ₗ[ℝ] E).IsSymmetric ∧
        LinearMap.trace ℝ E P.toLinearMap = ((m - 2 : ℕ) : ℝ)}
    else ∅
  have hcomp : IsCompact (S_H ∪ S_V) := by
    refine IsCompact.union ?_ ?_
    · dsimp only [S_H]; split_ifs; · exact isCompact_symmetricProjections_of_trace m
      · exact isCompact_empty
    · dsimp only [S_V]; split_ifs; · exact isCompact_symmetricProjections_of_trace (m - 2)
      · exact isCompact_empty
  convert hcomp using 1
  ext P; constructor
  · rintro ⟨⟨V, hV⟩, rfl⟩
    dsimp [f, spatialProj]
    have hidem : IsIdempotentElem (spatialSubmodule V).starProjection :=
      (spatialSubmodule V).isIdempotentElem_starProjection
    have hidemL : IsIdempotentElem (spatialSubmodule V).starProjection.toLinearMap :=
      ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hidem
    have hsym : ((spatialSubmodule V).starProjection : E →ₗ[ℝ] E).IsSymmetric :=
      (spatialSubmodule V).starProjection_isSymmetric
    have htr : LinearMap.trace ℝ E (spatialSubmodule V).starProjection.toLinearMap =
        (finrank ℝ (spatialSubmodule V) : ℝ) := by
      rw [hidemL.isProj_range.trace, Submodule.range_starProjection]
    rcases hV with hh | hv
    · left; dsimp [S_H]; rw [ite_eq_left_iff.2 fun hc ↦ (hc ⟨hh.1, hh.2.1⟩).elim]
      exact ⟨hidem, hsym, by rw [htr, finrank_spatialSubmodule_of_le_horizontal hh.2.2.1, hh.2.2.2]⟩
    · right; dsimp [S_V]; rw [ite_eq_left_iff.2 fun hc ↦ (hc ⟨hv.1, hv.2.1⟩).elim]
      exact ⟨hidem, hsym, by
        rw [htr, ← spatialSubmodule_inf_horizontalHyperplane,
          finrank_spatialSubmodule_of_le_horizontal inf_le_right,
          hv.finrank_inf_horizontalHyperplane]⟩
  · rintro (hH | hV)
    · dsimp [S_H] at hH
      split_ifs at hH with hm_cond
      · obtain ⟨hidem, hsym, htr⟩ := hH
        have hidemL := ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hidem
        obtain ⟨K, _, hK⟩ :=
          LinearMap.isSymmetricProjection_iff_eq_coe_starProjection.1 ⟨hidemL, hsym⟩
        have hP_eq : P = K.starProjection := ContinuousLinearMap.coe_injective hK
        have hdimK : finrank ℝ K = m := by
          have htr' := (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2
            K.isIdempotentElem_starProjection).isProj_range.trace
          rw [Submodule.range_starProjection, ← hP_eq, htr] at htr'
          exact_mod_cast htr'.symm
        let V : Submodule ℝ (ParabolicSpace n) := K.map (inlLM n)
        have hVH : V ≤ horizontalHyperplane n := by
          rintro _ ⟨x, _, rfl⟩; exact inlLM_mem_horizontalHyperplane x
        have hsp_V : spatialSubmodule V = K := by
          ext x; simp only [mem_spatialSubmodule, V, Submodule.mem_map]
          refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
          have hyx : y = x := congrArg ParabolicSpace.x hxy
          exact hyx ▸ hy
        have hdimV : finrank ℝ V = m := by
          rw [← finrank_spatialSubmodule_of_le_horizontal hVH, hsp_V, hdimK]
        exact ⟨⟨V, Or.inl ⟨hm_cond.1, hm_cond.2, hVH, hdimV⟩⟩,
          by simp [f, spatialProj, hsp_V, hP_eq]⟩
      · exact False.elim hH
    · dsimp [S_V] at hV
      split_ifs at hV with hm_cond
      · obtain ⟨hidem, hsym, htr⟩ := hV
        have hidemL := ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hidem
        obtain ⟨K, _, hK⟩ :=
          LinearMap.isSymmetricProjection_iff_eq_coe_starProjection.1 ⟨hidemL, hsym⟩
        have hP_eq : P = K.starProjection := ContinuousLinearMap.coe_injective hK
        have hdimK : finrank ℝ K = m - 2 := by
          have htr' := (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2
            K.isIdempotentElem_starProjection).isProj_range.trace
          rw [Submodule.range_starProjection, ← hP_eq, htr] at htr'
          exact_mod_cast htr'.symm
        let W : Submodule ℝ (ParabolicSpace n) := K.map (inlLM n)
        have hWH : W ≤ horizontalHyperplane n := by
          rintro _ ⟨x, _, rfl⟩; exact inlLM_mem_horizontalHyperplane x
        have hsp_W : spatialSubmodule W = K := by
          ext x; simp only [mem_spatialSubmodule, W, Submodule.mem_map]
          refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
          have hyx : y = x := congrArg ParabolicSpace.x hxy
          exact hyx ▸ hy
        let V : Submodule ℝ (ParabolicSpace n) := W ⊔ verticalAxis n
        have hsp_V : spatialSubmodule V = K := by
          ext x; rw [← hsp_W]
          refine ⟨fun hx ↦ ?_, fun hx ↦ Submodule.mem_sup_left hx⟩
          rcases Submodule.mem_sup.1 hx with ⟨u, huW, v, hvT, huv⟩
          have hux : inlLM n x = u := ParabolicSpace.ext
            (by simpa [mem_verticalAxis.1 hvT] using (congrArg ParabolicSpace.x huv).symm)
            (hWH huW).symm
          rw [mem_spatialSubmodule, hux]; exact huW
        have hdimW : finrank ℝ W = m - 2 := by
          rw [← finrank_spatialSubmodule_of_le_horizontal hWH, hsp_W, hdimK]
        have hdimV : finrank ℝ V = m - 1 := by
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq W (verticalAxis n)
          have hinf : W ⊓ verticalAxis n = ⊥ := eq_bot_iff.2
            ((inf_le_inf_right _ hWH).trans (inf_horizontalHyperplane_verticalAxis n).le)
          rw [hinf, finrank_bot, add_zero, hdimW, finrank_verticalAxis] at hsup
          change finrank ℝ (W ⊔ verticalAxis n : Submodule ℝ _) = m - 1; omega
        exact ⟨⟨V, Or.inr ⟨hm_cond.1, hm_cond.2, le_sup_right, hdimV⟩⟩,
          by simp [f, spatialProj, hsp_V, hP_eq]⟩
      · exact False.elim hV

end ProjectionsAndGrassmannian

/-! ### 3. Classification of Closed Homogeneous Subgroups -/

section HomogeneousSubgroups
variable {n : ℕ}

/-- Every subspace $V \le \mathbb{P}^n$ is closed in `ParabolicSpace n`. -/
theorem isClosed_submodule (V : Submodule ℝ (ParabolicSpace n)) :
    IsClosed (V : Set (ParabolicSpace n)) := by
  have hpre : (V : Set (ParabolicSpace n)) = toEuclidean ⁻¹' (toEuclideanSubmodule V) := by
    ext p; simp [toEuclideanSubmodule]
  exact hpre ▸ (Submodule.isClosed_of_finiteDimensional _).preimage toEuclidean.continuous

/-- An additive subgroup $S \le (\mathbb{P}^n, +)$ is *homogeneous* if it is topologically closed
and invariant under $\delta_r$ for every $r > 0$. -/
def IsHomogeneousAddSubgroup (S : AddSubgroup (ParabolicSpace n)) : Prop :=
  IsClosed (S : Set (ParabolicSpace n)) ∧ ∀ r : ℝ, 0 < r → ∀ p ∈ S, dilate r p ∈ S

theorem isHomogeneousAddSubgroup_def (S : AddSubgroup (ParabolicSpace n)) :
    IsHomogeneousAddSubgroup S =
      (IsClosed (S : Set (ParabolicSpace n)) ∧ ∀ r : ℝ, 0 < r → ∀ p ∈ S, dilate r p ∈ S) := rfl
@[simp, grind =] theorem isHomogeneousAddSubgroup_iff_def {S : AddSubgroup (ParabolicSpace n)} :
    IsHomogeneousAddSubgroup S ↔
      IsClosed (S : Set (ParabolicSpace n)) ∧ ∀ r : ℝ, 0 < r → ∀ p ∈ S, dilate r p ∈ S := Iff.rfl

private lemma smul_mem_of_isHomogeneousAddSubgroup {S : AddSubgroup (ParabolicSpace n)}
    (hS : IsHomogeneousAddSubgroup S) (c : ℝ) {p : ParabolicSpace n} (hp : p ∈ S) :
    c • p ∈ S := by
  obtain ⟨hcl, hdil⟩ := hS
  have hx_mem : ∀ q ∈ S, inlLM n q.x ∈ S := fun q hq ↦ by
    have hseq : ∀ k : ℕ, (⟨q.x, q.t / ((k : ℝ) + 1)⟩ : ParabolicSpace n) ∈ S := fun k ↦ by
      let N : ℕ := k + 1
      have hN_pos : (0 : ℝ) < N := by positivity
      let s : ℝ := 1 / √(N : ℝ)
      have hs_pos : 0 < s := by positivity
      have h3 : dilate s (N • dilate s q) ∈ S :=
        hdil s hs_pos _ (S.nsmul_mem (hdil s hs_pos q hq) N)
      have heq : (⟨q.x, q.t / ((k : ℝ) + 1)⟩ : ParabolicSpace n) = dilate s (N • dilate s q) := by
        refine ParabolicSpace.ext ?_ ?_
        · rw [dilate_x, nsmul_x, dilate_x, ← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, smul_smul]
          have hs2 : s * (N : ℝ) * s = 1 := by
            dsimp [s]; rw [div_mul_eq_mul_div, one_mul, div_mul_div_comm, mul_one,
              Real.mul_self_sqrt hN_pos.le, div_self hN_pos.ne']
          change q.x = (s * (N : ℝ) * s) • q.x; rw [hs2, one_smul]
        · simp only [dilate_t, nsmul_t, nsmul_eq_mul]
          have hs4 : s ^ 2 * ((N : ℝ) * (s ^ 2 * q.t)) = q.t / (N : ℝ) := by
            dsimp [s]; rw [one_div, inv_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']
          simpa [N] using hs4.symm
      exact heq ▸ h3
    have htend : Tendsto (fun k : ℕ ↦ (⟨q.x, q.t / ((k : ℝ) + 1)⟩ : ParabolicSpace n))
        atTop (𝓝 (inlLM n q.x)) := by
      refine continuous_mk.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds ?_)
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact hcl.mem_of_tendsto htend (Eventually.of_forall hseq)
  have ht_mem : inrLM n p.t ∈ S := by
    have heq : inrLM n p.t = p - inlLM n p.x := by ext <;> simp
    exact heq ▸ S.sub_mem hp (hx_mem p hp)
  have hc_inl : c • inlLM n p.x ∈ S := by
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have heq : c • inlLM n p.x = -dilate (-c) (inlLM n p.x) := by ext <;> simp
      exact heq ▸ S.neg_mem (hdil (-c) (neg_pos.2 hc) (inlLM n p.x) (hx_mem p hp))
    · simp [S.zero_mem]
    · have heq : c • inlLM n p.x = dilate c (inlLM n p.x) := by ext <;> simp
      exact heq ▸ hdil c hc (inlLM n p.x) (hx_mem p hp)
  have hc_inr : c • inrLM n p.t ∈ S := by
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hpos : 0 < √(-c) := Real.sqrt_pos.2 (neg_pos.2 hc)
      have heq : c • inrLM n p.t = -dilate (√(-c)) (inrLM n p.t) := by
        ext; · simp
        · simp [Real.sq_sqrt (neg_pos.2 hc).le]
      exact heq ▸ S.neg_mem (hdil (√(-c)) hpos (inrLM n p.t) ht_mem)
    · simp [S.zero_mem]
    · have heq : c • inrLM n p.t = dilate (√c) (inrLM n p.t) := by
        ext; · simp
        · simp [Real.sq_sqrt hc.le]
      exact heq ▸ hdil (√c) (Real.sqrt_pos.2 hc) (inrLM n p.t) ht_mem
  have hsum : c • p = c • inlLM n p.x + c • inrLM n p.t := by rw [← smul_add, inlLM_add_inrLM]
  exact hsum ▸ S.add_mem hc_inl hc_inr

/-- **Classification of closed homogeneous subgroups** (Section 2, line 218): a subgroup
$S \le (\mathbb{P}^n, +)$ is closed and $\delta_r$-invariant ($r > 0$) if and only if $S = \{0\}$,
$S = \mathbb{P}^n$, or $S$ is the underlying additive subgroup of some homogeneous plane
$V \in P(n, m)$. -/
theorem isHomogeneousAddSubgroup_iff {S : AddSubgroup (ParabolicSpace n)} :
    IsHomogeneousAddSubgroup S ↔
      S = ⊥ ∨ S = ⊤ ∨ ∃ m : ℕ, ∃ V : Submodule ℝ (ParabolicSpace n),
        IsHomogeneousPlane n m V ∧ (S : Set (ParabolicSpace n)) = (V : Set (ParabolicSpace n)) := by
  constructor
  · intro hS
    let V : Submodule ℝ (ParabolicSpace n) :=
      { S with smul_mem' := fun c _ hp ↦ smul_mem_of_isHomogeneousAddSubgroup hS c hp }
    have hSV : (S : Set (ParabolicSpace n)) = (V : Set (ParabolicSpace n)) := rfl
    by_cases hbot : V = ⊥
    · left; ext p; change p ∈ (V : Set _) ↔ p = 0; simp [hbot]
    by_cases htop : V = ⊤
    · right; left; ext p; change p ∈ (V : Set _) ↔ True; simp [htop]
    right; right
    have hsplit : ∀ p ∈ V, inlLM n p.x ∈ V := fun p hp ↦ by
      have h2 : dilate 2 p - (2 : ℝ) • p ∈ V :=
        V.sub_mem (hS.2 2 two_pos p hp) (V.smul_mem 2 hp)
      have h2_eq : dilate 2 p - (2 : ℝ) • p = (2 : ℝ) • inrLM n p.t := by ext <;> simp; ring
      rw [h2_eq] at h2
      have hinr : inrLM n p.t ∈ V := by simpa using V.smul_mem (2⁻¹ : ℝ) h2
      have hinl : inlLM n p.x = p - inrLM n p.t := by ext <;> simp
      exact hinl ▸ V.sub_mem hp hinr
    by_cases hTV : verticalAxis n ≤ V
    · let m := finrank ℝ V + 1
      have hdim_lt : finrank ℝ V < n + 1 := by
        have hle := Submodule.finrank_le V
        rw [finrank_parabolicSpace] at hle
        exact lt_of_le_of_ne hle fun heq ↦ htop (Submodule.eq_top_of_finrank_eq
          (heq.trans (finrank_parabolicSpace n).symm))
      have hdim_ge : 1 ≤ finrank ℝ V := by
        simpa [finrank_verticalAxis] using Submodule.finrank_mono hTV
      exact ⟨m, V, Or.inr ⟨by omega, by omega, hTV, by omega⟩, hSV⟩
    · have hVH : V ≤ horizontalHyperplane n := fun p hp ↦ by
        rw [mem_horizontalHyperplane]
        by_contra hpt; apply hTV; intro q hq
        have hinr_p : inrLM n p.t ∈ V := by
          have heq : inrLM n p.t = p - inlLM n p.x := by ext <;> simp
          exact heq ▸ V.sub_mem hp (hsplit p hp)
        have hq_eq : q = (q.t / p.t) • inrLM n p.t := by
          ext; · simp [mem_verticalAxis.1 hq]
          · simp [div_mul_cancel₀ _ hpt]
        exact hq_eq ▸ V.smul_mem _ hinr_p
      let m := finrank ℝ V
      have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 ↦ hbot (Submodule.finrank_eq_zero.1 h0)
      have hm_le : m ≤ n := by simpa [finrank_horizontalHyperplane] using Submodule.finrank_mono hVH
      exact ⟨m, V, Or.inl ⟨hm_pos, hm_le, hVH, rfl⟩, hSV⟩
  · rintro (rfl | rfl | ⟨m, V, hV, hSV⟩)
    · exact ⟨isClosed_singleton, fun r _ p hp ↦ by simp [mem_singleton_iff.1 hp]⟩
    · exact ⟨isClosed_univ, fun _ _ _ _ ↦ trivial⟩
    · refine ⟨hSV ▸ isClosed_submodule V, fun r _ p hp ↦ ?_⟩
      have hpV : p ∈ V := SetLike.mem_coe.1 (hSV ▸ hp)
      exact SetLike.mem_coe.1 (hSV.symm ▸ (hV.dilate_mem r hpV : dilate r p ∈ (V : Set _)))

end HomogeneousSubgroups

end ParabolicSpace

end Papers.arxiv_2103_16401
