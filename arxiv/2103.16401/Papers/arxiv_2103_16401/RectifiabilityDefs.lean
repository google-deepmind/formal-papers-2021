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

public import PaperLib.MeasureTheory.Geometric.Varifold
public import Papers.arxiv_2103_16401.PlaneMeasures
public import Papers.arxiv_2103_16401.TangentMeasures
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

/-!
# Shared Definitions for Parabolic Graphs, Cones, Tangent Planes, and Rectifiability

This module provides the shared definitions, cone-complement duality, cone characterization of
Lipschitz graphs, and foundational API across Sections 1 and 3–7 of Pertti Mattila's *Parabolic
rectifiability, tangent planes and tangent measures* (`arXiv:2103.16401v4`):

1. **Parabolic Lipschitz graphs** (`graphMap`, `parabolicGraph`, `IsParabolicLipschitzGraphFun`,
   `IsLipschitzGraphOver`, `IsLipschitzGraphWith`, `IsLipschitzGraph`,
   `IsHorizontalLipschitzGraphWith`, `IsHorizontalLipschitzGraph`, `IsVerticalLipschitzGraphWith`,
   `IsVerticalLipschitzGraph`).
2. **Parabolic cones, cone-complement duality, cone-graph characterization, and approximate tangent
   $m$-planes** (`parabolicCone`, `parabolicTruncatedCone`, `closure_parabolicCone_eq`,
   `parabolicCone_orthCompl_eq_compl_closure`, `parabolicGraph_diff_singleton_subset_parabolicCone`,
   `isLipschitzGraphOver_of_subset_parabolicCone`, `IsParabolicApproxTangentPlaneAt`,
   `HasParabolicApproxTangentPlaneAt`, `HasHorizontalApproxTangentPlaneAt`,
   `HasVerticalApproxTangentPlaneAt`).
3. **Parabolic differentiability, $m\text{-}C^1$ graphs, and $C^1G$ / LG / $(m, L)$-rectifiability**
   (`evalParabolicDiff`, `HasParabolicDerivWithinAt`, `ParabolicDifferentiableWithinAt`,
   `IsParabolicC1GraphFun`, `IsParabolicC1GraphOver`, `IsParabolicC1Graph`,
   `IsHorizontalParabolicC1Graph`, `IsVerticalParabolicC1Graph`,
   `IsParabolicLipRectifiableWith`, `IsPurelyParabolicLipUnrectifiableWith`,
   `IsLGRectifiable`, `IsPurelyLGUnrectifiable`, `IsHorizontallyLGRectifiable`,
   `IsVerticallyLGRectifiable`, `IsC1GRectifiable`, `IsHorizontallyC1GRectifiable`,
   `IsVerticallyC1GRectifiable`, `IsParabolicRectifiable`, `IsHorizontallyParabolicRectifiable`,
   `IsVerticallyParabolicRectifiable`).
4. **Euclidean and Ambrosio–Kirchheim rectifiability and regular vertical $(n+1)$-Lipschitz graphs**
   (`euclideanCone`, `IsEuclideanRectifiable`, `IsEuclideanApproxTangentPlaneAt`,
   `IsAmbrosioKirchheimRectifiable`, `IsRegularVerticalLipschitzGraph`).

## Source correspondence

* Section 1, Definition 1.2 (lines 152–154): `ParabolicSpace.IsParabolicRectifiable`.
* Section 3, Definitions 3.1, 3.6, 3.7, equations `(3.1)`–`(3.2)`, and Lemma 3.5 `\label{conegraph}`
  (lines 246–322): `ParabolicSpace.IsLipschitzGraphOver`, `ParabolicSpace.IsLipschitzGraphWith`,
  `ParabolicSpace.IsLipschitzGraph`, `ParabolicSpace.parabolicCone`,
  `ParabolicSpace.parabolicTruncatedCone`,
  `ParabolicSpace.parabolicCone_orthCompl_eq_compl_closure`,
  `ParabolicSpace.parabolicGraph_diff_singleton_subset_parabolicCone`,
  `ParabolicSpace.isLipschitzGraphOver_of_subset_parabolicCone`,
  `ParabolicSpace.IsLGRectifiable`, `ParabolicSpace.IsPurelyLGUnrectifiable`,
  `ParabolicSpace.IsParabolicLipRectifiableWith`,
  `ParabolicSpace.IsPurelyParabolicLipUnrectifiableWith`.
* Section 4, Definitions 4.1 and 4.10 (lines 401–404, 568–596):
  `ParabolicSpace.IsParabolicApproxTangentPlaneAt`, `ParabolicSpace.IsHorizontallyLGRectifiable`,
  `ParabolicSpace.IsVerticallyLGRectifiable`, `ParabolicSpace.IsHorizontallyParabolicRectifiable`,
  `ParabolicSpace.IsVerticallyParabolicRectifiable`.
* Section 5 (`\label{Paradiff}`), Definitions 5.1 and 5.3 (lines 606–614, 704–706):
  `ParabolicSpace.evalParabolicDiff`, `ParabolicSpace.HasParabolicDerivWithinAt`,
  `ParabolicSpace.ParabolicDifferentiableWithinAt`, `ParabolicSpace.IsParabolicC1Graph`,
  `ParabolicSpace.IsC1GRectifiable`.
* Sections 6–7 (`\label{euclid}`, `\label{Other}`, `\label{example}`, lines 747, 767–769, 854,
  930–934): `ParabolicSpace.IsEuclideanRectifiable`, `ParabolicSpace.euclideanCone`,
  `ParabolicSpace.IsEuclideanApproxTangentPlaneAt`, `ParabolicSpace.IsAmbrosioKirchheimRectifiable`,
  `ParabolicSpace.IsRegularVerticalLipschitzGraph`.

## Formalization notes

* In Section 5 (`\label{Paradiff}`), Definition 5.1 (`\label{paradiff}`, line 608), a parabolic
  differential over a horizontal plane $V \in H(n, m)$ must take values in $V^\perp \cap H$ (so
  that $\|\Lambda_p\| < \infty$ in the homogeneous operator norm and $G_{\Lambda_p} \in P(n, m)$
  in Lemma 5.4 `\label{difflm}`, lines 729–733); for $V \in V(n, m)$ this holds automatically since
  $V^\perp \subseteq H$. `ParabolicSpace.evalParabolicDiff` and
  `ParabolicSpace.HasParabolicDerivWithinAt` formalize this homogeneous spatial differential, while
  the unrestricted literal variant and its $C_{1/4}$ counterexample are formalized in
  `Papers/arxiv-2103.16401/Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

/-! ### 1. Parabolic Graphs and Lipschitz Graph Predicates -/

section Graphs
variable {n m : ℕ}

/-- The graph map $\tilde{g}(p) = p + g(p)$ associated to $g : \mathbb{P}^n \to \mathbb{P}^n$. -/
noncomputable def graphMap (g : ParabolicSpace n → ParabolicSpace n) (p : ParabolicSpace n) :
    ParabolicSpace n :=
  p + g p

/-- Explicit unfolding formula for `ParabolicSpace.graphMap`. -/
theorem graphMap_def (g : ParabolicSpace n → ParabolicSpace n) (p : ParabolicSpace n) :
    graphMap g p = p + g p := by rfl

@[simp, grind =] theorem graphMap_apply (g : ParabolicSpace n → ParabolicSpace n)
    (p : ParabolicSpace n) : graphMap g p = p + g p := by rfl

/-- The parabolic graph $G_g = \{x + g(x) : x \in A\}$ of $g$ over $A \subseteq \mathbb{P}^n$. -/
noncomputable def parabolicGraph (A : Set (ParabolicSpace n))
    (g : ParabolicSpace n → ParabolicSpace n) : Set (ParabolicSpace n) :=
  graphMap g '' A

/-- Explicit unfolding formula for `ParabolicSpace.parabolicGraph`. -/
theorem parabolicGraph_def (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n) :
    parabolicGraph A g = graphMap g '' A := by rfl

@[simp, grind =] theorem mem_parabolicGraph {A : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} {p : ParabolicSpace n} :
    p ∈ parabolicGraph A g ↔ ∃ x ∈ A, x + g x = p := by rfl

@[simp] theorem parabolicGraph_empty (g : ParabolicSpace n → ParabolicSpace n) :
    parabolicGraph (∅ : Set (ParabolicSpace n)) g = ∅ := image_empty _

/-- Monotonicity of `parabolicGraph` in the base domain $A$. -/
theorem parabolicGraph_mono {A B : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} (hAB : A ⊆ B) :
    parabolicGraph A g ⊆ parabolicGraph B g := image_mono hAB

/-- Predicate asserting that $(A, g)$ represents an $L$-Lipschitz graph function over a subspace
$V \le \mathbb{P}^n$: $A \subseteq V$, $g(A) \subseteq V^\perp$, and
$d(g(x), g(y)) \le L \, d(x, y)$ for all $x, y \in A$. -/
def IsParabolicLipschitzGraphFun (V : Submodule ℝ (ParabolicSpace n)) (L : ℝ)
    (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n) : Prop :=
  A ⊆ (V : Set (ParabolicSpace n)) ∧ (∀ x ∈ A, g x ∈ orthCompl V) ∧
    ∀ x ∈ A, ∀ y ∈ A, dist (g x) (g y) ≤ L * dist x y

theorem isParabolicLipschitzGraphFun_def (V : Submodule ℝ (ParabolicSpace n)) (L : ℝ)
    (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n) :
    IsParabolicLipschitzGraphFun V L A g =
      (A ⊆ (V : Set (ParabolicSpace n)) ∧ (∀ x ∈ A, g x ∈ orthCompl V) ∧
        ∀ x ∈ A, ∀ y ∈ A, dist (g x) (g y) ≤ L * dist x y) := by rfl

@[simp, grind =] theorem isParabolicLipschitzGraphFun_iff {V : Submodule ℝ (ParabolicSpace n)}
    {L : ℝ} {A : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n} :
    IsParabolicLipschitzGraphFun V L A g ↔
      A ⊆ (V : Set (ParabolicSpace n)) ∧ (∀ x ∈ A, g x ∈ orthCompl V) ∧
        ∀ x ∈ A, ∀ y ∈ A, dist (g x) (g y) ≤ L * dist x y := by rfl

/-- Restriction of an $L$-Lipschitz graph function to a subset $B \subseteq A$. -/
theorem IsParabolicLipschitzGraphFun.mono_set {V : Submodule ℝ (ParabolicSpace n)} {L : ℝ}
    {A B : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n}
    (hg : IsParabolicLipschitzGraphFun V L A g) (hBA : B ⊆ A) :
    IsParabolicLipschitzGraphFun V L B g :=
  ⟨hBA.trans hg.1, fun x hx ↦ hg.2.1 x (hBA hx), fun x hx y hy ↦ hg.2.2 x (hBA hx) y (hBA hy)⟩

/-- Monotonicity of `IsParabolicLipschitzGraphFun` in the Lipschitz constant $L \le L'$. -/
theorem IsParabolicLipschitzGraphFun.mono_const {V : Submodule ℝ (ParabolicSpace n)} {L L' : ℝ}
    {A : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n}
    (hg : IsParabolicLipschitzGraphFun V L A g) (hLL' : L ≤ L') :
    IsParabolicLipschitzGraphFun V L' A g :=
  ⟨hg.1, hg.2.1, fun x hx y hy ↦ (hg.2.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right hLL' dist_nonneg)⟩

/-- For $(A, g)$ over $V \in P(n, m)$ and $x \in A$, $P_V(x + g(x)) = x$ and
$P_{V^\perp}(x + g(x)) = g(x)$. -/
theorem IsParabolicLipschitzGraphFun.proj_graphMap {V : Submodule ℝ (ParabolicSpace n)} {L : ℝ}
    {A : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n}
    (hg : IsParabolicLipschitzGraphFun V L A g) {x : ParabolicSpace n} (hx : x ∈ A) :
    proj V (graphMap g x) = x ∧ proj (orthCompl V) (graphMap g x) = g x := by
  have hxV : proj V x = x := proj_eq_self_iff.2 (hg.1 hx)
  have hgx0 : proj V (g x) = 0 := proj_eq_zero_iff.2 (hg.2.1 x hx)
  have hp : proj V (x + g x) = x := by rw [map_add, hxV, hgx0, add_zero]
  refine ⟨hp, ?_⟩
  rw [graphMap_apply, proj_orthCompl_apply, hp, add_sub_cancel_left]

/-- A set $G \subseteq \mathbb{P}^n$ is an *$(m, L)$-Lipschitz graph over $V$* (Definition 3.1
`\label{lipgraph}`) if $0 < L$, $V \in P(n, m)$, and $G = G_g$ for some $L$-Lipschitz map
$g : A \to V^\perp$ with $A \subseteq V$. -/
def IsLipschitzGraphOver (n m : ℕ) (L : ℝ) (V : Submodule ℝ (ParabolicSpace n))
    (G : Set (ParabolicSpace n)) : Prop :=
  0 < L ∧ IsHomogeneousPlane n m V ∧
    ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
      IsParabolicLipschitzGraphFun V L A g ∧ G = parabolicGraph A g

theorem isLipschitzGraphOver_def (n m : ℕ) (L : ℝ) (V : Submodule ℝ (ParabolicSpace n))
    (G : Set (ParabolicSpace n)) :
    IsLipschitzGraphOver n m L V G =
      (0 < L ∧ IsHomogeneousPlane n m V ∧
        ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
          IsParabolicLipschitzGraphFun V L A g ∧ G = parabolicGraph A g) := by rfl

@[simp, grind =] theorem isLipschitzGraphOver_iff {L : ℝ} {V : Submodule ℝ (ParabolicSpace n)}
    {G : Set (ParabolicSpace n)} :
    IsLipschitzGraphOver n m L V G ↔
      0 < L ∧ IsHomogeneousPlane n m V ∧
        ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
          IsParabolicLipschitzGraphFun V L A g ∧ G = parabolicGraph A g := by rfl

/-- A set $G \subseteq \mathbb{P}^n$ is an *$(m, L)$-Lipschitz graph* if it is an $(m, L)$-Lipschitz
graph over some homogeneous plane $V \in P(n, m)$. -/
def IsLipschitzGraphWith (n m : ℕ) (L : ℝ) (G : Set (ParabolicSpace n)) : Prop :=
  ∃ V : Submodule ℝ (ParabolicSpace n), IsLipschitzGraphOver n m L V G

theorem isLipschitzGraphWith_def (n m : ℕ) (L : ℝ) (G : Set (ParabolicSpace n)) :
    IsLipschitzGraphWith n m L G =
      ∃ V : Submodule ℝ (ParabolicSpace n), IsLipschitzGraphOver n m L V G := by rfl

@[simp, grind =] theorem isLipschitzGraphWith_iff {L : ℝ} {G : Set (ParabolicSpace n)} :
    IsLipschitzGraphWith n m L G ↔
      ∃ V : Submodule ℝ (ParabolicSpace n), IsLipschitzGraphOver n m L V G := by rfl

/-- A set $G \subseteq \mathbb{P}^n$ is an *$m$-Lipschitz graph* if it is an $(m, L)$-Lipschitz
graph for some $0 < L < \infty$. -/
def IsLipschitzGraph (n m : ℕ) (G : Set (ParabolicSpace n)) : Prop :=
  ∃ L : ℝ, IsLipschitzGraphWith n m L G

theorem isLipschitzGraph_def (n m : ℕ) (G : Set (ParabolicSpace n)) :
    IsLipschitzGraph n m G = ∃ L : ℝ, IsLipschitzGraphWith n m L G := by rfl

@[simp, grind =] theorem isLipschitzGraph_iff {G : Set (ParabolicSpace n)} :
    IsLipschitzGraph n m G ↔ ∃ L : ℝ, IsLipschitzGraphWith n m L G := by rfl

/-- A set $G \subseteq \mathbb{P}^n$ is a *horizontal $(m, L)$-Lipschitz graph* if $0 < L$ and
$G = G_g$ for an $L$-Lipschitz map $g : A \to V^\perp$ over some horizontal plane
$V \in H(n, m)$. -/
def IsHorizontalLipschitzGraphWith (n m : ℕ) (L : ℝ) (G : Set (ParabolicSpace n)) : Prop :=
  0 < L ∧ ∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V ∧
    ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
      IsParabolicLipschitzGraphFun V L A g ∧ G = parabolicGraph A g

theorem isHorizontalLipschitzGraphWith_def (n m : ℕ) (L : ℝ) (G : Set (ParabolicSpace n)) :
    IsHorizontalLipschitzGraphWith n m L G =
      (0 < L ∧ ∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V ∧
        ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
          IsParabolicLipschitzGraphFun V L A g ∧ G = parabolicGraph A g) := by rfl

@[simp, grind =] theorem isHorizontalLipschitzGraphWith_iff {L : ℝ} {G : Set (ParabolicSpace n)} :
    IsHorizontalLipschitzGraphWith n m L G ↔
      0 < L ∧ ∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V ∧
        ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
          IsParabolicLipschitzGraphFun V L A g ∧ G = parabolicGraph A g := by rfl

/-- A set $G \subseteq \mathbb{P}^n$ is a *horizontal $m$-Lipschitz graph* if it is a horizontal
$(m, L)$-Lipschitz graph for some $0 < L < \infty$. -/
def IsHorizontalLipschitzGraph (n m : ℕ) (G : Set (ParabolicSpace n)) : Prop :=
  ∃ L : ℝ, IsHorizontalLipschitzGraphWith n m L G

theorem isHorizontalLipschitzGraph_def (n m : ℕ) (G : Set (ParabolicSpace n)) :
    IsHorizontalLipschitzGraph n m G = ∃ L : ℝ, IsHorizontalLipschitzGraphWith n m L G := by rfl

@[simp, grind =] theorem isHorizontalLipschitzGraph_iff {G : Set (ParabolicSpace n)} :
    IsHorizontalLipschitzGraph n m G ↔ ∃ L : ℝ, IsHorizontalLipschitzGraphWith n m L G := by rfl

/-- A set $G \subseteq \mathbb{P}^n$ is a *vertical $(m, L)$-Lipschitz graph* if $0 < L$ and
$G = G_g$ for an $L$-Lipschitz map $g : A \to V^\perp$ over some vertical plane $V \in V(n, m)$. -/
def IsVerticalLipschitzGraphWith (n m : ℕ) (L : ℝ) (G : Set (ParabolicSpace n)) : Prop :=
  0 < L ∧ ∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V ∧
    ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
      IsParabolicLipschitzGraphFun V L A g ∧ G = parabolicGraph A g

theorem isVerticalLipschitzGraphWith_def (n m : ℕ) (L : ℝ) (G : Set (ParabolicSpace n)) :
    IsVerticalLipschitzGraphWith n m L G =
      (0 < L ∧ ∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V ∧
        ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
          IsParabolicLipschitzGraphFun V L A g ∧ G = parabolicGraph A g) := by rfl

@[simp, grind =] theorem isVerticalLipschitzGraphWith_iff {L : ℝ} {G : Set (ParabolicSpace n)} :
    IsVerticalLipschitzGraphWith n m L G ↔
      0 < L ∧ ∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V ∧
        ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
          IsParabolicLipschitzGraphFun V L A g ∧ G = parabolicGraph A g := by rfl

/-- A set $G \subseteq \mathbb{P}^n$ is a *vertical $m$-Lipschitz graph* if it is a vertical
$(m, L)$-Lipschitz graph for some $0 < L < \infty$. -/
def IsVerticalLipschitzGraph (n m : ℕ) (G : Set (ParabolicSpace n)) : Prop :=
  ∃ L : ℝ, IsVerticalLipschitzGraphWith n m L G

theorem isVerticalLipschitzGraph_def (n m : ℕ) (G : Set (ParabolicSpace n)) :
    IsVerticalLipschitzGraph n m G = ∃ L : ℝ, IsVerticalLipschitzGraphWith n m L G := by rfl

@[simp, grind =] theorem isVerticalLipschitzGraph_iff {G : Set (ParabolicSpace n)} :
    IsVerticalLipschitzGraph n m G ↔ ∃ L : ℝ, IsVerticalLipschitzGraphWith n m L G := by rfl

/-- An $(m, L)$-Lipschitz graph is horizontal or vertical. -/
theorem isLipschitzGraphWith_iff_or {L : ℝ} {G : Set (ParabolicSpace n)} :
    IsLipschitzGraphWith n m L G ↔
      IsHorizontalLipschitzGraphWith n m L G ∨ IsVerticalLipschitzGraphWith n m L G := by
  constructor
  · rintro ⟨V, hL, hh | hv, A, g, hg, rfl⟩
    · exact Or.inl ⟨hL, V, hh, A, g, hg, rfl⟩
    · exact Or.inr ⟨hL, V, hv, A, g, hg, rfl⟩
  · rintro (⟨hL, V, hh, A, g, hg, rfl⟩ | ⟨hL, V, hv, A, g, hg, rfl⟩)
    · exact ⟨V, hL, Or.inl hh, A, g, hg, rfl⟩
    · exact ⟨V, hL, Or.inr hv, A, g, hg, rfl⟩

/-- An $m$-Lipschitz graph is horizontal or vertical. -/
theorem isLipschitzGraph_iff_or {G : Set (ParabolicSpace n)} :
    IsLipschitzGraph n m G ↔
      IsHorizontalLipschitzGraph n m G ∨ IsVerticalLipschitzGraph n m G := by
  simp only [isLipschitzGraph_iff, isLipschitzGraphWith_iff_or, exists_or,
    isHorizontalLipschitzGraph_iff, isVerticalLipschitzGraph_iff]

end Graphs

/-! ### 2. Parabolic Cones, Cone-Graph Characterization, and Approximate Tangent $m$-Planes -/

section ConesAndTangents
variable {n m : ℕ}

/-- The open parabolic cone
$X(p, V, s) = \{q \in \mathbb{P}^n : \|P_{V^\perp}(q - p)\| < s\|q - p\|\}$ around
$V \le \mathbb{P}^n$ centered at $p \in \mathbb{P}^n$ (`\eqref{cone}`). -/
noncomputable def parabolicCone (p : ParabolicSpace n) (V : Submodule ℝ (ParabolicSpace n))
    (s : ℝ) : Set (ParabolicSpace n) :=
  {q : ParabolicSpace n | (proj (orthCompl V) (q - p)).homNorm < s * (q - p).homNorm}

theorem parabolicCone_def (p : ParabolicSpace n) (V : Submodule ℝ (ParabolicSpace n)) (s : ℝ) :
    parabolicCone p V s =
      {q : ParabolicSpace n | (proj (orthCompl V) (q - p)).homNorm < s * (q - p).homNorm} := by rfl

@[simp, grind =] theorem mem_parabolicCone {p q : ParabolicSpace n}
    {V : Submodule ℝ (ParabolicSpace n)} {s : ℝ} :
    q ∈ parabolicCone p V s ↔ (proj (orthCompl V) (q - p)).homNorm < s * (q - p).homNorm := by rfl

/-- Openness of `parabolicCone p V s`. -/
theorem isOpen_parabolicCone (p : ParabolicSpace n) (V : Submodule ℝ (ParabolicSpace n)) (s : ℝ) :
    IsOpen (parabolicCone p V s) :=
  isOpen_lt ((continuous_homNorm.comp (proj (orthCompl V)).continuous).comp
    (continuous_id.sub continuous_const))
    (continuous_const.mul (continuous_homNorm.comp (continuous_id.sub continuous_const)))

/-- Distance characterization of `parabolicCone` (`\eqref{cone}`): for $V \in P(n, m)$,
$q \in X(p, V, s) \iff d(q - p, V) < s \|q - p\|$. -/
theorem mem_parabolicCone_iff_infDist {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {p q : ParabolicSpace n} {s : ℝ} :
    q ∈ parabolicCone p V s ↔
      Metric.infDist (q - p) (V : Set (ParabolicSpace n)) < s * (q - p).homNorm := by
  rw [mem_parabolicCone, infDist_eq_homNorm_proj_orthCompl hV]

/-- Monotonicity of `parabolicCone` in the aperture $s \le s'$. -/
theorem parabolicCone_mono {p : ParabolicSpace n} {V : Submodule ℝ (ParabolicSpace n)} {s s' : ℝ}
    (hss' : s ≤ s') : parabolicCone p V s ⊆ parabolicCone p V s' := fun _ hq ↦
  lt_of_lt_of_le hq (mul_le_mul_of_nonneg_right hss' (homNorm_nonneg _))

/-- The center $p$ never lies in the open cone $X(p, V, s)$. -/
theorem self_notMem_parabolicCone (p : ParabolicSpace n)
    (V : Submodule ℝ (ParabolicSpace n)) (s : ℝ) : p ∉ parabolicCone p V s := by
  simp

/-- Exact closure of $X(p, V, s)$ when $V \in P(n, m)$ and $0 < s < 1$:
$\overline{X(p, V, s)} = \{q \in \mathbb{P}^n : \|P_{V^\perp}(q - p)\| \le s \|q - p\|\}$. -/
theorem closure_parabolicCone_eq {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) (p : ParabolicSpace n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    closure (parabolicCone p V s) =
      {q : ParabolicSpace n | (proj (orthCompl V) (q - p)).homNorm ≤ s * (q - p).homNorm} := by
  have hclosed : IsClosed
      {q : ParabolicSpace n | (proj (orthCompl V) (q - p)).homNorm ≤ s * (q - p).homNorm} :=
    isClosed_le ((continuous_homNorm.comp (proj (orthCompl V)).continuous).comp
      (continuous_id.sub continuous_const))
      (continuous_const.mul (continuous_homNorm.comp (continuous_id.sub continuous_const)))
  refine Subset.antisymm
    (closure_minimal (fun _ hq ↦ mem_ofPred.2 (le_of_lt (mem_parabolicCone.1 hq))) hclosed)
    fun q hq ↦ ?_
  have hq_le : (proj (orthCompl V) (q - p)).homNorm ≤ s * (q - p).homNorm := mem_ofPred.1 hq
  by_cases hqp : q = p
  · subst hqp
    have hV_ne : V ≠ ⊥ := fun hbot ↦ by
      rcases hV with ⟨hm1, _, _, hdim⟩ | ⟨hm2, _, _, hdim⟩
      · rw [hbot, finrank_bot] at hdim; omega
      · rw [hbot, finrank_bot] at hdim; omega
    obtain ⟨v, hvV, hv0⟩ := (Submodule.ne_bot_iff V).1 hV_ne
    have hv_norm : 0 < v.homNorm := homNorm_pos.2 hv0
    refine mem_closure_iff_seq_limit.2 ⟨fun k : ℕ ↦ q + dilate (1 / ((k : ℝ) + 1)) v,
      fun k ↦ ?_, ?_⟩
    · have hr : 0 < 1 / ((k : ℝ) + 1) := by positivity
      have hdilV : dilate (1 / ((k : ℝ) + 1)) v ∈ V := hV.dilate_mem _ hvV
      rw [mem_parabolicCone, add_sub_cancel_left,
        proj_eq_zero_iff.2 (by rwa [orthCompl_orthCompl]), homNorm_zero, homNorm_dilate hr.le]
      exact mul_pos hs0 (mul_pos hr hv_norm)
    · have htend : Tendsto (fun k : ℕ ↦ dilate (1 / ((k : ℝ) + 1)) v) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hlim : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) * v.homNorm) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const v.homNorm)
        filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk
        have hr : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
        rw [ParabolicSpace.dist_zero_right, homNorm_dilate hr]
        exact hk
      simpa using tendsto_const_nhds.add htend
  · rcases lt_or_eq_of_le hq_le with hlt | heq
    · exact subset_closure hlt
    · have hnorm_pos : 0 < (q - p).homNorm := homNorm_pos.2 (sub_ne_zero.2 hqp)
      have hpyth := homNorm_sq_eq_proj_add_orthCompl hV (q - p)
      have hproj_pos : 0 < (proj V (q - p)).homNorm := by
        by_contra hle
        have h0 : (proj V (q - p)).homNorm = 0 := le_antisymm (not_lt.1 hle) (homNorm_nonneg _)
        rw [heq, h0, zero_pow two_ne_zero, zero_add] at hpyth
        have hs_sq : s ^ 2 < 1 := by nlinarith
        nlinarith [pow_pos hnorm_pos 2]
      let u : ParabolicSpace n := proj V (q - p)
      let w : ParabolicSpace n := proj (orthCompl V) (q - p)
      have huV : u ∈ V := proj_mem V (q - p)
      have hwO : w ∈ orthCompl V := proj_mem (orthCompl V) (q - p)
      have huw : u + w = q - p := by simp [u, w, proj_orthCompl_apply]
      refine mem_closure_iff_seq_limit.2 ⟨fun k : ℕ ↦
        p + dilate (1 + 1 / ((k : ℝ) + 1)) u + w, fun k ↦ ?_, ?_⟩
      · let rk : ℝ := 1 + 1 / ((k : ℝ) + 1)
        have hrk_gt : 1 < rk := lt_add_of_pos_right 1 (by positivity)
        have hrk_pos : 0 < rk := zero_lt_one.trans hrk_gt
        have hsub : p + dilate rk u + w - p = dilate rk u + w := by abel
        have hdil_mem : dilate rk u ∈ V := hV.dilate_mem rk huV
        have hprojO : proj (orthCompl V) (dilate rk u + w) = w := by
          rw [map_add, proj_eq_zero_iff.2 (by rwa [orthCompl_orthCompl]), zero_add,
            proj_eq_self_iff.2 hwO]
        have hprojV : proj V (dilate rk u + w) = dilate rk u := by
          rw [map_add, proj_eq_self_iff.2 hdil_mem, proj_eq_zero_iff.2 hwO, add_zero]
        have hnorm_gt : (q - p).homNorm < (dilate rk u + w).homNorm := by
          rw [← Real.sqrt_sq (homNorm_nonneg (q - p)),
            ← Real.sqrt_sq (homNorm_nonneg (dilate rk u + w))]
          refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
          rw [homNorm_sq_eq_proj_add_orthCompl hV (q - p),
            homNorm_sq_eq_proj_add_orthCompl hV (dilate rk u + w), hprojV, hprojO,
            homNorm_dilate hrk_pos.le]
          change u.homNorm ^ 2 + w.homNorm ^ 2 < (rk * u.homNorm) ^ 2 + w.homNorm ^ 2
          have hlt_sq : u.homNorm ^ 2 < (rk * u.homNorm) ^ 2 :=
            pow_lt_pow_left₀ (lt_mul_of_one_lt_left hproj_pos hrk_gt) (homNorm_nonneg _) two_ne_zero
          linarith
        rw [mem_parabolicCone, hsub, hprojO]
        exact heq.trans_lt (mul_lt_mul_of_pos_left hnorm_gt hs0)
      · have hrk : Tendsto (fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
          have h1 := tendsto_const_nhds (x := (1 : ℝ)).add tendsto_one_div_add_atTop_nhds_zero_nat
          rwa [add_zero] at h1
        have hdil : Tendsto (fun k : ℕ ↦ dilate (1 + 1 / ((k : ℝ) + 1)) u) atTop (𝓝 u) := by
          have hprod : Tendsto (fun k : ℕ ↦
              ((1 + 1 / ((k : ℝ) + 1)) • u.x, (1 + 1 / ((k : ℝ) + 1)) ^ 2 * u.t))
              atTop (𝓝 (u.x, u.t)) := by
            have hx : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1)) • u.x) atTop (𝓝 u.x) := by
              simpa using hrk.smul (tendsto_const_nhds (x := u.x))
            have ht : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 1)) ^ 2 * u.t) atTop (𝓝 u.t) := by
              simpa using (hrk.pow 2).mul_const u.t
            exact hx.prodMk_nhds ht
          exact (continuous_ofProd.continuousAt.tendsto.comp hprod).congr fun _ ↦ rfl
        have hlim := ((tendsto_const_nhds (x := p)).add hdil).add (tendsto_const_nhds (x := w))
        have htarget : p + u + w = q := by rw [add_assoc, huw, add_sub_cancel]
        rwa [htarget] at hlim

/-- **Cone-complement duality** (`\eqref{M2eq4}`): for $V \in P(n, m)$, $p \in \mathbb{P}^n$, and
$0 < s < 1$, $X(p, V^\perp, \sqrt{1 - s^2}) = \mathbb{P}^n \setminus \overline{X(p, V, s)}$. -/
theorem parabolicCone_orthCompl_eq_compl_closure {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) (p : ParabolicSpace n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    parabolicCone p (orthCompl V) √(1 - s ^ 2) = (closure (parabolicCone p V s))ᶜ := by
  have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
  rw [closure_parabolicCone_eq hV p hs0 hs1]
  ext q
  simp only [mem_parabolicCone, orthCompl_orthCompl, mem_compl_iff, mem_ofPred_eq, not_le]
  have hpyth := homNorm_sq_eq_proj_add_orthCompl hV (q - p)
  constructor
  · intro hlt
    have hqp_pos : 0 < (q - p).homNorm := by
      by_contra hle
      have h0 : (q - p).homNorm = 0 := le_antisymm (not_lt.1 hle) (homNorm_nonneg _)
      rw [h0, mul_zero] at hlt
      exact not_lt_of_ge (homNorm_nonneg _) hlt
    have hsq : (proj V (q - p)).homNorm ^ 2 < (1 - s ^ 2) * (q - p).homNorm ^ 2 := by
      have := pow_lt_pow_left₀ hlt (homNorm_nonneg _) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt h1s] at this
    have hsq2 : (s * (q - p).homNorm) ^ 2 < (proj (orthCompl V) (q - p)).homNorm ^ 2 := by
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (homNorm_nonneg _) hsq2
  · intro hgt
    have hsq : (s * (q - p).homNorm) ^ 2 < (proj (orthCompl V) (q - p)).homNorm ^ 2 :=
      pow_lt_pow_left₀ hgt (mul_nonneg hs0.le (homNorm_nonneg _)) two_ne_zero
    have hsq2 : (proj V (q - p)).homNorm ^ 2 < (√(1 - s ^ 2) * (q - p).homNorm) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1s]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Real.sqrt_nonneg _) (homNorm_nonneg _)) hsq2

/-- **Cone characterization of Lipschitz graphs, part (1)** (`\label{conegraph}`): if $G$ is an
$(m, L)$-Lipschitz graph over $V \in P(n, m)$, $p \in G$, and $L < s$, then
$(G \setminus \{p\}) \setminus X(p, V, s) = \emptyset$. -/
theorem parabolicGraph_diff_singleton_subset_parabolicCone {V : Submodule ℝ (ParabolicSpace n)}
    {L s : ℝ} {G : Set (ParabolicSpace n)} (hG : IsLipschitzGraphOver n m L V G)
    {p : ParabolicSpace n} (hp : p ∈ G) (hLs : L < s) :
    (G \ {p}) \ parabolicCone p V s = ∅ := by
  obtain ⟨hL, hV, A, g, hg, rfl⟩ := hG
  rcases hp with ⟨x, hxA, rfl⟩
  rw [sdiff_eq_empty]
  rintro _ ⟨⟨y, hyA, rfl⟩, hne⟩
  have hxy_ne : y ≠ x := fun h ↦ hne (by simp [h])
  have hp_proj := hg.proj_graphMap hxA
  have hq_proj := hg.proj_graphMap hyA
  have hdiff_O : proj (orthCompl V) (graphMap g y - graphMap g x) = g y - g x := by
    rw [map_sub, hq_proj.2, hp_proj.2]
  have hdiff_V : proj V (graphMap g y - graphMap g x) = y - x := by
    rw [map_sub, hq_proj.1, hp_proj.1]
  have hyx_le : (y - x).homNorm ≤ (graphMap g y - graphMap g x).homNorm := by
    rw [← hdiff_V]
    simpa [dist_eq] using (lipschitzWith_proj hV).dist_le_mul (graphMap g y) (graphMap g x)
  have hqp_pos : 0 < (graphMap g y - graphMap g x).homNorm :=
    lt_of_lt_of_le (homNorm_pos.2 (sub_ne_zero.2 hxy_ne)) hyx_le
  rw [mem_parabolicCone]
  calc (proj (orthCompl V) (graphMap g y - graphMap g x)).homNorm
      = dist (g y) (g x) := by rw [hdiff_O, dist_eq]
    _ ≤ L * dist y x := hg.2.2 y hyA x hxA
    _ = L * (y - x).homNorm := by rw [dist_eq]
    _ ≤ L * (graphMap g y - graphMap g x).homNorm := mul_le_mul_of_nonneg_left hyx_le hL.le
    _ < s * (graphMap g y - graphMap g x).homNorm := mul_lt_mul_of_pos_right hLs hqp_pos

/-- **Cone characterization of Lipschitz graphs, part (2)** (`\label{conegraph}`): if
$V \in P(n, m)$, $0 < s < 1$, and $(G \setminus \{p\}) \setminus X(p, V, s) = \emptyset$ for all
$p \in G$, then $G$ is an $(m, s / \sqrt{1 - s^2})$-Lipschitz graph over $V$. -/
theorem isLipschitzGraphOver_of_subset_parabolicCone {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {G : Set (ParabolicSpace n)} (hcone : ∀ p ∈ G, (G \ {p}) \ parabolicCone p V s = ∅) :
    IsLipschitzGraphOver n m (s / √(1 - s ^ 2)) V G := by
  have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith
  have hsqrt_pos : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 h1s_pos
  refine ⟨div_pos hs0 hsqrt_pos, hV, ?_⟩
  classical
  let invV : ParabolicSpace n → ParabolicSpace n :=
    fun x ↦ if hx : ∃ p ∈ G, proj V p = x then hx.choose else 0
  let g : ParabolicSpace n → ParabolicSpace n := fun x ↦ proj (orthCompl V) (invV x)
  have hcone_mem : ∀ {p q : ParabolicSpace n}, p ∈ G → q ∈ G → q ≠ p →
      q ∈ parabolicCone p V s := fun {p q} hp hq hqp ↦ by
    by_contra hnot
    have hmem : q ∈ (G \ {p}) \ parabolicCone p V s := ⟨⟨hq, hqp⟩, hnot⟩
    rw [hcone p hp] at hmem
    exact hmem
  have hproj_lb : ∀ {p q : ParabolicSpace n}, p ∈ G → q ∈ G →
      √(1 - s ^ 2) * (q - p).homNorm ≤ (proj V (q - p)).homNorm := fun {p q} hp hq ↦ by
    by_cases hqp : q = p
    · simp [hqp]
    · have hlt := (mem_parabolicCone.1 (hcone_mem hp hq hqp))
      have hpyth := homNorm_sq_eq_proj_add_orthCompl hV (q - p)
      have hsq1 : (proj (orthCompl V) (q - p)).homNorm ^ 2 < s ^ 2 * (q - p).homNorm ^ 2 := by
        have := pow_lt_pow_left₀ hlt (homNorm_nonneg _) two_ne_zero
        rwa [mul_pow] at this
      have hsq2 : (√(1 - s ^ 2) * (q - p).homNorm) ^ 2 ≤ (proj V (q - p)).homNorm ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1s_pos.le]; linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (homNorm_nonneg _) hsq2
  have hinj : InjOn (proj V) G := fun p hp q hq heq ↦ by
    have hlb := hproj_lb hp hq
    rw [map_sub, heq, sub_self, homNorm_zero] at hlb
    have h0 : (q - p).homNorm = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right hlb hsqrt_pos) (homNorm_nonneg _)
    exact (sub_eq_zero.1 (homNorm_eq_zero.1 h0)).symm
  have hinv_spec : ∀ p ∈ G, invV (proj V p) = p := fun p hp ↦ by
    have hex : ∃ q ∈ G, proj V q = proj V p := ⟨p, hp, rfl⟩
    have h_eq : invV (proj V p) = hex.choose := by simp [invV, hex]
    exact h_eq.trans (hinj hex.choose_spec.1 hp hex.choose_spec.2)
  refine ⟨proj V '' G, g, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, _, rfl⟩; exact proj_mem V p
  · rintro _ ⟨p, _, rfl⟩; exact proj_mem (orthCompl V) _
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    dsimp only [g]
    rw [hinv_spec p hp, hinv_spec q hq, dist_eq, dist_eq, ← map_sub, ← map_sub]
    by_cases hqp : p = q
    · simp [hqp]
    · have hlt := le_of_lt (mem_parabolicCone.1 (hcone_mem hq hp hqp))
      have hlb := hproj_lb hq hp
      calc (proj (orthCompl V) (p - q)).homNorm
          ≤ s * (p - q).homNorm := hlt
        _ = (s / √(1 - s ^ 2)) * (√(1 - s ^ 2) * (p - q).homNorm) := by
            field_simp [hsqrt_pos.ne']
        _ ≤ (s / √(1 - s ^ 2)) * (proj V (p - q)).homNorm :=
            mul_le_mul_of_nonneg_left hlb (div_nonneg hs0.le hsqrt_pos.le)
  · ext p; simp only [mem_parabolicGraph, mem_image]
    constructor
    · intro hp
      refine ⟨proj V p, ⟨p, hp, rfl⟩, ?_⟩
      dsimp only [g]
      rw [hinv_spec p hp, proj_orthCompl_apply, add_sub_cancel]
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      dsimp only [g]
      rwa [hinv_spec q hq, proj_orthCompl_apply, add_sub_cancel]

/-- Orthogonal-cone reformulation of Lemma 3.5(2) (`main.tex` line 308): if $0 < t < 1$ and
$(G \setminus \{p\}) \cap \overline{X(p, V^\perp, t)} = \emptyset$ for all $p \in G$, then $G$ is
an $(m, \sqrt{1 - t^2} / t)$-Lipschitz graph over $V$. -/
theorem isLipschitzGraphOver_of_disjoint_closure_orthCompl {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {G : Set (ParabolicSpace n)}
    (hdisj : ∀ p ∈ G, (G \ {p}) ∩ closure (parabolicCone p (orthCompl V) t) = ∅) :
    IsLipschitzGraphOver n m (√(1 - t ^ 2) / t) V G := by
  let s : ℝ := √(1 - t ^ 2)
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hs0 : 0 < s := Real.sqrt_pos.2 h1t
  have hs1 : s < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt h1t.le (by nlinarith)
  have hsqrt_s : √(1 - s ^ 2) = t := by
    dsimp [s]; rw [Real.sq_sqrt h1t.le, sub_sub_cancel, Real.sqrt_sq ht0.le]
  have hratio : √(1 - t ^ 2) / t = s / √(1 - s ^ 2) := by rw [hsqrt_s]
  rw [hratio]
  refine isLipschitzGraphOver_of_subset_parabolicCone hV hs0 hs1 fun p hp ↦ ?_
  have hcone_eq : parabolicCone p V s = (closure (parabolicCone p (orthCompl V) t))ᶜ := by
    have h := parabolicCone_orthCompl_eq_compl_closure hV.orthCompl p ht0 ht1
    rwa [orthCompl_orthCompl] at h
  rw [hcone_eq, Set.sdiff_compl]
  exact hdisj p hp

/-- The truncated parabolic cone $X(p, r, V, s) = X(p, V, s) \cap B(p, r)$. -/
noncomputable def parabolicTruncatedCone (p : ParabolicSpace n) (r : ℝ)
    (V : Submodule ℝ (ParabolicSpace n)) (s : ℝ) : Set (ParabolicSpace n) :=
  parabolicCone p V s ∩ closedBall p r

theorem parabolicTruncatedCone_def (p : ParabolicSpace n) (r : ℝ)
    (V : Submodule ℝ (ParabolicSpace n)) (s : ℝ) :
    parabolicTruncatedCone p r V s = parabolicCone p V s ∩ closedBall p r := by rfl

@[simp, grind =] theorem mem_parabolicTruncatedCone {p q : ParabolicSpace n} {r : ℝ}
    {V : Submodule ℝ (ParabolicSpace n)} {s : ℝ} :
    q ∈ parabolicTruncatedCone p r V s ↔ q ∈ parabolicCone p V s ∧ q ∈ closedBall p r := by rfl

/-- A homogeneous plane $V \in P(n, m)$ is an *approximate tangent $m$-plane* of
$E \subseteq \mathbb{P}^n$ at $a \in \mathbb{P}^n$ (Definition 4.1 `\label{m-apprtan}`) if for
every $s > 0$,
$\lim_{r \to 0^+} r^{-m} \mathcal{H}^m((E \cap B(a, r)) \setminus X(a, V, s)) = 0$. -/
def IsParabolicApproxTangentPlaneAt (n m : ℕ) (E : Set (ParabolicSpace n)) (a : ParabolicSpace n)
    (V : Submodule ℝ (ParabolicSpace n)) : Prop :=
  IsHomogeneousPlane n m V ∧ ∀ s : ℝ, 0 < s →
    Tendsto (fun r : ℝ ↦
      μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m)
      (𝓝[>] 0) (𝓝 0)

theorem isParabolicApproxTangentPlaneAt_def (n m : ℕ) (E : Set (ParabolicSpace n))
    (a : ParabolicSpace n) (V : Submodule ℝ (ParabolicSpace n)) :
    IsParabolicApproxTangentPlaneAt n m E a V =
      (IsHomogeneousPlane n m V ∧ ∀ s : ℝ, 0 < s →
        Tendsto (fun r : ℝ ↦
          μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m)
          (𝓝[>] 0) (𝓝 0)) := by rfl

@[simp, grind =] theorem isParabolicApproxTangentPlaneAt_iff {E : Set (ParabolicSpace n)}
    {a : ParabolicSpace n} {V : Submodule ℝ (ParabolicSpace n)} :
    IsParabolicApproxTangentPlaneAt n m E a V ↔
      IsHomogeneousPlane n m V ∧ ∀ s : ℝ, 0 < s →
        Tendsto (fun r : ℝ ↦
          μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m)
          (𝓝[>] 0) (𝓝 0) := by rfl

/-- Predicate asserting that $E$ admits an approximate tangent $m$-plane at $a$. -/
def HasParabolicApproxTangentPlaneAt (n m : ℕ) (E : Set (ParabolicSpace n))
    (a : ParabolicSpace n) : Prop :=
  ∃ V : Submodule ℝ (ParabolicSpace n), IsParabolicApproxTangentPlaneAt n m E a V

theorem hasParabolicApproxTangentPlaneAt_def (n m : ℕ) (E : Set (ParabolicSpace n))
    (a : ParabolicSpace n) :
    HasParabolicApproxTangentPlaneAt n m E a =
      ∃ V : Submodule ℝ (ParabolicSpace n), IsParabolicApproxTangentPlaneAt n m E a V := by rfl

@[simp, grind =] theorem hasParabolicApproxTangentPlaneAt_iff {E : Set (ParabolicSpace n)}
    {a : ParabolicSpace n} :
    HasParabolicApproxTangentPlaneAt n m E a ↔
      ∃ V : Submodule ℝ (ParabolicSpace n), IsParabolicApproxTangentPlaneAt n m E a V := by rfl

/-- Predicate asserting that $E$ admits a horizontal approximate tangent $m$-plane at $a$. -/
def HasHorizontalApproxTangentPlaneAt (n m : ℕ) (E : Set (ParabolicSpace n))
    (a : ParabolicSpace n) : Prop :=
  ∃ V : Submodule ℝ (ParabolicSpace n),
    IsHorizontalPlane n m V ∧ IsParabolicApproxTangentPlaneAt n m E a V

theorem hasHorizontalApproxTangentPlaneAt_def (n m : ℕ) (E : Set (ParabolicSpace n))
    (a : ParabolicSpace n) :
    HasHorizontalApproxTangentPlaneAt n m E a =
      ∃ V : Submodule ℝ (ParabolicSpace n),
        IsHorizontalPlane n m V ∧ IsParabolicApproxTangentPlaneAt n m E a V := by rfl

@[simp, grind =] theorem hasHorizontalApproxTangentPlaneAt_iff {E : Set (ParabolicSpace n)}
    {a : ParabolicSpace n} :
    HasHorizontalApproxTangentPlaneAt n m E a ↔
      ∃ V : Submodule ℝ (ParabolicSpace n),
        IsHorizontalPlane n m V ∧ IsParabolicApproxTangentPlaneAt n m E a V := by rfl

/-- Predicate asserting that $E$ admits a vertical approximate tangent $m$-plane at $a$. -/
def HasVerticalApproxTangentPlaneAt (n m : ℕ) (E : Set (ParabolicSpace n))
    (a : ParabolicSpace n) : Prop :=
  ∃ V : Submodule ℝ (ParabolicSpace n),
    IsVerticalPlane n m V ∧ IsParabolicApproxTangentPlaneAt n m E a V

theorem hasVerticalApproxTangentPlaneAt_def (n m : ℕ) (E : Set (ParabolicSpace n))
    (a : ParabolicSpace n) :
    HasVerticalApproxTangentPlaneAt n m E a =
      ∃ V : Submodule ℝ (ParabolicSpace n),
        IsVerticalPlane n m V ∧ IsParabolicApproxTangentPlaneAt n m E a V := by rfl

@[simp, grind =] theorem hasVerticalApproxTangentPlaneAt_iff {E : Set (ParabolicSpace n)}
    {a : ParabolicSpace n} :
    HasVerticalApproxTangentPlaneAt n m E a ↔
      ∃ V : Submodule ℝ (ParabolicSpace n),
        IsVerticalPlane n m V ∧ IsParabolicApproxTangentPlaneAt n m E a V := by rfl

end ConesAndTangents

/-! ### 3. Parabolic Differentiability, $C^1$ Graphs, and Rectifiability -/

section DifferentiabilityAndRectifiability
variable {n m : ℕ}

/-- Extension of a continuous linear map $L : V \cap H \to V^\perp \cap H$ (`spatialSubmodule V
→L[ℝ] spatialSubmodule (orthCompl V)`) to a homogeneous linear map $\Lambda : \mathbb{P}^n \to
\mathbb{P}^n$ via $(x, t) \mapsto (L(P_{V \cap H}(x)), 0)$. -/
noncomputable def evalParabolicDiff (V : Submodule ℝ (ParabolicSpace n))
    (L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) :
    ParabolicSpace n →ₗ[ℝ] ParabolicSpace n :=
  liftSpatialCLM ((spatialSubmodule (orthCompl V)).subtypeL ∘L L ∘L
    (spatialSubmodule V).orthogonalProjectionOnto)

theorem evalParabolicDiff_def (V : Submodule ℝ (ParabolicSpace n))
    (L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) :
    evalParabolicDiff V L =
      liftSpatialCLM ((spatialSubmodule (orthCompl V)).subtypeL ∘L L ∘L
        (spatialSubmodule V).orthogonalProjectionOnto) := by rfl

@[simp] theorem evalParabolicDiff_t (V : Submodule ℝ (ParabolicSpace n))
    (L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) (p : ParabolicSpace n) :
    (evalParabolicDiff V L p).t = 0 := by rfl

@[simp] theorem evalParabolicDiff_x (V : Submodule ℝ (ParabolicSpace n))
    (L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) (p : ParabolicSpace n) :
    (evalParabolicDiff V L p).x =
      ((L ((spatialSubmodule V).orthogonalProjectionOnto p.x)) :
        EuclideanSpace ℝ (Fin n)) := by rfl

/-- Every value of `evalParabolicDiff V L` lies in `orthCompl V`. -/
theorem evalParabolicDiff_mem_orthCompl (V : Submodule ℝ (ParabolicSpace n))
    (L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) (p : ParabolicSpace n) :
    evalParabolicDiff V L p ∈ orthCompl V := by
  have hx := (L ((spatialSubmodule V).orthogonalProjectionOnto p.x)).2
  rw [mem_spatialSubmodule] at hx
  convert hx; ext <;> simp

/-- Every value of `evalParabolicDiff V L` lies in `horizontalHyperplane n`. -/
theorem evalParabolicDiff_mem_horizontalHyperplane (V : Submodule ℝ (ParabolicSpace n))
    (L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) (p : ParabolicSpace n) :
    evalParabolicDiff V L p ∈ horizontalHyperplane n := by
  simp [mem_horizontalHyperplane]

/-- `evalParabolicDiff V L` commutes with all parabolic dilations $\delta_r$. -/
theorem evalParabolicDiff_dilate (V : Submodule ℝ (ParabolicSpace n))
    (L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) (r : ℝ)
    (p : ParabolicSpace n) :
    evalParabolicDiff V L (dilate r p) = dilate r (evalParabolicDiff V L p) := by
  ext <;> simp [map_smul]

/-- Pointwise norm bound `‖evalParabolicDiff V L p‖ ≤ ‖L‖ * ‖p‖` in the parabolic gauge. -/
theorem homNorm_evalParabolicDiff_le (V : Submodule ℝ (ParabolicSpace n))
    (L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) (p : ParabolicSpace n) :
    (evalParabolicDiff V L p).homNorm ≤ ‖L‖ * p.homNorm := by
  rw [homNorm_def, evalParabolicDiff_t, abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _),
    evalParabolicDiff_x]
  have hproj_le : ‖(spatialSubmodule V).orthogonalProjectionOnto p.x‖ ≤ ‖p.x‖ :=
    ((spatialSubmodule V).orthogonalProjectionOnto.le_opNorm p.x).trans
      (mul_le_of_le_one_left (norm_nonneg _) (spatialSubmodule V).orthogonalProjectionOnto_norm_le)
  calc ‖((L ((spatialSubmodule V).orthogonalProjectionOnto p.x)) : EuclideanSpace ℝ (Fin n))‖
      = ‖L ((spatialSubmodule V).orthogonalProjectionOnto p.x)‖ := rfl
    _ ≤ ‖L‖ * ‖(spatialSubmodule V).orthogonalProjectionOnto p.x‖ := L.le_opNorm _
    _ ≤ ‖L‖ * ‖p.x‖ := mul_le_mul_of_nonneg_left hproj_le (norm_nonneg L)
    _ ≤ ‖L‖ * p.homNorm := mul_le_mul_of_nonneg_left (norm_x_le_homNorm p) (norm_nonneg L)

/-- Pointwise difference bound in the operator $L$. -/
theorem homNorm_evalParabolicDiff_sub_le (V : Submodule ℝ (ParabolicSpace n))
    (L₁ L₂ : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) (p : ParabolicSpace n) :
    (evalParabolicDiff V L₁ p - evalParabolicDiff V L₂ p).homNorm ≤ ‖L₁ - L₂‖ * p.homNorm := by
  have heq : evalParabolicDiff V L₁ p - evalParabolicDiff V L₂ p =
      evalParabolicDiff V (L₁ - L₂) p := by ext <;> simp
  rw [heq]; exact homNorm_evalParabolicDiff_le V (L₁ - L₂) p

/-- A map $g : \mathbb{P}^n \to \mathbb{P}^n$ has *parabolic derivative* $L$ within
$A \subseteq V$ at $p \in A$ (Definition 5.1 `\label{paradiff}`) if
$\lim_{q \to p,\, q \in A \setminus \{p\}} \|g(q) - g(p) - \Lambda(q - p)\| / \|q - p\| = 0$. -/
def HasParabolicDerivWithinAt (V : Submodule ℝ (ParabolicSpace n))
    (g : ParabolicSpace n → ParabolicSpace n) (A : Set (ParabolicSpace n))
    (L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) (p : ParabolicSpace n) : Prop :=
  Tendsto (fun q : ParabolicSpace n ↦
    (g q - g p - evalParabolicDiff V L (q - p)).homNorm / (q - p).homNorm) (𝓝[A \ {p}] p) (𝓝 0)

theorem hasParabolicDerivWithinAt_def (V : Submodule ℝ (ParabolicSpace n))
    (g : ParabolicSpace n → ParabolicSpace n) (A : Set (ParabolicSpace n))
    (L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) (p : ParabolicSpace n) :
    HasParabolicDerivWithinAt V g A L p =
      Tendsto (fun q : ParabolicSpace n ↦
        (g q - g p - evalParabolicDiff V L (q - p)).homNorm / (q - p).homNorm)
        (𝓝[A \ {p}] p) (𝓝 0) := by rfl

@[simp, grind =] theorem hasParabolicDerivWithinAt_iff {V : Submodule ℝ (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} {A : Set (ParabolicSpace n)}
    {L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)} {p : ParabolicSpace n} :
    HasParabolicDerivWithinAt V g A L p ↔
      Tendsto (fun q : ParabolicSpace n ↦
        (g q - g p - evalParabolicDiff V L (q - p)).homNorm / (q - p).homNorm)
        (𝓝[A \ {p}] p) (𝓝 0) := by rfl

/-- A map $g$ is *parabolically differentiable* within $A \subseteq V$ at $p$ if it admits a
parabolic derivative $L : V \cap H \to V^\perp \cap H$ within $A$ at $p$. -/
def ParabolicDifferentiableWithinAt (V : Submodule ℝ (ParabolicSpace n))
    (g : ParabolicSpace n → ParabolicSpace n) (A : Set (ParabolicSpace n))
    (p : ParabolicSpace n) : Prop :=
  ∃ L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V),
    HasParabolicDerivWithinAt V g A L p

theorem parabolicDifferentiableWithinAt_def (V : Submodule ℝ (ParabolicSpace n))
    (g : ParabolicSpace n → ParabolicSpace n) (A : Set (ParabolicSpace n))
    (p : ParabolicSpace n) :
    ParabolicDifferentiableWithinAt V g A p =
      ∃ L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V),
        HasParabolicDerivWithinAt V g A L p := by rfl

@[simp, grind =] theorem parabolicDifferentiableWithinAt_iff {V : Submodule ℝ (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} {A : Set (ParabolicSpace n)}
    {p : ParabolicSpace n} :
    ParabolicDifferentiableWithinAt V g A p ↔
      ∃ L : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V),
        HasParabolicDerivWithinAt V g A L p := by rfl

/-- Predicate asserting that $(A, g)$ represents a continuously parabolically differentiable
($C^1$) graph function over $V \le \mathbb{P}^n$ (Definition 5.1 `\label{paradiff}`). -/
def IsParabolicC1GraphFun (V : Submodule ℝ (ParabolicSpace n)) (A : Set (ParabolicSpace n))
    (g : ParabolicSpace n → ParabolicSpace n) : Prop :=
  A ⊆ (V : Set (ParabolicSpace n)) ∧ (∀ p ∈ A, g p ∈ orthCompl V) ∧
    ∃ Λ : ParabolicSpace n → (spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)),
      ContinuousOn Λ A ∧ ∀ p ∈ A, HasParabolicDerivWithinAt V g A (Λ p) p

theorem isParabolicC1GraphFun_def (V : Submodule ℝ (ParabolicSpace n))
    (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n) :
    IsParabolicC1GraphFun V A g =
      (A ⊆ (V : Set (ParabolicSpace n)) ∧ (∀ p ∈ A, g p ∈ orthCompl V) ∧
        ∃ Λ : ParabolicSpace n → (spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)),
          ContinuousOn Λ A ∧ ∀ p ∈ A, HasParabolicDerivWithinAt V g A (Λ p) p) := by rfl

@[simp, grind =] theorem isParabolicC1GraphFun_iff {V : Submodule ℝ (ParabolicSpace n)}
    {A : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n} :
    IsParabolicC1GraphFun V A g ↔
      A ⊆ (V : Set (ParabolicSpace n)) ∧ (∀ p ∈ A, g p ∈ orthCompl V) ∧
        ∃ Λ : ParabolicSpace n → (spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)),
          ContinuousOn Λ A ∧ ∀ p ∈ A, HasParabolicDerivWithinAt V g A (Λ p) p := by rfl

/-- A set $G \subseteq \mathbb{P}^n$ is an *$m\text{-}C^1$ graph over $V$* (Definition 5.1
`\label{paradiff}`) if $V \in P(n, m)$ and $G = G_g$ for some continuously parabolically
differentiable map $g : A \to V^\perp$. -/
def IsParabolicC1GraphOver (n m : ℕ) (V : Submodule ℝ (ParabolicSpace n))
    (G : Set (ParabolicSpace n)) : Prop :=
  IsHomogeneousPlane n m V ∧
    ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
      IsParabolicC1GraphFun V A g ∧ G = parabolicGraph A g

theorem isParabolicC1GraphOver_def (n m : ℕ) (V : Submodule ℝ (ParabolicSpace n))
    (G : Set (ParabolicSpace n)) :
    IsParabolicC1GraphOver n m V G =
      (IsHomogeneousPlane n m V ∧
        ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
          IsParabolicC1GraphFun V A g ∧ G = parabolicGraph A g) := by rfl

@[simp, grind =] theorem isParabolicC1GraphOver_iff {V : Submodule ℝ (ParabolicSpace n)}
    {G : Set (ParabolicSpace n)} :
    IsParabolicC1GraphOver n m V G ↔
      IsHomogeneousPlane n m V ∧
        ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
          IsParabolicC1GraphFun V A g ∧ G = parabolicGraph A g := by rfl

/-- A set $G \subseteq \mathbb{P}^n$ is an *$m\text{-}C^1$ graph* if it is an $m\text{-}C^1$ graph
over some $V \in P(n, m)$. -/
def IsParabolicC1Graph (n m : ℕ) (G : Set (ParabolicSpace n)) : Prop :=
  ∃ V : Submodule ℝ (ParabolicSpace n), IsParabolicC1GraphOver n m V G

theorem isParabolicC1Graph_def (n m : ℕ) (G : Set (ParabolicSpace n)) :
    IsParabolicC1Graph n m G =
      ∃ V : Submodule ℝ (ParabolicSpace n), IsParabolicC1GraphOver n m V G := by rfl

@[simp, grind =] theorem isParabolicC1Graph_iff {G : Set (ParabolicSpace n)} :
    IsParabolicC1Graph n m G ↔
      ∃ V : Submodule ℝ (ParabolicSpace n), IsParabolicC1GraphOver n m V G := by rfl

/-- A set $G \subseteq \mathbb{P}^n$ is a *horizontal $m\text{-}C^1$ graph* if it is an
$m\text{-}C^1$ graph over some $V \in H(n, m)$. -/
def IsHorizontalParabolicC1Graph (n m : ℕ) (G : Set (ParabolicSpace n)) : Prop :=
  ∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V ∧
    ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
      IsParabolicC1GraphFun V A g ∧ G = parabolicGraph A g

theorem isHorizontalParabolicC1Graph_def (n m : ℕ) (G : Set (ParabolicSpace n)) :
    IsHorizontalParabolicC1Graph n m G =
      (∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V ∧
        ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
          IsParabolicC1GraphFun V A g ∧ G = parabolicGraph A g) := by rfl

@[simp, grind =] theorem isHorizontalParabolicC1Graph_iff {G : Set (ParabolicSpace n)} :
    IsHorizontalParabolicC1Graph n m G ↔
      ∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V ∧
        ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
          IsParabolicC1GraphFun V A g ∧ G = parabolicGraph A g := by rfl

/-- A set $G \subseteq \mathbb{P}^n$ is a *vertical $m\text{-}C^1$ graph* if it is an
$m\text{-}C^1$ graph over some $V \in V(n, m)$. -/
def IsVerticalParabolicC1Graph (n m : ℕ) (G : Set (ParabolicSpace n)) : Prop :=
  ∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V ∧
    ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
      IsParabolicC1GraphFun V A g ∧ G = parabolicGraph A g

theorem isVerticalParabolicC1Graph_def (n m : ℕ) (G : Set (ParabolicSpace n)) :
    IsVerticalParabolicC1Graph n m G =
      (∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V ∧
        ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
          IsParabolicC1GraphFun V A g ∧ G = parabolicGraph A g) := by rfl

@[simp, grind =] theorem isVerticalParabolicC1Graph_iff {G : Set (ParabolicSpace n)} :
    IsVerticalParabolicC1Graph n m G ↔
      ∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V ∧
        ∃ (A : Set (ParabolicSpace n)) (g : ParabolicSpace n → ParabolicSpace n),
          IsParabolicC1GraphFun V A g ∧ G = parabolicGraph A g := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *$(m, L)$-rectifiable* (Definition 3.7 `\label{m,L-rect}`)
if $0 < L$ and $\mathcal{H}^m$-almost all of $E$ is covered by countably many $(m, L)$-Lipschitz
graphs. -/
def IsParabolicLipRectifiableWith (n m : ℕ) (L : ℝ) (E : Set (ParabolicSpace n)) : Prop :=
  0 < L ∧ ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
    (∀ G ∈ S, IsLipschitzGraphWith n m L G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0

theorem isParabolicLipRectifiableWith_def (n m : ℕ) (L : ℝ) (E : Set (ParabolicSpace n)) :
    IsParabolicLipRectifiableWith n m L E =
      (0 < L ∧ ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, IsLipschitzGraphWith n m L G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0) := by rfl

@[simp, grind =] theorem isParabolicLipRectifiableWith_iff {L : ℝ} {E : Set (ParabolicSpace n)} :
    IsParabolicLipRectifiableWith n m L E ↔
      0 < L ∧ ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, IsLipschitzGraphWith n m L G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *purely $(m, L)$-unrectifiable* (Definition 3.7
`\label{m,L-rect}`) if $\mathcal{H}^m(E \cap F) = 0$ for every $(m, L)$-rectifiable set $F$. -/
def IsPurelyParabolicLipUnrectifiableWith (n m : ℕ) (L : ℝ) (E : Set (ParabolicSpace n)) : Prop :=
  ∀ F : Set (ParabolicSpace n), IsParabolicLipRectifiableWith n m L F → μH[(m : ℝ)] (E ∩ F) = 0

theorem isPurelyParabolicLipUnrectifiableWith_def (n m : ℕ) (L : ℝ)
    (E : Set (ParabolicSpace n)) :
    IsPurelyParabolicLipUnrectifiableWith n m L E =
      (∀ F : Set (ParabolicSpace n),
        IsParabolicLipRectifiableWith n m L F → μH[(m : ℝ)] (E ∩ F) = 0) := by rfl

@[simp, grind =] theorem isPurelyParabolicLipUnrectifiableWith_iff {L : ℝ}
    {E : Set (ParabolicSpace n)} :
    IsPurelyParabolicLipUnrectifiableWith n m L E ↔
      ∀ F : Set (ParabolicSpace n),
        IsParabolicLipRectifiableWith n m L F → μH[(m : ℝ)] (E ∩ F) = 0 := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *LG $m$-rectifiable* (Definition 3.6 `\label{m-rect}`) if
for every $0 < L < \infty$, $\mathcal{H}^m$-almost all of $E$ is covered by countably many
$(m, L)$-Lipschitz graphs. -/
def IsLGRectifiable (n m : ℕ) (E : Set (ParabolicSpace n)) : Prop :=
  ∀ L : ℝ, 0 < L → IsParabolicLipRectifiableWith n m L E

theorem isLGRectifiable_def (n m : ℕ) (E : Set (ParabolicSpace n)) :
    IsLGRectifiable n m E = ∀ L : ℝ, 0 < L → IsParabolicLipRectifiableWith n m L E := by rfl

@[simp, grind =] theorem isLGRectifiable_iff {E : Set (ParabolicSpace n)} :
    IsLGRectifiable n m E ↔ ∀ L : ℝ, 0 < L → IsParabolicLipRectifiableWith n m L E := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *purely LG $m$-unrectifiable* (Definition 3.6
`\label{m-rect}`) if $\mathcal{H}^m(E \cap F) = 0$ for every LG $m$-rectifiable set $F$. -/
def IsPurelyLGUnrectifiable (n m : ℕ) (E : Set (ParabolicSpace n)) : Prop :=
  ∀ F : Set (ParabolicSpace n), IsLGRectifiable n m F → μH[(m : ℝ)] (E ∩ F) = 0

theorem isPurelyLGUnrectifiable_def (n m : ℕ) (E : Set (ParabolicSpace n)) :
    IsPurelyLGUnrectifiable n m E =
      (∀ F : Set (ParabolicSpace n), IsLGRectifiable n m F → μH[(m : ℝ)] (E ∩ F) = 0) := by rfl

@[simp, grind =] theorem isPurelyLGUnrectifiable_iff {E : Set (ParabolicSpace n)} :
    IsPurelyLGUnrectifiable n m E ↔
      ∀ F : Set (ParabolicSpace n), IsLGRectifiable n m F → μH[(m : ℝ)] (E ∩ F) = 0 := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *horizontally LG $m$-rectifiable* (Definition 4.10
`\label{horrect}`) if for every $0 < L < \infty$, $\mathcal{H}^m$-almost all of $E$ is covered by
countably many horizontal $(m, L)$-Lipschitz graphs. -/
def IsHorizontallyLGRectifiable (n m : ℕ) (E : Set (ParabolicSpace n)) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
    (∀ G ∈ S, IsHorizontalLipschitzGraphWith n m L G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0

theorem isHorizontallyLGRectifiable_def (n m : ℕ) (E : Set (ParabolicSpace n)) :
    IsHorizontallyLGRectifiable n m E =
      (∀ L : ℝ, 0 < L → ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, IsHorizontalLipschitzGraphWith n m L G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0) := by rfl

@[simp, grind =] theorem isHorizontallyLGRectifiable_iff {E : Set (ParabolicSpace n)} :
    IsHorizontallyLGRectifiable n m E ↔
      ∀ L : ℝ, 0 < L → ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, IsHorizontalLipschitzGraphWith n m L G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *vertically LG $m$-rectifiable* (Definition 4.10
`\label{horrect}`) if for every $0 < L < \infty$, $\mathcal{H}^m$-almost all of $E$ is covered by
countably many vertical $(m, L)$-Lipschitz graphs. -/
def IsVerticallyLGRectifiable (n m : ℕ) (E : Set (ParabolicSpace n)) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
    (∀ G ∈ S, IsVerticalLipschitzGraphWith n m L G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0

theorem isVerticallyLGRectifiable_def (n m : ℕ) (E : Set (ParabolicSpace n)) :
    IsVerticallyLGRectifiable n m E =
      (∀ L : ℝ, 0 < L → ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, IsVerticalLipschitzGraphWith n m L G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0) := by rfl

@[simp, grind =] theorem isVerticallyLGRectifiable_iff {E : Set (ParabolicSpace n)} :
    IsVerticallyLGRectifiable n m E ↔
      ∀ L : ℝ, 0 < L → ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, IsVerticalLipschitzGraphWith n m L G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *$C^1G$ $m$-rectifiable* (Definition 5.3
`\label{Crectdf}`) if $\mathcal{H}^m$-almost all of $E$ is covered by countably many
$m\text{-}C^1$ graphs. -/
def IsC1GRectifiable (n m : ℕ) (E : Set (ParabolicSpace n)) : Prop :=
  ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
    (∀ G ∈ S, IsParabolicC1Graph n m G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0

theorem isC1GRectifiable_def (n m : ℕ) (E : Set (ParabolicSpace n)) :
    IsC1GRectifiable n m E =
      (∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, IsParabolicC1Graph n m G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0) := by rfl

@[simp, grind =] theorem isC1GRectifiable_iff {E : Set (ParabolicSpace n)} :
    IsC1GRectifiable n m E ↔
      ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, IsParabolicC1Graph n m G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *horizontally $C^1G$ $m$-rectifiable* (Definition 4.10
`\label{horrect}`) if $\mathcal{H}^m$-almost all of $E$ is covered by countably many horizontal
$m\text{-}C^1$ graphs. -/
def IsHorizontallyC1GRectifiable (n m : ℕ) (E : Set (ParabolicSpace n)) : Prop :=
  ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
    (∀ G ∈ S, IsHorizontalParabolicC1Graph n m G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0

theorem isHorizontallyC1GRectifiable_def (n m : ℕ) (E : Set (ParabolicSpace n)) :
    IsHorizontallyC1GRectifiable n m E =
      (∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, IsHorizontalParabolicC1Graph n m G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0) := by rfl

@[simp, grind =] theorem isHorizontallyC1GRectifiable_iff {E : Set (ParabolicSpace n)} :
    IsHorizontallyC1GRectifiable n m E ↔
      ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, IsHorizontalParabolicC1Graph n m G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *vertically $C^1G$ $m$-rectifiable* (Definition 4.10
`\label{horrect}`) if $\mathcal{H}^m$-almost all of $E$ is covered by countably many vertical
$m\text{-}C^1$ graphs. -/
def IsVerticallyC1GRectifiable (n m : ℕ) (E : Set (ParabolicSpace n)) : Prop :=
  ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
    (∀ G ∈ S, IsVerticalParabolicC1Graph n m G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0

theorem isVerticallyC1GRectifiable_def (n m : ℕ) (E : Set (ParabolicSpace n)) :
    IsVerticallyC1GRectifiable n m E =
      (∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, IsVerticalParabolicC1Graph n m G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0) := by rfl

@[simp, grind =] theorem isVerticallyC1GRectifiable_iff {E : Set (ParabolicSpace n)} :
    IsVerticallyC1GRectifiable n m E ↔
      ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, IsVerticalParabolicC1Graph n m G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *parabolic $m$-rectifiable* (Definition 1.2, proved
equivalent to all five conditions of Theorem 1.1 `\label{main}` on $\mathcal{H}^m$-measurable sets
of finite measure). -/
def IsParabolicRectifiable (n m : ℕ) (E : Set (ParabolicSpace n)) : Prop :=
  IsLGRectifiable n m E

theorem isParabolicRectifiable_def (n m : ℕ) (E : Set (ParabolicSpace n)) :
    IsParabolicRectifiable n m E = IsLGRectifiable n m E := by rfl

@[simp, grind =] theorem isParabolicRectifiable_iff {E : Set (ParabolicSpace n)} :
    IsParabolicRectifiable n m E ↔ IsLGRectifiable n m E := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *horizontally parabolic $m$-rectifiable* (Section 4, line
596, proved equivalent to all four conditions of Theorem 4.10 `\label{main1}`). -/
def IsHorizontallyParabolicRectifiable (n m : ℕ) (E : Set (ParabolicSpace n)) : Prop :=
  IsHorizontallyLGRectifiable n m E

theorem isHorizontallyParabolicRectifiable_def (n m : ℕ) (E : Set (ParabolicSpace n)) :
    IsHorizontallyParabolicRectifiable n m E = IsHorizontallyLGRectifiable n m E := by rfl

@[simp, grind =] theorem isHorizontallyParabolicRectifiable_iff {E : Set (ParabolicSpace n)} :
    IsHorizontallyParabolicRectifiable n m E ↔ IsHorizontallyLGRectifiable n m E := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *vertically parabolic $m$-rectifiable* (Section 4, line
596, proved equivalent to all four conditions of Theorem 4.10 `\label{main1}`). -/
def IsVerticallyParabolicRectifiable (n m : ℕ) (E : Set (ParabolicSpace n)) : Prop :=
  IsVerticallyLGRectifiable n m E

theorem isVerticallyParabolicRectifiable_def (n m : ℕ) (E : Set (ParabolicSpace n)) :
    IsVerticallyParabolicRectifiable n m E = IsVerticallyLGRectifiable n m E := by rfl

@[simp, grind =] theorem isVerticallyParabolicRectifiable_iff {E : Set (ParabolicSpace n)} :
    IsVerticallyParabolicRectifiable n m E ↔ IsVerticallyLGRectifiable n m E := by rfl

end DifferentiabilityAndRectifiability

/-! ### 4. Euclidean & Ambrosio–Kirchheim Rectifiability and Regular Vertical Graphs -/

section EuclideanMetricAndRegular
variable {n m : ℕ}

/-- The open Euclidean cone $X_E(a, V, s) = \{p \in \mathbb{P}^n : d_E(p - a, V) < s |p - a|\}$
around a linear subspace $V \le \mathbb{P}^n$ (Section 6 `\label{euclid}`, line 768). -/
noncomputable def euclideanCone (a : ParabolicSpace n) (V : Submodule ℝ (ParabolicSpace n))
    (s : ℝ) : Set (ParabolicSpace n) :=
  {p : ParabolicSpace n |
    Metric.infDist (toEuclidean (p - a))
      (toEuclideanSubmodule V : Set (ParabolicEuclidean n)) < s * ‖toEuclidean (p - a)‖}

theorem euclideanCone_def (a : ParabolicSpace n) (V : Submodule ℝ (ParabolicSpace n)) (s : ℝ) :
    euclideanCone a V s =
      {p : ParabolicSpace n |
        Metric.infDist (toEuclidean (p - a))
          (toEuclideanSubmodule V : Set (ParabolicEuclidean n)) <
          s * ‖toEuclidean (p - a)‖} := by rfl

@[simp, grind =] theorem mem_euclideanCone {a p : ParabolicSpace n}
    {V : Submodule ℝ (ParabolicSpace n)} {s : ℝ} :
    p ∈ euclideanCone a V s ↔
      Metric.infDist (toEuclidean (p - a))
        (toEuclideanSubmodule V : Set (ParabolicEuclidean n)) < s * ‖toEuclidean (p - a)‖ := by
  rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *Euclidean $m$-rectifiable* (Section 6 `\label{euclid}`,
line 747), expressed via the canonical `TauCeti.CountablyRectifiable` predicate on
`ParabolicEuclidean n`. -/
def IsEuclideanRectifiable (n m : ℕ) (E : Set (ParabolicSpace n)) : Prop :=
  TauCeti.CountablyRectifiable m (toEuclidean '' E)

theorem isEuclideanRectifiable_def (n m : ℕ) (E : Set (ParabolicSpace n)) :
    IsEuclideanRectifiable n m E = TauCeti.CountablyRectifiable m (toEuclidean '' E) := by rfl

@[simp, grind =] theorem isEuclideanRectifiable_iff {E : Set (ParabolicSpace n)} :
    IsEuclideanRectifiable n m E ↔ TauCeti.CountablyRectifiable m (toEuclidean '' E) := by rfl

/-- A linear $m$-dimensional subspace $V \le \mathbb{P}^n$ is a *Euclidean approximate tangent
$m$-plane* of $E \subseteq \mathbb{P}^n$ at $a \in \mathbb{P}^n$ (Section 6 `\label{euclid}`,
lines 767–769), expressed via `MeasureTheory.IsApproximateTangentPlaneAt` on
`ParabolicEuclidean n`. -/
def IsEuclideanApproxTangentPlaneAt (n m : ℕ) (E : Set (ParabolicSpace n)) (a : ParabolicSpace n)
    (V : Submodule ℝ (ParabolicSpace n)) : Prop :=
  MeasureTheory.IsApproximateTangentPlaneAt m (toEuclidean '' E) (toEuclidean a)
    (toEuclideanSubmodule V)

theorem isEuclideanApproxTangentPlaneAt_def (n m : ℕ) (E : Set (ParabolicSpace n))
    (a : ParabolicSpace n) (V : Submodule ℝ (ParabolicSpace n)) :
    IsEuclideanApproxTangentPlaneAt n m E a V =
      MeasureTheory.IsApproximateTangentPlaneAt m (toEuclidean '' E) (toEuclidean a)
        (toEuclideanSubmodule V) := by rfl

@[simp, grind =] theorem isEuclideanApproxTangentPlaneAt_iff {E : Set (ParabolicSpace n)}
    {a : ParabolicSpace n} {V : Submodule ℝ (ParabolicSpace n)} :
    IsEuclideanApproxTangentPlaneAt n m E a V ↔
      MeasureTheory.IsApproximateTangentPlaneAt m (toEuclidean '' E) (toEuclidean a)
        (toEuclideanSubmodule V) := by rfl

/-- A set $E \subseteq \mathbb{P}^n$ is *Ambrosio–Kirchheim $m$-rectifiable* (Section 7.2
`\label{metric}`, line 854), expressed via the canonical `TauCeti.CountablyRectifiable` predicate on
the metric space `ParabolicSpace n`. -/
def IsAmbrosioKirchheimRectifiable (n m : ℕ) (E : Set (ParabolicSpace n)) : Prop :=
  TauCeti.CountablyRectifiable m E

theorem isAmbrosioKirchheimRectifiable_def (n m : ℕ) (E : Set (ParabolicSpace n)) :
    IsAmbrosioKirchheimRectifiable n m E = TauCeti.CountablyRectifiable m E := by rfl

@[simp, grind =] theorem isAmbrosioKirchheimRectifiable_iff {E : Set (ParabolicSpace n)} :
    IsAmbrosioKirchheimRectifiable n m E ↔ TauCeti.CountablyRectifiable m E := by rfl

/-- A set $G \subseteq \mathbb{P}^n$ satisfies the *regular vertical $(n + 1)$-Lipschitz graph*
condition of Section 8, Example 8.2 (`\label{ex4}`, lines 930–934, `\eqref{ex4eq}`): $G = G_g$ is
a vertical $(n + 1, L)$-Lipschitz graph over a measurable subset $A \subseteq V$ of a vertical
hyperplane $V \in V(n, n + 1)$ by a Borel-measurable map $g : \mathbb{P}^n \to \mathbb{P}^n$ whose
temporal difference quotient is square-integrable along temporal slices at $\mathcal{L}_V$-almost
every point of $A$. -/
def IsRegularVerticalLipschitzGraph (n : ℕ) (G : Set (ParabolicSpace n)) : Prop :=
  ∃ (L : ℝ) (V : Submodule ℝ (ParabolicSpace n)) (A : Set (ParabolicSpace n))
    (g : ParabolicSpace n → ParabolicSpace n),
    0 < L ∧ IsVerticalPlane n (n + 1) V ∧ MeasurableSet A ∧ Measurable g ∧
      IsParabolicLipschitzGraphFun V L A g ∧ G = parabolicGraph A g ∧
      ∀ᵐ p ∂planeLebesgue V, p ∈ A →
        (∫⁻ u in {u : ℝ | inlLM n p.x + inrLM n u ∈ A},
          ENNReal.ofReal ((g p - g (inlLM n p.x + inrLM n u)).homNorm ^ 2 / (p.t - u) ^ 2)) < ⊤

theorem isRegularVerticalLipschitzGraph_def (n : ℕ) (G : Set (ParabolicSpace n)) :
    IsRegularVerticalLipschitzGraph n G =
      (∃ (L : ℝ) (V : Submodule ℝ (ParabolicSpace n)) (A : Set (ParabolicSpace n))
        (g : ParabolicSpace n → ParabolicSpace n),
        0 < L ∧ IsVerticalPlane n (n + 1) V ∧ MeasurableSet A ∧ Measurable g ∧
          IsParabolicLipschitzGraphFun V L A g ∧ G = parabolicGraph A g ∧
          ∀ᵐ p ∂planeLebesgue V, p ∈ A →
            (∫⁻ u in {u : ℝ | inlLM n p.x + inrLM n u ∈ A},
              ENNReal.ofReal
                ((g p - g (inlLM n p.x + inrLM n u)).homNorm ^ 2 / (p.t - u) ^ 2)) < ⊤) := by
  rfl

@[simp, grind =] theorem isRegularVerticalLipschitzGraph_iff {G : Set (ParabolicSpace n)} :
    IsRegularVerticalLipschitzGraph n G ↔
      ∃ (L : ℝ) (V : Submodule ℝ (ParabolicSpace n)) (A : Set (ParabolicSpace n))
        (g : ParabolicSpace n → ParabolicSpace n),
        0 < L ∧ IsVerticalPlane n (n + 1) V ∧ MeasurableSet A ∧ Measurable g ∧
          IsParabolicLipschitzGraphFun V L A g ∧ G = parabolicGraph A g ∧
          ∀ᵐ p ∂planeLebesgue V, p ∈ A →
            (∫⁻ u in {u : ℝ | inlLM n p.x + inrLM n u ∈ A},
              ENNReal.ofReal
                ((g p - g (inlLM n p.x + inrLM n u)).homNorm ^ 2 / (p.t - u) ^ 2)) < ⊤ := by
  rfl

end EuclideanMetricAndRegular

end ParabolicSpace

end Papers.arxiv_2103_16401
