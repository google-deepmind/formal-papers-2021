module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Miguel
   Tecpa-Galván, "On $(k,l,H)$-kernels by walks and the H-class digraph", arXiv:2105.00044 (v2),
   https://arxiv.org/abs/2105.00044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.PathKernel
public import PaperLib.Combinatorics.Digraph.Unilateral

/-!
# Definitions and Background Results for $(k, l, H)$-Kernels by Walks

This module formalizes the foundational definitions and Section 2 preliminaries of
Hortensia Galeana-Sánchez and Miguel Tecpa-Galván, *On $(k,l,H)$-kernels by walks and the
$H$-class digraph* (`arXiv:2105.00044v2`):

1. **$H$-colored digraphs, obstruction-free vertices, and $H$-subdigraphs**:
   `IsObstructionFree`, `IsHDigraph`, and restriction of an arc-coloring to induced and
   arc-induced subdigraphs.
2. **$H$-class partitions and the $H$-class digraph**:
   `IsHClassPartition`, incident class sets (`inClassSet`, `outClassSet`, `incClassSet`),
   `outClassNeighborSet`, the $H$-class digraph `hClassDigraph` (`C_{\mathscr{F}}(D)`), and
   walk-preservativeness (`IsWalkPreservative`).
3. **Walk obstructions, $H$-length, and $(k, l, H)$-kernels by walks**:
   `walkObstructionFinset` ($O_H(W)$, defined with index arithmetic modulo the length when $W$
   is closed), `IsHWalk`, `hLength` ($l_H(W)$), `IsKIndepByHWalks`, `IsLAbsorbentByHWalks`,
   `IsKLHKernelByWalks`, `IsKHKernelByWalks`, `IsHKernelByWalks`, together with the four classical
   specializations (kernels, $(k, l)$-kernels, kernels by monochromatic paths/walks, and
   $H$-kernels).
4. **Section 2 background lemmas**:
   `isPathKernel_exists_inDegree_ne_zero` (`\label{c0.l1}`), `isSymmetric_exists_kKernel`
   (`\label{c0.t1}`), `isSymmetric_exists_klKernel` (`\label{symetricklkernel}`),
   `IsHDigraph.isKLHKernelByWalks_of_isPathKernel` (`\label{hdigraph}`), and
   `isKLHKernelByWalks_union_isolated_of_induce` (`\label{noisolatedvertices}`).

## Main declarations

- `IsObstructionFree`, `IsHDigraph`, `IsHClassPartition`, `inClassSet`, `outClassSet`,
  `incClassSet`, `outClassNeighborSet`, `hClassDigraph`, `IsWalkPreservative`
- `walkObstructionFinset`, `IsHWalk`, `hLength`, `IsKIndepByHWalks`, `IsLAbsorbentByHWalks`,
  `IsKLHKernelByWalks`, `IsKHKernelByWalks`, `IsHKernelByWalks`, `IsKernelByMonochromaticPaths`,
  `IsKernelByAlternatingWalks`
- `isPathKernel_exists_inDegree_ne_zero`, `isSymmetric_exists_kKernel`,
  `isSymmetric_exists_klKernel`, `IsHDigraph.isKLHKernelByWalks_of_isPathKernel`,
  `isKLHKernelByWalks_union_isolated_of_induce`

## Source correspondence

- `main.tex` (`arXiv:2105.00044v2`, Section 2):
  - `\label{c0.l1}` (Lemma 2.1): `isPathKernel_exists_inDegree_ne_zero`
  - `\label{c0.t1}` (Theorem 2.2): `isSymmetric_exists_kKernel`
  - `\label{symetricklkernel}` (Lemma 2.3): `isSymmetric_exists_klKernel`
  - Section 2 definitions (lines 117–138): `IsObstructionFree`, `IsHDigraph`,
    `IsHClassPartition`, `IsWalkPreservative`, `inClassSet`, `outClassSet`, `incClassSet`,
    `hClassDigraph`, `walkObstructionFinset`, `IsHWalk`, `hLength`, `IsKIndepByHWalks`,
    `IsLAbsorbentByHWalks`, `IsKLHKernelByWalks`, `IsKHKernelByWalks`, `IsHKernelByWalks`,
    `IsMonochromaticWalk`, `IsAlternatingWalk`, `IsKernelByMonochromaticPaths`,
    `IsKernelByAlternatingWalks`
  - `\label{hdigraph}` (Lemma 2.4): `IsHDigraph.isKLHKernelByWalks_of_isPathKernel`
  - Section 2 specializations (lines 146–151): `isKLHKernelByWalks_two_one_bot_iff`,
    `isKLHKernelByWalks_bot_iff`, `isHKernelByWalks_monochromatic_iff`,
    `isHKernelByWalks_monochromatic_iff_isKernelByMonochromaticPaths`,
    `isHKernelByWalks_alternating_iff_isKernelByAlternatingWalks`,
    `isHKernelByWalks_iff_isKHKernelByWalks_two`
  - `\label{noisolatedvertices}` (Lemma 2.5): `isKLHKernelByWalks_union_isolated_of_induce`

## Formalization notes

None in this module (see `Papers/arxiv-2105.00044/README.md` `## Formalization Notes` for Lemma
3.1(b)).
-/

@[expose] public section

open Finset Function Relation TauCeti

namespace Papers.arxiv_2105_00044

/-! ### 1. $H$-Colored Digraphs, Obstruction-Free Vertices, and $H$-Subdigraphs -/
section HColoredDigraphs
variable {V C : Type*}

/-- A vertex `x` of an `H`-colored digraph `(D, ρ)` is obstruction-free in `D` if every incoming
arc `(u, x)` and outgoing arc `(x, w)` satisfy `H.Adj (ρ u x) (ρ x w)`. -/
def IsObstructionFree (D : Digraph V) (H : Digraph C) (ρ : V → V → C) (x : V) : Prop :=
  ∀ ⦃u w : V⦄, D.Adj u x → D.Adj x w → H.Adj (ρ u x) (ρ x w)

lemma isObstructionFree_def (D : Digraph V) (H : Digraph C) (ρ : V → V → C) (x : V) :
    IsObstructionFree D H ρ x =
      ∀ ⦃u w : V⦄, D.Adj u x → D.Adj x w → H.Adj (ρ u x) (ρ x w) := rfl

@[grind =] theorem isObstructionFree_iff {D : Digraph V} {H : Digraph C} {ρ : V → V → C} {x : V} :
    IsObstructionFree D H ρ x ↔ ∀ ⦃u w : V⦄, D.Adj u x → D.Adj x w → H.Adj (ρ u x) (ρ x w) := .rfl

/-- A digraph `D` with arc-coloring `ρ : V → V → C` is an `H`-digraph if every pair of consecutive
arcs `(u, v)` and `(v, w)` in `D` satisfies `H.Adj (ρ u v) (ρ v w)`. -/
def IsHDigraph (D : Digraph V) (H : Digraph C) (ρ : V → V → C) : Prop :=
  ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → H.Adj (ρ u v) (ρ v w)

lemma isHDigraph_def (D : Digraph V) (H : Digraph C) (ρ : V → V → C) :
    IsHDigraph D H ρ = ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → H.Adj (ρ u v) (ρ v w) := rfl

@[grind =] theorem isHDigraph_iff {D : Digraph V} {H : Digraph C} {ρ : V → V → C} :
    IsHDigraph D H ρ ↔ ∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w → H.Adj (ρ u v) (ρ v w) := .rfl

/-- `D` is an `H`-digraph if and only if every vertex of `D` is obstruction-free in `D`. -/
theorem isHDigraph_iff_forall_isObstructionFree {D : Digraph V} {H : Digraph C} {ρ : V → V → C} :
    IsHDigraph D H ρ ↔ ∀ x : V, IsObstructionFree D H ρ x :=
  ⟨fun h _ _ _ huv hxw ↦ h huv hxw, fun h _ _ _ huv hvw ↦ h _ huv hvw⟩

/-- Restriction of an arc-coloring `ρ : V → V → C` to a vertex subset `U : Set V`. -/
def restrictColor (ρ : V → V → C) (U : Set V) (x y : U) : C := ρ x y

lemma restrictColor_def (ρ : V → V → C) (U : Set V) (x y : U) :
    restrictColor ρ U x y = ρ x y := rfl

@[simp, grind =] theorem restrictColor_apply (ρ : V → V → C) (U : Set V) (x y : U) :
    restrictColor ρ U x y = ρ x y := rfl

/-- If `D` is an `H`-digraph, then any induced subdigraph `D.induce U` is an `H`-digraph. -/
theorem IsHDigraph.induce {D : Digraph V} {H : Digraph C} {ρ : V → V → C} (h : IsHDigraph D H ρ)
    (U : Set V) : IsHDigraph (D.induce U) H (restrictColor ρ U) :=
  fun _ _ _ huv hvw ↦ h (Digraph.induce_adj.mp huv) (Digraph.induce_adj.mp hvw)

/-- If `D` is an `H`-digraph, then any arc-induced subdigraph `D.arcInduce F` is an `H`-digraph. -/
theorem IsHDigraph.arcInduce {D : Digraph V} {H : Digraph C} {ρ : V → V → C} (h : IsHDigraph D H ρ)
    (F : Set (V × V)) : IsHDigraph (D.arcInduce F) H (restrictColor ρ (D.arcSpanVerts F)) :=
  fun _ _ _ huv hvw ↦ h huv.1 hvw.1

end HColoredDigraphs

/-! ### 2. $H$-Class Partitions and the $H$-Class Digraph -/
section HClassPartitions
variable {V C : Type*}

/-- A family `ℱ : Set (Set (V × V))` of arc subsets is an `H`-class partition of `A(D)` if `ℱ`
partitions `D.arcSet` and two consecutive arcs `(u, v), (v, w)` of `D` satisfy
`H.Adj (ρ u v) (ρ v w)` if and only if they belong to a common class `F ∈ ℱ`. -/
def IsHClassPartition (D : Digraph V) (H : Digraph C) (ρ : V → V → C)
    (ℱ : Set (Set (V × V))) : Prop :=
  (∀ F ∈ ℱ, F ⊆ D.arcSet) ∧
  (∀ F ∈ ℱ, F.Nonempty) ∧
  (∀ ⦃F₁⦄, F₁ ∈ ℱ → ∀ ⦃F₂⦄, F₂ ∈ ℱ → F₁ ≠ F₂ → Disjoint F₁ F₂) ∧
  (⋃₀ ℱ = D.arcSet) ∧
  (∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w →
    (H.Adj (ρ u v) (ρ v w) ↔ ∃ F ∈ ℱ, (u, v) ∈ F ∧ (v, w) ∈ F))

lemma isHClassPartition_def (D : Digraph V) (H : Digraph C) (ρ : V → V → C)
    (ℱ : Set (Set (V × V))) :
    IsHClassPartition D H ρ ℱ =
      ((∀ F ∈ ℱ, F ⊆ D.arcSet) ∧
       (∀ F ∈ ℱ, F.Nonempty) ∧
       (∀ ⦃F₁⦄, F₁ ∈ ℱ → ∀ ⦃F₂⦄, F₂ ∈ ℱ → F₁ ≠ F₂ → Disjoint F₁ F₂) ∧
       (⋃₀ ℱ = D.arcSet) ∧
       (∀ ⦃u v w : V⦄, D.Adj u v → D.Adj v w →
         (H.Adj (ρ u v) (ρ v w) ↔ ∃ F ∈ ℱ, (u, v) ∈ F ∧ (v, w) ∈ F))) := rfl

/-- Every arc `(u, v)` of `D` belongs to a unique class `F ∈ ℱ` of an `H`-class partition. -/
theorem IsHClassPartition.existsUnique_mem {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) {u v : V} (hadj : D.Adj u v) :
    ∃! F : Set (V × V), F ∈ ℱ ∧ (u, v) ∈ F := by
  have hmem : (u, v) ∈ ⋃₀ ℱ := by rw [hℱ.2.2.2.1]; exact hadj
  obtain ⟨F, hF, huvF⟩ := Set.mem_sUnion.mp hmem
  refine ⟨F, ⟨hF, huvF⟩, fun G ⟨hG, huvG⟩ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hℱ.2.2.1 hG hF hne) huvG huvF

/-- Uniqueness of the class `F ∈ ℱ` containing a given arc `(u, v)`. -/
theorem IsHClassPartition.eq_of_mem {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) {F₁ F₂ : Set (V × V)}
    (hF₁ : F₁ ∈ ℱ) (hF₂ : F₂ ∈ ℱ) {e : V × V} (he₁ : e ∈ F₁) (he₂ : e ∈ F₂) : F₁ = F₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (hℱ.2.2.1 hF₁ hF₂ hne) he₁ he₂

/-- The set `N⁻_ℱ(x)` of classes `F ∈ ℱ` containing at least one arc entering `x`. -/
def inClassSet (ℱ : Set (Set (V × V))) (x : V) : Set (Set (V × V)) :=
  {F ∈ ℱ | ∃ u : V, (u, x) ∈ F}

lemma inClassSet_def (ℱ : Set (Set (V × V))) (x : V) :
    inClassSet ℱ x = {F ∈ ℱ | ∃ u : V, (u, x) ∈ F} := rfl

@[simp, grind =] theorem mem_inClassSet_iff {ℱ : Set (Set (V × V))} {x : V} {F : Set (V × V)} :
    F ∈ inClassSet ℱ x ↔ F ∈ ℱ ∧ ∃ u : V, (u, x) ∈ F := .rfl

/-- The set `N⁺_ℱ(x)` of classes `F ∈ ℱ` containing at least one arc leaving `x`. -/
def outClassSet (ℱ : Set (Set (V × V))) (x : V) : Set (Set (V × V)) :=
  {F ∈ ℱ | ∃ v : V, (x, v) ∈ F}

lemma outClassSet_def (ℱ : Set (Set (V × V))) (x : V) :
    outClassSet ℱ x = {F ∈ ℱ | ∃ v : V, (x, v) ∈ F} := rfl

@[simp, grind =] theorem mem_outClassSet_iff {ℱ : Set (Set (V × V))} {x : V} {F : Set (V × V)} :
    F ∈ outClassSet ℱ x ↔ F ∈ ℱ ∧ ∃ v : V, (x, v) ∈ F := .rfl

/-- The set `N_ℱ(x) = N⁺_ℱ(x) ∪ N⁻_ℱ(x)` of classes `F ∈ ℱ` incident to `x`. -/
def incClassSet (ℱ : Set (Set (V × V))) (x : V) : Set (Set (V × V)) :=
  outClassSet ℱ x ∪ inClassSet ℱ x

lemma incClassSet_def (ℱ : Set (Set (V × V))) (x : V) :
    incClassSet ℱ x = outClassSet ℱ x ∪ inClassSet ℱ x := rfl

@[simp, grind =] theorem mem_incClassSet_iff {ℱ : Set (Set (V × V))} {x : V} {F : Set (V × V)} :
    F ∈ incClassSet ℱ x ↔ F ∈ ℱ ∧ ∃ u : V, (x, u) ∈ F ∨ (u, x) ∈ F := by
  simp only [incClassSet, Set.mem_union, mem_outClassSet_iff, mem_inClassSet_iff]
  constructor
  · rintro (⟨hF, u, h⟩ | ⟨hF, u, h⟩)
    · exact ⟨hF, u, .inl h⟩
    · exact ⟨hF, u, .inr h⟩
  · rintro ⟨hF, u, h | h⟩
    · exact .inl ⟨hF, u, h⟩
    · exact .inr ⟨hF, u, h⟩

/-- For `F ∈ ℱ` in an `H`-class partition of `A(D)`, `F ∈ incClassSet ℱ x` holds if and only if
`x ∈ D.arcSpanVerts F`. -/
theorem IsHClassPartition.mem_incClassSet_iff_mem_arcSpanVerts {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ)
    {F : Set (V × V)} (hF : F ∈ ℱ) {x : V} :
    F ∈ incClassSet ℱ x ↔ x ∈ D.arcSpanVerts F := by
  rw [mem_incClassSet_iff, Digraph.mem_arcSpanVerts_iff]
  refine ⟨fun ⟨_, u, h⟩ ↦ ⟨u, h.imp (fun hxu ↦ ⟨hℱ.1 F hF hxu, hxu⟩)
      (fun hux ↦ ⟨hℱ.1 F hF hux, hux⟩)⟩, fun ⟨u, h⟩ ↦ ⟨hF, u, h.imp And.right And.right⟩⟩

/-- The `H`-class digraph `C_ℱ(D)` relative to `ℱ`, with vertex type `↥ℱ` and an arc `(F, G)`
whenever there exist `(u, v) ∈ F` and `(v, w) ∈ G` with `(u, v), (v, w) ∈ A(D)`. -/
def hClassDigraph (D : Digraph V) (ℱ : Set (Set (V × V))) : Digraph ℱ where
  Adj F G := ∃ u v w : V, D.Adj u v ∧ D.Adj v w ∧ (u, v) ∈ F.1 ∧ (v, w) ∈ G.1

lemma hClassDigraph_def (D : Digraph V) (ℱ : Set (Set (V × V))) :
    hClassDigraph D ℱ =
      ⟨fun F G ↦ ∃ u v w : V, D.Adj u v ∧ D.Adj v w ∧ (u, v) ∈ F.1 ∧ (v, w) ∈ G.1⟩ := rfl

@[simp, grind =] theorem hClassDigraph_adj {D : Digraph V} {ℱ : Set (Set (V × V))} {F G : ℱ} :
    (hClassDigraph D ℱ).Adj F G ↔
      ∃ u v w : V, D.Adj u v ∧ D.Adj v w ∧ (u, v) ∈ F.1 ∧ (v, w) ∈ G.1 := .rfl

/-- Proper out-neighborhood `N⁺(𝒮)` of a subset `𝒮 : Set ℱ` in `C_ℱ(D)`: classes `G ∉ 𝒮`
admitting an arc `(F, G)` in `C_ℱ(D)` for some `F ∈ 𝒮`. -/
def outClassNeighborSet (D : Digraph V) (ℱ : Set (Set (V × V))) (𝒮 : Set ℱ) : Set ℱ :=
  {G : ℱ | G ∉ 𝒮 ∧ ∃ F ∈ 𝒮, (hClassDigraph D ℱ).Adj F G}

lemma outClassNeighborSet_def (D : Digraph V) (ℱ : Set (Set (V × V))) (𝒮 : Set ℱ) :
    outClassNeighborSet D ℱ 𝒮 = {G : ℱ | G ∉ 𝒮 ∧ ∃ F ∈ 𝒮, (hClassDigraph D ℱ).Adj F G} := rfl

@[simp, grind =] theorem mem_outClassNeighborSet_iff {D : Digraph V} {ℱ : Set (Set (V × V))}
    {𝒮 : Set ℱ} {G : ℱ} :
    G ∈ outClassNeighborSet D ℱ 𝒮 ↔ G ∉ 𝒮 ∧ ∃ F ∈ 𝒮, (hClassDigraph D ℱ).Adj F G := .rfl

/-- An `H`-class partition `ℱ` is walk-preservative if for every arc `(F, G)` of `C_ℱ(D)` and
every vertex `z ∈ V(D⟨F⟩)`, there exists a directed walk (equivalently path) in `D⟨F⟩` from `z`
to some vertex `w ∈ V(D⟨G⟩)`. -/
def IsWalkPreservative (D : Digraph V) (ℱ : Set (Set (V × V))) : Prop :=
  ∀ ⦃F G : ℱ⦄, (hClassDigraph D ℱ).Adj F G →
    ∀ z : D.arcSpanVerts F.1, ∃ w : D.arcSpanVerts F.1,
      w.1 ∈ D.arcSpanVerts G.1 ∧ ReflTransGen (D.arcInduce F.1).Adj z w

lemma isWalkPreservative_def (D : Digraph V) (ℱ : Set (Set (V × V))) :
    IsWalkPreservative D ℱ =
      (∀ ⦃F G : ℱ⦄, (hClassDigraph D ℱ).Adj F G →
        ∀ z : D.arcSpanVerts F.1, ∃ w : D.arcSpanVerts F.1,
          w.1 ∈ D.arcSpanVerts G.1 ∧ ReflTransGen (D.arcInduce F.1).Adj z w) := rfl

@[grind =] theorem isWalkPreservative_iff {D : Digraph V} {ℱ : Set (Set (V × V))} :
    IsWalkPreservative D ℱ ↔
      ∀ ⦃F G : ℱ⦄, (hClassDigraph D ℱ).Adj F G →
        ∀ z : D.arcSpanVerts F.1, ∃ w : D.arcSpanVerts F.1,
          w.1 ∈ D.arcSpanVerts G.1 ∧ ReflTransGen (D.arcInduce F.1).Adj z w := .rfl

end HClassPartitions

/-! ### 3. Walk Obstructions, $H$-Length, and $(k, l, H)$-Kernels by Walks -/
section WalkObstructionsAndKernels
variable {V C : Type*}

/-- Vertex at position `i` (`i ≤ W.length`) along a walk `W : ArrowWalk D.AdjHom s t`. -/
def walkVertex {D : Digraph V} {s t : V} (W : ArrowWalk D.AdjHom s t) (i : ℕ) : V :=
  W.vertices.getD i t

lemma walkVertex_def {D : Digraph V} {s t : V} (W : ArrowWalk D.AdjHom s t) (i : ℕ) :
    walkVertex W i = W.vertices.getD i t := rfl

@[simp] theorem walkVertex_zero {D : Digraph V} {s t : V} (W : ArrowWalk D.AdjHom s t) :
    walkVertex W 0 = s := by
  induction W with
  | nil => rfl
  | @cons b c p e ih =>
    have hne : ArrowWalk.vertices p ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ s b p
    simp only [walkVertex, ArrowWalk.vertices_cons, List.concat_eq_append,
      List.getD_eq_getElem?_getD] at ih ⊢
    cases h : ArrowWalk.vertices p with
    | nil => exact (hne h).elim
    | cons a l => rw [h] at ih; exact ih

theorem walkVertex_length {D : Digraph V} {s t : V} (W : ArrowWalk D.AdjHom s t) :
    walkVertex W W.length = t := by
  have hlen : W.vertices.length = W.length + 1 := by
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      ArrowWalk.length_arrows]
  have hlast := W.vertices_getLast?
  rw [List.getLast?_eq_getElem?] at hlast
  simp only [walkVertex, List.getD_eq_getElem?_getD, hlen, Nat.add_sub_cancel] at hlast ⊢
  rw [hlast]; rfl

theorem walkVertex_adj_succ {D : Digraph V} {s t : V} (W : ArrowWalk D.AdjHom s t) {i : ℕ}
    (hi : i < W.length) : D.Adj (walkVertex W i) (walkVertex W (i + 1)) := by
  induction W generalizing i with
  | nil => simp at hi
  | @cons b c p e ih =>
    change i < ArrowWalk.length p + 1 at hi
    have hlen : (ArrowWalk.vertices p).length = ArrowWalk.length p + 1 := by
      rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
        ArrowWalk.length_arrows]
    by_cases hip : i < ArrowWalk.length p
    · have h1 : walkVertex (ArrowWalk.cons p e) i = walkVertex p i := by
        simp only [walkVertex, ArrowWalk.vertices_cons, List.concat_eq_append,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega : i < (ArrowWalk.vertices p).length),
          List.getElem?_eq_getElem (by omega : i < (ArrowWalk.vertices p).length)]
        rfl
      have h2 : walkVertex (ArrowWalk.cons p e) (i + 1) = walkVertex p (i + 1) := by
        simp only [walkVertex, ArrowWalk.vertices_cons, List.concat_eq_append,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega : i + 1 < (ArrowWalk.vertices p).length),
          List.getElem?_eq_getElem (by omega : i + 1 < (ArrowWalk.vertices p).length)]
        rfl
      rw [h1, h2]; exact ih hip
    · have hi_eq : i = ArrowWalk.length p := by omega
      subst hi_eq
      have h1 : walkVertex (ArrowWalk.cons p e) (ArrowWalk.length p) = b := by
        have hp : walkVertex p (ArrowWalk.length p) = b := walkVertex_length p
        simp only [walkVertex, ArrowWalk.vertices_cons, List.concat_eq_append,
          List.getD_eq_getElem?_getD,
          List.getElem?_append_left
            (by omega : ArrowWalk.length p < (ArrowWalk.vertices p).length)] at hp ⊢
        rw [List.getElem?_eq_getElem
          (by omega : ArrowWalk.length p < (ArrowWalk.vertices p).length)] at hp ⊢
        exact hp
      have h2 : walkVertex (ArrowWalk.cons p e) (ArrowWalk.length p + 1) = c :=
        walkVertex_length (ArrowWalk.cons p e)
      rw [h1, h2]; exact e.down

/-- Predecessor index of `i` in `{0, ..., n - 1}` modulo `n` (with `n = W.length ≥ 1`). -/
def predMod (n i : ℕ) : ℕ := if i = 0 then n - 1 else i - 1

lemma predMod_def (n i : ℕ) : predMod n i = if i = 0 then n - 1 else i - 1 := rfl

/-- Successor index of `i` in `{0, ..., n - 1}` modulo `n` (with `n = W.length ≥ 1`). -/
def succMod (n i : ℕ) : ℕ := if i + 1 = n then 0 else i + 1

lemma succMod_def (n i : ℕ) : succMod n i = if i + 1 = n then 0 else i + 1 := rfl

/-- The set `O_H(W)` of obstruction indices along a walk `W : ArrowWalk D.AdjHom s t`.
For an open walk (`s ≠ t`), `O_H(W) ⊆ {1, ..., n - 1}` records internal vertices `x_i` where
`¬ H.Adj (ρ x_{i-1} x_i) (ρ x_i x_{i+1})`. For a closed walk (`s = t`), `O_H(W) ⊆ {0, ..., n - 1}`
also tests `x_0 = x_n` with indices modulo `n`. -/
noncomputable def walkObstructionFinset {D : Digraph V} (H : Digraph C) (ρ : V → V → C) {s t : V}
    (W : ArrowWalk D.AdjHom s t) : Finset ℕ := by
  classical
  exact if hst : s = t then
    (Finset.range W.length).filter fun i ↦
      ¬ H.Adj (ρ (walkVertex W (predMod W.length i)) (walkVertex W i))
              (ρ (walkVertex W i) (walkVertex W (succMod W.length i)))
  else
    (Finset.Ico 1 W.length).filter fun i ↦
      ¬ H.Adj (ρ (walkVertex W (i - 1)) (walkVertex W i))
              (ρ (walkVertex W i) (walkVertex W (i + 1)))

/-- For an open walk (`s ≠ t`), `i ∈ walkObstructionFinset H ρ W` iff `1 ≤ i < W.length` and
`¬ H.Adj (ρ (walkVertex W (i - 1)) (walkVertex W i)) (ρ (walkVertex W i) (walkVertex W (i + 1)))`.
-/
theorem mem_walkObstructionFinset_of_ne {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {s t : V} (hst : s ≠ t) (W : ArrowWalk D.AdjHom s t) {i : ℕ} :
    i ∈ walkObstructionFinset H ρ W ↔
      1 ≤ i ∧ i < W.length ∧
        ¬ H.Adj (ρ (walkVertex W (i - 1)) (walkVertex W i))
                (ρ (walkVertex W i) (walkVertex W (i + 1))) := by
  classical
  simp only [walkObstructionFinset, hst, ↓reduceDIte, Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- For a closed walk (`s = t`), `i ∈ walkObstructionFinset H ρ W` iff `i < W.length` and
`¬ H.Adj (ρ (walkVertex W (predMod W.length i)) (walkVertex W i))
         (ρ (walkVertex W i) (walkVertex W (succMod W.length i)))`. -/
theorem mem_walkObstructionFinset_of_eq {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {s t : V} (hst : s = t) (W : ArrowWalk D.AdjHom s t) {i : ℕ} :
    i ∈ walkObstructionFinset H ρ W ↔
      i < W.length ∧
        ¬ H.Adj (ρ (walkVertex W (predMod W.length i)) (walkVertex W i))
                (ρ (walkVertex W i) (walkVertex W (succMod W.length i))) := by
  classical
  simp only [walkObstructionFinset, hst, ↓reduceDIte, Finset.mem_filter, Finset.mem_range]

@[simp] theorem walkObstructionFinset_nil {D : Digraph V} (H : Digraph C) (ρ : V → V → C) (s : V) :
    walkObstructionFinset H ρ (ArrowWalk.nil s : ArrowWalk D.AdjHom s s) = ∅ := by
  ext i; simp [mem_walkObstructionFinset_of_eq]

/-- A walk `W` in `(D, ρ)` is an `H`-walk if `O_H(W) = ∅`. -/
def IsHWalk {D : Digraph V} (H : Digraph C) (ρ : V → V → C) {s t : V}
    (W : ArrowWalk D.AdjHom s t) : Prop :=
  walkObstructionFinset H ρ W = ∅

lemma isHWalk_def {D : Digraph V} (H : Digraph C) (ρ : V → V → C) {s t : V}
    (W : ArrowWalk D.AdjHom s t) :
    IsHWalk H ρ W = (walkObstructionFinset H ρ W = ∅) := rfl

@[grind =] theorem isHWalk_iff {D : Digraph V} {H : Digraph C} {ρ : V → V → C} {s t : V}
    {W : ArrowWalk D.AdjHom s t} :
    IsHWalk H ρ W ↔ walkObstructionFinset H ρ W = ∅ := .rfl

@[simp] theorem isHWalk_nil {D : Digraph V} (H : Digraph C) (ρ : V → V → C) (s : V) :
    IsHWalk H ρ (ArrowWalk.nil s : ArrowWalk D.AdjHom s s) :=
  walkObstructionFinset_nil H ρ s

/-- The `H`-length `l_H(W)` of a walk `W`: `|O_H(W)| + 1` if `W` is open (`s ≠ t`), and
`|O_H(W)|` if `W` is closed (`s = t`). -/
noncomputable def hLength {D : Digraph V} (H : Digraph C) (ρ : V → V → C) {s t : V}
    (W : ArrowWalk D.AdjHom s t) : ℕ := by
  classical
  exact if s = t then (walkObstructionFinset H ρ W).card else (walkObstructionFinset H ρ W).card + 1

theorem hLength_of_eq {D : Digraph V} (H : Digraph C) (ρ : V → V → C) {s t : V}
    (hst : s = t) (W : ArrowWalk D.AdjHom s t) :
    hLength H ρ W = (walkObstructionFinset H ρ W).card := by
  classical
  simp only [hLength, hst, ↓reduceIte]

theorem hLength_of_ne {D : Digraph V} (H : Digraph C) (ρ : V → V → C) {s t : V}
    (hst : s ≠ t) (W : ArrowWalk D.AdjHom s t) :
    hLength H ρ W = (walkObstructionFinset H ρ W).card + 1 := by
  classical
  simp only [hLength, hst, ↓reduceIte]

@[simp] theorem hLength_nil {D : Digraph V} (H : Digraph C) (ρ : V → V → C) (s : V) :
    hLength H ρ (ArrowWalk.nil s : ArrowWalk D.AdjHom s s) = 0 := by
  rw [hLength_of_eq H ρ rfl, walkObstructionFinset_nil, Finset.card_empty]

theorem IsHWalk.hLength_eq_one_of_ne {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {s t : V} (hst : s ≠ t) {W : ArrowWalk D.AdjHom s t} (hW : IsHWalk H ρ W) :
    hLength H ρ W = 1 := by
  rw [hLength_of_ne H ρ hst, isHWalk_iff.mp hW, Finset.card_empty]

theorem IsHWalk.hLength_eq_zero_of_eq {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {s t : V} (hst : s = t) {W : ArrowWalk D.AdjHom s t} (hW : IsHWalk H ρ W) :
    hLength H ρ W = 0 := by
  rw [hLength_of_eq H ρ hst, isHWalk_iff.mp hW, Finset.card_empty]

/-- For an open walk `W` (`s ≠ t`), the number of obstructions is strictly less than `W.length`. -/
theorem card_walkObstructionFinset_lt_length {D : Digraph V} (H : Digraph C) (ρ : V → V → C)
    {s t : V} (hst : s ≠ t) (W : ArrowWalk D.AdjHom s t) :
    (walkObstructionFinset H ρ W).card < W.length := by
  have hlen : 1 ≤ W.length := by
    cases W with
    | nil => exact (hst rfl).elim
    | cons _ _ => simp
  have hsub : walkObstructionFinset H ρ W ⊆ Finset.Ico 1 W.length := by
    intro i hi; exact Finset.mem_Ico.mpr ⟨(mem_walkObstructionFinset_of_ne hst W).mp hi |>.1,
      (mem_walkObstructionFinset_of_ne hst W).mp hi |>.2.1⟩
  calc (walkObstructionFinset H ρ W).card ≤ (Finset.Ico 1 W.length).card :=
        Finset.card_le_card hsub
    _ = W.length - 1 := Nat.card_Ico 1 W.length
    _ < W.length := Nat.sub_lt hlen Nat.zero_lt_one

/-- For every open walk `W` (`s ≠ t`), `hLength H ρ W ≤ W.length`. -/
theorem hLength_le_length_of_ne {D : Digraph V} (H : Digraph C) (ρ : V → V → C)
    {s t : V} (hst : s ≠ t) (W : ArrowWalk D.AdjHom s t) :
    hLength H ρ W ≤ W.length := by
  rw [hLength_of_ne H ρ hst]
  exact Nat.succ_le_of_lt (card_walkObstructionFinset_lt_length H ρ hst W)

/-- A subset `S : Set V` is `(k, H)`-independent by walks in `(D, ρ)` if `2 ≤ k` and every walk
between two distinct vertices of `S` has `H`-length at least `k`. -/
def IsKIndepByHWalks (D : Digraph V) (H : Digraph C) (ρ : V → V → C)
    (k : ℕ) (S : Set V) : Prop :=
  2 ≤ k ∧ ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v →
    ∀ W : ArrowWalk D.AdjHom u v, k ≤ hLength H ρ W

lemma isKIndepByHWalks_def (D : Digraph V) (H : Digraph C) (ρ : V → V → C)
    (k : ℕ) (S : Set V) :
    IsKIndepByHWalks D H ρ k S =
      (2 ≤ k ∧ ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v →
        ∀ W : ArrowWalk D.AdjHom u v, k ≤ hLength H ρ W) := rfl

@[grind =] theorem isKIndepByHWalks_iff {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {k : ℕ} {S : Set V} :
    IsKIndepByHWalks D H ρ k S ↔
      2 ≤ k ∧ ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v →
        ∀ W : ArrowWalk D.AdjHom u v, k ≤ hLength H ρ W := .rfl

theorem IsKIndepByHWalks.two_le {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {k : ℕ} {S : Set V} (h : IsKIndepByHWalks D H ρ k S) : 2 ≤ k := h.1

/-- A subset `S : Set V` is `(l, H)`-absorbent by walks in `(D, ρ)` if `1 ≤ l` and every vertex
`v ∈ V \ S` admits a walk into `S` of `H`-length at most `l`. -/
def IsLAbsorbentByHWalks (D : Digraph V) (H : Digraph C) (ρ : V → V → C)
    (l : ℕ) (S : Set V) : Prop :=
  1 ≤ l ∧ ∀ ⦃v : V⦄, v ∉ S → ∃ s ∈ S, ∃ W : ArrowWalk D.AdjHom v s, hLength H ρ W ≤ l

lemma isLAbsorbentByHWalks_def (D : Digraph V) (H : Digraph C) (ρ : V → V → C)
    (l : ℕ) (S : Set V) :
    IsLAbsorbentByHWalks D H ρ l S =
      (1 ≤ l ∧ ∀ ⦃v : V⦄, v ∉ S → ∃ s ∈ S, ∃ W : ArrowWalk D.AdjHom v s, hLength H ρ W ≤ l) := rfl

@[grind =] theorem isLAbsorbentByHWalks_iff {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {l : ℕ} {S : Set V} :
    IsLAbsorbentByHWalks D H ρ l S ↔
      1 ≤ l ∧ ∀ ⦃v : V⦄, v ∉ S → ∃ s ∈ S, ∃ W : ArrowWalk D.AdjHom v s, hLength H ρ W ≤ l := .rfl

theorem IsLAbsorbentByHWalks.one_le {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {l : ℕ} {S : Set V} (h : IsLAbsorbentByHWalks D H ρ l S) : 1 ≤ l := h.1

theorem IsLAbsorbentByHWalks.mono {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {l₁ l₂ : ℕ} {S : Set V} (hle : l₁ ≤ l₂) (h : IsLAbsorbentByHWalks D H ρ l₁ S) :
    IsLAbsorbentByHWalks D H ρ l₂ S :=
  ⟨h.1.trans hle, fun _ hv ↦ let ⟨s, hs, W, hW⟩ := h.2 hv; ⟨s, hs, W, hW.trans hle⟩⟩

/-- A subset `K : Set V` is a `(k, l, H)`-kernel by walks in `(D, ρ)` if `K` is both
`(k, H)`-independent by walks and `(l, H)`-absorbent by walks. -/
def IsKLHKernelByWalks (D : Digraph V) (H : Digraph C) (ρ : V → V → C)
    (k l : ℕ) (K : Set V) : Prop :=
  IsKIndepByHWalks D H ρ k K ∧ IsLAbsorbentByHWalks D H ρ l K

lemma isKLHKernelByWalks_def (D : Digraph V) (H : Digraph C) (ρ : V → V → C)
    (k l : ℕ) (K : Set V) :
    IsKLHKernelByWalks D H ρ k l K =
      (IsKIndepByHWalks D H ρ k K ∧ IsLAbsorbentByHWalks D H ρ l K) := rfl

@[grind =] theorem isKLHKernelByWalks_iff {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {k l : ℕ} {K : Set V} :
    IsKLHKernelByWalks D H ρ k l K ↔
      IsKIndepByHWalks D H ρ k K ∧ IsLAbsorbentByHWalks D H ρ l K := .rfl

theorem IsKLHKernelByWalks.mono_right {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {k l₁ l₂ : ℕ} {K : Set V} (hle : l₁ ≤ l₂) (h : IsKLHKernelByWalks D H ρ k l₁ K) :
    IsKLHKernelByWalks D H ρ k l₂ K := ⟨h.1, h.2.mono hle⟩

/-- A `(k, H)`-kernel by walks is a `(k, k - 1, H)`-kernel by walks (`2 ≤ k`). -/
def IsKHKernelByWalks (D : Digraph V) (H : Digraph C) (ρ : V → V → C)
    (k : ℕ) (K : Set V) : Prop :=
  2 ≤ k ∧ IsKLHKernelByWalks D H ρ k (k - 1) K

lemma isKHKernelByWalks_def (D : Digraph V) (H : Digraph C) (ρ : V → V → C)
    (k : ℕ) (K : Set V) :
    IsKHKernelByWalks D H ρ k K = (2 ≤ k ∧ IsKLHKernelByWalks D H ρ k (k - 1) K) := rfl

@[grind =] theorem isKHKernelByWalks_iff {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {k : ℕ} {K : Set V} :
    IsKHKernelByWalks D H ρ k K ↔ 2 ≤ k ∧ IsKLHKernelByWalks D H ρ k (k - 1) K := .rfl

theorem isKHKernelByWalks_iff_isKLHKernelByWalks {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {k : ℕ} {K : Set V} :
    IsKHKernelByWalks D H ρ k K ↔ IsKLHKernelByWalks D H ρ k (k - 1) K :=
  ⟨And.right, fun h ↦ ⟨h.1.two_le, h⟩⟩

/-- A kernel by `H`-walks is a `(2, H)`-kernel by walks, i.e. a `(2, 1, H)`-kernel by walks. -/
def IsHKernelByWalks (D : Digraph V) (H : Digraph C) (ρ : V → V → C) (K : Set V) : Prop :=
  IsKLHKernelByWalks D H ρ 2 1 K

lemma isHKernelByWalks_def (D : Digraph V) (H : Digraph C) (ρ : V → V → C) (K : Set V) :
    IsHKernelByWalks D H ρ K = IsKLHKernelByWalks D H ρ 2 1 K := rfl

@[grind =] theorem isHKernelByWalks_iff {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {K : Set V} :
    IsHKernelByWalks D H ρ K ↔ IsKLHKernelByWalks D H ρ 2 1 K := .rfl

theorem isHKernelByWalks_iff_isKHKernelByWalks_two {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {K : Set V} :
    IsHKernelByWalks D H ρ K ↔ IsKHKernelByWalks D H ρ 2 K :=
  isKHKernelByWalks_iff_isKLHKernelByWalks.symm

/-- When `H = ⊥` (no arcs and no loops), every open walk `W` (`s ≠ t`) has
`hLength ⊥ ρ W = W.length`. -/
theorem hLength_bot_eq_length_of_ne {D : Digraph V} (ρ : V → V → C) {s t : V} (hst : s ≠ t)
    (W : ArrowWalk D.AdjHom s t) :
    hLength (⊥ : Digraph C) ρ W = W.length := by
  have hlen : 1 ≤ W.length := by
    cases W with
    | nil => exact (hst rfl).elim
    | cons _ _ => simp
  have heq : walkObstructionFinset (⊥ : Digraph C) ρ W = Finset.Ico 1 W.length := by
    ext i; simp [mem_walkObstructionFinset_of_ne hst]
  rw [hLength_of_ne (⊥ : Digraph C) ρ hst, heq, Nat.card_Ico 1 W.length]
  omega

/-- When `H = ⊥`, `(k, l, ⊥)`-kernels by walks coincide with `(k, l)`-kernels
(`Digraph.IsKLKernel`). -/
theorem isKLHKernelByWalks_bot_iff {D : Digraph V} (ρ : V → V → C) {k l : ℕ} {K : Set V} :
    IsKLHKernelByWalks D (⊥ : Digraph C) ρ k l K ↔ D.IsKLKernel k l K := by
  rw [isKLHKernelByWalks_iff, Digraph.isKLKernel_iff, isKIndepByHWalks_iff, Digraph.isKIndep_iff,
    isLAbsorbentByHWalks_iff, Digraph.isLAbsorbent_iff]
  refine and_congr (and_congr_right fun _ ↦
    forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall_congr' fun huv ↦
      forall_congr' fun W ↦ ?_) (and_congr_right fun _ ↦
    forall₂_congr fun v hv ↦ exists_congr fun s ↦ and_congr_right fun hs ↦
      exists_congr fun W ↦ ?_)
  · rw [hLength_bot_eq_length_of_ne ρ huv W]
  · have hvs : v ≠ s := fun heq ↦ hv (heq ▸ hs)
    rw [hLength_bot_eq_length_of_ne ρ hvs W]

/-- When `k = 2`, `l = 1`, and `H = ⊥`, `(2, 1, ⊥)`-kernels by walks coincide with pairwise
kernels (`Digraph.IsPairwiseKernel`, hence kernels in loopless digraphs). -/
theorem isKLHKernelByWalks_two_one_bot_iff {D : Digraph V} (ρ : V → V → C) {K : Set V} :
    IsKLHKernelByWalks D (⊥ : Digraph C) ρ 2 1 K ↔ D.IsPairwiseKernel K :=
  (isKLHKernelByWalks_bot_iff ρ).trans Digraph.isKLKernel_two_one_iff

/-- Monochromatic color digraph on `C`: `(c₁, c₂)` is an arc iff `c₁ = c₂`. -/
def monochromaticDigraph (C : Type*) : Digraph C where Adj c₁ c₂ := c₁ = c₂

/-- Alternating (properly colored) color digraph on `C`: `(c₁, c₂)` is an arc iff `c₁ ≠ c₂`. -/
def alternatingDigraph (C : Type*) : Digraph C where Adj c₁ c₂ := c₁ ≠ c₂

/-- A walk `W` is monochromatic under `ρ` if all consecutive arcs share the same color. -/
def IsMonochromaticWalk {D : Digraph V} (ρ : V → V → C) {s t : V}
    (W : ArrowWalk D.AdjHom s t) : Prop :=
  IsHWalk (monochromaticDigraph C) ρ W

/-- A walk `W` is alternating (properly colored) under `ρ` if consecutive arcs have distinct
colors. -/
def IsAlternatingWalk {D : Digraph V} (ρ : V → V → C) {s t : V}
    (W : ArrowWalk D.AdjHom s t) : Prop :=
  IsHWalk (alternatingDigraph C) ρ W

private theorem walkVertex_cons_of_le_aux {D : Digraph V} {u v w : V}
    (p : ArrowWalk D.AdjHom u v) (e : D.AdjHom v w) {i : ℕ} (hi : i ≤ p.length) :
    walkVertex (ArrowWalk.cons p e) i = walkVertex p i := by
  have hlen : (ArrowWalk.vertices p).length = p.length + 1 := by
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      ArrowWalk.length_arrows]
  simp only [walkVertex, ArrowWalk.vertices_cons, List.concat_eq_append,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega : i < (ArrowWalk.vertices p).length),
    List.getElem?_eq_getElem (by omega : i < (ArrowWalk.vertices p).length)]
  rfl

private theorem mem_arrows_iff_exists_walkVertex {D : Digraph V} {s t : V}
    (W : ArrowWalk D.AdjHom s t) (a : (x : V) × (y : V) × D.AdjHom x y) :
    a ∈ W.arrows ↔ ∃ i : ℕ, ∃ _ : i < W.length,
      a.1 = walkVertex W i ∧ a.2.1 = walkVertex W (i + 1) := by
  induction W with
  | nil => simp [ArrowWalk.arrows_nil]
  | @cons b c p e ih =>
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, ha1, ha2⟩ | rfl)
      · refine ⟨i, Nat.lt_succ_of_lt hi, ?_, ?_⟩
        · rwa [walkVertex_cons_of_le_aux p e (le_of_lt hi)]
        · rwa [walkVertex_cons_of_le_aux p e (Nat.succ_le_of_lt hi)]
      · refine ⟨ArrowWalk.length p, Nat.lt_succ_self _, ?_, ?_⟩
        · exact ((walkVertex_cons_of_le_aux p e le_rfl).trans (walkVertex_length p)).symm
        · exact (walkVertex_length (ArrowWalk.cons p e)).symm
    · rintro ⟨i, hi, ha1, ha2⟩
      change i < ArrowWalk.length p + 1 at hi
      by_cases hip : i < ArrowWalk.length p
      · left
        refine ⟨i, hip, ?_, ?_⟩
        · rwa [walkVertex_cons_of_le_aux p e (le_of_lt hip)] at ha1
        · rwa [walkVertex_cons_of_le_aux p e (Nat.succ_le_of_lt hip)] at ha2
      · right
        have hi_eq : i = ArrowWalk.length p := by omega
        subst hi_eq
        have hb : a.1 = b := ha1.trans
          ((walkVertex_cons_of_le_aux p e le_rfl).trans (walkVertex_length p))
        have hc : a.2.1 = c := ha2.trans (walkVertex_length (ArrowWalk.cons p e))
        rcases a with ⟨x, y, hxy⟩
        dsimp only at hb hc
        subst hb; subst hc
        cases Subsingleton.elim hxy e
        rfl

/-- A walk `W` is monochromatic under `ρ` if and only if all arcs along `W` share the same
color. -/
theorem isMonochromaticWalk_iff_forall_eq {D : Digraph V} {ρ : V → V → C} {s t : V}
    {W : ArrowWalk D.AdjHom s t} :
    IsMonochromaticWalk ρ W ↔
      ∀ i < W.length, ∀ j < W.length,
        ρ (walkVertex W i) (walkVertex W (i + 1)) = ρ (walkVertex W j) (walkVertex W (j + 1)) := by
  constructor
  · intro hW
    have hstep : ∀ k : ℕ, k + 1 < W.length →
        ρ (walkVertex W 0) (walkVertex W 1) = ρ (walkVertex W (k + 1)) (walkVertex W (k + 2)) := by
      intro k hk
      induction k with
      | zero =>
        by_cases hst : s = t
        · subst hst
          have hnot := (mem_walkObstructionFinset_of_eq rfl W).not.mp
            (by rw [isHWalk_iff.mp hW]; exact Finset.notMem_empty 1)
          have hp : predMod W.length 1 = 0 := by rw [predMod_def]; simp
          have hs : walkVertex W (succMod W.length 1) = walkVertex W 2 := by
            rw [succMod_def]
            split_ifs with hlast
            · exact (walkVertex_zero W).trans
                ((walkVertex_length W).symm.trans (congrArg (walkVertex W) hlast.symm))
            · rfl
          rw [hp, hs] at hnot
          by_contra hne
          exact hnot ⟨hk, hne⟩
        · have hnot := (mem_walkObstructionFinset_of_ne hst W).not.mp
            (by rw [isHWalk_iff.mp hW]; exact Finset.notMem_empty 1)
          by_contra hne
          exact hnot ⟨le_rfl, hk, hne⟩
      | succ k ih =>
        have hprev := ih (by omega)
        have hadj_eq : ρ (walkVertex W (k + 1)) (walkVertex W (k + 2)) =
            ρ (walkVertex W (k + 2)) (walkVertex W (k + 3)) := by
          by_cases hst : s = t
          · subst hst
            have hnot := (mem_walkObstructionFinset_of_eq rfl W).not.mp
              (by rw [isHWalk_iff.mp hW]; exact Finset.notMem_empty (k + 2))
            have hp : predMod W.length (k + 2) = k + 1 := by rw [predMod_def]; simp
            have hs : walkVertex W (succMod W.length (k + 2)) = walkVertex W (k + 3) := by
              rw [succMod_def]
              split_ifs with hlast
              · exact (walkVertex_zero W).trans
                  ((walkVertex_length W).symm.trans (congrArg (walkVertex W) hlast.symm))
              · rfl
            rw [hp, hs] at hnot
            by_contra hne
            exact hnot ⟨hk, hne⟩
          · have hnot := (mem_walkObstructionFinset_of_ne hst W).not.mp
              (by rw [isHWalk_iff.mp hW]; exact Finset.notMem_empty (k + 2))
            by_contra hne
            exact hnot ⟨by omega, hk, hne⟩
        exact hprev.trans hadj_eq
    have h0 : ∀ i < W.length,
        ρ (walkVertex W 0) (walkVertex W 1) = ρ (walkVertex W i) (walkVertex W (i + 1)) := by
      intro i hi
      rcases i with _ | k
      · rfl
      · exact hstep k hi
    intro i hi j hj
    exact (h0 i hi).symm.trans (h0 j hj)
  · intro hall
    rw [IsMonochromaticWalk, isHWalk_iff]
    by_cases hst : s = t
    · subst hst
      ext i
      rw [mem_walkObstructionFinset_of_eq rfl W]
      simp only [Finset.notMem_empty, iff_false, not_and, not_not]
      intro hi
      have hlen : 1 ≤ W.length := by omega
      have h1 : ∃ p < W.length,
          (walkVertex W (predMod W.length i), walkVertex W i) =
            (walkVertex W p, walkVertex W (p + 1)) := by
        rw [predMod_def]
        split_ifs with hi0
        · subst hi0
          refine ⟨W.length - 1, by omega, Prod.ext rfl ?_⟩
          exact (walkVertex_zero W).trans
            ((walkVertex_length W).symm.trans
              (congrArg (walkVertex W) (Nat.sub_add_cancel hlen).symm))
        · refine ⟨i - 1, by omega, Prod.ext rfl ?_⟩
          exact congrArg (walkVertex W) (Nat.sub_add_cancel (by omega)).symm
      have h2 : (walkVertex W i, walkVertex W (succMod W.length i)) =
          (walkVertex W i, walkVertex W (i + 1)) := by
        rw [succMod_def]
        split_ifs with hlast
        · refine Prod.ext rfl ?_
          exact (walkVertex_zero W).trans
            ((walkVertex_length W).symm.trans (congrArg (walkVertex W) hlast.symm))
        · rfl
      obtain ⟨p, hp, hp_eq⟩ := h1
      have hp1 : walkVertex W (predMod W.length i) = walkVertex W p := congrArg Prod.fst hp_eq
      have hp2 : walkVertex W i = walkVertex W (p + 1) := congrArg Prod.snd hp_eq
      have hs2 : walkVertex W (succMod W.length i) = walkVertex W (i + 1) := congrArg Prod.snd h2
      change ρ (walkVertex W (predMod W.length i)) (walkVertex W i) =
        ρ (walkVertex W i) (walkVertex W (succMod W.length i))
      rw [hp1, hs2]
      conv_lhs => rw [hp2]
      exact hall p hp i hi
    · ext i
      rw [mem_walkObstructionFinset_of_ne hst W]
      simp only [Finset.notMem_empty, iff_false, not_and, not_not]
      intro hi1 hil
      change ρ (walkVertex W (i - 1)) (walkVertex W i) =
        ρ (walkVertex W i) (walkVertex W (i + 1))
      have heq := hall (i - 1) (by omega) i hil
      rwa [Nat.sub_add_cancel hi1] at heq

/-- Any walk `P` whose arrows form a subset of the arrows of a monochromatic walk `W` is
monochromatic. -/
theorem IsMonochromaticWalk.of_arrows_subset {D : Digraph V} {ρ : V → V → C}
    {s₁ t₁ s₂ t₂ : V} {P : ArrowWalk D.AdjHom s₁ t₁} {W : ArrowWalk D.AdjHom s₂ t₂}
    (hsub : P.arrows ⊆ W.arrows) (hW : IsMonochromaticWalk ρ W) :
    IsMonochromaticWalk ρ P := by
  rw [isMonochromaticWalk_iff_forall_eq] at hW ⊢
  intro i hi j hj
  let ai : (x : V) × (y : V) × D.AdjHom x y :=
    ⟨walkVertex P i, ⟨walkVertex P (i + 1), ⟨walkVertex_adj_succ P hi⟩⟩⟩
  let aj : (x : V) × (y : V) × D.AdjHom x y :=
    ⟨walkVertex P j, ⟨walkVertex P (j + 1), ⟨walkVertex_adj_succ P hj⟩⟩⟩
  have hai : ai ∈ W.arrows := hsub ((mem_arrows_iff_exists_walkVertex P ai).mpr ⟨i, hi, rfl, rfl⟩)
  have haj : aj ∈ W.arrows := hsub ((mem_arrows_iff_exists_walkVertex P aj).mpr ⟨j, hj, rfl, rfl⟩)
  obtain ⟨i', hi', h1i, h2i⟩ := (mem_arrows_iff_exists_walkVertex W ai).mp hai
  obtain ⟨j', hj', h1j, h2j⟩ := (mem_arrows_iff_exists_walkVertex W aj).mp haj
  dsimp only [ai, aj] at h1i h2i h1j h2j
  rw [h1i, h2i, h1j, h2j]
  exact hW i' hi' j' hj'

/-- A subset `K : Set V` is a kernel by monochromatic paths under `ρ` if no two distinct vertices
in `K` are joined by a monochromatic simple path and every vertex outside `K` admits a
monochromatic simple path into `K`. -/
def IsKernelByMonochromaticPaths (D : Digraph V) (ρ : V → V → C) (K : Set V) : Prop :=
  (∀ ⦃u : V⦄, u ∈ K → ∀ ⦃v : V⦄, v ∈ K → u ≠ v →
    ∀ P : ArrowWalk D.AdjHom u v, P.IsPath → ¬ IsMonochromaticWalk ρ P) ∧
  (∀ ⦃v : V⦄, v ∉ K → ∃ s ∈ K, ∃ P : ArrowWalk D.AdjHom v s,
    P.IsPath ∧ IsMonochromaticWalk ρ P)

lemma isKernelByMonochromaticPaths_def (D : Digraph V) (ρ : V → V → C) (K : Set V) :
    IsKernelByMonochromaticPaths D ρ K =
      ((∀ ⦃u : V⦄, u ∈ K → ∀ ⦃v : V⦄, v ∈ K → u ≠ v →
        ∀ P : ArrowWalk D.AdjHom u v, P.IsPath → ¬ IsMonochromaticWalk ρ P) ∧
       (∀ ⦃v : V⦄, v ∉ K → ∃ s ∈ K, ∃ P : ArrowWalk D.AdjHom v s,
        P.IsPath ∧ IsMonochromaticWalk ρ P)) := rfl

@[grind =] theorem isKernelByMonochromaticPaths_iff {D : Digraph V} {ρ : V → V → C} {K : Set V} :
    IsKernelByMonochromaticPaths D ρ K ↔
      (∀ ⦃u : V⦄, u ∈ K → ∀ ⦃v : V⦄, v ∈ K → u ≠ v →
        ∀ P : ArrowWalk D.AdjHom u v, P.IsPath → ¬ IsMonochromaticWalk ρ P) ∧
      (∀ ⦃v : V⦄, v ∉ K → ∃ s ∈ K, ∃ P : ArrowWalk D.AdjHom v s,
        P.IsPath ∧ IsMonochromaticWalk ρ P) := .rfl

/-- A subset `K : Set V` is a kernel by alternating walks under `ρ` if no two distinct vertices
in `K` are joined by an alternating walk and every vertex outside `K` admits an alternating walk
into `K`. -/
def IsKernelByAlternatingWalks (D : Digraph V) (ρ : V → V → C) (K : Set V) : Prop :=
  (∀ ⦃u : V⦄, u ∈ K → ∀ ⦃v : V⦄, v ∈ K → u ≠ v →
    ∀ W : ArrowWalk D.AdjHom u v, ¬ IsAlternatingWalk ρ W) ∧
  (∀ ⦃v : V⦄, v ∉ K → ∃ s ∈ K, ∃ W : ArrowWalk D.AdjHom v s, IsAlternatingWalk ρ W)

lemma isKernelByAlternatingWalks_def (D : Digraph V) (ρ : V → V → C) (K : Set V) :
    IsKernelByAlternatingWalks D ρ K =
      ((∀ ⦃u : V⦄, u ∈ K → ∀ ⦃v : V⦄, v ∈ K → u ≠ v →
        ∀ W : ArrowWalk D.AdjHom u v, ¬ IsAlternatingWalk ρ W) ∧
       (∀ ⦃v : V⦄, v ∉ K → ∃ s ∈ K, ∃ W : ArrowWalk D.AdjHom v s, IsAlternatingWalk ρ W)) := rfl

@[grind =] theorem isKernelByAlternatingWalks_iff {D : Digraph V} {ρ : V → V → C} {K : Set V} :
    IsKernelByAlternatingWalks D ρ K ↔
      (∀ ⦃u : V⦄, u ∈ K → ∀ ⦃v : V⦄, v ∈ K → u ≠ v →
        ∀ W : ArrowWalk D.AdjHom u v, ¬ IsAlternatingWalk ρ W) ∧
      (∀ ⦃v : V⦄, v ∉ K → ∃ s ∈ K, ∃ W : ArrowWalk D.AdjHom v s, IsAlternatingWalk ρ W) := .rfl

/-- For `H = monochromaticDigraph C`, a `(2, 1, H)`-kernel by walks is characterized by absence of
monochromatic walks between distinct kernel vertices and monochromatic walk absorbency. -/
theorem isHKernelByWalks_monochromatic_iff {D : Digraph V} {ρ : V → V → C} {K : Set V} :
    IsHKernelByWalks D (monochromaticDigraph C) ρ K ↔
      (∀ ⦃u : V⦄, u ∈ K → ∀ ⦃v : V⦄, v ∈ K → u ≠ v →
        ∀ W : ArrowWalk D.AdjHom u v, ¬ IsMonochromaticWalk ρ W) ∧
      (∀ ⦃v : V⦄, v ∉ K → ∃ s ∈ K, ∃ W : ArrowWalk D.AdjHom v s, IsMonochromaticWalk ρ W) := by
  rw [isHKernelByWalks_iff, isKLHKernelByWalks_iff, isKIndepByHWalks_iff, isLAbsorbentByHWalks_iff]
  simp only [le_rfl, true_and, IsMonochromaticWalk, isHWalk_iff]
  refine and_congr
    (forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall_congr' fun huv ↦
      forall_congr' fun W ↦ ?_)
    (forall₂_congr fun v hv ↦ exists_congr fun s ↦ and_congr_right fun hs ↦
      exists_congr fun W ↦ ?_)
  · rw [hLength_of_ne _ ρ huv W, ← Finset.card_eq_zero]; omega
  · have hvs : v ≠ s := fun heq ↦ hv (heq ▸ hs)
    rw [hLength_of_ne _ ρ hvs W, ← Finset.card_eq_zero]; omega

/-- For `H = monochromaticDigraph C`, a `(2, 1, H)`-kernel by walks coincides with a kernel by
monochromatic paths (`IsKernelByMonochromaticPaths`). -/
theorem isHKernelByWalks_monochromatic_iff_isKernelByMonochromaticPaths
    {D : Digraph V} {ρ : V → V → C} {K : Set V} :
    IsHKernelByWalks D (monochromaticDigraph C) ρ K ↔ IsKernelByMonochromaticPaths D ρ K := by
  rw [isHKernelByWalks_monochromatic_iff, isKernelByMonochromaticPaths_iff]
  refine and_congr
    (forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall_congr' fun _ ↦ ?_)
    (forall₂_congr fun v _ ↦ exists_congr fun s ↦ and_congr_right fun _ ↦ ?_)
  · refine ⟨fun h P _ ↦ h P, fun h W hW ↦ ?_⟩
    obtain ⟨P, hP_path, hsub⟩ := W.exists_isPath_arrows_subset
    exact h P hP_path (hW.of_arrows_subset hsub)
  · refine ⟨fun ⟨W, hW⟩ ↦ ?_, fun ⟨P, _, hP⟩ ↦ ⟨P, hP⟩⟩
    obtain ⟨P, hP_path, hsub⟩ := W.exists_isPath_arrows_subset
    exact ⟨P, hP_path, hW.of_arrows_subset hsub⟩

/-- For `H = alternatingDigraph C`, a `(2, 1, H)`-kernel by walks coincides with a kernel by
alternating walks (`IsKernelByAlternatingWalks`). -/
theorem isHKernelByWalks_alternating_iff_isKernelByAlternatingWalks
    {D : Digraph V} {ρ : V → V → C} {K : Set V} :
    IsHKernelByWalks D (alternatingDigraph C) ρ K ↔ IsKernelByAlternatingWalks D ρ K := by
  rw [isHKernelByWalks_iff, isKLHKernelByWalks_iff, isKIndepByHWalks_iff, isLAbsorbentByHWalks_iff,
    isKernelByAlternatingWalks_iff]
  simp only [le_rfl, true_and, IsAlternatingWalk, isHWalk_iff]
  refine and_congr
    (forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall_congr' fun huv ↦
      forall_congr' fun W ↦ ?_)
    (forall₂_congr fun v hv ↦ exists_congr fun s ↦ and_congr_right fun hs ↦
      exists_congr fun W ↦ ?_)
  · rw [hLength_of_ne _ ρ huv W, ← Finset.card_eq_zero]; omega
  · have hvs : v ≠ s := fun heq ↦ hv (heq ▸ hs)
    rw [hLength_of_ne _ ρ hvs W, ← Finset.card_eq_zero]; omega

end WalkObstructionsAndKernels

/-! ### 4. Section 2 Background Lemmas -/
section SectionTwoLemmas
variable {V C : Type*}

/-- If `D` has no isolated vertices and `K` is a kernel by paths in `D`, then every vertex `x ∈ K`
has at least one incoming arc in `D`. -/
theorem isPathKernel_exists_inDegree_ne_zero {D : Digraph V} (hD : ∀ v : V, ¬ D.IsIsolatedVertex v)
    {K : Set V} (hK : D.IsPathKernel K) {x : V} (hx : x ∈ K) :
    ∃ u : V, D.Adj u x :=
  hK.exists_adj_in_of_not_isIsolatedVertex hD hx

/-- Every symmetric digraph `D` admits a `k`-kernel for every `k ≥ 2`, and every maximal
`k`-independent set in `D` is a `k`-kernel. -/
theorem isSymmetric_exists_kKernel {D : Digraph V} (hD : D.IsSymmetric) {k : ℕ} (hk : 2 ≤ k) :
    (∀ K : Set V, D.IsMaximalKIndep k K → D.IsKKernel k K) ∧ ∃ K : Set V, D.IsKKernel k K :=
  ⟨fun _ hK ↦ hD.isKKernel_of_isMaximalKIndep hK, hD.exists_isKKernel hk⟩

/-- If `D` is a symmetric digraph and `k, l ∈ ℕ` satisfy `2 ≤ k` and `k - 1 ≤ l`, then `D` admits
a `(k, l)`-kernel. -/
theorem isSymmetric_exists_klKernel {D : Digraph V} (hD : D.IsSymmetric) {k l : ℕ}
    (hk : 2 ≤ k) (hl : k - 1 ≤ l) : ∃ K : Set V, D.IsKLKernel k l K :=
  hD.exists_isKLKernel hk hl

/-- Every walk in an `H`-digraph `(D, ρ)` is an `H`-walk (`O_H(W) = ∅`). -/
theorem IsHDigraph.isHWalk {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    (hD : IsHDigraph D H ρ) {s t : V} (W : ArrowWalk D.AdjHom s t) : IsHWalk H ρ W := by
  by_cases hst : s = t
  · ext i; rw [mem_walkObstructionFinset_of_eq hst W]; simp only [Finset.notMem_empty, iff_false,
      not_and, not_not]
    intro hi
    have hn : 1 ≤ W.length := by omega
    have hadj_prev : D.Adj (walkVertex W (predMod W.length i)) (walkVertex W i) := by
      by_cases hi0 : i = 0
      · subst hi0; simp only [predMod, ↓reduceIte]
        have hlen : (W.length - 1) + 1 = W.length := Nat.sub_add_cancel hn
        have heq0 : walkVertex W 0 = walkVertex W W.length := by
          rw [walkVertex_zero, walkVertex_length, hst]
        rw [heq0]; conv_rhs => rw [← hlen]
        exact walkVertex_adj_succ W (Nat.sub_lt hn Nat.zero_lt_one)
      · simp only [predMod, hi0, ↓reduceIte]
        conv_rhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)]
        exact walkVertex_adj_succ W (by omega)
    have hadj_next : D.Adj (walkVertex W i) (walkVertex W (succMod W.length i)) := by
      by_cases hil : i + 1 = W.length
      · simp only [succMod, hil, ↓reduceIte]
        have heq0 : walkVertex W 0 = walkVertex W (i + 1) := by
          rw [walkVertex_zero, hil, walkVertex_length, hst]
        rw [heq0]; exact walkVertex_adj_succ W hi
      · simp only [succMod, hil, ↓reduceIte]; exact walkVertex_adj_succ W hi
    exact hD hadj_prev hadj_next
  · ext i; rw [mem_walkObstructionFinset_of_ne hst W]; simp only [Finset.notMem_empty, iff_false,
      not_and, not_not]
    intro hi1 hil
    have hadj_prev : D.Adj (walkVertex W (i - 1)) (walkVertex W i) := by
      conv_rhs => rw [← Nat.sub_add_cancel hi1]
      exact walkVertex_adj_succ W (by omega)
    exact hD hadj_prev (walkVertex_adj_succ W hil)

/-- If `D` is an `H`-digraph, then every kernel by paths in `D` is a `(k, l, H)`-kernel by walks
in `D` for every `k ≥ 2` and `l ≥ 1`. -/
theorem IsHDigraph.isKLHKernelByWalks_of_isPathKernel {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} (hD : IsHDigraph D H ρ) {K : Set V} (hK : D.IsPathKernel K)
    {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) :
    IsKLHKernelByWalks D H ρ k l K := by
  refine ⟨⟨hk, fun u hu v hv huv W ↦ ?_⟩, ⟨hl, fun v hv ↦ ?_⟩⟩
  · exact (hK.isIndepByPaths hu hv huv (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨W⟩)).elim
  · obtain ⟨s, hs, ⟨W⟩⟩ :=
      Digraph.isAbsorbentByPaths_iff_nonempty_arrowWalk.mp hK.isAbsorbentByPaths hv
    have hvs : v ≠ s := fun heq ↦ hv (heq ▸ hs)
    refine ⟨s, hs, W, ?_⟩
    rw [(hD.isHWalk W).hLength_eq_one_of_ne hvs]
    exact hl

/-- Map a walk in `D.induce U` into `D`, preserving `H`-length under `restrictColor ρ U`. -/
def mapInduceArrowWalk {D : Digraph V} {U : Set V} {x y : U}
    (W : ArrowWalk (D.induce U).AdjHom x y) : ArrowWalk D.AdjHom x.1 y.1 :=
  (Digraph.Copy.induce D U).toHom.mapArrowWalk W

theorem walkVertex_mapInduceArrowWalk {D : Digraph V} {U : Set V} {x y : U}
    (W : ArrowWalk (D.induce U).AdjHom x y) (i : ℕ) :
    walkVertex (mapInduceArrowWalk W) i = (walkVertex W i).1 := by
  have hverts : (mapInduceArrowWalk W).vertices = W.vertices.map Subtype.val :=
    (Digraph.Copy.induce D U).toHom.vertices_mapArrowWalk W
  simp only [walkVertex, hverts, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W.vertices[i]? <;> rfl

theorem hLength_mapInduceArrowWalk {D : Digraph V} {H : Digraph C} {ρ : V → V → C} {U : Set V}
    {x y : U} (W : ArrowWalk (D.induce U).AdjHom x y) :
    hLength H ρ (mapInduceArrowWalk W) = hLength H (restrictColor ρ U) W := by
  have hlen : (mapInduceArrowWalk W).length = W.length :=
    (Digraph.Copy.induce D U).toHom.length_mapArrowWalk W
  have hobs : walkObstructionFinset H ρ (mapInduceArrowWalk W) =
      walkObstructionFinset H (restrictColor ρ U) W := by
    by_cases hxy : x = y
    · have hxy1 : x.1 = y.1 := congrArg Subtype.val hxy
      ext i
      rw [mem_walkObstructionFinset_of_eq hxy1, mem_walkObstructionFinset_of_eq hxy, hlen,
        walkVertex_mapInduceArrowWalk, walkVertex_mapInduceArrowWalk,
        walkVertex_mapInduceArrowWalk]
      rfl
    · have hxy1 : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      ext i
      rw [mem_walkObstructionFinset_of_ne hxy1, mem_walkObstructionFinset_of_ne hxy, hlen,
        walkVertex_mapInduceArrowWalk, walkVertex_mapInduceArrowWalk,
        walkVertex_mapInduceArrowWalk]
      rfl
  by_cases hxy : x = y
  · rw [hLength_of_eq H ρ (congrArg Subtype.val hxy), hLength_of_eq H _ hxy, hobs]
  · rw [hLength_of_ne H ρ (fun h ↦ hxy (Subtype.ext h)), hLength_of_ne H _ hxy, hobs]

private theorem mem_nonIsolatedSet_of_adj_left {D : Digraph V} {u v : V} (h : D.Adj u v) :
    u ∈ D.nonIsolatedSet :=
  Digraph.mem_nonIsolatedSet_iff.mpr fun hiso ↦ (Digraph.isIsolatedVertex_iff.mp hiso v).1 h

private theorem mem_nonIsolatedSet_of_adj_right {D : Digraph V} {u v : V} (h : D.Adj u v) :
    v ∈ D.nonIsolatedSet :=
  Digraph.mem_nonIsolatedSet_iff.mpr fun hiso ↦ (Digraph.isIsolatedVertex_iff.mp hiso u).2 h

private theorem mem_nonIsolatedSet_of_mem_vertices {D : Digraph V} {s t : V}
    (W : ArrowWalk D.AdjHom s t) (hlen : 1 ≤ W.length) {z : V} (hz : z ∈ W.vertices) :
    z ∈ D.nonIsolatedSet := by
  induction W with
  | nil => simp at hlen
  | @cons b c p e ih =>
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with hzp | rfl
    · cases p with
      | nil =>
        simp only [ArrowWalk.vertices_nil, List.mem_cons, List.not_mem_nil, or_false] at hzp
        subst hzp; exact mem_nonIsolatedSet_of_adj_left e.down
      | @cons b' c' p' e' =>
        exact ih (by simp) hzp
    · exact mem_nonIsolatedSet_of_adj_right e.down

/-- Every walk in `D` between two distinct non-isolated vertices `u ≠ v` stays entirely inside
`D.nonIsolatedSet`, lifting to a walk in `D.induce D.nonIsolatedSet` of equal `H`-length. -/
theorem exists_induce_nonIsolatedSet_walk_of_ne {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {u v : D.nonIsolatedSet} (huv : u ≠ v) (W : ArrowWalk D.AdjHom u.1 v.1) :
    ∃ W' : ArrowWalk (D.induce D.nonIsolatedSet).AdjHom u v,
      hLength H (restrictColor ρ D.nonIsolatedSet) W' = hLength H ρ W := by
  have hlen : 1 ≤ W.length := by
    by_contra h0
    have hlen0 : W.length = 0 := by omega
    exact huv (Subtype.ext (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u.1 v.1 W hlen0))
  have hmem : ∀ z ∈ W.vertices, z ∈ D.nonIsolatedSet :=
    fun _ hz ↦ mem_nonIsolatedSet_of_mem_vertices W hlen hz
  suffices hlift : ∀ {y : V} (hy : y ∈ D.nonIsolatedSet) (P : ArrowWalk D.AdjHom u.1 y),
      (∀ z ∈ P.vertices, z ∈ D.nonIsolatedSet) →
      ∃ P' : ArrowWalk (D.induce D.nonIsolatedSet).AdjHom u ⟨y, hy⟩,
        mapInduceArrowWalk P' = P by
    obtain ⟨W', hW'⟩ := hlift v.2 W hmem
    exact ⟨W', by rw [← hLength_mapInduceArrowWalk, hW']⟩
  intro y hy P hP
  induction P with
  | nil => exact ⟨.nil u, rfl⟩
  | @cons b c p e ih =>
    have hp : ∀ z ∈ ArrowWalk.vertices p, z ∈ D.nonIsolatedSet := fun z hz ↦ hP z (by
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]; exact .inl hz)
    have hb : b ∈ D.nonIsolatedSet := hp b (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ p)
    obtain ⟨p', hp'⟩ := ih hb hp
    refine ⟨ArrowWalk.cons p' ⟨Digraph.induce_adj.mpr e.down⟩, ?_⟩
    rw [mapInduceArrowWalk, Digraph.Hom.mapArrowWalk_def,
      @Prefunctor.mapPath_cons _ ⟨(D.induce D.nonIsolatedSet).AdjHom⟩ _ ⟨D.AdjHom⟩]
    exact congrArg (fun q ↦ ArrowWalk.cons q e) hp'

/-- Let `W = {x ∈ V(D) | d(x) = 0}` be the set of isolated vertices of `D`, and let `2 ≤ k`,
`1 ≤ l`. If `K` is a `(k, l, H)`-kernel by walks in `D - W` (`D.induce D.nonIsolatedSet`), then
`(Subtype.val '' K) ∪ {x | D.IsIsolatedVertex x}` is a `(k, l, H)`-kernel by walks in `D`. -/
theorem isKLHKernelByWalks_union_isolated_of_induce {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) {K : Set D.nonIsolatedSet}
    (hK : IsKLHKernelByWalks (D.induce D.nonIsolatedSet) H
      (restrictColor ρ D.nonIsolatedSet) k l K) :
    IsKLHKernelByWalks D H ρ k l ((Subtype.val '' K) ∪ {x : V | D.IsIsolatedVertex x}) := by
  refine ⟨⟨hk, fun u hu v hv huv W ↦ ?_⟩, ⟨hl, fun x hx ↦ ?_⟩⟩
  · have hlen : 1 ≤ W.length := by
      by_contra h0
      have hlen0 : W.length = 0 := by omega
      exact huv (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u v W hlen0)
    have hu_noniso : ¬ D.IsIsolatedVertex u :=
      Digraph.mem_nonIsolatedSet_iff.mp (mem_nonIsolatedSet_of_mem_vertices W hlen
        (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ W))
    have hv_noniso : ¬ D.IsIsolatedVertex v :=
      Digraph.mem_nonIsolatedSet_iff.mp (mem_nonIsolatedSet_of_mem_vertices W hlen
        (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ W))
    have huK : (⟨u, Digraph.mem_nonIsolatedSet_iff.mpr hu_noniso⟩ : D.nonIsolatedSet) ∈ K := by
      rcases hu with ⟨u', hu', hu_eq⟩ | hu_iso
      · have : u' = ⟨u, Digraph.mem_nonIsolatedSet_iff.mpr hu_noniso⟩ := Subtype.ext hu_eq
        exact this ▸ hu'
      · exact (hu_noniso hu_iso).elim
    have hvK : (⟨v, Digraph.mem_nonIsolatedSet_iff.mpr hv_noniso⟩ : D.nonIsolatedSet) ∈ K := by
      rcases hv with ⟨v', hv', hv_eq⟩ | hv_iso
      · have : v' = ⟨v, Digraph.mem_nonIsolatedSet_iff.mpr hv_noniso⟩ := Subtype.ext hv_eq
        exact this ▸ hv'
      · exact (hv_noniso hv_iso).elim
    obtain ⟨W', hW'⟩ := exists_induce_nonIsolatedSet_walk_of_ne
      (u := ⟨u, Digraph.mem_nonIsolatedSet_iff.mpr hu_noniso⟩)
      (v := ⟨v, Digraph.mem_nonIsolatedSet_iff.mpr hv_noniso⟩)
      (fun h ↦ huv (congrArg Subtype.val h)) W
    rw [← hW']
    exact hK.1.2 huK hvK (fun h ↦ huv (congrArg Subtype.val h)) W'
  · have hx_noniso : ¬ D.IsIsolatedVertex x := fun hiso ↦ hx (.inr hiso)
    have hxK : (⟨x, Digraph.mem_nonIsolatedSet_iff.mpr hx_noniso⟩ : D.nonIsolatedSet) ∉ K :=
      fun hmem ↦ hx (.inl ⟨_, hmem, rfl⟩)
    obtain ⟨s, hsK, W', hW'⟩ := hK.2.2 hxK
    refine ⟨s.1, .inl ⟨s, hsK, rfl⟩, mapInduceArrowWalk W', ?_⟩
    rw [hLength_mapInduceArrowWalk]; exact hW'

end SectionTwoLemmas

end Papers.arxiv_2105_00044
