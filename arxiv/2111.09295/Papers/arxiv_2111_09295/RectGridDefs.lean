module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09295.PathComplex1D

import Mathlib.Tactic

/-!
# 2D Cubulated Rectangles and Directional Neighborhoods

This module constructs 2D cubulated integer rectangles `[a, d] × [e, f]` as Cartesian products of
1D path cubical complexes `(pathComplex a d).prod (pathComplex e f)` in `{false, true} ^ (ℕ ⊕ ℕ)`,
defines directional `(r_x, r_y)`-neighborhoods `rectNbhd` (`P[a, b]`), and proves exact algebraic
laws for joins, meets, isotropic stars/neighborhoods, directional neighborhoods, and finiteness
from Sections 3 and 4 of Lenseth and Goldfarb, *"Merging discrete Morse vector fields: a case of
stubborn geometric parallelization"*, `arXiv:2111.09295v2`, under standard Lean axioms.

## Main declarations

- **2D cubulated rectangles and cells**:
  `rectVertex`, `rectHorizEdge`, `rectVertEdge`, `rectCell2D`, `rectComplex`,
  `rectComplex_eq_prod`, `mem_vertexSet_rectComplex_iff`, `rectComplex_cells_finite`.
- **Algebraic decomposition, isotropic neighborhoods, and directional neighborhoods**:
  `rectComplex_sup_horiz`, `rectComplex_sup_vert`, `rectComplex_inf`,
  `cubicalNbhd_rectComplex`, `cubicalStar_point_rectComplex`, `cubicalHorizStar`,
  `cubicalVertStar`, `cubicalHorizNbhd`, `cubicalVertNbhd`, `rectNbhd`, `rectNbhd_prod`,
  `rectNbhd_diag_eq_cubicalNbhd_prod`, and `rectNbhd_rectComplex`.

## Source correspondence

- Section 3 (`stubbornly.tex`, lines 789–803): `rectComplex`.
- Section 4 directional neighborhood `P[a, b]` (`stubbornly.tex`, line 819):
  `rectNbhd`, `rectNbhd_prod`, `rectNbhd_rectComplex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_09295

section RectGridDefs

/-- Canonical vertex `(i, j)` of the 2D integer grid in `{false, true} ^ (ℕ ⊕ ℕ)`. -/
def rectVertex (i j : ℕ) : ℕ ⊕ ℕ → Bool := Sum.elim (pathVertex i) (pathVertex j)

theorem rectVertex_def (i j : ℕ) : rectVertex i j = Sum.elim (pathVertex i) (pathVertex j) := by
  rfl

@[simp]
theorem rectVertex_inl (i j k : ℕ) : rectVertex i j (Sum.inl k) = pathVertex i k := by rfl

@[simp]
theorem rectVertex_inr (i j k : ℕ) : rectVertex i j (Sum.inr k) = pathVertex j k := by rfl

theorem rectVertex_injective : Function.Injective2 rectVertex := by
  intro i₁ j₁ i₂ j₂ h
  refine ⟨pathVertex_injective (funext fun k ↦ congrFun h (Sum.inl k)),
    pathVertex_injective (funext fun k ↦ congrFun h (Sum.inr k))⟩

@[simp]
theorem rectVertex_inj_iff {i₁ j₁ i₂ j₂ : ℕ} :
    rectVertex i₁ j₁ = rectVertex i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ rectVertex_injective h, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

/-- Horizontal `1`-cell `[i, i + 1] × {j}` in `{false, true} ^ (ℕ ⊕ ℕ)`. -/
def rectHorizEdge (i j : ℕ) : Subcube (ℕ ⊕ ℕ) :=
  Subcube.sumEquivProd.symm (pathEdge i, Subcube.vertex (pathVertex j))

/-- Vertical `1`-cell `{i} × [j, j + 1]` in `{false, true} ^ (ℕ ⊕ ℕ)`. -/
def rectVertEdge (i j : ℕ) : Subcube (ℕ ⊕ ℕ) :=
  Subcube.sumEquivProd.symm (Subcube.vertex (pathVertex i), pathEdge j)

/-- Unit `2`-cell (pixel) `[i, i + 1] × [j, j + 1]` in `{false, true} ^ (ℕ ⊕ ℕ)`. -/
def rectCell2D (i j : ℕ) : Subcube (ℕ ⊕ ℕ) :=
  Subcube.sumEquivProd.symm (pathEdge i, pathEdge j)

theorem rectHorizEdge_def (i j : ℕ) :
    rectHorizEdge i j = Subcube.sumEquivProd.symm (pathEdge i, Subcube.vertex (pathVertex j)) := by
  rfl

theorem rectVertEdge_def (i j : ℕ) :
    rectVertEdge i j = Subcube.sumEquivProd.symm (Subcube.vertex (pathVertex i), pathEdge j) := by
  rfl

theorem rectCell2D_def (i j : ℕ) :
    rectCell2D i j = Subcube.sumEquivProd.symm (pathEdge i, pathEdge j) := by rfl

theorem rectCell2D_isFiniteDim (i j : ℕ) : (rectCell2D i j).IsFiniteDim := by
  rw [rectCell2D_def, Subcube.isFiniteDim_sumEquivProd_iff, OrderIso.apply_symm_apply]
  exact ⟨pathEdge_isFiniteDim i, pathEdge_isFiniteDim j⟩

@[simp]
theorem rectCell2D_dim (i j : ℕ) : (rectCell2D i j).dim = 2 := by
  rw [rectCell2D_def, (pathEdge_isFiniteDim i).dim_sumEquivProd_symm (pathEdge_isFiniteDim j),
    pathEdge_dim, pathEdge_dim]

@[simp]
theorem rectHorizEdge_dim (i j : ℕ) : (rectHorizEdge i j).dim = 1 := by
  rw [rectHorizEdge_def,
    (pathEdge_isFiniteDim i).dim_sumEquivProd_symm (Subcube.isFiniteDim_vertex _),
    pathEdge_dim, Subcube.dim_vertex]

@[simp]
theorem rectVertEdge_dim (i j : ℕ) : (rectVertEdge i j).dim = 1 := by
  rw [rectVertEdge_def,
    (Subcube.isFiniteDim_vertex _).dim_sumEquivProd_symm (pathEdge_isFiniteDim j),
    Subcube.dim_vertex, pathEdge_dim, zero_add]

theorem rectCell2D_injective : Function.Injective2 rectCell2D := by
  intro i₁ j₁ i₂ j₂ h
  have hp := Subcube.sumEquivProd.symm.injective h
  exact ⟨pathEdge_injective (Prod.mk.inj hp).1, pathEdge_injective (Prod.mk.inj hp).2⟩

@[simp]
theorem rectCell2D_inj_iff {i₁ j₁ i₂ j₂ : ℕ} :
    rectCell2D i₁ j₁ = rectCell2D i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨fun h ↦ rectCell2D_injective h, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

/-- The 2D cubulated rectangle `[a, d] × [e, f]` on `{false, true} ^ (ℕ ⊕ ℕ)`, defined as the
Cartesian product `(pathComplex a d).prod (pathComplex e f)`. -/
def rectComplex (a d e f : ℕ) : CubicalComplex (ℕ ⊕ ℕ) :=
  (pathComplex a d).prod (pathComplex e f)

theorem rectComplex_eq_prod (a d e f : ℕ) :
    rectComplex a d e f = (pathComplex a d).prod (pathComplex e f) := by rfl

@[simp]
theorem mem_rectComplex_iff {a d e f : ℕ} {c : Subcube (ℕ ⊕ ℕ)} :
    c ∈ rectComplex a d e f ↔
      (Subcube.sumEquivProd c).1 ∈ pathComplex a d ∧
      (Subcube.sumEquivProd c).2 ∈ pathComplex e f := by
  rw [rectComplex_eq_prod, CubicalComplex.mem_prod_iff]

theorem sumEquivProd_symm_mem_rectComplex_iff {a d e f : ℕ} {c₁ c₂ : Subcube ℕ} :
    Subcube.sumEquivProd.symm (c₁, c₂) ∈ rectComplex a d e f ↔
      c₁ ∈ pathComplex a d ∧ c₂ ∈ pathComplex e f := by
  rw [rectComplex_eq_prod, CubicalComplex.sumEquivProd_symm_mem_prod_iff]

theorem rectCell2D_mem_rectComplex_iff {a d e f i j : ℕ} :
    rectCell2D i j ∈ rectComplex a d e f ↔ (a ≤ i ∧ i < d) ∧ (e ≤ j ∧ j < f) := by
  rw [rectCell2D_def, sumEquivProd_symm_mem_rectComplex_iff, mem_pathComplex_iff,
    mem_pathComplex_iff]
  constructor
  · rintro ⟨(⟨x, _, _, hx⟩ | ⟨x, hax, hxd, hx⟩), (⟨y, _, _, hy⟩ | ⟨y, hey, hyf, hy⟩)⟩
    · exact (vertex_pathVertex_ne_pathEdge x i hx.symm).elim
    · exact (vertex_pathVertex_ne_pathEdge x i hx.symm).elim
    · exact (vertex_pathVertex_ne_pathEdge y j hy.symm).elim
    · obtain rfl := pathEdge_injective hx
      obtain rfl := pathEdge_injective hy
      exact ⟨⟨hax, hxd⟩, ⟨hey, hyf⟩⟩
  · rintro ⟨⟨hai, hid⟩, ⟨hej, hjf⟩⟩
    exact ⟨Or.inr ⟨i, hai, hid, rfl⟩, Or.inr ⟨j, hej, hjf, rfl⟩⟩

theorem mem_vertexSet_rectComplex_iff {a d e f : ℕ} {v : ℕ ⊕ ℕ → Bool} :
    v ∈ (rectComplex a d e f).vertexSet ↔
      ∃ i j : ℕ, a ≤ i ∧ i ≤ d ∧ e ≤ j ∧ j ≤ f ∧ v = rectVertex i j := by
  rw [CubicalComplex.mem_vertexSet_iff,
    show Subcube.vertex v = Subcube.vertex (Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr)) by
      congr 1; ext z; cases z <;> rfl,
    vertex_sumElim_eq_sumEquivProd_symm, sumEquivProd_symm_mem_rectComplex_iff,
    ← CubicalComplex.mem_vertexSet_iff, ← CubicalComplex.mem_vertexSet_iff,
    mem_vertexSet_pathComplex_iff, mem_vertexSet_pathComplex_iff]
  constructor
  · rintro ⟨⟨i, hai, hid, hi⟩, ⟨j, hej, hjf, hj⟩⟩
    refine ⟨i, j, hai, hid, hej, hjf, ?_⟩
    ext z; cases z with
    | inl k => exact congrFun hi k
    | inr k => exact congrFun hj k
  · rintro ⟨i, j, hai, hid, hej, hjf, rfl⟩
    exact ⟨⟨i, hai, hid, rfl⟩, ⟨j, hej, hjf, rfl⟩⟩

theorem pathComplex_cells_finite (a b : ℕ) : (pathComplex a b).cells.Finite := by
  have hsV : ((fun i ↦ Subcube.vertex (pathVertex i)) '' Set.Icc a b).Finite :=
    (Set.finite_Icc a b).image (fun i ↦ Subcube.vertex (pathVertex i))
  have hsE : (pathEdge '' Set.Ico a b).Finite := (Set.finite_Ico a b).image pathEdge
  refine (hsV.union hsE).subset ?_
  rintro c hc
  rw [CubicalComplex.mem_cells_iff, mem_pathComplex_iff] at hc
  rcases hc with ⟨i, hai, hib, rfl⟩ | ⟨i, hai, hib, rfl⟩
  · exact Or.inl ⟨i, ⟨hai, hib⟩, rfl⟩
  · exact Or.inr ⟨i, ⟨hai, hib⟩, rfl⟩

/-- Every 2D cubulated rectangle `rectComplex a d e f` has finitely many cells. -/
theorem rectComplex_cells_finite (a d e f : ℕ) : (rectComplex a d e f).cells.Finite :=
  CubicalComplex.Finite.cells_prod (pathComplex_cells_finite a d) (pathComplex_cells_finite e f)

theorem prod_sup_left {ι κ : Type*} (K₁ K₂ : CubicalComplex ι) (L : CubicalComplex κ) :
    (K₁ ⊔ K₂).prod L = K₁.prod L ⊔ K₂.prod L := by
  ext c; simp only [CubicalComplex.mem_prod_iff, CubicalComplex.mem_sup_iff]; tauto

theorem prod_sup_right {ι κ : Type*} (K : CubicalComplex ι) (L₁ L₂ : CubicalComplex κ) :
    K.prod (L₁ ⊔ L₂) = K.prod L₁ ⊔ K.prod L₂ := by
  ext c; simp only [CubicalComplex.mem_prod_iff, CubicalComplex.mem_sup_iff]; tauto

/-- Horizontal union of overlapping 2D rectangles sharing the vertical range `[e, f]`. -/
theorem rectComplex_sup_horiz {a b c d : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (e f : ℕ) :
    rectComplex a c e f ⊔ rectComplex b d e f = rectComplex a d e f := by
  rw [rectComplex_eq_prod, rectComplex_eq_prod, ← prod_sup_left, pathComplex_sup hab hbc hcd,
    ← rectComplex_eq_prod]

/-- Vertical union of overlapping 2D rectangles sharing the horizontal range `[a, d]`. -/
theorem rectComplex_sup_vert (a d : ℕ) {e g h f : ℕ} (heg : e ≤ g) (hgh : g ≤ h) (hhf : h ≤ f) :
    rectComplex a d e h ⊔ rectComplex a d g f = rectComplex a d e f := by
  rw [rectComplex_eq_prod, rectComplex_eq_prod, ← prod_sup_right, pathComplex_sup heg hgh hhf,
    ← rectComplex_eq_prod]

/-- Intersection of two 2D rectangles is the 2D rectangle of coordinatewise intersections. -/
theorem rectComplex_inf (a₁ d₁ e₁ f₁ a₂ d₂ e₂ f₂ : ℕ) :
    rectComplex a₁ d₁ e₁ f₁ ⊓ rectComplex a₂ d₂ e₂ f₂ =
      rectComplex (max a₁ a₂) (min d₁ d₂) (max e₁ e₂) (min f₁ f₂) := by
  rw [rectComplex_eq_prod, rectComplex_eq_prod, CubicalComplex.prod_inf_prod,
    pathComplex_inf, pathComplex_inf, ← rectComplex_eq_prod]

theorem rectComplex_mono {a₁ d₁ e₁ f₁ a₂ d₂ e₂ f₂ : ℕ}
    (ha : a₂ ≤ a₁) (hd : d₁ ≤ d₂) (he : e₂ ≤ e₁) (hf : f₁ ≤ f₂) :
    rectComplex a₁ d₁ e₁ f₁ ≤ rectComplex a₂ d₂ e₂ f₂ := by
  have hinf := rectComplex_inf a₁ d₁ e₁ f₁ a₂ d₂ e₂ f₂
  rw [max_eq_left ha, min_eq_left hd, max_eq_left he, min_eq_left hf] at hinf
  exact hinf ▸ inf_le_right

theorem cubicalNbhd_prod {ι κ : Type*} (K₁ L₁ : CubicalComplex ι) (K₂ L₂ : CubicalComplex κ) :
    ∀ n : ℕ, cubicalNbhd (K₁.prod K₂) (L₁.prod L₂) n =
      (cubicalNbhd K₁ L₁ n).prod (cubicalNbhd K₂ L₂ n)
  | 0 => rfl
  | n + 1 => by rw [cubicalNbhd_succ, cubicalNbhd_prod K₁ L₁ K₂ L₂ n, cubicalStar_prod]; rfl

/-- Isotropic `n`-neighborhood of a sub-rectangle `[a, d] × [e, f]` inside
`[loX, hiX] × [loY, hiY]`. -/
theorem cubicalNbhd_rectComplex {loX a d hiX loY e f hiY : ℕ}
    (hloX : loX ≤ a) (had : a ≤ d) (hhiX : d ≤ hiX)
    (hloY : loY ≤ e) (hef : e ≤ f) (hhiY : f ≤ hiY) (n : ℕ) :
    cubicalNbhd (rectComplex loX hiX loY hiY) (rectComplex a d e f) n =
      rectComplex (max loX (a - n)) (min hiX (d + n)) (max loY (e - n)) (min hiY (f + n)) := by
  rw [rectComplex_eq_prod, rectComplex_eq_prod, cubicalNbhd_prod,
    cubicalNbhd_pathComplex hloX had hhiX n, cubicalNbhd_pathComplex hloY hef hhiY n,
    ← rectComplex_eq_prod]

/-- Isotropic `1`-star of a vertex `(i, j)` in `rectComplex loX hiX loY hiY`. -/
theorem cubicalStar_point_rectComplex {loX i hiX loY j hiY : ℕ}
    (hloX : loX ≤ i) (hhiX : i ≤ hiX) (hloY : loY ≤ j) (hhiY : j ≤ hiY) :
    cubicalStar (rectComplex loX hiX loY hiY) (CubicalComplex.point (rectVertex i j)) =
      rectComplex (max loX (i - 1)) (min hiX (i + 1)) (max loY (j - 1)) (min hiY (j + 1)) := by
  rw [rectVertex_def, point_sumElim_eq_prod, rectComplex_eq_prod, cubicalStar_prod,
    cubicalStar_point_pathComplex hloX hhiX, cubicalStar_point_pathComplex hloY hhiY,
    ← rectComplex_eq_prod]

/-- Horizontal `1`-star of a subcomplex `L` inside `K` on `ι ⊕ κ`: the smallest subcomplex of `K`
containing every cell `σ ∈ K` whose vertical factor belongs to some cell `u ∈ L` sharing a
horizontal vertex with `σ`. On any product `L₁.prod L₂ ≤ K₁.prod K₂`, this equals
`(cubicalStar K₁ L₁).prod L₂`. -/
def cubicalHorizStar {ι κ : Type*} (K L : CubicalComplex (ι ⊕ κ)) :
    CubicalComplex (ι ⊕ κ) where
  cells := {τ ∈ K.cells | ∃ σ ∈ K.cells, ∃ u ∈ L.cells,
    (∃ vx : ι → Bool, vx ∈ (Subcube.sumEquivProd u).1.verts ∧
      vx ∈ (Subcube.sumEquivProd σ).1.verts) ∧
    (Subcube.sumEquivProd σ).2 ≤ (Subcube.sumEquivProd u).2 ∧ τ ≤ σ}
  isFiniteDim_mem' _ h := K.isFiniteDim_of_mem h.1
  down_closed' _ _ h hle := ⟨K.mem_of_le h.1 hle, by
    obtain ⟨σ, hσK, u, huL, hvx, h2, hτσ⟩ := h.2
    exact ⟨σ, hσK, u, huL, hvx, h2, hle.trans hτσ⟩⟩

/-- Vertical `1`-star of a subcomplex `L` inside `K` on `ι ⊕ κ`: on any product
`L₁.prod L₂ ≤ K₁.prod K₂`, this equals `L₁.prod (cubicalStar K₂ L₂)`. -/
def cubicalVertStar {ι κ : Type*} (K L : CubicalComplex (ι ⊕ κ)) :
    CubicalComplex (ι ⊕ κ) where
  cells := {τ ∈ K.cells | ∃ σ ∈ K.cells, ∃ u ∈ L.cells,
    (Subcube.sumEquivProd σ).1 ≤ (Subcube.sumEquivProd u).1 ∧
    (∃ vy : κ → Bool, vy ∈ (Subcube.sumEquivProd u).2.verts ∧
      vy ∈ (Subcube.sumEquivProd σ).2.verts) ∧ τ ≤ σ}
  isFiniteDim_mem' _ h := K.isFiniteDim_of_mem h.1
  down_closed' _ _ h hle := ⟨K.mem_of_le h.1 hle, by
    obtain ⟨σ, hσK, u, huL, h1, hvy, hτσ⟩ := h.2
    exact ⟨σ, hσK, u, huL, h1, hvy, hle.trans hτσ⟩⟩

/-- Iterated horizontal `a`-neighborhood in `K`. -/
def cubicalHorizNbhd {ι κ : Type*} (K L : CubicalComplex (ι ⊕ κ)) : ℕ → CubicalComplex (ι ⊕ κ)
  | 0 => L
  | a + 1 => cubicalHorizStar K (cubicalHorizNbhd K L a)

/-- Iterated vertical `b`-neighborhood in `K`. -/
def cubicalVertNbhd {ι κ : Type*} (K L : CubicalComplex (ι ⊕ κ)) : ℕ → CubicalComplex (ι ⊕ κ)
  | 0 => L
  | b + 1 => cubicalVertStar K (cubicalVertNbhd K L b)

/-- Directional `(a, b)`-neighborhood `L[a, b]` of a subcomplex `L` inside `K`
(`stubbornly.tex`, Section 4, line 819): `a` horizontal star steps followed by `b` vertical star
steps. -/
def rectNbhd {ι κ : Type*} (K L : CubicalComplex (ι ⊕ κ)) (a b : ℕ) :
    CubicalComplex (ι ⊕ κ) :=
  cubicalVertNbhd K (cubicalHorizNbhd K L a) b

@[simp]
theorem rectNbhd_zero_zero {ι κ : Type*} (K L : CubicalComplex (ι ⊕ κ)) :
    rectNbhd K L 0 0 = L := by rfl

theorem cubicalHorizStar_prod {ι κ : Type*} (K₁ L₁ : CubicalComplex ι)
    {K₂ L₂ : CubicalComplex κ} (hL₂ : L₂ ≤ K₂) :
    cubicalHorizStar (K₁.prod K₂) (L₁.prod L₂) = (cubicalStar K₁ L₁).prod L₂ := by
  ext τ
  change (τ ∈ (K₁.prod K₂).cells ∧ ∃ σ ∈ (K₁.prod K₂).cells, ∃ u ∈ (L₁.prod L₂).cells,
    (∃ vx, vx ∈ (Subcube.sumEquivProd u).1.verts ∧ vx ∈ (Subcube.sumEquivProd σ).1.verts) ∧
    (Subcube.sumEquivProd σ).2 ≤ (Subcube.sumEquivProd u).2 ∧ τ ≤ σ) ↔ _
  rw [CubicalComplex.mem_prod_iff, mem_cubicalStar_iff]
  constructor
  · rintro ⟨hτP, σ, hσP, u, huP, ⟨vx, hvxu, hvxσ⟩, hσu2, hτσ⟩
    rw [CubicalComplex.mem_cells_iff, CubicalComplex.mem_prod_iff] at hτP hσP huP
    have hle := Subcube.sumEquivProd.monotone hτσ
    exact ⟨⟨hτP.1, (Subcube.sumEquivProd σ).1, hσP.1,
        ⟨vx, L₁.vertex_mem_of_mem_verts huP.1 hvxu, hvxσ⟩, hle.1⟩,
      L₂.mem_of_le huP.2 (hle.2.trans hσu2)⟩
  · rintro ⟨⟨hτ₁, σ₁, hσ₁, ⟨vx, hvxL, hvxσ⟩, hτ₁σ₁⟩, hτ₂⟩
    refine ⟨CubicalComplex.mem_prod_iff.mpr ⟨hτ₁, hL₂ hτ₂⟩,
      Subcube.sumEquivProd.symm (σ₁, (Subcube.sumEquivProd τ).2),
      CubicalComplex.sumEquivProd_symm_mem_prod_iff.mpr ⟨hσ₁, hL₂ hτ₂⟩,
      Subcube.sumEquivProd.symm (Subcube.vertex vx, (Subcube.sumEquivProd τ).2),
      CubicalComplex.sumEquivProd_symm_mem_prod_iff.mpr ⟨hvxL, hτ₂⟩, ?_, ?_, ?_⟩
    · rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
      exact ⟨vx, by simp, hvxσ⟩
    · rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    · rw [← Subcube.sumEquivProd.map_rel_iff, OrderIso.apply_symm_apply]
      exact ⟨hτ₁σ₁, le_rfl⟩

theorem cubicalVertStar_prod {ι κ : Type*} {K₁ L₁ : CubicalComplex ι} (hL₁ : L₁ ≤ K₁)
    (K₂ L₂ : CubicalComplex κ) :
    cubicalVertStar (K₁.prod K₂) (L₁.prod L₂) = L₁.prod (cubicalStar K₂ L₂) := by
  ext τ
  change (τ ∈ (K₁.prod K₂).cells ∧ ∃ σ ∈ (K₁.prod K₂).cells, ∃ u ∈ (L₁.prod L₂).cells,
    (Subcube.sumEquivProd σ).1 ≤ (Subcube.sumEquivProd u).1 ∧
    (∃ vy, vy ∈ (Subcube.sumEquivProd u).2.verts ∧ vy ∈ (Subcube.sumEquivProd σ).2.verts) ∧
    τ ≤ σ) ↔ _
  rw [CubicalComplex.mem_prod_iff, mem_cubicalStar_iff]
  constructor
  · rintro ⟨hτP, σ, hσP, u, huP, hσu1, ⟨vy, hvyu, hvyσ⟩, hτσ⟩
    rw [CubicalComplex.mem_cells_iff, CubicalComplex.mem_prod_iff] at hτP hσP huP
    have hle := Subcube.sumEquivProd.monotone hτσ
    exact ⟨L₁.mem_of_le huP.1 (hle.1.trans hσu1),
      ⟨hτP.2, (Subcube.sumEquivProd σ).2, hσP.2,
        ⟨vy, L₂.vertex_mem_of_mem_verts huP.2 hvyu, hvyσ⟩, hle.2⟩⟩
  · rintro ⟨hτ₁, ⟨hτ₂, σ₂, hσ₂, ⟨vy, hvyL, hvyσ⟩, hτ₂σ₂⟩⟩
    refine ⟨CubicalComplex.mem_prod_iff.mpr ⟨hL₁ hτ₁, hτ₂⟩,
      Subcube.sumEquivProd.symm ((Subcube.sumEquivProd τ).1, σ₂),
      CubicalComplex.sumEquivProd_symm_mem_prod_iff.mpr ⟨hL₁ hτ₁, hσ₂⟩,
      Subcube.sumEquivProd.symm ((Subcube.sumEquivProd τ).1, Subcube.vertex vy),
      CubicalComplex.sumEquivProd_symm_mem_prod_iff.mpr ⟨hτ₁, hvyL⟩, ?_, ?_, ?_⟩
    · rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    · rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
      exact ⟨vy, by simp, hvyσ⟩
    · rw [← Subcube.sumEquivProd.map_rel_iff, OrderIso.apply_symm_apply]
      exact ⟨le_rfl, hτ₂σ₂⟩

theorem cubicalHorizNbhd_prod {ι κ : Type*} (K₁ L₁ : CubicalComplex ι)
    {K₂ L₂ : CubicalComplex κ} (hL₂ : L₂ ≤ K₂) :
    ∀ a : ℕ, cubicalHorizNbhd (K₁.prod K₂) (L₁.prod L₂) a = (cubicalNbhd K₁ L₁ a).prod L₂
  | 0 => rfl
  | a + 1 => by
    rw [cubicalHorizNbhd, cubicalHorizNbhd_prod K₁ L₁ hL₂ a, cubicalHorizStar_prod _ _ hL₂,
      cubicalNbhd_succ]

theorem cubicalVertNbhd_prod {ι κ : Type*} {K₁ L₁ : CubicalComplex ι} (hL₁ : L₁ ≤ K₁)
    (K₂ L₂ : CubicalComplex κ) :
    ∀ b : ℕ, cubicalVertNbhd (K₁.prod K₂) (L₁.prod L₂) b = L₁.prod (cubicalNbhd K₂ L₂ b)
  | 0 => rfl
  | b + 1 => by
    rw [cubicalVertNbhd, cubicalVertNbhd_prod hL₁ K₂ L₂ b, cubicalVertStar_prod hL₁,
      cubicalNbhd_succ]

/-- Product decomposition of `rectNbhd`: `(L₁ × L₂)[a, b] = L₁[a] × L₂[b]` inside `K₁ × K₂`. -/
theorem rectNbhd_prod {ι κ : Type*} {K₁ L₁ : CubicalComplex ι} (hL₁ : L₁ ≤ K₁)
    {K₂ L₂ : CubicalComplex κ} (hL₂ : L₂ ≤ K₂) (a b : ℕ) :
    rectNbhd (K₁.prod K₂) (L₁.prod L₂) a b =
      (cubicalNbhd K₁ L₁ a).prod (cubicalNbhd K₂ L₂ b) := by
  rw [rectNbhd, cubicalHorizNbhd_prod K₁ L₁ hL₂ a,
    cubicalVertNbhd_prod (cubicalNbhd_le_self hL₁ a) K₂ L₂ b]

/-- Diagonal directional neighborhoods `L[n, n]` coincide with isotropic neighborhoods `L[n]` on
product subcomplexes. -/
theorem rectNbhd_diag_eq_cubicalNbhd_prod {ι κ : Type*} {K₁ L₁ : CubicalComplex ι}
    (hL₁ : L₁ ≤ K₁) {K₂ L₂ : CubicalComplex κ} (hL₂ : L₂ ≤ K₂) (n : ℕ) :
    rectNbhd (K₁.prod K₂) (L₁.prod L₂) n n = cubicalNbhd (K₁.prod K₂) (L₁.prod L₂) n := by
  rw [rectNbhd_prod hL₁ hL₂, cubicalNbhd_prod]

/-- Closed-form formula for the directional `(r_x, r_y)`-neighborhood of a sub-rectangle
`[a, d] × [e, f]` inside `[loX, hiX] × [loY, hiY]`. -/
theorem rectNbhd_rectComplex {loX a d hiX loY e f hiY : ℕ}
    (hloX : loX ≤ a) (had : a ≤ d) (hhiX : d ≤ hiX)
    (hloY : loY ≤ e) (hef : e ≤ f) (hhiY : f ≤ hiY) (rx ry : ℕ) :
    rectNbhd (rectComplex loX hiX loY hiY) (rectComplex a d e f) rx ry =
      rectComplex (max loX (a - rx)) (min hiX (d + rx)) (max loY (e - ry)) (min hiY (f + ry)) := by
  have h1 : pathComplex a d ≤ pathComplex loX hiX := by
    have hinf := pathComplex_inf a d loX hiX
    rw [max_eq_left hloX, min_eq_left hhiX] at hinf
    exact hinf ▸ inf_le_right
  have h2 : pathComplex e f ≤ pathComplex loY hiY := by
    have hinf := pathComplex_inf e f loY hiY
    rw [max_eq_left hloY, min_eq_left hhiY] at hinf
    exact hinf ▸ inf_le_right
  rw [rectComplex_eq_prod, rectComplex_eq_prod, rectNbhd_prod h1 h2,
    cubicalNbhd_pathComplex hloX had hhiX rx, cubicalNbhd_pathComplex hloY hef hhiY ry,
    ← rectComplex_eq_prod]

end RectGridDefs

end Papers.arxiv_2111_09295
