module

public import Papers.arxiv_2109_09372.Basic

/-!
# Geodesic Transversal Number of Triangular Carbon Nanosheets

This module formalizes Proposition 2.1 from Paul Manuel, Boštjan Brešar,
and Sandi Klavžar, *The geodesic transversal problem on some networks*, `arXiv:2109.09372v2`
(`https://arxiv.org/abs/2109.09372`, `CC0 1.0`
`https://creativecommons.org/publicdomain/zero/1.0/`).

We model the `r`-layer triangular carbon nanosheet via its canonical barycentric triple realization
`Papers.arxiv_2109_09372.TriCarbonVertex r` (`(a, b, c) : ℕ × ℕ × ℕ` with coordinate sum `r` or
`r + 1`), adjacent when their `ℓ¹` distance `Papers.arxiv_2109_09372.triL1` equals `1`:

1. **Vertex carrier, folded-grid bijection, and `ℓ¹` metric**: `TriCarbonVertex`,
   `triCarbonVertexEquiv` with `Fin (r + 2) × Fin (r + 2)`, vertex count `card_triCarbonVertex`
   (`(r + 2) ^ 2`), `triL1`, `triangularCarbonNanosheet`, cyclic automorphism `triCarbonRotIso`,
   connectedness `connected_triangularCarbonNanosheet`, and shortest-path distance
   `dist_triangularCarbonNanosheet`.
2. **Degree classification, maximal-geodesic endpoints, and upper bound**: corners
   `triCarbonCorners` (`degree = 1`), degree-two boundary vertices `triCarbonDegTwo` (`degree = 2`),
   degree-three vertices (`degree = 3`), endpoint set
   `maxGeodesicEndpointsFinset_triangularCarbonNanosheet`, `no_maxGeodesic_between_degTwo`,
   corner transversal `isGeodesicTransversal_triCarbonCorners`, and upper bound
   `geodesicTransversalNum_triangularCarbonNanosheet_le_three`.
3. **Diametral geodesics and exact transversal numbers**: boundary maximal geodesics
   `triBoundaryWalk0`, `triBoundaryWalk1`, `triBoundaryWalk2`, shifted diametral maximal geodesics
   `triQuasiWalk0`, `triQuasiWalk1`, `triQuasiWalk2`, `pgt_tri_car_nano` (`gt = 3` for `2 ≤ r`),
   single-layer evaluation `geodesicTransversalNum_triangularCarbonNanosheet_one` (`gt = 2`), and
   `3`-layer / `1`-layer witnesses.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2109_09372`:

* `TriCarbonVertex`, `instDecidableEqTriCarbonVertex`, `instNonemptyTriCarbonVertex`,
  `triCarbonVertexEquiv`, `instFintypeTriCarbonVertex`, `card_triCarbonVertex`, `triL1`,
  `triL1_def`, `triL1_self`, `triL1_comm`, `triL1_eq_zero_iff`, `triL1_triangle`.
* `triangularCarbonNanosheet`, `triangularCarbonNanosheet_def`, `triangularCarbonNanosheet_adj`,
  `instDecidableRelTriangularCarbonNanosheetAdj`, `triCarbonRotIso`,
  `connected_triangularCarbonNanosheet`, `dist_triangularCarbonNanosheet`,
  `dist_triangularCarbonNanosheet_le_diam`.
* `triCorner0`, `triCorner1`, `triCorner2`, `triCarbonCorners`, `triCarbonCorners_def`,
  `mem_triCarbonCorners_iff`, `card_triCarbonCorners`, `triCarbonDegTwo`, `triCarbonDegTwo_def`,
  `mem_triCarbonDegTwo_iff`, `disjoint_triCarbonCorners_triCarbonDegTwo`,
  `degree_triangularCarbonNanosheet_eq_one_iff`, `degree_triangularCarbonNanosheet_eq_two_iff`,
  `degree_triangularCarbonNanosheet_eq_three_iff`,
  `maxGeodesicEndpointsFinset_triangularCarbonNanosheet`, `no_maxGeodesic_between_degTwo`,
  `isGeodesicTransversal_triCarbonCorners`,
  `geodesicTransversalNum_triangularCarbonNanosheet_le_three`.
* `triZigZagWalk`, `triBoundaryWalk0`, `triBoundaryWalk1`, `triBoundaryWalk2`,
  `isMaximalGeodesic_triBoundaryWalk0`, `isMaximalGeodesic_triBoundaryWalk1`,
  `isMaximalGeodesic_triBoundaryWalk2`,
  `not_isGeodesicTransversal_singleton_triangularCarbonNanosheet`,
  `two_le_geodesicTransversalNum_triangularCarbonNanosheet`, `triQuasiEnd`, `triQuasiWalk0`,
  `triQuasiWalk1`, `triQuasiWalk2`, `isMaximalGeodesic_triQuasiWalk0`,
  `isMaximalGeodesic_triQuasiWalk1`, `isMaximalGeodesic_triQuasiWalk2`,
  `not_isGeodesicTransversal_pair_triangularCarbonNanosheet`,
  `three_le_geodesicTransversalNum_triangularCarbonNanosheet`, `pgt_tri_car_nano`,
  `geodesicTransversalNum_triangularCarbonNanosheet_one`, `card_triCarbonVertex_one`,
  `card_triCarbonVertex_three`, `isGeodesicTransversal_triCarbonCorners_three`,
  `geodesicTransversalNum_triangularCarbonNanosheet_three`.

## Source correspondence

Corresponds to `geodesic_transversal_problem_on_networks.tex`
(Section 2):
* Proposition 2.1 (`Papers.arxiv_2109_09372.*`): `TriCarbonVertex`,
  `card_triCarbonVertex`, `triL1`, `triangularCarbonNanosheet`, `triCarbonRotIso`,
  `connected_triangularCarbonNanosheet`, `dist_triangularCarbonNanosheet`, `triCarbonCorners`,
  `triCarbonDegTwo`, `degree_triangularCarbonNanosheet_eq_one_iff`,
  `degree_triangularCarbonNanosheet_eq_two_iff`, `degree_triangularCarbonNanosheet_eq_three_iff`,
  `maxGeodesicEndpointsFinset_triangularCarbonNanosheet`, `no_maxGeodesic_between_degTwo`,
  `isGeodesicTransversal_triCarbonCorners`,
  `geodesicTransversalNum_triangularCarbonNanosheet_le_three`,
  `three_le_geodesicTransversalNum_triangularCarbonNanosheet`, `pgt_tri_car_nano`,
  `geodesicTransversalNum_triangularCarbonNanosheet_one`, `card_triCarbonVertex_three`,
  `geodesicTransversalNum_triangularCarbonNanosheet_three`.

## Formalization notes

* Proposition 2.1 (Section 2, line 127 of `arXiv:2109.09372v2`): the proposition states
  $\mathrm{gt}(G) = 3$ for every $r$-layer triangular carbon nanosheet without explicitly requiring
  `2 ≤ r`. For `r = 1` (a single `6`-cycle with three alternating pendant leaves), the two
  degree-`3` support vertices `{⟨(0, 1, 0), _⟩, ⟨(0, 0, 1), _⟩}` of two of the three pendant
  corners hit every maximal geodesic, giving `gt = 2 ≠ 3`
  (`Papers.arxiv_2109_09372.geodesicTransversalNum_triangularCarbonNanosheet_one`). Thus
  `pgt_tri_car_nano` assumes `2 ≤ r`.
-/

@[expose] public section

namespace Papers.arxiv_2109_09372

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Vertex Carrier, Folded-Grid Equivalence, and `ℓ¹` Distance -/

section Carrier
/-- Vertex type of the `r`-layer triangular carbon nanosheet: integer triples
`(a, b, c) : ℕ × ℕ × ℕ` whose coordinate sum equals `r` or `r + 1`. -/
@[ext]
structure TriCarbonVertex (r : ℕ) : Type where
  /-- Underlying coordinate triple `(a, b, c) : ℕ × ℕ × ℕ`. -/
  val : ℕ × ℕ × ℕ
  /-- Layer coordinate-sum condition `a + b + c = r ∨ a + b + c = r + 1`. -/
  property : val.1 + val.2.1 + val.2.2 = r ∨ val.1 + val.2.1 + val.2.2 = r + 1
/-- Decidable equality on `TriCarbonVertex r`. -/
instance instDecidableEqTriCarbonVertex (r : ℕ) : DecidableEq (TriCarbonVertex r) :=
  fun u v ↦ if h : u.1 = v.1 then isTrue (TriCarbonVertex.ext h)
    else isFalse fun huv ↦ h (congrArg TriCarbonVertex.val huv)
/-- `TriCarbonVertex r` is nonempty for every `r : ℕ`. -/
instance instNonemptyTriCarbonVertex (r : ℕ) : Nonempty (TriCarbonVertex r) :=
  ⟨⟨(r, 0, 0), Or.inl rfl⟩⟩
/-- Explicit equivalence folding the two triangular coordinate-sum slices (`sum = r` and
`sum = r + 1`) of `TriCarbonVertex r` into the `(r + 2) × (r + 2)` discrete square. -/
def triCarbonVertexEquiv (r : ℕ) : Fin (r + 2) × Fin (r + 2) ≃ TriCarbonVertex r where
  toFun ij :=
    if h : ij.1.val + ij.2.val ≤ r then
      ⟨(ij.1.val, ij.2.val, r - (ij.1.val + ij.2.val)), Or.inl (by dsimp; omega)⟩
    else
      ⟨(r + 1 - ij.1.val, r + 1 - ij.2.val, ij.1.val + ij.2.val - (r + 1)),
        Or.inr (by have hi := ij.1.isLt; have hj := ij.2.isLt; dsimp; omega)⟩
  invFun u :=
    if hu : u.1.1 + u.1.2.1 + u.1.2.2 = r then (⟨u.1.1, by omega⟩, ⟨u.1.2.1, by omega⟩)
    else (⟨r + 1 - u.1.1, by have h := u.2; omega⟩, ⟨r + 1 - u.1.2.1, by have h := u.2; omega⟩)
  left_inv ij := by
    rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    by_cases hij : i + j ≤ r
    · have hsum : i + j + (r - (i + j)) = r := by omega
      ext <;> simp [hij, hsum]
    · have hsum : ¬ (r + 1 - i + (r + 1 - j) + (i + j - (r + 1)) = r) := by omega
      ext <;> simp [hij, hsum] <;> omega
  right_inv u := by
    rcases u with ⟨⟨a, b, c⟩, hsum⟩; dsimp at hsum
    by_cases habc : a + b + c = r
    · have hab : a + b ≤ r := by omega
      (ext <;> simp [habc, hab]); omega
    · have hab : ¬ (r + 1 - a + (r + 1 - b) ≤ r) := by omega
      ext <;> simp [habc, hab] <;> omega
/-- Canonical computable `Fintype` instance on `TriCarbonVertex r`. -/
instance instFintypeTriCarbonVertex (r : ℕ) : Fintype (TriCarbonVertex r) :=
  Fintype.ofEquiv (Fin (r + 2) × Fin (r + 2)) (triCarbonVertexEquiv r)
/-- The `r`-layer triangular carbon nanosheet has exactly `(r + 2) ^ 2` vertices. -/
theorem card_triCarbonVertex (r : ℕ) : Fintype.card (TriCarbonVertex r) = (r + 2) ^ 2 := by
  rw [Fintype.ofEquiv_card (triCarbonVertexEquiv r), Fintype.card_prod, Fintype.card_fin, sq]
/-- `ℓ¹` distance between nonnegative integer triples in `ℕ × ℕ × ℕ`. -/
def triL1 (u v : ℕ × ℕ × ℕ) : ℕ :=
  ((u.1 : ℤ) - v.1).natAbs + ((u.2.1 : ℤ) - v.2.1).natAbs + ((u.2.2 : ℤ) - v.2.2).natAbs
/-- Definitional expansion of `Papers.arxiv_2109_09372.triL1`. -/
theorem triL1_def (u v : ℕ × ℕ × ℕ) :
    triL1 u v = ((u.1 : ℤ) - v.1).natAbs + ((u.2.1 : ℤ) - v.2.1).natAbs +
      ((u.2.2 : ℤ) - v.2.2).natAbs := rfl
/-- `triL1` vanishes on identical triples. -/
@[simp] theorem triL1_self (u : ℕ × ℕ × ℕ) : triL1 u u = 0 := by simp [triL1]
/-- Symmetry of `triL1`. -/
theorem triL1_comm (u v : ℕ × ℕ × ℕ) : triL1 u v = triL1 v u := by simp only [triL1]; omega
/-- `triL1 u v = 0` if and only if `u = v`. -/
@[simp] theorem triL1_eq_zero_iff {u v : ℕ × ℕ × ℕ} : triL1 u v = 0 ↔ u = v := by
  rcases u with ⟨a₁, b₁, c₁⟩; rcases v with ⟨a₂, b₂, c₂⟩; simp only [triL1, Prod.mk.injEq]; omega
/-- Triangle inequality for `triL1`. -/
theorem triL1_triangle (u v w : ℕ × ℕ × ℕ) : triL1 u w ≤ triL1 u v + triL1 v w := by
  simp only [triL1]; omega
end Carrier

/-! ### 2. Graph Structure, Cyclic Automorphism, Connectedness, and Exact Metric -/

section Metric
/-- The `r`-layer **triangular carbon nanosheet**, with vertex set `TriCarbonVertex r` and edges
connecting triples at `ℓ¹` distance `1`. -/
def triangularCarbonNanosheet (r : ℕ) : SimpleGraph (TriCarbonVertex r) where
  Adj u v := triL1 u.1 v.1 = 1
  symm := ⟨fun _ _ h ↦ by rwa [triL1_comm]⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩
/-- Definitional expansion of `Papers.arxiv_2109_09372.triangularCarbonNanosheet`. -/
theorem triangularCarbonNanosheet_def (r : ℕ) :
    triangularCarbonNanosheet r =
      { Adj := fun u v ↦ triL1 u.1 v.1 = 1
        symm := ⟨fun _ _ h ↦ by rwa [triL1_comm]⟩
        loopless := ⟨fun _ h ↦ by simp at h⟩ } := rfl
/-- Two vertices in `triangularCarbonNanosheet r` are adjacent iff their `triL1` distance is `1`. -/
@[simp, grind =] theorem triangularCarbonNanosheet_adj {r : ℕ} {u v : TriCarbonVertex r} :
    (triangularCarbonNanosheet r).Adj u v ↔ triL1 u.1 v.1 = 1 := Iff.rfl
/-- Computable decidability of adjacency in `triangularCarbonNanosheet r`. -/
instance instDecidableRelTriangularCarbonNanosheetAdj (r : ℕ) :
    DecidableRel (triangularCarbonNanosheet r).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (triL1 u.1 v.1 = 1))
/-- Cyclic coordinate rotation `(a, b, c) ↦ (b, c, a)` as a graph automorphism of
`triangularCarbonNanosheet r`. -/
def triCarbonRotIso (r : ℕ) : triangularCarbonNanosheet r ≃g triangularCarbonNanosheet r where
  toFun u := ⟨(u.1.2.1, u.1.2.2, u.1.1), by
    rcases u.2 with h | h <;> [left; right] <;> (dsimp; omega)⟩
  invFun u := ⟨(u.1.2.2, u.1.1, u.1.2.1), by
    rcases u.2 with h | h <;> [left; right] <;> (dsimp; omega)⟩
  left_inv _ := TriCarbonVertex.ext rfl
  right_inv _ := TriCarbonVertex.ext rfl
  map_rel_iff' := by intro u v; simp only [triangularCarbonNanosheet_adj, triL1]; dsimp; omega
@[simp] theorem triCarbonRotIso_apply_val (r : ℕ) (u : TriCarbonVertex r) :
    (triCarbonRotIso r u).1 = (u.1.2.1, u.1.2.2, u.1.1) := rfl
@[simp] theorem triCarbonRotIso_symm_apply_val (r : ℕ) (u : TriCarbonVertex r) :
    ((triCarbonRotIso r).symm u).1 = (u.1.2.2, u.1.1, u.1.2.1) := rfl
private lemma triL1_le_walk_length {r : ℕ} {u v : TriCarbonVertex r}
    (p : (triangularCarbonNanosheet r).Walk u v) : triL1 u.1 v.1 ≤ p.length := by
  induction p with
  | nil => simp
  | @cons x y z hadj q ih =>
    have htri := triL1_triangle x.1 y.1 z.1
    rw [triangularCarbonNanosheet_adj.mp hadj] at htri; rw [Walk.length_cons]; omega
private lemma exists_step_toward {r : ℕ} {u v : TriCarbonVertex r} (hne : u ≠ v) :
    ∃ u' : TriCarbonVertex r,
      (triangularCarbonNanosheet r).Adj u u' ∧ triL1 u'.1 v.1 + 1 = triL1 u.1 v.1 := by
  rcases u with ⟨⟨a₁, b₁, c₁⟩, hu⟩; rcases v with ⟨⟨a₂, b₂, c₂⟩, hv⟩; dsimp at hu hv
  have hval : ¬ (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) := by rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
  rcases hu with hu | hu
  · have hlt : a₁ < a₂ ∨ b₁ < b₂ ∨ c₁ < c₂ := by omega
    rcases hlt with ha | hb | hc
    · exact ⟨⟨(a₁ + 1, b₁, c₁), Or.inr (by dsimp; omega)⟩,
        by simp only [triangularCarbonNanosheet_adj, triL1]; dsimp; omega,
        by simp only [triL1]; dsimp; omega⟩
    · exact ⟨⟨(a₁, b₁ + 1, c₁), Or.inr (by dsimp; omega)⟩,
        by simp only [triangularCarbonNanosheet_adj, triL1]; dsimp; omega,
        by simp only [triL1]; dsimp; omega⟩
    · exact ⟨⟨(a₁, b₁, c₁ + 1), Or.inr (by dsimp; omega)⟩,
        by simp only [triangularCarbonNanosheet_adj, triL1]; dsimp; omega,
        by simp only [triL1]; dsimp; omega⟩
  · have hgt : a₂ < a₁ ∨ b₂ < b₁ ∨ c₂ < c₁ := by omega
    rcases hgt with ha | hb | hc
    · exact ⟨⟨(a₁ - 1, b₁, c₁), Or.inl (by dsimp; omega)⟩,
        by simp only [triangularCarbonNanosheet_adj, triL1]; omega, by simp only [triL1]; omega⟩
    · exact ⟨⟨(a₁, b₁ - 1, c₁), Or.inl (by dsimp; omega)⟩,
        by simp only [triangularCarbonNanosheet_adj, triL1]; omega, by simp only [triL1]; omega⟩
    · exact ⟨⟨(a₁, b₁, c₁ - 1), Or.inl (by dsimp; omega)⟩,
        by simp only [triangularCarbonNanosheet_adj, triL1]; omega, by simp only [triL1]; omega⟩
private lemma exists_walk_length_eq_triL1 (r : ℕ) :
    ∀ (n : ℕ) (u v : TriCarbonVertex r),
      triL1 u.1 v.1 = n → ∃ p : (triangularCarbonNanosheet r).Walk u v, p.length = n
  | 0, u, v, h0 => by
    have huv : u = v := TriCarbonVertex.ext (triL1_eq_zero_iff.mp h0); subst huv; exact ⟨.nil, rfl⟩
  | n + 1, u, v, hn => by
    have hne : u ≠ v := fun huv ↦ by subst huv; simp at hn
    obtain ⟨u', hadj, hstep⟩ := exists_step_toward hne
    obtain ⟨q, hq⟩ := exists_walk_length_eq_triL1 r n u' v (by omega)
    exact ⟨.cons hadj q, by rw [Walk.length_cons, hq]⟩
/-- The `r`-layer triangular carbon nanosheet is connected for every `r : ℕ`. -/
theorem connected_triangularCarbonNanosheet (r : ℕ) :
    (triangularCarbonNanosheet r).Connected where
  preconnected u v := ⟨(exists_walk_length_eq_triL1 r (triL1 u.1 v.1) u v rfl).choose⟩
/-- Graph distance in `triangularCarbonNanosheet r` equals the `ℓ¹` distance `triL1` on
underlying integer triples. -/
@[simp] theorem dist_triangularCarbonNanosheet (r : ℕ) (u v : TriCarbonVertex r) :
    (triangularCarbonNanosheet r).dist u v = triL1 u.1 v.1 := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq_triL1 r (triL1 u.1 v.1) u v rfl
  obtain ⟨q, hq⟩ := ((connected_triangularCarbonNanosheet r) u v).exists_walk_length_eq_dist
  exact le_antisymm (hp ▸ dist_le p) (hq ▸ triL1_le_walk_length q)
/-- Every pair of vertices in `triangularCarbonNanosheet r` is at distance at most `2 * r + 2`. -/
theorem dist_triangularCarbonNanosheet_le_diam (r : ℕ) (u v : TriCarbonVertex r) :
    (triangularCarbonNanosheet r).dist u v ≤ 2 * r + 2 := by
  rw [dist_triangularCarbonNanosheet, triL1_def]
  rcases u with ⟨⟨a₁, b₁, c₁⟩, hu⟩; rcases v with ⟨⟨a₂, b₂, c₂⟩, hv⟩; dsimp at hu hv ⊢; omega
private lemma isMaximalGeodesic_of_length_eq_diam {r : ℕ} {u v : TriCarbonVertex r}
    (p : (triangularCarbonNanosheet r).Walk u v) (hlen : p.length = 2 * r + 2)
    (hdist : triL1 u.1 v.1 = 2 * r + 2) : p.IsMaximalGeodesic := by
  refine (Walk.isMaximalGeodesic_iff_forall_adj p).mpr ⟨?_, fun u' _ ↦ ?_, fun v' _ ↦ ?_⟩
  · rw [Walk.isGeodesic_iff, dist_triangularCarbonNanosheet, hlen, hdist]
  · exact (dist_triangularCarbonNanosheet_le_diam r u' v).trans_eq
      (by rw [dist_triangularCarbonNanosheet, hdist])
  · exact (dist_triangularCarbonNanosheet_le_diam r u v').trans_eq
      (by rw [dist_triangularCarbonNanosheet, hdist])
end Metric

/-! ### 3. Corners, Boundary Degree-Two Vertices, Degrees, and Endpoint Bounds -/

section Endpoints
/-- First corner pendant vertex `(r + 1, 0, 0)` of `triangularCarbonNanosheet r`. -/
def triCorner0 (r : ℕ) : TriCarbonVertex r := ⟨(r + 1, 0, 0), Or.inr rfl⟩
/-- Second corner pendant vertex `(0, r + 1, 0)` of `triangularCarbonNanosheet r`. -/
def triCorner1 (r : ℕ) : TriCarbonVertex r := ⟨(0, r + 1, 0), Or.inr (by dsimp; omega)⟩
/-- Third corner pendant vertex `(0, 0, r + 1)` of `triangularCarbonNanosheet r`. -/
def triCorner2 (r : ℕ) : TriCarbonVertex r := ⟨(0, 0, r + 1), Or.inr (by dsimp; omega)⟩
/-- The `Finset` of three corner pendant vertices of `triangularCarbonNanosheet r`. -/
def triCarbonCorners (r : ℕ) : Finset (TriCarbonVertex r) :=
  {triCorner0 r, triCorner1 r, triCorner2 r}
/-- Definitional expansion of `Papers.arxiv_2109_09372.triCarbonCorners`. -/
theorem triCarbonCorners_def (r : ℕ) :
    triCarbonCorners r = {triCorner0 r, triCorner1 r, triCorner2 r} := rfl
/-- Membership characterization for `Papers.arxiv_2109_09372.triCarbonCorners`. -/
@[simp, grind =] theorem mem_triCarbonCorners_iff {r : ℕ} {u : TriCarbonVertex r} :
    u ∈ triCarbonCorners r ↔ u = triCorner0 r ∨ u = triCorner1 r ∨ u = triCorner2 r := by
  simp [triCarbonCorners]
private lemma card_triple_of_coords_ne {r : ℕ} {n₁ n₂ n₃ : TriCarbonVertex r}
    (h12 : n₁.1.1 ≠ n₂.1.1) (h13 : n₁.1.1 ≠ n₃.1.1) (h23 : n₂.1.2.1 ≠ n₃.1.2.1) :
    ({n₁, n₂, n₃} : Finset (TriCarbonVertex r)).card = 3 := by
  have ne12 : n₁ ≠ n₂ := fun h ↦ h12 (congrArg (fun w ↦ w.1.1) h)
  have ne13 : n₁ ≠ n₃ := fun h ↦ h13 (congrArg (fun w ↦ w.1.1) h)
  have ne23 : n₂ ≠ n₃ := fun h ↦ h23 (congrArg (fun w ↦ w.1.2.1) h)
  rw [Finset.card_insert_of_notMem, Finset.card_pair ne23]; simp [ne12, ne13]
/-- `triCarbonCorners r` has cardinality `3` for every `r : ℕ`. -/
@[simp] theorem card_triCarbonCorners (r : ℕ) : (triCarbonCorners r).card = 3 :=
  card_triple_of_coords_ne (by dsimp [triCorner0, triCorner1]; omega)
    (by dsimp [triCorner0, triCorner2]; omega) (by dsimp [triCorner1, triCorner2]; omega)
/-- The `Finset` of degree-two boundary vertices of `triangularCarbonNanosheet r`: vertices with
coordinate sum `r + 1`, one zero coordinate, and two positive coordinates. -/
def triCarbonDegTwo (r : ℕ) : Finset (TriCarbonVertex r) :=
  Finset.univ.filter fun u ↦
    u.1.1 + u.1.2.1 + u.1.2.2 = r + 1 ∧
      ((u.1.1 = 0 ∧ 0 < u.1.2.1 ∧ 0 < u.1.2.2) ∨
        (0 < u.1.1 ∧ u.1.2.1 = 0 ∧ 0 < u.1.2.2) ∨
        (0 < u.1.1 ∧ 0 < u.1.2.1 ∧ u.1.2.2 = 0))
/-- Definitional expansion of `Papers.arxiv_2109_09372.triCarbonDegTwo`. -/
theorem triCarbonDegTwo_def (r : ℕ) :
    triCarbonDegTwo r = Finset.univ.filter fun u ↦
      u.1.1 + u.1.2.1 + u.1.2.2 = r + 1 ∧
        ((u.1.1 = 0 ∧ 0 < u.1.2.1 ∧ 0 < u.1.2.2) ∨
          (0 < u.1.1 ∧ u.1.2.1 = 0 ∧ 0 < u.1.2.2) ∨
          (0 < u.1.1 ∧ 0 < u.1.2.1 ∧ u.1.2.2 = 0)) := rfl
/-- Membership characterization for `Papers.arxiv_2109_09372.triCarbonDegTwo`. -/
@[simp, grind =] theorem mem_triCarbonDegTwo_iff {r : ℕ} {u : TriCarbonVertex r} :
    u ∈ triCarbonDegTwo r ↔
      u.1.1 + u.1.2.1 + u.1.2.2 = r + 1 ∧
        ((u.1.1 = 0 ∧ 0 < u.1.2.1 ∧ 0 < u.1.2.2) ∨
          (0 < u.1.1 ∧ u.1.2.1 = 0 ∧ 0 < u.1.2.2) ∨
          (0 < u.1.1 ∧ 0 < u.1.2.1 ∧ u.1.2.2 = 0)) := by simp [triCarbonDegTwo]
/-- `triCarbonCorners r` and `triCarbonDegTwo r` are disjoint. -/
theorem disjoint_triCarbonCorners_triCarbonDegTwo (r : ℕ) :
    Disjoint (triCarbonCorners r) (triCarbonDegTwo r) := by
  rw [Finset.disjoint_left]; rintro u hu hdeg; rw [mem_triCarbonDegTwo_iff] at hdeg
  rcases mem_triCarbonCorners_iff.mp hu with rfl | rfl | rfl
  · simp [triCorner0] at hdeg
  · simp [triCorner1] at hdeg
  · simp [triCorner2] at hdeg

private lemma degree_eq_three_of_sum_eq {r : ℕ} {u : TriCarbonVertex r}
    (hu : u.1.1 + u.1.2.1 + u.1.2.2 = r) : (triangularCarbonNanosheet r).degree u = 3 := by
  rcases u with ⟨⟨a, b, c⟩, hsum⟩; dsimp at hu hsum
  let n₁ : TriCarbonVertex r := ⟨(a + 1, b, c), Or.inr (by dsimp; omega)⟩
  let n₂ : TriCarbonVertex r := ⟨(a, b + 1, c), Or.inr (by dsimp; omega)⟩
  let n₃ : TriCarbonVertex r := ⟨(a, b, c + 1), Or.inr (by dsimp; omega)⟩
  have hnbhd : (triangularCarbonNanosheet r).neighborFinset ⟨(a, b, c), hsum⟩ = {n₁, n₂, n₃} := by
    ext ⟨⟨x, y, z⟩, hv⟩; dsimp at hv
    simp only [mem_neighborFinset, triangularCarbonNanosheet_adj, triL1, Finset.mem_insert,
      Finset.mem_singleton, TriCarbonVertex.mk.injEq, Prod.mk.injEq, n₁, n₂, n₃]; omega
  rw [← card_neighborFinset_eq_degree, hnbhd]
  exact card_triple_of_coords_ne (by dsimp [n₁, n₂]; omega) (by dsimp [n₁, n₃]; omega)
    (by dsimp [n₂, n₃]; omega)
private lemma degree_eq_three_of_sum_succ_pos {r : ℕ} {u : TriCarbonVertex r}
    (hu : u.1.1 + u.1.2.1 + u.1.2.2 = r + 1) (ha : 0 < u.1.1) (hb : 0 < u.1.2.1)
    (hc : 0 < u.1.2.2) : (triangularCarbonNanosheet r).degree u = 3 := by
  rcases u with ⟨⟨a, b, c⟩, hsum⟩; dsimp at hu ha hb hc hsum
  let n₁ : TriCarbonVertex r := ⟨(a - 1, b, c), Or.inl (by dsimp; omega)⟩
  let n₂ : TriCarbonVertex r := ⟨(a, b - 1, c), Or.inl (by dsimp; omega)⟩
  let n₃ : TriCarbonVertex r := ⟨(a, b, c - 1), Or.inl (by dsimp; omega)⟩
  have hnbhd : (triangularCarbonNanosheet r).neighborFinset ⟨(a, b, c), hsum⟩ = {n₁, n₂, n₃} := by
    ext ⟨⟨x, y, z⟩, hv⟩; dsimp at hv
    simp only [mem_neighborFinset, triangularCarbonNanosheet_adj, triL1, Finset.mem_insert,
      Finset.mem_singleton, TriCarbonVertex.mk.injEq, Prod.mk.injEq, n₁, n₂, n₃]; omega
  rw [← card_neighborFinset_eq_degree, hnbhd]
  exact card_triple_of_coords_ne (by dsimp [n₁, n₂]; omega) (by dsimp [n₁, n₃]; omega)
    (by dsimp [n₂, n₃]; omega)
private lemma degree_triCorner0 (r : ℕ) :
    (triangularCarbonNanosheet r).degree (triCorner0 r) = 1 := by
  let n₀ : TriCarbonVertex r := ⟨(r, 0, 0), Or.inl rfl⟩
  have hnbhd : (triangularCarbonNanosheet r).neighborFinset (triCorner0 r) = {n₀} := by
    ext v; rw [mem_neighborFinset, Finset.mem_singleton]; rcases v with ⟨⟨x, y, z⟩, hv⟩; dsimp at hv
    simp only [triangularCarbonNanosheet_adj, triL1, triCorner0, TriCarbonVertex.mk.injEq,
      Prod.mk.injEq, n₀]; omega
  rw [← card_neighborFinset_eq_degree, hnbhd, Finset.card_singleton]
private lemma degree_of_mem_triCarbonCorners {r : ℕ} {u : TriCarbonVertex r}
    (hu : u ∈ triCarbonCorners r) : (triangularCarbonNanosheet r).degree u = 1 := by
  let rot := triCarbonRotIso r
  rcases mem_triCarbonCorners_iff.mp hu with rfl | rfl | rfl
  · exact degree_triCorner0 r
  · have hrot : rot (triCorner1 r) = triCorner0 r := TriCarbonVertex.ext rfl
    rw [← rot.degree_eq (triCorner1 r), hrot]; exact degree_triCorner0 r
  · have hrot : rot.symm (triCorner2 r) = triCorner0 r := TriCarbonVertex.ext rfl
    rw [← rot.symm.degree_eq (triCorner2 r), hrot]; exact degree_triCorner0 r
private lemma degree_eq_two_of_fst_zero {r : ℕ} {u : TriCarbonVertex r}
    (hu : u.1.1 + u.1.2.1 + u.1.2.2 = r + 1) (ha : u.1.1 = 0) (hb : 0 < u.1.2.1)
    (hc : 0 < u.1.2.2) : (triangularCarbonNanosheet r).degree u = 2 := by
  rcases u with ⟨⟨a, b, c⟩, hsum⟩; dsimp at hu ha hb hc hsum; subst ha
  let n₁ : TriCarbonVertex r := ⟨(0, b - 1, c), Or.inl (by dsimp; omega)⟩
  let n₂ : TriCarbonVertex r := ⟨(0, b, c - 1), Or.inl (by dsimp; omega)⟩
  have hnbhd : (triangularCarbonNanosheet r).neighborFinset ⟨(0, b, c), hsum⟩ = {n₁, n₂} := by
    ext ⟨⟨x, y, z⟩, hv⟩; dsimp at hv
    simp only [mem_neighborFinset, triangularCarbonNanosheet_adj, triL1, Finset.mem_insert,
      Finset.mem_singleton, TriCarbonVertex.mk.injEq, Prod.mk.injEq, n₁, n₂]; omega
  have h12 : n₁ ≠ n₂ := fun h ↦ by
    have h' := congrArg (fun w ↦ w.1.2.1) h; dsimp [n₁, n₂] at h'; omega
  rw [← card_neighborFinset_eq_degree, hnbhd, Finset.card_pair h12]
private lemma degree_of_mem_triCarbonDegTwo {r : ℕ} {u : TriCarbonVertex r}
    (hu : u ∈ triCarbonDegTwo r) : (triangularCarbonNanosheet r).degree u = 2 := by
  let rot := triCarbonRotIso r
  obtain ⟨hsum, hcases⟩ := mem_triCarbonDegTwo_iff.mp hu
  rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact degree_eq_two_of_fst_zero hsum ha hb hc
  · rw [← rot.degree_eq u]; exact degree_eq_two_of_fst_zero (by dsimp [rot]; omega) hb hc ha
  · rw [← rot.symm.degree_eq u]; exact degree_eq_two_of_fst_zero (by dsimp [rot]; omega) hc ha hb
private lemma pos_coords_of_not_corners_not_degTwo {r : ℕ} {u : TriCarbonVertex r}
    (hsum : u.1.1 + u.1.2.1 + u.1.2.2 = r + 1)
    (hc : u ∉ triCarbonCorners r) (hd : u ∉ triCarbonDegTwo r) :
    0 < u.1.1 ∧ 0 < u.1.2.1 ∧ 0 < u.1.2.2 := by
  rw [mem_triCarbonCorners_iff] at hc; rw [mem_triCarbonDegTwo_iff] at hd
  rcases u with ⟨⟨a, b, c⟩, hu⟩; dsimp [triCorner0, triCorner1, triCorner2] at hc hd hsum ⊢
  simp only [TriCarbonVertex.mk.injEq, Prod.mk.injEq] at hc; omega
private lemma degree_of_not_mem_corners_not_mem_degTwo {r : ℕ} {u : TriCarbonVertex r}
    (hc : u ∉ triCarbonCorners r) (hd : u ∉ triCarbonDegTwo r) :
    (triangularCarbonNanosheet r).degree u = 3 := by
  rcases u.2 with hsum | hsum
  · exact degree_eq_three_of_sum_eq hsum
  · obtain ⟨ha, hb, hposc⟩ := pos_coords_of_not_corners_not_degTwo hsum hc hd
    exact degree_eq_three_of_sum_succ_pos hsum ha hb hposc

/-- A vertex of `triangularCarbonNanosheet r` has degree `1` iff it is one of the three corners. -/
theorem degree_triangularCarbonNanosheet_eq_one_iff (r : ℕ) (u : TriCarbonVertex r) :
    (triangularCarbonNanosheet r).degree u = 1 ↔ u ∈ triCarbonCorners r := by
  refine ⟨fun hdeg ↦ ?_, degree_of_mem_triCarbonCorners⟩; by_contra hc
  by_cases hd : u ∈ triCarbonDegTwo r
  · have h2 := degree_of_mem_triCarbonDegTwo hd; omega
  · have h3 := degree_of_not_mem_corners_not_mem_degTwo hc hd; omega
/-- A vertex of `triangularCarbonNanosheet r` has degree `2` iff it lies in `triCarbonDegTwo r`. -/
theorem degree_triangularCarbonNanosheet_eq_two_iff (r : ℕ) (u : TriCarbonVertex r) :
    (triangularCarbonNanosheet r).degree u = 2 ↔ u ∈ triCarbonDegTwo r := by
  refine ⟨fun hdeg ↦ ?_, degree_of_mem_triCarbonDegTwo⟩; by_contra hd
  by_cases hc : u ∈ triCarbonCorners r
  · have h1 := degree_of_mem_triCarbonCorners hc; omega
  · have h3 := degree_of_not_mem_corners_not_mem_degTwo hc hd; omega
/-- A vertex of `triangularCarbonNanosheet r` has degree `3` iff it lies in neither
`triCarbonCorners r` nor `triCarbonDegTwo r`. -/
theorem degree_triangularCarbonNanosheet_eq_three_iff (r : ℕ) (u : TriCarbonVertex r) :
    (triangularCarbonNanosheet r).degree u = 3 ↔
      u ∉ triCarbonCorners r ∧ u ∉ triCarbonDegTwo r := by
  refine ⟨fun hdeg ↦ ⟨fun hc ↦ ?_, fun hd ↦ ?_⟩,
    fun ⟨hc, hd⟩ ↦ degree_of_not_mem_corners_not_mem_degTwo hc hd⟩
  · have h1 := degree_of_mem_triCarbonCorners hc; omega
  · have h2 := degree_of_mem_triCarbonDegTwo hd; omega

private lemma coord_lt_of_isMaximalGeodesic_sum_succ {r : ℕ} {u v : TriCarbonVertex r}
    {p : (triangularCarbonNanosheet r).Walk u v} (hp : p.IsMaximalGeodesic)
    (hu : u.1.1 + u.1.2.1 + u.1.2.2 = r + 1) :
    (0 < u.1.1 → v.1.1 < u.1.1) ∧ (0 < u.1.2.1 → v.1.2.1 < u.1.2.1) ∧
      (0 < u.1.2.2 → v.1.2.2 < u.1.2.2) := by
  have hleft := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hp).2.1
  rcases u with ⟨⟨a, b, c⟩, hsum⟩; rcases v with ⟨⟨x, y, z⟩, hv⟩; dsimp at hu hsum hv ⊢
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_, fun hc ↦ ?_⟩
  · have hle := hleft ⟨(a - 1, b, c), Or.inl (by dsimp; omega)⟩
      (by simp only [triangularCarbonNanosheet_adj, triL1]; omega)
    simp only [dist_triangularCarbonNanosheet, triL1] at hle; omega
  · have hle := hleft ⟨(a, b - 1, c), Or.inl (by dsimp; omega)⟩
      (by simp only [triangularCarbonNanosheet_adj, triL1]; omega)
    simp only [dist_triangularCarbonNanosheet, triL1] at hle; omega
  · have hle := hleft ⟨(a, b, c - 1), Or.inl (by dsimp; omega)⟩
      (by simp only [triangularCarbonNanosheet_adj, triL1]; omega)
    simp only [dist_triangularCarbonNanosheet, triL1] at hle; omega

private lemma not_mem_maxGeodesicEndpoints_of_degree_three {r : ℕ} {u : TriCarbonVertex r}
    (hc : u ∉ triCarbonCorners r) (hd : u ∉ triCarbonDegTwo r) :
    u ∉ maxGeodesicEndpoints (triangularCarbonNanosheet r) := by
  rw [mem_maxGeodesicEndpoints_iff]
  rintro ⟨v, p, hp⟩
  have hleft := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hp).2.1
  rcases u.2 with hsum | hsum
  · rcases u with ⟨⟨a, b, c⟩, hu⟩; rcases v with ⟨⟨x, y, z⟩, hv⟩; dsimp at hsum hu hv
    have h1 := hleft ⟨(a + 1, b, c), Or.inr (by dsimp; omega)⟩
      (by simp only [triangularCarbonNanosheet_adj, triL1]; omega)
    have h2 := hleft ⟨(a, b + 1, c), Or.inr (by dsimp; omega)⟩
      (by simp only [triangularCarbonNanosheet_adj, triL1]; omega)
    have h3 := hleft ⟨(a, b, c + 1), Or.inr (by dsimp; omega)⟩
      (by simp only [triangularCarbonNanosheet_adj, triL1]; omega)
    simp only [dist_triangularCarbonNanosheet, triL1] at h1 h2 h3; omega
  · obtain ⟨ha, hb, hposc⟩ := pos_coords_of_not_corners_not_degTwo hsum hc hd
    have hlt := coord_lt_of_isMaximalGeodesic_sum_succ hp hsum
    have hx := hlt.1 ha; have hy := hlt.2.1 hb; have hz := hlt.2.2 hposc; have hv := v.2; omega

private lemma mem_maxGeodesicEndpoints_of_triL1_eq_diam {r : ℕ} {u v : TriCarbonVertex r}
    (hd : triL1 u.1 v.1 = 2 * r + 2) :
    u ∈ maxGeodesicEndpoints (triangularCarbonNanosheet r) := by
  obtain ⟨p, hp⟩ := exists_walk_length_eq_triL1 r (2 * r + 2) u v hd
  exact mem_maxGeodesicEndpoints_iff.mpr ⟨v, p, isMaximalGeodesic_of_length_eq_diam p hp hd⟩

/-- The maximal-geodesic endpoints of `triangularCarbonNanosheet r` are precisely the corner
vertices together with the degree-two boundary vertices. -/
theorem maxGeodesicEndpointsFinset_triangularCarbonNanosheet (r : ℕ) :
    maxGeodesicEndpointsFinset (triangularCarbonNanosheet r) =
      triCarbonCorners r ∪ triCarbonDegTwo r := by
  ext u; simp only [mem_maxGeodesicEndpointsFinset, Finset.mem_union]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    exact not_mem_maxGeodesicEndpoints_of_degree_three hnot.1 hnot.2 hu
  · rcases hu with hc | hd
    · rcases mem_triCarbonCorners_iff.mp hc with rfl | rfl | rfl
      · exact mem_maxGeodesicEndpoints_of_triL1_eq_diam (v := triCorner1 r)
          (by simp only [triCorner0, triCorner1, triL1]; omega)
      · exact mem_maxGeodesicEndpoints_of_triL1_eq_diam (v := triCorner2 r)
          (by simp only [triCorner1, triCorner2, triL1]; omega)
      · exact mem_maxGeodesicEndpoints_of_triL1_eq_diam (v := triCorner0 r)
          (by simp only [triCorner2, triCorner0, triL1]; omega)
    · obtain ⟨hsum, hcases⟩ := mem_triCarbonDegTwo_iff.mp hd
      rcases hcases with ⟨ha, _, _⟩ | ⟨_, hb, _⟩ | ⟨_, _, hc⟩
      · exact mem_maxGeodesicEndpoints_of_triL1_eq_diam (v := triCorner0 r)
          (by simp only [triCorner0, triL1]; omega)
      · exact mem_maxGeodesicEndpoints_of_triL1_eq_diam (v := triCorner1 r)
          (by simp only [triCorner1, triL1]; omega)
      · exact mem_maxGeodesicEndpoints_of_triL1_eq_diam (v := triCorner2 r)
          (by simp only [triCorner2, triL1]; omega)
/-- No maximal geodesic in `triangularCarbonNanosheet r` has both endpoints in
`triCarbonDegTwo r`. -/
theorem no_maxGeodesic_between_degTwo {r : ℕ} ⦃u v : TriCarbonVertex r⦄
    (p : (triangularCarbonNanosheet r).Walk u v) (hp : p.IsMaximalGeodesic) :
    ¬ (u ∈ triCarbonDegTwo r ∧ v ∈ triCarbonDegTwo r) := by
  rintro ⟨hu, hv⟩
  obtain ⟨hsum_u, hu_cases⟩ := mem_triCarbonDegTwo_iff.mp hu
  obtain ⟨hsum_v, hv_cases⟩ := mem_triCarbonDegTwo_iff.mp hv
  have hlt_uv := coord_lt_of_isMaximalGeodesic_sum_succ hp hsum_u
  have hlt_vu := coord_lt_of_isMaximalGeodesic_sum_succ hp.reverse hsum_v
  omega
/-- The three corner vertices `triCarbonCorners r` form a geodesic transversal of
`triangularCarbonNanosheet r`. -/
theorem isGeodesicTransversal_triCarbonCorners (r : ℕ) :
    (triangularCarbonNanosheet r).IsGeodesicTransversal
      (triCarbonCorners r : Set (TriCarbonVertex r)) := by
  have hsdiff :
      maxGeodesicEndpointsFinset (triangularCarbonNanosheet r) \ triCarbonDegTwo r =
        triCarbonCorners r := by
    rw [maxGeodesicEndpointsFinset_triangularCarbonNanosheet,
      Finset.union_sdiff_cancel_right (disjoint_triCarbonCorners_triCarbonDegTwo r)]
  rw [← hsdiff]
  exact ob_endvertices_sdiff_isGeodesicTransversal no_maxGeodesic_between_degTwo
/-- Upper bound: the geodesic transversal number of `triangularCarbonNanosheet r` is at most `3`. -/
theorem geodesicTransversalNum_triangularCarbonNanosheet_le_three (r : ℕ) :
    (triangularCarbonNanosheet r).geodesicTransversalNum ≤ 3 :=
  (geodesicTransversalNum_le_of_isGeodesicTransversal
    (isGeodesicTransversal_triCarbonCorners r)).trans_eq (card_triCarbonCorners r)
end Endpoints

/-! ### 4. Explicit Diametral Maximal Geodesics and Exact Value for `2 ≤ r` -/

section MainTheorem
/-- Zigzag geodesic walk of length `2 * k` from `(k, m - k, c)` to `(0, m, c)` along a constant
third coordinate `c` (with `m + c = r + 1`). -/
def triZigZagWalk (r m c : ℕ) (hmc : m + c = r + 1) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (triangularCarbonNanosheet r).Walk
        ⟨(k, m - k, c), Or.inr (by dsimp; omega)⟩ ⟨(0, m, c), Or.inr (by dsimp; omega)⟩
  | 0, _ => .nil
  | k + 1, hk =>
    have hadj₁ : (triangularCarbonNanosheet r).Adj
        ⟨(k + 1, m - (k + 1), c), Or.inr (by dsimp; omega)⟩
        ⟨(k, m - (k + 1), c), Or.inl (by dsimp; omega)⟩ := by
      simp only [triangularCarbonNanosheet_adj, triL1]; omega
    have hadj₂ : (triangularCarbonNanosheet r).Adj
        ⟨(k, m - (k + 1), c), Or.inl (by dsimp; omega)⟩
        ⟨(k, m - k, c), Or.inr (by dsimp; omega)⟩ := by
      simp only [triangularCarbonNanosheet_adj, triL1]; omega
    .cons hadj₁ (.cons hadj₂ (triZigZagWalk r m c hmc k (Nat.le_of_succ_le hk)))

private lemma length_triZigZagWalk (r m c : ℕ) (hmc : m + c = r + 1) :
    ∀ (k : ℕ) (hk : k ≤ m), (triZigZagWalk r m c hmc k hk).length = 2 * k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [triZigZagWalk, Walk.length_cons,
      length_triZigZagWalk r m c hmc k (Nat.le_of_succ_le hk)]; omega

private lemma third_eq_of_mem_support_triZigZagWalk (r m c : ℕ) (hmc : m + c = r + 1) :
    ∀ (k : ℕ) (hk : k ≤ m) {w : TriCarbonVertex r},
      w ∈ (triZigZagWalk r m c hmc k hk).support → w.1.2.2 = c
  | 0, _, w, hw => by
    simp only [triZigZagWalk, Walk.support_nil, List.mem_singleton] at hw; subst hw; rfl
  | k + 1, hk, w, hw => by
    simp only [triZigZagWalk, Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | rfl | hw
    · rfl
    · rfl
    · exact third_eq_of_mem_support_triZigZagWalk r m c hmc k (Nat.le_of_succ_le hk) hw
/-- Boundary geodesic `B0` from `(r + 1, 0, 0)` to `(0, r + 1, 0)` along `c = 0`. -/
def triBoundaryWalk0 (r : ℕ) : (triangularCarbonNanosheet r).Walk (triCorner0 r) (triCorner1 r) :=
  (triZigZagWalk r (r + 1) 0 (by omega) (r + 1) (le_refl _)).copy
    (TriCarbonVertex.ext (by simp [triCorner0])) (TriCarbonVertex.ext rfl)
/-- Boundary geodesic `B1` obtained from `triBoundaryWalk0 r` by cyclic coordinate rotation. -/
def triBoundaryWalk1 (r : ℕ) : (triangularCarbonNanosheet r).Walk
    (triCarbonRotIso r (triCorner0 r)) (triCarbonRotIso r (triCorner1 r)) :=
  (triBoundaryWalk0 r).map (triCarbonRotIso r).toHom
/-- Boundary geodesic `B2` obtained from `triBoundaryWalk1 r` by cyclic coordinate rotation. -/
def triBoundaryWalk2 (r : ℕ) : (triangularCarbonNanosheet r).Walk
    (triCarbonRotIso r (triCarbonRotIso r (triCorner0 r)))
    (triCarbonRotIso r (triCarbonRotIso r (triCorner1 r))) :=
  (triBoundaryWalk1 r).map (triCarbonRotIso r).toHom
/-- `triBoundaryWalk0 r` is a maximal geodesic. -/
theorem isMaximalGeodesic_triBoundaryWalk0 (r : ℕ) : (triBoundaryWalk0 r).IsMaximalGeodesic := by
  refine isMaximalGeodesic_of_length_eq_diam (triBoundaryWalk0 r) ?_ ?_
  · rw [triBoundaryWalk0, Walk.length_copy, length_triZigZagWalk]; omega
  · simp only [triCorner0, triCorner1, triL1]; omega
/-- `triBoundaryWalk1 r` is a maximal geodesic. -/
theorem isMaximalGeodesic_triBoundaryWalk1 (r : ℕ) : (triBoundaryWalk1 r).IsMaximalGeodesic :=
  (isMaximalGeodesic_triBoundaryWalk0 r).map_iso (triCarbonRotIso r)
/-- `triBoundaryWalk2 r` is a maximal geodesic. -/
theorem isMaximalGeodesic_triBoundaryWalk2 (r : ℕ) : (triBoundaryWalk2 r).IsMaximalGeodesic :=
  (isMaximalGeodesic_triBoundaryWalk1 r).map_iso (triCarbonRotIso r)

private lemma mem_support_triBoundaryWalk0_third {r : ℕ} {w : TriCarbonVertex r}
    (hw : w ∈ (triBoundaryWalk0 r).support) : w.1.2.2 = 0 := by
  rw [triBoundaryWalk0, Walk.support_copy] at hw
  exact third_eq_of_mem_support_triZigZagWalk r (r + 1) 0 (by omega) (r + 1) (le_refl _) hw
private lemma mem_support_triBoundaryWalk1_second {r : ℕ} {w : TriCarbonVertex r}
    (hw : w ∈ (triBoundaryWalk1 r).support) : w.1.2.1 = 0 := by
  rw [triBoundaryWalk1, Walk.support_map, List.mem_map] at hw
  obtain ⟨u, hu, rfl⟩ := hw; exact mem_support_triBoundaryWalk0_third hu
private lemma mem_support_triBoundaryWalk2_first {r : ℕ} {w : TriCarbonVertex r}
    (hw : w ∈ (triBoundaryWalk2 r).support) : w.1.1 = 0 := by
  rw [triBoundaryWalk2, Walk.support_map, List.mem_map] at hw
  obtain ⟨u, hu, rfl⟩ := hw; exact mem_support_triBoundaryWalk1_second hu

/-- For `1 ≤ r`, no singleton `{w}` is a geodesic transversal of `triangularCarbonNanosheet r`. -/
theorem not_isGeodesicTransversal_singleton_triangularCarbonNanosheet {r : ℕ} (hr : 1 ≤ r)
    (w : TriCarbonVertex r) :
    ¬ (triangularCarbonNanosheet r).IsGeodesicTransversal ({w} : Set (TriCarbonVertex r)) := by
  intro hS
  obtain ⟨w, hx₀, hw_eq⟩ := hS (triBoundaryWalk0 r) (isMaximalGeodesic_triBoundaryWalk0 r)
  rw [Set.mem_singleton_iff] at hw_eq; subst hw_eq
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := hS (triBoundaryWalk1 r) (isMaximalGeodesic_triBoundaryWalk1 r)
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := hS (triBoundaryWalk2 r) (isMaximalGeodesic_triBoundaryWalk2 r)
  rw [Set.mem_singleton_iff] at hx₁_eq hx₂_eq; subst hx₁_eq hx₂_eq
  have hc := mem_support_triBoundaryWalk0_third hx₀
  have hb := mem_support_triBoundaryWalk1_second hx₁
  have ha := mem_support_triBoundaryWalk2_first hx₂
  have hsum := x₂.2; omega
/-- For `1 ≤ r`, the geodesic transversal number of `triangularCarbonNanosheet r` is at least
`2`. -/
theorem two_le_geodesicTransversalNum_triangularCarbonNanosheet {r : ℕ} (hr : 1 ≤ r) :
    2 ≤ (triangularCarbonNanosheet r).geodesicTransversalNum := by
  obtain ⟨S, hScard, hS⟩ :=
    (triangularCarbonNanosheet r).exists_finset_card_eq_geodesicTransversalNum
  have h1 : 1 ≤ (triangularCarbonNanosheet r).geodesicTransversalNum :=
    one_le_geodesicTransversalNum (triangularCarbonNanosheet r)
  by_contra! hlt
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  exact not_isGeodesicTransversal_singleton_triangularCarbonNanosheet hr w (by simpa using hS)

/-- Opposite boundary endpoint `(0, r, 1)` used in `triQuasiWalk0`. -/
def triQuasiEnd (r : ℕ) : TriCarbonVertex r := ⟨(0, r, 1), Or.inr (by dsimp; omega)⟩
/-- Shifted diametral geodesic `Q0` from `(r + 1, 0, 0)` to `(0, r, 1)` via `(r, 0, 0)` and
`(r, 0, 1)`. -/
def triQuasiWalk0 (r : ℕ) : (triangularCarbonNanosheet r).Walk (triCorner0 r) (triQuasiEnd r) :=
  have hadj₁ : (triangularCarbonNanosheet r).Adj (triCorner0 r) ⟨(r, 0, 0), Or.inl rfl⟩ := by
    simp only [triCorner0, triangularCarbonNanosheet_adj, triL1]; omega
  have hadj₂ : (triangularCarbonNanosheet r).Adj ⟨(r, 0, 0), Or.inl rfl⟩
      ⟨(r, r - r, 1), Or.inr (by dsimp; omega)⟩ := by
    simp only [triangularCarbonNanosheet_adj, triL1]; omega
  .cons hadj₁ (.cons hadj₂
    ((triZigZagWalk r r 1 (by omega) r (le_refl r)).copy rfl (TriCarbonVertex.ext rfl)))
/-- Shifted diametral geodesic `Q1` obtained from `triQuasiWalk0 r` by cyclic rotation. -/
def triQuasiWalk1 (r : ℕ) : (triangularCarbonNanosheet r).Walk
    (triCarbonRotIso r (triCorner0 r)) (triCarbonRotIso r (triQuasiEnd r)) :=
  (triQuasiWalk0 r).map (triCarbonRotIso r).toHom
/-- Shifted diametral geodesic `Q2` obtained from `triQuasiWalk1 r` by cyclic rotation. -/
def triQuasiWalk2 (r : ℕ) : (triangularCarbonNanosheet r).Walk
    (triCarbonRotIso r (triCarbonRotIso r (triCorner0 r)))
    (triCarbonRotIso r (triCarbonRotIso r (triQuasiEnd r))) :=
  (triQuasiWalk1 r).map (triCarbonRotIso r).toHom
/-- `triQuasiWalk0 r` is a maximal geodesic. -/
theorem isMaximalGeodesic_triQuasiWalk0 (r : ℕ) : (triQuasiWalk0 r).IsMaximalGeodesic := by
  refine isMaximalGeodesic_of_length_eq_diam (triQuasiWalk0 r) ?_ ?_
  · rw [triQuasiWalk0, Walk.length_cons, Walk.length_cons, Walk.length_copy, length_triZigZagWalk]
  · simp only [triCorner0, triQuasiEnd, triL1]; omega
/-- `triQuasiWalk1 r` is a maximal geodesic. -/
theorem isMaximalGeodesic_triQuasiWalk1 (r : ℕ) : (triQuasiWalk1 r).IsMaximalGeodesic :=
  (isMaximalGeodesic_triQuasiWalk0 r).map_iso (triCarbonRotIso r)
/-- `triQuasiWalk2 r` is a maximal geodesic. -/
theorem isMaximalGeodesic_triQuasiWalk2 (r : ℕ) : (triQuasiWalk2 r).IsMaximalGeodesic :=
  (isMaximalGeodesic_triQuasiWalk1 r).map_iso (triCarbonRotIso r)
private lemma mem_support_triQuasiWalk0_inv {r : ℕ} {w : TriCarbonVertex r}
    (hw : w ∈ (triQuasiWalk0 r).support) : w.1.2.2 ≤ 1 ∧ (w.1.2.2 = 0 → r ≤ w.1.1) := by
  simp only [triQuasiWalk0, Walk.support_cons, Walk.support_copy, List.mem_cons] at hw
  rcases hw with rfl | rfl | hw
  · dsimp [triCorner0]; omega
  · dsimp; omega
  · have hc := third_eq_of_mem_support_triZigZagWalk r r 1 (by omega) r (le_refl r) hw; omega
private lemma mem_support_triQuasiWalk2_inv {r : ℕ} {w : TriCarbonVertex r}
    (hw : w ∈ (triQuasiWalk2 r).support) : w.1.1 ≤ 1 ∧ (w.1.1 = 0 → r ≤ w.1.2.1) := by
  rw [triQuasiWalk2, triQuasiWalk1, Walk.support_map, Walk.support_map, List.mem_map] at hw
  obtain ⟨u, hu, rfl⟩ := hw; rw [List.mem_map] at hu; obtain ⟨v, hv, rfl⟩ := hu
  simpa using mem_support_triQuasiWalk0_inv hv
private lemma not_isGeodesicTransversal_pair_of_fst_snd_zero {r : ℕ} (hr : 2 ≤ r)
    {p q : TriCarbonVertex r} (hp1 : p.1.1 = 0) (hp2 : p.1.2.1 = 0) :
    ¬ (triangularCarbonNanosheet r).IsGeodesicTransversal ({p, q} : Set (TriCarbonVertex r)) := by
  intro hS; have hp3 : 2 ≤ p.1.2.2 := by have hsum := p.2; omega
  obtain ⟨x, hxB0, rfl | rfl⟩ := hS (triBoundaryWalk0 r) (isMaximalGeodesic_triBoundaryWalk0 r)
  · have hc := mem_support_triBoundaryWalk0_third hxB0; omega
  · obtain ⟨y, hyQ0, rfl | rfl⟩ := hS (triQuasiWalk0 r) (isMaximalGeodesic_triQuasiWalk0 r)
    · have hc := (mem_support_triQuasiWalk0_inv hyQ0).1; omega
    · obtain ⟨z, hzQ2, rfl | rfl⟩ := hS (triQuasiWalk2 r) (isMaximalGeodesic_triQuasiWalk2 r)
      · have hinv := (mem_support_triQuasiWalk2_inv hzQ2).2 hp1; omega
      · have hzc := mem_support_triBoundaryWalk0_third hxB0
        have hza_ge := (mem_support_triQuasiWalk0_inv hyQ0).2 hzc
        have hza_le := (mem_support_triQuasiWalk2_inv hzQ2).1; omega
private lemma not_isGeodesicTransversal_pair_of_two_zeros {r : ℕ} (hr : 2 ≤ r)
    {p q : TriCarbonVertex r}
    (hz : (p.1.1 = 0 ∧ p.1.2.1 = 0) ∨ (p.1.1 = 0 ∧ p.1.2.2 = 0) ∨ (p.1.2.1 = 0 ∧ p.1.2.2 = 0)) :
    ¬ (triangularCarbonNanosheet r).IsGeodesicTransversal ({p, q} : Set (TriCarbonVertex r)) := by
  let rot := triCarbonRotIso r
  rcases hz with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · exact not_isGeodesicTransversal_pair_of_fst_snd_zero hr ha hb
  · intro hS; exact not_isGeodesicTransversal_pair_of_fst_snd_zero hr hc ha
      (by simpa [Set.image_pair] using (rot.symm.isGeodesicTransversal_iff (S := {p, q})).mpr hS)
  · intro hS; exact not_isGeodesicTransversal_pair_of_fst_snd_zero hr hb hc
      (by simpa [Set.image_pair] using (rot.isGeodesicTransversal_iff (S := {p, q})).mpr hS)
/-- For `2 ≤ r`, no two-vertex set `{p, q}` is a geodesic transversal of
`triangularCarbonNanosheet r`. -/
theorem not_isGeodesicTransversal_pair_triangularCarbonNanosheet {r : ℕ} (hr : 2 ≤ r)
    (p q : TriCarbonVertex r) :
    ¬ (triangularCarbonNanosheet r).IsGeodesicTransversal ({p, q} : Set (TriCarbonVertex r)) := by
  intro hS
  obtain ⟨x₀, hx₀, hx₀pq⟩ := hS (triBoundaryWalk0 r) (isMaximalGeodesic_triBoundaryWalk0 r)
  obtain ⟨x₁, hx₁, hx₁pq⟩ := hS (triBoundaryWalk1 r) (isMaximalGeodesic_triBoundaryWalk1 r)
  obtain ⟨x₂, hx₂, hx₂pq⟩ := hS (triBoundaryWalk2 r) (isMaximalGeodesic_triBoundaryWalk2 r)
  have h0 : p.1.2.2 = 0 ∨ q.1.2.2 = 0 := by
    rcases hx₀pq with rfl | rfl <;> [left; right] <;> exact mem_support_triBoundaryWalk0_third hx₀
  have h1 : p.1.2.1 = 0 ∨ q.1.2.1 = 0 := by
    rcases hx₁pq with rfl | rfl <;> [left; right] <;> exact mem_support_triBoundaryWalk1_second hx₁
  have h2 : p.1.1 = 0 ∨ q.1.1 = 0 := by
    rcases hx₂pq with rfl | rfl <;> [left; right] <;> exact mem_support_triBoundaryWalk2_first hx₂
  have hp_or_hq :
      ((p.1.1 = 0 ∧ p.1.2.1 = 0) ∨ (p.1.1 = 0 ∧ p.1.2.2 = 0) ∨ (p.1.2.1 = 0 ∧ p.1.2.2 = 0)) ∨
        ((q.1.1 = 0 ∧ q.1.2.1 = 0) ∨ (q.1.1 = 0 ∧ q.1.2.2 = 0) ∨ (q.1.2.1 = 0 ∧ q.1.2.2 = 0)) := by
    omega
  rcases hp_or_hq with hpz | hqz
  · exact not_isGeodesicTransversal_pair_of_two_zeros hr hpz hS
  · exact not_isGeodesicTransversal_pair_of_two_zeros hr hqz (Set.pair_comm p q ▸ hS)
/-- Lower bound: for `2 ≤ r`, the geodesic transversal number of `triangularCarbonNanosheet r` is
at least `3`. -/
theorem three_le_geodesicTransversalNum_triangularCarbonNanosheet {r : ℕ} (hr : 2 ≤ r) :
    3 ≤ (triangularCarbonNanosheet r).geodesicTransversalNum := by
  obtain ⟨S, hScard, hS⟩ :=
    (triangularCarbonNanosheet r).exists_finset_card_eq_geodesicTransversalNum
  have h2 := two_le_geodesicTransversalNum_triangularCarbonNanosheet (r := r) (by omega)
  by_contra! hlt; obtain ⟨p, q, -, rfl⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
  exact not_isGeodesicTransversal_pair_triangularCarbonNanosheet hr p q (by simpa using hS)
/-- For `2 ≤ r`, the `r`-layer triangular carbon nanosheet has geodesic transversal number `3`. -/
theorem pgt_tri_car_nano {r : ℕ} (hr : 2 ≤ r) :
    (triangularCarbonNanosheet r).geodesicTransversalNum = 3 :=
  le_antisymm (geodesicTransversalNum_triangularCarbonNanosheet_le_three r)
    (three_le_geodesicTransversalNum_triangularCarbonNanosheet hr)
end MainTheorem

/-! ### 5. Single-Layer Companion Evaluation (`r = 1`) and Concrete Witnesses -/

section Witnesses
private lemma mem_support_pair_of_start_corner12 {u v : TriCarbonVertex 1}
    (p : (triangularCarbonNanosheet 1).Walk u v) (hp : p.IsMaximalGeodesic)
    (hu : u = triCorner1 1 ∨ u = triCorner2 1) :
    ∃ w ∈ p.support,
      w = (⟨(0, 1, 0), Or.inl rfl⟩ : TriCarbonVertex 1) ∨
        w = (⟨(0, 0, 1), Or.inl rfl⟩ : TriCarbonVertex 1) := by
  cases p with
  | nil =>
    have hleft := ((Walk.isMaximalGeodesic_iff_forall_adj (.nil :
      (triangularCarbonNanosheet 1).Walk u u)).mp hp).2.1
    rcases hu with rfl | rfl
    · have hle := hleft ⟨(0, 1, 0), Or.inl rfl⟩ (by decide)
      simp only [dist_triangularCarbonNanosheet, dist_self] at hle; exact absurd hle (by decide)
    · have hle := hleft ⟨(0, 0, 1), Or.inl rfl⟩ (by decide)
      simp only [dist_triangularCarbonNanosheet, dist_self] at hle; exact absurd hle (by decide)
  | @cons _ w _ hadj q =>
    refine ⟨w, by simp, ?_⟩; rcases w with ⟨⟨a, b, c⟩, hw⟩; dsimp at hw
    rcases hu with rfl | rfl
    · left; apply TriCarbonVertex.ext
      simp only [triCorner1, triangularCarbonNanosheet_adj, triL1] at hadj
      dsimp at hadj; simp only [Prod.mk.injEq]; omega
    · right; apply TriCarbonVertex.ext
      simp only [triCorner2, triangularCarbonNanosheet_adj, triL1] at hadj
      dsimp at hadj; simp only [Prod.mk.injEq]; omega
private lemma mem_support_pair_of_start_corner0 {v : TriCarbonVertex 1}
    (p : (triangularCarbonNanosheet 1).Walk (triCorner0 1) v) (hp : p.IsMaximalGeodesic)
    (hv12 : ¬ (v = triCorner1 1 ∨ v = triCorner2 1)) :
    ∃ w ∈ p.support, w = (⟨(0, 1, 0), Or.inl rfl⟩ : TriCarbonVertex 1) ∨
      w = (⟨(0, 0, 1), Or.inl rfl⟩ : TriCarbonVertex 1) := by
  have hv_end : v ∈ triCarbonCorners 1 ∪ triCarbonDegTwo 1 := by
    rw [← maxGeodesicEndpointsFinset_triangularCarbonNanosheet, mem_maxGeodesicEndpointsFinset]
    exact mem_maxGeodesicEndpoints_iff.mpr ⟨_, _, hp.reverse⟩
  have hv_val : v = ⟨(0, 1, 1), Or.inr rfl⟩ := by
    have hright := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hp).2.2
    rcases Finset.mem_union.mp hv_end with hvc | hvd
    · rcases mem_triCarbonCorners_iff.mp hvc with rfl | h1 | h2
      · have hle := hright ⟨(1, 0, 0), Or.inl rfl⟩ (by decide)
        simp only [dist_triangularCarbonNanosheet, dist_self] at hle; exact absurd hle (by decide)
      · exact (hv12 (Or.inl h1)).elim
      · exact (hv12 (Or.inr h2)).elim
    · obtain ⟨hv_sum, hv_cases⟩ := mem_triCarbonDegTwo_iff.mp hvd
      rcases v with ⟨⟨x, y, z⟩, hv_mem⟩; dsimp at hv_sum hv_cases hv_mem
      rcases hv_cases with ⟨rfl, hy, hz⟩ | ⟨hx, rfl, hz⟩ | ⟨hx, hy, rfl⟩
      · obtain ⟨rfl, rfl⟩ : y = 1 ∧ z = 1 := by omega
        rfl
      · obtain ⟨rfl, rfl⟩ : x = 1 ∧ z = 1 := by omega
        have hle := hright ⟨(0, 0, 1), Or.inl rfl⟩ (by simp [triL1])
        simp only [dist_triangularCarbonNanosheet] at hle; exact absurd hle (by decide)
      · obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 1 := by omega
        have hle := hright ⟨(0, 1, 0), Or.inl rfl⟩ (by simp [triL1])
        simp only [dist_triangularCarbonNanosheet] at hle; exact absurd hle (by decide)
  subst hv_val
  cases hrev : p.reverse with
  | @cons _ w _ hadj q =>
    have hw_mem : w ∈ p.support := by rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
    refine ⟨w, hw_mem, ?_⟩; rcases w with ⟨⟨a, b, c⟩, hw⟩; dsimp at hw
    simp only [triangularCarbonNanosheet_adj, triL1] at hadj
    rcases (by omega : (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1)) with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The `1`-layer triangular carbon nanosheet (a single hexagon with three alternating pendant
vertices) has geodesic transversal number `2`. -/
theorem geodesicTransversalNum_triangularCarbonNanosheet_one :
    (triangularCarbonNanosheet 1).geodesicTransversalNum = 2 := by
  refine le_antisymm ?_ (two_le_geodesicTransversalNum_triangularCarbonNanosheet (le_refl 1))
  let s₁ : TriCarbonVertex 1 := ⟨(0, 1, 0), Or.inl rfl⟩
  let s₂ : TriCarbonVertex 1 := ⟨(0, 0, 1), Or.inl rfl⟩
  let S : Finset (TriCarbonVertex 1) := {s₁, s₂}
  have hs12 : s₁ ≠ s₂ := by decide
  have hS : (triangularCarbonNanosheet 1).IsGeodesicTransversal (S : Set (TriCarbonVertex 1)) := by
    rw [isGeodesicTransversal_def]; intro u v p hp
    have hu_end : u ∈ triCarbonCorners 1 ∪ triCarbonDegTwo 1 := by
      rw [← maxGeodesicEndpointsFinset_triangularCarbonNanosheet, mem_maxGeodesicEndpointsFinset]
      exact mem_maxGeodesicEndpoints_iff.mpr ⟨_, _, hp⟩
    have hv_end : v ∈ triCarbonCorners 1 ∪ triCarbonDegTwo 1 := by
      rw [← maxGeodesicEndpointsFinset_triangularCarbonNanosheet, mem_maxGeodesicEndpointsFinset]
      exact mem_maxGeodesicEndpoints_iff.mpr ⟨_, _, hp.reverse⟩
    have hnot_both := no_maxGeodesic_between_degTwo p hp
    have hcorner_or : u ∈ triCarbonCorners 1 ∨ v ∈ triCarbonCorners 1 := by
      rw [Finset.mem_union] at hu_end hv_end; tauto
    by_cases hu12 : u = triCorner1 1 ∨ u = triCorner2 1
    · obtain ⟨w, hw, hws⟩ := mem_support_pair_of_start_corner12 p hp hu12
      exact ⟨w, hw, by simpa [S, s₁, s₂] using hws⟩
    · by_cases hv12 : v = triCorner1 1 ∨ v = triCorner2 1
      · obtain ⟨w, hw, hws⟩ := mem_support_pair_of_start_corner12 p.reverse hp.reverse hv12
        rw [Walk.support_reverse, List.mem_reverse] at hw
        exact ⟨w, hw, by simpa [S, s₁, s₂] using hws⟩
      · rcases hcorner_or with huc | hvc
        · rcases mem_triCarbonCorners_iff.mp huc with rfl | h1 | h2
          · obtain ⟨w, hw, hws⟩ := mem_support_pair_of_start_corner0 p hp hv12
            exact ⟨w, hw, by simpa [S, s₁, s₂] using hws⟩
          · exact (hu12 (Or.inl h1)).elim
          · exact (hu12 (Or.inr h2)).elim
        · rcases mem_triCarbonCorners_iff.mp hvc with rfl | h1 | h2
          · obtain ⟨w, hw, hws⟩ := mem_support_pair_of_start_corner0 p.reverse hp.reverse hu12
            rw [Walk.support_reverse, List.mem_reverse] at hw
            exact ⟨w, hw, by simpa [S, s₁, s₂] using hws⟩
          · exact (hv12 (Or.inl h1)).elim
          · exact (hv12 (Or.inr h2)).elim
  exact (geodesicTransversalNum_le_of_isGeodesicTransversal hS).trans_eq (Finset.card_pair hs12)
/-- The `1`-layer triangular carbon nanosheet has `9` vertices. -/
theorem card_triCarbonVertex_one : Fintype.card (TriCarbonVertex 1) = 9 := card_triCarbonVertex 1
/-- The `3`-layer triangular carbon nanosheet has `25` vertices. -/
theorem card_triCarbonVertex_three : Fintype.card (TriCarbonVertex 3) = 25 := card_triCarbonVertex 3
/-- Non-vacuity witness: the three corners of the `3`-layer triangular carbon nanosheet form a
geodesic transversal. -/
theorem isGeodesicTransversal_triCarbonCorners_three :
    (triangularCarbonNanosheet 3).IsGeodesicTransversal
      (triCarbonCorners 3 : Set (TriCarbonVertex 3)) :=
  isGeodesicTransversal_triCarbonCorners 3
/-- Non-vacuity witness: the `3`-layer triangular carbon nanosheet has geodesic transversal number
`3`. -/
theorem geodesicTransversalNum_triangularCarbonNanosheet_three :
    (triangularCarbonNanosheet 3).geodesicTransversalNum = 3 :=
  pgt_tri_car_nano (by decide : 2 ≤ 3)
end Witnesses

end Papers.arxiv_2109_09372
