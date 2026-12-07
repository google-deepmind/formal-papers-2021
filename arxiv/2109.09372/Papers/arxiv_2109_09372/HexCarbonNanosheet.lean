module

public import Papers.arxiv_2109_09372.LeafAttachment

/-!
# Hexagonal Carbon Nanosheets, Central Hexagon, and Layer Distance

Formalization of the `r`-layer hexagonal carbon nanosheet (Section 5,
`geodesic_transversal_problem_on_networks.tex`, lines 308–341)
for:

* Paul Manuel, Boštjan Brešar, and Sandi Klavžar,
  *The geodesic transversal problem on some networks*,
  `arXiv:2109.09372v2` (`https://arxiv.org/abs/2109.09372`),
  dedicated to the public domain under `CC0 1.0 Universal`
  (`https://creativecommons.org/publicdomain/zero/1.0/`).

We construct the `r`-layer hexagonal carbon nanosheet (`hexCarbonNanosheet r`) via signed odd
coordinates `(a, b, c) : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)` satisfying
`a + b + c + 2 = 3 * r ∨ a + b + c + 1 = 3 * r`, with adjacency defined by unit `ℓ¹` distance:

1. **Vertex carrier and exact count (`HexCarbonVertex r`)**: explicit folded equivalence
   `hexCarbonVertexEquiv` with `Fin 2 × Fin 3 × Fin r × Fin r`, yielding
   `Fintype.card (HexCarbonVertex r) = 6 * r ^ 2` (`card_hexCarbonVertex`).
2. **Central hexagon `C`, graph distance `d(x, C)`, and connectivity**: `hexCentralHexagon r`
   (`(hexCarbonNanosheet r).induce (hexCentralHexagon r : Set _) ≃g cycleGraph 6`), exact
   equivalence between graph distance to `C` (`hexDistToCenter r x`) and coordinate layer
   `hexLayer x`, connectedness (`connected_hexCarbonNanosheet`), and non-acyclicity
   (`not_isAcyclic_hexCarbonNanosheet`).
3. **Neighbor-layer transitions, exact vertex degrees, and boundary bijection**:
   even/odd layer transitions (`hexLayer_adj_of_even`, `hexLayer_adj_of_odd`), the degree formula
   `degree_hexCarbonNanosheet_eq_ite` (`2` on `hexLayer x = 2 * r - 2` and `3` elsewhere), and
   the boundary bijection `hexBoundaryEquiv` (`≃ Fin 2 × Fin 3 × Fin r`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2109_09372`:

* `HexCarbonVertex`, `instDecidableEqHexCarbonVertex`, `hexCarbonVertexEquiv`,
  `instFintypeHexCarbonVertex`, `card_hexCarbonVertex`, `hexL1`, `hexL1_def`,
  `hexCarbonNanosheet`, `hexCarbonNanosheet_def`, `hexCarbonNanosheet_adj`,
  `instDecidableRelHexCarbonNanosheetAdj`.
* `hexLayer`, `hexLayer_def`, `hexLayer_le`, `hexCentralHexagon`, `hexCentralHexagon_def`,
  `mem_hexCentralHexagon_iff`, `hexCentralHexagonIsoCycleSix`, `connected_hexCarbonNanosheet`,
  `not_isAcyclic_hexCarbonNanosheet`, `hexDistToCenter`, `hexDistToCenter_def`,
  `hexDistToCenter_eq_hexLayer`.
* `hexLayer_adj_of_even`, `hexLayer_adj_of_odd`, `degree_hexCarbonNanosheet_eq_ite`,
  `hexBoundaryEquiv`.

## Source correspondence

Corresponds to `geodesic_transversal_problem_on_networks.tex`
(Section 5, lines 308–341; edge counts, layer matching `M`, and independent transversal `M'` live
in `Papers.arxiv_2109_09372.HexCarbonMatching`):

* `r`-layer hexagonal carbon nanosheet and central hexagon `C` (lines 308–328):
  `HexCarbonVertex`, `card_hexCarbonVertex`, `hexCarbonNanosheet`, `hexCentralHexagon`,
  `hexCentralHexagonIsoCycleSix`, `connected_hexCarbonNanosheet`,
  `not_isAcyclic_hexCarbonNanosheet`, `hexDistToCenter`, `hexDistToCenter_eq_hexLayer`,
  `hexLayer_adj_of_even`, `hexLayer_adj_of_odd`, `degree_hexCarbonNanosheet_eq_ite`,
  `hexBoundaryEquiv`.
-/

public section

namespace Papers.arxiv_2109_09372

open SimpleGraph

/-! ### 1. Vertex Carrier, Folded Bijection, and Graph Structure -/

section Carrier

/-- Vertex type of the `r`-layer hexagonal carbon nanosheet: coordinate triples
`(a, b, c) : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)` whose sum is `3 * r - 2` or `3 * r - 1`
(expressed additively as `+ 2 = 3 * r` or `+ 1 = 3 * r`). -/
@[ext]
structure HexCarbonVertex (r : ℕ) : Type where
  /-- Underlying `Fin (2 * r)` coordinate triple `(a, b, c)`. -/
  val : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)
  /-- Bipartite layer sum `a + b + c + 2 = 3 * r ∨ a + b + c + 1 = 3 * r`. -/
  property : val.1.1 + val.2.1.1 + val.2.2.1 + 2 = 3 * r ∨
    val.1.1 + val.2.1.1 + val.2.2.1 + 1 = 3 * r

/-- Decidable equality on `HexCarbonVertex r`. -/
instance instDecidableEqHexCarbonVertex (r : ℕ) : DecidableEq (HexCarbonVertex r) :=
  fun u v ↦ if h : u.1 = v.1 then isTrue (HexCarbonVertex.ext h)
    else isFalse fun huv ↦ h (congrArg HexCarbonVertex.val huv)

private def sliceBase (r : ℕ) (i j : Fin r) :
    Fin (2 * r) × Fin (2 * r) × Fin (2 * r) :=
  if _ : i.1 + j.1 < r then
    (⟨r + i.1, by have := i.isLt; omega⟩,
     ⟨r + j.1, by have := j.isLt; omega⟩,
     ⟨r - 1 - i.1 - j.1, by have := i.isLt; omega⟩)
  else
    (⟨i.1, by have := i.isLt; omega⟩,
     ⟨j.1, by have := j.isLt; omega⟩,
     ⟨3 * r - 1 - i.1 - j.1, by have := i.isLt; omega⟩)

private lemma sliceBase_lt {r : ℕ} {i j : Fin r} (h : i.1 + j.1 < r) :
    sliceBase r i j =
      (⟨r + i.1, by have := i.isLt; omega⟩,
       ⟨r + j.1, by have := j.isLt; omega⟩,
       ⟨r - 1 - i.1 - j.1, by have := i.isLt; omega⟩) := by
  simp [sliceBase, h]

private lemma sliceBase_nlt {r : ℕ} {i j : Fin r} (h : ¬ i.1 + j.1 < r) :
    sliceBase r i j =
      (⟨i.1, by have := i.isLt; omega⟩,
       ⟨j.1, by have := j.isLt; omega⟩,
       ⟨3 * r - 1 - i.1 - j.1, by have := i.isLt; omega⟩) := by
  simp [sliceBase, h]

private def sliceOneToTriple (r : ℕ) (sec : Fin 3) (i j : Fin r) :
    Fin (2 * r) × Fin (2 * r) × Fin (2 * r) :=
  let t := sliceBase r i j
  if sec = 0 then t
  else if sec = 1 then (t.2.2, t.1, t.2.1)
  else (t.2.1, t.2.2, t.1)

private lemma sliceOneToTriple_zero (r : ℕ) (i j : Fin r) :
    sliceOneToTriple r 0 i j = sliceBase r i j := by
  simp [sliceOneToTriple]

private lemma sliceOneToTriple_one (r : ℕ) (i j : Fin r) :
    sliceOneToTriple r 1 i j =
      ((sliceBase r i j).2.2, (sliceBase r i j).1, (sliceBase r i j).2.1) := by
  simp [sliceOneToTriple, show (1 : Fin 3) ≠ 0 by decide]

private lemma sliceOneToTriple_two (r : ℕ) (i j : Fin r) :
    sliceOneToTriple r 2 i j =
      ((sliceBase r i j).2.1, (sliceBase r i j).2.2, (sliceBase r i j).1) := by
  simp [sliceOneToTriple, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private lemma sliceOneToTriple_sum (r : ℕ) (sec : Fin 3) (i j : Fin r) :
    (sliceOneToTriple r sec i j).1.1 + (sliceOneToTriple r sec i j).2.1.1 +
      (sliceOneToTriple r sec i j).2.2.1 + 1 = 3 * r := by
  have hi := i.isLt; have hj := j.isLt
  fin_cases sec <;> by_cases hij : i.1 + j.1 < r <;>
    simp [sliceOneToTriple_zero, sliceOneToTriple_one, sliceOneToTriple_two,
      sliceBase_lt, sliceBase_nlt, hij] <;> omega

private def sliceOneInv (r : ℕ) (p : Fin (2 * r) × Fin (2 * r) × Fin (2 * r))
    (hp : p.1.1 + p.2.1.1 + p.2.2.1 + 1 = 3 * r) : Fin 3 × Fin r × Fin r :=
  if h₁ : r ≤ p.1.1 ∧ r ≤ p.2.1.1 then
    (0, ⟨p.1.1 - r, by have := p.1.isLt; omega⟩, ⟨p.2.1.1 - r, by have := p.2.1.isLt; omega⟩)
  else if h₂ : p.1.1 < r ∧ p.2.1.1 < r then (0, ⟨p.1.1, h₂.1⟩, ⟨p.2.1.1, h₂.2⟩)
  else if h₃ : r ≤ p.2.1.1 ∧ r ≤ p.2.2.1 then
    (1, ⟨p.2.1.1 - r, by have := p.2.1.isLt; omega⟩, ⟨p.2.2.1 - r, by have := p.2.2.isLt; omega⟩)
  else if h₄ : p.2.1.1 < r ∧ p.2.2.1 < r then (1, ⟨p.2.1.1, h₄.1⟩, ⟨p.2.2.1, h₄.2⟩)
  else if h₅ : r ≤ p.2.2.1 ∧ r ≤ p.1.1 then
    (2, ⟨p.2.2.1 - r, by have := p.2.2.isLt; omega⟩, ⟨p.1.1 - r, by have := p.1.isLt; omega⟩)
  else (2, ⟨p.2.2.1, by omega⟩, ⟨p.1.1, by omega⟩)

private lemma sliceOneInv_congr {r : ℕ} {p q : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)}
    (hpq : p = q) (hp : p.1.1 + p.2.1.1 + p.2.2.1 + 1 = 3 * r)
    (hq : q.1.1 + q.2.1.1 + q.2.2.1 + 1 = 3 * r) :
    sliceOneInv r p hp = sliceOneInv r q hq := by
  subst hpq; rfl

private lemma sliceOneInv_left {r : ℕ} (sec : Fin 3) (i j : Fin r) :
    sliceOneInv r (sliceOneToTriple r sec i j) (sliceOneToTriple_sum r sec i j) =
      (sec, i, j) := by
  have hi := i.isLt; have hj := j.isLt
  have hsec : sec = 0 ∨ sec = 1 ∨ sec = 2 := by fin_cases sec <;> decide
  rcases hsec with rfl | rfl | rfl <;> by_cases hij : i.1 + j.1 < r
  · refine (sliceOneInv_congr (by rw [sliceOneToTriple_zero, sliceBase_lt hij]) _
        (by dsimp; omega)).trans ?_
    simp only [sliceOneInv, dite_eq_left (show r ≤ r + i.1 ∧ r ≤ r + j.1 by omega)]
    exact Prod.ext rfl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · refine (sliceOneInv_congr (by rw [sliceOneToTriple_zero, sliceBase_nlt hij]) _
        (by dsimp; omega)).trans ?_
    simp only [sliceOneInv, dite_eq_right (show ¬ (r ≤ i.1 ∧ r ≤ j.1) by omega),
      dite_eq_left (show i.1 < r ∧ j.1 < r from ⟨hi, hj⟩)]
  · refine (sliceOneInv_congr (by rw [sliceOneToTriple_one, sliceBase_lt hij]) _
        (by dsimp; omega)).trans ?_
    simp only [sliceOneInv,
      dite_eq_right (show ¬ (r ≤ r - 1 - i.1 - j.1 ∧ r ≤ r + i.1) by omega),
      dite_eq_right (show ¬ (r - 1 - i.1 - j.1 < r ∧ r + i.1 < r) by omega),
      dite_eq_left (show r ≤ r + i.1 ∧ r ≤ r + j.1 by omega)]
    exact Prod.ext rfl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · refine (sliceOneInv_congr (by rw [sliceOneToTriple_one, sliceBase_nlt hij]) _
        (by dsimp; omega)).trans ?_
    simp only [sliceOneInv,
      dite_eq_right (show ¬ (r ≤ 3 * r - 1 - i.1 - j.1 ∧ r ≤ i.1) by omega),
      dite_eq_right (show ¬ (3 * r - 1 - i.1 - j.1 < r ∧ i.1 < r) by omega),
      dite_eq_right (show ¬ (r ≤ i.1 ∧ r ≤ j.1) by omega),
      dite_eq_left (show i.1 < r ∧ j.1 < r from ⟨hi, hj⟩)]
  · refine (sliceOneInv_congr (by rw [sliceOneToTriple_two, sliceBase_lt hij]) _
        (by dsimp; omega)).trans ?_
    simp only [sliceOneInv,
      dite_eq_right (show ¬ (r ≤ r + j.1 ∧ r ≤ r - 1 - i.1 - j.1) by omega),
      dite_eq_right (show ¬ (r + j.1 < r ∧ r - 1 - i.1 - j.1 < r) by omega),
      dite_eq_right (show ¬ (r ≤ r - 1 - i.1 - j.1 ∧ r ≤ r + i.1) by omega),
      dite_eq_right (show ¬ (r - 1 - i.1 - j.1 < r ∧ r + i.1 < r) by omega),
      dite_eq_left (show r ≤ r + i.1 ∧ r ≤ r + j.1 by omega)]
    exact Prod.ext rfl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · refine (sliceOneInv_congr (by rw [sliceOneToTriple_two, sliceBase_nlt hij]) _
        (by dsimp; omega)).trans ?_
    simp only [sliceOneInv,
      dite_eq_right (show ¬ (r ≤ j.1 ∧ r ≤ 3 * r - 1 - i.1 - j.1) by omega),
      dite_eq_right (show ¬ (j.1 < r ∧ 3 * r - 1 - i.1 - j.1 < r) by omega),
      dite_eq_right (show ¬ (r ≤ 3 * r - 1 - i.1 - j.1 ∧ r ≤ i.1) by omega),
      dite_eq_right (show ¬ (3 * r - 1 - i.1 - j.1 < r ∧ i.1 < r) by omega),
      dite_eq_right (show ¬ (r ≤ i.1 ∧ r ≤ j.1) by omega)]

private lemma sliceOneInv_right {r : ℕ} (p : Fin (2 * r) × Fin (2 * r) × Fin (2 * r))
    (hp : p.1.1 + p.2.1.1 + p.2.2.1 + 1 = 3 * r) :
    let q := sliceOneInv r p hp
    sliceOneToTriple r q.1 q.2.1 q.2.2 = p := by
  rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  dsimp at hp
  dsimp only [sliceOneInv]
  split_ifs with h₁ h₂ h₃ h₄ h₅
  · rw [sliceOneToTriple_zero, sliceBase_lt (by dsimp; omega)]
    exact Prod.ext (Fin.ext (by dsimp; omega))
      (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · rw [sliceOneToTriple_zero, sliceBase_nlt (by dsimp; omega)]
    exact Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
  · rw [sliceOneToTriple_one, sliceBase_lt (by dsimp; omega)]
    exact Prod.ext (Fin.ext (by dsimp; omega))
      (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · rw [sliceOneToTriple_one, sliceBase_nlt (by dsimp; omega)]
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
  · rw [sliceOneToTriple_two, sliceBase_lt (by dsimp; omega)]
    exact Prod.ext (Fin.ext (by dsimp; omega))
      (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · rw [sliceOneToTriple_two, sliceBase_nlt (by dsimp; omega)]
    exact Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl))

private lemma revTriple_sum {r : ℕ} {p : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)}
    (hp : p.1.1 + p.2.1.1 + p.2.2.1 + 1 = 3 * r) :
    (Fin.rev p.1).1 + (Fin.rev p.2.1).1 + (Fin.rev p.2.2).1 + 2 = 3 * r := by
  simp only [Fin.val_rev]; have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.isLt; omega

private lemma revTriple_sum_inv {r : ℕ} {p : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)}
    (hp : p.1.1 + p.2.1.1 + p.2.2.1 + 2 = 3 * r) :
    (Fin.rev p.1).1 + (Fin.rev p.2.1).1 + (Fin.rev p.2.2).1 + 1 = 3 * r := by
  simp only [Fin.val_rev]; have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.isLt; omega

/-- Explicit equivalence folding the bipartite hexagonal nanosheet `HexCarbonVertex r` onto
`Fin 2 × Fin 3 × Fin r × Fin r`. -/
def hexCarbonVertexEquiv (r : ℕ) : Fin 2 × Fin 3 × Fin r × Fin r ≃ HexCarbonVertex r where
  toFun x :=
    let t := sliceOneToTriple r x.2.1 x.2.2.1 x.2.2.2
    let ht := sliceOneToTriple_sum r x.2.1 x.2.2.1 x.2.2.2
    if hx : x.1 = 0 then ⟨t, Or.inr ht⟩
    else ⟨(Fin.rev t.1, Fin.rev t.2.1, Fin.rev t.2.2), Or.inl (revTriple_sum ht)⟩
  invFun u :=
    if hu : u.1.1.1 + u.1.2.1.1 + u.1.2.2.1 + 1 = 3 * r then (0, sliceOneInv r u.1 hu)
    else
      let q := (Fin.rev u.1.1, Fin.rev u.1.2.1, Fin.rev u.1.2.2)
      have hu2 : u.1.1.1 + u.1.2.1.1 + u.1.2.2.1 + 2 = 3 * r := u.2.resolve_right hu
      (1, sliceOneInv r q (revTriple_sum_inv hu2))
  left_inv x := by
    rcases x with ⟨s, sec, i, j⟩
    have ht := sliceOneToTriple_sum r sec i j
    have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> decide
    rcases hs01 with rfl | rfl
    · simp only [↓reduceDIte, ht]
      exact congrArg (0, ·) (sliceOneInv_left sec i j)
    · have hne : (Fin.rev (sliceOneToTriple r sec i j).1).1 +
          (Fin.rev (sliceOneToTriple r sec i j).2.1).1 +
          (Fin.rev (sliceOneToTriple r sec i j).2.2).1 + 1 ≠ 3 * r := by
        have hrev := revTriple_sum ht; omega
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceDIte, hne, Fin.rev_rev]
      exact congrArg ((1 : Fin 2), ·) (sliceOneInv_left sec i j)
  right_inv u := by
    rcases u with ⟨p, hp⟩
    dsimp only
    by_cases hu : p.1.1 + p.2.1.1 + p.2.2.1 + 1 = 3 * r
    · simp only [hu, ↓reduceDIte]
      exact HexCarbonVertex.ext (sliceOneInv_right p hu)
    · have hu2 : p.1.1 + p.2.1.1 + p.2.2.1 + 2 = 3 * r := hp.resolve_right hu
      simp only [hu, ↓reduceDIte, show (1 : Fin 2) ≠ 0 by decide]
      have hsr := sliceOneInv_right (Fin.rev p.1, Fin.rev p.2.1, Fin.rev p.2.2)
        (revTriple_sum_inv hu2)
      refine HexCarbonVertex.ext ?_
      dsimp only
      rw [hsr]
      exact Prod.ext (Fin.rev_rev _) (Prod.ext (Fin.rev_rev _) (Fin.rev_rev _))

/-- Computable `Fintype` instance on `HexCarbonVertex r`. -/
instance instFintypeHexCarbonVertex (r : ℕ) : Fintype (HexCarbonVertex r) :=
  Fintype.ofEquiv (Fin 2 × Fin 3 × Fin r × Fin r) (hexCarbonVertexEquiv r)

/-- Exact vertex cardinality: the `r`-layer hexagonal carbon nanosheet has `6 * r ^ 2` vertices. -/
theorem card_hexCarbonVertex (r : ℕ) : Fintype.card (HexCarbonVertex r) = 6 * r ^ 2 := by
  rw [Fintype.ofEquiv_card (hexCarbonVertexEquiv r)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- `ℓ¹` distance between `Fin (2 * r)` coordinate triples. -/
@[expose] def hexL1 {r : ℕ} (u v : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)) : ℕ :=
  ((u.1.1 : ℤ) - v.1.1).natAbs + ((u.2.1.1 : ℤ) - v.2.1.1).natAbs +
    ((u.2.2.1 : ℤ) - v.2.2.1).natAbs

/-- Definitional expansion of `Papers.arxiv_2109_09372.hexL1`. -/
theorem hexL1_def {r : ℕ} (u v : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)) :
    hexL1 u v = ((u.1.1 : ℤ) - v.1.1).natAbs + ((u.2.1.1 : ℤ) - v.2.1.1).natAbs +
      ((u.2.2.1 : ℤ) - v.2.2.1).natAbs := rfl

private theorem hexL1_comm {r : ℕ} (u v : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)) :
    hexL1 u v = hexL1 v u := by
  simp only [hexL1]; omega

private theorem hexL1_self {r : ℕ} (u : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)) :
    hexL1 u u = 0 := by
  simp [hexL1]

/-- The `r`-layer **hexagonal carbon nanosheet**, with vertex type `HexCarbonVertex r` and edges
between triples at `ℓ¹` distance `1`. -/
@[expose] def hexCarbonNanosheet (r : ℕ) : SimpleGraph (HexCarbonVertex r) where
  Adj u v := hexL1 u.1 v.1 = 1
  symm := ⟨fun _ _ h ↦ by rwa [hexL1_comm]⟩
  loopless := ⟨fun _ h ↦ by simp [hexL1_self] at h⟩

/-- Definitional expansion of `Papers.arxiv_2109_09372.hexCarbonNanosheet`. -/
theorem hexCarbonNanosheet_def (r : ℕ) :
    hexCarbonNanosheet r =
      { Adj := fun u v ↦ hexL1 u.1 v.1 = 1
        symm := ⟨fun _ _ h ↦ by rwa [hexL1_comm]⟩
        loopless := ⟨fun _ h ↦ by simp [hexL1_self] at h⟩ } := rfl

/-- Adjacency characterization in `Papers.arxiv_2109_09372.hexCarbonNanosheet`. -/
@[simp, grind =] theorem hexCarbonNanosheet_adj {r : ℕ} {u v : HexCarbonVertex r} :
    (hexCarbonNanosheet r).Adj u v ↔ hexL1 u.1 v.1 = 1 := Iff.rfl

/-- Computable decidability of adjacency in `hexCarbonNanosheet r`. -/
instance instDecidableRelHexCarbonNanosheetAdj (r : ℕ) :
    DecidableRel (hexCarbonNanosheet r).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (hexL1 u.1 v.1 = 1))

end Carrier

/-! ### 2. Central Hexagon, Layer Distance, Connectedness, and Cycles -/

section DistanceAndCentralHexagon

private def hexNorm {r : ℕ} (x : HexCarbonVertex r) : ℤ × ℤ × ℤ :=
  let u : ℤ := 2 * x.1.1.1 + 1 - 2 * r
  let v : ℤ := 2 * x.1.2.1.1 + 1 - 2 * r
  let w : ℤ := 2 * x.1.2.2.1 + 1 - 2 * r
  if x.1.1.1 + x.1.2.1.1 + x.1.2.2.1 + 1 = 3 * r then (u, v, w) else (-u, -v, -w)

/-- Coordinate layer index `d_C(x)` of a vertex `x : HexCarbonVertex r` relative to the central
hexagon `C`, proved below to equal the graph distance `hexDistToCenter r x`. -/
@[expose] def hexLayer {r : ℕ} (x : HexCarbonVertex r) : ℕ :=
  (((2 : ℤ) * x.1.1.1 + 1 - 2 * r).natAbs + ((2 : ℤ) * x.1.2.1.1 + 1 - 2 * r).natAbs +
    ((2 : ℤ) * x.1.2.2.1 + 1 - 2 * r).natAbs - 3) / 2

/-- Definitional expansion of `Papers.arxiv_2109_09372.hexLayer`. -/
theorem hexLayer_def {r : ℕ} (x : HexCarbonVertex r) :
    hexLayer x = (((2 : ℤ) * x.1.1.1 + 1 - 2 * r).natAbs +
      ((2 : ℤ) * x.1.2.1.1 + 1 - 2 * r).natAbs +
      ((2 : ℤ) * x.1.2.2.1 + 1 - 2 * r).natAbs - 3) / 2 := rfl

private lemma hexNorm_spec {r : ℕ} (_hr : 1 ≤ r) (x : HexCarbonVertex r) :
    let t := hexNorm x
    t.1 + t.2.1 + t.2.2 = 1 ∧
      (∃ k : ℤ, t.1 = 2 * k + 1) ∧
      (∃ k : ℤ, t.2.1 = 2 * k + 1) ∧
      (∃ k : ℤ, t.2.2 = 2 * k + 1) ∧
      -(2 * (r : ℤ) - 1) ≤ t.1 ∧ t.1 ≤ 2 * (r : ℤ) - 1 ∧
      -(2 * (r : ℤ) - 1) ≤ t.2.1 ∧ t.2.1 ≤ 2 * (r : ℤ) - 1 ∧
      -(2 * (r : ℤ) - 1) ≤ t.2.2 ∧ t.2.2 ≤ 2 * (r : ℤ) - 1 := by
  rcases x with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, hp⟩
  dsimp only [hexNorm]
  by_cases hs : a + b + c + 1 = 3 * r
  · simp only [hs, ↓reduceIte]
    refine ⟨by omega, ⟨a - r, by omega⟩, ⟨b - r, by omega⟩, ⟨c - r, by omega⟩,
      by omega, by omega, by omega, by omega, by omega, by omega⟩
  · have hs2 : a + b + c + 2 = 3 * r := hp.resolve_right hs
    simp only [hs, ↓reduceIte]
    refine ⟨by omega, ⟨(r : ℤ) - 1 - a, by omega⟩, ⟨(r : ℤ) - 1 - b, by omega⟩,
      ⟨(r : ℤ) - 1 - c, by omega⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma two_mul_hexLayer_add_three {r : ℕ} (hr : 1 ≤ r) (x : HexCarbonVertex r) :
    2 * hexLayer x + 3 =
      (hexNorm x).1.natAbs + (hexNorm x).2.1.natAbs + (hexNorm x).2.2.natAbs := by
  obtain ⟨_, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩, _⟩ := hexNorm_spec hr x
  have hnorm_eq : (hexNorm x).1.natAbs + (hexNorm x).2.1.natAbs + (hexNorm x).2.2.natAbs =
      ((2 : ℤ) * x.1.1.1 + 1 - 2 * r).natAbs + ((2 : ℤ) * x.1.2.1.1 + 1 - 2 * r).natAbs +
      ((2 : ℤ) * x.1.2.2.1 + 1 - 2 * r).natAbs := by
    dsimp only [hexNorm]
    split_ifs <;> simp only [Int.natAbs_neg]
  rw [hnorm_eq, hexLayer_def]
  dsimp only [hexNorm] at hk₁ hk₂ hk₃
  split_ifs at hk₁ hk₂ hk₃ <;> omega

/-- For `1 ≤ r`, every vertex `x : HexCarbonVertex r` has coordinate layer at most `2 * r - 2`. -/
theorem hexLayer_le {r : ℕ} (hr : 1 ≤ r) (x : HexCarbonVertex r) :
    hexLayer x ≤ 2 * r - 2 := by
  have h2 := two_mul_hexLayer_add_three hr x
  obtain ⟨hsum, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩, hlo1, hhi1, hlo2, hhi2, hlo3, hhi3⟩ :=
    hexNorm_spec hr x
  omega

/-- The `6`-vertex central hexagon `C` of `hexCarbonNanosheet r`, consisting of all vertices with
`hexLayer x = 0` (shifted coordinates in `{±1}`). -/
@[expose] def hexCentralHexagon (r : ℕ) : Finset (HexCarbonVertex r) :=
  Finset.univ.filter fun x ↦ hexLayer x = 0

/-- Definitional expansion of `Papers.arxiv_2109_09372.hexCentralHexagon`. -/
theorem hexCentralHexagon_def (r : ℕ) :
    hexCentralHexagon r = Finset.univ.filter fun x ↦ hexLayer x = 0 := rfl

/-- Membership characterization for `Papers.arxiv_2109_09372.hexCentralHexagon`. -/
@[simp, grind =] theorem mem_hexCentralHexagon_iff {r : ℕ} {x : HexCarbonVertex r} :
    x ∈ hexCentralHexagon r ↔ hexLayer x = 0 := by
  simp [hexCentralHexagon]

private def hexCycleVert (r : ℕ) (hr : 1 ≤ r) (i : Fin 6) : HexCarbonVertex r :=
  if i.1 = 0 then
    ⟨(⟨r, by omega⟩, ⟨r - 1, by omega⟩, ⟨r, by omega⟩), Or.inr (by dsimp; omega)⟩
  else if i.1 = 1 then
    ⟨(⟨r, by omega⟩, ⟨r - 1, by omega⟩, ⟨r - 1, by omega⟩), Or.inl (by dsimp; omega)⟩
  else if i.1 = 2 then
    ⟨(⟨r, by omega⟩, ⟨r, by omega⟩, ⟨r - 1, by omega⟩), Or.inr (by dsimp; omega)⟩
  else if i.1 = 3 then
    ⟨(⟨r - 1, by omega⟩, ⟨r, by omega⟩, ⟨r - 1, by omega⟩), Or.inl (by dsimp; omega)⟩
  else if i.1 = 4 then
    ⟨(⟨r - 1, by omega⟩, ⟨r, by omega⟩, ⟨r, by omega⟩), Or.inr (by dsimp; omega)⟩
  else
    ⟨(⟨r - 1, by omega⟩, ⟨r - 1, by omega⟩, ⟨r, by omega⟩), Or.inl (by dsimp; omega)⟩

private lemma hexLayer_hexCycleVert {r : ℕ} (hr : 1 ≤ r) (i : Fin 6) :
    hexLayer (hexCycleVert r hr i) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  fin_cases i <;> dsimp [hexLayer, hexCycleVert] <;> omega

private lemma hexCycleVert_surj {r : ℕ} (hr : 1 ≤ r) {x : HexCarbonVertex r}
    (hx : hexLayer x = 0) : ∃ i : Fin 6, hexCycleVert r hr i = x := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rcases x with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, hp⟩
  have hbound : ((2 : ℤ) * a + 1 - 2 * (k + 1)).natAbs +
      ((2 : ℤ) * b + 1 - 2 * (k + 1)).natAbs +
      ((2 : ℤ) * c + 1 - 2 * (k + 1)).natAbs ≤ 4 := by
    rw [hexLayer_def] at hx; dsimp only at hx; omega
  have ha1 : (2 : ℤ) * a + 1 - 2 * (k + 1) ≠ 0 := by omega
  have hb1 : (2 : ℤ) * b + 1 - 2 * (k + 1) ≠ 0 := by omega
  have hc1 : (2 : ℤ) * c + 1 - 2 * (k + 1) ≠ 0 := by omega
  have hcoords : (a = k + 1 ∨ a = k) ∧ (b = k + 1 ∨ b = k) ∧ (c = k + 1 ∨ c = k) := by omega
  rcases hcoords with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩
  · exfalso; dsimp at hp; omega
  · exact ⟨2, HexCarbonVertex.ext rfl⟩
  · exact ⟨0, HexCarbonVertex.ext rfl⟩
  · exact ⟨1, HexCarbonVertex.ext rfl⟩
  · exact ⟨4, HexCarbonVertex.ext rfl⟩
  · exact ⟨3, HexCarbonVertex.ext rfl⟩
  · exact ⟨5, HexCarbonVertex.ext rfl⟩
  · exfalso; dsimp at hp; omega

private lemma hexCycleVert_adj_iff {r : ℕ} (hr : 1 ≤ r) (i j : Fin 6) :
    (hexCarbonNanosheet r).Adj (hexCycleVert r hr i) (hexCycleVert r hr j) ↔
      (cycleGraph 6).Adj i j := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  fin_cases i <;> fin_cases j <;>
    simp only [hexCarbonNanosheet_adj, hexCycleVert, hexL1, Nat.add_sub_cancel] <;>
    first
    | exact iff_of_true (by dsimp; omega) (by decide)
    | exact iff_of_false (by dsimp; omega) (by decide)

private lemma hexCycleVert_inj {r : ℕ} (hr : 1 ≤ r) {i j : Fin 6}
    (h : hexCycleVert r hr i = hexCycleVert r hr j) : i = j := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hv := congrArg HexCarbonVertex.val h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; simp [hexCycleVert, Fin.ext_iff] at hv)

/-- For `1 ≤ r`, the induced subgraph on `hexCentralHexagon r` is canonically isomorphic to the
$6$-cycle `cycleGraph 6`. -/
noncomputable def hexCentralHexagonIsoCycleSix {r : ℕ} (hr : 1 ≤ r) :
    (hexCarbonNanosheet r).induce (hexCentralHexagon r : Set (HexCarbonVertex r)) ≃g
      cycleGraph 6 := by
  let invF : Fin 6 → (hexCentralHexagon r : Set (HexCarbonVertex r)) :=
    fun i ↦ ⟨hexCycleVert r hr i, Finset.mem_coe.mpr (mem_hexCentralHexagon_iff.mpr
      (hexLayer_hexCycleVert hr i))⟩
  have hinv_inj : Function.Injective invF := fun i j h ↦
    hexCycleVert_inj hr (congrArg Subtype.val h)
  have hinv_surj : Function.Surjective invF := fun z ↦ by
    obtain ⟨i, hi⟩ := hexCycleVert_surj hr (mem_hexCentralHexagon_iff.mp (Finset.mem_coe.mp z.2))
    exact ⟨i, Subtype.ext hi⟩
  let iso : cycleGraph 6 ≃g
      (hexCarbonNanosheet r).induce (hexCentralHexagon r : Set (HexCarbonVertex r)) :=
    { toEquiv := Equiv.ofBijective invF ⟨hinv_inj, hinv_surj⟩
      map_rel_iff' := fun {i j} ↦ hexCycleVert_adj_iff hr i j }
  exact iso.symm

/-- For `1 ≤ r`, `hexCarbonNanosheet r` contains a `6`-cycle (`hexCentralHexagon r`) and is
therefore not acyclic. -/
theorem not_isAcyclic_hexCarbonNanosheet {r : ℕ} (hr : 1 ≤ r) :
    ¬ (hexCarbonNanosheet r).IsAcyclic := by
  intro hacyc
  have hncyc6 : ¬ (cycleGraph 6).IsAcyclic :=
    not_isAcyclic_of_card_le_card_edgeFinset (connected_cycleGraph (by decide : 1 ≤ 6))
      (by decide)
  rw [isAcyclic_iff_forall_not_isCycle] at hncyc6
  push Not at hncyc6
  obtain ⟨_, c, hc⟩ := hncyc6
  let emb : cycleGraph 6 ↪g hexCarbonNanosheet r :=
    (Embedding.induce (hexCentralHexagon r : Set (HexCarbonVertex r))).comp
      (hexCentralHexagonIsoCycleSix hr).symm.toEmbedding
  exact hacyc _ (hc.map (f := emb.toHom) emb.injective)

private def hexStep0 {r : ℕ} (x : HexCarbonVertex r) : Option (HexCarbonVertex r) :=
  if h : x.1.1.1 + x.1.2.1.1 + x.1.2.2.1 + 1 = 3 * r then
    if ha : 0 < x.1.1.1 then
      some ⟨(⟨x.1.1.1 - 1, by omega⟩, x.1.2.1, x.1.2.2), Or.inl (by dsimp; omega)⟩
    else none
  else
    if ha : x.1.1.1 + 1 < 2 * r then
      some ⟨(⟨x.1.1.1 + 1, ha⟩, x.1.2.1, x.1.2.2),
        Or.inr (by have := x.2.resolve_right h; dsimp; omega)⟩
    else none

private def hexStep1 {r : ℕ} (x : HexCarbonVertex r) : Option (HexCarbonVertex r) :=
  if h : x.1.1.1 + x.1.2.1.1 + x.1.2.2.1 + 1 = 3 * r then
    if hb : 0 < x.1.2.1.1 then
      some ⟨(x.1.1, ⟨x.1.2.1.1 - 1, by omega⟩, x.1.2.2), Or.inl (by dsimp; omega)⟩
    else none
  else
    if hb : x.1.2.1.1 + 1 < 2 * r then
      some ⟨(x.1.1, ⟨x.1.2.1.1 + 1, hb⟩, x.1.2.2),
        Or.inr (by have := x.2.resolve_right h; dsimp; omega)⟩
    else none

private def hexStep2 {r : ℕ} (x : HexCarbonVertex r) : Option (HexCarbonVertex r) :=
  if h : x.1.1.1 + x.1.2.1.1 + x.1.2.2.1 + 1 = 3 * r then
    if hc : 0 < x.1.2.2.1 then
      some ⟨(x.1.1, x.1.2.1, ⟨x.1.2.2.1 - 1, by omega⟩), Or.inl (by dsimp; omega)⟩
    else none
  else
    if hc : x.1.2.2.1 + 1 < 2 * r then
      some ⟨(x.1.1, x.1.2.1, ⟨x.1.2.2.1 + 1, hc⟩),
        Or.inr (by have := x.2.resolve_right h; dsimp; omega)⟩
    else none

private lemma hexStep0_isSome_iff {r : ℕ} (x : HexCarbonVertex r) :
    (hexStep0 x).isSome ↔ -(2 * (r : ℤ) - 1) < (hexNorm x).1 := by
  have hlt := x.1.1.isLt
  dsimp only [hexStep0, hexNorm]
  by_cases hs : x.1.1.1 + x.1.2.1.1 + x.1.2.2.1 + 1 = 3 * r <;>
    simp only [hs, ↓reduceDIte, ↓reduceIte]
  · by_cases ha : 0 < x.1.1.1 <;> simp [ha]
  · by_cases ha : x.1.1.1 + 1 < 2 * r <;> simp [ha] <;> omega

private lemma hexStep1_isSome_iff {r : ℕ} (x : HexCarbonVertex r) :
    (hexStep1 x).isSome ↔ -(2 * (r : ℤ) - 1) < (hexNorm x).2.1 := by
  have hlt := x.1.2.1.isLt
  dsimp only [hexStep1, hexNorm]
  by_cases hs : x.1.1.1 + x.1.2.1.1 + x.1.2.2.1 + 1 = 3 * r <;>
    simp only [hs, ↓reduceDIte, ↓reduceIte]
  · by_cases hb : 0 < x.1.2.1.1 <;> simp [hb]
  · by_cases hb : x.1.2.1.1 + 1 < 2 * r <;> simp [hb] <;> omega

private lemma hexStep2_isSome_iff {r : ℕ} (x : HexCarbonVertex r) :
    (hexStep2 x).isSome ↔ -(2 * (r : ℤ) - 1) < (hexNorm x).2.2 := by
  have hlt := x.1.2.2.isLt
  dsimp only [hexStep2, hexNorm]
  by_cases hs : x.1.1.1 + x.1.2.1.1 + x.1.2.2.1 + 1 = 3 * r <;>
    simp only [hs, ↓reduceDIte, ↓reduceIte]
  · by_cases hc : 0 < x.1.2.2.1 <;> simp [hc]
  · by_cases hc : x.1.2.2.1 + 1 < 2 * r <;> simp [hc] <;> omega

private lemma adj_iff_hexStep {r : ℕ} {x y : HexCarbonVertex r} :
    (hexCarbonNanosheet r).Adj x y ↔
      hexStep0 x = some y ∨ hexStep1 x = some y ∨ hexStep2 x = some y := by
  constructor
  · intro hadj
    rw [hexCarbonNanosheet_adj, hexL1_def] at hadj
    rcases x with ⟨⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, ⟨c₁, hc₁⟩⟩, hpx⟩
    rcases y with ⟨⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩, ⟨c₂, hc₂⟩⟩, hpy⟩
    dsimp at hadj hpx hpy
    by_cases hs : a₁ + b₁ + c₁ + 1 = 3 * r
    · have hy2 : a₂ + b₂ + c₂ + 2 = 3 * r := by rcases hpy with h | h <;> omega
      rcases (by omega :
          (a₁ = a₂ + 1 ∧ b₁ = b₂ ∧ c₁ = c₂) ∨
          (a₁ = a₂ ∧ b₁ = b₂ + 1 ∧ c₁ = c₂) ∨
          (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ + 1)) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩
      · left; simp [hexStep0, hs, show 0 < a₂ + 1 by omega]
      · right; left; simp [hexStep1, hs, show 0 < b₂ + 1 by omega]
      · right; right; simp [hexStep2, hs, show 0 < c₂ + 1 by omega]
    · have hx2 : a₁ + b₁ + c₁ + 2 = 3 * r := hpx.resolve_right hs
      have hy1 : a₂ + b₂ + c₂ + 1 = 3 * r := by rcases hpy with h | h <;> omega
      rcases (by omega :
          (a₂ = a₁ + 1 ∧ b₁ = b₂ ∧ c₁ = c₂) ∨
          (a₁ = a₂ ∧ b₂ = b₁ + 1 ∧ c₁ = c₂) ∨
          (a₁ = a₂ ∧ b₁ = b₂ ∧ c₂ = c₁ + 1)) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩
      · left; simp [hexStep0, hs, ha₂]
      · right; left; simp [hexStep1, hs, hb₂]
      · right; right; simp [hexStep2, hs, hc₂]
  · rintro (h | h | h)
    · dsimp only [hexStep0] at h
      split_ifs at h <;> (cases h; simp only [hexCarbonNanosheet_adj, hexL1]; omega)
    · dsimp only [hexStep1] at h
      split_ifs at h <;> (cases h; simp only [hexCarbonNanosheet_adj, hexL1]; omega)
    · dsimp only [hexStep2] at h
      split_ifs at h <;> (cases h; simp only [hexCarbonNanosheet_adj, hexL1]; omega)

private lemma hexNorm_hexStep0 {r : ℕ} {x y : HexCarbonVertex r} (h : hexStep0 x = some y) :
    hexNorm y = (2 - (hexNorm x).1, -(hexNorm x).2.1, -(hexNorm x).2.2) := by
  dsimp only [hexStep0] at h
  by_cases hs : x.1.1.1 + x.1.2.1.1 + x.1.2.2.1 + 1 = 3 * r <;> simp only [hs, ↓reduceDIte] at h
  · split_ifs at h with ha
    cases h
    have hns : x.1.1.1 - 1 + x.1.2.1.1 + x.1.2.2.1 + 1 ≠ 3 * r := by omega
    simp only [hexNorm, hs, hns, ↓reduceIte]
    exact Prod.ext (by dsimp; omega) (Prod.ext rfl rfl)
  · split_ifs at h with ha
    cases h
    have hx2 := x.2.resolve_right hs
    have hys : x.1.1.1 + 1 + x.1.2.1.1 + x.1.2.2.1 + 1 = 3 * r := by omega
    simp only [hexNorm, hs, hys, ↓reduceIte, neg_neg]
    exact Prod.ext (by dsimp; omega) (Prod.ext rfl rfl)

private lemma hexNorm_hexStep1 {r : ℕ} {x y : HexCarbonVertex r} (h : hexStep1 x = some y) :
    hexNorm y = (-(hexNorm x).1, 2 - (hexNorm x).2.1, -(hexNorm x).2.2) := by
  dsimp only [hexStep1] at h
  by_cases hs : x.1.1.1 + x.1.2.1.1 + x.1.2.2.1 + 1 = 3 * r <;> simp only [hs, ↓reduceDIte] at h
  · split_ifs at h with hb
    cases h
    have hns : x.1.1.1 + (x.1.2.1.1 - 1) + x.1.2.2.1 + 1 ≠ 3 * r := by omega
    simp only [hexNorm, hs, hns, ↓reduceIte]
    exact Prod.ext rfl (Prod.ext (by dsimp; omega) rfl)
  · split_ifs at h with hb
    cases h
    have hx2 := x.2.resolve_right hs
    have hys : x.1.1.1 + (x.1.2.1.1 + 1) + x.1.2.2.1 + 1 = 3 * r := by omega
    simp only [hexNorm, hs, hys, ↓reduceIte, neg_neg]
    exact Prod.ext rfl (Prod.ext (by dsimp; omega) rfl)

private lemma hexNorm_hexStep2 {r : ℕ} {x y : HexCarbonVertex r} (h : hexStep2 x = some y) :
    hexNorm y = (-(hexNorm x).1, -(hexNorm x).2.1, 2 - (hexNorm x).2.2) := by
  dsimp only [hexStep2] at h
  by_cases hs : x.1.1.1 + x.1.2.1.1 + x.1.2.2.1 + 1 = 3 * r <;> simp only [hs, ↓reduceDIte] at h
  · split_ifs at h with hc
    cases h
    have hns : x.1.1.1 + x.1.2.1.1 + (x.1.2.2.1 - 1) + 1 ≠ 3 * r := by omega
    simp only [hexNorm, hs, hns, ↓reduceIte]
    exact Prod.ext rfl (Prod.ext rfl (by dsimp; omega))
  · split_ifs at h with hc
    cases h
    have hx2 := x.2.resolve_right hs
    have hys : x.1.1.1 + x.1.2.1.1 + (x.1.2.2.1 + 1) + 1 = 3 * r := by omega
    simp only [hexNorm, hs, hys, ↓reduceIte, neg_neg]
    exact Prod.ext rfl (Prod.ext rfl (by dsimp; omega))

private lemma hexLayer_le_succ_of_adj {r : ℕ} (hr : 1 ≤ r) {x y : HexCarbonVertex r}
    (hxy : (hexCarbonNanosheet r).Adj x y) : hexLayer y ≤ hexLayer x + 1 := by
  have hx := two_mul_hexLayer_add_three hr x
  have hy := two_mul_hexLayer_add_three hr y
  rcases adj_iff_hexStep.mp hxy with h | h | h
  · have hn := hexNorm_hexStep0 h; rw [hn] at hy; dsimp only at hy; omega
  · have hn := hexNorm_hexStep1 h; rw [hn] at hy; dsimp only at hy; omega
  · have hn := hexNorm_hexStep2 h; rw [hn] at hy; dsimp only at hy; omega

private lemma hexLayer_le_walk_length {r : ℕ} (hr : 1 ≤ r) {x c : HexCarbonVertex r}
    (hc : c ∈ hexCentralHexagon r) (q : (hexCarbonNanosheet r).Walk x c) :
    hexLayer x ≤ q.length := by
  induction q with
  | nil => rw [mem_hexCentralHexagon_iff.mp hc]; exact Nat.zero_le _
  | @cons a b _ hab _ ih =>
    have h1 := hexLayer_le_succ_of_adj hr hab.symm
    have h2 := ih hc
    rw [Walk.length_cons]; omega

private lemma exists_step_dec_hexLayer {r : ℕ} (hr : 1 ≤ r) {x : HexCarbonVertex r}
    (hx : 0 < hexLayer x) :
    ∃ y : HexCarbonVertex r, (hexCarbonNanosheet r).Adj x y ∧ hexLayer y + 1 = hexLayer x := by
  obtain ⟨hsum, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩, _⟩ := hexNorm_spec hr x
  have h2 := two_mul_hexLayer_add_three hr x
  have hge3 : 3 ≤ (hexNorm x).1 ∨ 3 ≤ (hexNorm x).2.1 ∨ 3 ≤ (hexNorm x).2.2 := by omega
  rcases hge3 with h | h | h
  · have hsome : (hexStep0 x).isSome := (hexStep0_isSome_iff x).mpr (by omega)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
    have hny := hexNorm_hexStep0 hy
    have h2y := two_mul_hexLayer_add_three hr y
    rw [hny] at h2y; dsimp only at h2y
    exact ⟨y, adj_iff_hexStep.mpr (Or.inl hy), by omega⟩
  · have hsome : (hexStep1 x).isSome := (hexStep1_isSome_iff x).mpr (by omega)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
    have hny := hexNorm_hexStep1 hy
    have h2y := two_mul_hexLayer_add_three hr y
    rw [hny] at h2y; dsimp only at h2y
    exact ⟨y, adj_iff_hexStep.mpr (Or.inr (Or.inl hy)), by omega⟩
  · have hsome : (hexStep2 x).isSome := (hexStep2_isSome_iff x).mpr (by omega)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
    have hny := hexNorm_hexStep2 hy
    have h2y := two_mul_hexLayer_add_three hr y
    rw [hny] at h2y; dsimp only at h2y
    exact ⟨y, adj_iff_hexStep.mpr (Or.inr (Or.inr hy)), by omega⟩

private lemma exists_walk_to_center {r : ℕ} (hr : 1 ≤ r) :
    ∀ (k : ℕ) (x : HexCarbonVertex r), hexLayer x = k →
      ∃ c ∈ hexCentralHexagon r, ∃ q : (hexCarbonNanosheet r).Walk x c, q.length = k
  | 0, x, hx => ⟨x, mem_hexCentralHexagon_iff.mpr hx, .nil, rfl⟩
  | k + 1, x, hx => by
    have hpos : 0 < hexLayer x := by rw [hx]; exact Nat.succ_pos k
    obtain ⟨y, hadj, hstep⟩ := exists_step_dec_hexLayer hr hpos
    have hy : hexLayer y = k := Nat.add_right_cancel (hstep.trans hx)
    obtain ⟨c, hc, q, hq⟩ := exists_walk_to_center hr k y hy
    exact ⟨c, hc, .cons hadj q, by rw [Walk.length_cons, hq]⟩

/-- For `1 ≤ r`, the hexagonal carbon nanosheet `hexCarbonNanosheet r` is connected. -/
theorem connected_hexCarbonNanosheet {r : ℕ} (hr : 1 ≤ r) :
    (hexCarbonNanosheet r).Connected := by
  let c₀ : HexCarbonVertex r := hexCycleVert r hr 0
  have hconnC : ∀ c₁ c₂ : (hexCentralHexagon r : Set (HexCarbonVertex r)),
      ((hexCarbonNanosheet r).induce (hexCentralHexagon r : Set _)).Reachable c₁ c₂ :=
    (hexCentralHexagonIsoCycleSix hr).symm.connected_iff.mp
      (connected_cycleGraph (by decide : 1 ≤ 6))
  have hreach_center : ∀ c ∈ hexCentralHexagon r, (hexCarbonNanosheet r).Reachable c c₀ := by
    intro c hc
    let c₀_sub : (hexCentralHexagon r : Set (HexCarbonVertex r)) :=
      ⟨c₀, Finset.mem_coe.mpr (mem_hexCentralHexagon_iff.mpr (hexLayer_hexCycleVert hr 0))⟩
    obtain ⟨q⟩ := hconnC ⟨c, Finset.mem_coe.mpr hc⟩ c₀_sub
    exact ⟨q.map (Embedding.induce (hexCentralHexagon r : Set (HexCarbonVertex r))).toHom⟩
  have hreach₀ : ∀ x : HexCarbonVertex r, (hexCarbonNanosheet r).Reachable x c₀ := by
    intro x
    obtain ⟨c, hc, q, -⟩ := exists_walk_to_center hr (hexLayer x) x rfl
    exact Reachable.trans ⟨q⟩ (hreach_center c hc)
  let _ : Nonempty (HexCarbonVertex r) := ⟨c₀⟩
  exact ⟨fun u v ↦ (hreach₀ u).trans (hreach₀ v).symm⟩

/-- Graph distance from `x : HexCarbonVertex r` to the central hexagon `hexCentralHexagon r`
in `hexCarbonNanosheet r`. -/
@[expose] noncomputable def hexDistToCenter (r : ℕ) (x : HexCarbonVertex r) : ℕ :=
  sInf {d : ℕ | ∃ c ∈ hexCentralHexagon r, (hexCarbonNanosheet r).dist x c = d}

/-- Definitional expansion of `Papers.arxiv_2109_09372.hexDistToCenter`. -/
theorem hexDistToCenter_def (r : ℕ) (x : HexCarbonVertex r) :
    hexDistToCenter r x =
      sInf {d : ℕ | ∃ c ∈ hexCentralHexagon r, (hexCarbonNanosheet r).dist x c = d} := rfl

/-- For `1 ≤ r`, the graph distance `hexDistToCenter r x` from `x` to the central hexagon `C`
equals the coordinate layer `hexLayer x`. -/
theorem hexDistToCenter_eq_hexLayer {r : ℕ} (hr : 1 ≤ r) (x : HexCarbonVertex r) :
    hexDistToCenter r x = hexLayer x := by
  rw [hexDistToCenter_def]
  obtain ⟨c, hc, q, hq⟩ := exists_walk_to_center hr (hexLayer x) x rfl
  have hdist_le : (hexCarbonNanosheet r).dist x c ≤ hexLayer x := (dist_le q).trans_eq hq
  have hdist_ge : hexLayer x ≤ (hexCarbonNanosheet r).dist x c := by
    obtain ⟨q', hq'⟩ := ((connected_hexCarbonNanosheet hr) x c).exists_walk_length_eq_dist
    exact (hexLayer_le_walk_length hr hc q').trans_eq hq'
  have hdist_eq : (hexCarbonNanosheet r).dist x c = hexLayer x := le_antisymm hdist_le hdist_ge
  refine le_antisymm (Nat.sInf_le ⟨c, hc, hdist_eq⟩) (le_csInf ⟨hexLayer x, c, hc, hdist_eq⟩ ?_)
  rintro d ⟨c', hc', rfl⟩
  obtain ⟨q', hq'⟩ := ((connected_hexCarbonNanosheet hr) x c').exists_walk_length_eq_dist
  exact (hexLayer_le_walk_length hr hc' q').trans_eq hq'

end DistanceAndCentralHexagon

/-! ### 3. Neighbor-Layer Structure, Vertex Degrees, and Boundary Bijection -/

section NeighborLayerStructure

private lemma hexStep0_coords {r : ℕ} {x y : HexCarbonVertex r} (h : hexStep0 x = some y) :
    y.1.1.1 ≠ x.1.1.1 ∧ y.1.2.1.1 = x.1.2.1.1 ∧ y.1.2.2.1 = x.1.2.2.1 := by
  dsimp only [hexStep0] at h
  split_ifs at h <;> cases h <;> exact ⟨by dsimp; omega, rfl, rfl⟩

private lemma hexStep1_coords {r : ℕ} {x y : HexCarbonVertex r} (h : hexStep1 x = some y) :
    y.1.1.1 = x.1.1.1 ∧ y.1.2.1.1 ≠ x.1.2.1.1 ∧ y.1.2.2.1 = x.1.2.2.1 := by
  dsimp only [hexStep1] at h
  split_ifs at h <;> cases h <;> exact ⟨rfl, by dsimp; omega, rfl⟩

private lemma hexStep2_coords {r : ℕ} {x y : HexCarbonVertex r} (h : hexStep2 x = some y) :
    y.1.1.1 = x.1.1.1 ∧ y.1.2.1.1 = x.1.2.1.1 ∧ y.1.2.2.1 ≠ x.1.2.2.1 := by
  dsimp only [hexStep2] at h
  split_ifs at h <;> cases h <;> exact ⟨rfl, rfl, by dsimp; omega⟩

private lemma hexStep0_ne_hexStep1 {r : ℕ} {x y : HexCarbonVertex r}
    (h0 : hexStep0 x = some y) (h1 : hexStep1 x = some y) : False :=
  (hexStep0_coords h0).1 (hexStep1_coords h1).1

private lemma hexStep0_ne_hexStep2 {r : ℕ} {x y : HexCarbonVertex r}
    (h0 : hexStep0 x = some y) (h2 : hexStep2 x = some y) : False :=
  (hexStep0_coords h0).1 (hexStep2_coords h2).1

private lemma hexStep1_ne_hexStep2 {r : ℕ} {x y : HexCarbonVertex r}
    (h1 : hexStep1 x = some y) (h2 : hexStep2 x = some y) : False :=
  (hexStep1_coords h1).2.1 (hexStep2_coords h2).2.1

private lemma degree_hexCarbonNanosheet_eq_steps {r : ℕ} (x : HexCarbonVertex r) :
    (hexCarbonNanosheet r).degree x =
      (if (hexStep0 x).isSome then 1 else 0) +
      (if (hexStep1 x).isSome then 1 else 0) +
      (if (hexStep2 x).isSome then 1 else 0) := by
  have hnf : (hexCarbonNanosheet r).neighborFinset x =
      (hexStep0 x).toFinset ∪ ((hexStep1 x).toFinset ∪ (hexStep2 x).toFinset) := by
    ext y
    simp only [mem_neighborFinset, adj_iff_hexStep, Finset.mem_union, Option.mem_toFinset,
      Option.mem_def]
  have h12 : Disjoint (hexStep1 x).toFinset (hexStep2 x).toFinset :=
    Finset.disjoint_left.mpr fun y h1 h2 ↦
      hexStep1_ne_hexStep2 (Option.mem_toFinset.mp h1) (Option.mem_toFinset.mp h2)
  have h012 : Disjoint (hexStep0 x).toFinset
      ((hexStep1 x).toFinset ∪ (hexStep2 x).toFinset) :=
    Finset.disjoint_left.mpr fun y h0 h12y ↦ by
      rcases Finset.mem_union.mp h12y with h1 | h2
      · exact hexStep0_ne_hexStep1 (Option.mem_toFinset.mp h0) (Option.mem_toFinset.mp h1)
      · exact hexStep0_ne_hexStep2 (Option.mem_toFinset.mp h0) (Option.mem_toFinset.mp h2)
  have hcard_opt : ∀ o : Option (HexCarbonVertex r),
      o.toFinset.card = if o.isSome then 1 else 0 := by
    intro o; cases o <;> simp
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_union_of_disjoint h012,
    Finset.card_union_of_disjoint h12, hcard_opt, hcard_opt, hcard_opt]
  omega

private lemma hexNorm_even_cases {r : ℕ} (hr : 1 ≤ r) {x : HexCarbonVertex r}
    (heven : Even (hexLayer x)) :
    let t := hexNorm x
    ((t.1 = -(hexLayer x : ℤ) - 1 ∧ 0 < t.2.1 ∧ 0 < t.2.2) ∨
     (0 < t.1 ∧ t.2.1 = -(hexLayer x : ℤ) - 1 ∧ 0 < t.2.2) ∨
     (0 < t.1 ∧ 0 < t.2.1 ∧ t.2.2 = -(hexLayer x : ℤ) - 1)) := by
  obtain ⟨m, hm⟩ := heven
  have h2 := two_mul_hexLayer_add_three hr x
  obtain ⟨hsum, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩, _⟩ := hexNorm_spec hr x
  omega

private lemma hexNorm_odd_cases {r : ℕ} (hr : 1 ≤ r) {x : HexCarbonVertex r}
    (hodd : Odd (hexLayer x)) :
    let t := hexNorm x
    ((t.1 = (hexLayer x : ℤ) + 2 ∧ t.2.1 < 0 ∧ t.2.2 < 0) ∨
     (t.1 < 0 ∧ t.2.1 = (hexLayer x : ℤ) + 2 ∧ t.2.2 < 0) ∨
     (t.1 < 0 ∧ t.2.1 < 0 ∧ t.2.2 = (hexLayer x : ℤ) + 2)) := by
  obtain ⟨m, hm⟩ := hodd
  have h2 := two_mul_hexLayer_add_three hr x
  obtain ⟨hsum, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩, _⟩ := hexNorm_spec hr x
  omega

/-- For `1 ≤ r` and an even-layer vertex `x` (`Even (hexLayer x)`):
1. every neighbor `y` of `x` has `hexLayer y ≤ hexLayer x + 1` and
   `(hexLayer x = 2 * r - 2 → hexLayer y ≤ hexLayer x)`;
2. if `hexLayer x < 2 * r - 2`, there is a unique neighbor `y` of `x` with
   `hexLayer y = hexLayer x + 1`;
3. if `hexLayer x = 2 * r - 2`, no neighbor `y` has `hexLayer y = hexLayer x + 1`. -/
theorem hexLayer_adj_of_even {r : ℕ} (hr : 1 ≤ r) {x : HexCarbonVertex r}
    (heven : Even (hexLayer x)) :
    (∀ y : HexCarbonVertex r, (hexCarbonNanosheet r).Adj x y →
      hexLayer y + 1 = hexLayer x ∨ hexLayer y = hexLayer x ∨ hexLayer y = hexLayer x + 1) ∧
    (hexLayer x < 2 * r - 2 →
      ∃! y : HexCarbonVertex r, (hexCarbonNanosheet r).Adj x y ∧ hexLayer y = hexLayer x + 1) ∧
    (hexLayer x = 2 * r - 2 →
      ∀ y : HexCarbonVertex r, (hexCarbonNanosheet r).Adj x y → hexLayer y ≤ hexLayer x) := by
  obtain ⟨hsum, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩, _⟩ := hexNorm_spec hr x
  have h2x := two_mul_hexLayer_add_three hr x
  have hev := hexNorm_even_cases hr heven
  have hadj_cases : ∀ y : HexCarbonVertex r, (hexCarbonNanosheet r).Adj x y →
      hexLayer y + 1 = hexLayer x ∨ hexLayer y = hexLayer x ∨ hexLayer y = hexLayer x + 1 := by
    intro y hxy
    have h2y := two_mul_hexLayer_add_three hr y
    rcases adj_iff_hexStep.mp hxy with h | h | h
    · have hn := hexNorm_hexStep0 h; rw [hn] at h2y; dsimp only at h2y; omega
    · have hn := hexNorm_hexStep1 h; rw [hn] at h2y; dsimp only at h2y; omega
    · have hn := hexNorm_hexStep2 h; rw [hn] at h2y; dsimp only at h2y; omega
  refine ⟨hadj_cases, ?_, ?_⟩
  · intro hlt
    rcases hev with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hs : (hexStep0 x).isSome := (hexStep0_isSome_iff x).mpr (by omega)
      obtain ⟨y₀, hy₀⟩ := Option.isSome_iff_exists.mp hs
      have hny := hexNorm_hexStep0 hy₀
      have h2y := two_mul_hexLayer_add_three hr y₀
      rw [hny] at h2y; dsimp only at h2y
      refine ⟨y₀, ⟨adj_iff_hexStep.mpr (Or.inl hy₀), by omega⟩, fun z ⟨hxz, hlayz⟩ ↦ ?_⟩
      rcases adj_iff_hexStep.mp hxz with h | h | h
      · exact Option.some.inj (h.symm.trans hy₀)
      · have hnz := hexNorm_hexStep1 h; have h2z := two_mul_hexLayer_add_three hr z
        rw [hnz] at h2z; dsimp only at h2z; omega
      · have hnz := hexNorm_hexStep2 h; have h2z := two_mul_hexLayer_add_three hr z
        rw [hnz] at h2z; dsimp only at h2z; omega
    · have hs : (hexStep1 x).isSome := (hexStep1_isSome_iff x).mpr (by omega)
      obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp hs
      have hny := hexNorm_hexStep1 hy₁
      have h2y := two_mul_hexLayer_add_three hr y₁
      rw [hny] at h2y; dsimp only at h2y
      refine ⟨y₁, ⟨adj_iff_hexStep.mpr (Or.inr (Or.inl hy₁)), by omega⟩, fun z ⟨hxz, hlayz⟩ ↦ ?_⟩
      rcases adj_iff_hexStep.mp hxz with h | h | h
      · have hnz := hexNorm_hexStep0 h; have h2z := two_mul_hexLayer_add_three hr z
        rw [hnz] at h2z; dsimp only at h2z; omega
      · exact Option.some.inj (h.symm.trans hy₁)
      · have hnz := hexNorm_hexStep2 h; have h2z := two_mul_hexLayer_add_three hr z
        rw [hnz] at h2z; dsimp only at h2z; omega
    · have hs : (hexStep2 x).isSome := (hexStep2_isSome_iff x).mpr (by omega)
      obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp hs
      have hny := hexNorm_hexStep2 hy₂
      have h2y := two_mul_hexLayer_add_three hr y₂
      rw [hny] at h2y; dsimp only at h2y
      refine ⟨y₂, ⟨adj_iff_hexStep.mpr (Or.inr (Or.inr hy₂)), by omega⟩, fun z ⟨hxz, hlayz⟩ ↦ ?_⟩
      rcases adj_iff_hexStep.mp hxz with h | h | h
      · have hnz := hexNorm_hexStep0 h; have h2z := two_mul_hexLayer_add_three hr z
        rw [hnz] at h2z; dsimp only at h2z; omega
      · have hnz := hexNorm_hexStep1 h; have h2z := two_mul_hexLayer_add_three hr z
        rw [hnz] at h2z; dsimp only at h2z; omega
      · exact Option.some.inj (h.symm.trans hy₂)
  · intro heq y hxy
    have hly := hexLayer_le hr y
    omega

/-- For `1 ≤ r` and an odd-layer vertex `x` (`Odd (hexLayer x)`):
1. `hexLayer x < 2 * r - 2`;
2. every neighbor `y` of `x` satisfies `hexLayer y + 1 = hexLayer x ∨ hexLayer y = hexLayer x + 1`
   (in particular `Even (hexLayer y)`);
3. `x` has a unique neighbor `y` with `hexLayer y + 1 = hexLayer x`. -/
theorem hexLayer_adj_of_odd {r : ℕ} (hr : 1 ≤ r) {x : HexCarbonVertex r}
    (hodd : Odd (hexLayer x)) :
    hexLayer x < 2 * r - 2 ∧
    (∀ y : HexCarbonVertex r, (hexCarbonNanosheet r).Adj x y →
      hexLayer y + 1 = hexLayer x ∨ hexLayer y = hexLayer x + 1) ∧
    (∃! y : HexCarbonVertex r, (hexCarbonNanosheet r).Adj x y ∧ hexLayer y + 1 = hexLayer x) := by
  obtain ⟨hsum, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩, hlo1, hhi1, hlo2, hhi2, hlo3, hhi3⟩ :=
    hexNorm_spec hr x
  have h2x := two_mul_hexLayer_add_three hr x
  have hod := hexNorm_odd_cases hr hodd
  refine ⟨by omega, ?_, ?_⟩
  · intro y hxy
    have h2y := two_mul_hexLayer_add_three hr y
    rcases adj_iff_hexStep.mp hxy with h | h | h
    · have hn := hexNorm_hexStep0 h; rw [hn] at h2y; dsimp only at h2y; omega
    · have hn := hexNorm_hexStep1 h; rw [hn] at h2y; dsimp only at h2y; omega
    · have hn := hexNorm_hexStep2 h; rw [hn] at h2y; dsimp only at h2y; omega
  · rcases hod with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hs : (hexStep0 x).isSome := (hexStep0_isSome_iff x).mpr (by omega)
      obtain ⟨y₀, hy₀⟩ := Option.isSome_iff_exists.mp hs
      have hny := hexNorm_hexStep0 hy₀
      have h2y := two_mul_hexLayer_add_three hr y₀
      rw [hny] at h2y; dsimp only at h2y
      refine ⟨y₀, ⟨adj_iff_hexStep.mpr (Or.inl hy₀), by omega⟩, fun z ⟨hxz, hlayz⟩ ↦ ?_⟩
      rcases adj_iff_hexStep.mp hxz with h | h | h
      · exact Option.some.inj (h.symm.trans hy₀)
      · have hnz := hexNorm_hexStep1 h; have h2z := two_mul_hexLayer_add_three hr z
        rw [hnz] at h2z; dsimp only at h2z; omega
      · have hnz := hexNorm_hexStep2 h; have h2z := two_mul_hexLayer_add_three hr z
        rw [hnz] at h2z; dsimp only at h2z; omega
    · have hs : (hexStep1 x).isSome := (hexStep1_isSome_iff x).mpr (by omega)
      obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp hs
      have hny := hexNorm_hexStep1 hy₁
      have h2y := two_mul_hexLayer_add_three hr y₁
      rw [hny] at h2y; dsimp only at h2y
      refine ⟨y₁, ⟨adj_iff_hexStep.mpr (Or.inr (Or.inl hy₁)), by omega⟩, fun z ⟨hxz, hlayz⟩ ↦ ?_⟩
      rcases adj_iff_hexStep.mp hxz with h | h | h
      · have hnz := hexNorm_hexStep0 h; have h2z := two_mul_hexLayer_add_three hr z
        rw [hnz] at h2z; dsimp only at h2z; omega
      · exact Option.some.inj (h.symm.trans hy₁)
      · have hnz := hexNorm_hexStep2 h; have h2z := two_mul_hexLayer_add_three hr z
        rw [hnz] at h2z; dsimp only at h2z; omega
    · have hs : (hexStep2 x).isSome := (hexStep2_isSome_iff x).mpr (by omega)
      obtain ⟨y₂, hy₂⟩ := Option.isSome_iff_exists.mp hs
      have hny := hexNorm_hexStep2 hy₂
      have h2y := two_mul_hexLayer_add_three hr y₂
      rw [hny] at h2y; dsimp only at h2y
      refine ⟨y₂, ⟨adj_iff_hexStep.mpr (Or.inr (Or.inr hy₂)), by omega⟩, fun z ⟨hxz, hlayz⟩ ↦ ?_⟩
      rcases adj_iff_hexStep.mp hxz with h | h | h
      · have hnz := hexNorm_hexStep0 h; have h2z := two_mul_hexLayer_add_three hr z
        rw [hnz] at h2z; dsimp only at h2z; omega
      · have hnz := hexNorm_hexStep1 h; have h2z := two_mul_hexLayer_add_three hr z
        rw [hnz] at h2z; dsimp only at h2z; omega
      · exact Option.some.inj (h.symm.trans hy₂)

/-- Exact vertex-degree formula in `hexCarbonNanosheet r` (`1 ≤ r`): every vertex at boundary layer
`hexLayer x = 2 * r - 2` has degree `2`, and every interior vertex has degree `3`. -/
theorem degree_hexCarbonNanosheet_eq_ite {r : ℕ} (hr : 1 ≤ r) (x : HexCarbonVertex r) :
    (hexCarbonNanosheet r).degree x = if hexLayer x = 2 * r - 2 then 2 else 3 := by
  rw [degree_hexCarbonNanosheet_eq_steps]
  have h0 := hexStep0_isSome_iff x
  have h1 := hexStep1_isSome_iff x
  have h2 := hexStep2_isSome_iff x
  obtain ⟨hsum, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩, hlo1, hhi1, hlo2, hhi2, hlo3, hhi3⟩ :=
    hexNorm_spec hr x
  have h2x := two_mul_hexLayer_add_three hr x
  rcases Nat.even_or_odd (hexLayer x) with hev | hod
  · have hcases := hexNorm_even_cases hr hev
    by_cases hbd : hexLayer x = 2 * r - 2
    · simp only [hbd, ↓reduceIte]
      rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · simp [mt h0.mp (by omega), h1.mpr (by omega), h2.mpr (by omega)]
      · simp [h0.mpr (by omega), mt h1.mp (by omega), h2.mpr (by omega)]
      · simp [h0.mpr (by omega), h1.mpr (by omega), mt h2.mp (by omega)]
    · simp only [hbd, ↓reduceIte]
      have hle := hexLayer_le hr x
      rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
        simp [h0.mpr (by omega), h1.mpr (by omega), h2.mpr (by omega)]
  · have hlt := (hexLayer_adj_of_odd hr hod).1
    simp only [show hexLayer x ≠ 2 * r - 2 by omega, ↓reduceIte]
    have hcases := hexNorm_odd_cases hr hod
    rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
      simp [h0.mpr (by omega), h1.mpr (by omega), h2.mpr (by omega)]

private lemma hexBoundary_coords_spec {r : ℕ} (hr : 1 ≤ r) {x : HexCarbonVertex r}
    (hlay : hexLayer x = 2 * r - 2) :
    let a := x.1.1.1; let b := x.1.2.1.1; let c := x.1.2.2.1
    (a + b + c + 1 = 3 * r →
      (a = 0 ∨ b = 0 ∨ c = 0) ∧ (a = 0 → r ≤ b) ∧ (b = 0 → r ≤ c) ∧ (c = 0 → r ≤ a)) ∧
    (a + b + c + 1 ≠ 3 * r →
      a + b + c + 2 = 3 * r ∧
      (a = 2 * r - 1 ∨ b = 2 * r - 1 ∨ c = 2 * r - 1) ∧
      (a = 2 * r - 1 → c < r) ∧ (b = 2 * r - 1 → a < r) ∧ (c = 2 * r - 1 → b < r)) := by
  rcases x with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, hp⟩
  have h2 := two_mul_hexLayer_add_three hr ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), hp⟩
  rw [hlay] at h2
  dsimp only [hexNorm] at h2
  have hbd_eq : ((2 : ℤ) * a + 1 - 2 * r).natAbs + ((2 : ℤ) * b + 1 - 2 * r).natAbs +
      ((2 : ℤ) * c + 1 - 2 * r).natAbs = 4 * r - 1 := by
    split_ifs at h2 <;> simp only [Int.natAbs_neg] at h2 <;> omega
  dsimp only
  refine ⟨fun hs ↦ ⟨by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩,
    fun hns ↦ ?_⟩
  have hp2 : a + b + c + 2 = 3 * r := hp.resolve_right hns
  exact ⟨hp2, by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩

private def hexBoundaryToTriple (r : ℕ) (hr : 1 ≤ r) (s : Fin 2) (sec : Fin 3) (i : Fin r) :
    Fin (2 * r) × Fin (2 * r) × Fin (2 * r) :=
  let base : Fin (2 * r) × Fin (2 * r) × Fin (2 * r) :=
    (⟨0, by omega⟩, ⟨r + i.1, by have := i.isLt; omega⟩,
     ⟨2 * r - 1 - i.1, by have := i.isLt; omega⟩)
  let p : Fin (2 * r) × Fin (2 * r) × Fin (2 * r) :=
    if sec = 0 then base
    else if sec = 1 then (base.2.2, base.1, base.2.1)
    else (base.2.1, base.2.2, base.1)
  if s = 0 then p else (Fin.rev p.1, Fin.rev p.2.1, Fin.rev p.2.2)

private lemma hexBoundaryToTriple_00 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    hexBoundaryToTriple r hr 0 0 i =
      (⟨0, by omega⟩, ⟨r + i.1, by have := i.isLt; omega⟩,
       ⟨2 * r - 1 - i.1, by have := i.isLt; omega⟩) := by
  simp [hexBoundaryToTriple]

private lemma hexBoundaryToTriple_01 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    hexBoundaryToTriple r hr 0 1 i =
      (⟨2 * r - 1 - i.1, by have := i.isLt; omega⟩, ⟨0, by omega⟩,
       ⟨r + i.1, by have := i.isLt; omega⟩) := by
  simp [hexBoundaryToTriple, show (1 : Fin 3) ≠ 0 by decide]

private lemma hexBoundaryToTriple_02 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    hexBoundaryToTriple r hr 0 2 i =
      (⟨r + i.1, by have := i.isLt; omega⟩,
       ⟨2 * r - 1 - i.1, by have := i.isLt; omega⟩, ⟨0, by omega⟩) := by
  simp [hexBoundaryToTriple, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private lemma hexBoundaryToTriple_10 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    hexBoundaryToTriple r hr 1 0 i =
      (⟨2 * r - 1, by omega⟩, ⟨r - 1 - i.1, by have := i.isLt; omega⟩,
       ⟨i.1, by have := i.isLt; omega⟩) := by
  have hi := i.isLt
  simp only [hexBoundaryToTriple, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  exact Prod.ext (Fin.ext (by simp))
    (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))

private lemma hexBoundaryToTriple_11 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    hexBoundaryToTriple r hr 1 1 i =
      (⟨i.1, by have := i.isLt; omega⟩, ⟨2 * r - 1, by omega⟩,
       ⟨r - 1 - i.1, by have := i.isLt; omega⟩) := by
  have hi := i.isLt
  simp only [hexBoundaryToTriple, show (1 : Fin 2) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
  exact Prod.ext (Fin.ext (by simp; omega))
    (Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp; omega)))

private lemma hexBoundaryToTriple_12 {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    hexBoundaryToTriple r hr 1 2 i =
      (⟨r - 1 - i.1, by have := i.isLt; omega⟩,
       ⟨i.1, by have := i.isLt; omega⟩, ⟨2 * r - 1, by omega⟩) := by
  have hi := i.isLt
  simp only [hexBoundaryToTriple, show (1 : Fin 2) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
  exact Prod.ext (Fin.ext (by simp; omega))
    (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp)))

private lemma hexBoundaryToTriple_layer {r : ℕ} (hr : 1 ≤ r) (s : Fin 2) (sec : Fin 3)
    (i : Fin r) :
    let p := hexBoundaryToTriple r hr s sec i
    (p.1.1 + p.2.1.1 + p.2.2.1 + 2 = 3 * r ∨ p.1.1 + p.2.1.1 + p.2.2.1 + 1 = 3 * r) ∧
      ((2 : ℤ) * p.1.1 + 1 - 2 * r).natAbs + ((2 : ℤ) * p.2.1.1 + 1 - 2 * r).natAbs +
        ((2 : ℤ) * p.2.2.1 + 1 - 2 * r).natAbs = 4 * r - 1 := by
  have hi := i.isLt
  have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> decide
  have hsec012 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by fin_cases sec <;> decide
  rcases hs01 with rfl | rfl <;> rcases hsec012 with rfl | rfl | rfl
  · rw [hexBoundaryToTriple_00]; exact ⟨Or.inr (by dsimp; omega), by dsimp; omega⟩
  · rw [hexBoundaryToTriple_01]; exact ⟨Or.inr (by dsimp; omega), by dsimp; omega⟩
  · rw [hexBoundaryToTriple_02]; exact ⟨Or.inr (by dsimp; omega), by dsimp; omega⟩
  · rw [hexBoundaryToTriple_10]; exact ⟨Or.inl (by dsimp; omega), by dsimp; omega⟩
  · rw [hexBoundaryToTriple_11]; exact ⟨Or.inl (by dsimp; omega), by dsimp; omega⟩
  · rw [hexBoundaryToTriple_12]; exact ⟨Or.inl (by dsimp; omega), by dsimp; omega⟩

private def hexTripleToBoundary (r : ℕ) (hr : 1 ≤ r)
    (p : Fin (2 * r) × Fin (2 * r) × Fin (2 * r)) : Fin 2 × Fin 3 × Fin r :=
  let a := p.1.1; let b := p.2.1.1; let c := p.2.2.1
  let toFinR (k : ℕ) : Fin r := if hk : k < r then ⟨k, hk⟩ else ⟨0, hr⟩
  if a + b + c + 1 = 3 * r then
    if a = 0 then (0, 0, toFinR (b - r))
    else if b = 0 then (0, 1, toFinR (c - r))
    else (0, 2, toFinR (a - r))
  else
    if a = 2 * r - 1 then (1, 0, toFinR c)
    else if b = 2 * r - 1 then (1, 1, toFinR a)
    else (1, 2, toFinR b)

private lemma hexTripleToBoundary_left {r : ℕ} (hr : 1 ≤ r) {x : HexCarbonVertex r}
    (hx : hexLayer x = 2 * r - 2) :
    let q := hexTripleToBoundary r hr x.1
    hexBoundaryToTriple r hr q.1 q.2.1 q.2.2 = x.1 := by
  have hsp := hexBoundary_coords_spec hr hx
  rcases x with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩, hp⟩
  dsimp only at hsp ⊢
  by_cases hs : a + b + c + 1 = 3 * r
  · obtain ⟨hzero, ha_ge, hb_ge, hc_ge⟩ := hsp.1 hs
    rcases hzero with rfl | rfl | rfl
    · have hlt : b - r < r := by omega
      simp only [hexTripleToBoundary, hs, ↓reduceIte, hlt, ↓reduceDIte, hexBoundaryToTriple_00]
      exact Prod.ext (Fin.ext rfl)
        (Prod.ext (Fin.ext (by dsimp; have := ha_ge rfl; omega)) (Fin.ext (by dsimp; omega)))
    · have ha0 : a ≠ 0 := by omega
      have hlt : c - r < r := by omega
      simp only [hexTripleToBoundary, hs, ha0, ↓reduceIte, hlt, ↓reduceDIte,
        hexBoundaryToTriple_01]
      exact Prod.ext (Fin.ext (by dsimp; omega))
        (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; have := hb_ge rfl; omega)))
    · have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have hlt : a - r < r := by omega
      simp only [hexTripleToBoundary, hs, ha0, hb0, ↓reduceIte, hlt, ↓reduceDIte,
        hexBoundaryToTriple_02]
      exact Prod.ext (Fin.ext (by dsimp; have := hc_ge rfl; omega))
        (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl))
  · obtain ⟨hp2, hmax, ha_lt, hb_lt, hc_lt⟩ := hsp.2 hs
    rcases hmax with h | h | h
    · have hlt : c < r := ha_lt h
      simp only [hexTripleToBoundary, hs, ↓reduceIte]
      simp only [h, ↓reduceIte, hlt, ↓reduceDIte]
      rw [hexBoundaryToTriple_10]
      exact Prod.ext (Fin.ext rfl)
        (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl))
    · have ha1 : a ≠ 2 * r - 1 := by omega
      have hlt : a < r := hb_lt h
      simp only [hexTripleToBoundary, hs, ↓reduceIte]
      simp only [ha1, h, ↓reduceIte, hlt, ↓reduceDIte]
      rw [hexBoundaryToTriple_11]
      exact Prod.ext (Fin.ext rfl)
        (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
    · have ha1 : a ≠ 2 * r - 1 := by omega
      have hb1 : b ≠ 2 * r - 1 := by omega
      have hlt : b < r := hc_lt h
      simp only [hexTripleToBoundary, hs, ↓reduceIte]
      simp only [ha1, hb1, h, ↓reduceIte, hlt, ↓reduceDIte]
      rw [hexBoundaryToTriple_12]
      exact Prod.ext (Fin.ext (by dsimp; omega))
        (Prod.ext (Fin.ext rfl) (Fin.ext rfl))

private lemma hexTripleToBoundary_right {r : ℕ} (hr : 1 ≤ r) (q : Fin 2 × Fin 3 × Fin r) :
    hexTripleToBoundary r hr (hexBoundaryToTriple r hr q.1 q.2.1 q.2.2) = q := by
  rcases q with ⟨s, sec, ⟨i, hi⟩⟩
  have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> decide
  have hsec012 : sec = 0 ∨ sec = 1 ∨ sec = 2 := by fin_cases sec <;> decide
  rcases hs01 with rfl | rfl <;> rcases hsec012 with rfl | rfl | rfl
  · rw [hexBoundaryToTriple_00]
    simp only [hexTripleToBoundary, show 0 + (r + i) + (2 * r - 1 - i) + 1 = 3 * r by omega,
      ↓reduceIte, show r + i - r < r by omega, ↓reduceDIte]
    exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
  · rw [hexBoundaryToTriple_01]
    simp only [hexTripleToBoundary, show (2 * r - 1 - i) + 0 + (r + i) + 1 = 3 * r by omega,
      show 2 * r - 1 - i ≠ 0 by omega, ↓reduceIte, show r + i - r < r by omega, ↓reduceDIte]
    exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
  · rw [hexBoundaryToTriple_02]
    simp only [hexTripleToBoundary, show (r + i) + (2 * r - 1 - i) + 0 + 1 = 3 * r by omega,
      show r + i ≠ 0 by omega, show 2 * r - 1 - i ≠ 0 by omega, ↓reduceIte,
      show r + i - r < r by omega, ↓reduceDIte]
    exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
  · rw [hexBoundaryToTriple_10]
    simp only [hexTripleToBoundary,
      show (2 * r - 1) + (r - 1 - i) + i + 1 ≠ 3 * r by omega,
      ↓reduceIte, hi, ↓reduceDIte]
  · rw [hexBoundaryToTriple_11]
    simp only [hexTripleToBoundary,
      show i + (2 * r - 1) + (r - 1 - i) + 1 ≠ 3 * r by omega,
      show i ≠ 2 * r - 1 by omega, ↓reduceIte, hi, ↓reduceDIte]
  · rw [hexBoundaryToTriple_12]
    simp only [hexTripleToBoundary,
      show (r - 1 - i) + i + (2 * r - 1) + 1 ≠ 3 * r by omega,
      show r - 1 - i ≠ 2 * r - 1 by omega, show i ≠ 2 * r - 1 by omega,
      ↓reduceIte, hi, ↓reduceDIte]

/-- Explicit bijection between the boundary layer
`{x : HexCarbonVertex r // hexLayer x = 2 * r - 2}` and `Fin 2 × Fin 3 × Fin r` (for `1 ≤ r`),
establishing `6 * r` boundary vertices. -/
def hexBoundaryEquiv (r : ℕ) (hr : 1 ≤ r) :
    {x : HexCarbonVertex r // hexLayer x = 2 * r - 2} ≃ Fin 2 × Fin 3 × Fin r where
  toFun z := hexTripleToBoundary r hr z.1.1
  invFun q :=
    have hspec := hexBoundaryToTriple_layer hr q.1 q.2.1 q.2.2
    ⟨⟨hexBoundaryToTriple r hr q.1 q.2.1 q.2.2, hspec.1⟩, by
      rw [hexLayer_def, hspec.2]; omega⟩
  left_inv z := Subtype.ext (HexCarbonVertex.ext (hexTripleToBoundary_left hr z.2))
  right_inv q := hexTripleToBoundary_right hr q

end NeighborLayerStructure

end Papers.arxiv_2109_09372
