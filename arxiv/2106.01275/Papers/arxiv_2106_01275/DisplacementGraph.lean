module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Switzer, Andreas Stathopoulos, Eloy
   Romero, Jesse Laeuchli, Kostas Orginos, "Probing for the Trace Estimation of a Permuted
   Matrix Inverse Corresponding to a Lattice Displacement", arXiv:2106.01275 (v2),
   https://arxiv.org/abs/2106.01275. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.ToroidalLattice
public import Papers.arxiv_2106_01275.ClassicalProbing

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Displacement Neighborhoods, Stencil Greedy Coloring, and Permuted Matrix Support

This module formalizes the displaced lattice neighborhood geometry, stencil greedy coloring
algorithms, and permuted nearest-neighbor matrix support and diagonal annihilation of Section 3
(``, ``) of `arXiv:2106.01275v2`:

- **Displaced neighborhoods (``, ``)**: `dispNeighborhood`
  $N^d(x, p, k) = \{y : \|y - (x + p)\|_1 \le k\} \cup \{y : \|y - (x - p)\|_1 \le k\}$ on
  $\mathbb{Z}^d$, axis-aligned displacement `dispAxisVec`, infinite displacement graph `dispGraph`,
  and toroidal counterparts `torusDispNeighborhood` and `torusDispGraph` on $\mathbb{Z}^d_D$.
- **Stencil construction and greedy coloring (``,
  ``)**: recursive coordinate-offset generator `createStencil` proved
  extensionally equal to `dispNeighborhood 0 p k` (`createStencil_toFinset_eq`), toroidal neighbor
  equivalence `torusStencilNbrs_eq_erase`, computable greedy coloring `dispGreedyColoring`, and
  the degree-plus-one color count bound `dispGreedyColoring_colorable`.
- **Matrix support and diagonal annihilation (``)**: canonical toroidal shift
  permutation `torusShiftPerm` and permutation matrix `torusShiftMatrix`, displaced diagonal trace
  identities `sum_displaced_entries_eq_trace`, nearest-neighbor matrix power propagation
  `pow_ne_zero_torusL1Dist_le`, support inclusion of $P A^k + (P A^k)^T$ in
  `torusDispNeighborhood` (`mem_torusDispNeighborhood_of_shift_mul_pow_add_transpose_ne`), exact
  trace recovery of $\mathrm{Tr}(P A^k)$ (`trace_shift_mul_pow_eq_sum_probingVec`), and immediate
  annihilation of the main diagonal of $A^{-1}$ whenever $p \ne 0$
  (`diag_inv_annihilated_of_dispColoring`).

## Main declarations

- `Papers.arxiv_2106_01275.dispNeighborhood`, `Papers.arxiv_2106_01275.dispAxisVec`,
  `Papers.arxiv_2106_01275.dispGraph`
- `Papers.arxiv_2106_01275.torusDispNeighborhood`, `Papers.arxiv_2106_01275.torusDispGraph`,
  `Papers.arxiv_2106_01275.createStencil`, `Papers.arxiv_2106_01275.createStencil_toFinset_eq`,
  `Papers.arxiv_2106_01275.dispGreedyColoring`,
  `Papers.arxiv_2106_01275.dispGreedyColoring_colorable`
- `Papers.arxiv_2106_01275.torusShiftPerm`, `Papers.arxiv_2106_01275.torusShiftMatrix`,
  `Papers.arxiv_2106_01275.mem_torusDispNeighborhood_of_shift_mul_pow_add_transpose_ne`,
  `Papers.arxiv_2106_01275.trace_shift_mul_pow_eq_sum_probingVec`,
  `Papers.arxiv_2106_01275.diag_inv_annihilated_of_dispColoring`

## Source correspondence

- `Sections/Probing_w_Displacements.tex` (`arXiv:2106.01275v2`):
  `` (lines 12–69), ``, ``,
  `` (lines 71–96).
- `Algorithms/ColoringAlg.tex`: ``.
- `Algorithms/StencilAlg.tex`: ``.

## Formalization Notes

None.
-/

public section

open Combinatorics.Grid SimpleGraph
open scoped Matrix BigOperators

namespace Papers.arxiv_2106_01275

section InfiniteDisplacementNeighborhood

/-- Displaced distance-$k$ neighborhood $N^d(x, p, k) = N^d(x^+, 0, k) \cup N^d(x^-, 0, k)$, where
$x^+ = x + p$ and $x^- = x - p$. -/
def dispNeighborhood {d : ℕ} (x p : Fin d → ℤ) (k : ℕ) : Finset (Fin d → ℤ) :=
  intL1Ball (x + p) k ∪ intL1Ball (x - p) k

/-- Definitional unfolding of `dispNeighborhood`. -/
lemma dispNeighborhood_def {d : ℕ} (x p : Fin d → ℤ) (k : ℕ) :
    dispNeighborhood x p k = intL1Ball (x + p) k ∪ intL1Ball (x - p) k := by rfl

/-- Membership characterization for `dispNeighborhood`:
$y \in N^d(x, p, k) \iff \|(x + p) - y\|_1 \le k \lor \|(x - p) - y\|_1 \le k$. -/
@[simp, grind =]
lemma mem_dispNeighborhood {d : ℕ} {x p y : Fin d → ℤ} {k : ℕ} :
    y ∈ dispNeighborhood x p k ↔ intL1Dist (x + p) y ≤ k ∨ intL1Dist (x - p) y ≤ k := by
  simp only [dispNeighborhood_def, Finset.mem_union, mem_intL1Ball]

/-- Symmetry of the displaced neighborhood relation: $y \in N^d(x, p, k) \iff
x \in N^d(y, p, k)$. -/
lemma mem_dispNeighborhood_comm {d : ℕ} (x y p : Fin d → ℤ) (k : ℕ) :
    y ∈ dispNeighborhood x p k ↔ x ∈ dispNeighborhood y p k := by
  simp only [mem_dispNeighborhood]
  have h1 : intL1Dist (x + p) y = intL1Dist (y - p) x := by
    rw [intL1Dist_comm, intL1Dist_def, intL1Dist_def]
    exact congrArg intL1Norm (by abel)
  have h2 : intL1Dist (x - p) y = intL1Dist (y + p) x := by
    rw [intL1Dist_comm, intL1Dist_def, intL1Dist_def]
    exact congrArg intL1Norm (by abel)
  rw [h1, h2, or_comm]

/-- Negating the displacement vector leaves `dispNeighborhood` unchanged. -/
@[simp, grind =]
lemma dispNeighborhood_neg_disp {d : ℕ} (x p : Fin d → ℤ) (k : ℕ) :
    dispNeighborhood x (-p) k = dispNeighborhood x p k := by
  ext y
  simp only [mem_dispNeighborhood, ← sub_eq_add_neg, sub_neg_eq_add, or_comm]

/-- Zero displacement reduces `dispNeighborhood x 0 k` to the $\ell_1$ ball `intL1Ball x k`. -/
@[simp, grind =]
lemma dispNeighborhood_zero_disp {d : ℕ} (x : Fin d → ℤ) (k : ℕ) :
    dispNeighborhood x 0 k = intL1Ball x k := by
  simp [dispNeighborhood_def]

/-- Translation invariance of `dispNeighborhood`. -/
lemma mem_dispNeighborhood_add {d : ℕ} (x y p t : Fin d → ℤ) (k : ℕ) :
    y + t ∈ dispNeighborhood (x + t) p k ↔ y ∈ dispNeighborhood x p k := by
  simp only [mem_dispNeighborhood]
  have h1 : x + t + p = (x + p) + t := by abel
  have h2 : x + t - p = (x - p) + t := by abel
  rw [h1, h2, intL1Dist_add_right, intL1Dist_add_right]

/-- Reduction of `dispNeighborhood x p k` to `dispNeighborhood 0 p k`. -/
lemma mem_dispNeighborhood_iff_sub {d : ℕ} (x y p : Fin d → ℤ) (k : ℕ) :
    y ∈ dispNeighborhood x p k ↔ y - x ∈ dispNeighborhood 0 p k := by
  rw [mem_dispNeighborhood, mem_dispNeighborhood, zero_add, zero_sub,
    intL1Dist_def, intL1Dist_def, intL1Dist_def, intL1Dist_def]
  exact or_congr
    (iff_of_eq (congrArg (· ≤ k) (congrArg intL1Norm (by abel))))
    (iff_of_eq (congrArg (· ≤ k) (congrArg intL1Norm (by abel))))

/-- Monotonicity of `dispNeighborhood` with respect to the distance radius $k$. -/
lemma dispNeighborhood_mono {d : ℕ} (x p : Fin d → ℤ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    dispNeighborhood x p k₁ ⊆ dispNeighborhood x p k₂ := by
  intro y hy
  simp only [mem_dispNeighborhood] at hy ⊢
  exact hy.imp (fun h ↦ h.trans hk) (fun h ↦ h.trans hk)

/-- Coordinatewise difference bound for points in `dispNeighborhood x p k`. -/
lemma natAbs_sub_le_of_mem_dispNeighborhood {d : ℕ} {x p y : Fin d → ℤ} {k : ℕ}
    (hy : y ∈ dispNeighborhood x p k) (i : Fin d) :
    (x i - y i).natAbs ≤ (p i).natAbs + k := by
  rw [mem_dispNeighborhood] at hy
  rcases hy with h | h
  · have hi : (x i + p i - y i).natAbs ≤ k :=
      (Finset.single_le_sum (f := fun j : Fin d ↦ (x j + p j - y j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h
    omega
  · have hi : (x i - p i - y i).natAbs ≤ k :=
      (Finset.single_le_sum (f := fun j : Fin d ↦ (x j - p j - y j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h
    omega

/-- Axis displacement vector $p e_0 \in \mathbb{Z}^d$ along the first lattice coordinate
(`0 < d`). -/
@[expose]
def dispAxisVec (d : ℕ) (hd : 0 < d) (p : ℕ) : Fin d → ℤ :=
  intAxisPoint d ⟨0, hd⟩ (p : ℤ)

/-- Definitional unfolding of `dispAxisVec`. -/
lemma dispAxisVec_def (d : ℕ) (hd : 0 < d) (p : ℕ) :
    dispAxisVec d hd p = intAxisPoint d ⟨0, hd⟩ (p : ℤ) := by rfl

/-- Coordinate evaluation of `dispAxisVec`. -/
@[simp, grind =]
lemma dispAxisVec_apply (d : ℕ) (hd : 0 < d) (p : ℕ) (i : Fin d) :
    dispAxisVec d hd p i = if i = ⟨0, hd⟩ then (p : ℤ) else 0 :=
  intAxisPoint_apply d ⟨0, hd⟩ (p : ℤ) i

/-- Infinite-lattice displacement graph on $\mathbb{Z}^d$ for first-coordinate displacement $p$
and radius $k$, connecting distinct vertices $x \ne y$ with $y \in N^d(x, p e_0, k)$. -/
def dispGraph (d : ℕ) (hd : 0 < d) (p k : ℕ) : SimpleGraph (Fin d → ℤ) where
  Adj x y := x ≠ y ∧ y ∈ dispNeighborhood x (dispAxisVec d hd p) k
  symm := ⟨fun x y ⟨hne, hy⟩ ↦ ⟨hne.symm, (mem_dispNeighborhood_comm x y _ k).1 hy⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization in `dispGraph`. -/
@[simp, grind =]
lemma dispGraph_adj (d : ℕ) (hd : 0 < d) (p k : ℕ) (x y : Fin d → ℤ) :
    (dispGraph d hd p k).Adj x y ↔ x ≠ y ∧ y ∈ dispNeighborhood x (dispAxisVec d hd p) k := by rfl

end InfiniteDisplacementNeighborhood

section ToroidalDisplacementAndAlgorithms

/-- Toroidal displaced distance-$k$ neighborhood $N^d_D(x, p, k)$ on $\mathbb{Z}^d_D$, consisting
of all $y \in \mathbb{Z}^d_D$ within toroidal Lee distance $k$ of $x + p$ or $x - p$. -/
def torusDispNeighborhood {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (x p : (i : Fin d) → ZMod (D i)) (k : ℕ) : Finset ((i : Fin d) → ZMod (D i)) :=
  Finset.univ.filter fun y ↦ torusL1Dist (x + p) y ≤ k ∨ torusL1Dist (x - p) y ≤ k

/-- Definitional unfolding of `torusDispNeighborhood`. -/
lemma torusDispNeighborhood_def {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (x p : (i : Fin d) → ZMod (D i)) (k : ℕ) :
    torusDispNeighborhood D x p k =
      Finset.univ.filter fun y ↦ torusL1Dist (x + p) y ≤ k ∨ torusL1Dist (x - p) y ≤ k := by rfl

/-- Membership characterization for `torusDispNeighborhood`. -/
@[simp, grind =]
lemma mem_torusDispNeighborhood {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    {x p y : (i : Fin d) → ZMod (D i)} {k : ℕ} :
    y ∈ torusDispNeighborhood D x p k ↔
      torusL1Dist (x + p) y ≤ k ∨ torusL1Dist (x - p) y ≤ k := by
  simp [torusDispNeighborhood_def]

/-- Symmetry of the toroidal displaced neighborhood relation. -/
lemma mem_torusDispNeighborhood_comm {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (x y p : (i : Fin d) → ZMod (D i)) (k : ℕ) :
    y ∈ torusDispNeighborhood D x p k ↔ x ∈ torusDispNeighborhood D y p k := by
  simp only [mem_torusDispNeighborhood]
  have h1 : torusL1Dist (x + p) y = torusL1Dist (y - p) x := by
    rw [torusL1Dist_comm, torusL1Dist_def, torusL1Dist_def]
    exact congrArg torusL1Norm (by abel)
  have h2 : torusL1Dist (x - p) y = torusL1Dist (y + p) x := by
    rw [torusL1Dist_comm, torusL1Dist_def, torusL1Dist_def]
    exact congrArg torusL1Norm (by abel)
  rw [h1, h2, or_comm]

/-- Toroidal displacement graph on $\mathbb{Z}^d_D$, connecting distinct vertices $x \ne y$
with $y \in N^d_D(x, p, k)$. -/
def torusDispGraph {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (p : (i : Fin d) → ZMod (D i)) (k : ℕ) : SimpleGraph ((i : Fin d) → ZMod (D i)) where
  Adj x y := x ≠ y ∧ y ∈ torusDispNeighborhood D x p k
  symm := ⟨fun x y ⟨hne, hy⟩ ↦ ⟨hne.symm, (mem_torusDispNeighborhood_comm D x y p k).1 hy⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization in `torusDispGraph`. -/
@[simp, grind =]
lemma torusDispGraph_adj {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (p x y : (i : Fin d) → ZMod (D i)) (k : ℕ) :
    (torusDispGraph D p k).Adj x y ↔ x ≠ y ∧ y ∈ torusDispNeighborhood D x p k := by rfl

private def createStencilAux (d : ℕ) (p : Fin d → ℤ) :
    (m : ℕ) → m ≤ d → ℕ → (Fin d → ℤ) → List (Fin d → ℤ)
  | 0, _, _, x => [x + p, x - p]
  | m + 1, hm, k, x =>
    ((List.range (2 * k + 1)).map fun n : ℕ ↦ (n : ℤ) - k).flatMap fun j ↦
      createStencilAux d p m (Nat.le_of_succ_le hm) (k - j.natAbs) (Function.update x ⟨m, hm⟩ j)

/-- Coordinate-offset stencil generator returning the deduplicated list of all offsets in
$N^d(\mathbf{0}, p, k)$. -/
def createStencil {d : ℕ} (p : Fin d → ℤ) (k : ℕ) : List (Fin d → ℤ) :=
  (createStencilAux d p d le_rfl k 0).dedup

private lemma mem_createStencilAux (d : ℕ) (p : Fin d → ℤ) (m : ℕ) (hm : m ≤ d)
    (k : ℕ) (x : Fin d → ℤ) (hx : ∀ i : Fin d, i.1 < m → x i = 0) (s : Fin d → ℤ) :
    s ∈ createStencilAux d p m hm k x ↔
      ∃ u : Fin d → ℤ, (∀ i : Fin d, m ≤ i.1 → u i = 0) ∧
        intL1Norm u ≤ k ∧ (s = x + u + p ∨ s = x + u - p) := by
  induction m generalizing k x with
  | zero =>
    rw [createStencilAux]
    constructor
    · intro hs
      refine ⟨0, fun _ _ ↦ rfl, by simp, ?_⟩
      simpa using hs
    · rintro ⟨u, hu, _, hs⟩
      have hu0 : u = 0 := funext fun i ↦ hu i (Nat.zero_le _)
      subst hu0
      simpa using hs
  | succ m ih =>
    rw [createStencilAux, List.mem_flatMap]
    let idx : Fin d := ⟨m, hm⟩
    have hx' : ∀ j : ℤ, ∀ i : Fin d, i.1 < m → Function.update x idx j i = 0 := by
      intro j i hi
      have hne : i ≠ idx := fun h ↦ by subst h; exact Nat.lt_irrefl m hi
      rw [Function.update_of_ne hne]
      exact hx i (Nat.lt_succ_of_lt hi)
    have hxidx : x idx = 0 := hx idx (Nat.lt_succ_self m)
    constructor
    · rintro ⟨j, hj, hs⟩
      simp only [List.mem_map, List.mem_range] at hj
      obtain ⟨n, hn, rfl⟩ := hj
      have hjabs : ((n : ℤ) - k).natAbs ≤ k := by omega
      rw [ih (Nat.le_of_succ_le hm) (k - ((n : ℤ) - k).natAbs)
        (Function.update x idx ((n : ℤ) - k)) (hx' _)] at hs
      obtain ⟨u', hu', hnorm', hsu⟩ := hs
      refine ⟨Function.update u' idx ((n : ℤ) - k), fun i hi ↦ ?_, ?_, ?_⟩
      · have hne : i ≠ idx := fun h ↦ by subst h; simp [idx] at hi
        rw [Function.update_of_ne hne]
        exact hu' i (Nat.le_of_succ_le hi)
      · have hum : u' idx = 0 := hu' idx le_rfl
        have hsum : intL1Norm (Function.update u' idx ((n : ℤ) - k)) =
            intL1Norm u' + ((n : ℤ) - k).natAbs := by
          rw [intL1Norm_def, intL1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
          simp only [Function.update_self, hum, Int.natAbs_zero, zero_add]
          rw [add_comm (((n : ℤ) - k).natAbs)]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Function.update_of_ne (Finset.mem_erase.1 hi).1]
        omega
      · have hxu : Function.update x idx ((n : ℤ) - k) + u' =
            x + Function.update u' idx ((n : ℤ) - k) := by
          ext i
          by_cases hi : i = idx
          · subst hi; simp [hu' idx le_rfl, hxidx]
          · simp [hi]
        rwa [hxu] at hsu
    · rintro ⟨u, hu, hnorm, hsu⟩
      have hjabs : (u idx).natAbs ≤ k := (Finset.single_le_sum (f := fun i : Fin d ↦ (u i).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ idx)).trans hnorm
      refine ⟨u idx, ?_, ?_⟩
      · simp only [List.mem_map, List.mem_range]
        exact ⟨(u idx + k).toNat, by omega, by omega⟩
      · rw [ih (Nat.le_of_succ_le hm) (k - (u idx).natAbs)
          (Function.update x idx (u idx)) (hx' _)]
        refine ⟨Function.update u idx 0, fun i hi ↦ ?_, ?_, ?_⟩
        · by_cases him : i.1 = m
          · have hiidx : i = idx := Fin.ext him
            subst hiidx; simp
          · have him1 : m + 1 ≤ i.1 := by omega
            have hne : i ≠ idx := fun h ↦ him (congrArg Fin.val h)
            rw [Function.update_of_ne hne]
            exact hu i him1
        · have hsum : intL1Norm u = intL1Norm (Function.update u idx 0) + (u idx).natAbs := by
            rw [intL1Norm_def, intL1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
            simp only [Function.update_self, Int.natAbs_zero, zero_add]
            rw [add_comm ((u idx).natAbs)]
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Function.update_of_ne (Finset.mem_erase.1 hi).1]
          omega
        · have hxu : Function.update x idx (u idx) + Function.update u idx 0 = x + u := by
            ext i
            by_cases hi : i = idx
            · subst hi; simp [hxidx]
            · simp [hi]
          rwa [hxu]

/-- Exact correctness of `createStencil`: the deduplicated stencil list equals
`dispNeighborhood 0 p k`. -/
theorem createStencil_toFinset_eq {d : ℕ} (p : Fin d → ℤ) (k : ℕ) :
    (createStencil p k).toFinset = dispNeighborhood 0 p k := by
  ext s
  rw [createStencil, List.mem_toFinset, List.mem_dedup,
    mem_createStencilAux d p d le_rfl k 0 (fun _ _ ↦ rfl) s, mem_dispNeighborhood]
  constructor
  · rintro ⟨u, _, hnorm, rfl | rfl⟩
    · left
      rw [intL1Dist_def, show (0 : Fin d → ℤ) + p - (0 + u + p) = -u by abel, intL1Norm_neg]
      exact hnorm
    · right
      rw [intL1Dist_def, show (0 : Fin d → ℤ) - p - (0 + u - p) = -u by abel, intL1Norm_neg]
      exact hnorm
  · rintro (h | h)
    · refine ⟨s - p, fun i hi ↦ absurd hi (not_le_of_gt i.isLt), ?_, Or.inl (by simp)⟩
      rw [intL1Dist_def, zero_add, ← intL1Norm_neg] at h
      exact (congrArg intL1Norm (by abel)).trans_le h
    · refine ⟨s + p, fun i hi ↦ absurd hi (not_le_of_gt i.isLt), ?_, Or.inr (by simp)⟩
      rw [intL1Dist_def, zero_sub, ← intL1Norm_neg] at h
      exact (congrArg intL1Norm (by abel)).trans_le h

/-- Every point `y ∈ torusDispNeighborhood D x (torusProj D p) k` arises from an integer stencil
offset `s ∈ dispNeighborhood 0 p k` via `y = x + torusProj D s`. -/
lemma exists_mem_dispNeighborhood_of_mem_torusDispNeighborhood {d : ℕ} (D : Fin d → ℕ)
    [∀ i, NeZero (D i)] {x y : (i : Fin d) → ZMod (D i)} {p : Fin d → ℤ} {k : ℕ}
    (hy : y ∈ torusDispNeighborhood D x (torusProj D p) k) :
    ∃ s ∈ dispNeighborhood 0 p k, y = x + torusProj D s := by
  rw [mem_torusDispNeighborhood] at hy
  rcases hy with h | h
  · let δ := y - (x + torusProj D p)
    let u : Fin d → ℤ := fun i ↦ ZMod.valMinAbs (δ i)
    refine ⟨p + u, mem_dispNeighborhood.2 (Or.inl ?_), ?_⟩
    · have hnorm : intL1Norm u ≤ k := by
        have hδ : torusL1Norm δ ≤ k := by
          rw [torusL1Dist_def, ← torusL1Norm_neg, neg_sub] at h
          exact h
        simpa [u, intL1Norm_def, torusL1Norm_def] using hδ
      rw [intL1Dist_def, show (0 : Fin d → ℤ) + p - (p + u) = -u by abel, intL1Norm_neg]
      exact hnorm
    · ext i
      simp only [Pi.add_apply, torusProj_apply, Int.cast_add]
      rw [ZMod.coe_valMinAbs]
      simp only [Pi.sub_apply, Pi.add_apply, torusProj_apply, δ]
      ring
  · let δ := y - (x - torusProj D p)
    let u : Fin d → ℤ := fun i ↦ ZMod.valMinAbs (δ i)
    refine ⟨-p + u, mem_dispNeighborhood.2 (Or.inr ?_), ?_⟩
    · have hnorm : intL1Norm u ≤ k := by
        have hδ : torusL1Norm δ ≤ k := by
          rw [torusL1Dist_def, ← torusL1Norm_neg, neg_sub] at h
          exact h
        simpa [u, intL1Norm_def, torusL1Norm_def] using hδ
      rw [intL1Dist_def, show (0 : Fin d → ℤ) - p - (-p + u) = -u by abel, intL1Norm_neg]
      exact hnorm
    · ext i
      simp only [Pi.add_apply, Pi.neg_apply, torusProj_apply, Int.cast_add, Int.cast_neg]
      rw [ZMod.coe_valMinAbs]
      simp only [Pi.sub_apply, torusProj_apply, δ]
      ring

/-- Toroidal neighbor finset of `x` generated by adding stencil offsets modulo `D` and erasing
`x`. -/
def torusStencilNbrs {d : ℕ} (D : Fin d → ℕ) (p : Fin d → ℤ) (k : ℕ)
    (x : (i : Fin d) → ZMod (D i)) : Finset ((i : Fin d) → ZMod (D i)) :=
  ((createStencil p k).toFinset.image fun s ↦ x + torusProj D s).erase x

/-- Definitional unfolding of `torusStencilNbrs`. -/
lemma torusStencilNbrs_def {d : ℕ} (D : Fin d → ℕ) (p : Fin d → ℤ) (k : ℕ)
    (x : (i : Fin d) → ZMod (D i)) :
    torusStencilNbrs D p k x =
      ((createStencil p k).toFinset.image fun s ↦ x + torusProj D s).erase x := by rfl

/-- Exact equivalence between the stencil-generated neighbor finset `torusStencilNbrs D p k x` and
the punctured toroidal displaced neighborhood
`(torusDispNeighborhood D x (torusProj D p) k).erase x`. -/
theorem torusStencilNbrs_eq_erase {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (p : Fin d → ℤ) (k : ℕ) (x : (i : Fin d) → ZMod (D i)) :
    torusStencilNbrs D p k x = (torusDispNeighborhood D x (torusProj D p) k).erase x := by
  rw [torusStencilNbrs_def, createStencil_toFinset_eq]
  ext y
  simp only [Finset.mem_erase, Finset.mem_image]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨s, hs, rfl⟩
    rw [mem_dispNeighborhood] at hs
    rw [mem_torusDispNeighborhood]
    rcases hs with h | h
    · left
      have h1 : x + torusProj D p - (x + torusProj D s) = torusProj D (p - s) := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, torusProj_apply, Int.cast_sub]; ring
      rw [torusL1Dist_def, h1]
      refine (torusL1Norm_torusProj_le D (p - s)).trans ?_
      rw [intL1Dist_def, zero_add] at h
      exact h
    · right
      have h2 : x - torusProj D p - (x + torusProj D s) = torusProj D (-p - s) := by
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, torusProj_apply,
          Int.cast_sub, Int.cast_neg]
        ring
      rw [torusL1Dist_def, h2]
      refine (torusL1Norm_torusProj_le D (-p - s)).trans ?_
      rw [intL1Dist_def, zero_sub] at h
      exact h
  · intro hy
    obtain ⟨s, hs, rfl⟩ := exists_mem_dispNeighborhood_of_mem_torusDispNeighborhood D hy
    exact ⟨s, hs, rfl⟩

/-- Every stencil neighbor finset has cardinality at most `(createStencil p k).length`. -/
lemma card_torusStencilNbrs_le {d : ℕ} (D : Fin d → ℕ) (p : Fin d → ℤ) (k : ℕ)
    (x : (i : Fin d) → ZMod (D i)) :
    (torusStencilNbrs D p k x).card ≤ (createStencil p k).length := by
  rw [torusStencilNbrs_def]
  exact (Finset.card_erase_le).trans
    ((Finset.card_image_le).trans (List.toFinset_card_le (createStencil p k)))

/-- Computable displacement greedy coloring on $\mathbb{Z}^d_D$ along an arbitrary complete
visiting order `order`, using at most `len(Stencil) + 1` colors. -/
def dispGreedyColoring {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (p : Fin d → ℤ) (k : ℕ) (order : List ((i : Fin d) → ZMod (D i)))
    (horder : ∀ v, v ∈ order) :
    (torusDispGraph D (torusProj D p) k).Coloring (Fin ((createStencil p k).length + 1)) :=
  greedyColoringOfNbrs (torusDispGraph D (torusProj D p) k) (torusStencilNbrs D p k)
    (fun u v hadj ↦ by
      rw [torusDispGraph_adj] at hadj
      rw [torusStencilNbrs_eq_erase, torusStencilNbrs_eq_erase]
      exact ⟨Finset.mem_erase.2 ⟨hadj.1, (mem_torusDispNeighborhood_comm D u v _ k).1 hadj.2⟩,
        Finset.mem_erase.2 ⟨hadj.1.symm, hadj.2⟩⟩)
    (fun u v huv ↦ by
      rw [torusStencilNbrs_eq_erase, Finset.mem_erase] at huv ⊢
      exact ⟨huv.1.symm, (mem_torusDispNeighborhood_comm D v u _ k).1 huv.2⟩)
    order horder (createStencil p k).length (card_torusStencilNbrs_le D p k)

/-- Greedy degree-plus-one colorability bound: `torusDispGraph D p k` is colorable using at most
$|N^d_D(\mathbf{0}, p, k) \setminus \{\mathbf{0}\}| + 1$ colors. -/
theorem dispGreedyColoring_colorable {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    (p : (i : Fin d) → ZMod (D i)) (k : ℕ) :
    (torusDispGraph D p k).Colorable
      ((torusDispNeighborhood D 0 p k).erase 0).card.succ := by
  classical
  refine colorable_of_forall_card_neighborFinset_le (torusDispGraph D p k)
    ((torusDispNeighborhood D 0 p k).erase 0).card fun v ↦ ?_
  have hsub : (torusDispGraph D p k).neighborFinset v ⊆
      (torusDispNeighborhood D v p k).erase v := fun y hy ↦ by
    rw [SimpleGraph.mem_neighborFinset, torusDispGraph_adj] at hy
    exact Finset.mem_erase.2 ⟨hy.1.symm, hy.2⟩
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  refine Finset.card_bij (fun y _ ↦ y - v) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ ?_)
    (fun u hu ↦ ⟨u + v, ?_, add_sub_cancel_right u v⟩)
  · rw [Finset.mem_erase, mem_torusDispNeighborhood] at hy ⊢
    refine ⟨sub_ne_zero.2 hy.1, ?_⟩
    rcases hy.2 with h | h
    · left; rw [torusL1Dist_def] at h; rw [torusL1Dist_def, zero_add]
      exact (congrArg torusL1Norm (by abel)).trans_le h
    · right; rw [torusL1Dist_def] at h; rw [torusL1Dist_def, zero_sub]
      exact (congrArg torusL1Norm (by abel)).trans_le h
  · exact sub_left_inj.1 h
  · rw [Finset.mem_erase, mem_torusDispNeighborhood] at hu ⊢
    refine ⟨fun h ↦ hu.1 (by simpa using congrArg (· - v) h), ?_⟩
    rcases hu.2 with h | h
    · left; rw [torusL1Dist_def] at h ⊢
      exact (congrArg torusL1Norm (by abel)).trans_le h
    · right; rw [torusL1Dist_def] at h ⊢
      exact (congrArg torusL1Norm (by abel)).trans_le h

end ToroidalDisplacementAndAlgorithms

section MatrixSupportAndAnnihilation

/-- Nearest-neighbor sparsity predicate on $\mathbb{Z}^d_D$: `A x y ≠ 0 → torusL1Dist x y ≤ 1`. -/
def IsTorusNearestNeighbor {d : ℕ} (D : Fin d → ℕ) {R : Type*} [Zero R]
    (A : Matrix ((i : Fin d) → ZMod (D i)) ((i : Fin d) → ZMod (D i)) R) : Prop :=
  ∀ x y : (i : Fin d) → ZMod (D i), A x y ≠ 0 → torusL1Dist x y ≤ 1

/-- Definitional unfolding of `IsTorusNearestNeighbor`. -/
lemma isTorusNearestNeighbor_def {d : ℕ} (D : Fin d → ℕ) {R : Type*} [Zero R]
    (A : Matrix ((i : Fin d) → ZMod (D i)) ((i : Fin d) → ZMod (D i)) R) :
    IsTorusNearestNeighbor D A ↔
      ∀ x y : (i : Fin d) → ZMod (D i), A x y ≠ 0 → torusL1Dist x y ≤ 1 := by rfl

/-- Lattice displacement permutation $x \mapsto x + p$ on $\mathbb{Z}^d_D$. -/
def torusShiftPerm {d : ℕ} (D : Fin d → ℕ) (p : (i : Fin d) → ZMod (D i)) :
    Equiv.Perm ((i : Fin d) → ZMod (D i)) :=
  Equiv.addRight p

/-- Evaluation of `torusShiftPerm`. -/
@[simp, grind =]
lemma torusShiftPerm_apply {d : ℕ} (D : Fin d → ℕ) (p x : (i : Fin d) → ZMod (D i)) :
    torusShiftPerm D p x = x + p := by rfl

/-- Inverse of `torusShiftPerm D p` shifts by $-p$. -/
@[simp, grind =]
lemma torusShiftPerm_symm_apply {d : ℕ} (D : Fin d → ℕ) (p x : (i : Fin d) → ZMod (D i)) :
    (torusShiftPerm D p).symm x = x - p := by
  simp [torusShiftPerm, sub_eq_add_neg]

/-- Canonical row-shift permutation matrix $P = P_p$ on $\mathbb{Z}^d_D$ corresponding to
displacement $p$, defined via Mathlib's `Equiv.Perm.permMatrix`. -/
abbrev torusShiftMatrix {d : ℕ} (D : Fin d → ℕ) (R : Type*) [Zero R] [One R]
    (p : (i : Fin d) → ZMod (D i)) :
    Matrix ((i : Fin d) → ZMod (D i)) ((i : Fin d) → ZMod (D i)) R :=
  (torusShiftPerm D p).permMatrix R

/-- Entry evaluation of `torusShiftMatrix`. -/
lemma torusShiftMatrix_apply {d : ℕ} (D : Fin d → ℕ) (R : Type*) [Zero R] [One R]
    (p x y : (i : Fin d) → ZMod (D i)) :
    torusShiftMatrix D R p x y = if y = x + p then 1 else 0 := by
  simp [torusShiftMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]

/-- Left multiplication by `torusShiftMatrix D R p` shifts row indices by `+p`:
$(P M)_{x, y} = M_{x + p, y}$. -/
@[grind =]
lemma torusShiftMatrix_mul_apply {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    {R : Type*} [NonAssocSemiring R] (p : (i : Fin d) → ZMod (D i))
    (M : Matrix ((i : Fin d) → ZMod (D i)) ((i : Fin d) → ZMod (D i)) R)
    (x y : (i : Fin d) → ZMod (D i)) :
    (torusShiftMatrix D R p * M) x y = M (x + p) y := by
  simp [torusShiftMatrix]

/-- Exact displaced-entry trace formulas:
$\mathrm{Tr}(P_p M) = \sum_x M_{x + p, x}$ and $\mathrm{Tr}(P_{-p} M) = \sum_x M_{x, x + p}$. -/
theorem sum_displaced_entries_eq_trace {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    {R : Type*} [NonAssocSemiring R] (p : (i : Fin d) → ZMod (D i))
    (M : Matrix ((i : Fin d) → ZMod (D i)) ((i : Fin d) → ZMod (D i)) R) :
    Matrix.trace (torusShiftMatrix D R p * M) = ∑ x, M (x + p) x ∧
      Matrix.trace (torusShiftMatrix D R (-p) * M) = ∑ x, M x (x + p) := by
  refine ⟨by simp [Matrix.trace, Matrix.diag], ?_⟩
  simp only [Matrix.trace, Matrix.diag, torusShiftMatrix_mul_apply, ← sub_eq_add_neg]
  exact Fintype.sum_equiv (Equiv.subRight p) _ _ fun x ↦ by simp

/-- Nearest-neighbor distance propagation: if
$A_{x,y} \ne 0 \implies d_{1,\mathrm{tor}}(x,y) \le 1$, then
$(A^k)_{x,y} \ne 0 \implies d_{1,\mathrm{tor}}(x,y) \le k$. -/
theorem pow_ne_zero_torusL1Dist_le {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    {R : Type*} [Semiring R]
    (A : Matrix ((i : Fin d) → ZMod (D i)) ((i : Fin d) → ZMod (D i)) R)
    (hA : IsTorusNearestNeighbor D A) :
    ∀ (k : ℕ) (x y : (i : Fin d) → ZMod (D i)), (A ^ k) x y ≠ 0 → torusL1Dist x y ≤ k
  | 0, x, y, hxy => by
    rw [pow_zero, Matrix.one_apply] at hxy
    split_ifs at hxy with h
    · subst h; simp
    · exact absurd rfl hxy
  | k + 1, x, y, hxy => by
    rw [pow_succ, Matrix.mul_apply] at hxy
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
    have h1 : (A ^ k) x z ≠ 0 := left_ne_zero_of_mul hz
    have h2 : A z y ≠ 0 := right_ne_zero_of_mul hz
    exact (torusL1Dist_triangle x z y).trans
      (Nat.add_le_add (pow_ne_zero_torusL1Dist_le D A hA k x z h1) (hA z y h2))

/-- Permuted matrix power support inclusion: for any nearest-neighbor matrix $A$ and displacement
shift $P$, every nonzero entry $(x, y)$ of $P A^k + (P A^k)^T$ satisfies
$y \in N^d_D(x, p, k)$. -/
theorem mem_torusDispNeighborhood_of_shift_mul_pow_add_transpose_ne {d : ℕ} (D : Fin d → ℕ)
    [∀ i, NeZero (D i)] {R : Type*} [Semiring R]
    (A : Matrix ((i : Fin d) → ZMod (D i)) ((i : Fin d) → ZMod (D i)) R)
    (hA : IsTorusNearestNeighbor D A) (p : (i : Fin d) → ZMod (D i)) (k : ℕ)
    {x y : (i : Fin d) → ZMod (D i)}
    (hne : (torusShiftMatrix D R p * A ^ k + (torusShiftMatrix D R p * A ^ k)ᵀ) x y ≠ 0) :
    y ∈ torusDispNeighborhood D x p k := by
  rw [Matrix.add_apply, Matrix.transpose_apply, torusShiftMatrix_mul_apply,
    torusShiftMatrix_mul_apply] at hne
  rw [mem_torusDispNeighborhood]
  by_cases h1 : (A ^ k) (x + p) y ≠ 0
  · exact Or.inl (pow_ne_zero_torusL1Dist_le D A hA k (x + p) y h1)
  · rw [not_not] at h1
    have h2 : (A ^ k) (y + p) x ≠ 0 := by simpa [h1] using hne
    have hdist := pow_ne_zero_torusL1Dist_le D A hA k (y + p) x h2
    have heq : torusL1Dist (y + p) x = torusL1Dist (x - p) y := by
      rw [torusL1Dist_comm, torusL1Dist_def, torusL1Dist_def]
      exact congrArg torusL1Norm (by abel)
    exact Or.inr (heq ▸ hdist)

/-- Exact trace recovery of $\mathrm{Tr}(P A^k)$: probing vectors from any proper coloring of
`torusDispGraph D p k` recover $\mathrm{Tr}(P A^k)$ with zero error. -/
theorem trace_shift_mul_pow_eq_sum_probingVec {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    {R : Type*} [CommSemiring R]
    (A : Matrix ((i : Fin d) → ZMod (D i)) ((i : Fin d) → ZMod (D i)) R)
    (hA : IsTorusNearestNeighbor D A) (p : (i : Fin d) → ZMod (D i)) (k m : ℕ)
    (c : (torusDispGraph D p k).Coloring (Fin m)) :
    Matrix.trace (torusShiftMatrix D R p * A ^ k) =
      ∑ j : Fin m, dotProduct (probingVec c j)
        ((torusShiftMatrix D R p * A ^ k) *ᵥ probingVec c j) := by
  refine trace_permMatrix_mul_pow_eq_sum_probingVec (torusShiftPerm D p) A k c ?_
  intro u v huv hne
  have hv : v ∈ torusDispNeighborhood D u p k := by
    rw [mem_torusDispNeighborhood]
    exact Or.inl (pow_ne_zero_torusL1Dist_le D A hA k (u + p) v hne)
  exact c.valid ((torusDispGraph_adj D p u v k).2 ⟨huv, hv⟩)

/-- Immediate main-diagonal annihilation: for any nonzero displacement $p \ne 0$ and any radius
$k \ge 0$, every proper coloring `c` of `torusDispGraph D p k` separates $x$ from both $x + p$ and
$x - p$, annihilating the shifted main-diagonal entries $(P_p M)_{x - p, x} = M_{x, x}$,
$(P_p M)_{x, x + p} = M_{x + p, x + p}$, and $(P_{-p} M)_{x, x - p} = M_{x - p, x - p}$ in
`probedMatrix`. -/
theorem diag_inv_annihilated_of_dispColoring {d : ℕ} (D : Fin d → ℕ) [∀ i, NeZero (D i)]
    {R : Type*} [NonAssocSemiring R] {p : (i : Fin d) → ZMod (D i)} (hp : p ≠ 0) (k m : ℕ)
    (c : (torusDispGraph D p k).Coloring (Fin m))
    (M : Matrix ((i : Fin d) → ZMod (D i)) ((i : Fin d) → ZMod (D i)) R)
    (x : (i : Fin d) → ZMod (D i)) :
    (torusShiftMatrix D R p * M) (x - p) x = M x x ∧
      probedMatrix (torusShiftMatrix D R p * M) c (x - p) x = 0 ∧
      probedMatrix (torusShiftMatrix D R p * M) c x (x + p) = 0 ∧
      (torusShiftMatrix D R (-p) * M) x (x - p) = M (x - p) (x - p) ∧
      probedMatrix (torusShiftMatrix D R (-p) * M) c x (x - p) = 0 := by
  have hne_sub : x ≠ x - p := fun h ↦ hp (by simpa using congrArg (x - ·) h.symm)
  have hne_add : x ≠ x + p := fun h ↦ hp (by simpa using congrArg (· - x) h.symm)
  have hmem_sub : x - p ∈ torusDispNeighborhood D x p k :=
    (mem_torusDispNeighborhood D).2 (Or.inr (by simp))
  have hmem_add : x + p ∈ torusDispNeighborhood D x p k :=
    (mem_torusDispNeighborhood D).2 (Or.inl (by simp))
  have hcol_sub : c x ≠ c (x - p) :=
    c.valid ((torusDispGraph_adj D p x (x - p) k).2 ⟨hne_sub, hmem_sub⟩)
  have hcol_add : c x ≠ c (x + p) :=
    c.valid ((torusDispGraph_adj D p x (x + p) k).2 ⟨hne_add, hmem_add⟩)
  refine ⟨by simp, ?_, ?_, by simp [← sub_eq_add_neg], ?_⟩
  · rw [probedMatrix_apply, ite_eq_right_iff.2 (fun h ↦ absurd h.symm hcol_sub)]
  · rw [probedMatrix_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hcol_add)]
  · rw [probedMatrix_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hcol_sub)]

end MatrixSupportAndAnnihilation

end Papers.arxiv_2106_01275
