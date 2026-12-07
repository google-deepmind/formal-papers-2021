module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitambar Khanra, Subrata Ghosh, Karin
   Alfaro-Bittner, Prosenjit Kundu, Stefano Boccaletti, Chittaranjan Hens, Pinaki Pal,
   "Identifying symmetries and predicting cluster synchronization in complex networks",
   arXiv:2102.06957 (v2), https://arxiv.org/abs/2102.06957, DOI:
   https://doi.org/10.1016/j.chaos.2021.111703. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06957.EigenvectorCentrality

import Mathlib.Tactic.FinCases

/-!
# 11-Node Synthetic Network: Symmetry Group, Orbits, and EVC Separation

Formalizes the 11-node, 14-edge benchmark synthetic network (`0`-indexed over `Fin 11`), its four
symmetry generators and full 16-element automorphism group, the five exact automorphism orbits, and
a rigorous algebraic certification that eigenvector centrality (`evc net11`) separates all five
orbits with a strict total ordering across clusters.

## Main declarations

* **Network definition**: `net11Edges`, `net11Mask`, `net11Adj`, `net11`, `net11_def`,
  `net11_adj_iff`, `instDecidableRelNet11Adj`, `net11_edgeFinset_eq`, `net11_edgeFinset_card`,
  `net11_connected`.
* **Symmetries and enumeration**: `net11Gen1`, `net11Gen2`, `net11Gen3`, `net11Gen4`,
  `net11Pi`, `net11PiTable`, `net11PiTuple`, `net11Pi_tuple_eq`, `net11Pi_mem_closure`,
  `net11Pi_injective`.
* **Automorphism classification**: `net11_aut_exists_pi`, `net11AutEquiv`,
  `instFintypeNet11Aut`, `net11_aut_card`, `net11_aut_closure_eq_top`.
* **Orbits**: `net11Cluster`, `net11_sameOrbit_iff_cluster`, `net11_sameOrbit_iff`.
* **Exact EVC separation**: `net11_evc_orbit_eqs`, `net11_evc_equations`,
  `net11_spectralRadius_gt_three`, `net11_spectralRadius_lt_31_div_10`,
  `net11_evc_strict_order`, `net11_evc_eq_iff_sameOrbit`.

## Source correspondence

* `Paper_Cluster.tex`, Fig. 1(a) and lines 128–129, 175–177: 11-node synthetic network `net11`
  (`0`-indexed for nodes `1..11`) and its five orbits `{0}`, `{1, 2}`, `{3, 6, 7, 8}`, `{4, 5}`,
  and `{9, 10}`.
* `Supplementary.tex`, Sec. I, Eq. `(\ref{Bat_Net})`: 11-by-11 adjacency matrix (`net11`) and
  eigenvector centrality cluster ordering (`net11_evc_strict_order`, `net11_evc_eq_iff_sameOrbit`).
* `Supplementary.tex`, Sec. II, Eqs. `\Pi_1`–`\Pi_{15}` and generator list: four generators
  (`net11Gen1`–`net11Gen4`), full 16-element automorphism list (`net11Pi`, `net11_aut_card`,
  `net11_aut_closure_eq_top`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06957

open Matrix SimpleGraph

/-! ### 1. The 11-Node Synthetic Network -/

section NetworkDefinition

/-- Edge finset of the 11-node synthetic network (`0`-indexed). -/
def net11Edges : Finset (Sym2 (Fin 11)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(0, 6), s(0, 7), s(0, 8), s(1, 2),
   s(3, 4), s(4, 5), s(4, 8), s(4, 10), s(5, 6), s(5, 7), s(5, 9)}

/-- Definitional unfolding of `net11Edges`. -/
theorem net11Edges_def :
    net11Edges =
      {s(0, 1), s(0, 2), s(0, 3), s(0, 6), s(0, 7), s(0, 8), s(1, 2),
       s(3, 4), s(4, 5), s(4, 8), s(4, 10), s(5, 6), s(5, 7), s(5, 9)} :=
  rfl

/-- Row bitmasks of the 11-node synthetic network adjacency matrix. -/
def net11Mask (i : Fin 11) : Nat :=
  #v[462, 5, 3, 17, 1320, 720, 33, 33, 17, 32, 16][i]

/-- Definitional unfolding of `net11Mask`. -/
theorem net11Mask_def (i : Fin 11) :
    net11Mask i = #v[462, 5, 3, 17, 1320, 720, 33, 33, 17, 32, 16][i] :=
  rfl

/-- Decidable Boolean adjacency lookup for the 11-node synthetic network. -/
def net11Adj (i j : Fin 11) : Bool :=
  (((net11Mask i) >>> j.val) &&& 1) == 1

/-- Definitional unfolding of `net11Adj`. -/
theorem net11Adj_def (i j : Fin 11) :
    net11Adj i j = ((((net11Mask i) >>> j.val) &&& 1) == 1) :=
  rfl

/-- The 11-node, 14-edge synthetic network graph (`0`-indexed). -/
def net11 : SimpleGraph (Fin 11) :=
  SimpleGraph.fromEdgeSet (net11Edges : Set (Sym2 (Fin 11)))

/-- Definitional unfolding of `net11`. -/
theorem net11_def :
    net11 = SimpleGraph.fromEdgeSet (net11Edges : Set (Sym2 (Fin 11))) :=
  rfl

private lemma net11Edges_not_isDiag :
    ∀ i j : Fin 11, s(i, j) ∈ net11Edges → ¬ s(i, j).IsDiag := by decide

private lemma net11Edges_not_diag : ∀ i : Fin 11, s(i, i) ∉ net11Edges := by decide

/-- Characterization of adjacency in `net11` via membership in `net11Edges`. -/
theorem net11_adj_iff (i j : Fin 11) : net11.Adj i j ↔ s(i, j) ∈ net11Edges := by
  rw [net11_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  rintro rfl
  exact net11Edges_not_diag i h

private lemma net11_adj_bool_aux :
    ∀ i j : Fin 11, (s(i, j) ∈ net11Edges ∧ i ≠ j) ↔ net11Adj i j = true := by decide

/-- Characterization of adjacency in `net11` via the Boolean bitmask lookup `net11Adj`. -/
theorem net11_adj_bool_iff (i j : Fin 11) : net11.Adj i j ↔ net11Adj i j = true :=
  (SimpleGraph.fromEdgeSet_adj _).trans (net11_adj_bool_aux i j)

/-- Decidable adjacency instance for `net11`. -/
scoped instance instDecidableRelNet11Adj : DecidableRel net11.Adj := fun i j ↦
  decidable_of_iff (net11Adj i j = true) (net11_adj_bool_iff i j).symm

/-- The edge finset of `net11` coincides with `net11Edges`. -/
theorem net11_edgeFinset_eq : net11.edgeFinset = net11Edges := by
  rw [← Finset.coe_inj, SimpleGraph.coe_edgeFinset, net11_def, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  induction e using Sym2.ind with
  | _ i j =>
    simp only [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
    exact ⟨And.left, fun h ↦ ⟨h, net11Edges_not_isDiag i j h⟩⟩

/-- The 11-node synthetic network has exactly `14` edges. -/
theorem net11_edgeFinset_card : net11.edgeFinset.card = 14 := by
  rw [net11_edgeFinset_eq]
  decide

private lemma net11_reachable_zero (u : Fin 11) : net11.Reachable 0 u := by
  fin_cases u
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (by decide : net11.Adj 0 3)).trans
      (SimpleGraph.Adj.reachable (by decide : net11.Adj 3 4))
  · exact (SimpleGraph.Adj.reachable (by decide : net11.Adj 0 6)).trans
      (SimpleGraph.Adj.reachable (by decide : net11.Adj 6 5))
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact ((SimpleGraph.Adj.reachable (by decide : net11.Adj 0 6)).trans
      (SimpleGraph.Adj.reachable (by decide : net11.Adj 6 5))).trans
      (SimpleGraph.Adj.reachable (by decide : net11.Adj 5 9))
  · exact ((SimpleGraph.Adj.reachable (by decide : net11.Adj 0 3)).trans
      (SimpleGraph.Adj.reachable (by decide : net11.Adj 3 4))).trans
      (SimpleGraph.Adj.reachable (by decide : net11.Adj 4 10))

/-- The 11-node synthetic network `net11` is connected. -/
theorem net11_connected : net11.Connected :=
  ⟨fun u v ↦ (net11_reachable_zero u).symm.trans (net11_reachable_zero v)⟩

end NetworkDefinition

/-! ### 2. Symmetry Generators and Enumeration of Automorphisms -/

section SymmetryGenerators

private lemma net11Adj_swap12 :
    ∀ a b : Fin 11, net11Adj (Equiv.swap 1 2 a) (Equiv.swap 1 2 b) = net11Adj a b := by decide

private lemma net11Adj_swap38 :
    ∀ a b : Fin 11, net11Adj (Equiv.swap 3 8 a) (Equiv.swap 3 8 b) = net11Adj a b := by decide

private lemma net11Adj_swap67 :
    ∀ a b : Fin 11, net11Adj (Equiv.swap 6 7 a) (Equiv.swap 6 7 b) = net11Adj a b := by decide

private lemma net11Adj_gen4 :
    ∀ a b : Fin 11,
      let σ : Equiv.Perm (Fin 11) :=
        Equiv.swap 3 6 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 9 10
      net11Adj (σ a) (σ b) = net11Adj a b := by decide

/-- First symmetry generator of `net11`, swapping vertices `1` and `2`. -/
def net11Gen1 : net11 ≃g net11 where
  toEquiv := Equiv.swap 1 2
  map_rel_iff' := fun {a b} ↦ by simp only [net11_adj_bool_iff, net11Adj_swap12 a b]

/-- Underlying permutation of `net11Gen1`. -/
@[simp] theorem net11Gen1_toEquiv : net11Gen1.toEquiv = Equiv.swap 1 2 := rfl

/-- Pointwise evaluation of `net11Gen1`. -/
@[simp] theorem net11Gen1_apply (i : Fin 11) : net11Gen1 i = Equiv.swap 1 2 i := rfl

/-- Second symmetry generator of `net11`, swapping vertices `3` and `8`. -/
def net11Gen2 : net11 ≃g net11 where
  toEquiv := Equiv.swap 3 8
  map_rel_iff' := fun {a b} ↦ by simp only [net11_adj_bool_iff, net11Adj_swap38 a b]

/-- Underlying permutation of `net11Gen2`. -/
@[simp] theorem net11Gen2_toEquiv : net11Gen2.toEquiv = Equiv.swap 3 8 := rfl

/-- Pointwise evaluation of `net11Gen2`. -/
@[simp] theorem net11Gen2_apply (i : Fin 11) : net11Gen2 i = Equiv.swap 3 8 i := rfl

/-- Third symmetry generator of `net11`, swapping vertices `6` and `7`. -/
def net11Gen3 : net11 ≃g net11 where
  toEquiv := Equiv.swap 6 7
  map_rel_iff' := fun {a b} ↦ by simp only [net11_adj_bool_iff, net11Adj_swap67 a b]

/-- Underlying permutation of `net11Gen3`. -/
@[simp] theorem net11Gen3_toEquiv : net11Gen3.toEquiv = Equiv.swap 6 7 := rfl

/-- Pointwise evaluation of `net11Gen3`. -/
@[simp] theorem net11Gen3_apply (i : Fin 11) : net11Gen3 i = Equiv.swap 6 7 i := rfl

/-- Fourth symmetry generator of `net11`, the involution `(3, 6)(4, 5)(7, 8)(9, 10)`. -/
def net11Gen4 : net11 ≃g net11 where
  toEquiv := Equiv.swap 3 6 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 9 10
  map_rel_iff' := fun {a b} ↦ by simp only [net11_adj_bool_iff, net11Adj_gen4 a b]

/-- Underlying permutation of `net11Gen4`. -/
@[simp] theorem net11Gen4_toEquiv :
    net11Gen4.toEquiv = Equiv.swap 3 6 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 9 10 := rfl

/-- Pointwise evaluation of `net11Gen4`. -/
@[simp] theorem net11Gen4_apply (i : Fin 11) :
    net11Gen4 i =
      ((Equiv.swap 3 6 * Equiv.swap 4 5 * Equiv.swap 7 8 * Equiv.swap 9 10 :
        Equiv.Perm (Fin 11)) i) := rfl

private lemma net11Gen1_sq : net11Gen1 * net11Gen1 = 1 := by ext i; revert i; decide
private lemma net11Gen2_sq : net11Gen2 * net11Gen2 = 1 := by ext i; revert i; decide
private lemma net11Gen3_sq : net11Gen3 * net11Gen3 = 1 := by ext i; revert i; decide
private lemma net11Gen4_sq : net11Gen4 * net11Gen4 = 1 := by ext i; revert i; decide
private lemma net11Gen1_comm_4 : net11Gen4 * net11Gen1 = net11Gen1 * net11Gen4 := by
  ext i; revert i; decide
private lemma net11Gen2_comm_3 : net11Gen3 * net11Gen2 = net11Gen2 * net11Gen3 := by
  ext i; revert i; decide
private lemma net11Gen4_mul_2 : net11Gen4 * net11Gen2 = net11Gen3 * net11Gen4 := by
  ext i; revert i; decide
private lemma net11Gen4_mul_3 : net11Gen4 * net11Gen3 = net11Gen2 * net11Gen4 := by
  ext i; revert i; decide

/-- Enumeration of all 16 automorphisms of `net11`: index `0` is the identity and indices
`1` through `15` are the 15 nontrivial automorphisms ordered as in the source table. -/
def net11Pi (k : Fin 16) : net11 ≃g net11 :=
  match k.val with
  | 0 => 1
  | 1 => net11Gen1
  | 2 => net11Gen2
  | 3 => net11Gen3
  | 4 => net11Gen4
  | 5 => net11Gen3 * net11Gen4
  | 6 => net11Gen2 * net11Gen3
  | 7 => net11Gen2 * net11Gen4
  | 8 => net11Gen2 * net11Gen3 * net11Gen4
  | 9 => net11Gen1 * net11Gen3
  | 10 => net11Gen1 * net11Gen4
  | 11 => net11Gen1 * net11Gen3 * net11Gen4
  | 12 => net11Gen1 * net11Gen2
  | 13 => net11Gen1 * net11Gen2 * net11Gen3
  | 14 => net11Gen1 * net11Gen2 * net11Gen4
  | _ => net11Gen1 * net11Gen2 * net11Gen3 * net11Gen4

/-- Vector of `0`-indexed vertex-image tuples for the 16 automorphisms of `net11`. -/
def net11PiTable : Vector (List (Fin 11)) 16 :=
  #v[
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10],
    [0, 1, 2, 8, 4, 5, 6, 7, 3, 9, 10], [0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10],
    [0, 1, 2, 6, 5, 4, 3, 8, 7, 10, 9], [0, 1, 2, 7, 5, 4, 3, 8, 6, 10, 9],
    [0, 1, 2, 8, 4, 5, 7, 6, 3, 9, 10], [0, 1, 2, 6, 5, 4, 8, 3, 7, 10, 9],
    [0, 1, 2, 7, 5, 4, 8, 3, 6, 10, 9], [0, 2, 1, 3, 4, 5, 7, 6, 8, 9, 10],
    [0, 2, 1, 6, 5, 4, 3, 8, 7, 10, 9], [0, 2, 1, 7, 5, 4, 3, 8, 6, 10, 9],
    [0, 2, 1, 8, 4, 5, 6, 7, 3, 9, 10], [0, 2, 1, 8, 4, 5, 7, 6, 3, 9, 10],
    [0, 2, 1, 6, 5, 4, 8, 3, 7, 10, 9], [0, 2, 1, 7, 5, 4, 8, 3, 6, 10, 9]
  ]

/-- Explicit `0`-indexed vertex-image tuple of the `k`-th automorphism of `net11`. -/
def net11PiTuple (k : Fin 16) : List (Fin 11) := net11PiTable[k]

/-- Definitional unfolding of `net11PiTuple`. -/
theorem net11PiTuple_def (k : Fin 16) : net11PiTuple k = net11PiTable[k] := rfl

/-- Every listed automorphism `net11Pi k` evaluates on `0..10` to `net11PiTuple k`. -/
theorem net11Pi_tuple_eq (k : Fin 16) :
    List.ofFn (fun i : Fin 11 ↦ net11Pi k i) = net11PiTuple k := by
  fin_cases k <;> decide

/-- Every listed automorphism `net11Pi k` lies in the subgroup generated by the four
generators `net11Gen1`, `net11Gen2`, `net11Gen3`, and `net11Gen4`. -/
theorem net11Pi_mem_closure (k : Fin 16) :
    net11Pi k ∈ Subgroup.closure {net11Gen1, net11Gen2, net11Gen3, net11Gen4} := by
  have hmem : ∀ g ∈ ({net11Gen1, net11Gen2, net11Gen3, net11Gen4} : Set (net11 ≃g net11)),
      g ∈ Subgroup.closure {net11Gen1, net11Gen2, net11Gen3, net11Gen4} :=
    fun _ hg ↦ Subgroup.subset_closure hg
  have h1 := hmem net11Gen1 (by simp)
  have h2 := hmem net11Gen2 (by simp)
  have h3 := hmem net11Gen3 (by simp)
  have h4 := hmem net11Gen4 (by simp)
  fin_cases k <;> simp only [net11Pi]
  · exact Subgroup.one_mem _
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact Subgroup.mul_mem _ h3 h4
  · exact Subgroup.mul_mem _ h2 h3
  · exact Subgroup.mul_mem _ h2 h4
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h2 h3) h4
  · exact Subgroup.mul_mem _ h1 h3
  · exact Subgroup.mul_mem _ h1 h4
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h3) h4
  · exact Subgroup.mul_mem _ h1 h2
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) h3
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) h4
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ h1 h2) h3) h4

private lemma net11PiTuple_injective :
    ∀ j k : Fin 16, net11PiTuple j = net11PiTuple k → j = k := by decide

/-- The 16 enumerated automorphisms `net11Pi` are pairwise distinct. -/
theorem net11Pi_injective : Function.Injective net11Pi := fun j k hjk ↦
  net11PiTuple_injective j k <| by rw [← net11Pi_tuple_eq j, ← net11Pi_tuple_eq k, hjk]

end SymmetryGenerators

/-! ### 3. Automorphism Classification and Subgroup Generation -/

section AutomorphismClassification

private lemma deg_eq_6_imp : ∀ x : Fin 11, net11.degree x = 6 → x = 0 := by decide
private lemma deg_eq_4_imp : ∀ x : Fin 11, net11.degree x = 4 → x = 4 ∨ x = 5 := by decide
private lemma deg_eq_2_adj_deg_eq_2 :
    ∀ x y : Fin 11, net11.Adj x y → net11.degree x = 2 → net11.degree y = 2 →
      x = 1 ∨ x = 2 := by decide
private lemma adj4_deg2_imp :
    ∀ x : Fin 11, net11.Adj 4 x → net11.degree x = 2 → x = 3 ∨ x = 8 := by decide
private lemma adj5_deg2_imp :
    ∀ x : Fin 11, net11.Adj 5 x → net11.degree x = 2 → x = 6 ∨ x = 7 := by decide
private lemma adj1_deg2_imp :
    ∀ x : Fin 11, net11.Adj 1 x → net11.degree x = 2 → x = 2 := by decide
private lemma adj5_deg1_imp :
    ∀ x : Fin 11, net11.Adj 5 x → net11.degree x = 1 → x = 9 := by decide
private lemma adj4_deg1_imp :
    ∀ x : Fin 11, net11.Adj 4 x → net11.degree x = 1 → x = 10 := by decide

private lemma aut_fix_zero (φ : net11 ≃g net11) : φ 0 = 0 :=
  deg_eq_6_imp (φ 0) (by simpa [φ.degree_eq 0] using (by decide : net11.degree 0 = 6))

private lemma aut_map_four (φ : net11 ≃g net11) : φ 4 = 4 ∨ φ 4 = 5 :=
  deg_eq_4_imp (φ 4) (by simpa [φ.degree_eq 4] using (by decide : net11.degree 4 = 4))

private lemma aut_map_one (φ : net11 ≃g net11) : φ 1 = 1 ∨ φ 1 = 2 := by
  have hadj : net11.Adj (φ 1) (φ 2) := φ.map_adj_iff.mpr (by decide)
  have hd1 : net11.degree (φ 1) = 2 := by
    simpa [φ.degree_eq 1] using (by decide : net11.degree 1 = 2)
  have hd2 : net11.degree (φ 2) = 2 := by
    simpa [φ.degree_eq 2] using (by decide : net11.degree 2 = 2)
  exact deg_eq_2_adj_deg_eq_2 (φ 1) (φ 2) hadj hd1 hd2

private lemma aut_eq_one_of_fixes (ψ : net11 ≃g net11)
    (h1 : ψ 1 = 1) (h3 : ψ 3 = 3) (h4 : ψ 4 = 4) (h6 : ψ 6 = 6) : ψ = 1 := by
  have h0 : ψ 0 = 0 := aut_fix_zero ψ
  have h2 : ψ 2 = 2 := adj1_deg2_imp (ψ 2) (h1 ▸ ψ.map_adj_iff.mpr (by decide))
    (by simpa [ψ.degree_eq 2] using (by decide : net11.degree 2 = 2))
  have h5 : ψ 5 = 5 := by
    have hd5 := deg_eq_4_imp (ψ 5)
      (by simpa [ψ.degree_eq 5] using (by decide : net11.degree 5 = 4))
    exact hd5.resolve_left fun heq ↦ absurd (ψ.injective (heq.trans h4.symm)) (by decide)
  have h7 : ψ 7 = 7 :=
    (adj5_deg2_imp (ψ 7) (h5 ▸ ψ.map_adj_iff.mpr (by decide))
      (by simpa [ψ.degree_eq 7] using (by decide : net11.degree 7 = 2))).resolve_left fun heq ↦
      absurd (ψ.injective (heq.trans h6.symm)) (by decide)
  have h8 : ψ 8 = 8 :=
    (adj4_deg2_imp (ψ 8) (h4 ▸ ψ.map_adj_iff.mpr (by decide))
      (by simpa [ψ.degree_eq 8] using (by decide : net11.degree 8 = 2))).resolve_left fun heq ↦
      absurd (ψ.injective (heq.trans h3.symm)) (by decide)
  have h9 : ψ 9 = 9 := adj5_deg1_imp (ψ 9) (h5 ▸ ψ.map_adj_iff.mpr (by decide))
    (by simpa [ψ.degree_eq 9] using (by decide : net11.degree 9 = 1))
  have h10 : ψ 10 = 10 := adj4_deg1_imp (ψ 10) (h4 ▸ ψ.map_adj_iff.mpr (by decide))
    (by simpa [ψ.degree_eq 10] using (by decide : net11.degree 10 = 1))
  ext v
  fin_cases v <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private lemma apply_ite_gen_fix {g ψ : net11 ≃g net11} {v : Fin 11} (b : Bool)
    (hg : g v = v) (hψ : ψ v = v) : ((if b then g else 1) * ψ) v = v := by
  cases b <;> simp [hg, hψ]

private lemma apply_ite_gen_swap {g ψ : net11 ≃g net11} {v a b : Fin 11}
    (hg : g b = a) (hab : a ≠ b) (hψ : ψ v = a ∨ ψ v = b) :
    ((if decide (ψ v = b) then g else 1) * ψ) v = a := by
  rcases hψ with h | h <;> by_cases hb : ψ v = b <;> simp [hb, h, hg, hab]

private lemma aut_decomp_gens (φ : net11 ≃g net11) :
    ∃ (b4 b1 b2 b3 : Bool),
      φ = (if b4 then net11Gen4 else 1) *
            ((if b1 then net11Gen1 else 1) *
              ((if b2 then net11Gen2 else 1) * (if b3 then net11Gen3 else 1))) := by
  let b4 : Bool := decide (φ 4 = 5)
  let c4 : net11 ≃g net11 := if b4 then net11Gen4 else 1
  let ψ1 : net11 ≃g net11 := c4 * φ
  have hψ1_4 : ψ1 4 = 4 := apply_ite_gen_swap (by decide) (by decide) (aut_map_four φ)
  let b1 : Bool := decide (ψ1 1 = 2)
  let c1 : net11 ≃g net11 := if b1 then net11Gen1 else 1
  let ψ2 : net11 ≃g net11 := c1 * ψ1
  have hψ2_1 : ψ2 1 = 1 := apply_ite_gen_swap (by decide) (by decide) (aut_map_one ψ1)
  have hψ2_4 : ψ2 4 = 4 := apply_ite_gen_fix b1 (by decide) hψ1_4
  have hψ2_3 : ψ2 3 = 3 ∨ ψ2 3 = 8 :=
    adj4_deg2_imp (ψ2 3) (hψ2_4 ▸ ψ2.map_adj_iff.mpr (by decide))
      (by simpa [ψ2.degree_eq 3] using (by decide : net11.degree 3 = 2))
  let b2 : Bool := decide (ψ2 3 = 8)
  let c2 : net11 ≃g net11 := if b2 then net11Gen2 else 1
  let ψ3 : net11 ≃g net11 := c2 * ψ2
  have hψ3_1 : ψ3 1 = 1 := apply_ite_gen_fix b2 (by decide) hψ2_1
  have hψ3_4 : ψ3 4 = 4 := apply_ite_gen_fix b2 (by decide) hψ2_4
  have hψ3_3 : ψ3 3 = 3 := apply_ite_gen_swap (by decide) (by decide) hψ2_3
  have hψ3_5 : ψ3 5 = 5 := by
    have hd5 := deg_eq_4_imp (ψ3 5)
      (by simpa [ψ3.degree_eq 5] using (by decide : net11.degree 5 = 4))
    exact hd5.resolve_left fun heq ↦ absurd (ψ3.injective (heq.trans hψ3_4.symm)) (by decide)
  have hψ3_6 : ψ3 6 = 6 ∨ ψ3 6 = 7 :=
    adj5_deg2_imp (ψ3 6) (hψ3_5 ▸ ψ3.map_adj_iff.mpr (by decide))
      (by simpa [ψ3.degree_eq 6] using (by decide : net11.degree 6 = 2))
  let b3 : Bool := decide (ψ3 6 = 7)
  let c3 : net11 ≃g net11 := if b3 then net11Gen3 else 1
  let ψ4 : net11 ≃g net11 := c3 * ψ3
  have hψ4_1 : ψ4 1 = 1 := apply_ite_gen_fix b3 (by decide) hψ3_1
  have hψ4_3 : ψ4 3 = 3 := apply_ite_gen_fix b3 (by decide) hψ3_3
  have hψ4_4 : ψ4 4 = 4 := apply_ite_gen_fix b3 (by decide) hψ3_4
  have hψ4_6 : ψ4 6 = 6 := apply_ite_gen_swap (by decide) (by decide) hψ3_6
  have hψ4_id : ψ4 = 1 := aut_eq_one_of_fixes ψ4 hψ4_1 hψ4_3 hψ4_4 hψ4_6
  have hc1_sq : c1 * c1 = 1 := by dsimp [c1]; split_ifs <;> simp [net11Gen1_sq]
  have hc2_sq : c2 * c2 = 1 := by dsimp [c2]; split_ifs <;> simp [net11Gen2_sq]
  have hc3_sq : c3 * c3 = 1 := by dsimp [c3]; split_ifs <;> simp [net11Gen3_sq]
  have hc4_sq : c4 * c4 = 1 := by dsimp [c4]; split_ifs <;> simp [net11Gen4_sq]
  refine ⟨b4, b1, b2, b3, ?_⟩
  calc φ = c4 * (c4 * φ) := by rw [← mul_assoc, hc4_sq, one_mul]
    _ = c4 * (c1 * (c1 * ψ1)) := by rw [← mul_assoc c1 c1 ψ1, hc1_sq, one_mul]
    _ = c4 * (c1 * (c2 * (c2 * ψ2))) := by rw [← mul_assoc c2 c2 ψ2, hc2_sq, one_mul]
    _ = c4 * (c1 * (c2 * (c3 * (c3 * ψ3)))) := by rw [← mul_assoc c3 c3 ψ3, hc3_sq, one_mul]
    _ = c4 * (c1 * (c2 * c3)) := by
      change c4 * (c1 * (c2 * (c3 * ψ4))) = _
      rw [hψ4_id, mul_one]

/-- Every graph automorphism of `net11` appears in the 16-element enumeration `net11Pi`. -/
theorem net11_aut_exists_pi (φ : net11 ≃g net11) : ∃ k : Fin 16, φ = net11Pi k := by
  obtain ⟨b4, b1, b2, b3, hφ⟩ := aut_decomp_gens φ
  rw [hφ]
  cases b4 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one]
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨12, rfl⟩
  · exact ⟨13, (mul_assoc _ _ _).symm⟩
  · exact ⟨4, rfl⟩
  · exact ⟨7, net11Gen4_mul_3⟩
  · exact ⟨5, net11Gen4_mul_2⟩
  · refine ⟨8, ?_⟩
    rw [← mul_assoc, net11Gen4_mul_2, mul_assoc, net11Gen4_mul_3, ← mul_assoc, net11Gen2_comm_3]
    rfl
  · exact ⟨10, net11Gen1_comm_4⟩
  · refine ⟨14, ?_⟩
    rw [← mul_assoc, net11Gen1_comm_4, mul_assoc, net11Gen4_mul_3, ← mul_assoc]
    rfl
  · refine ⟨11, ?_⟩
    rw [← mul_assoc, net11Gen1_comm_4, mul_assoc, net11Gen4_mul_2, ← mul_assoc]
    rfl
  · refine ⟨15, ?_⟩
    rw [← mul_assoc, net11Gen1_comm_4, mul_assoc, ← mul_assoc net11Gen4, net11Gen4_mul_2,
      mul_assoc, net11Gen4_mul_3, ← mul_assoc net11Gen3, net11Gen2_comm_3]
    simp only [net11Pi, mul_assoc]

/-- Bijection between `Fin 16` and the automorphism group `net11 ≃g net11`. -/
noncomputable def net11AutEquiv : Fin 16 ≃ (net11 ≃g net11) :=
  Equiv.ofBijective net11Pi
    ⟨net11Pi_injective, fun φ ↦ let ⟨k, hk⟩ := net11_aut_exists_pi φ; ⟨k, hk.symm⟩⟩

/-- Canonical finiteness instance for `net11 ≃g net11` via vertex-function embeddings. -/
noncomputable scoped instance instFintypeNet11Aut : Fintype (net11 ≃g net11) :=
  FunLike.fintype (net11 ≃g net11)

/-- The automorphism group of `net11` has order exactly `16`. -/
theorem net11_aut_card : Fintype.card (net11 ≃g net11) = 16 :=
  (Fintype.card_congr net11AutEquiv).symm.trans (Fintype.card_fin 16)

/-- The four symmetry generators `net11Gen1`, `net11Gen2`, `net11Gen3`, and `net11Gen4` generate
the entire automorphism group `net11 ≃g net11`. -/
theorem net11_aut_closure_eq_top :
    Subgroup.closure {net11Gen1, net11Gen2, net11Gen3, net11Gen4} = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  obtain ⟨k, rfl⟩ := net11_aut_exists_pi φ
  exact net11Pi_mem_closure k

end AutomorphismClassification

/-! ### 4. Orbit Classification -/

section OrbitClassification

/-- Orbit index for vertices of `net11`: `0` (`{0}`), `1` (`{1, 2}`), `2` (`{3, 6, 7, 8}`),
`3` (`{4, 5}`), and `4` (`{9, 10}`). -/
def net11Cluster (u : Fin 11) : Fin 5 :=
  #v[0, 1, 1, 2, 3, 3, 2, 2, 2, 4, 4][u]

/-- Definitional unfolding of `net11Cluster`. -/
theorem net11Cluster_def (u : Fin 11) :
    net11Cluster u = #v[0, 1, 1, 2, 3, 3, 2, 2, 2, 4, 4][u] :=
  rfl

private lemma net11Pi_cluster (k : Fin 16) (u : Fin 11) :
    net11Cluster (net11Pi k u) = net11Cluster u := by
  revert k u
  decide

private lemma exists_net11Pi_of_cluster :
    ∀ u v : Fin 11, net11Cluster u = net11Cluster v → ∃ k : Fin 16, net11Pi k u = v := by
  decide

/-- Two vertices of `net11` lie in the same automorphism orbit if and only if they have the same
`net11Cluster` index. -/
theorem net11_sameOrbit_iff_cluster (u v : Fin 11) :
    sameOrbit net11 u v ↔ net11Cluster u = net11Cluster v := by
  rw [sameOrbit_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨k, rfl⟩ := net11_aut_exists_pi φ
    exact (net11Pi_cluster k u).symm
  · intro hc
    obtain ⟨k, hk⟩ := exists_net11Pi_of_cluster u v hc
    exact ⟨net11Pi k, hk⟩

private lemma net11Cluster_eq_iff :
    ∀ u v : Fin 11,
      net11Cluster u = net11Cluster v ↔
        (u = 0 ∧ v = 0) ∨
          (u ∈ ({1, 2} : Finset (Fin 11)) ∧ v ∈ ({1, 2} : Finset (Fin 11))) ∨
          (u ∈ ({3, 6, 7, 8} : Finset (Fin 11)) ∧ v ∈ ({3, 6, 7, 8} : Finset (Fin 11))) ∨
          (u ∈ ({4, 5} : Finset (Fin 11)) ∧ v ∈ ({4, 5} : Finset (Fin 11))) ∨
          (u ∈ ({9, 10} : Finset (Fin 11)) ∧ v ∈ ({9, 10} : Finset (Fin 11))) := by
  decide

/-- Exact characterization of the five automorphism orbits of `net11`: `{0}`, `{1, 2}`,
`{3, 6, 7, 8}`, `{4, 5}`, and `{9, 10}`. -/
theorem net11_sameOrbit_iff (u v : Fin 11) :
    sameOrbit net11 u v ↔
      (u = 0 ∧ v = 0) ∨
        (u ∈ ({1, 2} : Finset (Fin 11)) ∧ v ∈ ({1, 2} : Finset (Fin 11))) ∨
        (u ∈ ({3, 6, 7, 8} : Finset (Fin 11)) ∧ v ∈ ({3, 6, 7, 8} : Finset (Fin 11))) ∨
        (u ∈ ({4, 5} : Finset (Fin 11)) ∧ v ∈ ({4, 5} : Finset (Fin 11))) ∨
        (u ∈ ({9, 10} : Finset (Fin 11)) ∧ v ∈ ({9, 10} : Finset (Fin 11))) :=
  (net11_sameOrbit_iff_cluster u v).trans (net11Cluster_eq_iff u v)

end OrbitClassification

/-! ### 5. Exact Algebraic EVC Separation -/

section EVCSeparation

/-- The eigenvector centrality `evc net11` is constant on each of the four nontrivial orbits. -/
theorem net11_evc_orbit_eqs :
    evc net11 2 = evc net11 1 ∧
      evc net11 6 = evc net11 3 ∧
      evc net11 7 = evc net11 3 ∧
      evc net11 8 = evc net11 3 ∧
      evc net11 5 = evc net11 4 ∧
      evc net11 10 = evc net11 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact evc_eq_of_sameOrbit net11_connected ((net11_sameOrbit_iff 2 1).mpr (by decide))
  · exact evc_eq_of_sameOrbit net11_connected ((net11_sameOrbit_iff 6 3).mpr (by decide))
  · exact evc_eq_of_sameOrbit net11_connected ((net11_sameOrbit_iff 7 3).mpr (by decide))
  · exact evc_eq_of_sameOrbit net11_connected ((net11_sameOrbit_iff 8 3).mpr (by decide))
  · exact evc_eq_of_sameOrbit net11_connected ((net11_sameOrbit_iff 5 4).mpr (by decide))
  · exact evc_eq_of_sameOrbit net11_connected ((net11_sameOrbit_iff 10 9).mpr (by decide))

private lemma sum_fin11 (f : Fin 11 → ℝ) :
    ∑ j : Fin 11, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
  norm_num [Fin.succ]
  ring

private lemma net11_adjMatrix_mulVec_row (w : Fin 11 → ℝ) (i : Fin 11) :
    (net11.adjMatrix ℝ *ᵥ w) i =
      ∑ j : Fin 11, (if net11Adj i j = true then (1 : ℝ) else 0) * w j := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, net11_adj_bool_iff]

private lemma dotProduct_pos_of_pos {u v : Fin 11 → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) : 0 < u ⬝ᵥ v :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hu i) (hv i)) Finset.univ_nonempty

/-- Exact 5-equation reduced Perron eigenvalue system satisfied by the orbit values of `evc net11`.
-/
theorem net11_evc_equations :
    (evc net11 0 + evc net11 1 = net11.adjSpectralRadius * evc net11 1) ∧
      (evc net11 4 = net11.adjSpectralRadius * evc net11 9) ∧
      (evc net11 0 + evc net11 4 = net11.adjSpectralRadius * evc net11 3) ∧
      (2 * evc net11 3 + evc net11 4 + evc net11 9 =
        net11.adjSpectralRadius * evc net11 4) ∧
      (2 * evc net11 1 + 4 * evc net11 3 = net11.adjSpectralRadius * evc net11 0) := by
  obtain ⟨h2, h6, h7, h8, h5, h10⟩ := net11_evc_orbit_eqs
  have heig := adjMatrix_mulVec_evc net11_connected
  have hrow (i : Fin 11) :
      (net11.adjMatrix ℝ *ᵥ evc net11) i = net11.adjSpectralRadius * evc net11 i := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun heig i
  have hrow0 := hrow 0
  have hrow1 := hrow 1
  have hrow3 := hrow 3
  have hrow4 := hrow 4
  have hrow9 := hrow 9
  rw [net11_adjMatrix_mulVec_row, sum_fin11] at hrow0 hrow1 hrow3 hrow4 hrow9
  have hmask :
      (∀ j : Fin 11, net11Adj 0 j = true ↔ j ∈ ({1, 2, 3, 6, 7, 8} : Finset (Fin 11))) ∧
      (∀ j : Fin 11, net11Adj 1 j = true ↔ j ∈ ({0, 2} : Finset (Fin 11))) ∧
      (∀ j : Fin 11, net11Adj 3 j = true ↔ j ∈ ({0, 4} : Finset (Fin 11))) ∧
      (∀ j : Fin 11, net11Adj 4 j = true ↔ j ∈ ({3, 5, 8, 10} : Finset (Fin 11))) ∧
      (∀ j : Fin 11, net11Adj 9 j = true ↔ j = 5) := by
    decide
  simp only [hmask.1, hmask.2.1, hmask.2.2.1, hmask.2.2.2.1, hmask.2.2.2.2,
    Finset.mem_insert, Finset.mem_singleton, Fin.isValue] at hrow0 hrow1 hrow3 hrow4 hrow9
  norm_num at hrow0 hrow1 hrow3 hrow4 hrow9
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Strict lower bound `3 < net11.adjSpectralRadius` certified by a sub-eigenvector. -/
theorem net11_spectralRadius_gt_three : (3 : ℝ) < net11.adjSpectralRadius := by
  let v : Fin 11 → ℝ := ![10, 5, 5, 5, 6, 6, 5, 5, 5, 2, 2]
  have hv_pos : ∀ i : Fin 11, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hv_sub : ∀ i : Fin 11, 3 * v i ≤ (net11.adjMatrix ℝ *ᵥ v) i := fun i ↦ by
    rw [net11_adjMatrix_mulVec_row, sum_fin11]
    fin_cases i <;> simp only [Fin.isValue] <;> norm_num [v, net11Adj, net11Mask]
  have hv_strict : 3 * v 3 < (net11.adjMatrix ℝ *ᵥ v) 3 := by
    rw [net11_adjMatrix_mulVec_row, sum_fin11]
    norm_num [v, net11Adj, net11Mask]
  have hevc_pos : ∀ i : Fin 11, 0 < evc net11 i := evc_pos net11_connected
  have hdot_pos : 0 < v ⬝ᵥ evc net11 := dotProduct_pos_of_pos hv_pos hevc_pos
  have hdot_lt : 3 * (v ⬝ᵥ evc net11) < (net11.adjMatrix ℝ *ᵥ v) ⬝ᵥ evc net11 := by
    simp only [dotProduct, Finset.mul_sum]
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin 11)),
        3 * (v i * evc net11 i) ≤ (net11.adjMatrix ℝ *ᵥ v) i * evc net11 i := fun i _ ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hv_sub i) (hevc_pos i).le
    have hlt : 3 * (v 3 * evc net11 3) < (net11.adjMatrix ℝ *ᵥ v) 3 * evc net11 3 := by
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right hv_strict (hevc_pos 3)
    exact Finset.sum_lt_sum hle ⟨3, Finset.mem_univ 3, hlt⟩
  have hsym : (net11.adjMatrix ℝ *ᵥ v) ⬝ᵥ evc net11 =
      net11.adjSpectralRadius * (v ⬝ᵥ evc net11) := by
    rw [dotProduct_comm, (net11.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
      adjMatrix_mulVec_evc net11_connected, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  rw [hsym] at hdot_lt
  exact lt_of_mul_lt_mul_right hdot_lt hdot_pos.le

/-- Strict upper bound `net11.adjSpectralRadius < 31 / 10` certified by a super-eigenvector. -/
theorem net11_spectralRadius_lt_31_div_10 : net11.adjSpectralRadius < 31 / 10 := by
  let w : Fin 11 → ℝ := ![545, 265, 265, 285, 329, 329, 285, 285, 285, 108, 108]
  have hw_pos : ∀ i : Fin 11, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sup : ∀ i : Fin 11, 10 * (net11.adjMatrix ℝ *ᵥ w) i < 31 * w i := fun i ↦ by
    rw [net11_adjMatrix_mulVec_row, sum_fin11]
    fin_cases i <;> simp only [Fin.isValue] <;> norm_num [w, net11Adj, net11Mask]
  have hevc_pos : ∀ i : Fin 11, 0 < evc net11 i := evc_pos net11_connected
  have hdot_pos : 0 < w ⬝ᵥ evc net11 := dotProduct_pos_of_pos hw_pos hevc_pos
  have hdot_lt : 10 * ((net11.adjMatrix ℝ *ᵥ w) ⬝ᵥ evc net11) < 31 * (w ⬝ᵥ evc net11) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (hw_sup i) (hevc_pos i)
  have hsym : (net11.adjMatrix ℝ *ᵥ w) ⬝ᵥ evc net11 =
      net11.adjSpectralRadius * (w ⬝ᵥ evc net11) := by
    rw [dotProduct_comm, (net11.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
      adjMatrix_mulVec_evc net11_connected, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  rw [hsym, ← mul_assoc] at hdot_lt
  have h10 : 10 * net11.adjSpectralRadius < 31 := lt_of_mul_lt_mul_right hdot_lt hdot_pos.le
  linarith

/-- Strict total ordering of eigenvector centrality values across the five orbits of `net11`:
`evc 9 < evc 1 < evc 3 < evc 4 < evc 0`. -/
theorem net11_evc_strict_order :
    evc net11 9 < evc net11 1 ∧
      evc net11 1 < evc net11 3 ∧
      evc net11 3 < evc net11 4 ∧
      evc net11 4 < evc net11 0 := by
  obtain ⟨heq1, heq9, heq3, heq4, -⟩ := net11_evc_equations
  have hlam_lo : 3 < net11.adjSpectralRadius := net11_spectralRadius_gt_three
  have hlam_hi : net11.adjSpectralRadius < 31 / 10 := net11_spectralRadius_lt_31_div_10
  have hx4 : 0 < evc net11 4 := evc_pos net11_connected 4
  set lam := net11.adjSpectralRadius
  set x0 := evc net11 0
  set x1 := evc net11 1
  set x3 := evc net11 3
  set x4 := evc net11 4
  set x9 := evc net11 9
  have hpoly1 : (3 * lam + 1 - lam ^ 2) * x4 > 0 := by
    have hpoly : 0 < 3 * lam + 1 - lam ^ 2 := by nlinarith
    exact mul_pos hpoly hx4
  have h2x0 : 2 * x0 = (lam ^ 2 - lam - 3) * x4 := by nlinarith
  have hx4_lt_x0 : x4 < x0 := by
    have hcoef : 2 < lam ^ 2 - lam - 3 := by nlinarith
    nlinarith
  have hx3_lt_x4 : x3 < x4 := by
    have hdiff : 2 * lam * (x4 - x3) = (3 * lam + 1 - lam ^ 2) * x4 := by nlinarith
    have hpos : 0 < 2 * lam * (x4 - x3) := hdiff ▸ hpoly1
    nlinarith
  have hx1_lt_x3 : x1 < x3 := by
    have hdiff : 2 * lam * (lam - 1) * (x3 - x1) = (3 * lam + 1 - lam ^ 2) * x4 := by
      nlinarith
    have hpos : 0 < 2 * lam * (lam - 1) * (x3 - x1) := hdiff ▸ hpoly1
    have hfac : 0 < 2 * lam * (lam - 1) := by nlinarith
    nlinarith
  have hx9_lt_x1 : x9 < x1 := by
    have hdiff : 2 * lam * (lam - 1) * (x1 - x9) =
        ((lam - 3) * (lam + 1) ^ 2 + 5) * x4 := by
      nlinarith
    have hcubic : 0 < (lam - 3) * (lam + 1) ^ 2 + 5 := by nlinarith [sq_nonneg (lam + 1)]
    have hpos : 0 < 2 * lam * (lam - 1) * (x1 - x9) := hdiff ▸ mul_pos hcubic hx4
    have hfac : 0 < 2 * lam * (lam - 1) := by nlinarith
    nlinarith
  exact ⟨hx9_lt_x1, hx1_lt_x3, hx3_lt_x4, hx4_lt_x0⟩

private lemma net11_evc_eq_rep (u : Fin 11) :
    (net11Cluster u = 0 ∧ evc net11 u = evc net11 0) ∨
    (net11Cluster u = 1 ∧ evc net11 u = evc net11 1) ∨
    (net11Cluster u = 2 ∧ evc net11 u = evc net11 3) ∨
    (net11Cluster u = 3 ∧ evc net11 u = evc net11 4) ∨
    (net11Cluster u = 4 ∧ evc net11 u = evc net11 9) := by
  obtain ⟨h2, h6, h7, h8, h5, h10⟩ := net11_evc_orbit_eqs
  fin_cases u
  · exact Or.inl ⟨by decide, rfl⟩
  · exact Or.inr <| Or.inl ⟨by decide, rfl⟩
  · exact Or.inr <| Or.inl ⟨by decide, h2⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨by decide, rfl⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by decide, rfl⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by decide, h5⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨by decide, h6⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨by decide, h7⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨by decide, h8⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨by decide, rfl⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨by decide, h10⟩

/-- Eigenvector centrality identifies the automorphism orbits of `net11` completely: two vertices
have equal `evc net11` values if and only if they lie in the same automorphism orbit. -/
theorem net11_evc_eq_iff_sameOrbit :
    ∀ u v : Fin 11, evc net11 u = evc net11 v ↔ sameOrbit net11 u v := by
  rw [evc_eq_iff_sameOrbit_iff net11_connected]
  obtain ⟨h91, h13, h34, h40⟩ := net11_evc_strict_order
  intro u v huv
  rw [net11_sameOrbit_iff_cluster]
  rcases net11_evc_eq_rep u with
    ⟨hcu, heu⟩ | ⟨hcu, heu⟩ | ⟨hcu, heu⟩ | ⟨hcu, heu⟩ | ⟨hcu, heu⟩ <;>
    rcases net11_evc_eq_rep v with
      ⟨hcv, hev⟩ | ⟨hcv, hev⟩ | ⟨hcv, hev⟩ | ⟨hcv, hev⟩ | ⟨hcv, hev⟩ <;>
    rw [hcu, hcv]
  all_goals linarith

end EVCSeparation

end Papers.arxiv_2102_06957
