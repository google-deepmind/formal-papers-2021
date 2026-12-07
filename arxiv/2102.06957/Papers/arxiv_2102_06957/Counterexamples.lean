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

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to the Eigenvector Centrality Converse Claim

Formalizes two finite connected simple graphs refuting the claim that equal eigenvector centrality
(`evc`) implies membership in the same automorphism orbit (`sameOrbit`):

1. **A 6-vertex non-regular graph (`counterGraph6`)**: vertices `0`, `1`, and `2` share the exact
   EVC value proportional to `1 + √3`, yet vertex `0` has degree `4` and vertex `1` has degree `3`,
   so `¬ sameOrbit counterGraph6 0 1`. Moreover, the transposition matrix `P` swapping `0` and `1`
   fixes `evc counterGraph6` (`P *ᵥ evc counterGraph6 = evc counterGraph6`) and fails to commute
   with `counterGraph6.adjMatrix ℝ`, yet `P *ᵥ evc counterGraph6` remains a Perron eigenvector;
   furthermore, the EVC level-set partition is not equitable.
2. **An 8-vertex 3-regular graph (`counterGraph8`)**: connected and `3`-regular, so `evc` is
   constant across all `8` vertices, while vertex `0` belongs to two triangles (neighbor-edge count
   `4`) and vertex `2` belongs to one triangle (neighbor-edge count `2`), so
   `¬ sameOrbit counterGraph8 0 2`.

## Main declarations

* **6-vertex counterexample**: `counterGraph6Edges`, `counterGraph6Mask`, `counterGraph6Adj`,
  `counterGraph6`, `counterGraph6_def`, `counterGraph6_adj_iff`, `counterGraph6_adj_bool_iff`,
  `instDecidableRelCounterGraph6Adj`, `counterGraph6_edgeFinset_eq`,
  `counterGraph6_edgeFinset_card`, `counterGraph6_connected`, `counterGraph6_not_regular`,
  `counterGraph6_not_sameOrbit_0_1`, `counterVec6`, `counterVec6_def`, `counterVec6_pos`,
  `counterGraph6_adjMatrix_mulVec_counterVec6`, `counterGraph6_spectralRadius`,
  `counterGraph6_evc_0_eq_1`, `counterGraph6_evc_0_eq_2`, `counterGraph6_evc_4_ne_0`,
  `counterGraph6_evc_4_ne_3`, `counterGraph6_evc_4_eq_5`, `converse_evc_to_sameOrbit_false`,
  `counterGraph6_swap01_fixes_evc`, `counterGraph6_swap01_not_comm_adjMatrix`,
  `counterGraph6_swap01_still_eigenvector`, `counterGraph6_evc_partition_not_equitable`.
* **8-vertex regular counterexample**: `counterGraph8Edges`, `counterGraph8Mask`,
  `counterGraph8Adj`, `counterGraph8`, `counterGraph8_def`, `counterGraph8_adj_iff`,
  `counterGraph8_adj_bool_iff`, `instDecidableRelCounterGraph8Adj`,
  `counterGraph8_edgeFinset_eq`, `counterGraph8_edgeFinset_card`, `counterGraph8_connected`,
  `counterGraph8_regular`, `counterGraph8_adjMatrix_mulVec_one`,
  `counterGraph8_spectralRadius`, `counterGraph8_evc_const`, `counterGraph8_not_sameOrbit_0_2`,
  `converse_evc_to_sameOrbit_regular_false`.

## Source correspondence

* `Paper_Cluster.tex`, lines 141–153 and Eq. `(1)` (``), specifically line 151:
  `converse_evc_to_sameOrbit_false`, `counterGraph6_swap01_fixes_evc`,
  `counterGraph6_swap01_not_comm_adjMatrix`, `counterGraph6_swap01_still_eigenvector`,
  `counterGraph6_evc_partition_not_equitable`, `counterGraph8_evc_const`,
  `counterGraph8_not_sameOrbit_0_2`, `converse_evc_to_sameOrbit_regular_false`.

## Formalization Notes

In `Paper_Cluster.tex` (`arXiv:2102.06957v2`), line 151 asserts that components of the eigenvector
centrality corresponding to distinct automorphism orbits must be distinct, arguing that otherwise
an extra permutation matrix `P'` satisfying `P' X = X` and `P' A ≠ A P'` would make `P' X (= X)`
fail to be an eigenvector of `A`. Both the converse claim and this deduction are false for finite
connected simple graphs:

1. Because `P' X = X` already implies `A (P' X) = A X = λ_m X = λ_m (P' X)`, non-commutation
   `P' A ≠ A P'` does not contradict `P' X` being an eigenvector of `A`
   (`counterGraph6_swap01_fixes_evc`, `counterGraph6_swap01_not_comm_adjMatrix`,
   `counterGraph6_swap01_still_eigenvector`).
2. `counterGraph6` (`6` vertices, `7` edges) is a connected non-regular graph with
   `evc counterGraph6 0 = evc counterGraph6 1` and `¬ sameOrbit counterGraph6 0 1`
   (`converse_evc_to_sameOrbit_false`), whose EVC level-set partition is not equitable
   (`counterGraph6_evc_partition_not_equitable`).
3. `counterGraph8` (`8` vertices, `12` edges) is a connected `3`-regular graph whose eigenvector
   centrality is constant on all vertices (`counterGraph8_evc_const`) even though
   `¬ sameOrbit counterGraph8 0 2` (`counterGraph8_not_sameOrbit_0_2`,
   `converse_evc_to_sameOrbit_regular_false`).
-/

@[expose] public section

namespace Papers.arxiv_2102_06957

open Matrix SimpleGraph

/-! ### 1. Six-Vertex Non-Regular Counterexample -/

section CounterGraph6

/-- Edge finset of the 6-vertex non-regular counterexample graph (`0`-indexed). -/
def counterGraph6Edges : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(0, 2), s(0, 4), s(0, 5), s(1, 2), s(1, 3), s(2, 3)}

/-- Definitional unfolding of `counterGraph6Edges`. -/
theorem counterGraph6Edges_def :
    counterGraph6Edges =
      {s(0, 1), s(0, 2), s(0, 4), s(0, 5), s(1, 2), s(1, 3), s(2, 3)} :=
  rfl

/-- Row bitmasks of the adjacency matrix of `counterGraph6`. -/
def counterGraph6Mask (i : Fin 6) : Nat :=
  match i.val with
  | 0 => 54
  | 1 => 13
  | 2 => 11
  | 3 => 6
  | 4 => 1
  | _ => 1

/-- Definitional unfolding of `counterGraph6Mask`. -/
theorem counterGraph6Mask_def (i : Fin 6) :
    counterGraph6Mask i =
      match i.val with
      | 0 => 54
      | 1 => 13
      | 2 => 11
      | 3 => 6
      | 4 => 1
      | _ => 1 :=
  rfl

/-- Decidable Boolean adjacency lookup for `counterGraph6`. -/
def counterGraph6Adj (i j : Fin 6) : Bool :=
  (((counterGraph6Mask i) >>> j.val) &&& 1) == 1

/-- Definitional unfolding of `counterGraph6Adj`. -/
theorem counterGraph6Adj_def (i j : Fin 6) :
    counterGraph6Adj i j = ((((counterGraph6Mask i) >>> j.val) &&& 1) == 1) :=
  rfl

/-- The 6-vertex, 7-edge connected non-regular graph with equal EVC at vertices `0`, `1`, and `2`.
-/
def counterGraph6 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (counterGraph6Edges : Set (Sym2 (Fin 6)))

/-- Definitional unfolding of `counterGraph6`. -/
theorem counterGraph6_def :
    counterGraph6 = SimpleGraph.fromEdgeSet (counterGraph6Edges : Set (Sym2 (Fin 6))) :=
  rfl

/-- Characterization of adjacency in `counterGraph6` via membership in `counterGraph6Edges`. -/
theorem counterGraph6_adj_iff (i j : Fin 6) :
    counterGraph6.Adj i j ↔ s(i, j) ∈ counterGraph6Edges := by
  rw [counterGraph6_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  rintro rfl
  revert h
  fin_cases i <;> decide

private lemma counterGraph6_adj_bool_aux :
    ∀ i j : Fin 6, (s(i, j) ∈ counterGraph6Edges ∧ i ≠ j) ↔ counterGraph6Adj i j = true := by
  decide

/-- Characterization of adjacency in `counterGraph6` via the Boolean lookup `counterGraph6Adj`. -/
theorem counterGraph6_adj_bool_iff (i j : Fin 6) :
    counterGraph6.Adj i j ↔ counterGraph6Adj i j = true :=
  (SimpleGraph.fromEdgeSet_adj _).trans (counterGraph6_adj_bool_aux i j)

/-- Decidable adjacency instance for `counterGraph6`. -/
scoped instance instDecidableRelCounterGraph6Adj : DecidableRel counterGraph6.Adj := fun i j ↦
  decidable_of_iff (counterGraph6Adj i j = true) (counterGraph6_adj_bool_iff i j).symm

/-- The edge finset of `counterGraph6` coincides with `counterGraph6Edges`. -/
theorem counterGraph6_edgeFinset_eq : counterGraph6.edgeFinset = counterGraph6Edges := by
  rw [← Finset.coe_inj, SimpleGraph.coe_edgeFinset, counterGraph6_def,
    SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  rw [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
  have hdiag : ∀ x ∈ counterGraph6Edges, ¬ x.IsDiag := by decide
  exact ⟨And.left, fun h ↦ ⟨h, hdiag e h⟩⟩

/-- The 6-vertex counterexample graph has exactly `7` edges. -/
theorem counterGraph6_edgeFinset_card : counterGraph6.edgeFinset.card = 7 := by
  rw [counterGraph6_edgeFinset_eq]
  decide

private lemma counterGraph6_reachable_zero (u : Fin 6) : counterGraph6.Reachable 0 u := by
  fin_cases u
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (by decide : counterGraph6.Adj 0 1)).trans
      (SimpleGraph.Adj.reachable (by decide : counterGraph6.Adj 1 3))
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)

/-- The 6-vertex counterexample graph `counterGraph6` is connected. -/
theorem counterGraph6_connected : counterGraph6.Connected :=
  ⟨fun u v ↦ (counterGraph6_reachable_zero u).symm.trans (counterGraph6_reachable_zero v)⟩

private lemma counterGraph6_degree_zero : counterGraph6.degree 0 = 4 := by
  decide

private lemma counterGraph6_degree_one : counterGraph6.degree 1 = 3 := by
  decide

/-- `counterGraph6` is not regular: vertex `0` has degree `4` while vertex `1` has degree `3`. -/
theorem counterGraph6_not_regular : ¬ ∃ d, counterGraph6.IsRegularOfDegree d := by
  rintro ⟨d, hd⟩
  have h0 : d = 4 := (hd 0).symm.trans counterGraph6_degree_zero
  have h1 : d = 3 := (hd 1).symm.trans counterGraph6_degree_one
  omega

/-- Vertices `0` and `1` of `counterGraph6` do not lie in the same automorphism orbit because
automorphisms preserve vertex degrees (`deg 0 = 4 ≠ 3 = deg 1`). -/
theorem counterGraph6_not_sameOrbit_0_1 : ¬ sameOrbit counterGraph6 0 1 := by
  intro horb
  obtain ⟨φ, hφ0⟩ := (sameOrbit_iff counterGraph6 0 1).mp horb
  have hdeg : counterGraph6.degree (φ 0) = counterGraph6.degree 0 := by
    rw [← counterGraph6.card_neighborSet_eq_degree, ← counterGraph6.card_neighborSet_eq_degree]
    exact Fintype.card_congr (φ.mapNeighborSet 0).symm
  rw [hφ0, counterGraph6_degree_one, counterGraph6_degree_zero] at hdeg
  omega

/-- Exact positive Perron eigenvector witness for `counterGraph6` corresponding to eigenvalue
`1 + √3`. -/
noncomputable def counterVec6 (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => 1 + Real.sqrt 3
  | 1 => 1 + Real.sqrt 3
  | 2 => 1 + Real.sqrt 3
  | 3 => 2
  | _ => 1

/-- Definitional unfolding of `counterVec6`. -/
theorem counterVec6_def (i : Fin 6) :
    counterVec6 i =
      match i.val with
      | 0 => 1 + Real.sqrt 3
      | 1 => 1 + Real.sqrt 3
      | 2 => 1 + Real.sqrt 3
      | 3 => 2
      | _ => 1 :=
  rfl

/-- Every component of `counterVec6` is strictly positive. -/
theorem counterVec6_pos (i : Fin 6) : 0 < counterVec6 i := by
  have hsqrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  fin_cases i <;> simp only [counterVec6_def] <;> linarith

private lemma counterGraph6_adjMatrix_mulVec_row (w : Fin 6 → ℝ) (i : Fin 6) :
    (counterGraph6.adjMatrix ℝ *ᵥ w) i =
      ∑ j : Fin 6, (if counterGraph6Adj i j = true then (1 : ℝ) else 0) * w j := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, counterGraph6_adj_bool_iff]

/-- `counterVec6` is an eigenvector of `counterGraph6.adjMatrix ℝ` with eigenvalue `1 + √3`. -/
theorem counterGraph6_adjMatrix_mulVec_counterVec6 :
    counterGraph6.adjMatrix ℝ *ᵥ counterVec6 = (1 + Real.sqrt 3) • counterVec6 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i
  rw [counterGraph6_adjMatrix_mulVec_row, Fin.sum_univ_six, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;>
    simp only [Fin.isValue, counterVec6_def, counterGraph6Adj, counterGraph6Mask] <;>
    norm_num <;>
    nlinarith [hsq]

private lemma counterGraph6_evc_spec :
    (∃ c : ℝ, 0 < c ∧ counterVec6 = c • evc counterGraph6) ∧
      1 + Real.sqrt 3 = counterGraph6.adjSpectralRadius :=
  eq_evc_of_pos_mulVec_eq_smul counterGraph6_connected counterVec6_pos
    counterGraph6_adjMatrix_mulVec_counterVec6

/-- The adjacency spectral radius of `counterGraph6` equals `1 + √3`. -/
theorem counterGraph6_spectralRadius : counterGraph6.adjSpectralRadius = 1 + Real.sqrt 3 :=
  counterGraph6_evc_spec.2.symm

private lemma counterGraph6_evc_eq_of_vec_eq {i j : Fin 6}
    (h : counterVec6 i = counterVec6 j) :
    evc counterGraph6 i = evc counterGraph6 j := by
  obtain ⟨c, hc, hvec⟩ := counterGraph6_evc_spec.1
  have hij : c * evc counterGraph6 i = c * evc counterGraph6 j := by
    simpa [hvec, Pi.smul_apply, smul_eq_mul] using h
  exact mul_left_cancel₀ hc.ne' hij

private lemma counterGraph6_evc_ne_of_vec_ne {i j : Fin 6}
    (h : counterVec6 i ≠ counterVec6 j) :
    evc counterGraph6 i ≠ evc counterGraph6 j :=
  fun heq ↦ h (by
    obtain ⟨c, -, hvec⟩ := counterGraph6_evc_spec.1
    simpa [hvec, Pi.smul_apply, smul_eq_mul] using congrArg (c * ·) heq)

/-- In `counterGraph6`, vertices `0` and `1` have identical eigenvector centrality despite lying in
different automorphism orbits. -/
theorem counterGraph6_evc_0_eq_1 : evc counterGraph6 0 = evc counterGraph6 1 :=
  counterGraph6_evc_eq_of_vec_eq (by simp [counterVec6_def])

/-- In `counterGraph6`, vertices `0` and `2` also have identical eigenvector centrality. -/
theorem counterGraph6_evc_0_eq_2 : evc counterGraph6 0 = evc counterGraph6 2 :=
  counterGraph6_evc_eq_of_vec_eq (by simp [counterVec6_def])

/-- In `counterGraph6`, vertices `4` and `0` have distinct eigenvector centralities (`1 ≠ 1 + √3`).
-/
theorem counterGraph6_evc_4_ne_0 : evc counterGraph6 4 ≠ evc counterGraph6 0 := by
  refine counterGraph6_evc_ne_of_vec_ne ?_
  simp only [counterVec6_def, Fin.val_zero]
  norm_num

/-- In `counterGraph6`, vertices `4` and `3` have distinct eigenvector centralities (`1 ≠ 2`). -/
theorem counterGraph6_evc_4_ne_3 : evc counterGraph6 4 ≠ evc counterGraph6 3 := by
  refine counterGraph6_evc_ne_of_vec_ne ?_
  simp only [counterVec6_def]
  norm_num

/-- In `counterGraph6`, vertices `4` and `5` have equal eigenvector centrality. -/
theorem counterGraph6_evc_4_eq_5 : evc counterGraph6 4 = evc counterGraph6 5 :=
  counterGraph6_evc_eq_of_vec_eq (by simp [counterVec6_def])

/-- Counterexample refuting the converse claim: there exists a finite connected simple graph and
two vertices with equal eigenvector centrality that do not lie in the same automorphism orbit. -/
theorem converse_evc_to_sameOrbit_false :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n),
      G.Connected ∧ evc G u = evc G v ∧ ¬ sameOrbit G u v :=
  ⟨6, counterGraph6, 0, 1, counterGraph6_connected, counterGraph6_evc_0_eq_1,
    counterGraph6_not_sameOrbit_0_1⟩

/-- The permutation matrix swapping vertices `0` and `1` leaves `evc counterGraph6` invariant. -/
theorem counterGraph6_swap01_fixes_evc :
    autPermMatrix (Equiv.swap (0 : Fin 6) 1) *ᵥ evc counterGraph6 = evc counterGraph6 := by
  rw [autPermMatrix_mulVec]
  ext i
  fin_cases i
  · simp [Function.comp_apply, Equiv.swap_apply_left, counterGraph6_evc_0_eq_1]
  · simp [Function.comp_apply, Equiv.swap_apply_right, counterGraph6_evc_0_eq_1]
  · simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 6) ≠ 0)
      (by decide : (2 : Fin 6) ≠ 1)]
  · simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 6) ≠ 0)
      (by decide : (3 : Fin 6) ≠ 1)]
  · simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (4 : Fin 6) ≠ 0)
      (by decide : (4 : Fin 6) ≠ 1)]
  · simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (5 : Fin 6) ≠ 0)
      (by decide : (5 : Fin 6) ≠ 1)]

/-- The permutation matrix swapping vertices `0` and `1` does not commute with
`counterGraph6.adjMatrix ℝ`. -/
theorem counterGraph6_swap01_not_comm_adjMatrix :
    autPermMatrix (Equiv.swap (0 : Fin 6) 1) * counterGraph6.adjMatrix ℝ ≠
      counterGraph6.adjMatrix ℝ * autPermMatrix (Equiv.swap (0 : Fin 6) 1) := by
  intro hcomm
  have hentry := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ ↦ M 0 4) hcomm
  have hL : (autPermMatrix (Equiv.swap (0 : Fin 6) 1) * counterGraph6.adjMatrix ℝ) 0 4 = 0 := by
    simp only [Matrix.mul_apply, autPermMatrix_apply, Equiv.swap_apply_left, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, SimpleGraph.adjMatrix_apply]
    simp [show ¬ counterGraph6.Adj 1 4 by decide]
  have hR : (counterGraph6.adjMatrix ℝ * autPermMatrix (Equiv.swap (0 : Fin 6) 1)) 0 4 = 1 := by
    have h4 : ∀ x : Fin 6, Equiv.swap (0 : Fin 6) 1 x = 4 ↔ x = 4 := by decide
    simp only [Matrix.mul_apply, autPermMatrix_apply, h4, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, SimpleGraph.adjMatrix_apply]
    simp [show counterGraph6.Adj 0 4 by decide]
  rw [hL, hR] at hentry
  norm_num at hentry

/-- Even though `P` does not commute with `counterGraph6.adjMatrix ℝ`, `P *ᵥ evc counterGraph6`
remains an eigenvector of `counterGraph6.adjMatrix ℝ` for `counterGraph6.adjSpectralRadius`. -/
theorem counterGraph6_swap01_still_eigenvector :
    counterGraph6.adjMatrix ℝ *ᵥ
        (autPermMatrix (Equiv.swap (0 : Fin 6) 1) *ᵥ evc counterGraph6) =
      counterGraph6.adjSpectralRadius •
        (autPermMatrix (Equiv.swap (0 : Fin 6) 1) *ᵥ evc counterGraph6) := by
  rw [counterGraph6_swap01_fixes_evc]
  exact adjMatrix_mulVec_evc counterGraph6_connected

private lemma counterGraph6_evc_eq_four_iff (j : Fin 6) :
    evc counterGraph6 j = evc counterGraph6 4 ↔ j = 4 ∨ j = 5 := by
  fin_cases j
  · exact ⟨fun h ↦ absurd h.symm counterGraph6_evc_4_ne_0, by simp⟩
  · have h1 : evc counterGraph6 4 ≠ evc counterGraph6 1 := by
      simpa [counterGraph6_evc_0_eq_1] using counterGraph6_evc_4_ne_0
    exact ⟨fun h ↦ absurd h.symm h1, by simp⟩
  · have h2 : evc counterGraph6 4 ≠ evc counterGraph6 2 := by
      simpa [counterGraph6_evc_0_eq_2] using counterGraph6_evc_4_ne_0
    exact ⟨fun h ↦ absurd h.symm h2, by simp⟩
  · exact ⟨fun h ↦ absurd h.symm counterGraph6_evc_4_ne_3, by simp⟩
  · simp
  · simp [counterGraph6_evc_4_eq_5]

/-- The EVC level-set partition of `counterGraph6` is not equitable: vertices `0` and `1` have the
same eigenvector centrality, yet their adjacency row sums over the distinct EVC level set of
vertex `4` are `2` and `0` respectively. -/
theorem counterGraph6_evc_partition_not_equitable :
    evc counterGraph6 0 = evc counterGraph6 1 ∧
      evc counterGraph6 4 ≠ evc counterGraph6 0 ∧
      evc counterGraph6 4 ≠ evc counterGraph6 3 ∧
      (∑ j : Fin 6 with evc counterGraph6 j = evc counterGraph6 4,
        counterGraph6.adjMatrix ℝ 0 j) = 2 ∧
      (∑ j : Fin 6 with evc counterGraph6 j = evc counterGraph6 4,
        counterGraph6.adjMatrix ℝ 1 j) = 0 := by
  classical
  refine ⟨counterGraph6_evc_0_eq_1, counterGraph6_evc_4_ne_0, counterGraph6_evc_4_ne_3, ?_, ?_⟩
  · have hset : (Finset.univ.filter fun j : Fin 6 ↦ evc counterGraph6 j = evc counterGraph6 4) =
        ({4, 5} : Finset (Fin 6)) := by
      ext j
      simp [counterGraph6_evc_eq_four_iff]
    rw [hset, Finset.sum_pair (by decide)]
    simp [SimpleGraph.adjMatrix_apply, show counterGraph6.Adj 0 4 by decide,
      show counterGraph6.Adj 0 5 by decide]
    norm_num
  · have hset : (Finset.univ.filter fun j : Fin 6 ↦ evc counterGraph6 j = evc counterGraph6 4) =
        ({4, 5} : Finset (Fin 6)) := by
      ext j
      simp [counterGraph6_evc_eq_four_iff]
    rw [hset, Finset.sum_pair (by decide)]
    simp [SimpleGraph.adjMatrix_apply, show ¬ counterGraph6.Adj 1 4 by decide,
      show ¬ counterGraph6.Adj 1 5 by decide]

end CounterGraph6

/-! ### 2. Eight-Vertex Regular Non-Vertex-Transitive Counterexample -/

section CounterGraph8

/-- Edge finset of the 8-vertex `3`-regular counterexample graph (`0`-indexed). -/
def counterGraph8Edges : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 4),
   s(3, 5), s(4, 6), s(4, 7), s(5, 6), s(5, 7), s(6, 7)}

/-- Definitional unfolding of `counterGraph8Edges`. -/
theorem counterGraph8Edges_def :
    counterGraph8Edges =
      {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 4),
       s(3, 5), s(4, 6), s(4, 7), s(5, 6), s(5, 7), s(6, 7)} :=
  rfl

/-- Row bitmasks of the adjacency matrix of `counterGraph8`. -/
def counterGraph8Mask (i : Fin 8) : Nat :=
  match i.val with
  | 0 => 14
  | 1 => 13
  | 2 => 19
  | 3 => 35
  | 4 => 196
  | 5 => 200
  | 6 => 176
  | _ => 112

/-- Definitional unfolding of `counterGraph8Mask`. -/
theorem counterGraph8Mask_def (i : Fin 8) :
    counterGraph8Mask i =
      match i.val with
      | 0 => 14
      | 1 => 13
      | 2 => 19
      | 3 => 35
      | 4 => 196
      | 5 => 200
      | 6 => 176
      | _ => 112 :=
  rfl

/-- Decidable Boolean adjacency lookup for `counterGraph8`. -/
def counterGraph8Adj (i j : Fin 8) : Bool :=
  (((counterGraph8Mask i) >>> j.val) &&& 1) == 1

/-- Definitional unfolding of `counterGraph8Adj`. -/
theorem counterGraph8Adj_def (i j : Fin 8) :
    counterGraph8Adj i j = ((((counterGraph8Mask i) >>> j.val) &&& 1) == 1) :=
  rfl

/-- The 8-vertex, 12-edge connected `3`-regular graph that is not vertex-transitive. -/
def counterGraph8 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet (counterGraph8Edges : Set (Sym2 (Fin 8)))

/-- Definitional unfolding of `counterGraph8`. -/
theorem counterGraph8_def :
    counterGraph8 = SimpleGraph.fromEdgeSet (counterGraph8Edges : Set (Sym2 (Fin 8))) :=
  rfl

/-- Characterization of adjacency in `counterGraph8` via membership in `counterGraph8Edges`. -/
theorem counterGraph8_adj_iff (i j : Fin 8) :
    counterGraph8.Adj i j ↔ s(i, j) ∈ counterGraph8Edges := by
  rw [counterGraph8_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  rintro rfl
  revert h
  fin_cases i <;> decide

private lemma counterGraph8_adj_bool_aux :
    ∀ i j : Fin 8, (s(i, j) ∈ counterGraph8Edges ∧ i ≠ j) ↔ counterGraph8Adj i j = true := by
  decide

/-- Characterization of adjacency in `counterGraph8` via the Boolean lookup `counterGraph8Adj`. -/
theorem counterGraph8_adj_bool_iff (i j : Fin 8) :
    counterGraph8.Adj i j ↔ counterGraph8Adj i j = true :=
  (SimpleGraph.fromEdgeSet_adj _).trans (counterGraph8_adj_bool_aux i j)

/-- Decidable adjacency instance for `counterGraph8`. -/
scoped instance instDecidableRelCounterGraph8Adj : DecidableRel counterGraph8.Adj := fun i j ↦
  decidable_of_iff (counterGraph8Adj i j = true) (counterGraph8_adj_bool_iff i j).symm

/-- The edge finset of `counterGraph8` coincides with `counterGraph8Edges`. -/
theorem counterGraph8_edgeFinset_eq : counterGraph8.edgeFinset = counterGraph8Edges := by
  rw [← Finset.coe_inj, SimpleGraph.coe_edgeFinset, counterGraph8_def,
    SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  rw [Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
  have hdiag : ∀ x ∈ counterGraph8Edges, ¬ x.IsDiag := by decide
  exact ⟨And.left, fun h ↦ ⟨h, hdiag e h⟩⟩

/-- The 8-vertex counterexample graph has exactly `12` edges. -/
theorem counterGraph8_edgeFinset_card : counterGraph8.edgeFinset.card = 12 := by
  rw [counterGraph8_edgeFinset_eq]
  decide

private lemma counterGraph8_reachable_zero (u : Fin 8) : counterGraph8.Reachable 0 u := by
  fin_cases u
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (by decide : counterGraph8.Adj 0 2)).trans
      (SimpleGraph.Adj.reachable (by decide : counterGraph8.Adj 2 4))
  · exact (SimpleGraph.Adj.reachable (by decide : counterGraph8.Adj 0 3)).trans
      (SimpleGraph.Adj.reachable (by decide : counterGraph8.Adj 3 5))
  · exact ((SimpleGraph.Adj.reachable (by decide : counterGraph8.Adj 0 2)).trans
      (SimpleGraph.Adj.reachable (by decide : counterGraph8.Adj 2 4))).trans
      (SimpleGraph.Adj.reachable (by decide : counterGraph8.Adj 4 6))
  · exact ((SimpleGraph.Adj.reachable (by decide : counterGraph8.Adj 0 2)).trans
      (SimpleGraph.Adj.reachable (by decide : counterGraph8.Adj 2 4))).trans
      (SimpleGraph.Adj.reachable (by decide : counterGraph8.Adj 4 7))

/-- The 8-vertex counterexample graph `counterGraph8` is connected. -/
theorem counterGraph8_connected : counterGraph8.Connected :=
  ⟨fun u v ↦ (counterGraph8_reachable_zero u).symm.trans (counterGraph8_reachable_zero v)⟩

/-- Every vertex of `counterGraph8` has degree `3`. -/
theorem counterGraph8_regular : counterGraph8.IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

/-- The all-ones vector is an eigenvector of `counterGraph8.adjMatrix ℝ` with eigenvalue `3`. -/
theorem counterGraph8_adjMatrix_mulVec_one :
    counterGraph8.adjMatrix ℝ *ᵥ (1 : Fin 8 → ℝ) = (3 : ℝ) • (1 : Fin 8 → ℝ) := by
  ext i
  rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  simp [counterGraph8_regular i]

private lemma counterGraph8_evc_spec :
    (∃ c : ℝ, 0 < c ∧ (1 : Fin 8 → ℝ) = c • evc counterGraph8) ∧
      (3 : ℝ) = counterGraph8.adjSpectralRadius :=
  eq_evc_of_pos_mulVec_eq_smul counterGraph8_connected (fun _ ↦ one_pos)
    counterGraph8_adjMatrix_mulVec_one

/-- The adjacency spectral radius of `counterGraph8` equals `3`. -/
theorem counterGraph8_spectralRadius : counterGraph8.adjSpectralRadius = 3 :=
  counterGraph8_evc_spec.2.symm

/-- Because `counterGraph8` is connected and `3`-regular, all vertices share the exact same
eigenvector centrality. -/
theorem counterGraph8_evc_const : ∀ u v : Fin 8, evc counterGraph8 u = evc counterGraph8 v := by
  obtain ⟨c, hc, hvec⟩ := counterGraph8_evc_spec.1
  intro u v
  have hu : c * evc counterGraph8 u = 1 := by
    simpa [hvec, Pi.smul_apply, smul_eq_mul] using (congrFun hvec u).symm
  have hv : c * evc counterGraph8 v = 1 := by
    simpa [hvec, Pi.smul_apply, smul_eq_mul] using (congrFun hvec v).symm
  exact mul_left_cancel₀ hc.ne' (hu.trans hv.symm)

private def neighborEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : ℕ :=
  ∑ a ∈ G.neighborFinset u, ∑ b ∈ G.neighborFinset u, if G.Adj a b then 1 else 0

private lemma neighborEdgeCount_eq_univ {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    neighborEdgeCount G u =
      ∑ a : V, ∑ b : V, if G.Adj u a ∧ G.Adj u b ∧ G.Adj a b then (1 : ℕ) else 0 := by
  have hnbr : G.neighborFinset u = Finset.univ.filter (fun a ↦ G.Adj u a) := by
    ext a
    simp
  rw [neighborEdgeCount, hnbr, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_filter]
  by_cases hua : G.Adj u a
  · simp only [hua, ↓reduceIte, true_and]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hub : G.Adj u b <;> by_cases hab : G.Adj a b <;> simp [hub, hab]
  · simp [hua]

private lemma neighborEdgeCount_aut {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (φ : G ≃g G) (u : V) :
    neighborEdgeCount G (φ u) = neighborEdgeCount G u := by
  rw [neighborEdgeCount_eq_univ, neighborEdgeCount_eq_univ]
  rw [← Equiv.sum_comp φ.toEquiv]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp φ.toEquiv]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [φ.map_adj_iff]

/-- In `counterGraph8`, vertices `0` and `2` do not lie in the same automorphism orbit: vertex `0`
has `4` ordered edges among its neighbors (two triangles), whereas vertex `2` has `2` (one
triangle). -/
theorem counterGraph8_not_sameOrbit_0_2 : ¬ sameOrbit counterGraph8 0 2 := by
  intro horb
  obtain ⟨φ, hφ0⟩ := (sameOrbit_iff counterGraph8 0 2).mp horb
  have hcount : neighborEdgeCount counterGraph8 2 = neighborEdgeCount counterGraph8 0 := by
    rw [← hφ0]
    exact neighborEdgeCount_aut counterGraph8 φ 0
  have h2 : neighborEdgeCount counterGraph8 2 = 2 := by decide
  have h0 : neighborEdgeCount counterGraph8 0 = 4 := by decide
  omega

/-- Stronger regular counterexample to the converse claim: there exists a finite connected
`3`-regular graph with constant eigenvector centrality whose vertices do not all lie in one
automorphism orbit. -/
theorem converse_evc_to_sameOrbit_regular_false :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (d : ℕ) (u v : Fin n),
      G.Connected ∧ G.IsRegularOfDegree d ∧ evc G u = evc G v ∧ ¬ sameOrbit G u v :=
  ⟨8, counterGraph8, instDecidableRelCounterGraph8Adj, 3, 0, 2, counterGraph8_connected,
    counterGraph8_regular, counterGraph8_evc_const 0 2, counterGraph8_not_sameOrbit_0_2⟩

end CounterGraph8

end Papers.arxiv_2102_06957
