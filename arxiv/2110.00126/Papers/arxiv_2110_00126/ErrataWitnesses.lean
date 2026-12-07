module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Legat, Julien M. Hendrickx,
   "Path-Based Conditions for Local Network Identifiability -- Full Version", arXiv:2110.00126,
   https://arxiv.org/abs/2110.00126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00126.DecoupledIdentifiability
public import Papers.arxiv_2110_00126.Identifiability
public import Papers.arxiv_2110_00126.Network
public import Papers.arxiv_2110_00126.PathConditions
public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Concrete Counterexamples for Compiled Source Discrepancies

This module provides machine-checked finite-network witnesses for formalization notes in
Antoine Legat and Julien M. Hendrickx, *Path-Based Conditions for Local Network
Identifiability -- Full Version* (`arXiv:2110.00126v1`, 2021-09-30):

1. **Fixed `G⁰` insufficiency in Proposition IV.1, Lemma IV.2, and Theorem IV.1**:
   - `fixed_known_zero_unique_assignation_not_decoupledIdentifiable`: on the 3-node serial
     network `0 →^{E^Δ} 1 →^{E^0} 2` with `B = {0}`, `C = {2}`, and `g0 (1 → 2) = 0`.
   - `fixed_known_nonzero_unique_assignation_not_decoupledIdentifiable`: on the 4-node network
     `cancellationKnownNonzeroNetwork` with `B = {0}`, `C = {3}`, unknown edge `0 → 1`, known
     edges `1 → 2`, `2 → 3`, `1 → 3`, and **nonzero** known weights `g0 (1 → 2) = 1`,
     `g0 (2 → 3) = 1`, `g0 (1 → 3) = -1` (respecting `1-intro.tex:14`), the unique assignations
     satisfy Proposition IV.1, Lemma IV.2 (excitation and measurement), and Theorem IV.1, yet
     parallel cancellation forces `T(G)_{3, 1} = 0` identically so the network is not generically
     decoupled-identifiable. Thus the sufficiency clauses in `4-conditions.tex` genuinely require
     generic known weights `G⁰` (just as noted for Lemma IV.1 at `4-conditions.tex:103-105`).
   - `fig2ExampleNetwork_not_isGenericallyDecoupledIdentifiable_of_zero`: on `fig2ExampleNetwork`
     (`Example III.1`), setting `g0 (1 → 2) = 0` destroys generic decoupled identifiability,
     confirming sharpness of `g0 (1 → 2) ≠ 0` (`1-intro.tex:14`).
2. **Walk vs. simple-path connectivity through an unknown edge
   (`walk_through_edge_not_simple_path_witness`)**:
   On the 4-node network with `B = {0}`, `C = {3}`, known edges `0 → 1`, `1 → 3`, `2 → 1`, and
   unknown edge `α = (1, 2)`, the network is generically decoupled-identifiable (at `g0 = 1`,
   `G^Δ = 0`, `T'_{1, 0} * T_{3, 2} = 1 * 1 = 1 ≠ 0`) and admits the directed walk
   `0 → 1 → 2 → 1 → 3` containing `α`, yet no elementary/simple path (`TauCeti.ArrowWalk.IsPath`)
   from `0` to `3` traverses `α`.

## Main declarations

- `Papers.arxiv_2110_00126.serialZeroKnownNetwork`,
  `Papers.arxiv_2110_00126.fixed_known_zero_unique_assignation_not_decoupledIdentifiable`.
- `Papers.arxiv_2110_00126.cancellationKnownNonzeroNetwork`,
  `Papers.arxiv_2110_00126.cancellationKnownWeights`,
  `Papers.arxiv_2110_00126.cancellationKnownWeights_ne_zero`,
  `Papers.arxiv_2110_00126.fixed_known_nonzero_unique_assignation_not_decoupledIdentifiable`.
- `Papers.arxiv_2110_00126.fig2ExampleNetwork_not_isGenericallyDecoupledIdentifiable_of_zero`.
- `Papers.arxiv_2110_00126.detourWalkNetwork`,
  `Papers.arxiv_2110_00126.walk_through_edge_not_simple_path_witness`.

## Source correspondence

- `1-intro.tex`: Nonzero-entry topology convention (`1-intro.tex:14`).
- `3-decoup-identif.tex`: Example III.1 (`3-decoup-identif.tex:181-184`).
- `4-conditions.tex`: Proposition IV.1, Lemma IV.2, Theorem IV.1, and the definition of
  connected assignation (`4-conditions.tex:108`).
- `7-appendix.tex`: Proof of Proposition IV.1
  (`7-appendix.tex:74-76`).

## Implementation notes

- All witnesses formalize the counterexamples and sharpness observations recorded in
  `README.md ## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2110_00126

open Complex Matrix TauCeti

/-! ### 1. Fixed `G⁰ = 0` insufficiency witness (`Fin 3`) -/

section FixedKnownZero

/-- 3-node serial network `0 →^{E^Δ} 1 →^{E^0} 2` with `B = {0}` and `C = {2}`. -/
def serialZeroKnownNetwork : NetworkTopology (Fin 3) (Fin 1) (Fin 1) where
  excNode := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  measNode := ⟨fun _ ↦ 2, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  knownEdges := ⟨fun u v ↦ u = 1 ∧ v = 2⟩
  unknownEdges := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  disjoint_edges := by
    rw [disjoint_iff]
    ext u v
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false, not_and]
    rintro ⟨hu1, _⟩ ⟨hu0, _⟩
    omega

private lemma serial_known_iff (a b : Fin 3) :
    serialZeroKnownNetwork.knownEdges.Adj a b ↔ a = 1 ∧ b = 2 := Iff.rfl

private lemma serial_unknown_iff (a b : Fin 3) :
    serialZeroKnownNetwork.unknownEdges.Adj a b ↔ a = 0 ∧ b = 1 := Iff.rfl

private lemma serial_excNode : serialZeroKnownNetwork.excNode 0 = 0 := rfl

private lemma serial_measNode : serialZeroKnownNetwork.measNode 0 = 2 := rfl

private def serialUnknownEdge : UnknownEdge serialZeroKnownNetwork :=
  ⟨(0, 1), (serial_unknown_iff 0 1).2 ⟨rfl, rfl⟩⟩

private instance : Unique (UnknownEdge serialZeroKnownNetwork) where
  default := serialUnknownEdge
  uniq e := by
    rcases e with ⟨⟨u, v⟩, hu⟩
    rcases (serial_unknown_iff u v).1 hu with ⟨rfl, rfl⟩
    rfl

private def serialAssignEquiv : UnknownEdge serialZeroKnownNetwork ≃ Fin 1 × Fin 1 where
  toFun _ := (0, 0)
  invFun _ := serialUnknownEdge
  left_inv α := (Unique.eq_default α).symm
  right_inv p := Subsingleton.elim _ p

private lemma serial_matrix_sq_zero (x : UnknownEdge serialZeroKnownNetwork → ℂ) :
    serialZeroKnownNetwork.networkMatrix 0 x *
      serialZeroKnownNetwork.networkMatrix 0 x = 0 := by
  ext i j
  have hnot : ∀ a b : Fin 3, ¬ (a = 0 ∧ b = 1) →
      serialZeroKnownNetwork.networkMatrix 0 x b a = 0 := fun a b hn ↦ by
    by_cases hk : a = 1 ∧ b = 2
    · exact (networkMatrix_apply_of_knownAdj 0 x ((serial_known_iff a b).2 hk)).trans rfl
    · have hnt : ¬ serialZeroKnownNetwork.totalDigraph.Adj a b := by
        intro h
        rcases (serialZeroKnownNetwork.totalDigraph_adj a b).mp h with hk' | hu
        · exact hk ((serial_known_iff a b).1 hk')
        · exact hn ((serial_unknown_iff a b).1 hu)
      exact networkMatrix_apply_of_not_totalAdj 0 x hnt
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, hnot]

private lemma serial_transferMatrix (x : UnknownEdge serialZeroKnownNetwork → ℂ) :
    let G := serialZeroKnownNetwork.networkMatrix 0 x
    IsWellPosed G ∧ transferMatrix G = 1 + G := by
  intro G
  have hsq : G * G = 0 := serial_matrix_sq_zero x
  have hmul : (1 - G) * (1 + G) = 1 := by
    calc (1 - G) * (1 + G) = 1 - G * G := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]
  have hmul' : (1 + G) * (1 - G) = 1 := by
    calc (1 + G) * (1 - G) = 1 - G * G := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]
  have hwp : IsWellPosed G := by
    rw [isWellPosed_iff_isUnit]
    exact ⟨⟨1 - G, 1 + G, hmul, hmul'⟩, rfl⟩
  exact ⟨hwp, by rw [transferMatrix_def]; exact Matrix.inv_eq_right_inv hmul⟩

/-- **Counterexample to fixed-`G⁰` sufficiency in Proposition 4.1, Lemma 4.2, and Theorem 4.1**:
On `serialZeroKnownNetwork`, there is a unique bijection
`σ : UnknownEdge serialZeroKnownNetwork ≃ Fin 1 × Fin 1` and `serialZeroKnownNetwork.totalDigraph`
has a directed path from `excNode (σ α).1` to `α.1.1` and from `α.1.2` to `measNode (σ α).2` for
every `α`, yet at `g0 = 0` the network is not generically decoupled-identifiable. -/
theorem fixed_known_zero_unique_assignation_not_decoupledIdentifiable :
    (∃! σ : UnknownEdge serialZeroKnownNetwork ≃ Fin 1 × Fin 1,
      ∀ α : UnknownEdge serialZeroKnownNetwork,
        Nonempty (TauCeti.ArrowWalk serialZeroKnownNetwork.totalDigraph.AdjHom
          (serialZeroKnownNetwork.excNode (σ α).1) α.1.1) ∧
        Nonempty (TauCeti.ArrowWalk serialZeroKnownNetwork.totalDigraph.AdjHom
          α.1.2 (serialZeroKnownNetwork.measNode (σ α).2))) ∧
    ¬ IsGenericallyDecoupledIdentifiable serialZeroKnownNetwork 0 := by
  constructor
  · refine ⟨serialAssignEquiv, fun α ↦ ?_, fun σ _ ↦ ?_⟩
    · rw [Unique.eq_default α]
      have hdef : (default : UnknownEdge serialZeroKnownNetwork) = serialUnknownEdge := rfl
      rw [hdef]
      have hexc : serialZeroKnownNetwork.excNode (serialAssignEquiv serialUnknownEdge).1 = 0 :=
        serial_excNode
      have hmeas : serialZeroKnownNetwork.measNode (serialAssignEquiv serialUnknownEdge).2 = 2 :=
        serial_measNode
      rw [hexc, hmeas]
      refine ⟨⟨TauCeti.ArrowWalk.nil 0⟩, ⟨?_⟩⟩
      exact (TauCeti.ArrowWalk.nil (Q := serialZeroKnownNetwork.totalDigraph.AdjHom) 1).cons
        (PLift.up ((serialZeroKnownNetwork.totalDigraph_adj 1 2).mpr
          (Or.inl ((serial_known_iff 1 2).2 ⟨rfl, rfl⟩))))
    · ext x : 1
      exact Subsingleton.elim _ _
  · intro hgen
    rw [isGenericallyDecoupledIdentifiable_iff_almostAllOn_fullRank] at hgen
    obtain ⟨p, hp⟩ := hgen.exists
    have hK0 : decoupledIdentifiabilityMatrix serialZeroKnownNetwork
        (serialZeroKnownNetwork.networkMatrix 0 (p ∘ Sum.inl))
        (serialZeroKnownNetwork.networkMatrix 0 (p ∘ Sum.inr)) = 0 := by
      ext ⟨b, c⟩ α
      fin_cases b
      fin_cases c
      rw [Unique.eq_default α]
      obtain ⟨_, hT1⟩ := serial_transferMatrix (p ∘ Sum.inl)
      rw [decoupledIdentifiabilityMatrix_apply, hT1]
      have hk : serialZeroKnownNetwork.knownEdges.Adj 1 2 := ⟨rfl, rfl⟩
      have hG21 : serialZeroKnownNetwork.networkMatrix 0 (p ∘ Sum.inl) 2 1 = 0 := by
        rw [networkMatrix_apply_of_knownAdj 0 (p ∘ Sum.inl) hk]
        rfl
      change transferMatrix (serialZeroKnownNetwork.networkMatrix 0 (p ∘ Sum.inr)) 0 0 *
        ((if (2 : Fin 3) = 1 then (1 : ℂ) else 0) +
          serialZeroKnownNetwork.networkMatrix 0 (p ∘ Sum.inl) 2 1) = 0
      rw [hG21]
      simp
    have hrk := hp.2
    rw [hK0, Matrix.rank_zero, Fintype.card_unique] at hrk
    exact zero_ne_one hrk.2

end FixedKnownZero

/-! ### 2. Walk vs. simple-path connectivity witness (`Fin 4`) -/

section WalkVsSimplePath

/-- 4-node network with `B = {0}`, `C = {3}`, known edges `0 → 1`, `1 → 3`, `2 → 1`, and single
unknown edge `α = (1, 2)`. -/
def detourWalkNetwork : NetworkTopology (Fin 4) (Fin 1) (Fin 1) where
  excNode := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  measNode := ⟨fun _ ↦ 3, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  knownEdges := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 1)⟩
  unknownEdges := ⟨fun u v ↦ u = 1 ∧ v = 2⟩
  disjoint_edges := by
    rw [disjoint_iff]
    ext u v
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false, not_and]
    rintro (⟨_, hv1⟩ | ⟨_, hv3⟩ | ⟨hu2, _⟩) ⟨hu1, hv2⟩ <;> omega

private lemma detour_known_iff (a b : Fin 4) :
    detourWalkNetwork.knownEdges.Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 1) := Iff.rfl

private lemma detour_unknown_iff (a b : Fin 4) :
    detourWalkNetwork.unknownEdges.Adj a b ↔ a = 1 ∧ b = 2 := Iff.rfl

private lemma detour_excNode : detourWalkNetwork.excNode 0 = 0 := rfl

private lemma detour_measNode : detourWalkNetwork.measNode 0 = 3 := rfl

private def detourUnknownEdge : UnknownEdge detourWalkNetwork :=
  ⟨(1, 2), (detour_unknown_iff 1 2).2 ⟨rfl, rfl⟩⟩

private instance : Unique (UnknownEdge detourWalkNetwork) where
  default := detourUnknownEdge
  uniq e := by
    rcases e with ⟨⟨u, v⟩, hu⟩
    rcases (detour_unknown_iff u v).1 hu with ⟨rfl, rfl⟩
    rfl

private lemma detour_adj_2_imp_eq_one {u : Fin 4} (h : detourWalkNetwork.totalDigraph.Adj 2 u) :
    u = 1 := by
  rcases (detourWalkNetwork.totalDigraph_adj 2 u).mp h with hk | hu
  · rcases (detour_known_iff 2 u).1 hk with ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨_, rfl⟩
    · cases h20
    · cases h21
    · rfl
  · cases ((detour_unknown_iff 2 u).1 hu).1

private lemma detour_adj_to_2_imp_eq_one {u : Fin 4} (h : detourWalkNetwork.totalDigraph.Adj u 2) :
    u = 1 := by
  rcases (detourWalkNetwork.totalDigraph_adj u 2).mp h with hk | hu
  · rcases (detour_known_iff u 2).1 hk with ⟨_, h21⟩ | ⟨_, h23⟩ | ⟨_, h21⟩
    · cases h21
    · cases h23
    · cases h21
  · exact ((detour_unknown_iff u 2).1 hu).1

private lemma detour_no_simple_path_through_two
    (p : TauCeti.ArrowWalk detourWalkNetwork.totalDigraph.AdjHom 0 3) (hp : p.IsPath) :
    (2 : Fin 4) ∉ p.vertices := by
  intro hmem
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  have hlen : 0 < p.vertices.length := by
    cases h : p.vertices with
    | nil => simp [h] at hmem
    | cons _ _ => simp
  have hhead : p.vertices[0] = 0 := by
    have hh : p.vertices.head? = some 0 := by
      rw [← Digraph.arrowWalkEquiv_apply_coe p]
      exact (Digraph.arrowWalkEquiv detourWalkNetwork.totalDigraph 0 3 p).2.2.1
    rw [List.head?_eq_some_iff] at hh
    obtain ⟨xs, hxs⟩ := hh
    simp [hxs]
  have hlast : p.vertices[p.vertices.length - 1] = 3 := by
    have hl : p.vertices.getLast? = some 3 := by
      rw [← Digraph.arrowWalkEquiv_apply_coe p]
      exact (Digraph.arrowWalkEquiv detourWalkNetwork.totalDigraph 0 3 p).2.2.2
    rw [List.getLast?_eq_getElem?] at hl
    have hlt : p.vertices.length - 1 < p.vertices.length := Nat.sub_lt hlen zero_lt_one
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hl
    exact hl
  let idx := p.vertices.idxOf 2
  have hidx_lt : idx < p.vertices.length := List.idxOf_lt_length_of_mem hmem
  have hidx_val : p.vertices[idx] = 2 := List.getElem_idxOf hidx_lt
  have hidx_ne_zero : idx ≠ 0 := by
    intro h0
    have h20 : (2 : Fin 4) = 0 := by
      calc (2 : Fin 4) = p.vertices[idx] := hidx_val.symm
        _ = p.vertices[0] := by simp [h0]
        _ = 0 := hhead
    cases h20
  have hidx_ne_last : idx ≠ p.vertices.length - 1 := by
    intro hlast_eq
    have h23 : (2 : Fin 4) = 3 := by
      calc (2 : Fin 4) = p.vertices[idx] := hidx_val.symm
        _ = p.vertices[p.vertices.length - 1] := by simp [hlast_eq]
        _ = 3 := hlast
    cases h23
  have hprev_lt : idx - 1 + 1 < p.vertices.length := by omega
  have hnext_lt : idx + 1 < p.vertices.length := by omega
  have hchain := List.isChain_iff_getElem.mp (Digraph.isChain_vertices p)
  have hadj_prev : detourWalkNetwork.totalDigraph.Adj p.vertices[idx - 1] 2 := by
    have h := hchain (idx - 1) hprev_lt
    have heq_idx : idx - 1 + 1 = idx := by omega
    simp only [heq_idx, hidx_val] at h
    exact h
  have hadj_next : detourWalkNetwork.totalDigraph.Adj 2 p.vertices[idx + 1] := by
    have h := hchain idx hnext_lt
    simp only [hidx_val] at h
    exact h
  have hv_prev : p.vertices[idx - 1] = 1 := detour_adj_to_2_imp_eq_one hadj_prev
  have hv_next : p.vertices[idx + 1] = 1 := detour_adj_2_imp_eq_one hadj_next
  have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
    (a₁ := ⟨idx - 1, by omega⟩) (a₂ := ⟨idx + 1, hnext_lt⟩)
    (hv_prev.trans hv_next.symm)
  have hidx_eq : idx - 1 = idx + 1 := congrArg Fin.val hinj
  omega

/-- **Counterexample to simple-path connectivity in `4-conditions.tex:108` /
`7-appendix.tex:75-76`**: On `detourWalkNetwork`, the network is generically decoupled-identifiable
at unit known weights `g0 = 1` and admits a directed walk `0 → 1 → 2 → 1 → 3` traversing the unique
unknown edge `α = (1, 2)`, yet NO elementary/simple path (`TauCeti.ArrowWalk.IsPath`) from
`excNode 0 = 0` to `measNode 0 = 3` passes through `α.1.2 = 2`. -/
theorem walk_through_edge_not_simple_path_witness :
    IsGenericallyDecoupledIdentifiable detourWalkNetwork (fun _ ↦ 1) ∧
    (∃ (_w₁ : TauCeti.ArrowWalk detourWalkNetwork.totalDigraph.AdjHom 0 1)
       (_w₂ : TauCeti.ArrowWalk detourWalkNetwork.totalDigraph.AdjHom 2 3),
       detourWalkNetwork.totalDigraph.Adj 1 2) ∧
    ∀ p : TauCeti.ArrowWalk detourWalkNetwork.totalDigraph.AdjHom 0 3,
      p.IsPath → (2 : Fin 4) ∉ p.vertices := by
  refine ⟨?_, ?_, detour_no_simple_path_through_two⟩
  · rw [isGenericallyDecoupledIdentifiable_iff_almostAllOn_fullRank]
    rcases decoupled_identif_rank_dichotomy detourWalkNetwork
        (fun _ : KnownEdge detourWalkNetwork ↦ (1 : ℂ)) with
      ⟨⟨haa, _⟩, _⟩ | ⟨⟨hlt, _⟩, _⟩
    · exact haa
    · exfalso
      let G0 := detourWalkNetwork.networkMatrix (fun _ ↦ 1) 0
      let G0inv : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1
        | 1, 0 => 1
        | 1, 1 => 1
        | 1, 2 => 1
        | 2, 2 => 1
        | 3, 0 => 1
        | 3, 1 => 1
        | 3, 2 => 1
        | 3, 3 => 1
        | _, _ => 0
      have hG0_known : ∀ a b : Fin 4,
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 1) → G0 b a = 1 := fun a b h ↦ by
        exact networkMatrix_apply_of_knownAdj _ 0 ((detour_known_iff a b).2 h)
      have hG0_zero : ∀ a b : Fin 4,
          ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 1)) → G0 b a = 0 := fun a b hn ↦ by
        by_cases hnt : detourWalkNetwork.totalDigraph.Adj a b
        · rcases (detourWalkNetwork.totalDigraph_adj a b).mp hnt with hk | hu
          · exact absurd ((detour_known_iff a b).1 hk) hn
          · rcases (detour_unknown_iff a b).1 hu with ⟨rfl, rfl⟩
            have hu' : detourWalkNetwork.unknownEdges.Adj 1 2 :=
              (detour_unknown_iff 1 2).2 ⟨rfl, rfl⟩
            dsimp only [G0]
            rw [networkMatrix_apply_of_unknownAdj _ 0 hu', Pi.zero_apply]
        · exact networkMatrix_apply_of_not_totalAdj _ 0 hnt
      have hmul : (1 - G0) * G0inv = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [G0inv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, hG0_known, hG0_zero]
      have hmul' : G0inv * (1 - G0) = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [G0inv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, hG0_known, hG0_zero]
      have hwp0 : IsWellPosed G0 := by
        rw [isWellPosed_iff_isUnit]
        exact ⟨⟨1 - G0, G0inv, hmul, hmul'⟩, rfl⟩
      have hT0 : transferMatrix G0 = G0inv := by
        rw [transferMatrix_def]; exact Matrix.inv_eq_right_inv hmul
      have hdiag := hlt 0 hwp0 hwp0
      simp only [Function.comp_def, Pi.zero_apply] at hdiag
      change (decoupledIdentifiabilityMatrix detourWalkNetwork G0 G0).rank < _ at hdiag
      have hK_entry : decoupledIdentifiabilityMatrix detourWalkNetwork G0 G0 (0, 0)
          detourUnknownEdge = 1 := by
        rw [decoupledIdentifiabilityMatrix_apply, hT0, detour_excNode, detour_measNode]
        simp [G0inv, detourUnknownEdge]
      have hrk1 : (decoupledIdentifiabilityMatrix detourWalkNetwork G0 G0).rank = 1 := by
        have hge : 1 ≤ (decoupledIdentifiabilityMatrix detourWalkNetwork G0 G0).rank := by
          refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
            ⟨⟨fun _ : Fin 1 ↦ ((0 : Fin 1), (0 : Fin 1)), fun a b _ ↦ Subsingleton.elim a b⟩,
             ⟨fun _ : Fin 1 ↦ detourUnknownEdge, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
          rw [Matrix.det_fin_one]
          change decoupledIdentifiabilityMatrix detourWalkNetwork G0 G0 (0, 0)
            detourUnknownEdge ≠ 0
          rw [hK_entry]
          exact one_ne_zero
        have hle : (decoupledIdentifiabilityMatrix detourWalkNetwork G0 G0).rank ≤ 1 := by
          calc (decoupledIdentifiabilityMatrix detourWalkNetwork G0 G0).rank
              ≤ Module.finrank ℂ (UnknownEdge detourWalkNetwork → ℂ) :=
                LinearMap.finrank_range_le _
            _ = Fintype.card (UnknownEdge detourWalkNetwork) :=
                Module.finrank_fintype_fun_eq_card ℂ
            _ = 1 := Fintype.card_unique
        omega
      rw [Fintype.card_unique] at hdiag
      omega
  · refine ⟨(TauCeti.ArrowWalk.nil 0).cons
        (PLift.up ((detourWalkNetwork.totalDigraph_adj 0 1).mpr
          (Or.inl ((detour_known_iff 0 1).2 (Or.inl ⟨rfl, rfl⟩))))),
      ((TauCeti.ArrowWalk.nil 2).cons
        (PLift.up ((detourWalkNetwork.totalDigraph_adj 2 1).mpr
          (Or.inl ((detour_known_iff 2 1).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))))))).cons
        (PLift.up ((detourWalkNetwork.totalDigraph_adj 1 3).mpr
          (Or.inl ((detour_known_iff 1 3).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))))),
      (detourWalkNetwork.totalDigraph_adj 1 2).mpr
        (Or.inr ((detour_unknown_iff 1 2).2 ⟨rfl, rfl⟩))⟩

end WalkVsSimplePath

/-! ### 3. Fixed nonzero-`G⁰` parallel-cancellation witness (`Fin 4`) -/

section FixedKnownNonzero

/-- 4-node network `0 →^{E^Δ} 1` with known edges `1 → 2`, `2 → 3`, `1 → 3`, `B = {0}`, and
`C = {3}`. All known edges carry nonzero weights (`1, 1, -1`), yet parallel cancellation forces
`T(G)_{3, 1} = 0` identically. -/
def cancellationKnownNonzeroNetwork : NetworkTopology (Fin 4) (Fin 1) (Fin 1) where
  excNode := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  measNode := ⟨fun _ ↦ 3, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  knownEdges := ⟨fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 3)⟩
  unknownEdges := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  disjoint_edges := by
    rw [disjoint_iff]
    ext u v
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false, not_and]
    rintro (⟨hu1, _⟩ | ⟨hu2, _⟩ | ⟨hu1, _⟩) ⟨hu0, _⟩ <;> omega

private lemma cancel_known_iff (a b : Fin 4) :
    cancellationKnownNonzeroNetwork.knownEdges.Adj a b ↔
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 3) := Iff.rfl

private lemma cancel_unknown_iff (a b : Fin 4) :
    cancellationKnownNonzeroNetwork.unknownEdges.Adj a b ↔ a = 0 ∧ b = 1 := Iff.rfl

private lemma cancel_excNode : cancellationKnownNonzeroNetwork.excNode 0 = 0 := rfl

private lemma cancel_measNode : cancellationKnownNonzeroNetwork.measNode 0 = 3 := rfl

private def cancelUnknownEdge : UnknownEdge cancellationKnownNonzeroNetwork :=
  ⟨(0, 1), (cancel_unknown_iff 0 1).2 ⟨rfl, rfl⟩⟩

private instance : Unique (UnknownEdge cancellationKnownNonzeroNetwork) where
  default := cancelUnknownEdge
  uniq e := by
    rcases e with ⟨⟨u, v⟩, hu⟩
    rcases (cancel_unknown_iff u v).1 hu with ⟨rfl, rfl⟩
    rfl

noncomputable instance instFintypeUnknownEdgeCancellation :
    Fintype (UnknownEdge cancellationKnownNonzeroNetwork) := by
  classical
  exact Subtype.fintype _

private def cancelAssignEquiv :
    UnknownEdge cancellationKnownNonzeroNetwork ≃ Fin 1 × Fin 1 where
  toFun _ := (0, 0)
  invFun _ := cancelUnknownEdge
  left_inv α := (Unique.eq_default α).symm
  right_inv p := Subsingleton.elim _ p

/-- Nonzero known edge weights on `cancellationKnownNonzeroNetwork`: `1` on `1 → 2` and `2 → 3`,
and `-1` on `1 → 3`. -/
noncomputable def cancellationKnownWeights :
    KnownEdge cancellationKnownNonzeroNetwork → ℂ :=
  fun e ↦ if e.1 = (1, 3) then -1 else 1

/-- Every known edge of `cancellationKnownNonzeroNetwork` carries a nonzero weight under
`cancellationKnownWeights`, matching the nonzero-entry topology convention (`1-intro.tex:14`). -/
theorem cancellationKnownWeights_ne_zero (e : KnownEdge cancellationKnownNonzeroNetwork) :
    cancellationKnownWeights e ≠ 0 := by
  dsimp only [cancellationKnownWeights]
  split_ifs <;> norm_num

private noncomputable def cancelInvMatrix (a : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 1, 0 => a
    | 1, 1 => 1
    | 2, 0 => a
    | 2, 1 => 1
    | 2, 2 => 1
    | 3, 2 => 1
    | 3, 3 => 1
    | _, _ => 0

private noncomputable def cancelNetMatrix (a : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 1, 0 => a
    | 2, 1 => 1
    | 3, 1 => -1
    | 3, 2 => 1
    | _, _ => 0

private lemma cancel_networkMatrix_eq (x : UnknownEdge cancellationKnownNonzeroNetwork → ℂ) :
    cancellationKnownNonzeroNetwork.networkMatrix cancellationKnownWeights x =
      cancelNetMatrix (x cancelUnknownEdge) := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact networkMatrix_apply_of_not_totalAdj _ _ (by
      intro h; rcases (cancellationKnownNonzeroNetwork.totalDigraph_adj 0 0).mp h with hk | hu <;>
        [rcases (cancel_known_iff 0 0).1 hk with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩;
         rcases (cancel_unknown_iff 0 0).1 hu with ⟨_, h1⟩] <;> cases h1)
  · exact networkMatrix_apply_of_not_totalAdj _ _ (by
      intro h; rcases (cancellationKnownNonzeroNetwork.totalDigraph_adj 1 0).mp h with hk | hu <;>
        [rcases (cancel_known_iff 1 0).1 hk with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩;
         rcases (cancel_unknown_iff 1 0).1 hu with ⟨h1, _⟩] <;> cases h1)
  · exact networkMatrix_apply_of_not_totalAdj _ _ (by
      intro h; rcases (cancellationKnownNonzeroNetwork.totalDigraph_adj 2 0).mp h with hk | hu <;>
        [rcases (cancel_known_iff 2 0).1 hk with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩;
         rcases (cancel_unknown_iff 2 0).1 hu with ⟨h1, _⟩] <;> cases h1)
  · exact networkMatrix_apply_of_not_totalAdj _ _ (by
      intro h; rcases (cancellationKnownNonzeroNetwork.totalDigraph_adj 3 0).mp h with hk | hu <;>
        [rcases (cancel_known_iff 3 0).1 hk with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩;
         rcases (cancel_unknown_iff 3 0).1 hu with ⟨h1, _⟩] <;> cases h1)
  · exact networkMatrix_apply_of_unknownAdj cancellationKnownWeights x
      ((cancel_unknown_iff 0 1).2 ⟨rfl, rfl⟩)
  · exact networkMatrix_apply_of_not_totalAdj _ _ (by
      intro h; rcases (cancellationKnownNonzeroNetwork.totalDigraph_adj 1 1).mp h with hk | hu <;>
        [rcases (cancel_known_iff 1 1).1 hk with ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨_, h1⟩;
         rcases (cancel_unknown_iff 1 1).1 hu with ⟨h1, _⟩] <;> cases h1)
  · exact networkMatrix_apply_of_not_totalAdj _ _ (by
      intro h; rcases (cancellationKnownNonzeroNetwork.totalDigraph_adj 2 1).mp h with hk | hu <;>
        [rcases (cancel_known_iff 2 1).1 hk with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩;
         rcases (cancel_unknown_iff 2 1).1 hu with ⟨h1, _⟩] <;> cases h1)
  · exact networkMatrix_apply_of_not_totalAdj _ _ (by
      intro h; rcases (cancellationKnownNonzeroNetwork.totalDigraph_adj 3 1).mp h with hk | hu <;>
        [rcases (cancel_known_iff 3 1).1 hk with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩;
         rcases (cancel_unknown_iff 3 1).1 hu with ⟨h1, _⟩] <;> cases h1)
  · exact networkMatrix_apply_of_not_totalAdj _ _ (by
      intro h; rcases (cancellationKnownNonzeroNetwork.totalDigraph_adj 0 2).mp h with hk | hu <;>
        [rcases (cancel_known_iff 0 2).1 hk with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩;
         rcases (cancel_unknown_iff 0 2).1 hu with ⟨_, h1⟩] <;> cases h1)
  · have hk : cancellationKnownNonzeroNetwork.knownEdges.Adj 1 2 :=
      (cancel_known_iff 1 2).2 (Or.inl ⟨rfl, rfl⟩)
    erw [networkMatrix_apply_of_knownAdj cancellationKnownWeights x hk]
    simp [cancellationKnownWeights, cancelNetMatrix]
  · exact networkMatrix_apply_of_not_totalAdj _ _ (by
      intro h; rcases (cancellationKnownNonzeroNetwork.totalDigraph_adj 2 2).mp h with hk | hu <;>
        [rcases (cancel_known_iff 2 2).1 hk with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨h1, _⟩;
         rcases (cancel_unknown_iff 2 2).1 hu with ⟨h1, _⟩] <;> cases h1)
  · exact networkMatrix_apply_of_not_totalAdj _ _ (by
      intro h; rcases (cancellationKnownNonzeroNetwork.totalDigraph_adj 3 2).mp h with hk | hu <;>
        [rcases (cancel_known_iff 3 2).1 hk with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩;
         rcases (cancel_unknown_iff 3 2).1 hu with ⟨h1, _⟩] <;> cases h1)
  · exact networkMatrix_apply_of_not_totalAdj _ _ (by
      intro h; rcases (cancellationKnownNonzeroNetwork.totalDigraph_adj 0 3).mp h with hk | hu <;>
        [rcases (cancel_known_iff 0 3).1 hk with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩;
         rcases (cancel_unknown_iff 0 3).1 hu with ⟨_, h1⟩] <;> cases h1)
  · have hk : cancellationKnownNonzeroNetwork.knownEdges.Adj 1 3 :=
      (cancel_known_iff 1 3).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    erw [networkMatrix_apply_of_knownAdj cancellationKnownWeights x hk]
    simp [cancellationKnownWeights, cancelNetMatrix]
  · have hk : cancellationKnownNonzeroNetwork.knownEdges.Adj 2 3 :=
      (cancel_known_iff 2 3).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    erw [networkMatrix_apply_of_knownAdj cancellationKnownWeights x hk]
    simp [cancellationKnownWeights, cancelNetMatrix]
  · exact networkMatrix_apply_of_not_totalAdj _ _ (by
      intro h; rcases (cancellationKnownNonzeroNetwork.totalDigraph_adj 3 3).mp h with hk | hu <;>
        [rcases (cancel_known_iff 3 3).1 hk with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩;
         rcases (cancel_unknown_iff 3 3).1 hu with ⟨h1, _⟩] <;> cases h1)

private lemma cancel_transferMatrix (x : UnknownEdge cancellationKnownNonzeroNetwork → ℂ) :
    let G := cancellationKnownNonzeroNetwork.networkMatrix cancellationKnownWeights x
    IsWellPosed G ∧ transferMatrix G = cancelInvMatrix (x cancelUnknownEdge) := by
  intro G
  have hG : G = cancelNetMatrix (x cancelUnknownEdge) := cancel_networkMatrix_eq x
  let M := cancelInvMatrix (x cancelUnknownEdge)
  have hmul : (1 - G) * M = 1 := by
    rw [hG]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, cancelInvMatrix, cancelNetMatrix, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.one_apply]
  have hmul' : M * (1 - G) = 1 := by
    rw [hG]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, cancelInvMatrix, cancelNetMatrix, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.one_apply]
  have hwp : IsWellPosed G := by
    rw [isWellPosed_iff_isUnit]
    exact ⟨⟨1 - G, M, hmul, hmul'⟩, rfl⟩
  exact ⟨hwp, by rw [transferMatrix_def]; exact Matrix.inv_eq_right_inv hmul⟩

/-- **Sharp nonzero-`G⁰` counterexample to fixed-`G⁰` sufficiency in Proposition 4.1, Lemma 4.2,
and Theorem 4.1**: On `cancellationKnownNonzeroNetwork` with nonzero known weights
`cancellationKnownWeights`, there exist unique assignations satisfying every topological hypothesis
of Proposition 4.1 (`IsConnectedBijectiveAssignation`), Lemma 4.2 (`IsValidExcitationAssignation`
and `IsValidMeasurementAssignation`), and Theorem 4.1 (`IsStrongAssignation`), yet the network is
not generically decoupled-identifiable at `cancellationKnownWeights`. -/
theorem fixed_known_nonzero_unique_assignation_not_decoupledIdentifiable :
    (∃! σ : UnknownEdge cancellationKnownNonzeroNetwork ≃ Fin 1 × Fin 1,
      IsConnectedBijectiveAssignation cancellationKnownNonzeroNetwork σ) ∧
    (∃! σB : UnknownEdge cancellationKnownNonzeroNetwork → Fin 1,
      IsValidExcitationAssignation cancellationKnownNonzeroNetwork σB) ∧
    (∃! σC : UnknownEdge cancellationKnownNonzeroNetwork → Fin 1,
      IsValidMeasurementAssignation cancellationKnownNonzeroNetwork σC) ∧
    (∃! σ : UnknownEdge cancellationKnownNonzeroNetwork → Fin 1 × Fin 1,
      IsStrongAssignation cancellationKnownNonzeroNetwork σ) ∧
    ¬ IsGenericallyDecoupledIdentifiable cancellationKnownNonzeroNetwork
      cancellationKnownWeights := by
  have hw00 :
      Nonempty (TauCeti.ArrowWalk cancellationKnownNonzeroNetwork.totalDigraph.AdjHom 0 0) :=
    ⟨TauCeti.ArrowWalk.nil 0⟩
  have hw13 :
      Nonempty (TauCeti.ArrowWalk cancellationKnownNonzeroNetwork.totalDigraph.AdjHom 1 3) :=
    ⟨(TauCeti.ArrowWalk.nil (Q := cancellationKnownNonzeroNetwork.totalDigraph.AdjHom) 1).cons
      (PLift.up ((cancellationKnownNonzeroNetwork.totalDigraph_adj 1 3).mpr
        (Or.inl ((cancel_known_iff 1 3).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))))))⟩
  have hvdp_exc : ∀ σB : UnknownEdge cancellationKnownNonzeroNetwork → Fin 1,
      IsValidExcitationAssignation cancellationKnownNonzeroNetwork σB := by
    intro σB
    refine ⟨?_, fun α ↦ ?_, fun b ↦ ?_⟩
    · rw [isBalancedFirst_def]
      intro b
      fin_cases b
      simp [Subsingleton.elim (σB _) 0]
    · rw [Unique.eq_default α]
      have hdef : (default : UnknownEdge cancellationKnownNonzeroNetwork) = cancelUnknownEdge := rfl
      rw [hdef]
      have hexc : cancellationKnownNonzeroNetwork.excNode (σB cancelUnknownEdge) = 0 := by
        rw [Subsingleton.elim (σB cancelUnknownEdge) 0, cancel_excNode]
      rw [hexc]
      exact hw00
    · refine ⟨fun x y _ ↦ Subsingleton.elim x y, ?_⟩
      have himg1 : (Finset.univ.image fun x : FiberFirst σB b ↦ x.1.1.2) = {(1 : Fin 4)} := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨x, rfl⟩
          rw [Subtype.ext_iff.mp (Unique.eq_default x.1)]
          rfl
        · rintro rfl
          refine ⟨⟨cancelUnknownEdge, Subsingleton.elim _ _⟩, rfl⟩
      have himg2 :
          (Finset.univ.image cancellationKnownNonzeroNetwork.measNode) = {(3 : Fin 4)} := by
        ext v
        simp [cancel_measNode]
      rw [himg1, himg2, Fintype.card_fin]
      obtain ⟨w⟩ := hw13
      obtain ⟨p, hp, _⟩ := w.exists_isPath_arrows_subset
      have hle : cancellationKnownNonzeroNetwork.totalDigraph.maxVertexDisjointPaths
          {(1 : Fin 4)} {(3 : Fin 4)} ≤ 1 := by
        simpa using cancellationKnownNonzeroNetwork.totalDigraph.maxVertexDisjointPaths_le_card_left
          {(1 : Fin 4)} {(3 : Fin 4)}
      have hge : 1 ≤ cancellationKnownNonzeroNetwork.totalDigraph.maxVertexDisjointPaths
          {(1 : Fin 4)} {(3 : Fin 4)} := by
        rw [cancellationKnownNonzeroNetwork.totalDigraph.le_maxVertexDisjointPaths_iff]
        refine ⟨fun _ ↦ 1, fun _ ↦ 3, fun _ ↦ p, fun _ ↦ Finset.mem_singleton_self 1,
          fun _ ↦ Finset.mem_singleton_self 3, fun _ ↦ hp,
          fun u v huv ↦ (huv (Subsingleton.elim u v)).elim⟩
      omega
  have hvdp_meas : ∀ σC : UnknownEdge cancellationKnownNonzeroNetwork → Fin 1,
      IsValidMeasurementAssignation cancellationKnownNonzeroNetwork σC := by
    intro σC
    refine ⟨?_, fun α ↦ ?_, fun c ↦ ?_⟩
    · rw [isBalancedSecond_def]
      intro c
      fin_cases c
      simp [Subsingleton.elim (σC _) 0]
    · rw [Unique.eq_default α]
      have hdef : (default : UnknownEdge cancellationKnownNonzeroNetwork) = cancelUnknownEdge := rfl
      rw [hdef]
      have hmeas : cancellationKnownNonzeroNetwork.measNode (σC cancelUnknownEdge) = 3 := by
        rw [Subsingleton.elim (σC cancelUnknownEdge) 0, cancel_measNode]
      rw [hmeas]
      exact hw13
    · refine ⟨fun x y _ ↦ Subsingleton.elim x y, ?_⟩
      have himg1 : (Finset.univ.image cancellationKnownNonzeroNetwork.excNode) = {(0 : Fin 4)} := by
        ext v
        simp [cancel_excNode]
      have himg2 : (Finset.univ.image fun x : FiberSecond σC c ↦ x.1.1.1) = {(0 : Fin 4)} := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨x, rfl⟩
          rw [Subtype.ext_iff.mp (Unique.eq_default x.1)]
          rfl
        · rintro rfl
          refine ⟨⟨cancelUnknownEdge, Subsingleton.elim _ _⟩, rfl⟩
      rw [himg1, himg2, Fintype.card_fin]
      obtain ⟨w⟩ := hw00
      obtain ⟨p, hp, _⟩ := w.exists_isPath_arrows_subset
      have hle : cancellationKnownNonzeroNetwork.totalDigraph.maxVertexDisjointPaths
          {(0 : Fin 4)} {(0 : Fin 4)} ≤ 1 := by
        simpa using cancellationKnownNonzeroNetwork.totalDigraph.maxVertexDisjointPaths_le_card_left
          {(0 : Fin 4)} {(0 : Fin 4)}
      have hge : 1 ≤ cancellationKnownNonzeroNetwork.totalDigraph.maxVertexDisjointPaths
          {(0 : Fin 4)} {(0 : Fin 4)} := by
        rw [cancellationKnownNonzeroNetwork.totalDigraph.le_maxVertexDisjointPaths_iff]
        refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ p, fun _ ↦ Finset.mem_singleton_self 0,
          fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ hp,
          fun u v huv ↦ (huv (Subsingleton.elim u v)).elim⟩
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨cancelAssignEquiv, fun α ↦ ?_, fun σ _ ↦ ?_⟩
    · rw [Unique.eq_default α]
      have hdef : (default : UnknownEdge cancellationKnownNonzeroNetwork) = cancelUnknownEdge := rfl
      rw [hdef]
      have hexc :
          cancellationKnownNonzeroNetwork.excNode (cancelAssignEquiv cancelUnknownEdge).1 = 0 :=
        cancel_excNode
      have hmeas :
          cancellationKnownNonzeroNetwork.measNode (cancelAssignEquiv cancelUnknownEdge).2 = 3 :=
        cancel_measNode
      rw [hexc, hmeas]
      exact ⟨hw00, hw13⟩
    · ext x : 1
      exact Subsingleton.elim _ _
  · refine ⟨fun _ ↦ (0 : Fin 1), hvdp_exc (fun _ ↦ (0 : Fin 1)), fun σB _ ↦ ?_⟩
    funext x
    exact Subsingleton.elim (σB x) (0 : Fin 1)
  · refine ⟨fun _ ↦ (0 : Fin 1), hvdp_meas (fun _ ↦ (0 : Fin 1)), fun σC _ ↦ ?_⟩
    funext x
    exact Subsingleton.elim (σC x) (0 : Fin 1)
  · refine ⟨fun _ ↦ ((0 : Fin 1), (0 : Fin 1)),
      ⟨hvdp_exc (fun _ ↦ (0 : Fin 1)), hvdp_meas (fun _ ↦ (0 : Fin 1))⟩, fun σ _ ↦ ?_⟩
    funext x
    exact Prod.ext (Subsingleton.elim (σ x).1 (0 : Fin 1))
      (Subsingleton.elim (σ x).2 (0 : Fin 1))
  · intro hgen
    rw [isGenericallyDecoupledIdentifiable_iff_almostAllOn_fullRank] at hgen
    obtain ⟨p, hp⟩ := hgen.exists
    have hK0 : decoupledIdentifiabilityMatrix cancellationKnownNonzeroNetwork
        (cancellationKnownNonzeroNetwork.networkMatrix cancellationKnownWeights (p ∘ Sum.inl))
        (cancellationKnownNonzeroNetwork.networkMatrix cancellationKnownWeights
          (p ∘ Sum.inr)) = 0 := by
      ext ⟨b, c⟩ α
      fin_cases b
      fin_cases c
      rw [Unique.eq_default α]
      obtain ⟨_, hT1⟩ := cancel_transferMatrix (p ∘ Sum.inl)
      rw [decoupledIdentifiabilityMatrix_apply, hT1]
      have hmeas : ∀ c' : Fin 1, cancellationKnownNonzeroNetwork.measNode c' = 3 := fun _ ↦ rfl
      rw [hmeas]
      have h31 : cancelInvMatrix ((p ∘ Sum.inl) cancelUnknownEdge) 3 1 = 0 := rfl
      change transferMatrix
          (cancellationKnownNonzeroNetwork.networkMatrix cancellationKnownWeights (p ∘ Sum.inr))
          cancelUnknownEdge.1.1 _ *
          cancelInvMatrix ((p ∘ Sum.inl) cancelUnknownEdge) 3 1 = 0
      rw [h31, mul_zero]
    have hrk := hp.2
    rw [hK0, Matrix.rank_zero, Fintype.card_unique] at hrk
    exact zero_ne_one hrk.2

end FixedKnownNonzero

end Papers.arxiv_2110_00126
