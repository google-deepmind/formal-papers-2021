/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Taner Cokyasar,
   Jeffrey Larson, Monique Stinson, "Joint Routing of Conventional and Range-Extended Electric
   Vehicles in a Large Metropolitan Network", arXiv:2112.12769v2,
   https://arxiv.org/abs/2112.12769, DOI: https://doi.org/10.1016/j.trc.2022.103830. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12769.NgRoutes

/-!
# Proposition 1 Counterexample under the Three-Arc Triangle Inequality

Self-contained `n = 6` (`Fin 8`) counterexample demonstrating that Proposition 1 of Section 4.2
requires the full path-level triangle inequality `HasPathTriangleIneq` rather than the weaker
three-arc inequality `HasArcTriangleIneq` from Subramanyam, Cokyasar, Larson, and Stinson,
*Joint Routing of Conventional and Range-Extended Electric Vehicles in a Large Metropolitan
Network* (`arXiv:2112.12769v2`, `content.tex`).

## Main declarations

- `prop1CounterexAdj`, `prop1CounterexDistNat`, `prop1CounterexNetwork`:
  sparse 8-vertex directed acyclic REEVRP instance (`0` origin, `7` destination, `1..6` customers).
- `prop1CounterexNetwork_isWellFormed`: proof of standing well-formedness.
- `prop1CounterexNetwork_hasArcTriangleIneq`: proof of the three-arc triangle inequality
  (`2 ≤ 1 + 1` on the unique triangle `(0, 1, 2)`).
- `prop1CounterexNetwork_not_hasPathTriangleIneq`: refutation of `HasPathTriangleIneq`
  via the 3-arc path `[3, 4, 5, 7]` of length `3 < 5 = d_{3, 7}`.
- `prop1Counterex_isReevrpSolution`: feasible two-hybrid-vehicle REEVRP solution
  `([0, 6, 4, 5, 7], [0, 1, 2, 3, 7])`.
- `prop1CounterexLam`, `prop1CounterexLam_violates_ipec`: explicit violation of
  `(eq:ipec)` at shortcut route `p = [0, 1, 2, 3, 4, 5, 7]` (`6 > 5`) by the induced two-route
  `.nonEV` assignment.
- `prop1Counterex_not_exists_setPartLPFeasible`,
  `prop1Counterex_not_exists_setPartFeasible`: strongest LP and IP infeasibility proofs for
  every `ng : NgSets 6`.

## Source correspondence

- `content.tex`: Section 4.2, Proposition 1 proof (line 373) and
  formulation `\label{eq:model}` (`\label{eq:degrees}`–`\label{eq:binarity}`).

## Formalization Notes

- Proposition 1 in `content.tex` states the triangle inequality generically without distinguishing
  three-arc `HasArcTriangleIneq` from path-level `HasPathTriangleIneq`. On sparse digraphs,
  `HasArcTriangleIneq` alone permits `d_{3, 7} = 5 > 3 = d_{3, 4} + d_{4, 5} + d_{5, 7}`, making
  `(eq:model)` infeasible (`prop1Counterex_not_exists_setPartLPFeasible`) even though a feasible
  REEVRP solution exists (`prop1Counterex_isReevrpSolution`).
-/

@[expose] public section

namespace Papers.arxiv_2112_12769

section PropositionOneCounterexample

/-- Directed adjacency relation on `Fin 8` for the `n = 6` Proposition 1 counterexample:
a sparse DAG with arcs `(0,6), (6,4), (4,5), (5,7), (0,1), (1,2), (2,3), (3,7), (3,4), (0,2)`. -/
def prop1CounterexAdj (i j : Fin 8) : Bool :=
  (i = 0 && j = 6) || (i = 6 && j = 4) || (i = 4 && j = 5) || (i = 5 && j = 7) ||
  (i = 0 && j = 1) || (i = 1 && j = 2) || (i = 2 && j = 3) || (i = 3 && j = 7) ||
  (i = 3 && j = 4) || (i = 0 && j = 2)

/-- Definitional unfolding of `prop1CounterexAdj`. -/
lemma prop1CounterexAdj_def (i j : Fin 8) : prop1CounterexAdj i j =
    ((i = 0 && j = 6) || (i = 6 && j = 4) || (i = 4 && j = 5) || (i = 5 && j = 7) ||
     (i = 0 && j = 1) || (i = 1 && j = 2) || (i = 2 && j = 3) || (i = 3 && j = 7) ||
     (i = 3 && j = 4) || (i = 0 && j = 2)) := rfl

/-- Natural-number edge weights for `prop1CounterexNetwork`. -/
def prop1CounterexDistNat (i j : Fin 8) : ℕ :=
  if i = 0 ∧ j = 6 then 3
  else if i = 6 ∧ j = 4 then 3
  else if i = 3 ∧ j = 7 then 5
  else if i = 0 ∧ j = 2 then 2
  else 1

/-- Definitional unfolding of `prop1CounterexDistNat`. -/
lemma prop1CounterexDistNat_def (i j : Fin 8) : prop1CounterexDistNat i j =
    (if i = 0 ∧ j = 6 then 3
     else if i = 6 ∧ j = 4 then 3
     else if i = 3 ∧ j = 7 then 5
     else if i = 0 ∧ j = 2 then 2
     else 1) := rfl

/-- Sparse `n = 6` (`Fin 8`) well-formed REEVRP network satisfying `HasArcTriangleIneq` while
violating `HasPathTriangleIneq`, causing `setPartLamOfSolution` to violate `(eq:ipec)` and making
the set partitioning LP relaxation `(eq:model)` infeasible for every `ng : NgSets 6`. -/
def prop1CounterexNetwork : ReevrpNetwork 6 where
  graph := ⟨fun i j ↦ prop1CounterexAdj i j = true⟩
  demand i := if i = 0 ∨ i = 7 then 0 else 1
  serviceTime _ := 0
  travelTime i j := (prop1CounterexDistNat i j : ℝ)
  dist i j := (prop1CounterexDistNat i j : ℝ)
  fleetAvail | .hybrid => 2 | .conventional => 0
  capacity := 5
  maxWorkTime := 10
  evRange := 6
  costEV := 1
  costNonEV := 2
  costCV := 3

/-- Decidability instance for adjacency in `prop1CounterexNetwork.graph`. -/
local instance instDecidableRelProp1CounterexAdj :
    DecidableRel prop1CounterexNetwork.graph.Adj := fun i j ↦
  inferInstanceAs (Decidable (prop1CounterexAdj i j = true))

/-- `prop1CounterexNetwork` satisfies every standing well-formedness condition of `IsWellFormed`. -/
theorem prop1CounterexNetwork_isWellFormed : prop1CounterexNetwork.IsWellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; revert i hi; decide
  · change prop1CounterexAdj (originDepot 6) (destDepot 6) ≠ true; decide
  · intro i hi
    have h0 : i ≠ 0 := by simpa [originDepot_def] using (mem_customerNodes_iff.mp hi).1
    have h7 : i ≠ 7 := by simpa [destDepot_def, Fin.last] using (mem_customerNodes_iff.mp hi).2
    change (if i = 0 ∨ i = 7 then (0 : ℝ) else 1) > 0
    simp [h0, h7]
  · change (if (originDepot 6) = 0 ∨ (originDepot 6) = 7 then (0 : ℝ) else 1) = 0
    simp [originDepot_def]
  · change (if (destDepot 6) = 0 ∨ (destDepot 6) = 7 then (0 : ℝ) else 1) = 0
    simp [destDepot_def, Fin.last]
  · intro _; change (0 : ℝ) ≤ 0; norm_num
  · rfl
  · rfl
  · intro i j _
    have hpos : 0 < prop1CounterexDistNat i j := by
      rw [prop1CounterexDistNat_def]; split_ifs <;> omega
    exact ⟨Nat.cast_pos.mpr hpos, Nat.cast_pos.mpr hpos⟩
  · change (0 : ℝ) < 5; norm_num
  · change (0 : ℝ) < 10; norm_num
  · change (0 : ℝ) ≤ 6; norm_num
  · change (1 : ℝ) < 2; norm_num
  · change (2 : ℝ) ≤ 3; norm_num

/-- `prop1CounterexNetwork` satisfies the three-arc triangle inequality `HasArcTriangleIneq`
(the unique three-arc triangle `(0, 1, 2)` satisfies `2 ≤ 1 + 1`). -/
theorem prop1CounterexNetwork_hasArcTriangleIneq : prop1CounterexNetwork.HasArcTriangleIneq := by
  intro i j k hij hjk hik
  have hnat :
      prop1CounterexDistNat i k ≤ prop1CounterexDistNat i j + prop1CounterexDistNat j k := by
    revert i j k hij hjk hik; decide
  change (prop1CounterexDistNat i k : ℝ) ≤
    (prop1CounterexDistNat i j : ℝ) + (prop1CounterexDistNat j k : ℝ)
  exact_mod_cast hnat

/-- `prop1CounterexNetwork` fails the path triangle inequality `HasPathTriangleIneq`: the chain
`[3, 4, 5, 7]` has distance `3` while arc `(3, 7)` has distance `5`. -/
theorem prop1CounterexNetwork_not_hasPathTriangleIneq :
    ¬ prop1CounterexNetwork.HasPathTriangleIneq := by
  intro h
  have hchain : ([3, 4, 5, 7] : List (Fin 8)).IsChain prop1CounterexNetwork.graph.Adj :=
    .cons_cons (by decide) (.cons_cons (by decide) (.cons_cons (by decide) (.singleton 7)))
  have hle := @h [3, 4, 5, 7] 3 7 hchain rfl (by decide)
    (by decide : prop1CounterexNetwork.graph.Adj 3 7)
  have hdist : pathDist prop1CounterexNetwork [3, 4, 5, 7] = 3 := by
    simp only [pathDist_cons_cons, pathDist_singleton]
    norm_num [prop1CounterexNetwork, prop1CounterexDistNat_def]
  have h37 : prop1CounterexNetwork.dist 3 7 = 5 := by
    norm_num [prop1CounterexNetwork, prop1CounterexDistNat_def]
  linarith

/-- First route `r₁ = [0, 6, 4, 5, 7]` (`dist = 8 > 6`) in the Proposition 1 counterexample. -/
def prop1CounterexRoute1 : List (Fin 8) := [0, 6, 4, 5, 7]
/-- Second route `r₂ = [0, 1, 2, 3, 7]` (`dist = 8 > 6`) in the Proposition 1 counterexample. -/
def prop1CounterexRoute2 : List (Fin 8) := [0, 1, 2, 3, 7]
/-- Shortcut route `p = [0, 1, 2, 3, 4, 5, 7]` (`dist = 6 ≤ 6`, `demand = 5 ≤ 5`). -/
def prop1CounterexShortcut : List (Fin 8) := [0, 1, 2, 3, 4, 5, 7]
private def prop1CounterexQ1 : List (Fin 8) := [0, 2, 3, 4, 5, 7]
private def prop1CounterexQ2 : List (Fin 8) := [0, 2, 3, 7]

private lemma prop1CounterexRoute1_isRoute :
    prop1CounterexNetwork.IsRoute prop1CounterexRoute1 := by
  refine ⟨⟨by decide, rfl, rfl, ?_, ?_⟩, by decide, ?_, ?_⟩
  · intro v hv; revert v hv; decide
  · exact .cons_cons (by decide) (.cons_cons (by decide)
      (.cons_cons (by decide) (.cons_cons (by decide) (.singleton 7))))
  · change pathDemand prop1CounterexNetwork [0, 6, 4, 5, 7] ≤ 5
    simp only [pathDemand_cons, pathDemand_nil]
    norm_num [prop1CounterexNetwork]
  · change pathDuration prop1CounterexNetwork [0, 6, 4, 5, 7] ≤ 10
    simp only [pathDuration_cons_cons, pathDuration_singleton]
    norm_num [prop1CounterexNetwork, prop1CounterexDistNat_def]

private lemma prop1CounterexRoute2_isRoute :
    prop1CounterexNetwork.IsRoute prop1CounterexRoute2 := by
  refine ⟨⟨by decide, rfl, rfl, ?_, ?_⟩, by decide, ?_, ?_⟩
  · intro v hv; revert v hv; decide
  · exact .cons_cons (by decide) (.cons_cons (by decide)
      (.cons_cons (by decide) (.cons_cons (by decide) (.singleton 7))))
  · change pathDemand prop1CounterexNetwork [0, 1, 2, 3, 7] ≤ 5
    simp only [pathDemand_cons, pathDemand_nil]
    norm_num [prop1CounterexNetwork]
  · change pathDuration prop1CounterexNetwork [0, 1, 2, 3, 7] ≤ 10
    simp only [pathDuration_cons_cons, pathDuration_singleton]
    norm_num [prop1CounterexNetwork, prop1CounterexDistNat_def]

private lemma prop1CounterexShortcut_isRoute :
    prop1CounterexNetwork.IsRoute prop1CounterexShortcut := by
  refine ⟨⟨by decide, rfl, rfl, ?_, ?_⟩, by decide, ?_, ?_⟩
  · intro v hv; revert v hv; decide
  · exact .cons_cons (by decide) (.cons_cons (by decide) (.cons_cons (by decide)
      (.cons_cons (by decide) (.cons_cons (by decide) (.cons_cons (by decide) (.singleton 7))))))
  · change pathDemand prop1CounterexNetwork [0, 1, 2, 3, 4, 5, 7] ≤ 5
    simp only [pathDemand_cons, pathDemand_nil]
    norm_num [prop1CounterexNetwork]
  · change pathDuration prop1CounterexNetwork [0, 1, 2, 3, 4, 5, 7] ≤ 10
    simp only [pathDuration_cons_cons, pathDuration_singleton]
    norm_num [prop1CounterexNetwork, prop1CounterexDistNat_def]

/-- Two-route hybrid REEVRP assignment `([0, 6, 4, 5, 7], [0, 1, 2, 3, 7])`. -/
def prop1CounterexRoutes : Fin 2 → List (Fin 8)
  | ⟨0, _⟩ => prop1CounterexRoute1
  | ⟨1, _⟩ => prop1CounterexRoute2

/-- Hybrid-only fleet for `prop1CounterexRoutes`. -/
def prop1CounterexFleet : Fin 2 → VehicleType := fun _ ↦ .hybrid

/-- `(prop1CounterexRoutes, prop1CounterexFleet)` is a feasible REEVRP solution on
`prop1CounterexNetwork`. -/
theorem prop1Counterex_isReevrpSolution :
    prop1CounterexNetwork.IsReevrpSolution 2 prop1CounterexRoutes prop1CounterexFleet := by
  refine ⟨fun f ↦ by
      fin_cases f; exacts [prop1CounterexRoute1_isRoute, prop1CounterexRoute2_isRoute],
    ?_, fun k ↦ ?_⟩
  · intro i hi; rw [Fin.sum_univ_two]
    have h0 : i ≠ 0 := by simpa [originDepot_def] using (mem_customerNodes_iff.mp hi).1
    have h7 : i ≠ 7 := by simpa [destDepot_def, Fin.last] using (mem_customerNodes_iff.mp hi).2
    fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h7 | decide
  · cases k
    · exact (Finset.card_le_univ _).trans (by decide)
    · simp [prop1CounterexFleet]

private lemma pathDist_prop1CounterexRoute1 :
    pathDist prop1CounterexNetwork prop1CounterexRoute1 = 8 := by
  change pathDist prop1CounterexNetwork [0, 6, 4, 5, 7] = 8
  simp only [pathDist_cons_cons, pathDist_singleton]
  norm_num [prop1CounterexNetwork, prop1CounterexDistNat_def]

private lemma pathDist_prop1CounterexRoute2 :
    pathDist prop1CounterexNetwork prop1CounterexRoute2 = 8 := by
  change pathDist prop1CounterexNetwork [0, 1, 2, 3, 7] = 8
  simp only [pathDist_cons_cons, pathDist_singleton]
  norm_num [prop1CounterexNetwork, prop1CounterexDistNat_def]

private lemma pathDist_prop1CounterexShortcut :
    pathDist prop1CounterexNetwork prop1CounterexShortcut = 6 := by
  change pathDist prop1CounterexNetwork [0, 1, 2, 3, 4, 5, 7] = 6
  simp only [pathDist_cons_cons, pathDist_singleton]
  norm_num [prop1CounterexNetwork, prop1CounterexDistNat_def]

/-- Explicit Proposition-1 induced assignment on `prop1CounterexNetwork` placing
`prop1CounterexRoute1` (`[0, 6, 4, 5, 7]`) and `prop1CounterexRoute2` (`[0, 1, 2, 3, 7]`) in
`.nonEV` mode (`δ = 8 > 6`). -/
noncomputable def prop1CounterexLam (r : List (Fin 8)) (k : ExtendedVehicleType) : ℝ := by
  classical
  exact if (r = prop1CounterexRoute1 ∨ r = prop1CounterexRoute2) ∧ k = .nonEV then 1 else 0

/-- Definitional unfolding of `prop1CounterexLam`. -/
lemma prop1CounterexLam_def (r : List (Fin 8)) (k : ExtendedVehicleType) :
    prop1CounterexLam r k = by
      classical
      exact if (r = prop1CounterexRoute1 ∨ r = prop1CounterexRoute2) ∧ k = .nonEV then 1 else 0 :=
  rfl

/-- `prop1CounterexLam` violates `(eq:ipec)` at `prop1CounterexShortcut` (`6 > 5`), showing that
Proposition 1's induced assignment fails without `HasPathTriangleIneq`. -/
theorem prop1CounterexLam_violates_ipec (ng : NgSets 6) :
    ¬ prop1CounterexNetwork.IsSetPartFeasible ng prop1CounterexNetwork_isWellFormed
      prop1CounterexLam := by
  intro hfeas
  have hsh_dist : pathDist prop1CounterexNetwork prop1CounterexShortcut ≤
      prop1CounterexNetwork.evRange := by
    rw [pathDist_prop1CounterexShortcut]; change (6 : ℝ) ≤ 6; norm_num
  have hipec := hfeas.ipec prop1CounterexShortcut_isRoute hsh_dist
  let S := ngRouteFinset prop1CounterexNetwork_isWellFormed ng
  have hr1_mem : prop1CounterexRoute1 ∈ S :=
    route_mem_ngRouteFinset prop1CounterexNetwork_isWellFormed ng prop1CounterexRoute1_isRoute
  have hr2_mem : prop1CounterexRoute2 ∈ S :=
    route_mem_ngRouteFinset prop1CounterexNetwork_isWellFormed ng prop1CounterexRoute2_isRoute
  have hr1_ne_hr2 : prop1CounterexRoute1 ≠ prop1CounterexRoute2 := by decide
  have hsum_e : ∀ e : Fin 8 × Fin 8, (∑ r ∈ S,
      (arcVisits e.1 e.2 r : ℝ) * prop1CounterexLam r .nonEV) =
      (arcVisits e.1 e.2 prop1CounterexRoute1 : ℝ) +
        (arcVisits e.1 e.2 prop1CounterexRoute2 : ℝ) := by
    intro e
    have hzero : ∀ r ∈ S, r ∉ ({prop1CounterexRoute1, prop1CounterexRoute2} :
        Finset (List (Fin 8))) →
        (arcVisits e.1 e.2 r : ℝ) * prop1CounterexLam r .nonEV = 0 := by
      intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      classical
      have hl : prop1CounterexLam r .nonEV = 0 := by
        rw [prop1CounterexLam_def]
        simp [hr.1, hr.2]
      rw [hl, mul_zero]
    have hsub : ({prop1CounterexRoute1, prop1CounterexRoute2} : Finset (List (Fin 8))) ⊆ S := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl; exacts [hr1_mem, hr2_mem]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hr1_ne_hr2]
    have hl1 : prop1CounterexLam prop1CounterexRoute1 .nonEV = 1 := by
      rw [prop1CounterexLam_def]; simp
    have hl2 : prop1CounterexLam prop1CounterexRoute2 .nonEV = 1 := by
      rw [prop1CounterexLam_def]; simp
    rw [hl1, hl2, mul_one, mul_one]
  rw [show (∑ e ∈ pathClosureArcs prop1CounterexNetwork prop1CounterexShortcut,
      ∑ r ∈ ngRouteFinset prop1CounterexNetwork_isWellFormed ng,
        (arcVisits e.1 e.2 r : ℝ) * prop1CounterexLam r .nonEV) =
      ∑ e ∈ pathClosureArcs prop1CounterexNetwork prop1CounterexShortcut,
        ((arcVisits e.1 e.2 prop1CounterexRoute1 : ℝ) +
          (arcVisits e.1 e.2 prop1CounterexRoute2 : ℝ)) from
    Finset.sum_congr rfl fun e _ ↦ hsum_e e] at hipec
  have hsub : ({(4, 5), (5, 7), (0, 1), (1, 2), (2, 3), (3, 7)} :
      Finset (Fin 8 × Fin 8)) ⊆ pathClosureArcs prop1CounterexNetwork prop1CounterexShortcut := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [mem_pathClosureArcs_iff]
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have h6_nat : 6 ≤ ∑ e ∈ ({(4, 5), (5, 7), (0, 1), (1, 2), (2, 3), (3, 7)} :
      Finset (Fin 8 × Fin 8)),
      (arcVisits e.1 e.2 prop1CounterexRoute1 + arcVisits e.1 e.2 prop1CounterexRoute2) := by
    decide
  have h6 : (6 : ℝ) ≤ ∑ e ∈ ({(4, 5), (5, 7), (0, 1), (1, 2), (2, 3), (3, 7)} :
      Finset (Fin 8 × Fin 8)),
      ((arcVisits e.1 e.2 prop1CounterexRoute1 : ℝ) +
        (arcVisits e.1 e.2 prop1CounterexRoute2 : ℝ)) := by
    exact_mod_cast h6_nat
  have hsum_le : (∑ e ∈ ({(4, 5), (5, 7), (0, 1), (1, 2), (2, 3), (3, 7)} :
      Finset (Fin 8 × Fin 8)),
      ((arcVisits e.1 e.2 prop1CounterexRoute1 : ℝ) +
        (arcVisits e.1 e.2 prop1CounterexRoute2 : ℝ))) ≤
      ∑ e ∈ pathClosureArcs prop1CounterexNetwork prop1CounterexShortcut,
      ((arcVisits e.1 e.2 prop1CounterexRoute1 : ℝ) +
        (arcVisits e.1 e.2 prop1CounterexRoute2 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ add_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)
  have hrhs : ((arcPairs prop1CounterexShortcut).length : ℝ) - 1 = 5 := by
    rw [length_arcPairs]; change ((7 - 1 : ℕ) : ℝ) - 1 = 5; norm_num
  linarith

private lemma prop1Counterex_chain_7 {t : List (Fin 8)}
    (hc : (7 :: t).IsChain prop1CounterexNetwork.graph.Adj) : t = [] := by
  rcases t with _ | ⟨x, _⟩
  · rfl
  · exfalso
    have hadj : prop1CounterexAdj 7 x = true := hc.rel
    have hbot : ∀ y : Fin 8, prop1CounterexAdj 7 y ≠ true := by decide
    exact hbot x hadj

private lemma prop1Counterex_chain_5 {t : List (Fin 8)}
    (hc : (5 :: t).IsChain prop1CounterexNetwork.graph.Adj)
    (hlast : (5 :: t).getLast? = some 7) : t = [7] := by
  rcases t with _ | ⟨x, t'⟩
  · simp at hlast
  · have hadj : prop1CounterexAdj 5 x = true := hc.rel
    have h5 : ∀ y : Fin 8, prop1CounterexAdj 5 y = true → y = 7 := by decide
    have hx := h5 x hadj
    subst hx
    rw [prop1Counterex_chain_7 hc.tail]

private lemma prop1Counterex_chain_4 {t : List (Fin 8)}
    (hc : (4 :: t).IsChain prop1CounterexNetwork.graph.Adj)
    (hlast : (4 :: t).getLast? = some 7) : t = [5, 7] := by
  rcases t with _ | ⟨x, t'⟩
  · simp at hlast
  · have hadj : prop1CounterexAdj 4 x = true := hc.rel
    have h4 : ∀ y : Fin 8, prop1CounterexAdj 4 y = true → y = 5 := by decide
    have hx := h4 x hadj
    subst hx
    rw [prop1Counterex_chain_5 hc.tail (by simpa [List.getLast?_cons_cons] using hlast)]

private lemma prop1Counterex_chain_6 {t : List (Fin 8)}
    (hc : (6 :: t).IsChain prop1CounterexNetwork.graph.Adj)
    (hlast : (6 :: t).getLast? = some 7) : t = [4, 5, 7] := by
  rcases t with _ | ⟨x, t'⟩
  · simp at hlast
  · have hadj : prop1CounterexAdj 6 x = true := hc.rel
    have h6 : ∀ y : Fin 8, prop1CounterexAdj 6 y = true → y = 4 := by decide
    have hx := h6 x hadj
    subst hx
    rw [prop1Counterex_chain_4 hc.tail (by simpa [List.getLast?_cons_cons] using hlast)]

private lemma prop1Counterex_chain_3 {t : List (Fin 8)}
    (hc : (3 :: t).IsChain prop1CounterexNetwork.graph.Adj)
    (hlast : (3 :: t).getLast? = some 7) : t = [7] ∨ t = [4, 5, 7] := by
  rcases t with _ | ⟨x, t'⟩
  · simp at hlast
  · have hadj : prop1CounterexAdj 3 x = true := hc.rel
    have h3 : ∀ y : Fin 8, prop1CounterexAdj 3 y = true → y = 7 ∨ y = 4 := by decide
    rcases h3 x hadj with rfl | rfl
    · left; rw [prop1Counterex_chain_7 hc.tail]
    · right
      rw [prop1Counterex_chain_4 hc.tail (by simpa [List.getLast?_cons_cons] using hlast)]

private lemma prop1Counterex_chain_2 {t : List (Fin 8)}
    (hc : (2 :: t).IsChain prop1CounterexNetwork.graph.Adj)
    (hlast : (2 :: t).getLast? = some 7) : t = [3, 7] ∨ t = [3, 4, 5, 7] := by
  rcases t with _ | ⟨x, t'⟩
  · simp at hlast
  · have hadj : prop1CounterexAdj 2 x = true := hc.rel
    have h2 : ∀ y : Fin 8, prop1CounterexAdj 2 y = true → y = 3 := by decide
    have hx := h2 x hadj
    subst hx
    rcases prop1Counterex_chain_3 hc.tail (by simpa [List.getLast?_cons_cons] using hlast) with
      h3 | h3
    · left; rw [h3]
    · right; rw [h3]

private lemma prop1Counterex_chain_1 {t : List (Fin 8)}
    (hc : (1 :: t).IsChain prop1CounterexNetwork.graph.Adj)
    (hlast : (1 :: t).getLast? = some 7) : t = [2, 3, 7] ∨ t = [2, 3, 4, 5, 7] := by
  rcases t with _ | ⟨x, t'⟩
  · simp at hlast
  · have hadj : prop1CounterexAdj 1 x = true := hc.rel
    have h1 : ∀ y : Fin 8, prop1CounterexAdj 1 y = true → y = 2 := by decide
    have hx := h1 x hadj
    subst hx
    rcases prop1Counterex_chain_2 hc.tail (by simpa [List.getLast?_cons_cons] using hlast) with
      h2 | h2
    · left; rw [h2]
    · right; rw [h2]

private lemma prop1Counterex_isDepotPath_mem {r : List (Fin 8)}
    (hr : prop1CounterexNetwork.IsDepotPath r) :
    r = prop1CounterexRoute1 ∨ r = prop1CounterexRoute2 ∨ r = prop1CounterexShortcut ∨
      r = prop1CounterexQ1 ∨ r = prop1CounterexQ2 := by
  have heq := hr.eq_cons_append_singleton
  have heq0 : r = 0 :: (pathInterior r ++ [7]) := by
    simpa [originDepot_def, destDepot_def, Fin.last] using heq
  have hc : (0 :: (pathInterior r ++ [7])).IsChain prop1CounterexNetwork.graph.Adj :=
    heq0 ▸ hr.isChain
  have hlast : (0 :: (pathInterior r ++ [7])).getLast? = some 7 := heq0 ▸ hr.getLast_eq
  rcases hpi : pathInterior r with _ | ⟨x, m'⟩
  · exact absurd hpi hr.pathInterior_ne_nil
  · rw [hpi] at hc hlast
    have hc_cons : (0 :: x :: (m' ++ [7])).IsChain prop1CounterexNetwork.graph.Adj := by
      simpa [List.cons_append] using hc
    have hlast_cons : (0 :: x :: (m' ++ [7])).getLast? = some 7 := by
      simpa [List.cons_append] using hlast
    have hadj : prop1CounterexAdj 0 x = true := hc_cons.rel
    have h0 : ∀ y : Fin 8, prop1CounterexAdj 0 y = true → y = 6 ∨ y = 1 ∨ y = 2 := by decide
    have htlast : (x :: (m' ++ [7])).getLast? = some 7 := by
      simpa [List.getLast?_cons_cons] using hlast_cons
    have htail_eq : r = 0 :: x :: (m' ++ [7]) := by
      rw [heq, hpi, originDepot_def, destDepot_def, Fin.last]; rfl
    rcases h0 x hadj with rfl | rfl | rfl
    · left
      have hm := prop1Counterex_chain_6 hc_cons.tail htlast
      rw [htail_eq, hm]; rfl
    · rcases prop1Counterex_chain_1 hc_cons.tail htlast with hm | hm
      · right; left; rw [htail_eq, hm]; rfl
      · right; right; left; rw [htail_eq, hm]; rfl
    · rcases prop1Counterex_chain_2 hc_cons.tail htlast with hm | hm
      · right; right; right; right; rw [htail_eq, hm]; rfl
      · right; right; right; left; rw [htail_eq, hm]; rfl

/-- **Strongest LP refutation**: on `prop1CounterexNetwork`, the LP relaxation of `(eq:model)` is
infeasible for every `ng : NgSets 6`. -/
theorem prop1Counterex_not_exists_setPartLPFeasible (ng : NgSets 6) :
    ¬ ∃ lam,
      prop1CounterexNetwork.IsSetPartLPFeasible ng prop1CounterexNetwork_isWellFormed lam := by
  rintro ⟨lam, hlam⟩
  let S := ngRouteFinset prop1CounterexNetwork_isWellFormed ng
  let U : Finset (List (Fin 8)) :=
    {prop1CounterexRoute1, prop1CounterexRoute2, prop1CounterexShortcut,
     prop1CounterexQ1, prop1CounterexQ2}
  have hS_sub_U : S ⊆ U := fun r hr ↦ by
    rcases prop1Counterex_isDepotPath_mem
        ((mem_ngRouteFinset_iff prop1CounterexNetwork_isWellFormed ng).mp hr).isDepotPath with
      rfl | rfl | rfl | rfl | rfl <;> simp [U]
  have hsum_U : ∀ (g : List (Fin 8) → ℝ), (∀ r ∉ S, g r = 0) →
      (∑ r ∈ S, g r) = g prop1CounterexRoute1 + g prop1CounterexRoute2 +
        g prop1CounterexShortcut + g prop1CounterexQ1 + g prop1CounterexQ2 := by
    intro g hg
    rw [Finset.sum_subset hS_sub_U fun r _ hrS ↦ hg r hrS]
    simp only [U]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    ring
  have hconv_zero : ∀ r, lam r .conventional = 0 := by
    intro r
    by_cases hr : r ∈ S
    · have hfl : (∑ r' ∈ S, lam r' .conventional) ≤ 0 := by
        simpa [S, prop1CounterexNetwork] using hlam.fleet_conventional_le
      have hle : lam r .conventional ≤ ∑ r' ∈ S, lam r' .conventional :=
        Finset.single_le_sum (fun r' hr' ↦ hlam.nonneg hr' .conventional) hr
      exact le_antisymm (hle.trans hfl) (hlam.nonneg hr .conventional)
    · exact hlam.support_subset hr .conventional
  have hr1_ev : lam prop1CounterexRoute1 .ev = 0 := by
    by_cases hr1 : prop1CounterexRoute1 ∈ S
    · exact hlam.ev_eq_zero hr1
        (by rw [pathDist_prop1CounterexRoute1]; change (6 : ℝ) < 8; norm_num)
    · exact hlam.support_subset hr1 .ev
  have hr2_ev : lam prop1CounterexRoute2 .ev = 0 := by
    by_cases hr2 : prop1CounterexRoute2 ∈ S
    · exact hlam.ev_eq_zero hr2
        (by rw [pathDist_prop1CounterexRoute2]; change (6 : ℝ) < 8; norm_num)
    · exact hlam.support_subset hr2 .ev
  have hsum_deg : ∀ (i : Fin 8) (k : ExtendedVehicleType),
      (∑ r ∈ S, (nodeVisits i r : ℝ) * lam r k) =
        (nodeVisits i prop1CounterexRoute1 : ℝ) * lam prop1CounterexRoute1 k +
        (nodeVisits i prop1CounterexRoute2 : ℝ) * lam prop1CounterexRoute2 k +
        (nodeVisits i prop1CounterexShortcut : ℝ) * lam prop1CounterexShortcut k +
        (nodeVisits i prop1CounterexQ1 : ℝ) * lam prop1CounterexQ1 k +
        (nodeVisits i prop1CounterexQ2 : ℝ) * lam prop1CounterexQ2 k := fun i k ↦
    hsum_U _ fun r hr ↦ by rw [hlam.support_subset hr k, mul_zero]
  have hnv6 : nodeVisits 6 prop1CounterexRoute1 = 1 ∧ nodeVisits 6 prop1CounterexRoute2 = 0 ∧
      nodeVisits 6 prop1CounterexShortcut = 0 ∧ nodeVisits 6 prop1CounterexQ1 = 0 ∧
      nodeVisits 6 prop1CounterexQ2 = 0 := by decide
  have hnv4 : nodeVisits 4 prop1CounterexRoute1 = 1 ∧ nodeVisits 4 prop1CounterexRoute2 = 0 ∧
      nodeVisits 4 prop1CounterexShortcut = 1 ∧ nodeVisits 4 prop1CounterexQ1 = 1 ∧
      nodeVisits 4 prop1CounterexQ2 = 0 := by decide
  have hnv1 : nodeVisits 1 prop1CounterexRoute1 = 0 ∧ nodeVisits 1 prop1CounterexRoute2 = 1 ∧
      nodeVisits 1 prop1CounterexShortcut = 1 ∧ nodeVisits 1 prop1CounterexQ1 = 0 ∧
      nodeVisits 1 prop1CounterexQ2 = 0 := by decide
  have hdeg6 := hlam.degrees (by decide : (6 : Fin 8) ∈ customerNodes 6)
  have hdeg4 := hlam.degrees (by decide : (4 : Fin 8) ∈ customerNodes 6)
  have hdeg1 := hlam.degrees (by decide : (1 : Fin 8) ∈ customerNodes 6)
  have h6 : lam prop1CounterexRoute1 .nonEV = 1 := by
    rw [sum_extendedVehicleType] at hdeg6
    change (∑ r ∈ S, (nodeVisits 6 r : ℝ) * lam r .ev) +
      (∑ r ∈ S, (nodeVisits 6 r : ℝ) * lam r .nonEV) +
      (∑ r ∈ S, (nodeVisits 6 r : ℝ) * lam r .conventional) = 1 at hdeg6
    rw [hsum_deg 6 .ev, hsum_deg 6 .nonEV, hsum_deg 6 .conventional,
      hnv6.1, hnv6.2.1, hnv6.2.2.1, hnv6.2.2.2.1, hnv6.2.2.2.2] at hdeg6
    simp only [hconv_zero, hr1_ev, Nat.cast_one, Nat.cast_zero, zero_mul, one_mul, mul_zero,
      add_zero, zero_add] at hdeg6
    exact hdeg6
  have h4 : lam prop1CounterexShortcut .ev = 0 ∧ lam prop1CounterexShortcut .nonEV = 0 := by
    rw [sum_extendedVehicleType] at hdeg4
    change (∑ r ∈ S, (nodeVisits 4 r : ℝ) * lam r .ev) +
      (∑ r ∈ S, (nodeVisits 4 r : ℝ) * lam r .nonEV) +
      (∑ r ∈ S, (nodeVisits 4 r : ℝ) * lam r .conventional) = 1 at hdeg4
    rw [hsum_deg 4 .ev, hsum_deg 4 .nonEV, hsum_deg 4 .conventional,
      hnv4.1, hnv4.2.1, hnv4.2.2.1, hnv4.2.2.2.1, hnv4.2.2.2.2] at hdeg4
    simp only [hconv_zero, hr1_ev, h6, Nat.cast_one, Nat.cast_zero, zero_mul, one_mul, mul_zero,
      add_zero, zero_add] at hdeg4
    have hs1 := hlam.nonneg_all prop1CounterexShortcut .ev
    have hs2 := hlam.nonneg_all prop1CounterexShortcut .nonEV
    have hq1 := hlam.nonneg_all prop1CounterexQ1 .ev
    have hq2 := hlam.nonneg_all prop1CounterexQ1 .nonEV
    exact ⟨by linarith, by linarith⟩
  have h1 : lam prop1CounterexRoute2 .nonEV = 1 := by
    rw [sum_extendedVehicleType] at hdeg1
    change (∑ r ∈ S, (nodeVisits 1 r : ℝ) * lam r .ev) +
      (∑ r ∈ S, (nodeVisits 1 r : ℝ) * lam r .nonEV) +
      (∑ r ∈ S, (nodeVisits 1 r : ℝ) * lam r .conventional) = 1 at hdeg1
    rw [hsum_deg 1 .ev, hsum_deg 1 .nonEV, hsum_deg 1 .conventional,
      hnv1.1, hnv1.2.1, hnv1.2.2.1, hnv1.2.2.2.1, hnv1.2.2.2.2] at hdeg1
    simp only [hconv_zero, hr2_ev, h4.1, h4.2, Nat.cast_one, Nat.cast_zero, zero_mul, one_mul,
      mul_zero, add_zero, zero_add] at hdeg1
    exact hdeg1
  have hipec := hlam.ipec prop1CounterexShortcut_isRoute
    (by rw [pathDist_prop1CounterexShortcut]; change (6 : ℝ) ≤ 6; norm_num)
  have hterm_ge : ∀ e ∈ pathClosureArcs prop1CounterexNetwork prop1CounterexShortcut,
      (arcVisits e.1 e.2 prop1CounterexRoute1 : ℝ) +
        (arcVisits e.1 e.2 prop1CounterexRoute2 : ℝ) ≤
        ∑ r ∈ S, (arcVisits e.1 e.2 r : ℝ) * lam r .nonEV := by
    intro e _
    rw [hsum_U _ fun r hr ↦ by rw [hlam.support_subset hr .nonEV, mul_zero]]
    rw [h6, h1, mul_one, mul_one]
    have hnon : 0 ≤ (arcVisits e.1 e.2 prop1CounterexShortcut : ℝ) *
        lam prop1CounterexShortcut .nonEV +
        (arcVisits e.1 e.2 prop1CounterexQ1 : ℝ) * lam prop1CounterexQ1 .nonEV +
        (arcVisits e.1 e.2 prop1CounterexQ2 : ℝ) * lam prop1CounterexQ2 .nonEV :=
      add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlam.nonneg_all _ .nonEV))
        (mul_nonneg (Nat.cast_nonneg _) (hlam.nonneg_all _ .nonEV)))
        (mul_nonneg (Nat.cast_nonneg _) (hlam.nonneg_all _ .nonEV))
    linarith
  have hsub : ({(4, 5), (5, 7), (0, 1), (1, 2), (2, 3), (3, 7)} :
      Finset (Fin 8 × Fin 8)) ⊆ pathClosureArcs prop1CounterexNetwork prop1CounterexShortcut := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [mem_pathClosureArcs_iff]
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have h6_nat : 6 ≤ ∑ e ∈ ({(4, 5), (5, 7), (0, 1), (1, 2), (2, 3), (3, 7)} :
      Finset (Fin 8 × Fin 8)),
      (arcVisits e.1 e.2 prop1CounterexRoute1 + arcVisits e.1 e.2 prop1CounterexRoute2) := by
    decide
  have h6_arcs : (6 : ℝ) ≤ ∑ e ∈ ({(4, 5), (5, 7), (0, 1), (1, 2), (2, 3), (3, 7)} :
      Finset (Fin 8 × Fin 8)),
      ((arcVisits e.1 e.2 prop1CounterexRoute1 : ℝ) +
        (arcVisits e.1 e.2 prop1CounterexRoute2 : ℝ)) := by
    exact_mod_cast h6_nat
  have hsum_le : (∑ e ∈ ({(4, 5), (5, 7), (0, 1), (1, 2), (2, 3), (3, 7)} :
      Finset (Fin 8 × Fin 8)),
      ((arcVisits e.1 e.2 prop1CounterexRoute1 : ℝ) +
        (arcVisits e.1 e.2 prop1CounterexRoute2 : ℝ))) ≤
      ∑ e ∈ pathClosureArcs prop1CounterexNetwork prop1CounterexShortcut,
      ((arcVisits e.1 e.2 prop1CounterexRoute1 : ℝ) +
        (arcVisits e.1 e.2 prop1CounterexRoute2 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hrhs : ((arcPairs prop1CounterexShortcut).length : ℝ) - 1 = 5 := by
    rw [length_arcPairs]; norm_num [prop1CounterexShortcut]
  have hcomb := h6_arcs.trans ((hsum_le.trans (Finset.sum_le_sum hterm_ge)).trans hipec)
  linarith

/-- Integer-program infeasibility corollary: on `prop1CounterexNetwork`, `(eq:model)` admits no
IP-feasible solution for any `ng : NgSets 6`. -/
theorem prop1Counterex_not_exists_setPartFeasible (ng : NgSets 6) :
    ¬ ∃ lam,
      prop1CounterexNetwork.IsSetPartFeasible ng prop1CounterexNetwork_isWellFormed lam :=
  fun ⟨lam, hlam⟩ ↦ prop1Counterex_not_exists_setPartLPFeasible ng ⟨lam, hlam.isSetPartLPFeasible⟩

end PropositionOneCounterexample

end Papers.arxiv_2112_12769
