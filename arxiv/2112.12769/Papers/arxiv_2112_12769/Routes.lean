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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2112_12769.Network

/-!
# REEVRP Routes, Flow Conservation, Nonlinear Path Costs, and Feasible Solutions

Formalization of depot paths, elementary vehicle routes, node and arc incidence counts, exact flow
conservation, nonlinear hybrid/conventional path costs, feasible REEVRP solutions, optimal
objective attainment, comparative-static monotonicity, and an explicit feasible witness on
`baselineDemoNetwork` from Subramanyam, Cokyasar, Larson, and Stinson,
*Joint Routing of Conventional and Range-Extended Electric Vehicles in a Large Metropolitan
Network* (`arXiv:2112.12769v2`, `content.tex`).

## Main declarations

- **Depot paths and routes**: `pathInterior`, `ReevrpNetwork.IsDepotPath`,
  `ReevrpNetwork.IsRoute`, `Route`, `finite_isDepotPath_of_length_le`,
  `finite_isRoute_set`, `exists_length_bound_of_capacity`,
  `exists_length_bound_of_duration`.
- **Incidence and flow conservation**: `nodeVisits`, `arcPairs`, `arcVisits`,
  `sum_arcPairs_eq_sum_arcVisits`, `sum_arcVisits_out_add_getLast`,
  `sum_arcVisits_in_add_head`,
  `ReevrpNetwork.IsDepotPath.sum_arcVisits_out_eq_nodeVisits`,
  `ReevrpNetwork.IsDepotPath.sum_arcVisits_in_eq_nodeVisits`.
- **Nonlinear path cost**: `pathCost`, `min_pathDist_add_max_sub_zero`,
  `pathCost_hybrid_of_le`, `pathCost_hybrid_of_gt`, `pathCost_hybrid_eq_max`,
  `pathCost_hybrid_le_conventional`, `pathCost_nonneg`,
  `pathCost_hybrid_antitone_evRange`, `pathCost_hybrid_le_of_evRange_le`.
- **Solutions, optimality, and witness**: `ReevrpNetwork.IsReevrpSolution`,
  `reevrpCost`, `reevrpObjImage`, `reevrpObjImage_finite`,
  `optReevrpCost`, `optReevrpCost_le_of_isReevrpSolution`,
  `exists_optimal_reevrpSolution`, `optReevrpCost_le_of_fleetAvail_le`,
  `optReevrpCost_le_of_evRange_le`, `optReevrpCost_le_of_capacity_le`,
  `optReevrpCost_le_of_maxWorkTime_le`, `reevrpCost_switch_to_hybrid_le`,
  `demoRoute0`, `demoRoute1`, `demoRoutes`, `demoFleet`,
  `demoFleetAllHybrid`, `baselineDemo_isReevrpSolution`,
  `baselineDemo_allHybrid_isReevrpSolution`, `baselineDemo_exists_optimal`.

## Source correspondence

- `content.tex`:
  - Section 4 (`\label{table:notation}`, lines 171–200) and Section 4.1 (`\label{sec:notation}`,
    lines 227–268): depot paths $\mathcal{P}$, path costs,
    routes (`\label{condition:elementary}`–`\label{condition:duration}`), solutions
    (`\label{condition:partition}`–`\label{condition:fleet-size}`).
  - Section 4.2 (lines 364–367): flow conservation; Section 5.2 (line 615): excess EV distance.
-/

@[expose] public section
namespace Papers.arxiv_2112_12769

/-! ### Depot paths and elementary routes -/
section DepotPathsAndRoutes
variable {n : ℕ}
/-- Interior vertex list obtained by dropping the origin and destination endpoints of `p`. -/
def pathInterior (p : List (Fin (n + 2))) : List (Fin (n + 2)) := p.tail.dropLast
/-- Definitional unfolding of `pathInterior`. -/
lemma pathInterior_def (p : List (Fin (n + 2))) : pathInterior p = p.tail.dropLast := rfl
@[simp, grind =] theorem pathInterior_nil : pathInterior (n := n) [] = [] := rfl
@[simp, grind =] theorem pathInterior_singleton (a : Fin (n + 2)) : pathInterior [a] = [] := rfl
@[simp, grind =] theorem pathInterior_pair (a b : Fin (n + 2)) : pathInterior [a, b] = [] := rfl
@[simp, grind =] theorem pathInterior_cons_append_singleton (a b : Fin (n + 2))
    (mid : List (Fin (n + 2))) : pathInterior (a :: (mid ++ [b])) = mid := by
  simp [pathInterior_def, List.dropLast_append_of_ne_nil]
/-- Length of `pathInterior p` is `p.length - 2`. -/
theorem length_pathInterior (p : List (Fin (n + 2))) :
    (pathInterior p).length = p.length - 2 := by
  rw [pathInterior_def, List.length_dropLast, List.length_tail]; omega
/-- The interior list `pathInterior p` is a sublist of `p`. -/
theorem pathInterior_sublist (p : List (Fin (n + 2))) : (pathInterior p).Sublist p :=
  (List.dropLast_sublist _).trans (List.tail_sublist p)
/-- A vertex list `p` belongs to `\mathcal{P}` when it has length at least `3`, starts at
`originDepot n`, ends at `destDepot n`, has only customer nodes in its interior, and forms a
directed chain in `N.graph`. -/
def ReevrpNetwork.IsDepotPath (N : ReevrpNetwork n) (p : List (Fin (n + 2))) : Prop :=
  3 ≤ p.length ∧ p.head? = some (originDepot n) ∧ p.getLast? = some (destDepot n) ∧
    (∀ v ∈ pathInterior p, v ∈ customerNodes n) ∧ p.IsChain N.graph.Adj
/-- Definitional unfolding of `ReevrpNetwork.IsDepotPath`. -/
lemma ReevrpNetwork.isDepotPath_def (N : ReevrpNetwork n) (p : List (Fin (n + 2))) :
    N.IsDepotPath p = (3 ≤ p.length ∧ p.head? = some (originDepot n) ∧
      p.getLast? = some (destDepot n) ∧ (∀ v ∈ pathInterior p, v ∈ customerNodes n) ∧
      p.IsChain N.graph.Adj) := rfl
@[simp, grind =] theorem ReevrpNetwork.isDepotPath_iff {N : ReevrpNetwork n}
    {p : List (Fin (n + 2))} : N.IsDepotPath p ↔ 3 ≤ p.length ∧
      p.head? = some (originDepot n) ∧ p.getLast? = some (destDepot n) ∧
      (∀ v ∈ pathInterior p, v ∈ customerNodes n) ∧ p.IsChain N.graph.Adj := Iff.rfl

namespace ReevrpNetwork.IsDepotPath
/-- Any depot path has at least `3` vertices. -/
theorem length_ge_three {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) : 3 ≤ p.length := hp.1
/-- Any depot path is nonempty. -/
theorem ne_nil {N : ReevrpNetwork n} {p : List (Fin (n + 2))} (hp : N.IsDepotPath p) :
    p ≠ [] := by intro h; have := hp.length_ge_three; simp [h] at this
/-- The head option of a depot path is `some (originDepot n)`. -/
theorem head_eq {N : ReevrpNetwork n} {p : List (Fin (n + 2))} (hp : N.IsDepotPath p) :
    p.head? = some (originDepot n) := hp.2.1
/-- The last-vertex option of a depot path is `some (destDepot n)`. -/
theorem getLast_eq {N : ReevrpNetwork n} {p : List (Fin (n + 2))} (hp : N.IsDepotPath p) :
    p.getLast? = some (destDepot n) := hp.2.2.1
/-- Every interior vertex of a depot path belongs to `customerNodes n`. -/
theorem mem_pathInterior {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) {v : Fin (n + 2)} (hv : v ∈ pathInterior p) :
    v ∈ customerNodes n := hp.2.2.2.1 v hv
/-- Consecutive vertices of a depot path are joined by arcs in `N.graph`. -/
theorem isChain {N : ReevrpNetwork n} {p : List (Fin (n + 2))} (hp : N.IsDepotPath p) :
    p.IsChain N.graph.Adj := hp.2.2.2.2
/-- Canonical decomposition of a depot path into origin depot, interior, and destination depot. -/
theorem eq_cons_append_singleton {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) : p = originDepot n :: (pathInterior p ++ [destDepot n]) := by
  rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · exact absurd rfl hp.ne_nil
  · have := hp.length_ge_three; simp at this
  · have := hp.length_ge_three; simp at this
  · have ha : a = originDepot n := by simpa using hp.head_eq
    have hne : b :: c :: t ≠ [] := List.cons_ne_nil b (c :: t)
    have hlast : (b :: c :: t).getLast hne = destDepot n := Option.some.inj <|
      (List.getLast?_eq_some_getLast hne).symm.trans (by
        simpa [List.getLast?_cons_cons] using hp.getLast_eq)
    have hsplit := (List.dropLast_append_getLast hne).symm
    rw [hlast] at hsplit
    have hp_eq : a :: b :: c :: t =
        originDepot n :: ((b :: c :: t).dropLast ++ [destDepot n]) := by rw [ha, ← hsplit]
    rwa [show pathInterior (a :: b :: c :: t) = (b :: c :: t).dropLast by
      rw [hp_eq, pathInterior_cons_append_singleton]]
/-- Every depot path has a nonempty interior. -/
theorem pathInterior_ne_nil {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) : pathInterior p ≠ [] := by
  intro h; have hlen := length_pathInterior p; have := hp.length_ge_three
  rw [h] at hlen; simp at hlen; omega
/-- Membership characterization for vertices of a depot path. -/
theorem mem_iff_eq_origin_or_dest_or_mem_pathInterior {N : ReevrpNetwork n}
    {p : List (Fin (n + 2))} (hp : N.IsDepotPath p) {v : Fin (n + 2)} :
    v ∈ p ↔ v = originDepot n ∨ v = destDepot n ∨ v ∈ pathInterior p := by
  conv_lhs => rw [hp.eq_cons_append_singleton]
  simp only [List.mem_cons, List.mem_append]; tauto
/-- For a customer node `v`, membership in a depot path reduces to membership in its interior. -/
theorem mem_pathInterior_iff_of_customer {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) {v : Fin (n + 2)} (hv : v ∈ customerNodes n) :
    v ∈ pathInterior p ↔ v ∈ p := by
  have hne := mem_customerNodes_iff.mp hv
  rw [hp.mem_iff_eq_origin_or_dest_or_mem_pathInterior]; simp [hne.1, hne.2]
/-- Every depot path visits at least one customer node. -/
theorem exists_customer_mem {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) : ∃ v ∈ customerNodes n, v ∈ p := by
  have hne := hp.pathInterior_ne_nil
  have hv_cust := hp.mem_pathInterior (List.head_mem hne)
  exact ⟨_, hv_cust, (hp.mem_pathInterior_iff_of_customer hv_cust).mp (List.head_mem hne)⟩
/-- On a well-formed network, depot path demand equals the demand summed over its interior. -/
theorem pathDemand_eq_interior {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) (hN : N.IsWellFormed) :
    pathDemand N p = pathDemand N (pathInterior p) := by
  conv_lhs => rw [hp.eq_cons_append_singleton]; simp [hN.demand_origin, hN.demand_dest]
/-- Every depot path on a well-formed network has strictly positive total travel distance. -/
theorem pathDist_pos {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) (hN : N.IsWellFormed) : 0 < pathDist N p :=
  Papers.arxiv_2112_12769.pathDist_pos N hp.isChain (by have := hp.length_ge_three; omega)
    fun _ _ h ↦ hN.dist_pos h
/-- Every depot path on a well-formed network has strictly positive total duration. -/
theorem pathDuration_pos {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) (hN : N.IsWellFormed) : 0 < pathDuration N p :=
  Papers.arxiv_2112_12769.pathDuration_pos N hp.isChain (by have := hp.length_ge_three; omega)
    (fun _ _ h ↦ hN.travelTime_pos h) hN.serviceTime_nonneg
/-- Every depot path on a well-formed network has strictly positive total demand. -/
theorem pathDemand_pos {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) (hN : N.IsWellFormed) : 0 < pathDemand N p := by
  obtain ⟨v, hvc, hvp⟩ := hp.exists_customer_mem
  exact pathDemand_pos_of_mem N (fun i _ ↦ hN.demand_nonneg i) hvp (hN.demand_pos hvc)
/-- A depot path is duplicate-free if and only if its interior is duplicate-free. -/
theorem nodup_iff_interior_nodup {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) : p.Nodup ↔ (pathInterior p).Nodup := by
  conv_lhs => rw [hp.eq_cons_append_singleton]
  have h0_mid : originDepot n ∉ pathInterior p := fun h ↦
    originDepot_not_mem_customerNodes n (hp.mem_pathInterior h)
  have hd_mid : destDepot n ∉ pathInterior p := fun h ↦
    destDepot_not_mem_customerNodes n (hp.mem_pathInterior h)
  rw [List.nodup_cons, List.nodup_append]
  simp only [List.mem_append, List.mem_singleton, not_or, List.nodup_singleton, and_true,
    h0_mid, not_false_eq_true, originDepot_ne_destDepot, true_and]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun a ha b hb heq ↦ hd_mid (by simp_all)⟩⟩
end ReevrpNetwork.IsDepotPath

/-- A vertex list `r` is a feasible elementary route in `\mathcal{R}` when it is a depot path
with distinct vertices whose demand and duration obey `N.capacity` and `N.maxWorkTime`. -/
def ReevrpNetwork.IsRoute (N : ReevrpNetwork n) (r : List (Fin (n + 2))) : Prop :=
  N.IsDepotPath r ∧ r.Nodup ∧ pathDemand N r ≤ N.capacity ∧ pathDuration N r ≤ N.maxWorkTime
/-- Definitional unfolding of `ReevrpNetwork.IsRoute`. -/
lemma ReevrpNetwork.isRoute_def (N : ReevrpNetwork n) (r : List (Fin (n + 2))) :
    N.IsRoute r = (N.IsDepotPath r ∧ r.Nodup ∧ pathDemand N r ≤ N.capacity ∧
      pathDuration N r ≤ N.maxWorkTime) := rfl
@[simp, grind =] theorem ReevrpNetwork.isRoute_iff {N : ReevrpNetwork n} {r : List (Fin (n + 2))} :
    N.IsRoute r ↔ N.IsDepotPath r ∧ r.Nodup ∧ pathDemand N r ≤ N.capacity ∧
      pathDuration N r ≤ N.maxWorkTime := Iff.rfl

namespace ReevrpNetwork.IsRoute
/-- Every feasible route is a depot path. -/
theorem isDepotPath {N : ReevrpNetwork n} {r : List (Fin (n + 2))}
    (hr : N.IsRoute r) : N.IsDepotPath r := hr.1
/-- Every feasible route visits each vertex at most once. -/
theorem nodup {N : ReevrpNetwork n} {r : List (Fin (n + 2))}
    (hr : N.IsRoute r) : r.Nodup := hr.2.1
/-- Every feasible route respects the vehicle carrying capacity `N.capacity`. -/
theorem demand_le {N : ReevrpNetwork n} {r : List (Fin (n + 2))}
    (hr : N.IsRoute r) : pathDemand N r ≤ N.capacity := hr.2.2.1
/-- Every feasible route respects the working-time limit `N.maxWorkTime`. -/
theorem duration_le {N : ReevrpNetwork n} {r : List (Fin (n + 2))}
    (hr : N.IsRoute r) : pathDuration N r ≤ N.maxWorkTime := hr.2.2.2
/-- Any feasible elementary route on `Fin (n + 2)` has length at most `n + 2`. -/
theorem length_le_add_two {N : ReevrpNetwork n} {r : List (Fin (n + 2))}
    (hr : N.IsRoute r) : r.length ≤ n + 2 := by simpa using hr.nodup.length_le_card
end ReevrpNetwork.IsRoute

/-- Subtype of feasible elementary routes of `N`. -/
abbrev Route (N : ReevrpNetwork n) := {r : List (Fin (n + 2)) // N.IsRoute r}
private def listLengthLeEquiv (n L : ℕ) :
    {p : List (Fin (n + 2)) // p.length ≤ L} ≃ Σ k : Fin (L + 1), Fin k.1 → Fin (n + 2) where
  toFun p := ⟨⟨p.1.length, Nat.lt_succ_of_le p.2⟩, fun i ↦ p.1[i.1]⟩
  invFun x := ⟨List.ofFn x.2, by simpa [List.length_ofFn] using Nat.le_of_lt_succ x.1.isLt⟩
  left_inv p := by ext1; exact List.ofFn_getElem
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, f⟩
    refine Sigma.ext (Fin.ext (by simp))
      (Function.hfunext (congrArg Fin (by simp)) fun i j hij ↦ ?_)
    simp [(Fin.heq_ext_iff (by simp)).mp hij]
/-- For every length bound `L`, there are only finitely many vertex lists in `Fin (n + 2)` of
length at most `L`. -/
theorem finite_isDepotPath_of_length_le (L : ℕ) :
    {p : List (Fin (n + 2)) | p.length ≤ L}.Finite :=
  @Set.toFinite _ _ (Finite.of_equiv _ (listLengthLeEquiv n L).symm)
/-- The set of all feasible elementary routes of `N` is finite. -/
theorem finite_isRoute_set (N : ReevrpNetwork n) : {r : List (Fin (n + 2)) | N.IsRoute r}.Finite :=
  (finite_isDepotPath_of_length_le (n := n) (n + 2)).subset fun _ hr ↦ hr.length_le_add_two
/-- Finite type instance on the subtype `Route N` of feasible elementary routes. -/
@[instance_reducible] noncomputable def fintypeRoute (N : ReevrpNetwork n) : Fintype (Route N) :=
  @Fintype.ofEquiv _ _
    (@Subtype.fintype {p : List (Fin (n + 2)) // p.length ≤ n + 2} (fun p ↦ N.IsRoute p.1)
      (Classical.decPred _)
      (@Fintype.ofFinite _ (finite_isDepotPath_of_length_le (n := n) (n + 2)).to_subtype))
    { toFun := fun p ↦ ⟨p.1.1, p.2⟩, invFun := fun r ↦ ⟨⟨r.1, r.2.length_le_add_two⟩, r.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
private lemma mul_le_pathDemand_of_forall {N : ReevrpNetwork n} (qMin : ℝ) (hq : 0 ≤ qMin) :
    ∀ {mid : List (Fin (n + 2))}, (∀ v ∈ mid, qMin ≤ N.demand v) →
      (mid.length : ℝ) * qMin ≤ pathDemand N mid
  | [], _ => by simp
  | a :: t, h => by
    have ha := h a List.mem_cons_self
    have iht := mul_le_pathDemand_of_forall qMin hq (mid := t)
      fun v hv ↦ h v (List.mem_cons_of_mem a hv)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, pathDemand_cons]
    linarith
/-- Under `N.IsWellFormed`, positive minimum customer demand yields a uniform length bound on all
capacity-feasible depot paths (including non-elementary paths). -/
theorem exists_length_bound_of_capacity {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    ∃ L : ℕ, ∀ p : List (Fin (n + 2)),
      N.IsDepotPath p → pathDemand N p ≤ N.capacity → p.length ≤ L := by
  obtain ⟨qMin, hqPos, hqLe⟩ := hN.demand_min_pos
  obtain ⟨K, hK⟩ := exists_nat_gt (N.capacity / qMin)
  refine ⟨K + 2, fun p hp hcap ↦ ?_⟩
  have hmul := mul_le_pathDemand_of_forall qMin hqPos.le (N := N) (mid := pathInterior p)
    fun v hv ↦ hqLe v (hp.mem_pathInterior hv)
  have hdiv : ((pathInterior p).length : ℝ) ≤ N.capacity / qMin :=
    (le_div_iff₀ hqPos).mpr (hmul.trans (hp.pathDemand_eq_interior hN ▸ hcap))
  have hlt : ((pathInterior p).length : ℕ) < K := by exact_mod_cast hdiv.trans_lt hK
  have hlen := length_pathInterior p; omega
private lemma mul_le_pathDuration_of_isChain {N : ReevrpNetwork n} (tMin : ℝ)
    (ht : ∀ i j, N.graph.Adj i j → tMin ≤ N.travelTime i j) (hs : ∀ i, 0 ≤ N.serviceTime i) :
    ∀ {p : List (Fin (n + 2))}, p.IsChain N.graph.Adj →
      ((p.length - 1 : ℕ) : ℝ) * tMin ≤ pathDuration N p
  | [], _ => by simp | [_], _ => by simp
  | a :: b :: t, hchain => by
    have ih := mul_le_pathDuration_of_isChain tMin ht hs (p := b :: t) hchain.tail
    have hab := ht a b hchain.rel; have hsa := hs a
    have hlen : ((a :: b :: t).length - 1 : ℕ) = ((b :: t).length - 1) + 1 := by simp
    rw [hlen, Nat.cast_add, Nat.cast_one, add_mul, one_mul, pathDuration_cons_cons]; linarith
/-- Under `N.IsWellFormed`, positive minimum arc travel time yields a uniform length bound on all
duration-feasible depot paths (including non-elementary paths). -/
theorem exists_length_bound_of_duration {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    ∃ L : ℕ, ∀ p : List (Fin (n + 2)),
      N.IsDepotPath p → pathDuration N p ≤ N.maxWorkTime → p.length ≤ L := by
  obtain ⟨tMin, htPos, htLe⟩ := hN.travelTime_min_pos
  obtain ⟨K, hK⟩ := exists_nat_gt (N.maxWorkTime / tMin)
  refine ⟨K + 1, fun p hp hdur ↦ ?_⟩
  have hmul := mul_le_pathDuration_of_isChain tMin htLe hN.serviceTime_nonneg hp.isChain
  have hdiv : ((p.length - 1 : ℕ) : ℝ) ≤ N.maxWorkTime / tMin :=
    (le_div_iff₀ htPos).mpr (hmul.trans hdur)
  have hlt : p.length - 1 < K := by exact_mod_cast hdiv.trans_lt hK
  omega
end DepotPathsAndRoutes

/-! ### Incidence counts and flow conservation -/
section IncidenceAndFlowConservation
variable {n : ℕ}

/-- Node visit multiplicity `\alpha_{ip}` counting occurrences of vertex `i` on list `p`. -/
def nodeVisits (i : Fin (n + 2)) (p : List (Fin (n + 2))) : ℕ := p.count i
/-- Definitional unfolding of `nodeVisits`. -/
lemma nodeVisits_def (i : Fin (n + 2)) (p : List (Fin (n + 2))) : nodeVisits i p = p.count i := rfl
@[simp, grind =] theorem nodeVisits_nil (i : Fin (n + 2)) : nodeVisits i [] = 0 := rfl
@[simp, grind =] theorem nodeVisits_cons (i a : Fin (n + 2)) (p : List (Fin (n + 2))) :
    nodeVisits i (a :: p) = nodeVisits i p + if a = i then 1 else 0 := by
  simp [nodeVisits_def, List.count_cons]
@[simp, grind =] theorem nodeVisits_append (i : Fin (n + 2)) (p₁ p₂ : List (Fin (n + 2))) :
    nodeVisits i (p₁ ++ p₂) = nodeVisits i p₁ + nodeVisits i p₂ := by
  simp [nodeVisits_def, List.count_append]
/-- `nodeVisits i p` vanishes if and only if `i` does not occur on `p`. -/
theorem nodeVisits_eq_zero_iff {i : Fin (n + 2)} {p : List (Fin (n + 2))} :
    nodeVisits i p = 0 ↔ i ∉ p := by rw [nodeVisits_def, List.count_eq_zero]
/-- `nodeVisits i p` is strictly positive if and only if `i` occurs on `p`. -/
theorem nodeVisits_pos_iff {i : Fin (n + 2)} {p : List (Fin (n + 2))} :
    0 < nodeVisits i p ↔ i ∈ p := by rw [nodeVisits_def, List.count_pos_iff]
/-- Every vertex on a duplicate-free list is visited at most once. -/
theorem nodeVisits_le_one_of_nodup {p : List (Fin (n + 2))} (hp : p.Nodup) (i : Fin (n + 2)) :
    nodeVisits i p ≤ 1 := (List.nodup_iff_count_le_one.mp hp) i
/-- On a duplicate-free list, `nodeVisits i p = 1` if and only if `i ∈ p`. -/
theorem nodeVisits_eq_one_iff_of_nodup {p : List (Fin (n + 2))} (hp : p.Nodup)
    {i : Fin (n + 2)} : nodeVisits i p = 1 ↔ i ∈ p := by
  rw [nodeVisits_def, hp.count]; split_ifs <;> simp_all
private lemma sum_count_customer_eq_length :
    ∀ {mid : List (Fin (n + 2))}, (∀ v ∈ mid, v ∈ customerNodes n) →
      (∑ i ∈ customerNodes n, mid.count i) = mid.length
  | [], _ => by simp
  | a :: t, h => by
    have ha := h a List.mem_cons_self
    have iht := sum_count_customer_eq_length (mid := t) fun v hv ↦ h v (List.mem_cons_of_mem a hv)
    have hcount : ∀ i, (a :: t).count i = t.count i + if a = i then 1 else 0 := fun i ↦ by
      simp [List.count_cons]
    simp_rw [hcount, Finset.sum_add_distrib, iht, Finset.sum_ite_eq, ha]; simp
/-- Summing `nodeVisits i p` over all customer nodes yields `(pathInterior p).length` for any
depot path `p`. -/
theorem ReevrpNetwork.IsDepotPath.sum_nodeVisits_customer_eq_length_interior
    {N : ReevrpNetwork n} {p : List (Fin (n + 2))} (hp : N.IsDepotPath p) :
    (∑ i ∈ customerNodes n, nodeVisits i p) = (pathInterior p).length := by
  have hterm : ∀ i ∈ customerNodes n, nodeVisits i p = (pathInterior p).count i := fun i hi ↦ by
    have hne := mem_customerNodes_iff.mp hi
    conv_lhs => rw [hp.eq_cons_append_singleton]
    simp [nodeVisits_def, hne.1.symm, hne.2.symm]
  rw [Finset.sum_congr rfl hterm]
  exact sum_count_customer_eq_length fun v hv ↦ hp.mem_pathInterior hv
/-- Ordered consecutive vertex pairs `(v_h, v_{h+1})` traversed along a list `p`. -/
def arcPairs : List (Fin (n + 2)) → List (Fin (n + 2) × Fin (n + 2))
  | [] => [] | [_] => [] | a :: b :: t => (a, b) :: arcPairs (b :: t)
@[simp, grind =] theorem arcPairs_nil : arcPairs (n := n) [] = [] := rfl
@[simp, grind =] theorem arcPairs_singleton (a : Fin (n + 2)) : arcPairs [a] = [] := rfl
@[simp, grind =] theorem arcPairs_cons_cons (a b : Fin (n + 2)) (t : List (Fin (n + 2))) :
    arcPairs (a :: b :: t) = (a, b) :: arcPairs (b :: t) := rfl
/-- Any pair occurring in `arcPairs p` is an arc of `N.graph` when `p` is an adjacency chain. -/
theorem mem_arcPairs_imp_adj {N : ReevrpNetwork n} :
    ∀ {p : List (Fin (n + 2))}, p.IsChain N.graph.Adj →
      ∀ {i j : Fin (n + 2)}, (i, j) ∈ arcPairs p → N.graph.Adj i j
  | [], _, _, _, h => by simp at h | [_], _, _, _, h => by simp at h
  | _ :: _ :: _, hp, _, _, h => by
    simp only [arcPairs_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hmem; exacts [hp.rel, mem_arcPairs_imp_adj hp.tail hmem]
/-- Number of consecutive pairs in `arcPairs p` equals `p.length - 1`. -/
theorem length_arcPairs : ∀ (p : List (Fin (n + 2))), (arcPairs p).length = p.length - 1
  | [] => rfl | [_] => rfl
  | _ :: b :: t => by simp [arcPairs_cons_cons, length_arcPairs (b :: t)]
private lemma fst_mem_of_mem_arcPairs :
    ∀ {p : List (Fin (n + 2))} {i j : Fin (n + 2)}, (i, j) ∈ arcPairs p → i ∈ p
  | [], _, _, h => by simp at h | [_], _, _, h => by simp at h
  | a :: _ :: _, _, _, h => by
    simp only [arcPairs_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hmem
    exacts [List.mem_cons_self, List.mem_cons_of_mem a (fst_mem_of_mem_arcPairs hmem)]
private lemma nodup_arcPairs_of_nodup :
    ∀ {p : List (Fin (n + 2))}, p.Nodup → (arcPairs p).Nodup
  | [], _ => List.nodup_nil | [_], _ => List.nodup_nil
  | _ :: _ :: _, hp => by
    rw [arcPairs_cons_cons, List.nodup_cons]
    exact ⟨fun hmem ↦ (List.nodup_cons.mp hp).1 (fst_mem_of_mem_arcPairs hmem),
      nodup_arcPairs_of_nodup (List.nodup_cons.mp hp).2⟩
/-- Arc traversal multiplicity `\beta_{ijp}` counting occurrences of `(i, j)` in `arcPairs p`. -/
def arcVisits (i j : Fin (n + 2)) (p : List (Fin (n + 2))) : ℕ := (arcPairs p).count (i, j)
/-- Definitional unfolding of `arcVisits`. -/
lemma arcVisits_def (i j : Fin (n + 2)) (p : List (Fin (n + 2))) :
    arcVisits i j p = (arcPairs p).count (i, j) := rfl
@[simp, grind =] theorem arcVisits_nil (i j : Fin (n + 2)) : arcVisits i j [] = 0 := rfl
@[simp, grind =] theorem arcVisits_singleton (i j a : Fin (n + 2)) : arcVisits i j [a] = 0 := rfl
@[simp, grind =] theorem arcVisits_cons_cons (i j a b : Fin (n + 2)) (t : List (Fin (n + 2))) :
    arcVisits i j (a :: b :: t) = arcVisits i j (b :: t) + if a = i ∧ b = j then 1 else 0 := by
  simp [arcVisits_def, List.count_cons, Prod.ext_iff]
/-- `arcVisits i j p` is strictly positive if and only if `(i, j) ∈ arcPairs p`. -/
theorem arcVisits_pos_iff {i j : Fin (n + 2)} {p : List (Fin (n + 2))} :
    0 < arcVisits i j p ↔ (i, j) ∈ arcPairs p := by rw [arcVisits_def, List.count_pos_iff]
/-- `arcVisits i j p` vanishes if and only if `(i, j) ∉ arcPairs p`. -/
theorem arcVisits_eq_zero_iff {i j : Fin (n + 2)} {p : List (Fin (n + 2))} :
    arcVisits i j p = 0 ↔ (i, j) ∉ arcPairs p := by rw [arcVisits_def, List.count_eq_zero]
/-- On an adjacency chain, pairs not joined by an arc of `N.graph` have zero `arcVisits`. -/
theorem arcVisits_eq_zero_of_not_adj {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : p.IsChain N.graph.Adj) {i j : Fin (n + 2)} (hnadj : ¬ N.graph.Adj i j) :
    arcVisits i j p = 0 := arcVisits_eq_zero_iff.mpr fun hmem ↦ hnadj (mem_arcPairs_imp_adj hp hmem)
/-- Every directed pair is traversed at most once on a duplicate-free list. -/
theorem arcVisits_le_one_of_nodup {p : List (Fin (n + 2))} (hp : p.Nodup)
    (i j : Fin (n + 2)) : arcVisits i j p ≤ 1 :=
  (List.nodup_iff_count_le_one.mp (nodup_arcPairs_of_nodup hp)) (i, j)
/-- On a duplicate-free list, `arcVisits i j p = 1` if and only if `(i, j) ∈ arcPairs p`. -/
theorem arcVisits_eq_one_iff_of_nodup {p : List (Fin (n + 2))} (hp : p.Nodup)
    {i j : Fin (n + 2)} : arcVisits i j p = 1 ↔ (i, j) ∈ arcPairs p := by
  rw [arcVisits_def, (nodup_arcPairs_of_nodup hp).count]; split_ifs <;> simp_all
/-- Summing any binary function along `arcPairs p` equals the `arcVisits`-weighted sum over all
ordered pairs `(i, j)`. -/
theorem sum_arcPairs_eq_sum_arcVisits {M : Type*} [AddCommMonoid M]
    (f : Fin (n + 2) → Fin (n + 2) → M) :
    ∀ (p : List (Fin (n + 2))), ((arcPairs p).map fun e ↦ f e.1 e.2).sum =
      ∑ i : Fin (n + 2), ∑ j : Fin (n + 2), arcVisits i j p • f i j
  | [] => by simp | [_] => by simp
  | a :: b :: t => by
    have ih := sum_arcPairs_eq_sum_arcVisits f (b :: t)
    have hstep : ∀ i j : Fin (n + 2), arcVisits i j (a :: b :: t) • f i j =
        arcVisits i j (b :: t) • f i j + if a = i ∧ b = j then f i j else 0 := fun i j ↦ by
      rw [arcVisits_cons_cons, add_nsmul]; split_ifs <;> simp
    have hite : (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        if a = i ∧ b = j then f i j else 0) = f a b := by
      have hinner : ∀ i : Fin (n + 2), (∑ j : Fin (n + 2),
          if a = i ∧ b = j then f i j else 0) = if a = i then f i b else 0 :=
        fun i ↦ by by_cases hai : a = i <;> simp [hai]
      simp [hinner]
    rw [arcPairs_cons_cons, List.map_cons, List.sum_cons, ih]
    simp_rw [hstep, Finset.sum_add_distrib]; rw [hite, add_comm]
/-- Total `arcVisits` summed over all ordered pairs equals `(arcPairs p).length`. -/
theorem sum_arcVisits_eq_length_arcPairs (p : List (Fin (n + 2))) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), arcVisits i j p) = (arcPairs p).length := by
  simpa using (sum_arcPairs_eq_sum_arcVisits (n := n) (fun _ _ ↦ (1 : ℕ)) p).symm
/-- Exact outgoing flow-conservation identity on any nonempty vertex list `p`. -/
theorem sum_arcVisits_out_add_getLast :
    ∀ (p : List (Fin (n + 2))), p ≠ [] → ∀ (i : Fin (n + 2)),
      (∑ j : Fin (n + 2), arcVisits i j p) + (if p.getLast? = some i then 1 else 0) =
        nodeVisits i p
  | [], hp, _ => (hp rfl).elim | [_], _, _ => by simp
  | a :: b :: t, _, i => by
    have ih := sum_arcVisits_out_add_getLast (b :: t) (List.cons_ne_nil b t) i
    have hsum : (∑ j : Fin (n + 2), arcVisits i j (a :: b :: t)) =
        (∑ j : Fin (n + 2), arcVisits i j (b :: t)) + if a = i then 1 else 0 := by
      simp_rw [arcVisits_cons_cons, Finset.sum_add_distrib]; congr 1
      by_cases hai : a = i <;> simp [hai]
    rw [hsum, List.getLast?_cons_cons, nodeVisits_cons]; omega
/-- Exact incoming flow-conservation identity on any nonempty vertex list `p`. -/
theorem sum_arcVisits_in_add_head :
    ∀ (p : List (Fin (n + 2))), p ≠ [] → ∀ (i : Fin (n + 2)),
      (∑ j : Fin (n + 2), arcVisits j i p) + (if p.head? = some i then 1 else 0) =
        nodeVisits i p
  | [], hp, _ => (hp rfl).elim | [_], _, _ => by simp
  | a :: b :: t, _, i => by
    have ih := sum_arcVisits_in_add_head (b :: t) (List.cons_ne_nil b t) i
    have hsum : (∑ j : Fin (n + 2), arcVisits j i (a :: b :: t)) =
        (∑ j : Fin (n + 2), arcVisits j i (b :: t)) + if b = i then 1 else 0 := by
      simp_rw [arcVisits_cons_cons, Finset.sum_add_distrib]; congr 1
      by_cases hbi : b = i <;> simp [hbi]
    simp only [List.head?_cons, Option.some.injEq] at ih ⊢; rw [hsum, nodeVisits_cons]; omega

namespace ReevrpNetwork.IsDepotPath
private lemma mem_tail_of_snd_mem_arcPairs :
    ∀ {p : List (Fin (n + 2))} {i j : Fin (n + 2)}, (i, j) ∈ arcPairs p → j ∈ p.tail
  | [], _, _, h => by simp at h | [_], _, _, h => by simp at h
  | _ :: b :: _, _, _, h => by
    simp only [arcPairs_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hmem; exacts [List.mem_cons_self,
      List.mem_cons_of_mem b (mem_tail_of_snd_mem_arcPairs hmem)]
private lemma mem_dropLast_of_fst_mem_arcPairs :
    ∀ {p : List (Fin (n + 2))} {i j : Fin (n + 2)}, (i, j) ∈ arcPairs p → i ∈ p.dropLast
  | [], _, _, h => by simp at h | [_], _, _, h => by simp at h
  | a :: _ :: _, _, _, h => by
    simp only [arcPairs_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hmem; exacts [List.mem_cons_self,
      List.mem_cons_of_mem a (mem_dropLast_of_fst_mem_arcPairs hmem)]
/-- No arc of a depot path enters `originDepot n`. -/
theorem arcVisits_origin_right_eq_zero {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) (i : Fin (n + 2)) : arcVisits i (originDepot n) p = 0 := by
  refine arcVisits_eq_zero_iff.mpr fun hmem ↦ ?_
  have htail := mem_tail_of_snd_mem_arcPairs hmem
  rw [congrArg List.tail hp.eq_cons_append_singleton, List.tail_cons, List.mem_append,
    List.mem_singleton] at htail
  rcases htail with hmid | hdest
  · exact originDepot_not_mem_customerNodes n (hp.mem_pathInterior hmid)
  · exact originDepot_ne_destDepot n hdest
/-- No arc of a depot path leaves `destDepot n`. -/
theorem arcVisits_dest_left_eq_zero {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) (j : Fin (n + 2)) : arcVisits (destDepot n) j p = 0 := by
  refine arcVisits_eq_zero_iff.mpr fun hmem ↦ ?_
  have hdrop := mem_dropLast_of_fst_mem_arcPairs hmem
  have hdrop_eq : p.dropLast = originDepot n :: pathInterior p := by
    conv_lhs => rw [hp.eq_cons_append_singleton]
    rw [← List.cons_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
  rw [hdrop_eq, List.mem_cons] at hdrop
  rcases hdrop with horig | hmid
  · exact destDepot_ne_originDepot n horig
  · exact destDepot_not_mem_customerNodes n (hp.mem_pathInterior hmid)
/-- For any customer node `i`, total outgoing arc visits from `i` on a depot path `p` equal
`nodeVisits i p`. -/
theorem sum_arcVisits_out_eq_nodeVisits {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (∑ j : Fin (n + 2), arcVisits i j p) = nodeVisits i p := by
  have hlast : p.getLast? ≠ some i := by
    rw [hp.getLast_eq]; simpa using (mem_customerNodes_iff.mp hi).2.symm
  simpa [hlast] using sum_arcVisits_out_add_getLast p hp.ne_nil i
/-- For any customer node `i`, total incoming arc visits into `i` on a depot path `p` equal
`nodeVisits i p`. -/
theorem sum_arcVisits_in_eq_nodeVisits {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hp : N.IsDepotPath p) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (∑ j : Fin (n + 2), arcVisits j i p) = nodeVisits i p := by
  have hhead : p.head? ≠ some i := by
    rw [hp.head_eq]; simpa using (mem_customerNodes_iff.mp hi).1.symm
  simpa [hhead] using sum_arcVisits_in_add_head p hp.ne_nil i
/-- Filtered over outgoing graph arcs `(i, j) ∈ A`, outgoing arc visits from a customer node `i`
on a depot path `p` equal `nodeVisits i p`. -/
theorem sum_arcVisits_out_adj_eq_nodeVisits {N : ReevrpNetwork n}
    {instDec : DecidableRel N.graph.Adj}
    {p : List (Fin (n + 2))} (hp : N.IsDepotPath p) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (∑ j ∈ Finset.univ.filter fun j ↦ N.graph.Adj i j, arcVisits i j p) = nodeVisits i p := by
  rw [← hp.sum_arcVisits_out_eq_nodeVisits hi]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ arcVisits_eq_zero_of_not_adj
    hp.isChain fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
/-- Filtered over incoming graph arcs `(j, i) ∈ A`, incoming arc visits into a customer node `i`
on a depot path `p` equal `nodeVisits i p`. -/
theorem sum_arcVisits_in_adj_eq_nodeVisits {N : ReevrpNetwork n}
    {instDec : DecidableRel N.graph.Adj}
    {p : List (Fin (n + 2))} (hp : N.IsDepotPath p) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (∑ j ∈ Finset.univ.filter fun j ↦ N.graph.Adj j i, arcVisits j i p) = nodeVisits i p := by
  rw [← hp.sum_arcVisits_in_eq_nodeVisits hi]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ arcVisits_eq_zero_of_not_adj
    hp.isChain fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
/-- Filtered over `j ∈ \mathcal{V}_C \cup \{n + 1\}` with `(i, j) ∈ A`, outgoing arc visits from
a customer node `i` equal `nodeVisits i p`. -/
theorem sum_arcVisits_out_customer_eq_nodeVisits {N : ReevrpNetwork n}
    {instDec : DecidableRel N.graph.Adj}
    {p : List (Fin (n + 2))} (hp : N.IsDepotPath p) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (∑ j ∈ (insert (destDepot n) (customerNodes n)).filter fun j ↦ N.graph.Adj i j,
      arcVisits i j p) = nodeVisits i p := by
  rw [← hp.sum_arcVisits_out_eq_nodeVisits hi]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  by_cases hj0 : j = originDepot n
  · exact hj0 ▸ hp.arcVisits_origin_right_eq_zero i
  · have hj_mem : j ∈ insert (destDepot n) (customerNodes n) :=
      if hjd : j = destDepot n then Finset.mem_insert.mpr (Or.inl hjd)
      else Finset.mem_insert_of_mem (mem_customerNodes_iff.mpr ⟨hj0, hjd⟩)
    exact arcVisits_eq_zero_of_not_adj hp.isChain fun h ↦ hj (Finset.mem_filter.mpr ⟨hj_mem, h⟩)
/-- Filtered over `j ∈ \mathcal{V}_C \cup \{0\}` with `(j, i) ∈ A`, incoming arc visits into a
customer node `i` equal `nodeVisits i p`. -/
theorem sum_arcVisits_in_customer_eq_nodeVisits {N : ReevrpNetwork n}
    {instDec : DecidableRel N.graph.Adj}
    {p : List (Fin (n + 2))} (hp : N.IsDepotPath p) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) :
    (∑ j ∈ (insert (originDepot n) (customerNodes n)).filter fun j ↦ N.graph.Adj j i,
      arcVisits j i p) = nodeVisits i p := by
  rw [← hp.sum_arcVisits_in_eq_nodeVisits hi]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  by_cases hjd : j = destDepot n
  · exact hjd ▸ hp.arcVisits_dest_left_eq_zero i
  · have hj_mem : j ∈ insert (originDepot n) (customerNodes n) :=
      if hj0 : j = originDepot n then Finset.mem_insert.mpr (Or.inl hj0)
      else Finset.mem_insert_of_mem (mem_customerNodes_iff.mpr ⟨hj0, hjd⟩)
    exact arcVisits_eq_zero_of_not_adj hp.isChain fun h ↦ hj (Finset.mem_filter.mpr ⟨hj_mem, h⟩)
end ReevrpNetwork.IsDepotPath
end IncidenceAndFlowConservation

/-! ### Nonlinear path cost -/
section NonlinearPathCost
variable {n : ℕ}
/-- Nonlinear path traversal cost `c_{pk}` for hybrid REEVs and linear distance cost for
conventional vehicles. -/
def pathCost (N : ReevrpNetwork n) (p : List (Fin (n + 2))) : VehicleType → ℝ
  | .hybrid => N.costEV * min (pathDist N p) N.evRange +
      N.costNonEV * max (pathDist N p - N.evRange) 0
  | .conventional => N.costCV * pathDist N p
/-- Definitional unfolding of `pathCost`. -/
lemma pathCost_def (N : ReevrpNetwork n) (p : List (Fin (n + 2))) (k : VehicleType) :
    pathCost N p k = match k with
      | .hybrid => N.costEV * min (pathDist N p) N.evRange +
          N.costNonEV * max (pathDist N p - N.evRange) 0
      | .conventional => N.costCV * pathDist N p := rfl
@[simp, grind =] theorem pathCost_hybrid (N : ReevrpNetwork n) (p : List (Fin (n + 2))) :
    pathCost N p .hybrid = N.costEV * min (pathDist N p) N.evRange +
      N.costNonEV * max (pathDist N p - N.evRange) 0 := rfl
@[simp, grind =] theorem pathCost_conventional (N : ReevrpNetwork n) (p : List (Fin (n + 2))) :
    pathCost N p .conventional = N.costCV * pathDist N p := rfl
/-- Excess-distance decomposition `min δ_p D_E + max (δ_p - D_E) 0 = δ_p`. -/
theorem min_pathDist_add_max_sub_zero (N : ReevrpNetwork n) (p : List (Fin (n + 2))) :
    min (pathDist N p) N.evRange + max (pathDist N p - N.evRange) 0 = pathDist N p := by
  by_cases h : pathDist N p ≤ N.evRange
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · have hge := (not_le.mp h).le; rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]; ring
/-- When total path distance does not exceed `N.evRange`, hybrid vehicles operate purely in EV
mode at rate `N.costEV`. -/
theorem pathCost_hybrid_of_le {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hd : pathDist N p ≤ N.evRange) : pathCost N p .hybrid = N.costEV * pathDist N p := by
  rw [pathCost_hybrid, min_eq_left hd, max_eq_right (sub_nonpos.mpr hd), mul_zero, add_zero]
/-- When total path distance is at least `N.evRange`, hybrid path cost equals the affine function
`c_g * δ_p - (c_g - c_e) * D_E`. -/
theorem pathCost_hybrid_of_gt {N : ReevrpNetwork n} {p : List (Fin (n + 2))}
    (hd : N.evRange ≤ pathDist N p) :
    pathCost N p .hybrid = N.costNonEV * pathDist N p - (N.costNonEV - N.costEV) * N.evRange := by
  rw [pathCost_hybrid, min_eq_right hd, max_eq_left (sub_nonneg.mpr hd)]; ring
/-- Envelope identity for hybrid path cost when `N.costEV ≤ N.costNonEV`. -/
theorem pathCost_hybrid_eq_max {N : ReevrpNetwork n} (hcost : N.costEV ≤ N.costNonEV)
    (p : List (Fin (n + 2))) : pathCost N p .hybrid = max (N.costEV * pathDist N p)
      (N.costNonEV * pathDist N p - (N.costNonEV - N.costEV) * N.evRange) := by
  have hdiff := sub_nonneg.mpr hcost
  by_cases hd : pathDist N p ≤ N.evRange
  · rw [pathCost_hybrid_of_le hd]
    have hprod := mul_nonneg hdiff (sub_nonneg.mpr hd); exact (max_eq_left (by linarith)).symm
  · have hge := (not_le.mp hd).le; rw [pathCost_hybrid_of_gt hge]
    have hprod := mul_nonneg hdiff (sub_nonneg.mpr hge); exact (max_eq_right (by linarith)).symm
/-- On a well-formed network, hybrid path cost never exceeds conventional path cost whenever path
distance is nonnegative. -/
theorem pathCost_hybrid_le_conventional {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    {p : List (Fin (n + 2))} (hd : 0 ≤ pathDist N p) :
    pathCost N p .hybrid ≤ pathCost N p .conventional := by
  have hEV := mul_le_mul_of_nonneg_right hN.costEV_lt_costCV.le (le_min hd hN.evRange_nonneg)
  have hNonEV := mul_le_mul_of_nonneg_right hN.costNonEV_le_costCV
    (le_max_right (pathDist N p - N.evRange) 0)
  calc pathCost N p .hybrid
      = N.costEV * min (pathDist N p) N.evRange +
          N.costNonEV * max (pathDist N p - N.evRange) 0 := pathCost_hybrid N p
    _ ≤ N.costCV * min (pathDist N p) N.evRange +
          N.costCV * max (pathDist N p - N.evRange) 0 := add_le_add hEV hNonEV
    _ = N.costCV * (min (pathDist N p) N.evRange + max (pathDist N p - N.evRange) 0) := by ring
    _ = pathCost N p .conventional := by rw [min_pathDist_add_max_sub_zero, pathCost_conventional]
/-- Nonnegativity of `pathCost` on well-formed networks with nonnegative EV cost and path
distance. -/
theorem pathCost_nonneg {N : ReevrpNetwork n} (hN : N.IsWellFormed) (hEV : 0 ≤ N.costEV)
    {p : List (Fin (n + 2))} (hd : 0 ≤ pathDist N p) (k : VehicleType) : 0 ≤ pathCost N p k := by
  cases k with
  | hybrid =>
    rw [pathCost_hybrid]; exact add_nonneg (mul_nonneg hEV (le_min hd hN.evRange_nonneg))
      (mul_nonneg (hEV.trans hN.costEV_lt_costNonEV.le) (le_max_right _ _))
  | conventional =>
    rw [pathCost_conventional]; exact mul_nonneg (hEV.trans hN.costEV_lt_costCV.le) hd
private lemma pathDist_congr_dist {N₁ N₂ : ReevrpNetwork n} (hdist : N₁.dist = N₂.dist) :
    ∀ p : List (Fin (n + 2)), pathDist N₂ p = pathDist N₁ p
  | [] => rfl | [_] => rfl
  | a :: b :: t => by simp [pathDist_cons_cons, hdist, pathDist_congr_dist hdist (b :: t)]
/-- Hybrid path cost is antitone (nonincreasing) with respect to the EV range `D_E` whenever
`N.costEV ≤ N.costNonEV`. -/
theorem pathCost_hybrid_antitone_evRange {N : ReevrpNetwork n} (hcost : N.costEV ≤ N.costNonEV)
    (p : List (Fin (n + 2))) : Antitone fun D ↦ pathCost { N with evRange := D } p .hybrid := by
  intro D₁ D₂ hD
  have hdecomp : ∀ D : ℝ, pathCost { N with evRange := D } p .hybrid =
      N.costEV * pathDist N p + (N.costNonEV - N.costEV) * max (pathDist N p - D) 0 := fun D ↦ by
    have hpd := pathDist_congr_dist (N₁ := N) (N₂ := { N with evRange := D }) rfl p
    have hsum := min_pathDist_add_max_sub_zero { N with evRange := D } p; rw [hpd] at hsum
    have hmin : min (pathDist N p) D = pathDist N p - max (pathDist N p - D) 0 := by linarith
    rw [pathCost_hybrid, hpd]; dsimp only; rw [hmin]; ring
  dsimp only; rw [hdecomp D₂, hdecomp D₁]
  have hmax := max_le_max (sub_le_sub_left hD (pathDist N p)) (le_rfl : (0 : ℝ) ≤ 0)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hmax (sub_nonneg.mpr hcost)) _
/-- Increasing EV range between two networks sharing distances and operating costs cannot increase
hybrid path cost. -/
theorem pathCost_hybrid_le_of_evRange_le {N₁ N₂ : ReevrpNetwork n}
    (hdist : N₁.dist = N₂.dist) (hEV : N₁.costEV = N₂.costEV)
    (hNonEV : N₁.costNonEV = N₂.costNonEV) (hcost : N₁.costEV ≤ N₁.costNonEV)
    (hle : N₁.evRange ≤ N₂.evRange) (p : List (Fin (n + 2))) :
    pathCost N₂ p .hybrid ≤ pathCost N₁ p .hybrid := by
  have hpd := pathDist_congr_dist (N₁ := { N₁ with evRange := N₂.evRange }) (N₂ := N₂) hdist p
  have hN₂ : pathCost N₂ p .hybrid = pathCost { N₁ with evRange := N₂.evRange } p .hybrid := by
    rw [pathCost_hybrid, pathCost_hybrid, hpd, hEV, hNonEV]
  rw [hN₂]; exact pathCost_hybrid_antitone_evRange hcost p hle
end NonlinearPathCost

/-! ### Feasible REEVRP solutions, optimal value, and comparative statics -/
section SolutionsAndOptimality
variable {n : ℕ}

/-- A fleet of `F` routes `R` and vehicle types `κ` is a feasible REEVRP solution when each
route lies in `\mathcal{R}`, every customer is visited exactly once across the fleet, and the
count of routes of each vehicle type does not exceed `N.fleetAvail k`. -/
def ReevrpNetwork.IsReevrpSolution (N : ReevrpNetwork n) (F : ℕ)
    (R : Fin F → List (Fin (n + 2))) (κ : Fin F → VehicleType) : Prop :=
  (∀ f : Fin F, N.IsRoute (R f)) ∧ (∀ i ∈ customerNodes n, (∑ f : Fin F, nodeVisits i (R f)) = 1) ∧
    (∀ k : VehicleType, (Finset.univ.filter fun f : Fin F ↦ κ f = k).card ≤ N.fleetAvail k)
/-- Definitional unfolding of `ReevrpNetwork.IsReevrpSolution`. -/
lemma ReevrpNetwork.isReevrpSolution_def (N : ReevrpNetwork n) (F : ℕ)
    (R : Fin F → List (Fin (n + 2))) (κ : Fin F → VehicleType) : N.IsReevrpSolution F R κ =
      ((∀ f : Fin F, N.IsRoute (R f)) ∧
        (∀ i ∈ customerNodes n, (∑ f : Fin F, nodeVisits i (R f)) = 1) ∧
        (∀ k : VehicleType, (Finset.univ.filter fun f : Fin F ↦ κ f = k).card ≤ N.fleetAvail k)) :=
  rfl
@[simp, grind =] theorem ReevrpNetwork.isReevrpSolution_iff {N : ReevrpNetwork n} {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} {κ : Fin F → VehicleType} : N.IsReevrpSolution F R κ ↔
      (∀ f : Fin F, N.IsRoute (R f)) ∧
        (∀ i ∈ customerNodes n, (∑ f : Fin F, nodeVisits i (R f)) = 1) ∧
        (∀ k : VehicleType, (Finset.univ.filter fun f : Fin F ↦ κ f = k).card ≤ N.fleetAvail k) :=
  Iff.rfl

namespace ReevrpNetwork.IsReevrpSolution
/-- Every route in a feasible REEVRP solution belongs to `\mathcal{R}`. -/
theorem isRoute {N : ReevrpNetwork n} {F : ℕ} {R : Fin F → List (Fin (n + 2))}
    {κ : Fin F → VehicleType} (hsol : N.IsReevrpSolution F R κ) (f : Fin F) :
    N.IsRoute (R f) := hsol.1 f
/-- Every customer node has total visit count `1` across the routes of a feasible solution. -/
theorem sum_nodeVisits_eq_one {N : ReevrpNetwork n} {F : ℕ} {R : Fin F → List (Fin (n + 2))}
    {κ : Fin F → VehicleType} (hsol : N.IsReevrpSolution F R κ) {i : Fin (n + 2)}
    (hi : i ∈ customerNodes n) : (∑ f : Fin F, nodeVisits i (R f)) = 1 := hsol.2.1 i hi
/-- The number of routes assigned to vehicle type `k` is at most `N.fleetAvail k`. -/
theorem fleet_le {N : ReevrpNetwork n} {F : ℕ} {R : Fin F → List (Fin (n + 2))}
    {κ : Fin F → VehicleType} (hsol : N.IsReevrpSolution F R κ) (k : VehicleType) :
    (Finset.univ.filter fun f : Fin F ↦ κ f = k).card ≤ N.fleetAvail k := hsol.2.2 k
/-- Each customer node is visited by a unique route index in a feasible REEVRP solution. -/
theorem existsUnique_route_mem {N : ReevrpNetwork n} {F : ℕ} {R : Fin F → List (Fin (n + 2))}
    {κ : Fin F → VehicleType} (hsol : N.IsReevrpSolution F R κ) {i : Fin (n + 2)}
    (hi : i ∈ customerNodes n) : ∃! f : Fin F, i ∈ R f := by
  have hsum := hsol.sum_nodeVisits_eq_one hi
  have hex : ∃ f : Fin F, i ∈ R f := by
    by_contra hnone; push Not at hnone
    have hzero : (∑ f : Fin F, nodeVisits i (R f)) = 0 :=
      Finset.sum_eq_zero fun f _ ↦ nodeVisits_eq_zero_iff.mpr (hnone f)
    omega
  obtain ⟨f₀, hf₀⟩ := hex; refine ⟨f₀, hf₀, fun f₁ hf₁ ↦ ?_⟩; by_contra hne
  have hv₀ := (nodeVisits_eq_one_iff_of_nodup (hsol.isRoute f₀).nodup).mpr hf₀
  have hv₁ := (nodeVisits_eq_one_iff_of_nodup (hsol.isRoute f₁).nodup).mpr hf₁
  have hpair : nodeVisits i (R f₀) + nodeVisits i (R f₁) =
      ∑ f ∈ ({f₀, f₁} : Finset (Fin F)), nodeVisits i (R f) :=
    (Finset.sum_pair (f := fun f ↦ nodeVisits i (R f)) (Ne.symm hne)).symm
  have hle : (∑ f ∈ ({f₀, f₁} : Finset (Fin F)), nodeVisits i (R f)) ≤
      ∑ f : Fin F, nodeVisits i (R f) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega
/-- Distinct routes in a feasible REEVRP solution visit disjoint sets of customer nodes. -/
theorem disjoint_customer_mem {N : ReevrpNetwork n} {F : ℕ} {R : Fin F → List (Fin (n + 2))}
    {κ : Fin F → VehicleType} (hsol : N.IsReevrpSolution F R κ) {f₁ f₂ : Fin F}
    (hf : f₁ ≠ f₂) {i : Fin (n + 2)} (hi : i ∈ customerNodes n) (h₁ : i ∈ R f₁) :
    i ∉ R f₂ := by
  intro h₂; obtain ⟨_, _, huniq⟩ := hsol.existsUnique_route_mem hi
  exact hf ((huniq f₁ h₁).trans (huniq f₂ h₂).symm)
/-- The route map `f ↦ R f` of any feasible REEVRP solution is injective. -/
theorem routes_injective {N : ReevrpNetwork n} {F : ℕ} {R : Fin F → List (Fin (n + 2))}
    {κ : Fin F → VehicleType} (hsol : N.IsReevrpSolution F R κ) : Function.Injective R := by
  intro f₁ f₂ heq
  obtain ⟨v, hvc, hv₁⟩ := (hsol.isRoute f₁).isDepotPath.exists_customer_mem
  have hv₂ : v ∈ R f₂ := by rwa [← heq]
  obtain ⟨_, _, huniq⟩ := hsol.existsUnique_route_mem hvc
  exact (huniq f₁ hv₁).trans (huniq f₂ hv₂).symm
/-- Any feasible REEVRP solution uses at most `n` routes. -/
theorem fleet_le_card_customers {N : ReevrpNetwork n} {F : ℕ} {R : Fin F → List (Fin (n + 2))}
    {κ : Fin F → VehicleType} (hsol : N.IsReevrpSolution F R κ) : F ≤ n := by
  classical
  let pick : Fin F → customerNodes n := fun f ↦
    let h := (hsol.isRoute f).isDepotPath.exists_customer_mem; ⟨h.choose, h.choose_spec.1⟩
  have hinj : Function.Injective pick := by
    intro f₁ f₂ heq
    have h₁ := (hsol.isRoute f₁).isDepotPath.exists_customer_mem.choose_spec
    have h₂ := (hsol.isRoute f₂).isDepotPath.exists_customer_mem.choose_spec
    have hmem₂ : (pick f₁).1 ∈ R f₂ := (congrArg Subtype.val heq) ▸ h₂.2
    obtain ⟨_, _, huniq⟩ := hsol.existsUnique_route_mem h₁.1
    exact (huniq f₁ h₁.2).trans (huniq f₂ hmem₂).symm
  calc F = Fintype.card (Fin F) := (Fintype.card_fin F).symm
    _ ≤ Fintype.card (customerNodes n) := Fintype.card_le_of_injective pick hinj
    _ = (customerNodes n).card := Fintype.card_coe (customerNodes n)
    _ = n := card_customerNodes n
end ReevrpNetwork.IsReevrpSolution

/-- Equivalence between `IsReevrpSolution` and the set-partitioning characterization requiring
each customer to lie on a unique route. -/
theorem ReevrpNetwork.isReevrpSolution_iff_existsUnique {N : ReevrpNetwork n} {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} {κ : Fin F → VehicleType} :
    N.IsReevrpSolution F R κ ↔ (∀ f : Fin F, N.IsRoute (R f)) ∧
      (∀ i ∈ customerNodes n, ∃! f : Fin F, i ∈ R f) ∧
      (∀ k : VehicleType, (Finset.univ.filter fun f : Fin F ↦ κ f = k).card ≤ N.fleetAvail k) := by
  refine ⟨fun h ↦ ⟨h.isRoute, fun i hi ↦ h.existsUnique_route_mem hi, h.fleet_le⟩, ?_⟩
  rintro ⟨hR, huniq, hfleet⟩; refine ⟨hR, fun i hi ↦ ?_, hfleet⟩
  obtain ⟨f₀, hf₀, hf_uniq⟩ := huniq i hi; rw [Finset.sum_eq_single f₀]
  · exact (nodeVisits_eq_one_iff_of_nodup (hR f₀).nodup).mpr hf₀
  · exact fun f _ hne ↦ nodeVisits_eq_zero_iff.mpr fun hmem ↦ hne (hf_uniq f hmem)
  · exact fun hmem ↦ absurd (Finset.mem_univ f₀) hmem
/-- Total objective cost `c(R, \kappa) = \sum_f c_{r_f \kappa_f}` of a route-fleet pair. -/
def reevrpCost (N : ReevrpNetwork n) {F : ℕ} (R : Fin F → List (Fin (n + 2)))
    (κ : Fin F → VehicleType) : ℝ := ∑ f : Fin F, pathCost N (R f) (κ f)
/-- Definitional unfolding of `reevrpCost`. -/
lemma reevrpCost_def (N : ReevrpNetwork n) {F : ℕ} (R : Fin F → List (Fin (n + 2)))
    (κ : Fin F → VehicleType) : reevrpCost N R κ = ∑ f : Fin F, pathCost N (R f) (κ f) := rfl
/-- Set of objective values achieved by all feasible REEVRP solutions of `N`. -/
def reevrpObjImage (N : ReevrpNetwork n) : Set ℝ :=
  {c | ∃ F R κ, N.IsReevrpSolution F R κ ∧ reevrpCost N R κ = c}
/-- Definitional unfolding of `reevrpObjImage`. -/
lemma reevrpObjImage_def (N : ReevrpNetwork n) :
    reevrpObjImage N = {c | ∃ F R κ, N.IsReevrpSolution F R κ ∧ reevrpCost N R κ = c} := rfl
@[simp, grind =] theorem mem_reevrpObjImage_iff {N : ReevrpNetwork n} {c : ℝ} :
    c ∈ reevrpObjImage N ↔ ∃ F R κ, N.IsReevrpSolution F R κ ∧ reevrpCost N R κ = c := Iff.rfl
/-- Because feasible fleet sizes are bounded by `n` and `Route N` is finite, the set of feasible
REEVRP objective values is finite. -/
theorem reevrpObjImage_finite (N : ReevrpNetwork n) : (reevrpObjImage N).Finite := by
  let _ : Finite (Route N) := (finite_isRoute_set N).to_subtype
  let eval : (Σ F : Fin (n + 1), (Fin F.1 → Route N) × (Fin F.1 → VehicleType)) → ℝ :=
    fun x ↦ reevrpCost N (fun f ↦ (x.2.1 f).1) x.2.2
  refine (Set.finite_range eval).subset ?_
  rintro c ⟨F, R, κ, hsol, rfl⟩
  exact ⟨⟨⟨F, Nat.lt_succ_of_le hsol.fleet_le_card_customers⟩,
    fun f ↦ ⟨R f, hsol.isRoute f⟩, κ⟩, rfl⟩
/-- Optimal REEVRP objective value defined as the infimum of feasible objective values. -/
noncomputable def optReevrpCost (N : ReevrpNetwork n) : ℝ := sInf (reevrpObjImage N)
/-- Definitional unfolding of `optReevrpCost`. -/
lemma optReevrpCost_def (N : ReevrpNetwork n) : optReevrpCost N = sInf (reevrpObjImage N) := rfl
/-- Any feasible REEVRP solution gives an upper bound on `optReevrpCost N`. -/
theorem optReevrpCost_le_of_isReevrpSolution {N : ReevrpNetwork n} {F : ℕ}
    {R : Fin F → List (Fin (n + 2))} {κ : Fin F → VehicleType}
    (hsol : N.IsReevrpSolution F R κ) : optReevrpCost N ≤ reevrpCost N R κ :=
  csInf_le (reevrpObjImage_finite N).bddBelow ⟨F, R, κ, hsol, rfl⟩
/-- Whenever `N` admits at least one feasible REEVRP solution, the optimal value
`optReevrpCost N` is attained by some feasible solution. -/
theorem exists_optimal_reevrpSolution {N : ReevrpNetwork n}
    (hfeas : ∃ F R κ, N.IsReevrpSolution F R κ) :
    ∃ F R κ, N.IsReevrpSolution F R κ ∧ reevrpCost N R κ = optReevrpCost N := by
  classical
  have hfin := reevrpObjImage_finite N
  obtain ⟨F₀, R₀, κ₀, hsol₀⟩ := hfeas
  have hsne := hfin.toFinset_nonempty.mpr ⟨reevrpCost N R₀ κ₀, F₀, R₀, κ₀, hsol₀, rfl⟩
  have hleast : IsLeast (reevrpObjImage N) (hfin.toFinset.min' hsne) :=
    ⟨(hfin.mem_toFinset).mp (hfin.toFinset.min'_mem hsne),
      fun y hy ↦ hfin.toFinset.min'_le y ((hfin.mem_toFinset).mpr hy)⟩
  have hmin_mem : optReevrpCost N ∈ reevrpObjImage N := by
    rw [optReevrpCost_def, hleast.csInf_eq]; exact hleast.1
  exact (mem_reevrpObjImage_iff).mp hmin_mem
private lemma optReevrpCost_le_of_sol_transport {N₁ N₂ : ReevrpNetwork n}
    (hfeas : ∃ F R κ, N₁.IsReevrpSolution F R κ)
    (htrans : ∀ ⦃F : ℕ⦄ ⦃R : Fin F → List (Fin (n + 2))⦄ ⦃κ : Fin F → VehicleType⦄,
      N₁.IsReevrpSolution F R κ →
        N₂.IsReevrpSolution F R κ ∧ reevrpCost N₂ R κ ≤ reevrpCost N₁ R κ) :
    optReevrpCost N₂ ≤ optReevrpCost N₁ := by
  obtain ⟨F, R, κ, hsol, hopt⟩ := exists_optimal_reevrpSolution hfeas
  obtain ⟨hsol₂, hle⟩ := htrans hsol
  exact (optReevrpCost_le_of_isReevrpSolution hsol₂).trans (hle.trans_eq hopt)
private lemma pathDuration_congr {N₁ N₂ : ReevrpNetwork n}
    (hs : N₁.serviceTime = N₂.serviceTime) (ht : N₁.travelTime = N₂.travelTime) :
    ∀ p : List (Fin (n + 2)), pathDuration N₂ p = pathDuration N₁ p
  | [] => rfl | [_] => rfl
  | a :: b :: t => by simp [pathDuration_cons_cons, hs, ht, pathDuration_congr hs ht (b :: t)]
private lemma isRoute_of_le {N₁ N₂ : ReevrpNetwork n}
    (hgraph : N₁.graph = N₂.graph) (hdem : N₁.demand = N₂.demand)
    (hs : N₁.serviceTime = N₂.serviceTime) (ht : N₁.travelTime = N₂.travelTime)
    (hcap : N₁.capacity ≤ N₂.capacity) (hwork : N₁.maxWorkTime ≤ N₂.maxWorkTime)
    {r : List (Fin (n + 2))} (hr : N₁.IsRoute r) : N₂.IsRoute r := by
  refine ⟨?_, hr.nodup, ?_, ?_⟩
  · have hp := hr.isDepotPath; rw [ReevrpNetwork.isDepotPath_iff] at hp ⊢; rwa [← hgraph]
  · have hdem1 := hr.demand_le; simp only [pathDemand_def, hdem] at hdem1 ⊢; exact hdem1.trans hcap
  · rw [pathDuration_congr hs ht]; exact hr.duration_le.trans hwork
private lemma optReevrpCost_le_of_route_and_fleet {N₁ N₂ : ReevrpNetwork n}
    (hgraph : N₁.graph = N₂.graph) (hdem : N₁.demand = N₂.demand)
    (hs : N₁.serviceTime = N₂.serviceTime) (ht : N₁.travelTime = N₂.travelTime)
    (hdist : N₁.dist = N₂.dist) (hcap : N₁.capacity ≤ N₂.capacity)
    (hwork : N₁.maxWorkTime ≤ N₂.maxWorkTime) (hDE : N₁.evRange = N₂.evRange)
    (hEV : N₁.costEV = N₂.costEV) (hNonEV : N₁.costNonEV = N₂.costNonEV)
    (hCV : N₁.costCV = N₂.costCV) (hfleet : ∀ k, N₁.fleetAvail k ≤ N₂.fleetAvail k)
    (hfeas : ∃ F R κ, N₁.IsReevrpSolution F R κ) : optReevrpCost N₂ ≤ optReevrpCost N₁ :=
  optReevrpCost_le_of_sol_transport hfeas fun _ R κ hsol ↦
    ⟨⟨fun f ↦ isRoute_of_le hgraph hdem hs ht hcap hwork (hsol.isRoute f),
      hsol.2.1, fun k ↦ (hsol.fleet_le k).trans (hfleet k)⟩,
      Finset.sum_le_sum fun f _ ↦ by
        cases κ f <;> simp [pathCost_hybrid, pathCost_conventional,
          pathDist_congr_dist hdist (R f), hDE, hEV, hNonEV, hCV]⟩

/-- Enlarging available vehicle counts `N.fleetAvail` cannot increase the optimal REEVRP cost
whenever the tighter instance `N₁` is feasible. -/
theorem optReevrpCost_le_of_fleetAvail_le {N₁ N₂ : ReevrpNetwork n} (hgraph : N₁.graph = N₂.graph)
    (hdem : N₁.demand = N₂.demand) (hs : N₁.serviceTime = N₂.serviceTime)
    (ht : N₁.travelTime = N₂.travelTime) (hdist : N₁.dist = N₂.dist)
    (hcap : N₁.capacity = N₂.capacity) (hwork : N₁.maxWorkTime = N₂.maxWorkTime)
    (hDE : N₁.evRange = N₂.evRange) (hEV : N₁.costEV = N₂.costEV)
    (hNonEV : N₁.costNonEV = N₂.costNonEV) (hCV : N₁.costCV = N₂.costCV)
    (hfleet : ∀ k, N₁.fleetAvail k ≤ N₂.fleetAvail k)
    (hfeas : ∃ F R κ, N₁.IsReevrpSolution F R κ) : optReevrpCost N₂ ≤ optReevrpCost N₁ :=
  optReevrpCost_le_of_route_and_fleet hgraph hdem hs ht hdist hcap.le hwork.le
    hDE hEV hNonEV hCV hfleet hfeas
/-- Increasing the EV range `N.evRange` cannot increase the optimal REEVRP cost when
`N₁.costEV ≤ N₁.costNonEV` and `N₁` is feasible. -/
theorem optReevrpCost_le_of_evRange_le {N₁ N₂ : ReevrpNetwork n} (hgraph : N₁.graph = N₂.graph)
    (hdem : N₁.demand = N₂.demand) (hs : N₁.serviceTime = N₂.serviceTime)
    (ht : N₁.travelTime = N₂.travelTime) (hdist : N₁.dist = N₂.dist)
    (hfleet : N₁.fleetAvail = N₂.fleetAvail) (hcap : N₁.capacity = N₂.capacity)
    (hwork : N₁.maxWorkTime = N₂.maxWorkTime) (hEV : N₁.costEV = N₂.costEV)
    (hNonEV : N₁.costNonEV = N₂.costNonEV) (hCV : N₁.costCV = N₂.costCV)
    (hcost : N₁.costEV ≤ N₁.costNonEV) (hle : N₁.evRange ≤ N₂.evRange)
    (hfeas : ∃ F R κ, N₁.IsReevrpSolution F R κ) : optReevrpCost N₂ ≤ optReevrpCost N₁ := by
  refine optReevrpCost_le_of_sol_transport hfeas fun _ R κ hsol ↦
    ⟨⟨fun f ↦ isRoute_of_le hgraph hdem hs ht hcap.le hwork.le (hsol.isRoute f),
      hsol.2.1, fun k ↦ hfleet ▸ hsol.fleet_le k⟩, Finset.sum_le_sum fun f _ ↦ ?_⟩
  cases hk : κ f with
  | hybrid => exact pathCost_hybrid_le_of_evRange_le hdist hEV hNonEV hcost hle (R f)
  | conventional => simp [pathCost_conventional, pathDist_congr_dist hdist, hCV]
/-- Increasing vehicle carrying capacity `N.capacity` cannot increase the optimal REEVRP cost
whenever the tighter instance `N₁` is feasible. -/
theorem optReevrpCost_le_of_capacity_le {N₁ N₂ : ReevrpNetwork n} (hgraph : N₁.graph = N₂.graph)
    (hdem : N₁.demand = N₂.demand) (hs : N₁.serviceTime = N₂.serviceTime)
    (ht : N₁.travelTime = N₂.travelTime) (hdist : N₁.dist = N₂.dist)
    (hfleet : N₁.fleetAvail = N₂.fleetAvail) (hwork : N₁.maxWorkTime = N₂.maxWorkTime)
    (hDE : N₁.evRange = N₂.evRange) (hEV : N₁.costEV = N₂.costEV)
    (hNonEV : N₁.costNonEV = N₂.costNonEV) (hCV : N₁.costCV = N₂.costCV)
    (hcap : N₁.capacity ≤ N₂.capacity) (hfeas : ∃ F R κ, N₁.IsReevrpSolution F R κ) :
    optReevrpCost N₂ ≤ optReevrpCost N₁ :=
  optReevrpCost_le_of_route_and_fleet hgraph hdem hs ht hdist hcap hwork.le
    hDE hEV hNonEV hCV (fun _k ↦ hfleet ▸ le_rfl) hfeas
/-- Increasing maximum driver working time `N.maxWorkTime` cannot increase the optimal REEVRP
cost whenever the tighter instance `N₁` is feasible. -/
theorem optReevrpCost_le_of_maxWorkTime_le {N₁ N₂ : ReevrpNetwork n} (hgraph : N₁.graph = N₂.graph)
    (hdem : N₁.demand = N₂.demand) (hs : N₁.serviceTime = N₂.serviceTime)
    (ht : N₁.travelTime = N₂.travelTime) (hdist : N₁.dist = N₂.dist)
    (hfleet : N₁.fleetAvail = N₂.fleetAvail) (hcap : N₁.capacity = N₂.capacity)
    (hDE : N₁.evRange = N₂.evRange) (hEV : N₁.costEV = N₂.costEV)
    (hNonEV : N₁.costNonEV = N₂.costNonEV) (hCV : N₁.costCV = N₂.costCV)
    (hwork : N₁.maxWorkTime ≤ N₂.maxWorkTime) (hfeas : ∃ F R κ, N₁.IsReevrpSolution F R κ) :
    optReevrpCost N₂ ≤ optReevrpCost N₁ :=
  optReevrpCost_le_of_route_and_fleet hgraph hdem hs ht hdist hcap.le hwork
    hDE hEV hNonEV hCV (fun _k ↦ hfleet ▸ le_rfl) hfeas
/-- Replacing conventional vehicles by hybrid REEVs on any subset of routes cannot increase
total solution cost on a well-formed network. -/
theorem reevrpCost_switch_to_hybrid_le {N : ReevrpNetwork n} (hN : N.IsWellFormed)
    {F : ℕ} {R : Fin F → List (Fin (n + 2))} (hR : ∀ f, (R f).IsChain N.graph.Adj)
    {κ κ' : Fin F → VehicleType} (hsw : ∀ f, κ' f = .hybrid ∨ κ' f = κ f) :
    reevrpCost N R κ' ≤ reevrpCost N R κ := by
  refine Finset.sum_le_sum fun f _ ↦ ?_
  rcases hsw f with hhyb | heq
  · rw [hhyb]; cases hkf : κ f with
    | hybrid => exact le_rfl
    | conventional =>
      exact pathCost_hybrid_le_conventional hN
        (pathDist_nonneg N (hR f) fun _ _ hij ↦ hN.dist_nonneg hij)
  · rw [heq]
end SolutionsAndOptimality

/-! ### Concrete intended-domain witness on `baselineDemoNetwork` -/
section BaselineDemoWitness
/-- First concrete route `[0, 1, 5]` on `baselineDemoNetwork`, serving customer `1` within EV
range (`15 ≤ 33` miles). -/
def demoRoute0 : List (Fin 6) := [0, 1, 5]
/-- Second concrete route `[0, 2, 3, 4, 5]` on `baselineDemoNetwork`, serving customers `2, 3, 4`
beyond EV range (`57 > 33` miles). -/
def demoRoute1 : List (Fin 6) := [0, 2, 3, 4, 5]
/-- Two-route vehicle assignment on `baselineDemoNetwork` partitioning `{1, 2, 3, 4}`. -/
def demoRoutes : Fin 2 → List (Fin 6)
  | ⟨0, _⟩ => demoRoute0 | ⟨1, _⟩ => demoRoute1
/-- Mixed fleet assignment (`hybrid` on route `0`, `conventional` on route `1`). -/
def demoFleet : Fin 2 → VehicleType
  | ⟨0, _⟩ => .hybrid | ⟨1, _⟩ => .conventional
/-- Purely hybrid fleet assignment on `demoRoutes`. -/
def demoFleetAllHybrid : Fin 2 → VehicleType := fun _ ↦ .hybrid
private lemma baselineDemo_graph_eq : baselineDemoNetwork.graph = completeReevrpGraph 4 := rfl
private lemma card_le_baselineDemo_fleet (k : VehicleType) {s : Finset (Fin 2)} :
    s.card ≤ baselineDemoNetwork.fleetAvail k :=
  (Finset.card_le_univ s).trans (by cases k <;> exact (by decide : 2 ≤ 25))
/-- `demoRoute0` is a feasible elementary route on `baselineDemoNetwork`. -/
theorem demoRoute0_isRoute : baselineDemoNetwork.IsRoute demoRoute0 := by
  refine ⟨⟨by decide, rfl, rfl, ?_, ?_⟩, by decide, ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ pathInterior (0 :: ([1] ++ [5]) : List (Fin 6)) := hv
    rw [pathInterior_cons_append_singleton, List.mem_singleton] at hv'
    subst hv'; simp [originDepot_def, destDepot_def, Fin.last]
  · rw [baselineDemo_graph_eq]; exact .cons_cons (by decide) (.cons_cons (by decide) (.singleton 5))
  · change pathDemand baselineDemoNetwork [0, 1, 5] ≤ baselineDemoNetwork.capacity
    simp only [pathDemand_cons, pathDemand_nil]; change (0 : ℝ) + (10 + (0 + 0)) ≤ 120; norm_num
  · change pathDuration baselineDemoNetwork [0, 1, 5] ≤ baselineDemoNetwork.maxWorkTime
    simp only [pathDuration_cons_cons, pathDuration_singleton]
    change ((|(0 : ℝ) - 6| + |(0 : ℝ) - 2|) / 30 + 0 * (4 / 60)) +
      (((|(6 : ℝ) - 1| + |(2 : ℝ) - 0|) / 30 + 10 * (4 / 60)) + 0) ≤ 10; norm_num
/-- `demoRoute1` is a feasible elementary route on `baselineDemoNetwork`. -/
theorem demoRoute1_isRoute : baselineDemoNetwork.IsRoute demoRoute1 := by
  refine ⟨⟨by decide, rfl, rfl, ?_, ?_⟩, by decide, ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ pathInterior (0 :: ([2, 3, 4] ++ [5]) : List (Fin 6)) := hv
    rw [pathInterior_cons_append_singleton] at hv'
    rcases (by simpa using hv' : v = 2 ∨ v = 3 ∨ v = 4) with rfl | rfl | rfl <;>
      simp [originDepot_def, destDepot_def, Fin.last]
  · rw [baselineDemo_graph_eq]
    exact .cons_cons (by decide)
      (.cons_cons (by decide) (.cons_cons (by decide) (.cons_cons (by decide) (.singleton 5))))
  · change pathDemand baselineDemoNetwork [0, 2, 3, 4, 5] ≤ baselineDemoNetwork.capacity
    simp only [pathDemand_cons, pathDemand_nil]
    change (0 : ℝ) + (15 + (20 + (12 + (0 + 0)))) ≤ 120; norm_num
  · change pathDuration baselineDemoNetwork [0, 2, 3, 4, 5] ≤ baselineDemoNetwork.maxWorkTime
    simp only [pathDuration_cons_cons, pathDuration_singleton]
    change ((|(0 : ℝ) - 12| + |(0 : ℝ) - 6|) / 30 + 0 * (4 / 60)) +
      (((|(12 : ℝ) - 15| + |(6 : ℝ) - 11|) / 30 + 15 * (4 / 60)) +
      (((|(15 : ℝ) - 8| + |(11 : ℝ) - 14|) / 30 + 20 * (4 / 60)) +
      (((|(8 : ℝ) - 1| + |(14 : ℝ) - 0|) / 30 + 12 * (4 / 60)) + 0))) ≤ 10; norm_num
/-- `(demoRoutes, demoFleet)` is a feasible mixed-fleet REEVRP solution on
`baselineDemoNetwork`. -/
theorem baselineDemo_isReevrpSolution :
    baselineDemoNetwork.IsReevrpSolution 2 demoRoutes demoFleet := by
  refine ⟨fun f ↦ by fin_cases f; exacts [demoRoute0_isRoute, demoRoute1_isRoute], ?_,
    fun k ↦ card_le_baselineDemo_fleet k⟩
  intro i hi; rw [Fin.sum_univ_two]
  have hi0 : i ≠ 0 := by simpa [originDepot_def] using (mem_customerNodes_iff.mp hi).1
  have hi5 : i ≠ 5 := by simpa [destDepot_def, Fin.last] using (mem_customerNodes_iff.mp hi).2
  fin_cases i <;> first | exact absurd rfl hi0 | exact absurd rfl hi5 | decide
/-- `(demoRoutes, demoFleetAllHybrid)` is also feasible on `baselineDemoNetwork`, with cost
at most that of `(demoRoutes, demoFleet)`. -/
theorem baselineDemo_allHybrid_isReevrpSolution :
    baselineDemoNetwork.IsReevrpSolution 2 demoRoutes demoFleetAllHybrid ∧
      reevrpCost baselineDemoNetwork demoRoutes demoFleetAllHybrid ≤
        reevrpCost baselineDemoNetwork demoRoutes demoFleet :=
  ⟨⟨baselineDemo_isReevrpSolution.isRoute, baselineDemo_isReevrpSolution.2.1,
    fun k ↦ card_le_baselineDemo_fleet k⟩,
    reevrpCost_switch_to_hybrid_le baselineDemoNetwork_isWellFormed
      (fun f ↦ (baselineDemo_isReevrpSolution.isRoute f).isDepotPath.isChain)
      fun _ ↦ Or.inl rfl⟩
/-- `baselineDemoNetwork` attains its optimal REEVRP objective value, bounded above by the
explicit two-route hybrid solution cost. -/
theorem baselineDemo_exists_optimal :
    (∃ F R κ, baselineDemoNetwork.IsReevrpSolution F R κ ∧
      reevrpCost baselineDemoNetwork R κ = optReevrpCost baselineDemoNetwork) ∧
      optReevrpCost baselineDemoNetwork ≤
        reevrpCost baselineDemoNetwork demoRoutes demoFleetAllHybrid :=
  ⟨exists_optimal_reevrpSolution ⟨2, demoRoutes, demoFleet, baselineDemo_isReevrpSolution⟩,
    optReevrpCost_le_of_isReevrpSolution baselineDemo_allHybrid_isReevrpSolution.1⟩
end BaselineDemoWitness
end Papers.arxiv_2112_12769
